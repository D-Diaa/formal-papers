module

public import TauCeti.GroupTheory.BruhatTits.Valuation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Wall

/-!
# Parahoric Facets of the Fundamental Alcove and Bruhat–Tits Filtrations

Let `P` be a finite root pairing between `R`-modules `M` and `N`, and let `b` be a base of `P` with
affine Dynkin nodes `Option b.support`, affine simple roots `b.affineSimpleRoot`, positive marks
`b.affineMarks`, open fundamental alcove `RootPairing.fundamentalAlcove P b`, and closed
fundamental alcove `RootPairing.closedFundamentalAlcove P b`. This module develops the parahoric
facet stratification of `closedFundamentalAlcove P b`, its symmetry under
`RootPairing.fundamentalAlcoveStabilizer` and parahoric Weyl subgroups, and subset-indexed
Bruhat–Tits root-group filtrations:

1. **Parahoric facets, wall support, and parahoric Weyl subgroups**: `RootPairing.alcoveFacet`,
   `RootPairing.closedAlcoveFacet`, `RootPairing.Base.wallSupport`,
   `RootPairing.Base.affineWallReflection`, and `RootPairing.Base.parahoricWeylSubgroup`.
2. **Stratification, extreme wall types, `Ω`-symmetry, and wall stabilizers**: convexity,
   inclusions, antitonicity, union-to-intersection, characterization via `b.wallSupport x`,
   pairwise disjointness, open-facet partitions, extreme wall types `∅`, `Set.univ`,
   `Set.range some`, proper-subset nonemptiness over linearly ordered fields, `Ω`-equivariance,
   `W_J`-fixation of `F̄_J`, and rank-`1` rational witnesses `(0, 1)`, `{1}`, `{0}`, `∅`.
3. **Subset-indexed Bruhat–Tits filtrations**: `Valuation.subsetFiltration`, unshifted intersection
   form, boundary values at `∅`, `{v}`, `{0}`, containment in `D.U i`, antitonicity in `Ω₀` and
   `r`, union-to-infimum law, shift translation, and torus conjugation.

## Main declarations

- `RootPairing.alcoveFacet`, `RootPairing.closedAlcoveFacet`, `RootPairing.Base.wallSupport`,
  `RootPairing.Base.affineWallReflection`, `RootPairing.Base.parahoricWeylSubgroup`.
- `RootPairing.convex_alcoveFacet`, `RootPairing.convex_closedAlcoveFacet`,
  `RootPairing.pairwiseDisjoint_alcoveFacet`,
  `RootPairing.iUnion_alcoveFacet_eq_closedFundamentalAlcove`,
  `RootPairing.biUnion_alcoveFacet_eq_closedAlcoveFacet`, `RootPairing.alcoveFacet_nonempty_iff`.
- `RootPairing.image_alcoveFacet_fundamentalAlcoveStabilizer`,
  `RootPairing.image_closedAlcoveFacet_fundamentalAlcoveStabilizer`,
  `RootPairing.apply_eq_self_of_mem_parahoricWeylSubgroup`,
  `RootPairing.rankOneRatRootPairing`, `RootPairing.nodup_alcoveFacet_rankOneRat`.
- `TauCeti.BruhatTits.Valuation.subsetFiltration`,
  `TauCeti.BruhatTits.Valuation.subsetFiltration_eq_iInf_sub`,
  `TauCeti.BruhatTits.Valuation.subsetFiltration_shift`,
  `TauCeti.BruhatTits.Valuation.conjAct_smul_subsetFiltration`,
  `TauCeti.BruhatTits.Valuation.conjAct_smul_subsetFiltration_eq_vadd`.
-/

public section

namespace RootPairing

open Set

/-! ### Parahoric facets, vanishing-wall support, and parahoric Weyl subgroups -/

section CommRing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace Base

section WallSupportAndReflections

variable {P : RootPairing ι R M N} [CharZero R] [Finite ι] [Nonempty ι] (b : P.Base)

/-- The **vanishing-wall support** `J_b(x)` of `x : N`: the set of affine Dynkin nodes
`k : Option b.support` whose affine simple root `b.affineSimpleRoot k` vanishes at `x`. -/
noncomputable def wallSupport (x : N) : Set (Option b.support) := {k | b.affineSimpleRoot k x = 0}

/-- Explicit set-builder formula for `RootPairing.Base.wallSupport`. -/
theorem wallSupport_def (x : N) : b.wallSupport x = {k | b.affineSimpleRoot k x = 0} := (rfl)

/-- Membership in `RootPairing.Base.wallSupport`. -/
@[simp, grind =] theorem mem_wallSupport {x : N} {k : Option b.support} :
    k ∈ b.wallSupport x ↔ b.affineSimpleRoot k x = 0 := Iff.rfl

/-- The **affine wall reflection** `s_k` across `{x : N | b.affineSimpleRoot k x = 0}`: at `none`
it is `P.affineCoreflection b.highestRoot 1`, and at `some i` it is `P.affineCoreflection i.1 0`. -/
noncomputable def affineWallReflection : Option b.support → (N ≃ᵃ[R] N)
  | none => P.affineCoreflection b.highestRoot 1
  | some i => P.affineCoreflection i.1 0

/-- Explicit pattern-matching definition of `RootPairing.Base.affineWallReflection`. -/
theorem affineWallReflection_def (k : Option b.support) :
    b.affineWallReflection k =
      match k with
      | none => P.affineCoreflection b.highestRoot 1
      | some i => P.affineCoreflection i.1 0 := (rfl)

/-- At `none`, `b.affineWallReflection` is `P.affineCoreflection b.highestRoot 1`. -/
@[simp, grind =] theorem affineWallReflection_none :
    b.affineWallReflection none = P.affineCoreflection b.highestRoot 1 := (rfl)

/-- At `some i`, `RootPairing.Base.affineWallReflection` is `P.affineCoreflection i.1 0`. -/
theorem affineWallReflection_some_eq_affineCoreflection (i : b.support) :
    b.affineWallReflection (some i) = P.affineCoreflection i.1 0 := (rfl)

/-- At `some i`, `b.affineWallReflection` simplifies to `(P.coreflection i.1).toAffineEquiv`. -/
@[simp, grind =] theorem affineWallReflection_some (i : b.support) :
    b.affineWallReflection (some i) = (P.coreflection i.1).toAffineEquiv :=
  P.affineCoreflection_zero i.1

/-- Each affine wall reflection is an involution in `N ≃ᵃ[R] N`. -/
@[simp] theorem affineWallReflection_mul_self (k : Option b.support) :
    b.affineWallReflection k * b.affineWallReflection k = 1 := by
  rcases k with _ | i
  · exact P.affineCoreflection_mul_self b.highestRoot 1
  · rw [affineWallReflection_some_eq_affineCoreflection]; exact P.affineCoreflection_mul_self i.1 0

/-- Group inverse of an affine wall reflection. -/
@[simp] theorem inv_affineWallReflection (k : Option b.support) :
    (b.affineWallReflection k)⁻¹ = b.affineWallReflection k :=
  inv_eq_of_mul_eq_one_right (b.affineWallReflection_mul_self k)

/-- Equivalence symmetry of an affine wall reflection. -/
@[simp] theorem symm_affineWallReflection (k : Option b.support) :
    (b.affineWallReflection k).symm = b.affineWallReflection k := b.inv_affineWallReflection k

/-- Every affine wall reflection lies in the affine Weyl group `P.affineWeylGroup`. -/
@[simp] theorem affineWallReflection_mem_affineWeylGroup (k : Option b.support) :
    b.affineWallReflection k ∈ P.affineWeylGroup := by
  rcases k with _ | i
  · simpa using P.affineCoreflection_mem_affineWeylGroup b.highestRoot 1
  · simpa using P.affineCoreflection_mem_affineWeylGroup i.1 0

/-- The **parahoric Weyl subgroup** `W_J(P, b)` generated by `s_k` for `k ∈ J`. -/
noncomputable def parahoricWeylSubgroup (J : Set (Option b.support)) : Subgroup (N ≃ᵃ[R] N) :=
  Subgroup.closure (b.affineWallReflection '' J)

/-- Explicit closure formula for `RootPairing.Base.parahoricWeylSubgroup`. -/
theorem parahoricWeylSubgroup_def (J : Set (Option b.support)) :
    b.parahoricWeylSubgroup J = Subgroup.closure (b.affineWallReflection '' J) := (rfl)

/-- Every generator `b.affineWallReflection k` (`k ∈ J`) lies in `b.parahoricWeylSubgroup J`. -/
theorem affineWallReflection_mem_parahoricWeylSubgroup {J : Set (Option b.support)}
    {k : Option b.support} (hk : k ∈ J) :
    b.affineWallReflection k ∈ b.parahoricWeylSubgroup J :=
  Subgroup.subset_closure ⟨k, hk, rfl⟩

/-- Every parahoric Weyl subgroup is contained in `P.affineWeylGroup`. -/
theorem parahoricWeylSubgroup_le_affineWeylGroup (J : Set (Option b.support)) :
    b.parahoricWeylSubgroup J ≤ P.affineWeylGroup := by
  rw [parahoricWeylSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨k, -, rfl⟩; exact b.affineWallReflection_mem_affineWeylGroup k

/-- At the empty wall set, the parahoric Weyl subgroup is trivial. -/
@[simp] theorem parahoricWeylSubgroup_empty : b.parahoricWeylSubgroup ∅ = ⊥ := by
  simp [parahoricWeylSubgroup_def]

/-- Parahoric Weyl subgroups vary monotonically with the wall set `J`. -/
theorem parahoricWeylSubgroup_monotone : Monotone b.parahoricWeylSubgroup :=
  fun _ _ hJ ↦ Subgroup.closure_mono (image_mono hJ)

/-- Parahoric Weyl subgroup of a union of wall sets. -/
@[simp] theorem parahoricWeylSubgroup_union (J₁ J₂ : Set (Option b.support)) :
    b.parahoricWeylSubgroup (J₁ ∪ J₂) =
      b.parahoricWeylSubgroup J₁ ⊔ b.parahoricWeylSubgroup J₂ := by
  rw [parahoricWeylSubgroup_def, parahoricWeylSubgroup_def, parahoricWeylSubgroup_def,
    image_union, Subgroup.closure_union]

end WallSupportAndReflections
end Base

section NoOrder

variable {P : RootPairing ι R M N} {b : P.Base} [CharZero R] [Finite ι] [Nonempty ι]

/-- The affine wall reflection `s_k` fixes every point satisfying `b.affineSimpleRoot k x = 0`. -/
theorem affineWallReflection_apply_of_affineSimpleRoot_eq_zero {k : Option b.support} {x : N}
    (h : b.affineSimpleRoot k x = 0) : b.affineWallReflection k x = x := by
  rcases k with _ | i
  · rw [Base.affineSimpleRoot_none, sub_eq_zero] at h
    exact P.affineCoreflection_apply_of_root'_eq h.symm
  · rw [Base.affineSimpleRoot_some] at h
    rw [Base.affineWallReflection_some_eq_affineCoreflection]
    exact P.affineCoreflection_apply_of_root'_eq h

end NoOrder

section Preorder

variable (P : RootPairing ι R M N) (b : P.Base) [CharZero R] [Finite ι] [Nonempty ι] [Preorder R]

/-- The **open parahoric facet** `F_J(P, b)` of wall type `J ⊆ Option b.support`: the points `x : N`
on which every affine simple root in `J` vanishes and every one outside `J` is positive. -/
noncomputable def alcoveFacet (J : Set (Option b.support)) : Set N :=
  {x | (∀ k ∈ J, b.affineSimpleRoot k x = 0) ∧ (∀ k ∉ J, 0 < b.affineSimpleRoot k x)}

/-- Explicit set-builder formula for `RootPairing.alcoveFacet`. -/
theorem alcoveFacet_def (J : Set (Option b.support)) :
    alcoveFacet P b J =
      {x | (∀ k ∈ J, b.affineSimpleRoot k x = 0) ∧ (∀ k ∉ J, 0 < b.affineSimpleRoot k x)} := (rfl)

/-- Membership in `RootPairing.alcoveFacet`. -/
@[grind =] theorem mem_alcoveFacet {J : Set (Option b.support)} {x : N} :
    x ∈ alcoveFacet P b J ↔
      (∀ k ∈ J, b.affineSimpleRoot k x = 0) ∧ (∀ k ∉ J, 0 < b.affineSimpleRoot k x) := Iff.rfl

/-- The **closed parahoric facet** `F̄_J(P, b)` of wall type `J ⊆ Option b.support`: the points of
`closedFundamentalAlcove P b` annihilated by every affine simple root in `J`. -/
noncomputable def closedAlcoveFacet (J : Set (Option b.support)) : Set N :=
  {x | x ∈ closedFundamentalAlcove P b ∧ ∀ k ∈ J, b.affineSimpleRoot k x = 0}

/-- Explicit set-builder formula for `RootPairing.closedAlcoveFacet`. -/
theorem closedAlcoveFacet_def (J : Set (Option b.support)) :
    closedAlcoveFacet P b J =
      {x | x ∈ closedFundamentalAlcove P b ∧ ∀ k ∈ J, b.affineSimpleRoot k x = 0} := (rfl)

/-- Membership in `RootPairing.closedAlcoveFacet`. -/
@[grind =] theorem mem_closedAlcoveFacet {J : Set (Option b.support)} {x : N} :
    x ∈ closedAlcoveFacet P b J ↔
      x ∈ closedFundamentalAlcove P b ∧ ∀ k ∈ J, b.affineSimpleRoot k x = 0 := Iff.rfl

/-- Every closed parahoric facet lies in the closed fundamental alcove. -/
theorem closedAlcoveFacet_subset_closedFundamentalAlcove (J : Set (Option b.support)) :
    closedAlcoveFacet P b J ⊆ closedFundamentalAlcove P b := fun _ hx ↦ hx.1

/-- Closed parahoric facets are antitone in the wall set `J`. -/
theorem closedAlcoveFacet_antitone : Antitone (closedAlcoveFacet P b) :=
  fun _ _ hJ _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (hJ hk)⟩

/-- The closed facet of a union of wall sets is the intersection of the two closed facets. -/
@[simp] theorem closedAlcoveFacet_union (J₁ J₂ : Set (Option b.support)) :
    closedAlcoveFacet P b (J₁ ∪ J₂) = closedAlcoveFacet P b J₁ ∩ closedAlcoveFacet P b J₂ := by
  ext x; simp only [mem_closedAlcoveFacet, mem_union, or_imp, forall_and, mem_inter_iff]; tauto

/-- At the empty wall set, the closed facet is the entire closed fundamental alcove. -/
@[simp] theorem closedAlcoveFacet_empty :
    closedAlcoveFacet P b ∅ = closedFundamentalAlcove P b := by
  ext x; simp [mem_closedAlcoveFacet]

/-- At `Set.univ`, the closed facet is empty by the null-root relation `∑ₖ mₖ aₖ(x) = 1`. -/
@[simp] theorem closedAlcoveFacet_univ : closedAlcoveFacet P b univ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ zero_ne_one (α := R) ?_
  calc (0 : R) = ∑ k, (b.affineMarks k : R) * b.affineSimpleRoot k x :=
        (Finset.sum_eq_zero fun k _ ↦ by rw [hx.2 k (mem_univ k), mul_zero]).symm
    _ = 1 := b.sum_affineMarks_mul_affineSimpleRoot x

/-- At `Set.univ`, the open facet is empty because no point annihilates all affine simple roots. -/
@[simp] theorem alcoveFacet_univ : alcoveFacet P b univ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ zero_ne_one (α := R) ?_
  calc (0 : R) = ∑ k, (b.affineMarks k : R) * b.affineSimpleRoot k x :=
        (Finset.sum_eq_zero fun k _ ↦ by rw [hx.1 k (mem_univ k), mul_zero]).symm
    _ = 1 := b.sum_affineMarks_mul_affineSimpleRoot x

variable {P b}

/-- For `x ∈ closedFundamentalAlcove P b`, `x ∈ closedAlcoveFacet P b J ↔ J ⊆ b.wallSupport x`. -/
theorem mem_closedAlcoveFacet_iff_subset_wallSupport {x : N} (hx : x ∈ closedFundamentalAlcove P b)
    {J : Set (Option b.support)} :
    x ∈ closedAlcoveFacet P b J ↔ J ⊆ b.wallSupport x := by
  simp [mem_closedAlcoveFacet, hx, subset_def]

/-- Every `w ∈ b.parahoricWeylSubgroup J` fixes `closedAlcoveFacet P b J` pointwise. -/
theorem apply_eq_self_of_mem_parahoricWeylSubgroup {J : Set (Option b.support)} {w : N ≃ᵃ[R] N}
    (hw : w ∈ b.parahoricWeylSubgroup J) {x : N} (hx : x ∈ closedAlcoveFacet P b J) :
    w x = x := by
  induction hw using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨k, hk, rfl⟩ := hf
    exact affineWallReflection_apply_of_affineSimpleRoot_eq_zero (hx.2 k hk)
  | one => rfl
  | mul f g _ _ ihf ihg => rw [AffineEquiv.coe_mul, Function.comp_apply, ihg, ihf]
  | inv f _ ihf =>
    calc f⁻¹ x = f⁻¹ (f x) := congrArg (f⁻¹ : N ≃ᵃ[R] N) ihf.symm
      _ = x := by simp [AffineEquiv.inv_def]

end Preorder

section PartialOrder

variable (P : RootPairing ι R M N) (b : P.Base) [CharZero R] [Finite ι] [Nonempty ι]
  [PartialOrder R] [IsOrderedAddMonoid R]

/-- Every open parahoric facet is contained in the corresponding closed parahoric facet. -/
theorem alcoveFacet_subset_closedAlcoveFacet (J : Set (Option b.support)) :
    alcoveFacet P b J ⊆ closedAlcoveFacet P b J := by
  refine fun x hx ↦ ⟨(mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg b).mpr
    fun k ↦ ?_, hx.1⟩
  by_cases hk : k ∈ J
  · exact (hx.1 k hk).symm.le
  · exact (hx.2 k hk).le

/-- Every open parahoric facet lies in the closed fundamental alcove. -/
theorem alcoveFacet_subset_closedFundamentalAlcove (J : Set (Option b.support)) :
    alcoveFacet P b J ⊆ closedFundamentalAlcove P b :=
  (alcoveFacet_subset_closedAlcoveFacet P b J).trans
    (closedAlcoveFacet_subset_closedFundamentalAlcove P b J)

/-- At the empty wall set, the open facet is the open fundamental alcove. -/
@[simp] theorem alcoveFacet_empty : alcoveFacet P b ∅ = fundamentalAlcove P b := by
  ext x; rw [mem_alcoveFacet, mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos]; simp

/-- For `x ∈ closedFundamentalAlcove P b`, `x ∈ alcoveFacet P b J ↔ b.wallSupport x = J`. -/
theorem mem_alcoveFacet_iff_wallSupport_eq {P : RootPairing ι R M N} {b : P.Base} {x : N}
    (hx : x ∈ closedFundamentalAlcove P b) {J : Set (Option b.support)} :
    x ∈ alcoveFacet P b J ↔ b.wallSupport x = J := by
  have hnn := (mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg b).mp hx
  refine ⟨fun hxJ ↦ Set.ext fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ hxJ.1 k hk⟩, ?_⟩
  · by_contra hnot; exact (hxJ.2 k hnot).ne' hk
  · rintro rfl; exact ⟨fun _ hk ↦ hk, fun k hk ↦ (hnn k).lt_of_ne' hk⟩

/-- Every `x ∈ closedFundamentalAlcove P b` lies in `alcoveFacet P b (b.wallSupport x)`. -/
theorem mem_alcoveFacet_wallSupport {P : RootPairing ι R M N} {b : P.Base} {x : N}
    (hx : x ∈ closedFundamentalAlcove P b) : x ∈ alcoveFacet P b (b.wallSupport x) :=
  (mem_alcoveFacet_iff_wallSupport_eq hx).mpr rfl

/-- Distinct wall subsets have disjoint open parahoric facets. -/
theorem pairwiseDisjoint_alcoveFacet :
    (univ : Set (Set (Option b.support))).PairwiseDisjoint (alcoveFacet P b) := by
  intro J₁ _ J₂ _ hne
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  have hxA := alcoveFacet_subset_closedFundamentalAlcove P b J₁ hx₁
  rw [← (mem_alcoveFacet_iff_wallSupport_eq hxA).mp hx₁,
    ← (mem_alcoveFacet_iff_wallSupport_eq hxA).mp hx₂]

/-- The closed fundamental alcove decomposes as the union of all open parahoric facets. -/
theorem iUnion_alcoveFacet_eq_closedFundamentalAlcove :
    ⋃ J, alcoveFacet P b J = closedFundamentalAlcove P b :=
  Subset.antisymm (iUnion_subset (alcoveFacet_subset_closedFundamentalAlcove P b)) fun _ hx ↦
    mem_iUnion.mpr ⟨_, mem_alcoveFacet_wallSupport hx⟩

/-- Every closed parahoric facet decomposes into the open facets whose wall set refines `J`. -/
theorem biUnion_alcoveFacet_eq_closedAlcoveFacet (J : Set (Option b.support)) :
    ⋃ (K) (_ : J ⊆ K), alcoveFacet P b K = closedAlcoveFacet P b J := by
  refine Subset.antisymm (iUnion₂_subset fun K hJK ↦
    (alcoveFacet_subset_closedAlcoveFacet P b K).trans (closedAlcoveFacet_antitone P b hJK)) ?_
  exact fun x hx ↦ mem_iUnion₂.mpr ⟨b.wallSupport x,
    (mem_closedAlcoveFacet_iff_subset_wallSupport hx.1).mp hx, mem_alcoveFacet_wallSupport hx.1⟩

end PartialOrder

/-! ### Convexity and the origin facet -/

section LinearOrderedCommRing

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι]
  (P : RootPairing ι R M N) (b : P.Base)

private lemma convex_affineSimpleRoot_eq_zero (k : Option b.support) :
    Convex R {x : N | b.affineSimpleRoot k x = 0} := by
  rcases k with _ | i
  · have hset :
        {x : N | b.affineSimpleRoot none x = 0} = {x : N | P.root' b.highestRoot x = 1} := by
      ext x; simp only [mem_ofPred, Base.affineSimpleRoot_none, sub_eq_zero]; exact eq_comm
    rw [hset]; exact convex_hyperplane (P.root' b.highestRoot).isLinear 1
  · simp only [Base.affineSimpleRoot_some]; exact convex_hyperplane (P.root' i.1).isLinear 0

private lemma convex_affineSimpleRoot_pos (k : Option b.support) :
    Convex R {x : N | 0 < b.affineSimpleRoot k x} := by
  rcases k with _ | i
  · have hset :
        {x : N | 0 < b.affineSimpleRoot none x} = {x : N | P.root' b.highestRoot x < 1} := by
      ext x; simp [sub_pos]
    rw [hset]; exact convex_halfSpace_lt (P.root' b.highestRoot).isLinear 1
  · simp only [Base.affineSimpleRoot_some]; exact convex_halfSpace_gt (P.root' i.1).isLinear 0

private lemma convex_closedFundamentalAlcove : Convex R (closedFundamentalAlcove P b) := by
  have h : closedFundamentalAlcove P b =
      (⋂ i ∈ b.support, {x | 0 ≤ P.root' i x}) ∩ {x | P.root' b.highestRoot x ≤ 1} := by
    ext x; simp [mem_closedFundamentalAlcove]
  rw [h]; exact (convex_iInter₂ fun i _ ↦ convex_halfSpace_ge (P.root' i).isLinear 0).inter
    (convex_halfSpace_le (P.root' b.highestRoot).isLinear 1)

/-- Every open parahoric facet `F_J(P, b)` is convex over `R`. -/
theorem convex_alcoveFacet (J : Set (Option b.support)) : Convex R (alcoveFacet P b J) := by
  have h : alcoveFacet P b J =
      (⋂ k ∈ J, {x | b.affineSimpleRoot k x = 0}) ∩
        ⋂ k ∉ J, {x | 0 < b.affineSimpleRoot k x} := by ext x; simp [mem_alcoveFacet]
  rw [h]; exact (convex_iInter₂ fun k _ ↦ convex_affineSimpleRoot_eq_zero P b k).inter
    (convex_iInter₂ fun k _ ↦ convex_affineSimpleRoot_pos P b k)

/-- Every closed parahoric facet `F̄_J(P, b)` is convex over `R`. -/
theorem convex_closedAlcoveFacet (J : Set (Option b.support)) :
    Convex R (closedAlcoveFacet P b J) := by
  have h : closedAlcoveFacet P b J =
      closedFundamentalAlcove P b ∩ ⋂ k ∈ J, {x | b.affineSimpleRoot k x = 0} := by
    ext x; simp [mem_closedAlcoveFacet]
  rw [h]; exact (convex_closedFundamentalAlcove P b).inter
    (convex_iInter₂ fun k _ ↦ convex_affineSimpleRoot_eq_zero P b k)

/-- The origin `0 : N` lies in the open parahoric facet cut out by `Set.range some`. -/
theorem zero_mem_alcoveFacet_range_some :
    (0 : N) ∈ alcoveFacet P b (range (some : b.support → Option b.support)) := by
  refine ⟨by rintro _ ⟨i, rfl⟩; simp, ?_⟩
  rintro (_ | i) hk; · simp
  exact absurd (mem_range_self i) hk

/-- For a root system, the closed facet at `Set.range some` is `{0}`. -/
theorem closedAlcoveFacet_range_some_eq_singleton_zero [P.IsRootSystem] :
    closedAlcoveFacet P b (range (some : b.support → Option b.support)) = {0} := by
  refine Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr
      (alcoveFacet_subset_closedAlcoveFacet P b _ (zero_mem_alcoveFacet_range_some P b)))
  have hsimple (i : ι) (hi : i ∈ b.support) : P.root' i x = 0 := by
    simpa using hx.2 (some ⟨i, hi⟩) ⟨⟨i, hi⟩, rfl⟩
  exact P.flip.eq_zero_iff_forall_coroot'_eq_zero.mpr
    (P.flip.coroot'_eq_zero_of_forall_mem_support b.flip hsimple)

/-- For a root system, the open facet at `Set.range some` is `{0}`. -/
theorem alcoveFacet_range_some_eq_singleton_zero [P.IsRootSystem] :
    alcoveFacet P b (range (some : b.support → Option b.support)) = {0} :=
  Subset.antisymm
    ((alcoveFacet_subset_closedAlcoveFacet P b _).trans_eq
      (closedAlcoveFacet_range_some_eq_singleton_zero P b))
    (singleton_subset_iff.mpr (zero_mem_alcoveFacet_range_some P b))

end LinearOrderedCommRing
end CommRing

/-! ### Proper-subset nonemptiness and `Ω`-symmetry over linearly ordered fields -/

section Field

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {b : P.Base} [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Over a linearly ordered field, `alcoveFacet P b J` is nonempty if and only if `J ≠ Set.univ`. -/
theorem alcoveFacet_nonempty_iff {J : Set (Option b.support)} :
    (alcoveFacet P b J).Nonempty ↔ J ≠ univ := by
  refine ⟨by rintro h rfl; simp at h, fun hJ ↦ ?_⟩
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ ∉ J := by by_contra! hall; exact hJ (eq_univ_of_forall hall)
  set S : R := ∑ k : Option b.support, if k ∈ J then 0 else (b.affineMarks k : R) with hS_def
  have hS_pos : 0 < S := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact_mod_cast (b.affineMarks_pos k).le
    · simp only [hk₀, ↓reduceIte]; exact_mod_cast b.affineMarks_pos k₀
  obtain ⟨x, hx⟩ := b.exists_forall_root'_eq fun i ↦
    if hi : i ∈ b.support then if (some ⟨i, hi⟩ : Option b.support) ∈ J then 0 else S⁻¹ else 0
  have hsome (i : b.support) :
      b.affineSimpleRoot (some i) x = if (some i : Option b.support) ∈ J then 0 else S⁻¹ := by
    simp [hx i.1 i.2, i.2]
  have hnone :
      b.affineSimpleRoot none x = if (none : Option b.support) ∈ J then 0 else S⁻¹ := by
    have hnull := b.sum_affineMarks_mul_affineSimpleRoot x
    rw [Fintype.sum_option, Base.affineMarks_none, Int.cast_one, one_mul] at hnull
    have hsum_some :
        ∑ i : b.support, (b.affineMarks (some i) : R) * b.affineSimpleRoot (some i) x =
          (∑ i : b.support,
            if (some i : Option b.support) ∈ J then (0 : R)
            else (b.affineMarks (some i) : R)) * S⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hsome i]; split_ifs <;> ring
    have hS_opt : S = (if (none : Option b.support) ∈ J then (0 : R) else 1) +
        ∑ i : b.support,
          if (some i : Option b.support) ∈ J then (0 : R) else (b.affineMarks (some i) : R) := by
      rw [hS_def, Fintype.sum_option, Base.affineMarks_none, Int.cast_one]
    have hcalc : b.affineSimpleRoot none x =
        (if (none : Option b.support) ∈ J then (0 : R) else 1) * S⁻¹ := by
      rw [hsum_some] at hnull
      calc b.affineSimpleRoot none x
          = 1 - (S - if (none : Option b.support) ∈ J then (0 : R) else 1) * S⁻¹ := by
            linear_combination hnull - congrArg (· * S⁻¹) (eq_sub_of_add_eq' hS_opt.symm)
        _ = S * S⁻¹ - (S - if (none : Option b.support) ∈ J then (0 : R) else 1) * S⁻¹ := by
            rw [mul_inv_cancel₀ hS_pos.ne']
        _ = (if (none : Option b.support) ∈ J then (0 : R) else 1) * S⁻¹ := by ring
    rw [hcalc]; split_ifs <;> ring
  have hval (k : Option b.support) :
      b.affineSimpleRoot k x = if k ∈ J then 0 else S⁻¹ := by
    cases k with
    | none => exact hnone
    | some i => exact hsome i
  refine ⟨x, fun k hk ↦ by simp [hval k, hk], fun k hk ↦ ?_⟩
  simp only [hval k, hk, ↓reduceIte]; exact inv_pos.mpr hS_pos

/-- Over a linearly ordered field, `closedAlcoveFacet P b J` is nonempty iff `J ≠ Set.univ`. -/
theorem closedAlcoveFacet_nonempty_iff {J : Set (Option b.support)} :
    (closedAlcoveFacet P b J).Nonempty ↔ J ≠ univ :=
  ⟨fun h ↦ by rintro rfl; simp at h, fun hJ ↦
    (alcoveFacet_nonempty_iff.mpr hJ).mono (alcoveFacet_subset_closedAlcoveFacet P b J)⟩

/-- An element `ω` of `P.fundamentalAlcoveStabilizer b` maps `alcoveFacet P b J` onto
`alcoveFacet P b (σ '' J)`, where `σ = P.fundamentalAlcoveStabilizerToPerm b ω`. -/
theorem image_alcoveFacet_fundamentalAlcoveStabilizer (ω : P.fundamentalAlcoveStabilizer b)
    (J : Set (Option b.support)) :
    (ω : N ≃ᵃ[R] N) '' alcoveFacet P b J =
      alcoveFacet P b (P.fundamentalAlcoveStabilizerToPerm b ω '' J) := by
  set σ := P.fundamentalAlcoveStabilizerToPerm b ω
  ext y; obtain ⟨x, rfl⟩ := (ω : N ≃ᵃ[R] N).surjective y
  rw [(ω : N ≃ᵃ[R] N).injective.mem_set_image, mem_alcoveFacet, mem_alcoveFacet]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro h _ ⟨k, hk, rfl⟩
    rw [affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply]; exact h k hk
  · intro h k hk
    rw [← affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply b ω k x]
    exact h (σ k) (mem_image_of_mem σ hk)
  · intro h l hl; obtain ⟨k, rfl⟩ := σ.surjective l
    rw [affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply]
    exact h k fun hk ↦ hl (mem_image_of_mem σ hk)
  · intro h k hk
    rw [← affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply b ω k x]
    exact h (σ k) (by rwa [σ.injective.mem_set_image])

/-- An element `ω` of `P.fundamentalAlcoveStabilizer b` maps `closedAlcoveFacet P b J` onto
`closedAlcoveFacet P b (σ '' J)`, where `σ = P.fundamentalAlcoveStabilizerToPerm b ω`. -/
theorem image_closedAlcoveFacet_fundamentalAlcoveStabilizer (ω : P.fundamentalAlcoveStabilizer b)
    (J : Set (Option b.support)) :
    (ω : N ≃ᵃ[R] N) '' closedAlcoveFacet P b J =
      closedAlcoveFacet P b (P.fundamentalAlcoveStabilizerToPerm b ω '' J) := by
  set σ := P.fundamentalAlcoveStabilizerToPerm b ω
  ext y; obtain ⟨x, rfl⟩ := (ω : N ≃ᵃ[R] N).surjective y
  rw [(ω : N ≃ᵃ[R] N).injective.mem_set_image, mem_closedAlcoveFacet, mem_closedAlcoveFacet,
    mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg,
    mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro h l; obtain ⟨k, rfl⟩ := σ.surjective l
    rw [affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply]; exact h k
  · intro h k
    rw [← affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply b ω k x]; exact h (σ k)
  · rintro h _ ⟨k, hk, rfl⟩
    rw [affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply]; exact h k hk
  · intro h k hk
    rw [← affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply b ω k x]
    exact h (σ k) (mem_image_of_mem σ hk)

end Field

/-! ### Concrete rank-`1` root system over `ℚ` and non-vacuity witnesses -/

section RankOneRatWitness

private instance instIsPerfPairMulRat : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left :=
    ⟨fun _ _ h ↦ by simpa using LinearMap.congr_fun h 1,
      fun φ ↦ ⟨φ 1, LinearMap.ext fun y ↦ by simpa [mul_comm] using (φ.map_smul y 1).symm⟩⟩
  bijective_right :=
    ⟨fun _ _ h ↦ by simpa using LinearMap.congr_fun h 1,
      fun φ ↦ ⟨φ 1, LinearMap.ext fun y ↦ by simp⟩⟩

private def rankOneRatSign : Fin 2 → ℚ | 0 => 1 | 1 => -1

@[simp] private lemma rankOneRatSign_zero : rankOneRatSign 0 = 1 := rfl

@[simp] private lemma rankOneRatSign_one : rankOneRatSign 1 = -1 := rfl

private def rankOneRatRoot : Fin 2 ↪ ℚ where
  toFun := rankOneRatSign
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h

private def rankOneRatCoroot : Fin 2 ↪ ℚ where
  toFun i := 2 * rankOneRatSign i
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h

@[simp] private lemma rankOneRatRoot_apply (i : Fin 2) : rankOneRatRoot i = rankOneRatSign i := rfl

@[simp] private lemma rankOneRatCoroot_apply (i : Fin 2) :
    rankOneRatCoroot i = 2 * rankOneRatSign i := rfl

/-- Concrete rank-`1` (`A₁`) root pairing on `M = ℚ` and `N = ℚ` with multiplication pairing,
roots `±1`, and coroots `±2`, realizing `A = (0, 1) ⊆ ℚ`. -/
def rankOneRatRootPairing : RootPairing (Fin 2) ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := rankOneRatRoot
  coroot := rankOneRatCoroot
  root_coroot_two i := by fin_cases i <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> simp <;> norm_num
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> simp <;> norm_num

@[simp] private lemma root_rankOneRat (i : Fin 2) :
    rankOneRatRootPairing.root i = rankOneRatSign i := (rfl)

@[simp] private lemma coroot_rankOneRat (i : Fin 2) :
    rankOneRatRootPairing.coroot i = 2 * rankOneRatSign i := (rfl)

@[simp] private lemma toLinearMap_rankOneRat (x y : ℚ) :
    rankOneRatRootPairing.toLinearMap x y = x * y := (rfl)

private lemma reflectionPerm_rankOneRat (i : Fin 2) :
    rankOneRatRootPairing.reflectionPerm i = Equiv.swap 0 1 := (rfl)

/-- `RootPairing.rankOneRatRootPairing` is crystallographic. -/
instance instIsCrystallographicRankOneRatRootPairing :
    rankOneRatRootPairing.IsCrystallographic where
  exists_value i j :=
    ⟨if i = j then 2 else -2, by fin_cases i <;> fin_cases j <;> norm_num [RootPairing.pairing]⟩

/-- `RootPairing.rankOneRatRootPairing` is reduced. -/
instance instIsReducedRankOneRatRootPairing : rankOneRatRootPairing.IsReduced where
  eq_or_eq_neg i j _ := by fin_cases i <;> fin_cases j <;> norm_num

/-- `RootPairing.rankOneRatRootPairing` is irreducible (hence also a `RootSystem`). -/
instance instIsIrreducibleRankOneRatRootPairing : rankOneRatRootPairing.IsIrreducible :=
  IsIrreducible.mk' rankOneRatRootPairing fun q _ hq ↦ by
    rw [Submodule.eq_top_iff']
    obtain ⟨y, hyq, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
    exact fun x ↦ div_mul_cancel₀ x hy0 ▸ q.smul_mem (x / y) hyq

/-- The standard base `{0}` of `RootPairing.rankOneRatRootPairing` for the positive root `+1`. -/
def rankOneRatBase : rankOneRatRootPairing.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    obtain rfl : i = ⟨0, mem_singleton 0⟩ := Subsingleton.elim _ _; simpa using hg
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    obtain rfl : i = ⟨0, mem_singleton 0⟩ := Subsingleton.elim _ _; simpa using hg
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact .inl (AddSubmonoid.subset_closure (by simp))
    · exact .inr (AddSubmonoid.subset_closure ⟨0, by simp, by norm_num⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact .inl (AddSubmonoid.subset_closure (by simp))
    · exact .inr (AddSubmonoid.subset_closure ⟨0, by simp, by norm_num⟩)

@[simp] private lemma support_rankOneRatBase : rankOneRatBase.support = {0} := (rfl)

private lemma highestRoot_rankOneRatBase : rankOneRatBase.highestRoot = 0 := by
  have hpos := rankOneRatBase.isPos_highestRoot
  rcases Fin.exists_fin_two.mp ⟨rankOneRatBase.highestRoot, rfl⟩ with h0 | h1
  · exact h0
  · exfalso
    have h1' : rankOneRatBase.highestRoot = rankOneRatRootPairing.reflectionPerm 0 0 := by
      rw [h1, reflectionPerm_rankOneRat]; decide
    have hneg : ¬ rankOneRatBase.IsPos (rankOneRatRootPairing.reflectionPerm 0 0) := fun hp ↦
      (TauCeti.mem_negRoots rankOneRatRootPairing rankOneRatBase 0).mp
        ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots
          rankOneRatRootPairing rankOneRatBase 0).mp hp)
        (rankOneRatBase.isPos_of_mem_support (by simp))
    exact hneg (h1' ▸ hpos)

private lemma root'_rankOneRat_zero (x : ℚ) : rankOneRatRootPairing.root' 0 x = x := by
  simp [RootPairing.root']

/-- On `RootPairing.rankOneRatRootPairing`, the open facet at `J = ∅` is `Set.Ioo 0 1`. -/
theorem alcoveFacet_rankOneRat_empty :
    alcoveFacet rankOneRatRootPairing rankOneRatBase ∅ = Ioo (0 : ℚ) 1 := by
  rw [alcoveFacet_empty]; ext x; simp [mem_fundamentalAlcove, highestRoot_rankOneRatBase]

/-- On `RootPairing.rankOneRatRootPairing`, the open facet at `J = {none}` is `{1}`. -/
theorem alcoveFacet_rankOneRat_singleton_none :
    alcoveFacet rankOneRatRootPairing rankOneRatBase {none} = {(1 : ℚ)} := by
  ext x
  simp only [mem_alcoveFacet, mem_singleton_iff, forall_eq, Base.affineSimpleRoot_none,
    highestRoot_rankOneRatBase, root'_rankOneRat_zero, sub_eq_zero, Option.forall,
    not_true_eq_false, IsEmpty.forall_iff, true_and, reduceCtorEq, not_false_eq_true,
    Base.affineSimpleRoot_some, Subtype.forall, support_rankOneRatBase, Finset.mem_singleton]
  exact ⟨fun ⟨hx, _⟩ ↦ hx.symm, fun hx ↦ ⟨hx.symm, fun _ ↦ hx.symm ▸ zero_lt_one⟩⟩

/-- On `RootPairing.rankOneRatRootPairing`, the open facet at `J = Set.range some` is `{0}`. -/
theorem alcoveFacet_rankOneRat_range_some :
    alcoveFacet rankOneRatRootPairing rankOneRatBase
      (range (some : rankOneRatBase.support → Option rankOneRatBase.support)) = {(0 : ℚ)} :=
  alcoveFacet_range_some_eq_singleton_zero rankOneRatRootPairing rankOneRatBase

/-- On `RootPairing.rankOneRatRootPairing`, the open facet at `J = Set.univ` is `∅`. -/
theorem alcoveFacet_rankOneRat_univ :
    alcoveFacet rankOneRatRootPairing rankOneRatBase univ = ∅ :=
  alcoveFacet_univ rankOneRatRootPairing rankOneRatBase

/-- On `RootPairing.rankOneRatRootPairing`, the four open facets at `∅`, `{none}`,
`Set.range some`, and `Set.univ` are pairwise distinct (`(0, 1)`, `{1}`, `{0}`, and `∅`). -/
theorem nodup_alcoveFacet_rankOneRat :
    [alcoveFacet rankOneRatRootPairing rankOneRatBase ∅,
      alcoveFacet rankOneRatRootPairing rankOneRatBase {none},
      alcoveFacet rankOneRatRootPairing rankOneRatBase
        (range (some : rankOneRatBase.support → Option rankOneRatBase.support)),
      alcoveFacet rankOneRatRootPairing rankOneRatBase univ].Nodup := by
  rw [alcoveFacet_rankOneRat_empty, alcoveFacet_rankOneRat_singleton_none,
    alcoveFacet_rankOneRat_range_some, alcoveFacet_rankOneRat_univ]
  have h12 : (Ioo (0 : ℚ) 1 : Set ℚ) ≠ {1} := fun h ↦ by
    have : (1 / 2 : ℚ) ∈ ({1} : Set ℚ) := h ▸ ⟨by norm_num, by norm_num⟩; norm_num at this
  have h13 : (Ioo (0 : ℚ) 1 : Set ℚ) ≠ {0} := fun h ↦ by
    have : (1 / 2 : ℚ) ∈ ({0} : Set ℚ) := h ▸ ⟨by norm_num, by norm_num⟩; norm_num at this
  have h14 : (Ioo (0 : ℚ) 1 : Set ℚ) ≠ ∅ := fun h ↦
    notMem_empty (1 / 2 : ℚ) (h ▸ ⟨by norm_num, by norm_num⟩)
  simp [h12, h13, h14, singleton_ne_empty]

end RankOneRatWitness
end RootPairing

/-! ### Subset-indexed Bruhat–Tits root-group filtrations -/

namespace TauCeti.BruhatTits.Valuation

open scoped Pointwise

variable {ι M N G : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N] [Group G]
  {P : RootPairing ι ℝ M N} {D : RootDatum P G} (φ : Valuation D)

/-- The **subset-indexed Bruhat–Tits root-group filtration** `U_{φ, Ω₀}(i, r)`: the subgroup
`⨅ v ∈ Ω₀, (φ.shift v).filtration i r` of `G`. -/
noncomputable def subsetFiltration (Ω₀ : Set N) (i : ι) (r : ℝ) : Subgroup G :=
  ⨅ v ∈ Ω₀, (φ.shift v).filtration i r

/-- Explicit infimum definition of `TauCeti.BruhatTits.Valuation.subsetFiltration`. -/
theorem subsetFiltration_def (Ω₀ : Set N) (i : ι) (r : ℝ) :
    φ.subsetFiltration Ω₀ i r = ⨅ v ∈ Ω₀, (φ.shift v).filtration i r := (rfl)

/-- Membership in `TauCeti.BruhatTits.Valuation.subsetFiltration`. -/
@[grind =] theorem mem_subsetFiltration_iff {Ω₀ : Set N} {i : ι} {r : ℝ} {g : G} :
    g ∈ φ.subsetFiltration Ω₀ i r ↔ ∀ v ∈ Ω₀, g ∈ (φ.shift v).filtration i r := by
  simp [subsetFiltration_def]

/-- Subset-indexed root-group filtration expressed via unshifted filtrations
`φ.filtration i (r - P.root' i v)`. -/
theorem subsetFiltration_eq_iInf_sub (Ω₀ : Set N) (i : ι) (r : ℝ) :
    φ.subsetFiltration Ω₀ i r = ⨅ v ∈ Ω₀, φ.filtration i (r - P.root' i v) := by
  simp only [subsetFiltration_def, filtration_shift]

/-- Membership in `φ.subsetFiltration Ω₀ i r` in terms of unshifted root-group filtrations. -/
theorem mem_subsetFiltration_iff_sub {Ω₀ : Set N} {i : ι} {r : ℝ} {g : G} :
    g ∈ φ.subsetFiltration Ω₀ i r ↔ ∀ v ∈ Ω₀, g ∈ φ.filtration i (r - P.root' i v) := by
  simp [mem_subsetFiltration_iff]

/-- Over `∅ ⊆ N`, the infimum of filtration subgroups in `G` is `⊤`. -/
@[simp] theorem subsetFiltration_empty (i : ι) (r : ℝ) : φ.subsetFiltration ∅ i r = ⊤ := by
  simp [subsetFiltration_def]

/-- Whenever `Ω₀` is nonempty, `φ.subsetFiltration Ω₀ i r ≤ D.U i`. -/
theorem subsetFiltration_le_U {Ω₀ : Set N} (hΩ₀ : Ω₀.Nonempty) (i : ι) (r : ℝ) :
    φ.subsetFiltration Ω₀ i r ≤ D.U i := by
  obtain ⟨v, hv⟩ := hΩ₀; rw [subsetFiltration_def]
  exact (biInf_le (fun w ↦ (φ.shift w).filtration i r) hv).trans ((φ.shift v).filtration_le_U i r)

/-- At a singleton `{v}`, `φ.subsetFiltration {v} i r` equals `(φ.shift v).filtration i r`. -/
@[simp] theorem subsetFiltration_singleton (v : N) (i : ι) (r : ℝ) :
    φ.subsetFiltration {v} i r = (φ.shift v).filtration i r := by
  ext g; simp [mem_subsetFiltration_iff]

/-- At a singleton `{v}`, `φ.subsetFiltration {v} i r` equals `φ.filtration i (r - P.root' i v)`. -/
theorem subsetFiltration_singleton_eq_sub (v : N) (i : ι) (r : ℝ) :
    φ.subsetFiltration {v} i r = φ.filtration i (r - P.root' i v) := by
  rw [subsetFiltration_singleton, filtration_shift]

/-- At `{0}`, `φ.subsetFiltration {0} i r` coincides with `φ.filtration i r`. -/
theorem subsetFiltration_singleton_zero (i : ι) (r : ℝ) :
    φ.subsetFiltration {0} i r = φ.filtration i r := by
  rw [subsetFiltration_singleton, shift_zero]

/-- Enlarging `Ω₀` shrinks the intersection `φ.subsetFiltration Ω₀ i r`. -/
theorem subsetFiltration_antitone_set (i : ι) (r : ℝ) :
    Antitone fun Ω₀ : Set N ↦ φ.subsetFiltration Ω₀ i r := by
  intro Ω₁ Ω₂ hΩ g hg; rw [mem_subsetFiltration_iff] at hg ⊢; exact fun v hv ↦ hg v (hΩ hv)

/-- Increasing the real threshold `r` shrinks `φ.subsetFiltration Ω₀ i r`. -/
theorem subsetFiltration_antitone_real (Ω₀ : Set N) (i : ι) :
    Antitone (φ.subsetFiltration Ω₀ i) := by
  intro r₁ r₂ hr g hg; rw [mem_subsetFiltration_iff] at hg ⊢
  exact fun v hv ↦ (φ.shift v).filtration_antitone i hr (hg v hv)

/-- Binary unions of coweight subsets go to binary intersections (`⊓`) of filtration subgroups. -/
@[simp] theorem subsetFiltration_union (Ω₁ Ω₂ : Set N) (i : ι) (r : ℝ) :
    φ.subsetFiltration (Ω₁ ∪ Ω₂) i r =
      φ.subsetFiltration Ω₁ i r ⊓ φ.subsetFiltration Ω₂ i r := by
  ext g; simp only [mem_subsetFiltration_iff, Set.mem_union, or_imp, forall_and, Subgroup.mem_inf]

/-- Shifting `φ` by `w : N` translates the indexing subset `Ω₀` to `w +ᵥ Ω₀`. -/
@[simp] theorem subsetFiltration_shift (w : N) (Ω₀ : Set N) (i : ι) (r : ℝ) :
    (φ.shift w).subsetFiltration Ω₀ i r = φ.subsetFiltration (w +ᵥ Ω₀) i r := by
  ext g
  simp only [mem_subsetFiltration_iff, shift_shift, Set.mem_vadd_set, forall_exists_index, and_imp]
  exact ⟨by rintro hg u v hv rfl; simpa [vadd_eq_add] using hg v hv,
    fun hg v hv ↦ by simpa [vadd_eq_add] using hg (w +ᵥ v) v hv rfl⟩

/-- If `φ` is compatible with `ν : D.T → N`, conjugation by `z : D.T` shifts the real threshold of
`φ.subsetFiltration Ω₀ i r` by `-P.root' i (ν z)`. -/
theorem conjAct_smul_subsetFiltration {ν : D.T → N} (hν : φ.IsCompatible ν) (z : D.T)
    (Ω₀ : Set N) (i : ι) (r : ℝ) :
    ConjAct.toConjAct (z : G) • φ.subsetFiltration Ω₀ i r =
      φ.subsetFiltration Ω₀ i (r - P.root' i (ν z)) := by
  ext g; simp only [Subgroup.mem_conjAct_smul_iff, mem_subsetFiltration_iff]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  have hv : (φ.shift v).IsCompatible ν := (φ.isCompatible_shift_iff v).mpr hν
  rw [← Subgroup.mem_conjAct_smul_iff, ((φ.shift v).isCompatible_iff_filtration.mp hv) i z r]

/-- If `φ` is compatible with `ν : D.T → N`, conjugation by `z : D.T` transports
`φ.subsetFiltration Ω₀ i r` to `φ.subsetFiltration (ν z +ᵥ Ω₀) i r`. -/
theorem conjAct_smul_subsetFiltration_eq_vadd {ν : D.T → N} (hν : φ.IsCompatible ν) (z : D.T)
    (Ω₀ : Set N) (i : ι) (r : ℝ) :
    ConjAct.toConjAct (z : G) • φ.subsetFiltration Ω₀ i r =
      φ.subsetFiltration (ν z +ᵥ Ω₀) i r := by
  rw [φ.conjAct_smul_subsetFiltration hν z Ω₀ i r, ← φ.subsetFiltration_shift (ν z) Ω₀ i r]
  ext g; simp only [mem_subsetFiltration_iff, shift_shift, filtration_shift, map_add]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [show r - P.root' i (ν z) - P.root' i v = r - (P.root' i (ν z) + P.root' i v) by ring]

end TauCeti.BruhatTits.Valuation
