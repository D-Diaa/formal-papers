module

public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Induction

import PaperLib.GroupTheory.Coset.DoubleCoset.Quotient
import PaperLib.RepresentationTheory.Induction.Monomial
import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
import TauCeti.RepresentationTheory.Induction.Mackey.Decomposition

/-!
# Conjugation Invariance, Transitivity, and Mackey's Double-Coset Calculus in Representation Rings

Let `k` be an arbitrary field and `G` an arbitrary group. This module develops the
characteristic-free calculus of restriction (`TauCeti.repRingRes`) and finite-index subgroup
induction (`TauCeti.repRingInd`) on the split Grothendieck representation ring `TauCeti.repRing`:

1. **Inner conjugation, tower transitivity, and subgroup conjugation**: inner automorphisms act
   trivially on `repRing k G`, and `repRingInd` satisfies top-subgroup identity, subgroup
   congruence, tower transitivity along `K ≤ H ≤ G`, and `s H s⁻¹` conjugation invariance across
   arbitrary universes.
2. **Mackey summands and characteristic-free Mackey decomposition**: `repRingMackeySummand`
   is invariant across `(K, H)`-double-coset representatives, and `Res_K^G(Ind_H^G x)` decomposes
   over `K \ G / H` without characteristic or ambient-finiteness hypotheses, specializing to the
   normal-subgroup Clifford sum over `G ⧸ H`.
3. **Mackey tensor-product formula and non-normal `S₃` witness**: products `(Ind_H^G x) *
   (Ind_K^G y)` expand over `K \ G / H`, and the index-`3` transposition subgroup of `S₃` yields
   `|H \ S₃ / H| = 2` with `Res_H^{S₃}(Ind_H^{S₃} 1) = 1 + Ind_⊥^H 1` over any field.

## Main declarations

* `TauCeti.repRingRes_conj`, `TauCeti.repRingRes_conj_apply`, `TauCeti.repRingRes_eq_of_isConjHom`:
  inner conjugation acts trivially on `repRing k G`.
* `TauCeti.repRingInd_top_repRingRes`, `TauCeti.repRingInd_top_one`, `TauCeti.repRingInd_congr`,
  `TauCeti.repRingInd_trans`, `TauCeti.repRingInd_map_subtype`, `TauCeti.indFDRepConjIso`,
  `TauCeti.repRingInd_conj`: top-subgroup identity, tower transitivity, and subgroup conjugation
  invariance of `repRingInd`.
* `TauCeti.repRingMackeySummand`, `TauCeti.repRingMackeySummand_eq_of_doubleCoset_eq`,
  `TauCeti.repRingRes_repRingInd_mackey`, `TauCeti.repRingRes_repRingInd_of_normal`: Mackey summand
  homomorphism, double-coset invariance, characteristic-free Mackey decomposition, and Clifford
  specialization.
* `TauCeti.mackeyAmbientToH`, `TauCeti.repRingInd_mul_repRingInd`,
  `TauCeti.symThreeTranspositionSubgroup`,
  `TauCeti.repRingRes_repRingInd_symThreeTransposition_one`: Mackey tensor-product formula and
  non-normal `S₃` witness.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped Pointwise

namespace TauCeti

universe u v v' w

/-! ### Inner Conjugation Triviality, Tower Transitivity, and Subgroup Conjugation Invariance -/

section ConjugationAndTransitivity

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- Restricting along an inner automorphism `MulAut.conj g` acts as the identity ring homomorphism
on `repRing k G`, because `V.ρ g` intertwines the original and conjugated `G`-actions on every
object `V : FDRep k G`. -/
@[simp]
theorem repRingRes_conj (g : G) :
    repRingRes k (MulAut.conj g : G →* G) = RingHom.id (repRing k G) := by
  refine SplitK0.ringHom_ext fun V ↦ ?_
  rw [repRingRes_of, RingHom.id_apply]
  refine (SplitK0.of_congr ?_).symm
  refine Action.mkIso (V.ρAut g).asIso fun x ↦ ?_
  change (Action.ρ V x).asHom ≫ (Action.ρ V g).asHom =
    (Action.ρ V g).asHom ≫ (Action.ρ V (MulAut.conj g x)).asHom
  rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul]
  exact congrArg (fun z ↦ (Action.ρ V z).asHom) (by simp [MulAut.conj_apply, mul_assoc])

/-- Elementwise form of `TauCeti.repRingRes_conj`: restricting a virtual representation `x` along
`MulAut.conj g` leaves `x` unchanged. -/
theorem repRingRes_conj_apply (g : G) (x : repRing k G) :
    repRingRes k (MulAut.conj g : G →* G) x = x := by
  rw [repRingRes_conj, RingHom.id_apply]

/-- Two monoid homomorphisms `φ ψ : H →* G` that are conjugate by an ambient group element `g : G`
(`∀ h, ψ h = g * φ h * g⁻¹`) induce the same restriction ring homomorphism `repRing k G →+*
repRing k H`. -/
theorem repRingRes_eq_of_isConjHom {H : Type v'} [Monoid H] {φ ψ : H →* G} {g : G}
    (h : ∀ x : H, ψ x = g * φ x * g⁻¹) :
    repRingRes k ψ = repRingRes k φ := by
  have hψ : ψ = (MulAut.conj g : G →* G).comp φ := MonoidHom.ext h
  rw [hψ, repRingRes_comp, repRingRes_conj, RingHom.comp_id]

/-- Elementwise form of `TauCeti.repRingRes_eq_of_isConjHom`. -/
theorem repRingRes_apply_eq_of_isConjHom {H : Type v'} [Monoid H] {φ ψ : H →* G} {g : G}
    (h : ∀ x : H, ψ x = g * φ x * g⁻¹) (x : repRing k G) :
    repRingRes k ψ x = repRingRes k φ x :=
  congrArg (fun f : repRing k G →+* repRing k H ↦ f x) (repRingRes_eq_of_isConjHom h)

/-- Restricting a virtual representation to the improper subgroup `⊤ : Subgroup G` and inducing
back to `G` recovers the original class. -/
@[simp]
theorem repRingInd_top_repRingRes (x : repRing k G) :
    repRingInd k (⊤ : Subgroup G) (repRingRes k (⊤ : Subgroup G).subtype x) = x := by
  refine DFunLike.congr_fun (SplitK0.hom_ext
    (f := (repRingInd k (⊤ : Subgroup G)).comp
      (repRingRes k (⊤ : Subgroup G).subtype).toAddMonoidHom)
    (g := AddMonoidHom.id (repRing k G)) fun W ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    repRingRes_of, repRingInd_of, AddMonoidHom.id_apply]
  exact SplitK0.of_congr (FDRep.indFDRepTopResIso W).symm

/-- Inducing the unit `1` from the improper subgroup `⊤ : Subgroup G` yields `1`. -/
@[simp]
theorem repRingInd_top_one :
    repRingInd k (⊤ : Subgroup G) 1 = (1 : repRing k G) := by
  rw [← map_one (repRingRes k (⊤ : Subgroup G).subtype), repRingInd_top_repRingRes]

/-- Subgroup congruence for virtual induction: transporting a class across `MulEquiv.subgroupCongr`
along `h : H = H'` commutes with `TauCeti.repRingInd`. -/
theorem repRingInd_congr {H H' : Subgroup G} (h : H = H') [H.FiniteIndex] [H'.FiniteIndex]
    (x : repRing k H') :
    repRingInd k H (repRingRes k (MulEquiv.subgroupCongr h : H ≃* H').toMonoidHom x) =
      repRingInd k H' x := by
  subst h
  have hid : (MulEquiv.subgroupCongr (rfl : H = H)).toMonoidHom = MonoidHom.id H :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hid, repRingRes_id, RingHom.id_apply]

/-- Tower transitivity of `TauCeti.repRingInd`: for any subgroup chain `K ≤ H ≤ G` with
`[H.FiniteIndex]` and `[(K.subgroupOf H).FiniteIndex]`, `K` has finite index in `G` and inducing a
virtual class `z : repRing k K` (pulled back along `K.subgroupOf H ≃* K`) first to `H` and then to
`G` equals inducing `z` directly from `K` to `G`. -/
theorem repRingInd_trans {K H : Subgroup G} [H.FiniteIndex] [(K.subgroupOf H).FiniteIndex]
    (hKH : K ≤ H) (z : repRing k K) :
    have : K.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H
    repRingInd k H (repRingInd k (K.subgroupOf H)
      (repRingRes k (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom z)) =
      repRingInd k K z := by
  let iK : K.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H
  refine DFunLike.congr_fun (@SplitK0.hom_ext _ _ _ _ _ _ _
    ((repRingInd k H).comp ((repRingInd k (K.subgroupOf H)).comp
      (repRingRes k (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom).toAddMonoidHom))
    (@repRingInd k _ G _ K iK) fun A ↦ ?_) z
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    repRingRes_of]
  rw [repRingInd_of, repRingInd_of, @repRingInd_of k G _ _ K iK A]
  exact SplitK0.of_congr (@FDRep.indFDRepSubgroupOfIso k G _ _ K H _ iK hKH A)

/-- Subgroup-first formulation of tower transitivity: for `H ≤ G` with `[H.FiniteIndex]` and a
finite-index subgroup `K' ≤ H`, inducing `w : repRing k K'` to `H` and then to `G` coincides with
inducing `w` directly from the mapped subgroup `K'.map H.subtype ≤ G`. -/
theorem repRingInd_map_subtype {H : Subgroup G} [H.FiniteIndex] (K' : Subgroup H)
    [K'.FiniteIndex] (w : repRing k K') :
    have hsub : (K'.map H.subtype).subgroupOf H = K' :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective K'
    have : ((K'.map H.subtype).subgroupOf H).FiniteIndex := hsub.symm ▸ inferInstance
    have : (K'.map H.subtype).FiniteIndex :=
      Subgroup.finiteIndex_of_finiteIndex_subgroupOf (K'.map H.subtype) H
    repRingInd k H (repRingInd k K' w) =
      repRingInd k (K'.map H.subtype)
        (repRingRes k
          (K'.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom w) := by
  have hsub : (K'.map H.subtype).subgroupOf H = K' :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective K'
  let iSub : ((K'.map H.subtype).subgroupOf H).FiniteIndex := hsub.symm ▸ inferInstance
  let _iMap : (K'.map H.subtype).FiniteIndex :=
    @Subgroup.finiteIndex_of_finiteIndex_subgroupOf G _ (K'.map H.subtype) H _ iSub
  have hle : K'.map H.subtype ≤ H := H.map_subtype_le K'
  have hcongr := @repRingInd_congr k _ H _ ((K'.map H.subtype).subgroupOf H) K' hsub iSub _ w
  rw [← hcongr]
  have heq : (MulEquiv.subgroupCongr hsub).toMonoidHom =
      (K'.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom.comp
        (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom :=
    MonoidHom.ext fun x ↦ by
      set y := (K'.equivMapOfInjective H.subtype H.subtype_injective).symm
        (Subgroup.subgroupOfEquivOfLe hle x)
      have hy : K'.equivMapOfInjective H.subtype H.subtype_injective y =
          Subgroup.subgroupOfEquivOfLe hle x := MulEquiv.apply_symm_apply _ _
      exact Subtype.ext (H.subtype_injective (congrArg Subtype.val hy).symm)
  rw [heq, repRingRes_comp, RingHom.comp_apply]
  exact @repRingInd_trans k _ G _ (K'.map H.subtype) H _ iSub hle _

/-- Pointwise image of a finite-index subgroup under any multiplicative automorphism `α : MulAut G`
has finite index in `G`; in particular, every conjugate `MulAut.conj s • H` of a finite-index
subgroup `H ≤ G` has finite index. -/
instance _root_.Subgroup.instFiniteIndexPointwiseSmulMulAut (α : MulAut G) (H : Subgroup G)
    [H.FiniteIndex] : (α • H).FiniteIndex :=
  Subgroup.finiteIndex_of_map_eq H α.toMonoidHom α.surjective rfl

/-- Equivariant equivalence between coinduced representations from `s H s⁻¹` (of the conjugated
representation) and from `H`, given by left-translating the group argument via
`f ↦ (g ↦ f (s * g))`. -/
private noncomputable def coindConjEquiv {R : Type u} [CommRing R] {V : Type w}
    [AddCommGroup V] [Module R V] (s : G) (H : Subgroup G) (ρ : Representation R H V) :
    Representation.Equiv
      (Representation.coind (MulAut.conj s • H).subtype
        (ρ.comp (conjSubgroupEquiv s H).toMonoidHom))
      (Representation.coind H.subtype ρ) :=
  Representation.Equiv.mk
    { toFun f := ⟨fun g ↦ f.1 (s * g), fun h g ↦ by
        let u : (MulAut.conj s • H : Subgroup G) := (conjSubgroupEquiv s H).symm h
        have hf := f.2 u (s * g)
        change f.1 ((u : G) * (s * g)) = ρ (conjSubgroupEquiv s H u) (f.1 (s * g)) at hf
        simpa [u, mul_assoc] using hf⟩
      invFun f := ⟨fun g ↦ f.1 (s⁻¹ * g), fun u g ↦ by
        let h : H := conjSubgroupEquiv s H u
        have hf := f.2 h (s⁻¹ * g)
        change f.1 ((h : G) * (s⁻¹ * g)) = ρ h (f.1 (s⁻¹ * g)) at hf
        simpa [h, mul_assoc] using hf⟩
      left_inv f := Subtype.ext <| funext fun g ↦ by simp
      right_inv f := Subtype.ext <| funext fun g ↦ by simp
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun y ↦ by
      change f.1 ((s * y) * g) = f.1 (s * (y * g))
      rw [mul_assoc]

/-- Canonical isomorphism `Ind_{sHs⁻¹}^G ({}^s A) ≅ Ind_H^G A` in `FDRep k G` for any finite-index
subgroup `H ≤ G`, `s : G`, and `A : FDRep k H`, across arbitrary universes `k : Type u` and
`G : Type v`. -/
noncomputable def indFDRepConjIso (s : G) {H : Subgroup G} [H.FiniteIndex] (A : FDRep k H) :
    indFDRep (conjFDRep s A) ≅ indFDRep A := by
  let e : Representation.Equiv (indFDRep (conjFDRep s A)).ρ (indFDRep A).ρ :=
    (FDRep.indFDRepEquivCoind (conjFDRep s A)).trans
      ((coindConjEquiv s H ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ).trans
        (FDRep.indFDRepEquivCoind A).symm)
  exact e.toLinearEquiv.toFDRepIso fun g x ↦
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x

/-- Subgroup conjugation invariance of virtual induction: inducing the conjugated virtual
representation `Res_{c_{s,H}}(x)` from `s H s⁻¹` to `G` equals `Ind_H^G(x)`. -/
@[simp]
theorem repRingInd_conj (s : G) (H : Subgroup G) [H.FiniteIndex] (x : repRing k H) :
    repRingInd k (MulAut.conj s • H) (repRingRes k (conjSubgroupEquiv s H : _ →* H) x) =
      repRingInd k H x := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of A =>
    rw [repRingRes_of, res_obj_eq_conjFDRep, repRingInd_of, repRingInd_of]
    exact SplitK0.of_congr (indFDRepConjIso s A)
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]

end ConjugationAndTransitivity

/-! ### Mackey Summand Homomorphisms and Double-Coset Representative Invariance -/

section MackeyMap

/-- At `s = 1` and `K = H`, the Mackey subgroup `H ⊓ 1 H 1⁻¹ = H` has relative index `1` in `H`. -/
instance instIsFiniteRelIndexMackeySubgroupOneSelf {G : Type v} [Group G] (H : Subgroup G) :
    (mackeySubgroup (1 : G) H H).IsFiniteRelIndex H where
  relIndex_ne_zero := by
    rw [Subgroup.relIndex, mackeySubgroup_subgroupOf_self_of_mem H.one_mem, Subgroup.index_top]
    exact one_ne_zero

/-- For a normal subgroup `H ◁ G`, the Mackey subgroup `H ⊓ s H s⁻¹ = H` has relative index `1` in
`H` at every `s : G`. -/
instance instIsFiniteRelIndexMackeySubgroupSelfOfNormal {G : Type v} [Group G]
    (H : Subgroup G) [H.Normal] (s : G) :
    (mackeySubgroup s H H).IsFiniteRelIndex H where
  relIndex_ne_zero := by
    rw [Subgroup.relIndex, mackeySubgroup_of_normal, inf_idem, Subgroup.subgroupOf_self,
      Subgroup.index_top]
    exact one_ne_zero

/-- **Mackey summand homomorphism** `μ_{H,K,s} : R_k(H) →+ R_k(K)` attached to `s : G` and
subgroups `H, K ≤ G` when the Mackey intersection `mackeySubgroup s H K = K ⊓ s H s⁻¹` has finite
relative index in `K`: pull back along `mackeyToH s H K : y ↦ s⁻¹ y s` and induce up to `K`. -/
noncomputable def repRingMackeySummand (k : Type u) [Field k] {G : Type v} [Group G]
    (H K : Subgroup G) (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K] :
    repRing k H →+ repRing k K :=
  (repRingInd k ((mackeySubgroup s H K).subgroupOf K)).comp
    (repRingRes k (mackeyToH s H K)).toAddMonoidHom

/-- Definitional unfolding of `TauCeti.repRingMackeySummand`. -/
theorem repRingMackeySummand_def (k : Type u) [Field k] {G : Type v} [Group G]
    (H K : Subgroup G) (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K] :
    repRingMackeySummand k H K s =
      (repRingInd k ((mackeySubgroup s H K).subgroupOf K)).comp
        (repRingRes k (mackeyToH s H K)).toAddMonoidHom :=
  (rfl)

/-- Evaluation of `TauCeti.repRingMackeySummand` as restriction along `mackeyToH s H K` followed
by induction from `(mackeySubgroup s H K).subgroupOf K` to `K`. -/
@[grind =]
theorem repRingMackeySummand_apply {k : Type u} [Field k] {G : Type v} [Group G]
    (H K : Subgroup G) (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K] (x : repRing k H) :
    repRingMackeySummand k H K s x =
      repRingInd k ((mackeySubgroup s H K).subgroupOf K) (repRingRes k (mackeyToH s H K) x) :=
  (rfl)

/-- On object classes `[A]` (with `k` and `G` in one universe), `TauCeti.repRingMackeySummand`
computes the class of the module-level `TauCeti.mackeySummand`. -/
@[simp]
theorem repRingMackeySummand_of {k G : Type u} [Field k] [Group G]
    (H K : Subgroup G) (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K] (A : FDRep k H) :
    repRingMackeySummand k H K s (SplitK0.of A) = SplitK0.of (mackeySummand s A) := by
  rw [repRingMackeySummand_apply, repRingRes_of, repRingInd_of,
    mackeySummand_eq_indFDRep_res_conjFDRep]
  have heq : mackeyToH s H K =
      ((conjSubgroupEquiv s H).toMonoidHom.comp (mackeyToConjH s H K)).comp
        (Subgroup.subgroupOfEquivOfLe
          (mackeySubgroup_le_right (s := s) (H := H) (K := K))).toMonoidHom := by
    ext y
    simp [coe_mackeyToH_apply]
  rw [heq, MonoidHom.actionRes_comp, MonoidHom.actionRes_comp, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_obj]
  simp only [MulEquiv.toMonoidHom_eq_coe, res_obj_eq_conjFDRep]

private theorem repRingMackeySummand_congr_elem {k : Type u} [Field k] {G : Type v} [Group G]
    (H K : Subgroup G) {s s' : G} (hs : s = s')
    [(mackeySubgroup s H K).IsFiniteRelIndex K]
    [(mackeySubgroup s' H K).IsFiniteRelIndex K] :
    repRingMackeySummand k H K s = repRingMackeySummand k H K s' := by
  subst hs
  congr!

/-- **Double-coset representative invariance of the Mackey summand homomorphism**: if `s, s' : G`
represent the same `(K, H)`-double coset `K s H = K s' H`, then
`repRingMackeySummand k H K s = repRingMackeySummand k H K s'`. -/
theorem repRingMackeySummand_eq_of_doubleCoset_eq {k : Type u} [Field k] {G : Type v} [Group G]
    (H K : Subgroup G) {s s' : G}
    [(mackeySubgroup s H K).IsFiniteRelIndex K]
    [(mackeySubgroup s' H K).IsFiniteRelIndex K]
    (hss' : DoubleCoset.mk K H s = DoubleCoset.mk K H s') :
    repRingMackeySummand k H K s = repRingMackeySummand k H K s' := by
  obtain ⟨u, hu, h, hh, rfl⟩ := DoubleCoset.eq.mp hss'
  have hM₁ : (mackeySubgroup (s * h) H K).subgroupOf K = (mackeySubgroup s H K).subgroupOf K := by
    have heq : mackeySubgroup (1 * s * h) H K = MulAut.conj (1 : G) • mackeySubgroup s H K :=
      mackeySubgroup_conj K.one_mem hh
    rw [one_mul, conj_one_smul] at heq
    exact congrArg (Subgroup.subgroupOf · K) heq
  have : (mackeySubgroup (s * h) H K).IsFiniteRelIndex K :=
    ⟨by rw [Subgroup.relIndex, hM₁]; exact Subgroup.IsFiniteRelIndex.relIndex_ne_zero⟩
  have hStep₁ : repRingMackeySummand k H K (s * h) = repRingMackeySummand k H K s := by
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [repRingMackeySummand_apply, repRingMackeySummand_apply,
      ← repRingInd_congr hM₁.symm (repRingRes k (mackeyToH (s * h) H K) x),
      ← RingHom.comp_apply, ← repRingRes_comp]
    have hconj : ∀ y : (mackeySubgroup s H K).subgroupOf K,
        ((mackeyToH (s * h) H K).comp (MulEquiv.subgroupCongr hM₁.symm).toMonoidHom) y =
          (⟨h, hh⟩ : H)⁻¹ * mackeyToH s H K y * ((⟨h, hh⟩ : H)⁻¹)⁻¹ := by
      intro y
      ext
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        coe_mackeyToH_apply, MulEquiv.subgroupCongr_apply, Subgroup.coe_mul, InvMemClass.coe_inv,
        inv_inv]
      group
    rw [repRingRes_eq_of_isConjHom hconj]
  set s₁ := s * h
  let uK : K := ⟨u, hu⟩
  have hM₂ : (mackeySubgroup (u * s₁) H K).subgroupOf K =
      MulAut.conj uK • (mackeySubgroup s₁ H K).subgroupOf K := by
    ext y
    rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, mem_conj_smul,
      Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
    refine ⟨fun ⟨_, hy⟩ ↦ ⟨(uK⁻¹ * y * uK).2, ?_⟩, fun ⟨_, hy⟩ ↦ ⟨y.2, ?_⟩⟩
    · simpa [uK, mul_assoc] using hy
    · simpa [uK, mul_assoc] using hy
  have : (mackeySubgroup (u * s₁) H K).IsFiniteRelIndex K :=
    ⟨by
      have hfin : ((mackeySubgroup (u * s₁) H K).subgroupOf K).FiniteIndex :=
        hM₂ ▸ inferInstanceAs (MulAut.conj uK • (mackeySubgroup s₁ H K).subgroupOf K).FiniteIndex
      exact hfin.index_ne_zero⟩
  have hStep₂ : repRingMackeySummand k H K (u * s₁) = repRingMackeySummand k H K s₁ := by
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [repRingMackeySummand_apply, repRingMackeySummand_apply,
      ← repRingInd_congr hM₂.symm (repRingRes k (mackeyToH (u * s₁) H K) x)]
    have hcomp : (mackeyToH (u * s₁) H K).comp (MulEquiv.subgroupCongr hM₂.symm).toMonoidHom =
        (mackeyToH s₁ H K).comp
          (conjSubgroupEquiv uK ((mackeySubgroup s₁ H K).subgroupOf K) : _ →* _) := by
      ext y
      have hcoe : ((conjSubgroupEquiv uK ((mackeySubgroup s₁ H K).subgroupOf K) y : K) : G) =
          u⁻¹ * ((y : K) : G) * u := by
        have h := congrArg Subtype.val
          (coe_conjSubgroupEquiv_apply uK ((mackeySubgroup s₁ H K).subgroupOf K) y)
        simpa only [Subgroup.coe_mul, InvMemClass.coe_inv, uK] using h
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        coe_mackeyToH_apply]
      change (u * s₁)⁻¹ * ((y : K) : G) * (u * s₁) =
        s₁⁻¹ * ((conjSubgroupEquiv uK ((mackeySubgroup s₁ H K).subgroupOf K) y : K) : G) * s₁
      rw [hcoe]
      group
    rw [← RingHom.comp_apply, ← repRingRes_comp, hcomp, repRingRes_comp, RingHom.comp_apply,
      repRingInd_conj]
  exact hStep₁.symm.trans (hStep₂.symm.trans
    (repRingMackeySummand_congr_elem H K (mul_assoc u s h).symm))

/-- Elementwise form of `TauCeti.repRingMackeySummand_eq_of_doubleCoset_eq`. -/
theorem repRingMackeySummand_apply_eq_of_doubleCoset_eq {k : Type u} [Field k]
    {G : Type v} [Group G] (H K : Subgroup G) {s s' : G}
    [(mackeySubgroup s H K).IsFiniteRelIndex K]
    [(mackeySubgroup s' H K).IsFiniteRelIndex K]
    (hss' : DoubleCoset.mk K H s = DoubleCoset.mk K H s') (x : repRing k H) :
    repRingMackeySummand k H K s x = repRingMackeySummand k H K s' x :=
  DFunLike.congr_fun (repRingMackeySummand_eq_of_doubleCoset_eq H K hss') x

/-- For any `s ∈ H`, the self-Mackey summand homomorphism `repRingMackeySummand k H H s` is the
identity on `repRing k H`. -/
theorem repRingMackeySummand_of_mem {k : Type u} [Field k] {G : Type v} [Group G]
    (H : Subgroup G) {s : G} (hs : s ∈ H) [(mackeySubgroup s H H).IsFiniteRelIndex H]
    (x : repRing k H) :
    repRingMackeySummand k H H s x = x := by
  have htop := mackeySubgroup_subgroupOf_self_of_mem hs
  rw [repRingMackeySummand_apply, ← repRingInd_congr htop.symm (repRingRes k (mackeyToH s H H) x),
    ← RingHom.comp_apply, ← repRingRes_comp]
  have hconj : ∀ y : (⊤ : Subgroup H),
      ((mackeyToH s H H).comp (MulEquiv.subgroupCongr htop.symm).toMonoidHom) y =
        (⟨s, hs⟩ : H)⁻¹ * (⊤ : Subgroup H).subtype y * ((⟨s, hs⟩ : H)⁻¹)⁻¹ := by
    intro y
    ext
    simp [coe_mackeyToH_apply]
  rw [repRingRes_eq_of_isConjHom hconj, repRingInd_top_repRingRes]

/-- At the trivial double-coset representative `1 : G` with `K = H`, the Mackey summand
homomorphism is the identity on `repRing k H`. -/
@[simp]
theorem repRingMackeySummand_one_self {k : Type u} [Field k] {G : Type v} [Group G]
    (H : Subgroup G) [(mackeySubgroup (1 : G) H H).IsFiniteRelIndex H] (x : repRing k H) :
    repRingMackeySummand k H H 1 x = x :=
  repRingMackeySummand_of_mem H H.one_mem x

/-- For a normal subgroup `H ◁ G`, the self-Mackey summand homomorphism at `s : G` equals
conjugation restriction along `MulAut.conjNormal s⁻¹ : H ≃* H`. -/
theorem repRingMackeySummand_self_of_normal {k : Type u} [Field k] {G : Type v} [Group G]
    (H : Subgroup G) [H.Normal] (s : G) [(mackeySubgroup s H H).IsFiniteRelIndex H]
    (x : repRing k H) :
    repRingMackeySummand k H H s x =
      repRingRes k ((MulAut.conjNormal s⁻¹ : MulAut H) : H →* H) x := by
  have htop : (mackeySubgroup s H H).subgroupOf H = ⊤ :=
    by rw [mackeySubgroup_of_normal, inf_idem, Subgroup.subgroupOf_self]
  rw [repRingMackeySummand_apply, ← repRingInd_congr htop.symm (repRingRes k (mackeyToH s H H) x),
    ← RingHom.comp_apply, ← repRingRes_comp]
  have heq : (mackeyToH s H H).comp (MulEquiv.subgroupCongr htop.symm).toMonoidHom =
      ((MulAut.conjNormal s⁻¹ : MulAut H) : H →* H).comp (⊤ : Subgroup H).subtype := by
    ext y
    simp [coe_mackeyToH_apply]
  rw [heq, repRingRes_comp, RingHom.comp_apply, repRingInd_top_repRingRes]

end MackeyMap
/-! ### Characteristic-Free Mackey Restriction–Induction Theorem and Clifford Specialization -/

section MackeyDecomposition

section DirectSumBridge

variable {k G : Type u} [Field k] [Group G]

private noncomputable def biproductFinEquivDirectSum (n : ℕ) (Y : Fin n → FDRep k G)
    [HasBiproduct Y] :
    Representation.Equiv (⨁ Y).ρ (Representation.directSum fun i ↦ (Y i).ρ) :=
  let fwd : ((⨁ Y : FDRep k G) : Type u) →ₗ[k] DirectSum (Fin n) (fun i ↦ (Y i : Type u)) :=
    ∑ i : Fin n,
      (DirectSum.lof k (Fin n) (fun j ↦ (Y j : Type u)) i).comp (biproduct.π Y i).hom.hom.hom
  let bwd : DirectSum (Fin n) (fun i ↦ (Y i : Type u)) →ₗ[k] ((⨁ Y : FDRep k G) : Type u) :=
    DirectSum.toModule k (Fin n) ((⨁ Y : FDRep k G) : Type u) fun i ↦ (biproduct.ι Y i).hom.hom.hom
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd bwd
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ by
        dsimp only [fwd, bwd]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
          DirectSum.toModule_lof, LinearMap.sum_apply]
        rw [Finset.sum_eq_single i]
        · have hid : (biproduct.ι Y i ≫ biproduct.π Y i).hom.hom.hom y = y := by
            rw [biproduct.ι_π_self]; rfl
          exact congrArg (DirectSum.lof k (Fin n) (fun j ↦ (Y j : Type u)) i) hid
        · intro j _ hji
          have h0 : (biproduct.ι Y i ≫ biproduct.π Y j).hom.hom.hom y = 0 := by
            rw [biproduct.ι_π_ne _ hji.symm]; rfl
          exact (congrArg (DirectSum.lof k (Fin n) (fun j' ↦ (Y j' : Type u)) j) h0).trans
            (map_zero _)
        · intro hi; exact absurd (Finset.mem_univ i) hi)
      (LinearMap.ext fun x ↦ by
        dsimp only [fwd, bwd]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
          LinearMap.sum_apply, map_sum, DirectSum.toModule_lof]
        have hsum : ∀ s : Finset (Fin n),
            (∑ i ∈ s, biproduct.π Y i ≫ biproduct.ι Y i).hom.hom.hom x =
              ∑ i ∈ s, (biproduct.ι Y i).hom.hom.hom ((biproduct.π Y i).hom.hom.hom x) := fun s ↦
          Finset.induction_on s rfl fun a s ha ih ↦ by
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        have htot : (∑ i : Fin n, biproduct.π Y i ≫ biproduct.ι Y i).hom.hom.hom x = x := by
          rw [biproduct.total (f := Y)]; rfl
        exact (hsum Finset.univ).symm.trans htot))
    fun g ↦ LinearMap.ext fun x ↦ by
      change fwd ((⨁ Y).ρ g x) = (Representation.directSum fun i ↦ (Y i).ρ) g (fwd x)
      dsimp only [fwd]
      simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, map_sum,
        Representation.directSum_apply, DirectSum.lmap_lof]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (DirectSum.lof k (Fin n) _ i) ?_
      exact LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biproduct.π Y i) g) x

private noncomputable def directSumReindexEquiv {I J : Type*} [DecidableEq I] [DecidableEq J]
    (eIJ : I ≃ J) (Y : J → FDRep k G) :
    Representation.Equiv
      (Representation.directSum fun j : J ↦ (Y j).ρ)
      (Representation.directSum fun i : I ↦ (Y (eIJ i)).ρ) :=
  let castLof : ∀ j : J, Y j →ₗ[k] DirectSum I (fun i ↦ (Y (eIJ i) : Type u)) := fun j ↦
    (DirectSum.lof k I (fun i ↦ (Y (eIJ i) : Type u)) (eIJ.symm j)).comp
      (FDRep.isoToLinearEquiv (eqToIso (congrArg Y (eIJ.apply_symm_apply j).symm))).toLinearMap
  let fwd := DirectSum.toModule k J _ castLof
  let bwd := DirectSum.toModule k I _ fun i ↦
    DirectSum.lof k J (fun j ↦ (Y j : Type u)) (eIJ i)
  have hcast_helper : ∀ (i i' : I) (_ : i' = i) (heq : eIJ i = eIJ i') (y : Y (eIJ i)),
      DirectSum.lof k I (fun a ↦ (Y (eIJ a) : Type u)) i'
        (FDRep.isoToLinearEquiv (eqToIso (congrArg Y heq)) y) =
      DirectSum.lof k I (fun a ↦ (Y (eIJ a) : Type u)) i y := by
    rintro i _ rfl _ y; rfl
  have hcast (i : I) (y : Y (eIJ i)) :
      castLof (eIJ i) y = DirectSum.lof k I (fun a ↦ (Y (eIJ a) : Type u)) i y :=
    hcast_helper i (eIJ.symm (eIJ i)) (eIJ.symm_apply_apply i)
      (eIJ.apply_symm_apply (eIJ i)).symm y
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd bwd
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ by simp [fwd, bwd, hcast])
      (DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun y ↦ by
        obtain ⟨i, rfl⟩ := eIJ.surjective j; simp [fwd, bwd, hcast]))
    fun g ↦ DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun y ↦ by
      obtain ⟨i, rfl⟩ := eIJ.surjective j
      change fwd ((Representation.directSum fun a ↦ (Y a).ρ) g
          (DirectSum.lof k J (fun a ↦ (Y a : Type u)) (eIJ i) y)) =
        (Representation.directSum fun a ↦ (Y (eIJ a)).ρ) g
          (fwd (DirectSum.lof k J (fun a ↦ (Y a : Type u)) (eIJ i) y))
      simp [fwd, Representation.directSum_apply, hcast]

private theorem of_eq_sum_of_directSumEquiv {J : Type*} [Fintype J]
    (X : FDRep k G) (Y : J → FDRep k G)
    (e : Representation.Equiv X.ρ (Representation.directSum fun j ↦ (Y j).ρ)) :
    SplitK0.of X = ∑ j : J, SplitK0.of (Y j) := by
  classical
  let : HasFiniteBiproducts (FDRep k G) := hasFiniteBiproducts_of_hasBinaryBiproducts
  let eFin : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let Y' : Fin (Fintype.card J) → FDRep k G := fun i ↦ Y (eFin i)
  let eTot := (e.trans (directSumReindexEquiv eFin Y)).trans
    (biproductFinEquivDirectSum (Fintype.card J) Y').symm
  let iso : X ≅ ⨁ Y' := eTot.toLinearEquiv.toFDRepIso fun g x ↦
    Representation.IntertwiningMap.isIntertwining _ _ eTot.toIntertwiningMap g x
  rw [SplitK0.of_congr iso, SplitK0.of_biproduct]
  exact eFin.sum_comp fun j ↦ SplitK0.of (Y j)

private noncomputable def directSumCongrEquiv {J : Type*} [DecidableEq J]
    {V W : J → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    {ρ : ∀ j, Representation k G (V j)} {σ : ∀ j, Representation k G (W j)}
    (e : ∀ j, Representation.Equiv (ρ j) (σ j)) :
    Representation.Equiv (Representation.directSum ρ) (Representation.directSum σ) :=
  let fwd := DirectSum.lmap fun j ↦ (e j).toLinearMap
  let bwd := DirectSum.lmap fun j ↦ (e j).symm.toLinearMap
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd bwd
      (DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun w ↦ by
        simp [fwd, bwd])
      (DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun v ↦ by
        simp [fwd, bwd]))
    fun g ↦ DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun v ↦ by
      change fwd ((Representation.directSum ρ) g (DirectSum.lof k J V j v)) =
        (Representation.directSum σ) g (fwd (DirectSum.lof k J V j v))
      simp only [fwd, Representation.directSum_apply, DirectSum.lmap_lof,
        Representation.Equiv.coe_toLinearMap]
      exact congrArg (DirectSum.lof k J W j)
        (Representation.IntertwiningMap.isIntertwining _ _ (e j).toIntertwiningMap g v)

private theorem mackeyFDRep_of (H K : Subgroup G) [H.FiniteIndex] (A : FDRep k H)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))] :
    SplitK0.of (Subgroup.resFDRep K (indFDRep A)) =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        SplitK0.of (indFDRep ((Action.res (FGModuleCat k) (mackeyToH D.out H K)).obj A)) := by
  classical
  let A' : Rep.{u} k H := (forget₂ (FDRep k H) (Rep k H)).obj A
  let e₀ : Representation.Equiv (Subgroup.resFDRep K (indFDRep A)).ρ
      (Rep.res K.subtype (Rep.ind H.subtype A')).ρ :=
    Representation.Equiv.mk (indFDRepForgetEquiv A).toLinearEquiv fun u ↦ LinearMap.ext fun x ↦
      Representation.IntertwiningMap.isIntertwining _ _
        (indFDRepForgetEquiv A).toIntertwiningMap (u : G) x
  let e₁ : Representation.Equiv (Rep.res K.subtype (Rep.ind H.subtype A')).ρ
      (Representation.directSum fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
        (Rep.mackeySummand H K D.out A').ρ) :=
    Representation.equivOfIso (Rep.mackeyDecomposition (H := H) (K := K) A')
  let e₂ := directSumCongrEquiv (G := K)
    (ρ := fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      (Rep.mackeySummand H K D.out A').ρ)
    (σ := fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      (indFDRep ((Action.res (FGModuleCat k) (mackeyToH D.out H K)).obj A)).ρ)
    fun D ↦ (indFDRepForgetEquiv ((Action.res (FGModuleCat k) (mackeyToH D.out H K)).obj A)).symm
  exact of_eq_sum_of_directSumEquiv _ _ (e₀.trans (e₁.trans e₂))

end DirectSumBridge
/-- **Characteristic-free Mackey restriction–induction decomposition** on `repRing k K` at the
canonical `Quotient.out` double-coset representatives: for any finite-index subgroup `H ≤ G` and
any subgroup `K ≤ G` over an arbitrary field `k`, restricting `Ind_H^G(x)` to `K` decomposes as the
sum over `K \ G / H` of `repRingMackeySummand k H K D.out x`. -/
theorem repRingRes_repRingInd_mackey_out {k G : Type u} [Field k] [Group G]
    (H K : Subgroup G) [H.FiniteIndex]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))] (x : repRing k H) :
    repRingRes k K.subtype (repRingInd k H x) =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        repRingMackeySummand k H K D.out x := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of A =>
    simp only [repRingInd_of, repRingRes_of, repRingMackeySummand_apply]
    exact mackeyFDRep_of H K A
  | add a b ha hb => rw [map_add, map_add, ha, hb, ← Finset.sum_add_distrib]; simp
  | neg a ha => rw [map_neg, map_neg, ha, ← Finset.sum_neg_distrib]; simp

/-- **Characteristic-free Mackey restriction–induction decomposition** for an arbitrary choice of
double-coset representatives `r : K \ G / H → G` (`∀ D, DoubleCoset.mk K H (r D) = D`). -/
theorem repRingRes_repRingInd_mackey {k G : Type u} [Field k] [Group G]
    (H K : Subgroup G) [H.FiniteIndex]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) (x : repRing k H) :
    repRingRes k K.subtype (repRingInd k H x) =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        repRingMackeySummand k H K (r D) x := by
  rw [repRingRes_repRingInd_mackey_out H K x]
  refine Finset.sum_congr rfl fun D _ ↦
    repRingMackeySummand_apply_eq_of_doubleCoset_eq H K ?_ x
  rw [DoubleCoset.out_eq', hr D]

/-- **Normal-subgroup Clifford decomposition** on `repRing k H` for an arbitrary coset transversal
`r : G ⧸ H → G` (`∀ q, (r q : G ⧸ H) = q`): restricting `Ind_H^G(x)` back to a finite-index normal
subgroup `H ◁ G` equals the sum over `q : G ⧸ H` of the conjugated restrictions
`Res_{MulAut.conjNormal (r q)⁻¹}(x)`. -/
theorem repRingRes_repRingInd_of_normal {k G : Type u} [Field k] [Group G]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] [Fintype (G ⧸ H)]
    (r : G ⧸ H → G) (hr : ∀ q : G ⧸ H, (r q : G ⧸ H) = q) (x : repRing k H) :
    repRingRes k H.subtype (repRingInd k H x) =
      ∑ q : G ⧸ H, repRingRes k ((MulAut.conjNormal (r q)⁻¹ : MulAut H) : H →* H) x := by
  let eDC : DoubleCoset.Quotient (H : Set G) (H : Set G) ≃ G ⧸ H :=
    (PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft H H).trans
      (Subgroup.quotientEquivOfEq (sup_idem H))
  let : Fintype (DoubleCoset.Quotient (H : Set G) (H : Set G)) := Fintype.ofEquiv (G ⧸ H) eDC.symm
  have hrDC : ∀ D : DoubleCoset.Quotient (H : Set G) (H : Set G),
      DoubleCoset.mk H H (r (eDC D)) = D := fun D ↦
    eDC.injective (by simpa [eDC] using hr (eDC D))
  rw [repRingRes_repRingInd_mackey H H (fun D ↦ r (eDC D)) hrDC x]
  simp only [repRingMackeySummand_self_of_normal]
  exact eDC.sum_comp fun q ↦ repRingRes k ((MulAut.conjNormal (r q)⁻¹ : MulAut H) : H →* H) x

/-- Normal-subgroup Clifford decomposition on `repRing k H` specialized to `Quotient.out` coset
representatives. -/
theorem repRingRes_repRingInd_of_normal_out {k G : Type u} [Field k] [Group G]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] [Fintype (G ⧸ H)] (x : repRing k H) :
    repRingRes k H.subtype (repRingInd k H x) =
      ∑ q : G ⧸ H, repRingRes k ((MulAut.conjNormal q.out⁻¹ : MulAut H) : H →* H) x :=
  repRingRes_repRingInd_of_normal H Quotient.out QuotientGroup.out_eq' x

end MackeyDecomposition

/-! ### Mackey Tensor-Product Formula and Non-Normal `S₃` Witness -/

section TensorProductAndWitness

/-- Group homomorphism `mackeyAmbientToH s H K : mackeySubgroup s H K →* H` sending `z ↦ s⁻¹ z s`
directly on the ambient Mackey subgroup `K ⊓ s H s⁻¹ ≤ G`. -/
def mackeyAmbientToH {G : Type v} [Group G] (s : G) (H K : Subgroup G) :
    mackeySubgroup s H K →* H :=
  (conjSubgroupEquiv s H).toMonoidHom.comp (mackeyToConjH s H K)

/-- Definitional unfolding of `TauCeti.mackeyAmbientToH`. -/
theorem mackeyAmbientToH_def {G : Type v} [Group G] (s : G) (H K : Subgroup G) :
    mackeyAmbientToH s H K = (conjSubgroupEquiv s H).toMonoidHom.comp (mackeyToConjH s H K) :=
  (rfl)

/-- Coercion of `TauCeti.mackeyAmbientToH s H K z` to `G` acts by conjugation `s⁻¹ * z * s`. -/
@[simp, grind =]
theorem coe_mackeyAmbientToH_apply {G : Type v} [Group G] (s : G) (H K : Subgroup G)
    (z : mackeySubgroup s H K) :
    (mackeyAmbientToH s H K z : G) = s⁻¹ * (z : G) * s := by
  simp [mackeyAmbientToH]

/-- **Mackey tensor-product formula** in `repRing k G` for an arbitrary choice of double-coset
representatives `r : K \ G / H → G`: for finite-index subgroups `H, K ≤ G`, the product of two
induced virtual classes `(Ind_H^G x) * (Ind_K^G y)` decomposes over `D : K \ G / H` as the sum of
classes induced from `M_{r(D)} = K ⊓ r(D) H r(D)⁻¹` of `Res_{z ↦ r(D)⁻¹ z r(D)}(x) * Res(y)`. -/
theorem repRingInd_mul_repRingInd {k G : Type u} [Field k] [Group G]
    {H K : Subgroup G} [H.FiniteIndex] [K.FiniteIndex]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    (x : repRing k H) (y : repRing k K) :
    repRingInd k H x * repRingInd k K y =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        (have : (mackeySubgroup (r D) H K).FiniteIndex :=
          Subgroup.finiteIndex_of_finiteIndex_subgroupOf (mackeySubgroup (r D) H K) K
        repRingInd k (mackeySubgroup (r D) H K)
          (repRingRes k (mackeyAmbientToH (r D) H K) x *
            repRingRes k (mackeyToK (r D) H K) y)) := by
  rw [mul_comm (repRingInd k H x), ← repRingInd_mul_repRingRes, mul_comm y,
    repRingRes_repRingInd_mackey H K r hr x, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have : (mackeySubgroup (r D) H K).FiniteIndex :=
    Subgroup.finiteIndex_of_finiteIndex_subgroupOf (mackeySubgroup (r D) H K) K
  rw [repRingMackeySummand_apply, ← repRingInd_mul_repRingRes]
  have heq₁ : mackeyToH (r D) H K =
      (mackeyAmbientToH (r D) H K).comp
        (Subgroup.subgroupOfEquivOfLe
          (mackeySubgroup_le_right (s := r D) (H := H) (K := K))).toMonoidHom :=
    MonoidHom.ext fun _ ↦ Subtype.ext (by simp [coe_mackeyToH_apply])
  have heq₂ : ((mackeySubgroup (r D) H K).subgroupOf K).subtype =
      (mackeyToK (r D) H K).comp
        (Subgroup.subgroupOfEquivOfLe
          (mackeySubgroup_le_right (s := r D) (H := H) (K := K))).toMonoidHom :=
    MonoidHom.ext fun z ↦ Subtype.ext (by simp)
  rw [heq₁, heq₂, repRingRes_comp, repRingRes_comp, RingHom.comp_apply, RingHom.comp_apply,
    ← map_mul]
  exact repRingInd_trans mackeySubgroup_le_right _

/-- Mackey tensor-product formula in `repRing k G` specialized to `Quotient.out` double-coset
representatives. -/
theorem repRingInd_mul_repRingInd_out {k G : Type u} [Field k] [Group G]
    {H K : Subgroup G} [H.FiniteIndex] [K.FiniteIndex]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    (x : repRing k H) (y : repRing k K) :
    repRingInd k H x * repRingInd k K y =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        (have : (mackeySubgroup D.out H K).FiniteIndex :=
          Subgroup.finiteIndex_of_finiteIndex_subgroupOf (mackeySubgroup D.out H K) K
        repRingInd k (mackeySubgroup D.out H K)
          (repRingRes k (mackeyAmbientToH D.out H K) x *
            repRingRes k (mackeyToK D.out H K) y)) :=
  repRingInd_mul_repRingInd Quotient.out DoubleCoset.out_eq' x y

/-- The non-normal transposition subgroup `H = ⟨(0 1)⟩ ≤ Equiv.Perm (Fin 3)` of `S₃`. -/
def symThreeTranspositionSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

/-- Definitional unfolding of `TauCeti.symThreeTranspositionSubgroup`. -/
theorem symThreeTranspositionSubgroup_def :
    symThreeTranspositionSubgroup = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
  (rfl)

/-- Membership in `TauCeti.symThreeTranspositionSubgroup` characterizes powers of the
transposition `(0 1)`. -/
@[simp, grind =]
theorem mem_symThreeTranspositionSubgroup_iff {σ : Equiv.Perm (Fin 3)} :
    σ ∈ symThreeTranspositionSubgroup ↔ σ ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
  (Iff.rfl)

/-- `symThreeTranspositionSubgroup` has order `2`. -/
theorem symThreeTranspositionSubgroup_card :
    Nat.card symThreeTranspositionSubgroup = 2 := by
  rw [symThreeTranspositionSubgroup_def, Nat.card_zpowers,
    orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self]) (by decide)]

/-- `symThreeTranspositionSubgroup` has index `3` in `S₃ = Equiv.Perm (Fin 3)`. -/
theorem symThreeTranspositionSubgroup_index :
    symThreeTranspositionSubgroup.index = 3 :=
  index_eq_of_natCard_eq_mul (c := 2) (d := 3) (by decide) symThreeTranspositionSubgroup_card
    (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl)

/-- `symThreeTranspositionSubgroup` is not normal in `Equiv.Perm (Fin 3)`. -/
theorem symThreeTranspositionSubgroup_not_normal :
    ¬ symThreeTranspositionSubgroup.Normal := by
  intro hN
  have hmem : finRotate 3 * Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹ ∈
      symThreeTranspositionSubgroup := by
    rw [symThreeTranspositionSubgroup_def]
    exact hN.conj_mem _ (Subgroup.mem_zpowers _) (finRotate 3)
  have hfix : symThreeTranspositionSubgroup ≤
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    rw [symThreeTranspositionSubgroup_def, Subgroup.zpowers_le]; decide
  have hmove : finRotate 3 * Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹ ∉
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    rw [MulAction.mem_stabilizer_iff]; decide
  exact hmove (hfix hmem)

private theorem exists_symThreeTransposition_doubleCosets :
    ∃ s : Equiv.Perm (Fin 3),
      mackeySubgroup s symThreeTranspositionSubgroup symThreeTranspositionSubgroup = ⊥ ∧
      DoubleCoset.mk symThreeTranspositionSubgroup symThreeTranspositionSubgroup 1 ≠
        DoubleCoset.mk symThreeTranspositionSubgroup symThreeTranspositionSubgroup s ∧
      ∀ D : DoubleCoset.Quotient
          (symThreeTranspositionSubgroup : Set (Equiv.Perm (Fin 3)))
          (symThreeTranspositionSubgroup : Set (Equiv.Perm (Fin 3))),
        D = DoubleCoset.mk symThreeTranspositionSubgroup symThreeTranspositionSubgroup 1 ∨
          D = DoubleCoset.mk symThreeTranspositionSubgroup symThreeTranspositionSubgroup s := by
  classical
  let H := symThreeTranspositionSubgroup
  let Q := DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin 3))) (H : Set (Equiv.Perm (Fin 3)))
  let := Fintype.ofFinite Q
  have hsum : ∑ D : Q, (mackeySubgroup D.out H H).relIndex H = 3 :=
    (index_eq_sum_relIndex_mackeySubgroup H H).symm.trans symThreeTranspositionSubgroup_index
  have hpos : ∀ D : Q, 1 ≤ (mackeySubgroup D.out H H).relIndex H := fun _ ↦
    Nat.pos_of_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
  obtain ⟨s, hsH, hbot⟩ := exists_notMem_mackeySubgroup_eq_bot_of_prime_card_of_not_normal
    (symThreeTranspositionSubgroup_card ▸ Nat.prime_two) symThreeTranspositionSubgroup_not_normal
  let D₀ : Q := DoubleCoset.mk H H 1
  let D₁ : Q := DoubleCoset.mk H H s
  have hne : D₀ ≠ D₁ := fun heq ↦ by
    obtain ⟨u, hu, v, hv, hs_eq⟩ := DoubleCoset.eq.mp heq
    rw [mul_one] at hs_eq
    exact hsH (hs_eq ▸ H.mul_mem hu hv)
  have hrel₀ : (mackeySubgroup D₀.out H H).relIndex H = 1 := by
    obtain ⟨u, hu, v, hv, hout⟩ := DoubleCoset.mk_out_eq_mul H H 1
    rw [hout, relIndex_mackeySubgroup_conj hu hv, mackeySubgroup_of_mem H.one_mem, inf_idem,
      Subgroup.relIndex_self]
  have hrel₁ : (mackeySubgroup D₁.out H H).relIndex H = 2 := by
    obtain ⟨u, hu, v, hv, hout⟩ := DoubleCoset.mk_out_eq_mul H H s
    rw [hout, relIndex_mackeySubgroup_conj hu hv, hbot, Subgroup.relIndex,
      Subgroup.bot_subgroupOf, Subgroup.index_bot]
    exact symThreeTranspositionSubgroup_card
  refine ⟨s, hbot, hne, fun D ↦ ?_⟩
  by_contra hD
  push Not at hD
  have h0D : D₀ ≠ D := Ne.symm hD.1
  have h1D : D₁ ≠ D := Ne.symm hD.2
  have hle := Finset.sum_le_sum_of_subset
    (f := fun x : Q ↦ (mackeySubgroup x.out H H).relIndex H)
    (Finset.subset_univ ({D₀, D₁, D} : Finset Q))
  rw [Finset.sum_insert (by simp [hne, h0D]), Finset.sum_pair h1D, hrel₀, hrel₁, hsum] at hle
  have hge := hpos D
  omega

/-- The double-coset space `H \ S₃ / H` for `H = symThreeTranspositionSubgroup` has cardinality `2`
(strictly smaller than `[S₃ : H] = 3`), separating the general Mackey double-coset decomposition
from the normal-subgroup Clifford formula. -/
theorem symThreeTranspositionSubgroup_doubleCoset_card :
    Nat.card (DoubleCoset.Quotient
      (symThreeTranspositionSubgroup : Set (Equiv.Perm (Fin 3)))
      (symThreeTranspositionSubgroup : Set (Equiv.Perm (Fin 3)))) = 2 := by
  classical
  let H := symThreeTranspositionSubgroup
  let Q := DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin 3))) (H : Set (Equiv.Perm (Fin 3)))
  let := Fintype.ofFinite Q
  obtain ⟨s, _, hne, hexh⟩ := exists_symThreeTransposition_doubleCosets
  have huniv : (Finset.univ : Finset Q) = {DoubleCoset.mk H H 1, DoubleCoset.mk H H s} :=
    by ext D; simpa using hexh D
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]

private def subgroupComapMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₂) : H.comap e.toMonoidHom ≃* H where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp [Subgroup.mem_comap, y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.1 x₂.1)

private noncomputable def coindMulEquiv {R : Type u} [CommRing R] {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] {V : Type*} [AddCommGroup V] [Module R V]
    (e : G₁ ≃* G₂) (H : Subgroup G₂) (ρ : Representation R H V) :
    Representation.Equiv
      ((Representation.coind H.subtype ρ).comp e.toMonoidHom)
      (Representation.coind (H.comap e.toMonoidHom).subtype
        (ρ.comp (subgroupComapMulEquiv e H).toMonoidHom)) :=
  Representation.Equiv.mk
    { toFun f := ⟨fun g₁ ↦ f.1 (e g₁), fun h₁ g₁ ↦ by
        have hf := f.2 (subgroupComapMulEquiv e H h₁) (e g₁)
        change f.1 (e h₁.1 * e g₁) = ρ (subgroupComapMulEquiv e H h₁) (f.1 (e g₁)) at hf
        change f.1 (e (h₁.1 * g₁)) = ρ (subgroupComapMulEquiv e H h₁) (f.1 (e g₁))
        rwa [map_mul]⟩
      invFun f := ⟨fun g₂ ↦ f.1 (e.symm g₂), fun h₂ g₂ ↦ by
        let h₁ := (subgroupComapMulEquiv e H).symm h₂
        have hf := f.2 h₁ (e.symm g₂)
        change f.1 (e.symm h₂.1 * e.symm g₂) =
          ρ (subgroupComapMulEquiv e H h₁) (f.1 (e.symm g₂)) at hf
        rw [← map_mul, MulEquiv.apply_symm_apply] at hf
        exact hf⟩
      left_inv f := Subtype.ext <| funext fun g₂ ↦ by simp
      right_inv f := Subtype.ext <| funext fun g₁ ↦ by simp
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    fun g₁ ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun x₁ ↦ by
      change f.1 (e x₁ * e g₁) = f.1 (e (x₁ * g₁))
      rw [map_mul]

private theorem repRingRes_mulEquiv_repRingInd {k : Type u} [Field k] {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (H : Subgroup G₂) [H.FiniteIndex]
    [(H.comap e.toMonoidHom).FiniteIndex] (x : repRing k H) :
    repRingRes k e.toMonoidHom (repRingInd k H x) =
      repRingInd k (H.comap e.toMonoidHom)
        (repRingRes k (subgroupComapMulEquiv e H).toMonoidHom x) := by
  induction x using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of A =>
    rw [repRingInd_of, repRingRes_of, repRingRes_of, repRingInd_of]
    let A' := (Action.res (FGModuleCat k) (subgroupComapMulEquiv e H).toMonoidHom).obj A
    let B : FDRep k G₁ := (Action.res (FGModuleCat k) e.toMonoidHom).obj (indFDRep A)
    let e₁ : Representation.Equiv B.ρ
        ((Representation.coind H.subtype ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ).comp
          e.toMonoidHom) :=
      Representation.Equiv.mk (FDRep.indFDRepEquivCoind A).toLinearEquiv fun g₁ ↦
        LinearMap.ext fun v ↦
          Representation.IntertwiningMap.isIntertwining _ _
            (FDRep.indFDRepEquivCoind A).toIntertwiningMap (e g₁) v
    let eqv := e₁.trans ((coindMulEquiv e H ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ).trans
      (FDRep.indFDRepEquivCoind A').symm)
    exact SplitK0.of_congr (eqv.toLinearEquiv.toFDRepIso fun g₁ v ↦
      Representation.IntertwiningMap.isIntertwining _ _ eqv.toIntertwiningMap g₁ v)
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | neg a ha => rw [map_neg, map_neg, map_neg, map_neg, ha]

/-- **Non-normal Mackey decomposition witness on `S₃`** over any field `k : Type u`: for the
transposition subgroup `H = symThreeTranspositionSubgroup ≤ Equiv.Perm (Fin 3)`, restricting the
permutation class `Ind_H^{S₃} 1` back to `H` splits as `1 + Ind_⊥^H 1` in `repRing k H`. -/
theorem repRingRes_repRingInd_symThreeTransposition_one (k : Type u) [Field k] :
    repRingRes k symThreeTranspositionSubgroup.subtype
        (repRingInd k symThreeTranspositionSubgroup 1) =
      1 + repRingInd k (⊥ : Subgroup symThreeTranspositionSubgroup) 1 := by
  classical
  let G₀ := Equiv.Perm (Fin 3)
  let G' : Type u := ULift.{u} G₀
  let eG : G' ≃* G₀ := MulEquiv.ulift
  let H := symThreeTranspositionSubgroup
  let H' : Subgroup G' := H.comap eG.toMonoidHom
  let eH : H' ≃* H := subgroupComapMulEquiv eG H
  have : H'.FiniteIndex :=
    ⟨by rw [Subgroup.index_comap_of_surjective H eG.surjective]
        exact Subgroup.FiniteIndex.index_ne_zero⟩
  let Q' := DoubleCoset.Quotient (H' : Set G') (H' : Set G')
  let := Fintype.ofFinite Q'
  obtain ⟨s, hbot, hne, hexh⟩ := exists_symThreeTransposition_doubleCosets
  let s' : G' := eG.symm s
  let D₀' : Q' := DoubleCoset.mk H' H' 1
  let D₁' : Q' := DoubleCoset.mk H' H' s'
  have hne' : D₀' ≠ D₁' := fun heq ↦ hne <| by
    obtain ⟨u, hu, v, hv, hs_eq⟩ := DoubleCoset.eq.mp heq
    refine DoubleCoset.eq.mpr ⟨eG u, hu, eG v, hv, ?_⟩
    simpa [s'] using congrArg eG hs_eq
  have huniv' : (Finset.univ : Finset Q') = {D₀', D₁'} := by
    ext D'
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn' D' fun g' ↦ ?_
    have hmk (a' : G') (ha : DoubleCoset.mk H H (eG a') = DoubleCoset.mk H H (eG g')) :
        DoubleCoset.mk H' H' g' = DoubleCoset.mk H' H' a' := by
      obtain ⟨u, hu, v, hv, hg⟩ := DoubleCoset.eq.mp ha
      exact (DoubleCoset.eq.mpr ⟨eG.symm u, by simpa [H'], eG.symm v, by simpa [H'],
        eG.injective (by simpa using hg)⟩).symm
    rcases hexh (DoubleCoset.mk H H (eG g')) with h0 | h1
    · exact Or.inl (hmk 1 (by simpa using h0.symm))
    · exact Or.inr (hmk s' (by simpa [s'] using h1.symm))
  have hsubBot' : (mackeySubgroup s' H' H').subgroupOf H' = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ by
      rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff] at hx
      have hx₂ : eG (s'⁻¹ * x.1 * s') ∈ H := Subgroup.mem_comap.mp hx.2
      have hm : eG x.1 ∈ mackeySubgroup s H H :=
        mem_mackeySubgroup_iff.mpr ⟨Subgroup.mem_comap.mp hx.1, by simpa [s'] using hx₂⟩
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subgroup.mem_bot.mpr (Subtype.ext (eG.injective (by simpa using hm)))
  have hcalc : repRingRes k H'.subtype (repRingInd k H' (1 : repRing k H')) =
      1 + repRingInd k (⊥ : Subgroup H') 1 := by
    rw [repRingRes_repRingInd_mackey_out H' H' (1 : repRing k H')]
    change ∑ D' ∈ (Finset.univ : Finset Q'), repRingMackeySummand k H' H' D'.out 1 = _
    rw [huniv', Finset.sum_pair hne']
    have h0 : repRingMackeySummand k H' H' D₀'.out (1 : repRing k H') = 1 := by
      rw [repRingMackeySummand_apply_eq_of_doubleCoset_eq H' H' (DoubleCoset.out_eq' D₀') 1,
        repRingMackeySummand_one_self]
    have h1 : repRingMackeySummand k H' H' D₁'.out (1 : repRing k H') =
        repRingInd k (⊥ : Subgroup H') 1 := by
      rw [repRingMackeySummand_apply_eq_of_doubleCoset_eq H' H' (DoubleCoset.out_eq' D₁') 1,
        repRingMackeySummand_apply, map_one, ← repRingInd_congr hsubBot'.symm 1, map_one]
    rw [h0, h1]
  apply (repRingResEquiv (k := k) eH).injective
  rw [map_add, map_one (repRingResEquiv (k := k) eH), repRingResEquiv_apply,
    repRingResEquiv_apply, ← RingHom.comp_apply, ← repRingRes_comp]
  have hcomm : H.subtype.comp eH.toMonoidHom = eG.toMonoidHom.comp H'.subtype := rfl
  rw [hcomm, repRingRes_comp, RingHom.comp_apply, repRingRes_mulEquiv_repRingInd eG H 1,
    map_one (repRingRes k eH.toMonoidHom), hcalc]
  refine congrArg (1 + ·) ?_
  have hbotComap : (⊥ : Subgroup H).comap eH.toMonoidHom = ⊥ := by ext; simp
  have : ((⊥ : Subgroup H).comap eH.toMonoidHom).FiniteIndex := hbotComap.symm ▸ inferInstance
  rw [repRingRes_mulEquiv_repRingInd eH (⊥ : Subgroup H) 1,
    map_one (repRingRes k (subgroupComapMulEquiv eH (⊥ : Subgroup H)).toMonoidHom),
    ← repRingInd_congr hbotComap.symm 1,
    map_one (repRingRes k (MulEquiv.subgroupCongr hbotComap.symm).toMonoidHom)]

/-- Concrete non-vacuity witness: over any field `k`, the representation ring `repRing k S₃` is
nontrivial and `Res_H^{S₃}(Ind_H^{S₃} 1) ≠ 1` in `repRing k H`. -/
theorem nontrivial_repRing_symThree_and_mackey_ne_one (k : Type u) [Field k] :
    Nontrivial (repRing k (Equiv.Perm (Fin 3))) ∧
      repRingRes k symThreeTranspositionSubgroup.subtype
        (repRingInd k symThreeTranspositionSubgroup 1) ≠ 1 := by
  refine ⟨inferInstance, ?_⟩
  rw [repRingRes_repRingInd_symThreeTransposition_one]
  intro h
  have hr := congrArg (repRingRank k symThreeTranspositionSubgroup) h
  rw [map_add, map_one, repRingRank_repRingInd, map_one, mul_one, Subgroup.index_bot,
    symThreeTranspositionSubgroup_card] at hr
  exact (by decide : (1 : ℤ) + ((2 : ℕ) : ℤ) ≠ 1) hr

end TensorProductAndWitness

end TauCeti
