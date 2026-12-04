module

public import PaperLib.GroupTheory.FarrellCohomology.PNormal
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic

import PaperLib.GroupTheory.FarrellCohomology.ExtensionHomology
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.BigOperators.RightInverse
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction

/-!
# Mackey's Formula and Mod-$p$ Swan's Theorem for $p$-Normal Groups

This module formalizes:
1. Strong closure of the Sylow center $Z(P)$ in $P$ with respect to a $p$-normal finite group $G$.
2. The Mackey double-coset formula for restriction after corestriction in ordinary group cohomology
   (`groupCohomology.corestriction_mackey`) in every degree `n : ℕ`.
3. Mod-$p$ Swan's Theorem (Grün–Swan): for a $p$-normal finite group $G$, a Sylow $p$-subgroup $P$,
   and $N = N_G(Z(P))$, restriction and corestriction are isomorphisms on mod $p$ cohomology and
   homology in all degrees.

## Main declarations

* `Group.IsPNormal.stronglyClosed_center`: strong closure of $Z(P)$ in $P$ wrt $G$.
* `groupCohomology.mackeyResHom`, `groupCohomology.mackeyTerm`,
  `groupCohomology.corestriction_mackey`, `groupCohomology.mackeyTerm_eq_of_mk_eq`,
  `groupCohomology.mackeyTerm_self_one`:
  Mackey's double-coset formula in all degrees of group cohomology.
* `Group.IsPNormal.isIso_res_normalizer_center_zmod`,
  `Group.IsPNormal.isIso_corestriction_normalizer_center_zmod`,
  `Group.isIso_groupHomology_map_zmod_of_finrank_eq`,
  `Group.isIso_groupHomology_map_zmod_of_isIso_res`,
  `Group.IsPNormal.isIso_map_normalizer_center_groupHomology_zmod`:
  mod $p$ cohomology and homology forms of Swan's theorem.
-/

public section

open CategoryTheory Limits Rep Representation
open scoped Pointwise

universe u

/-! ### 1. Strong closure of `Z(P)` in `P` with respect to a `p`-normal group `G` -/

namespace Group

section StrongClosure

variable {p : ℕ} {G : Type*} [Group G] [Fact p.Prime] [Finite (Sylow p G)]

/-- **Strong closure of `Z(P)` in `P` with respect to `G`**: in a `p`-normal group `G` with
`p` prime and finitely many Sylow `p`-subgroups, whenever `u ∈ Z(P)` has a `G`-conjugate
`g * u * g⁻¹ ∈ P`, that conjugate already lies in `Z(P)`. -/
theorem IsPNormal.stronglyClosed_center (hG : IsPNormal p G) (P : Sylow p G) {g u : G}
    (hu : u ∈ (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype)
    (hgu : g * u * g⁻¹ ∈ (P : Subgroup G)) :
    g * u * g⁻¹ ∈ (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype := by
  have hgu' : (g⁻¹)⁻¹ * u * g⁻¹ ∈ (P : Subgroup G) := by simpa only [inv_inv] using hgu
  obtain ⟨n, hn, heq⟩ := hG.exists_conj_eq_of_mem_center P hu hgu'
  have hmem : n⁻¹ * u * n ∈ (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype := by
    have hnorm := Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.inv_mem _ hn)
    have h1 : n⁻¹ * u * n ∈
        ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype).map
          (MulAut.conj n⁻¹ : G →* G) :=
      Subgroup.mem_map.mpr ⟨u, hu, by simp⟩
    rwa [hnorm] at h1
  rw [inv_inv] at heq
  rwa [heq]

end StrongClosure

end Group

/-! ### 2. Mackey double-coset formula in ordinary group cohomology -/

namespace groupCohomology

section Mackey

variable {k G : Type u} [CommRing k] [Group G]

/-- The compatible coefficient morphism `Res(mackeyToH s U V)(Res_U A) ⟶ Res_{V ⊓ sUs⁻¹}(Res_V A)`
acting on `A` by `a ↦ A.ρ s a`. -/
noncomputable def mackeyResHom (U V : Subgroup G) (A : Rep.{u} k G) (s : G) :
    Rep.res (TauCeti.mackeyToH s U V) (Rep.res U.subtype A) ⟶
      Rep.res ((TauCeti.mackeySubgroup s U V).subgroupOf V).subtype (Rep.res V.subtype A) :=
  Rep.ofHom ⟨A.ρ s, fun y ↦ by
    ext a
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, TauCeti.coe_mackeyToH_apply, ← Rep.ρ_mul]
    congr 2
    group⟩

/-- Defining expression for `groupCohomology.mackeyResHom`. -/
theorem mackeyResHom_def (U V : Subgroup G) (A : Rep.{u} k G) (s : G) :
    mackeyResHom U V A s =
      Rep.ofHom ⟨A.ρ s, fun y ↦ by
        ext a
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, TauCeti.coe_mackeyToH_apply,
          ← Rep.ρ_mul]
        congr 2
        group⟩ := (rfl)

@[simp, grind =]
theorem mackeyResHom_hom_apply (U V : Subgroup G) (A : Rep.{u} k G) (s : G) (a : A) :
    (dsimp% only ((mackeyResHom U V A s).hom a)) = A.ρ s a := (rfl)

/-- **One summand of the Mackey double-coset formula** in group cohomology:
`cor^V_{V ⊓ sUs⁻¹} ∘ (s)_* ∘ res : Hⁿ(U, Res_U A) ⟶ Hⁿ(V, Res_V A)`. -/
noncomputable def mackeyTerm (U V : Subgroup G) [U.FiniteIndex] (A : Rep.{u} k G) (s : G) (n : ℕ) :
    groupCohomology (Rep.res U.subtype A) n ⟶ groupCohomology (Rep.res V.subtype A) n :=
  map (TauCeti.mackeyToH s U V) (mackeyResHom U V A s) n ≫
    TauCeti.groupCohomology.corestriction ((TauCeti.mackeySubgroup s U V).subgroupOf V)
      (Rep.res V.subtype A) n

/-- Defining factorization of `groupCohomology.mackeyTerm`. -/
theorem mackeyTerm_def (U V : Subgroup G) [U.FiniteIndex] (A : Rep.{u} k G) (s : G) (n : ℕ) :
    mackeyTerm U V A s n =
      map (TauCeti.mackeyToH s U V) (mackeyResHom U V A s) n ≫
        TauCeti.groupCohomology.corestriction ((TauCeti.mackeySubgroup s U V).subgroupOf V)
          (Rep.res V.subtype A) n := (rfl)

section MackeyProof

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex Classical.propDecidable

variable (U V : Subgroup G) (A : Rep.{u} k G)

/-- Conjugation-restriction of coinduced modules
`Coind_U^G (Res_U A) ⟶ Coind_{V ⊓ sUs⁻¹}^V (Res_V A)` sending `Φ` to `v ↦ A.ρ s (Φ (s⁻¹ * v))`. -/
private noncomputable def coindMackeyRestrict (s : G) :
    Rep.res V.subtype (Rep.coind U.subtype (Rep.res U.subtype A)) ⟶
      Rep.coind ((TauCeti.mackeySubgroup s U V).subgroupOf V).subtype
        (Rep.res ((TauCeti.mackeySubgroup s U V).subgroupOf V).subtype (Rep.res V.subtype A)) :=
  Rep.ofHom
    { toFun := fun Φ ↦
        ⟨fun v : V ↦ A.ρ s (Φ.1 (s⁻¹ * (v : G))), fun w v ↦ by
          change A.ρ s (Φ.1 (s⁻¹ * (((w : V) : G) * (v : G)))) =
            A.ρ ((w : V) : G) (A.ρ s (Φ.1 (s⁻¹ * (v : G))))
          have hw : s⁻¹ * ((w : V) : G) * s ∈ U :=
            (TauCeti.mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp w.2)).2
          have hmul : s⁻¹ * (((w : V) : G) * (v : G)) =
              (s⁻¹ * ((w : V) : G) * s) * (s⁻¹ * (v : G)) := by group
          rw [hmul]
          have hΦ := Φ.2 ⟨s⁻¹ * ((w : V) : G) * s, hw⟩ (s⁻¹ * (v : G))
          simp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype] at hΦ
          rw [hΦ, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
          congr 2
          group⟩
      map_add' := fun Φ Ψ ↦ Subtype.ext <| funext fun v ↦ by simp [map_add]
      map_smul' := fun r Φ ↦ Subtype.ext <| funext fun v ↦ by simp [map_smul]
      isIntertwining' := fun v₀ ↦ LinearMap.ext fun Φ ↦ Subtype.ext <| funext fun v ↦ by
        change A.ρ s (Φ.1 ((s⁻¹ * (v : G)) * (v₀ : G))) =
          A.ρ s (Φ.1 (s⁻¹ * ((v : G) * (v₀ : G))))
        rw [mul_assoc] }

private theorem coindMackeyRestrict_apply_coe (s : G)
    (Φ : Rep.coind U.subtype (Rep.res U.subtype A)) (v : V) :
    ((coindMackeyRestrict U V A s).hom Φ).1 v = A.ρ s (Φ.1 (s⁻¹ * (v : G))) := rfl

variable [U.FiniteIndex]

/-- The `G`-equivariant map `Coind_U^G (Res_U A) ⟶ Coind_V^G (Res_V A)` attached to `s : G`,
adjoint to `coindMackeyRestrict` followed by the `V`-trace from `V ⊓ sUs⁻¹`. -/
private noncomputable def mackeyCoindMap (s : G) :
    Rep.coind U.subtype (Rep.res U.subtype A) ⟶ Rep.coind V.subtype (Rep.res V.subtype A) := by
  classical
  exact Rep.resCoindToHom V.subtype _ (Rep.res V.subtype A)
    (coindMackeyRestrict U V A s ≫
      (Rep.coindResAdjunction.{u, u, u} k
        ((TauCeti.mackeySubgroup s U V).subgroupOf V)).counit.app (Rep.res V.subtype A))

private theorem mackeyCoindMap_hom_apply_coe (s : G)
    (Φ : Rep.coind U.subtype (Rep.res U.subtype A)) (x : G) :
    ((mackeyCoindMap U V A s).hom Φ).1 x =
      ∑ q : Quotient (QuotientGroup.rightRel ((TauCeti.mackeySubgroup s U V).subgroupOf V)),
        A.ρ ((q.out : V) : G)⁻¹ (A.ρ s (Φ.1 (s⁻¹ * (((q.out : V) : G) * x)))) := by
  classical
  let W : Subgroup V := (TauCeti.mackeySubgroup s U V).subgroupOf V
  let f : Rep.res V.subtype (Rep.coind U.subtype (Rep.res U.subtype A)) ⟶ Rep.res V.subtype A :=
    coindMackeyRestrict U V A s ≫
      (Rep.coindResAdjunction.{u, u, u} k W).counit.app (Rep.res V.subtype A)
  have h1 : ((mackeyCoindMap U V A s).hom Φ).1 x =
      f.hom ((Rep.coind U.subtype (Rep.res U.subtype A)).ρ x Φ) := rfl
  rw [h1, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Subgroup.coindResAdjunction_counit_app_hom_apply (S := W) (A := Rep.res V.subtype A)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coindMackeyRestrict_apply_coe]
  simp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype, InvMemClass.coe_inv]
  change A.ρ ((q.out : V) : G)⁻¹ (A.ρ s (Φ.1 (s⁻¹ * ((q.out : V) : G) * x))) = _
  rw [mul_assoc]

/-- **Shapiro's isomorphism intertwines each Mackey summand with `mackeyCoindMap`**. -/
private theorem coindIso_hom_comp_mackeyTerm (s : G) (n : ℕ) :
    (coindIso (Rep.res U.subtype A) n).hom ≫ mackeyTerm U V A s n =
      map (MonoidHom.id G) (mackeyCoindMap U V A s) n ≫ (coindIso (Rep.res V.subtype A) n).hom := by
  classical
  let W : Subgroup V := (TauCeti.mackeySubgroup s U V).subgroupOf V
  have h1 : (coindIso (Rep.res U.subtype A) n).hom ≫
        map (TauCeti.mackeyToH s U V) (mackeyResHom U V A s) n =
      map V.subtype (coindMackeyRestrict U V A s) n ≫
        (coindIso (Rep.res W.subtype (Rep.res V.subtype A)) n).hom := by
    rw [TauCeti.groupCohomology.coindIso_hom.{u}, TauCeti.groupCohomology.coindIso_hom.{u},
      ← map_comp, ← map_comp]
    refine map_eq_of_conj (A := Rep.coind U.subtype (Rep.res U.subtype A))
      (B := Rep.res W.subtype (Rep.res V.subtype A)) s (fun y ↦ TauCeti.coe_mackeyToH_apply s U V y)
      (fun Φ ↦ ?_) n
    change A.ρ s (Φ.1 1) =
      A.ρ s (((Rep.coind U.subtype (Rep.res U.subtype A)).ρ s Φ).1 (s⁻¹ * 1))
    rw [mul_one, Representation.coind_apply_coe_apply, inv_mul_cancel]
  have hrhs : map (MonoidHom.id G) (mackeyCoindMap U V A s) n ≫
        (coindIso (Rep.res V.subtype A) n).hom =
      map V.subtype (coindMackeyRestrict U V A s ≫
        (Rep.coindResAdjunction.{u, u, u} k W).counit.app (Rep.res V.subtype A)) n := by
    change map (MonoidHom.id G) (Rep.resCoindToHom V.subtype _ (Rep.res V.subtype A) _) n ≫
      (coindIso (Rep.res V.subtype A) n).hom = _
    exact TauCeti.groupCohomology.map_resCoindToHom_comp_coindIso_hom V (Rep.res V.subtype A) _ n
  rw [mackeyTerm_def, ← Category.assoc, h1, Category.assoc,
    TauCeti.groupCohomology.coindIso_hom_comp_corestriction W (Rep.res V.subtype A) n,
    hrhs, ← map_comp]
  rfl

/-- **The Mackey identity on coinduced modules**: `trace_U ≫ unit_V = ∑_D mackeyCoindMap (r D)`. -/
private theorem counit_comp_unit_eq_sum_mackeyCoindMap
    [Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G))]
    (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk V U (r D) = D) :
    (Rep.coindResAdjunction.{u, u, u} k U).counit.app A ≫
        (Rep.resCoindAdjunction.{u} k V.subtype).unit.app A =
      ∑ D, mackeyCoindMap U V A (r D) := by
  classical
  let _ : ∀ D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      Fintype (V ⧸ (TauCeti.mackeySubgroup (r D) U V).subgroupOf V) := fun _ ↦ inferInstance
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun Φ ↦
    Subtype.ext <| funext fun x ↦ ?_
  let ev : (Rep.coind U.subtype (Rep.res U.subtype A) ⟶
      Rep.coind V.subtype (Rep.res V.subtype A)) →+ A :=
    AddMonoidHom.mk' (fun f ↦ (f.hom Φ).1 x) fun _ _ ↦ rfl
  have hRHS : ((∑ D, mackeyCoindMap U V A (r D)).hom.toLinearMap Φ).1 x =
      ∑ D, ((mackeyCoindMap U V A (r D)).hom Φ).1 x := map_sum ev _ _
  rw [hRHS]
  have hF_wd : ∀ g₁ g₂ : G, (QuotientGroup.mk g₁ : G ⧸ U) = QuotientGroup.mk g₂ →
      A.ρ g₁ (Φ.1 (g₁⁻¹ * x)) = A.ρ g₂ (Φ.1 (g₂⁻¹ * x)) := by
    intro g₁ g₂ h12
    have hu : g₁⁻¹ * g₂ ∈ U := QuotientGroup.eq.mp h12
    rw [show g₂⁻¹ * x = (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x) by group]
    have hΦ := Φ.2 ⟨(g₁⁻¹ * g₂)⁻¹, U.inv_mem hu⟩ (g₁⁻¹ * x)
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hΦ
    rw [hΦ, ← mul_apply_eq_comp, ← map_mul]; congr 2; group
  trans ∑ q : G ⧸ U, A.ρ q.out (Φ.1 (q.out⁻¹ * x))
  · let counitU := (Rep.coindResAdjunction.{u, u, u} k U).counit.app A
    change A.ρ x (counitU.hom Φ) = _
    have heq : A.ρ x (counitU.hom Φ) =
        ∑ q : Quotient (QuotientGroup.rightRel U), A.ρ q.out⁻¹ (Φ.1 (q.out * x)) := by
      have hcomm := Rep.hom_comm_apply counitU x Φ
      change counitU.hom ((Rep.coind U.subtype (Rep.res U.subtype A)).ρ x Φ) =
        A.ρ x (counitU.hom Φ) at hcomm
      rw [← hcomm]
      exact Subgroup.coindResAdjunction_counit_app_hom_apply U A
        ((Rep.coind U.subtype (Rep.res U.subtype A)).ρ x Φ)
    rw [heq]
    refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel U) _ _ fun q ↦ ?_
    simpa only [inv_inv] using hF_wd q.out⁻¹ _ (by
      rw [QuotientGroup.out_eq', ← QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply])
  · rw [TauCeti.sum_mackeyQuotientEquiv U V r hr]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [mackeyCoindMap_hom_apply_coe]
    let W : Subgroup V := (TauCeti.mackeySubgroup (r D) U V).subgroupOf V
    symm
    refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel W) _ _ fun q ↦ ?_
    let u : V ⧸ W := QuotientGroup.quotientRightRelEquivQuotientLeftRel W q
    have hcos : (QuotientGroup.mk (((q.out : V) : G)⁻¹ * r D) : G ⧸ U) =
        QuotientGroup.mk (TauCeti.mackeyQuotientEquiv U V r hr ⟨D, u⟩).out := by
      rw [QuotientGroup.out_eq', TauCeti.mackeyQuotientEquiv_apply, TauCeti.mackeyCoset_out]
      have h1 := congrArg (TauCeti.mackeyCoset (r D) U V) (show (QuotientGroup.mk q.out⁻¹ : V ⧸ W) =
        QuotientGroup.mk u.out by
          rw [QuotientGroup.out_eq', ← QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply])
      rw [TauCeti.mackeyCoset_mk, TauCeti.mackeyCoset_mk, InvMemClass.coe_inv] at h1
      exact h1
    simpa only [map_mul, mul_apply_eq_comp, mul_inv_rev, inv_inv, mul_assoc] using
      hF_wd (((q.out : V) : G)⁻¹ * r D) _ hcos

/-- **Mackey's Double-Coset Formula in every degree of group cohomology**:
for a finite-index subgroup `U ≤ G`, any subgroup `V ≤ G`, any representation `A : Rep k G`,
and any choice of double-coset representatives `r : V \ G / U → G`,
```
Res^G_V ∘ Cor^G_U = ∑_{D ∈ V \ G / U} Cor^V_{V ⊓ r(D) U r(D)⁻¹} ∘ (r(D))_* ∘ Res
```
in `Hⁿ(U, Res_U A) ⟶ Hⁿ(V, Res_V A)`. -/
theorem corestriction_mackey
    [Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G))]
    (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk V U (r D) = D) (n : ℕ) :
    TauCeti.groupCohomology.corestriction U A n ≫ map V.subtype (𝟙 (Rep.res V.subtype A)) n =
      ∑ D, mackeyTerm U V A (r D) n := by
  rw [← Iso.inv_hom_id_assoc (coindIso (Rep.res U.subtype A) n) (∑ D, mackeyTerm U V A (r D) n)]
  refine (Iso.eq_inv_comp (coindIso (Rep.res U.subtype A) n)).mpr ?_
  have hcu := counit_comp_unit_eq_sum_mackeyCoindMap U V A r hr
  have h1 : (coindIso (Rep.res U.subtype A) n).hom ≫
        (TauCeti.groupCohomology.corestriction U A n ≫ map V.subtype (𝟙 (Rep.res V.subtype A)) n) =
      map (MonoidHom.id G) (∑ D, mackeyCoindMap U V A (r D)) n ≫
        (coindIso (Rep.res V.subtype A) n).hom := by
    rw [← Category.assoc, TauCeti.groupCohomology.coindIso_hom_comp_corestriction.{u},
      ← TauCeti.groupCohomology.map_unit_comp_coindIso_hom.{u}, ← Category.assoc, ← map_id_comp]
    exact congrArg (fun f ↦ map (MonoidHom.id G) f n ≫ (coindIso (Rep.res V.subtype A) n).hom) hcu
  have h2 : map (A := Rep.coind U.subtype (Rep.res U.subtype A))
        (MonoidHom.id G) (∑ D, mackeyCoindMap U V A (r D)) n ≫
        (coindIso (Rep.res V.subtype A) n).hom =
      ∑ D, map (A := Rep.coind U.subtype (Rep.res U.subtype A))
        (MonoidHom.id G) (mackeyCoindMap U V A (r D)) n ≫
        (coindIso (Rep.res V.subtype A) n).hom := by
    let g : (functor k G n).obj (Rep.coind V.subtype (Rep.res V.subtype A)) ⟶
        groupCohomology (Rep.res V.subtype A) n := (coindIso (Rep.res V.subtype A) n).hom
    change (functor k G n).map (∑ D, mackeyCoindMap U V A (r D)) ≫ g =
      ∑ D, (functor k G n).map (mackeyCoindMap U V A (r D)) ≫ g
    rw [Functor.map_sum, Preadditive.sum_comp]
  have h3 : ∑ D, map (A := Rep.coind U.subtype (Rep.res U.subtype A))
        (MonoidHom.id G) (mackeyCoindMap U V A (r D)) n ≫
        (coindIso (Rep.res V.subtype A) n).hom =
      (coindIso (Rep.res U.subtype A) n).hom ≫ ∑ D, mackeyTerm U V A (r D) n := by
    rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun D _ ↦ (coindIso_hom_comp_mackeyTerm U V A (r D) n).symm
  exact h1.trans (h2.trans h3)

/-- **Representative independence**: each summand `groupCohomology.mackeyTerm U V A s n` depends
only on the double coset `DoubleCoset.mk V U s`. -/
theorem mackeyTerm_eq_of_mk_eq {s s' : G}
    (h : DoubleCoset.mk V U s = DoubleCoset.mk V U s') (n : ℕ) :
    mackeyTerm U V A s n = mackeyTerm U V A s' n := by
  classical
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (V : Set G) (U : Set G))
  exact Function.RightInverse.eq_of_sum_eq (π := DoubleCoset.mk V U) DoubleCoset.out_eq'
    (fun t ↦ mackeyTerm U V A t n)
    (fun r hr ↦ (corestriction_mackey U V A r hr n).symm.trans
      (corestriction_mackey U V A Quotient.out DoubleCoset.out_eq' n)) h

/-- **Identity-coset evaluation**: when `V = U` and `s = 1`, `mackeyTerm U U A 1 n` is the
identity `𝟙 (groupCohomology (Rep.res U.subtype A) n)`. -/
theorem mackeyTerm_self_one (n : ℕ) :
    mackeyTerm U U A 1 n = 𝟙 (groupCohomology (Rep.res U.subtype A) n) := by
  classical
  let W : Subgroup U := (TauCeti.mackeySubgroup (1 : G) U U).subgroupOf U
  have hres : map (TauCeti.mackeyToH 1 U U) (mackeyResHom U U A 1) n =
      map W.subtype (𝟙 (Rep.res W.subtype (Rep.res U.subtype A))) n :=
    map_congr (by ext y; simp [TauCeti.coe_mackeyToH_apply]) (by ext a; change A.ρ 1 a = a; simp) n
  have hW : W = ⊤ := TauCeti.mackeySubgroup_subgroupOf_self_of_mem U.one_mem
  rw [mackeyTerm_def, hres, TauCeti.groupCohomology.map_subtype_id_comp_corestriction,
    hW, Subgroup.index_top, one_nsmul]

end MackeyProof

end Mackey

end groupCohomology

/-! ### 3. Vanishing of non-trivial Mackey summands and mod-`p` Swan's theorem -/

namespace Group

section ModPSwan

variable {p : ℕ} {G : Type} [Group G] [Finite G] [Fact p.Prime]

omit [Finite G] in
/-- Normal-form characterization of `Subgroup.closure ({e} ∪ S)` when `e` centralizes `S`, `e ∉ S`,
and `e^p ∈ S` (`p` prime): every element is uniquely `e^i * s` (`i : Fin p`, `s : S`). -/
private theorem mem_closure_prime_central_iff {S : Subgroup G} {e : G}
    (he : e ∉ S) (hp_mem : e ^ p ∈ S) (hcomm : ∀ s ∈ S, s * e = e * s) :
    let L : Subgroup G := Subgroup.closure ({e} ∪ (S : Set G))
    (∀ x : G, x ∈ L ↔ ∃ (i : Fin p) (s : S), x = e ^ (i : ℕ) * s) ∧
      (∀ {i j : Fin p} {s t : S}, e ^ (i : ℕ) * s = e ^ (j : ℕ) * t → i = j ∧ s = t) := by
  intro L
  have hp : p.Prime := Fact.out
  have hS_le_L : S ≤ L := fun s hs ↦ Subgroup.subset_closure (Or.inr hs)
  have he_L : e ∈ L := Subgroup.subset_closure (Or.inl rfl)
  have hpow_comm : ∀ (n : ℕ) {s : G}, s ∈ S → s * e ^ n = e ^ n * s := fun n _ hs ↦
    Commute.pow_right (hcomm _ hs) n
  have hnot_pow : ∀ {d : ℕ}, 0 < d → d < p → e ^ d ∉ S := by
    intro d hd0 hdp hmem
    have hcop : Nat.Coprime d p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hd0 hdp)).symm
    have h1 : (1 : ℤ) = d * Nat.gcdA d p + p * Nat.gcdB d p := by
      simpa only [hcop.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab d p
    have he1 : e = (e ^ d) ^ Nat.gcdA d p * (e ^ p) ^ Nat.gcdB d p := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h1, zpow_one]
    exact he (he1 ▸ S.mul_mem (S.zpow_mem hmem _) (S.zpow_mem hp_mem _))
  refine ⟨?_, ?_⟩
  · let K : Subgroup G :=
      { carrier := {x | ∃ (i : Fin p) (s : S), x = e ^ (i : ℕ) * s}
        one_mem' := ⟨⟨0, hp.pos⟩, 1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨i, s, rfl⟩ ⟨j, t, rfl⟩
          by_cases hij : (i : ℕ) + (j : ℕ) < p
          · refine ⟨⟨i + j, hij⟩, s * t, ?_⟩
            simp only [Subgroup.coe_mul, pow_add]
            rw [mul_assoc, ← mul_assoc (s : G), hpow_comm j s.2, mul_assoc, mul_assoc]
          · refine ⟨⟨(i : ℕ) + (j : ℕ) - p, by omega⟩, ⟨e ^ p, hp_mem⟩ * s * t, ?_⟩
            have hadd : (i : ℕ) + (j : ℕ) - p + p = (i : ℕ) + (j : ℕ) := by omega
            calc e ^ (i : ℕ) * (s : G) * (e ^ (j : ℕ) * (t : G))
                = e ^ ((i : ℕ) + (j : ℕ)) * ((s : G) * (t : G)) := by
                  rw [pow_add, mul_assoc, ← mul_assoc (s : G), hpow_comm j s.2,
                    mul_assoc, mul_assoc]
              _ = e ^ ((i : ℕ) + (j : ℕ) - p) * (e ^ p * (s : G) * (t : G)) := by
                  rw [← hadd, pow_add, mul_assoc, mul_assoc (e ^ p), Nat.add_sub_cancel]
        inv_mem' := by
          rintro _ ⟨i, s, rfl⟩
          by_cases hi : (i : ℕ) = 0
          · exact ⟨⟨0, hp.pos⟩, s⁻¹, by simp [hi]⟩
          · refine ⟨⟨p - (i : ℕ), by omega⟩, ⟨(e ^ p)⁻¹, S.inv_mem hp_mem⟩ * s⁻¹, ?_⟩
            have hadd : (p - (i : ℕ)) + (i : ℕ) = p := by omega
            have hpow_p : e ^ (p - (i : ℕ)) * e ^ (i : ℕ) = e ^ p := by rw [← pow_add, hadd]
            have hc1 : (s : G)⁻¹ * (e ^ p)⁻¹ = (e ^ p)⁻¹ * (s : G)⁻¹ :=
              (Commute.inv_right (hpow_comm p (S.inv_mem s.2))).eq
            have hc2 : (e ^ p)⁻¹ * e ^ (p - (i : ℕ)) = e ^ (p - (i : ℕ)) * (e ^ p)⁻¹ :=
              (Commute.inv_left (Commute.pow_pow_self e p (p - (i : ℕ)))).eq
            calc (e ^ (i : ℕ) * (s : G))⁻¹
                = (s : G)⁻¹ * ((e ^ p)⁻¹ * e ^ (p - (i : ℕ))) := by
                  rw [mul_inv_rev, ← hpow_p, mul_inv_rev, inv_mul_cancel_right]
              _ = (e ^ p)⁻¹ * ((s : G)⁻¹ * e ^ (p - (i : ℕ))) := by
                  rw [← mul_assoc, hc1, mul_assoc]
              _ = e ^ (p - (i : ℕ)) * ((e ^ p)⁻¹ * (s : G)⁻¹) := by
                  rw [hpow_comm _ (S.inv_mem s.2), ← mul_assoc, hc2, mul_assoc] }
    have hLK : L = K := le_antisymm
      ((Subgroup.closure_le K).2 fun x hx ↦ hx.elim
        (fun hx ↦ hx ▸ ⟨⟨1, hp.one_lt⟩, 1, by simp⟩)
        (fun hx ↦ ⟨⟨0, hp.pos⟩, ⟨x, hx⟩, by simp⟩))
      (by rintro _ ⟨i, s, rfl⟩; exact L.mul_mem (L.pow_mem he_L _) (hS_le_L s.2))
    exact fun x ↦ by rw [hLK]; exact Iff.rfl
  · intro i j s t heq
    have hstep : ∀ {a b : Fin p} {u v : S},
        (a : ℕ) < (b : ℕ) → e ^ (a : ℕ) * u = e ^ (b : ℕ) * v → False := by
      intro a b u v hlt h
      have hadd : (a : ℕ) + ((b : ℕ) - (a : ℕ)) = (b : ℕ) := by omega
      have h2 : e ^ (a : ℕ) * (e ^ ((b : ℕ) - (a : ℕ)) * (v : G)) = e ^ (a : ℕ) * (u : G) := by
        rw [← mul_assoc, ← pow_add, hadd, h]
      have h3 : e ^ ((b : ℕ) - (a : ℕ)) = (u : G) * (v : G)⁻¹ :=
        eq_mul_inv_of_mul_eq (mul_left_cancel h2)
      exact hnot_pow (by omega) (by omega) (h3 ▸ S.mul_mem u.2 (S.inv_mem v.2))
    have hij : i = j := by
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
      · exact (hstep h heq).elim
      · exact Fin.ext h
      · exact (hstep h heq.symm).elim
    subst hij
    exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩

/-- **Cyclic extension of `S` by a central element `e` with `e^p ∈ S`**: when `e` centralizes `S`,
`e ∉ S`, and `e^p ∈ S` (`p` prime), `L := closure ({e} ∪ S)` has index `p` over `S`, and any
other `e'` centralizing `S` with `e' ∉ S` and `(e')^p = e^p` yields an isomorphism
`ψ : L ≃* L'` fixing every element of `S`. -/
private theorem exists_mulEquiv_extension_by_prime_central {S : Subgroup G} {e e' : G}
    (he : e ∉ S) (he' : e' ∉ S) (hp_mem : e ^ p ∈ S) (hp_eq : e' ^ p = e ^ p)
    (hcomm : ∀ s ∈ S, s * e = e * s) (hcomm' : ∀ s ∈ S, s * e' = e' * s) :
    let L : Subgroup G := Subgroup.closure ({e} ∪ (S : Set G))
    let L' : Subgroup G := Subgroup.closure ({e'} ∪ (S : Set G))
    (S.subgroupOf L).index = p ∧
      ∃ ψ : L ≃* L', (∀ s : S, (ψ ⟨s, Subgroup.subset_closure (Or.inr s.2)⟩ : G) = s) := by
  classical
  intro L L'
  have hp : p.Prime := Fact.out
  have hS_le_L : S ≤ L := fun s hs ↦ Subgroup.subset_closure (Or.inr hs)
  have hS_le_L' : S ≤ L' := fun s hs ↦ Subgroup.subset_closure (Or.inr hs)
  have he_L : e ∈ L := Subgroup.subset_closure (Or.inl rfl)
  have he'_L' : e' ∈ L' := Subgroup.subset_closure (Or.inl rfl)
  have hpow_comm : ∀ (n : ℕ) {s : G}, s ∈ S → s * e ^ n = e ^ n * s := fun n _ hs ↦
    Commute.pow_right (hcomm _ hs) n
  have hpow_comm' : ∀ (n : ℕ) {s : G}, s ∈ S → s * e' ^ n = e' ^ n * s := fun n _ hs ↦
    Commute.pow_right (hcomm' _ hs) n
  obtain ⟨hmem_L, huniq⟩ := mem_closure_prime_central_iff he hp_mem hcomm
  obtain ⟨hmem_L', huniq'⟩ := mem_closure_prime_central_iff he' (hp_eq ▸ hp_mem) hcomm'
  let eqL : Fin p × S ≃ L := Equiv.ofBijective
    (fun ⟨i, s⟩ ↦ ⟨e ^ (i : ℕ) * s, L.mul_mem (L.pow_mem he_L _) (hS_le_L s.2)⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := huniq (congrArg Subtype.val h); rfl,
     fun x ↦ by obtain ⟨i, s, hx⟩ := (hmem_L x.1).1 x.2; exact ⟨⟨i, s⟩, Subtype.ext hx.symm⟩⟩
  let eqL' : Fin p × S ≃ L' := Equiv.ofBijective
    (fun ⟨i, s⟩ ↦ ⟨e' ^ (i : ℕ) * s, L'.mul_mem (L'.pow_mem he'_L' _) (hS_le_L' s.2)⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := huniq' (congrArg Subtype.val h); rfl,
     fun x ↦ by obtain ⟨i, s, hx⟩ := (hmem_L' x.1).1 x.2; exact ⟨⟨i, s⟩, Subtype.ext hx.symm⟩⟩
  have hidx : (S.subgroupOf L).index = p := by
    have hmul := (S.subgroupOf L).index_mul_card
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS_le_L).toEquiv,
      Nat.card_congr eqL.symm, Nat.card_prod, Nat.card_fin] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  refine ⟨hidx, ⟨eqL.symm.trans eqL', fun x y ↦ ?_⟩, fun s ↦ ?_⟩
  · obtain ⟨⟨i, a⟩, rfl⟩ := eqL.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := eqL.surjective y
    change eqL' (eqL.symm (eqL (i, a) * eqL (j, b))) =
      eqL' (eqL.symm (eqL (i, a))) * eqL' (eqL.symm (eqL (j, b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases hij : (i : ℕ) + (j : ℕ) < p
    · have hmulL : eqL (i, a) * eqL (j, b) = eqL (⟨(i : ℕ) + (j : ℕ), hij⟩, a * b) := by
        apply Subtype.ext
        change e ^ (i : ℕ) * (a : G) * (e ^ (j : ℕ) * (b : G)) =
          e ^ ((i : ℕ) + (j : ℕ)) * ((a : G) * (b : G))
        rw [pow_add, mul_assoc, ← mul_assoc (a : G), hpow_comm j a.2, mul_assoc, mul_assoc]
      rw [hmulL, Equiv.symm_apply_apply]
      apply Subtype.ext
      change e' ^ ((i : ℕ) + (j : ℕ)) * ((a : G) * (b : G)) =
        e' ^ (i : ℕ) * (a : G) * (e' ^ (j : ℕ) * (b : G))
      rw [pow_add, mul_assoc (e' ^ (i : ℕ)), ← mul_assoc (e' ^ (j : ℕ)), ← hpow_comm' j a.2,
        mul_assoc, mul_assoc]
    · have hadd : (i : ℕ) + (j : ℕ) - p + p = (i : ℕ) + (j : ℕ) := by omega
      have hmulL : eqL (i, a) * eqL (j, b) =
          eqL (⟨(i : ℕ) + (j : ℕ) - p, by omega⟩, ⟨e ^ p, hp_mem⟩ * a * b) := by
        apply Subtype.ext
        change e ^ (i : ℕ) * (a : G) * (e ^ (j : ℕ) * (b : G)) =
          e ^ ((i : ℕ) + (j : ℕ) - p) * (e ^ p * (a : G) * (b : G))
        calc e ^ (i : ℕ) * (a : G) * (e ^ (j : ℕ) * (b : G))
            = e ^ ((i : ℕ) + (j : ℕ)) * ((a : G) * (b : G)) := by
              rw [pow_add, mul_assoc, ← mul_assoc (a : G), hpow_comm j a.2, mul_assoc, mul_assoc]
          _ = e ^ ((i : ℕ) + (j : ℕ) - p) * (e ^ p * (a : G) * (b : G)) := by
              rw [← hadd, pow_add, mul_assoc, mul_assoc (e ^ p), Nat.add_sub_cancel]
      rw [hmulL, Equiv.symm_apply_apply]
      apply Subtype.ext
      change e' ^ ((i : ℕ) + (j : ℕ) - p) * (e ^ p * (a : G) * (b : G)) =
        e' ^ (i : ℕ) * (a : G) * (e' ^ (j : ℕ) * (b : G))
      calc e' ^ ((i : ℕ) + (j : ℕ) - p) * (e ^ p * (a : G) * (b : G))
          = e' ^ ((i : ℕ) + (j : ℕ)) * ((a : G) * (b : G)) := by
            rw [← hp_eq, ← mul_assoc, ← mul_assoc, ← pow_add, hadd, mul_assoc]
        _ = e' ^ (i : ℕ) * (a : G) * (e' ^ (j : ℕ) * (b : G)) := by
            rw [pow_add, mul_assoc (e' ^ (i : ℕ)), ← mul_assoc (e' ^ (j : ℕ)), ← hpow_comm' j a.2,
              mul_assoc, mul_assoc]
  · have hs : (⟨s, hS_le_L s.2⟩ : L) = eqL (⟨0, hp.pos⟩, s) := by
      apply Subtype.ext; change (s : G) = e ^ 0 * (s : G); simp
    change (eqL' (eqL.symm ⟨s, hS_le_L s.2⟩) : G) = s
    rw [hs, Equiv.symm_apply_apply]
    change e' ^ 0 * (s : G) = (s : G); simp

/-- **Key group-theoretic configuration for a non-trivial double coset `N g₀ N ≠ N` in a `p`-normal
group**: there exist a representative `h` in the same double coset `N g₀ N`, a Sylow `p`-subgroup
`S` of `N ⊓ h • N`, and overgroups `S ≤ L ≤ N` and `S ≤ L' ≤ h • N` with `[L : S] = p` and an
isomorphism `ψ : L ≃* L'` fixing `S` pointwise. -/
private theorem exists_swan_double_coset_data (hG : IsPNormal p G) (P : Sylow p G) {g₀ : G}
    (hg₀ : g₀ ∉ Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)) :
    let Z : Subgroup G := (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype
    let N : Subgroup G := Subgroup.normalizer (Z : Set G)
    ∃ (h : G) (S L L' : Subgroup G) (hSL : S ≤ L),
      DoubleCoset.mk N N h = DoubleCoset.mk N N g₀ ∧
      S ≤ TauCeti.mackeySubgroup h N N ∧
      ¬ p ∣ (S.subgroupOf (TauCeti.mackeySubgroup h N N)).index ∧
      L ≤ N ∧ S ≤ L' ∧ L' ≤ MulAut.conj h • N ∧
      (S.subgroupOf L).index = p ∧
      ∃ ψ : L ≃* L', ∀ s : S, (ψ ⟨s, hSL s.2⟩ : G) = s := by
  classical
  intro Z N
  have mem_conj {g : G} {U : Subgroup G} {x : G} :
      x ∈ MulAut.conj g • U ↔ g⁻¹ * x * g ∈ U := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]; simp
  have mem_smul_sylow {K : Type} [Group K] {Q : Sylow p K} {k y : K} :
      y ∈ ((k • Q : Sylow p K) : Subgroup K) ↔ k⁻¹ * y * k ∈ (Q : Subgroup K) := by
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]; simp
  let H₀ : Subgroup G := TauCeti.mackeySubgroup g₀ N N
  obtain ⟨S₀_sub⟩ := Sylow.nonempty (p := p) (G := H₀)
  let S₀ : Subgroup G := (S₀_sub : Subgroup H₀).map H₀.subtype
  have hS₀_le_H₀ : S₀ ≤ H₀ := Subgroup.map_subtype_le _
  have hS₀_p : IsPGroup p S₀ := S₀_sub.isPGroup.map H₀.subtype
  have hS₀_le_N : S₀ ≤ N := hS₀_le_H₀.trans fun _ hx ↦ (TauCeti.mem_mackeySubgroup_iff.mp hx).1
  obtain ⟨Q₁, hS₀_le_Q₁⟩ :=
    (hS₀_p.of_equiv (Subgroup.subgroupOfEquivOfLe hS₀_le_N).symm).exists_le_sylow
  obtain ⟨n₁, hn₁⟩ := MulAction.exists_smul_eq N Q₁ P.sylowNormalizerCenter
  let g₁ : G := (n₁ : G) * g₀
  let S : Subgroup G := MulAut.conj (n₁ : G) • S₀
  have hS_le_P : S ≤ (P : Subgroup G) := by
    intro y hy
    have hx : (n₁ : G)⁻¹ * y * (n₁ : G) ∈ S₀ := mem_conj.mp hy
    have hyN : y ∈ N := by
      have := N.mul_mem (N.mul_mem n₁.2 (hS₀_le_N hx)) (N.inv_mem n₁.2)
      simpa [mul_assoc] using this
    have hmem : (⟨y, hyN⟩ : N) ∈ (P.sylowNormalizerCenter : Subgroup N) := by
      rw [← hn₁, mem_smul_sylow]; exact hS₀_le_Q₁ hx
    rw [Sylow.coe_sylowNormalizerCenter] at hmem
    exact hmem
  have hS_p : IsPGroup p S := hS₀_p.map (MulAut.conj (n₁ : G)).toMonoidHom
  have hS_le_g₁N : S ≤ MulAut.conj g₁ • N := by
    intro y hy
    rw [mem_conj]
    have hx := (TauCeti.mem_mackeySubgroup_iff.mp (hS₀_le_H₀ (mem_conj.mp hy))).2
    have heq : g₁⁻¹ * y * g₁ = g₀⁻¹ * ((n₁ : G)⁻¹ * y * (n₁ : G)) * g₀ := by simp [g₁]; group
    rwa [heq]
  have hg₁S_le_N : MulAut.conj g₁⁻¹ • S ≤ N := fun y hy ↦ by
    have h1 := mem_conj.mp (hS_le_g₁N (mem_conj.mp hy))
    have heq : g₁⁻¹ * (g₁⁻¹⁻¹ * y * g₁⁻¹) * g₁ = y := by group
    rwa [heq] at h1
  obtain ⟨Q₂, hQ₂⟩ := ((hS_p.map (MulAut.conj g₁⁻¹).toMonoidHom).of_equiv
    (Subgroup.subgroupOfEquivOfLe hg₁S_le_N).symm).exists_le_sylow
  obtain ⟨n₂, hn₂⟩ := MulAction.exists_smul_eq N Q₂ P.sylowNormalizerCenter
  let g₂ : G := g₁ * (n₂ : G)⁻¹
  have hS_le_g₂P : S ≤ ((g₂ • P : Sylow p G) : Subgroup G) := by
    intro s hs
    rw [Sylow.coe_subgroup_smul, mem_conj]
    have hs' : g₁⁻¹ * s * g₁ ∈ MulAut.conj g₁⁻¹ • S := mem_conj.mpr (by group; exact hs)
    have hN : g₂⁻¹ * s * g₂ ∈ N := by
      have heq : g₂⁻¹ * s * g₂ = (n₂ : G) * (g₁⁻¹ * s * g₁) * (n₂ : G)⁻¹ := by simp [g₂]; group
      rw [heq]; exact N.mul_mem (N.mul_mem n₂.2 (hg₁S_le_N hs')) (N.inv_mem n₂.2)
    have hmem : (⟨g₂⁻¹ * s * g₂, hN⟩ : N) ∈ (P.sylowNormalizerCenter : Subgroup N) := by
      rw [← hn₂, mem_smul_sylow]
      have hsub : n₂⁻¹ * ⟨g₂⁻¹ * s * g₂, hN⟩ * n₂ = ⟨g₁⁻¹ * s * g₁, hg₁S_le_N hs'⟩ := by
        apply Subtype.ext; simp [g₂]; group
      rw [hsub]; exact hQ₂ hs'
    rw [Sylow.coe_sylowNormalizerCenter] at hmem
    exact hmem
  -- Step 2: By strong closure, `K := Z ⊓ S = (g₂ • Z) ⊓ S`.
  let Z₂ : Subgroup G := MulAut.conj g₂ • Z
  let K : Subgroup G := Z ⊓ S
  have hK_eq_Z₂ : K = Z₂ ⊓ S := le_antisymm
    (fun x ⟨hxZ, hxS⟩ ↦ ⟨mem_conj.mpr <| by
      have hxP : g₂⁻¹ * x * g₂ ∈ (P : Subgroup G) :=
        mem_conj.mp (by rw [← Sylow.coe_subgroup_smul]; exact hS_le_g₂P hxS)
      have hsc := hG.stronglyClosed_center P hxZ (g := g₂⁻¹) (by simpa [inv_inv] using hxP)
      simpa only [inv_inv] using hsc, hxS⟩)
    (fun x ⟨hxZ₂, hxS⟩ ↦ ⟨by
      have h1 : g₂ * (g₂⁻¹ * x * g₂) * g₂⁻¹ = x := by group
      have hsc := hG.stronglyClosed_center P (mem_conj.mp hxZ₂) (g := g₂) (h1.symm ▸ hS_le_P hxS)
      exact h1 ▸ hsc, hxS⟩)
  -- Step 3: Sylow conjugacy in `C_G(K)` yields `h ∈ C_G(K)` with `h • P = g₂ • P`.
  let C : Subgroup G := Subgroup.centralizer (K : Set G)
  have hP_le_C : (P : Subgroup G) ≤ C := fun x hx y hy ↦
    ((Subgroup.mem_map_subtype_center_iff.mp hy.1).2 x hx).symm
  have hg₂P_le_C : ((g₂ • P : Sylow p G) : Subgroup G) ≤ C := fun x hx y hy ↦ by
    have hyZ₂ : y ∈ (Subgroup.center ((g₂ • P : Sylow p G) : Subgroup G)).map
        ((g₂ • P : Sylow p G) : Subgroup G).subtype := by
      rw [← Sylow.conj_smul_map_subtype_center]; exact (hK_eq_Z₂ ▸ hy).1
    exact ((Subgroup.mem_map_subtype_center_iff.mp hyZ₂).2 x hx).symm
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C (P.subtype hP_le_C) ((g₂ • P).subtype hg₂P_le_C)
  let h : G := (c : G)
  have hh_P : h • P = g₂ • P := by
    have h1 : (((c • P.subtype hP_le_C : Sylow p C) : Subgroup C)).map C.subtype =
        ((((g₂ • P).subtype hg₂P_le_C : Sylow p C) : Subgroup C)).map C.subtype := by rw [hc]
    have h2 : ((c • P : Sylow p G) : Subgroup G) = ((g₂ • P : Sylow p G) : Subgroup G) := by
      simpa only [Sylow.smul_subtype, Sylow.coe_subtype, Subgroup.map_subgroupOf_eq_of_le,
        Sylow.smul_le hP_le_C c, hg₂P_le_C] using h1
    ext x
    exact SetLike.ext_iff.mp h2 x
  have hnorm_P : g₂⁻¹ * h ∈ N := P.normalizer_le_normalizer_center <| by
    have h1 : (g₂⁻¹ * h) • P = P := by rw [mul_smul, hh_P, inv_smul_smul]
    have h2 : MulAut.conj (g₂⁻¹ * h) • (P : Subgroup G) = (P : Subgroup G) := by
      rw [← Sylow.coe_subgroup_smul, h1]
    intro x
    change x ∈ (P : Subgroup G) ↔ (g₂⁻¹ * h) * x * (g₂⁻¹ * h)⁻¹ ∈ (P : Subgroup G)
    constructor
    · intro hx; rw [← h2]; exact mem_conj.mpr (by simpa [mul_assoc] using hx)
    · intro hx; rw [← h2] at hx; simpa [mul_assoc] using mem_conj.mp hx
  have hh_mk : DoubleCoset.mk N N h = DoubleCoset.mk N N g₀ := by
    have hh_eq : h = (n₁ : G) * (g₀ * ((n₂ : G)⁻¹ * (g₂⁻¹ * h))) := by simp [g₂, g₁]; group
    rw [hh_eq, DoubleCoset.mk_mem_mul n₁,
      DoubleCoset.mk_mul_mem ⟨_, N.mul_mem (N.inv_mem n₂.2) hnorm_P⟩]
  have hh_not_N : h ∉ N := fun hhN ↦ hg₀ <| by
    have h1 : DoubleCoset.mk N N g₀ = DoubleCoset.mk N N 1 := by
      rw [← hh_mk, show h = h * 1 by simp, DoubleCoset.mk_mem_mul ⟨h, hhN⟩]
    rcases (DoubleCoset.eq.mp h1) with ⟨a, ha, b, hb, hab⟩
    have hg0_eq : g₀ = a⁻¹ * b⁻¹ := by
      have : a * g₀ * b = 1 := hab.symm
      calc g₀ = a⁻¹ * (a * g₀ * b) * b⁻¹ := by group
        _ = a⁻¹ * 1 * b⁻¹ := by rw [this]
        _ = a⁻¹ * b⁻¹ := by simp
    exact hg0_eq ▸ N.mul_mem (N.inv_mem ha) (N.inv_mem hb)
  -- `S` is a Sylow `p`-subgroup of `H := N ⊓ h • N`, so `p ∤ [H : S]`.
  have hhN_eq : MulAut.conj h • N = MulAut.conj g₁ • N := by
    have hn₃ : g₁⁻¹ * h ∈ N := by
      have : g₁⁻¹ * h = (n₂ : G)⁻¹ * (g₂⁻¹ * h) := by simp [g₂]; group
      exact this ▸ N.mul_mem (N.inv_mem n₂.2) hnorm_P
    have hNfix : MulAut.conj (g₁⁻¹ * h) • N = N := by
      ext x; rw [mem_conj]; exact ⟨fun hx ↦ by
        have := N.mul_mem (N.mul_mem hn₃ hx) (N.inv_mem hn₃); simpa [mul_assoc] using this,
        fun hx ↦ N.mul_mem (N.mul_mem (N.inv_mem hn₃) hx) hn₃⟩
    rw [show h = g₁ * (g₁⁻¹ * h) by group, map_mul, mul_smul, hNfix]
  let H : Subgroup G := TauCeti.mackeySubgroup h N N
  have hH_eq : H = MulAut.conj (n₁ : G) • H₀ := by
    ext x
    rw [TauCeti.mem_mackeySubgroup_iff, mem_conj, TauCeti.mem_mackeySubgroup_iff]
    constructor
    · rintro ⟨hxN, hx2⟩
      have hx1 : g₁⁻¹ * x * g₁ ∈ N := mem_conj.mp (hhN_eq ▸ mem_conj.mpr hx2)
      refine ⟨N.mul_mem (N.mul_mem (N.inv_mem n₁.2) hxN) n₁.2, ?_⟩
      simpa [g₁, mul_assoc] using hx1
    · rintro ⟨hxN, hx2⟩
      have hxN' : x ∈ N := by
        have := N.mul_mem (N.mul_mem n₁.2 hxN) (N.inv_mem n₁.2); simpa [mul_assoc] using this
      have hx1 : x ∈ MulAut.conj g₁ • N := mem_conj.mpr (by simpa [g₁, mul_assoc] using hx2)
      exact ⟨hxN', mem_conj.mp (hhN_eq.symm ▸ hx1)⟩
  have hS_le_H : S ≤ H := fun x hx ↦ hH_eq ▸ mem_conj.mpr (hS₀_le_H₀ (mem_conj.mp hx))
  have hnot_dvd_idx : ¬ p ∣ (S.subgroupOf H).index := by
    have hcardS : Nat.card (S.subgroupOf H) = Nat.card S₀_sub := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS_le_H).toEquiv]
      exact (Nat.card_congr ((Subgroup.equivMapOfInjective (S₀_sub : Subgroup H₀) H₀.subtype
        Subtype.val_injective).toEquiv.trans (Subgroup.equivMapOfInjective S₀
        (MulAut.conj (n₁ : G)).toMonoidHom (MulAut.conj (n₁ : G)).injective).toEquiv)).symm
    have hcardH : Nat.card H = Nat.card H₀ := by
      rw [hH_eq]
      exact (Nat.card_congr (Subgroup.equivMapOfInjective H₀ (MulAut.conj (n₁ : G)).toMonoidHom
        (MulAut.conj (n₁ : G)).injective).toEquiv).symm
    have h1 := (S.subgroupOf H).index_mul_card
    have h2 := (S₀_sub : Subgroup H₀).index_mul_card
    rw [hcardS, hcardH] at h1
    rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)]
    exact S₀_sub.not_dvd_index
  -- Step 4: `Z ≰ S`; pick `e ∈ Z \ S` with `e ^ p ∈ S`, set `e' := h e h⁻¹`, and build `ψ`.
  have hZ_not_le_S : ¬ Z ≤ S := fun hle ↦ hh_not_N <|
    Subgroup.centralizer_le_normalizer (s := (Z : Set G))
      (show h ∈ Subgroup.centralizer (Z : Set G) from (inf_eq_left.mpr hle).symm ▸ c.2)
  have hex_e : ∃ e ∈ Z, e ∉ S ∧ e ^ p ∈ S := by
    obtain ⟨z, hzZ, hzS⟩ := IsConcreteLE.not_le_iff_exists.mp hZ_not_le_S
    obtain ⟨k, hk⟩ := (P.isPGroup.to_le (Subgroup.map_subtype_le _)) ⟨z, hzZ⟩
    have hzk : z ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
    have hEx : ∃ m, z ^ p ^ m ∈ S := ⟨k, hzk ▸ S.one_mem⟩
    let m₀ := Nat.find hEx
    have hm₀_mem : z ^ p ^ m₀ ∈ S := Nat.find_spec hEx
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      rw [hm0, pow_zero, pow_one] at hm₀_mem
      exact hzS hm₀_mem
    refine ⟨z ^ p ^ (m₀ - 1), Z.pow_mem hzZ _, Nat.find_min hEx (by omega), ?_⟩
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm₀_pos]
    exact hm₀_mem
  obtain ⟨e, heZ, he_not_S, hep_S⟩ := hex_e
  have hep_K : e ^ p ∈ K := ⟨Z.pow_mem heZ p, hep_S⟩
  let e' : G := h * e * h⁻¹
  have he'_Z₂ : e' ∈ MulAut.conj h • Z := mem_conj.mpr (by simpa [e', mul_assoc] using heZ)
  have he'_p_eq : e' ^ p = e ^ p := by
    have h1 : e' ^ p = h * e ^ p * h⁻¹ := by
      change (MulAut.conj h e) ^ p = MulAut.conj h (e ^ p)
      exact (map_pow (MulAut.conj h) e p).symm
    rw [h1, ← Subgroup.mem_centralizer_iff.mp c.2 (e ^ p) hep_K, mul_inv_cancel_right]
  have he'_not_S : e' ∉ S := fun he'S ↦ by
    have hZ₂_eq : MulAut.conj h • Z = Z₂ := by
      rw [Sylow.conj_smul_map_subtype_center, hh_P, ← Sylow.conj_smul_map_subtype_center]
    have he'_K : e' ∈ K := hK_eq_Z₂ ▸ ⟨hZ₂_eq ▸ he'_Z₂, he'S⟩
    have he_eq_e' : e = e' :=
      mul_left_cancel ((show h * e = e' * h by simp [e']).trans
        (Subgroup.mem_centralizer_iff.mp c.2 e' he'_K))
    exact he_not_S (he_eq_e' ▸ he'S)
  have hcomm_e : ∀ s ∈ S, s * e = e * s := fun s hs ↦
    (Subgroup.mem_map_subtype_center_iff.mp heZ).2 s (hS_le_P hs)
  have hcomm_e' : ∀ s ∈ S, s * e' = e' * s := fun s hs ↦
    (Subgroup.mem_map_subtype_center_iff.mp
      (Sylow.conj_smul_map_subtype_center h P ▸ he'_Z₂)).2 s (hh_P ▸ hS_le_g₂P hs)
  let L : Subgroup G := Subgroup.closure ({e} ∪ (S : Set G))
  let L' : Subgroup G := Subgroup.closure ({e'} ∪ (S : Set G))
  obtain ⟨hidx_L, ψ, hψ⟩ := exists_mulEquiv_extension_by_prime_central
    he_not_S he'_not_S hep_S he'_p_eq hcomm_e hcomm_e'
  have hS_le_L : S ≤ L := fun s hs ↦ Subgroup.subset_closure (Or.inr hs)
  have hS_le_L' : S ≤ L' := fun s hs ↦ Subgroup.subset_closure (Or.inr hs)
  have hL_le_N : L ≤ N := (Subgroup.closure_le N).2 fun x hx ↦ hx.elim
    (fun hx ↦ hx ▸ P.le_normalizer_center (Subgroup.map_subtype_le _ heZ))
    (fun hx ↦ P.le_normalizer_center (hS_le_P hx))
  have hL'_le_hN : L' ≤ MulAut.conj h • N := (Subgroup.closure_le _).2 fun x hx ↦ hx.elim
    (fun hx ↦ hx ▸ mem_conj.mpr (by
      have heN : e ∈ N := P.le_normalizer_center (Subgroup.map_subtype_le _ heZ)
      have h1 : h⁻¹ * e' * h = e := by simp only [e']; group
      rwa [h1]))
    (fun hx ↦ mem_conj.mpr <| P.le_normalizer_center <|
      mem_conj.mp (by rw [← Sylow.coe_subgroup_smul]; exact hh_P ▸ hS_le_g₂P hx))
  exact ⟨h, S, L, L', hS_le_L, hh_mk, hS_le_H, hnot_dvd_idx, hL_le_N, hS_le_L', hL'_le_hN,
    hidx_L, ψ, hψ⟩

private theorem mapIso_comp_corestriction_eq {K : Type} [Group K] [Finite K]
    {B : Rep.{0} (ZMod p) K} {S : Type} [Group S] {j : S →* K} (hj : Function.Injective j)
    {U : Subgroup K} (hU : j.range = U) (n : ℕ) :
    (groupCohomology.mapIso (B := Rep.res j B) (A := Rep.res j.range.subtype B)
      (MonoidHom.ofInjective hj) (LinearEquiv.refl (ZMod p) B) (fun _ ↦ rfl) n).hom ≫
      TauCeti.groupCohomology.corestriction j.range B n =
    (groupCohomology.mapIso (B := Rep.res j B) (A := Rep.res U.subtype B)
      ((MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hU))
      (LinearEquiv.refl (ZMod p) B) (fun _ ↦ rfl) n).hom ≫
      TauCeti.groupCohomology.corestriction U B n := by
  subst hU
  rfl

/-- **Vanishing of every non-trivial Mackey double-coset summand on `Hⁿ(N, ℤ/p)`** for a
`p`-normal finite group `G`, where `N = N_G(Z(P))`. -/
private theorem mackeyTerm_normalizer_center_eq_zero (hG : IsPNormal p G) (P : Sylow p G)
    {g₀ : G} (hg₀ : g₀ ∉ Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G))
    (n : ℕ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    groupCohomology.mackeyTerm N N (Rep.trivial (ZMod p) G (ZMod p)) g₀ n = 0 := by
  classical
  intro N
  obtain ⟨h, S, L, L', hS_le_L, hh_mk, hS_le_H, hnot_dvd_idx, hL_le_N, hS_le_L', hL'_le_hN,
    hidx_L, ψ, hψ⟩ := exists_swan_double_coset_data hG P hg₀
  rw [← groupCohomology.mackeyTerm_eq_of_mk_eq N N (Rep.trivial (ZMod p) G (ZMod p)) hh_mk n]
  let A : Rep.{0} (ZMod p) G := Rep.trivial (ZMod p) G (ZMod p)
  let H : Subgroup G := TauCeti.mackeySubgroup h N N
  let W : Subgroup N := H.subgroupOf N
  let SW : Subgroup W := (S.subgroupOf N).subgroupOf W
  have hSW_idx : SW.index = (S.subgroupOf H).index := by
    have hH_le_N : H ≤ N := fun _ hx ↦ (TauCeti.mem_mackeySubgroup_iff.mp hx).1
    have h1 := SW.index_mul_card
    have h2 := (S.subgroupOf H).index_mul_card
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (fun x hx ↦ hS_le_H hx :
        S.subgroupOf N ≤ W)).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hS_le_H.trans hH_le_N)).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_le_N).toEquiv] at h1
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS_le_H).toEquiv] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
  obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime SW.index p).2 <|
    hSW_idx ▸ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hnot_dvd_idx).symm).exists_left_inv
  suffices hzero : SW.index • groupCohomology.mackeyTerm N N A h n = 0 by
    have hcast : ((SW.index : ZMod p) • groupCohomology.mackeyTerm N N A h n) = 0 := by
      simpa only [Nat.cast_smul_eq_nsmul] using hzero
    rw [← one_smul (ZMod p) (groupCohomology.mackeyTerm N N A h n), ← hu, mul_smul, hcast,
      smul_zero]
  have hstep1 : SW.index • groupCohomology.mackeyTerm N N A h n =
      groupCohomology.map (TauCeti.mackeyToH h N N) (groupCohomology.mackeyResHom N N A h) n ≫
        groupCohomology.map SW.subtype (𝟙 _) n ≫
        TauCeti.groupCohomology.corestriction SW (Rep.res W.subtype (Rep.res N.subtype A)) n ≫
        TauCeti.groupCohomology.corestriction W (Rep.res N.subtype A) n := by
    rw [groupCohomology.mackeyTerm_def,
      ← Category.assoc (groupCohomology.map SW.subtype (𝟙 _) n),
      TauCeti.groupCohomology.map_subtype_id_comp_corestriction,
      Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
  let φ₁ : S →* L := Subgroup.inclusion hS_le_L
  let φ₂ : L →* N := Subgroup.inclusion hL_le_N
  let φ₃ : S →* N := Subgroup.inclusion (hS_le_L.trans hL_le_N)
  let j₁ : S →* W :=
    { toFun := fun s ↦ ⟨⟨s.1, (hS_le_L.trans hL_le_N) s.2⟩, hS_le_H s.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hj₁_inj : Function.Injective j₁ := fun _ _ hxy ↦
    Subtype.ext (congrArg (fun z : W ↦ (z.1 : G)) hxy)
  have hj₁_range : j₁.range = SW := by
    ext ⟨⟨x, _⟩, _⟩
    exact ⟨fun ⟨⟨s, hs⟩, hs_eq⟩ ↦ by
      have hsx : s = x := congrArg (fun z : W ↦ (z.1 : G)) hs_eq
      exact hsx ▸ hs,
      fun hxS ↦ ⟨⟨x, hxS⟩, rfl⟩⟩
  have hW_range : W.subtype.range = W := Subgroup.range_subtype W
  have htrans_L := TauCeti.groupCohomology.corestriction_trans
    (φ₁ := φ₁) (φ₂ := φ₂) (φ₃ := φ₃) (Subgroup.inclusion_injective hS_le_L)
    (Subgroup.inclusion_injective hL_le_N) (by ext x; rfl) (Rep.res N.subtype A) n
  have htrans_W := TauCeti.groupCohomology.corestriction_trans
    (φ₁ := j₁) (φ₂ := W.subtype) (φ₃ := φ₃) hj₁_inj Subtype.val_injective (by ext x; rfl)
    (Rep.res N.subtype A) n
  let f_L' : L' →* N :=
    { toFun := fun x ↦ ⟨h⁻¹ * (x : G) * h, by
        have hx : (x : G) ∈ MulAut.conj h • N := hL'_le_hN x.2
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv] at hx; simpa using hx⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let f_S : S →* N := f_L'.comp (Subgroup.inclusion hS_le_L')
  let id_fS : Rep.res f_S (Rep.res N.subtype A) ⟶
      Rep.res φ₁ (Rep.res φ₂ (Rep.res N.subtype A)) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let fS_map : groupCohomology (Rep.res N.subtype A) n ⟶
      groupCohomology (Rep.res φ₁ (Rep.res φ₂ (Rep.res N.subtype A))) n :=
    groupCohomology.map f_S id_fS n
  have hkill_L :
      fS_map ≫
        (groupCohomology.mapIso (B := Rep.res φ₁ (Rep.res φ₂ (Rep.res N.subtype A)))
          (A := Rep.res φ₁.range.subtype (Rep.res φ₂ (Rep.res N.subtype A)))
          (MonoidHom.ofInjective (Subgroup.inclusion_injective hS_le_L))
          (LinearEquiv.refl (ZMod p) (Rep.res N.subtype A)) (fun _ ↦ rfl) n).hom ≫
        TauCeti.groupCohomology.corestriction φ₁.range
          (Rep.res φ₂ (Rep.res N.subtype A)) n = 0 := by
    have hrange_φ₁ : φ₁.range = S.subgroupOf L := by
      ext ⟨x, _⟩
      exact ⟨fun ⟨s, hs⟩ ↦ by
        have hsx : (s : G) = x := congrArg Subtype.val hs
        exact hsx ▸ s.2, fun hxS ↦ ⟨⟨x, hxS⟩, rfl⟩⟩
    have hres_fac :
        fS_map ≫
          (groupCohomology.mapIso (B := Rep.res φ₁ (Rep.res φ₂ (Rep.res N.subtype A)))
            (A := Rep.res φ₁.range.subtype (Rep.res φ₂ (Rep.res N.subtype A)))
            (MonoidHom.ofInjective (Subgroup.inclusion_injective hS_le_L))
            (LinearEquiv.refl (ZMod p) (Rep.res N.subtype A)) (fun _ ↦ rfl) n).hom =
        groupCohomology.map (f_L'.comp ψ.toMonoidHom)
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            Rep.res (f_L'.comp ψ.toMonoidHom) (Rep.res N.subtype A) ⟶
              Rep.res φ₂ (Rep.res N.subtype A)) n ≫
          groupCohomology.map φ₁.range.subtype (𝟙 _) n := by
      change groupCohomology.map f_S id_fS n ≫ groupCohomology.map _ _ n = _
      rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
      refine groupCohomology.map_congr ?_ (by ext; rfl) n
      ext ⟨⟨x, hxL⟩, s, hs⟩
      have hxs : (s : G) = x := congrArg Subtype.val hs
      have hψ_val : (ψ ⟨x, hxL⟩ : G) = s.1 := by
        rw [show (⟨x, hxL⟩ : L) = ⟨s.1, hS_le_L s.2⟩ from Subtype.ext hxs.symm, hψ s]
      have hsymm : ((MonoidHom.ofInjective (Subgroup.inclusion_injective hS_le_L)).symm
          ⟨⟨x, hxL⟩, ⟨s, hs⟩⟩ : G) = s.1 :=
        (congrArg (fun z : φ₁.range ↦ (z.1 : G))
          ((MonoidHom.ofInjective (Subgroup.inclusion_injective hS_le_L)).apply_symm_apply
            ⟨⟨x, hxL⟩, ⟨s, hs⟩⟩)).trans hxs.symm
      change h⁻¹ * ((MonoidHom.ofInjective (Subgroup.inclusion_injective hS_le_L)).symm
          ⟨⟨x, hxL⟩, ⟨s, hs⟩⟩ : G) * h = h⁻¹ * (ψ ⟨x, hxL⟩ : G) * h
      rw [hsymm, hψ_val]
    rw [← Category.assoc, hres_fac, Category.assoc,
      TauCeti.groupCohomology.map_subtype_id_comp_corestriction,
      Preadditive.comp_nsmul, Category.comp_id, ← Nat.cast_smul_eq_nsmul (ZMod p),
      hrange_φ₁, hidx_L, ZMod.natCast_self, zero_smul]
  have hkill_N :
      fS_map ≫
        (groupCohomology.mapIso (B := Rep.res φ₁ (Rep.res φ₂ (Rep.res N.subtype A)))
          (A := Rep.res φ₃.range.subtype (Rep.res N.subtype A))
          (MonoidHom.ofInjective (Subgroup.inclusion_injective (hS_le_L.trans hL_le_N)))
          (LinearEquiv.refl (ZMod p) (Rep.res N.subtype A)) (fun _ ↦ rfl) n).hom ≫
        TauCeti.groupCohomology.corestriction φ₃.range (Rep.res N.subtype A) n = 0 := by
    rw [← htrans_L]
    simpa only [Category.assoc, Limits.zero_comp] using congrArg
      (· ≫ (groupCohomology.mapIso (B := Rep.res φ₂ (Rep.res N.subtype A))
        (A := Rep.res φ₂.range.subtype (Rep.res N.subtype A))
        (MonoidHom.ofInjective (Subgroup.inclusion_injective hL_le_N))
        (LinearEquiv.refl (ZMod p) (Rep.res N.subtype A)) (fun _ ↦ rfl) n).hom ≫
        TauCeti.groupCohomology.corestriction φ₂.range (Rep.res N.subtype A) n) hkill_L
  have hcor_W :
      (groupCohomology.mapIso (B := Rep.res W.subtype (Rep.res N.subtype A))
        (A := Rep.res W.subtype.range.subtype (Rep.res N.subtype A))
        (MonoidHom.ofInjective Subtype.val_injective)
        (LinearEquiv.refl (ZMod p) (Rep.res N.subtype A)) (fun _ ↦ rfl) n).hom ≫
      TauCeti.groupCohomology.corestriction W.subtype.range (Rep.res N.subtype A) n =
      TauCeti.groupCohomology.corestriction W (Rep.res N.subtype A) n := by
    rw [mapIso_comp_corestriction_eq Subtype.val_injective hW_range n]
    have heq : (MonoidHom.ofInjective Subtype.val_injective).trans
        (MulEquiv.subgroupCongr hW_range) = MulEquiv.refl W := MulEquiv.ext fun _ ↦ rfl
    rw [heq]
    exact (congrArg (· ≫ _) (groupCohomology.map_id n)).trans (Category.id_comp _)
  let id_fS_W : Rep.res f_S (Rep.res N.subtype A) ⟶
      Rep.res j₁ (Rep.res W.subtype (Rep.res N.subtype A)) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let fS_map_W : groupCohomology (Rep.res N.subtype A) n ⟶
      groupCohomology (Rep.res j₁ (Rep.res W.subtype (Rep.res N.subtype A))) n :=
    groupCohomology.map f_S id_fS_W n
  have hcor_SW :
      fS_map_W ≫
        (groupCohomology.mapIso (B := Rep.res j₁ (Rep.res W.subtype (Rep.res N.subtype A)))
          (A := Rep.res j₁.range.subtype (Rep.res W.subtype (Rep.res N.subtype A)))
          (MonoidHom.ofInjective hj₁_inj)
          (LinearEquiv.refl (ZMod p) (Rep.res N.subtype A)) (fun _ ↦ rfl) n).hom ≫
        TauCeti.groupCohomology.corestriction j₁.range
          (Rep.res W.subtype (Rep.res N.subtype A)) n =
      groupCohomology.map (TauCeti.mackeyToH h N N) (groupCohomology.mackeyResHom N N A h) n ≫
        groupCohomology.map SW.subtype (𝟙 _) n ≫
        TauCeti.groupCohomology.corestriction SW
          (Rep.res W.subtype (Rep.res N.subtype A)) n := by
    have hrew := mapIso_comp_corestriction_eq (B := Rep.res W.subtype (Rep.res N.subtype A))
      hj₁_inj hj₁_range n
    rw [hrew, ← Category.assoc, ← Category.assoc]
    congr 1
    change groupCohomology.map f_S id_fS_W n ≫ groupCohomology.map _ _ n = _
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr ?_ (by ext; rfl) n
    ext u
    have huG : (((MonoidHom.ofInjective hj₁_inj).trans
        (MulEquiv.subgroupCongr hj₁_range)).symm u : G) = ((u : W) : G) :=
      congrArg (fun z : SW ↦ ((z : W) : G))
        (((MonoidHom.ofInjective hj₁_inj).trans
          (MulEquiv.subgroupCongr hj₁_range)).apply_symm_apply u)
    change h⁻¹ * (((MonoidHom.ofInjective hj₁_inj).trans
      (MulEquiv.subgroupCongr hj₁_range)).symm u : G) * h = (TauCeti.mackeyToH h N N (u : W) : G)
    rw [TauCeti.coe_mackeyToH_apply, huG]
  rw [hstep1]
  have h1 := congrArg (· ≫ TauCeti.groupCohomology.corestriction W (Rep.res N.subtype A) n)
    hcor_SW.symm
  simp only [Category.assoc] at h1 htrans_W ⊢
  exact (h1.trans (congrArg (fS_map_W ≫ _ ≫ _ ≫ ·) hcor_W.symm)).trans
    ((congrArg (fS_map_W ≫ ·) htrans_W).trans hkill_N)

/-- **Mod-`p` Cohomology Swan's Theorem**: for a `p`-normal finite group `G`, a Sylow `p`-subgroup
`P`, and `N = N_G(Z(P))`, restriction `Hⁿ(G, ℤ/p) ⟶ Hⁿ(N, ℤ/p)` is an isomorphism in every degree
`n : ℕ`. -/
theorem IsPNormal.isIso_res_normalizer_center_zmod (hG : IsPNormal p G) (P : Sylow p G) (n : ℕ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    IsIso (groupCohomology.map N.subtype
      (𝟙 (Rep.res N.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := by
  classical
  intro N
  let A : Rep.{0} (ZMod p) G := Rep.trivial (ZMod p) G (ZMod p)
  have hcor_res : TauCeti.groupCohomology.corestriction N A n ≫
      groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n = 𝟙 _ := by
    let _ := Fintype.ofFinite (DoubleCoset.Quotient (N : Set G) (N : Set G))
    rw [groupCohomology.corestriction_mackey N N A Quotient.out DoubleCoset.out_eq' n]
    let D₁ : DoubleCoset.Quotient (N : Set G) (N : Set G) := DoubleCoset.mk N N 1
    rw [Finset.sum_eq_single D₁]
    · rw [groupCohomology.mackeyTerm_eq_of_mk_eq N N A (DoubleCoset.out_eq' D₁) n]
      exact groupCohomology.mackeyTerm_self_one N A n
    · intro D _ hD
      have hnot : D.out ∉ N := fun hmem ↦ hD <| by
        rw [← DoubleCoset.out_eq' D, show D.out = D.out * 1 by simp,
          DoubleCoset.mk_mem_mul ⟨D.out, hmem⟩]
      exact mackeyTerm_normalizer_center_eq_zero hG P hnot n
    · exact fun hmem ↦ absurd (Finset.mem_univ D₁) hmem
  have hnot_dvd : ¬ p ∣ N.index := fun hdvd ↦ P.not_dvd_index <|
    hdvd.trans (Subgroup.index_dvd_of_le P.le_normalizer_center)
  obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime N.index p).2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hnot_dvd).symm).exists_left_inv
  refine ⟨⟨u • TauCeti.groupCohomology.corestriction N A n, ?_, ?_⟩⟩
  · rw [Linear.comp_smul, TauCeti.groupCohomology.map_subtype_id_comp_corestriction,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ← mul_smul, hu, one_smul]
  · rw [Linear.smul_comp, hcor_res]
    have hmul : (N.index : ZMod p) • 𝟙 (groupCohomology (Rep.res N.subtype A) n) = 𝟙 _ := by
      calc (N.index : ZMod p) • 𝟙 (groupCohomology (Rep.res N.subtype A) n)
          = N.index • (TauCeti.groupCohomology.corestriction N A n ≫
              groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n) := by
            rw [hcor_res, Nat.cast_smul_eq_nsmul]
        _ = TauCeti.groupCohomology.corestriction N A n ≫
              (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n ≫
                TauCeti.groupCohomology.corestriction N A n) ≫
              groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n := by
            rw [TauCeti.groupCohomology.map_subtype_id_comp_corestriction]
            simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp]
        _ = 𝟙 _ := by rw [Category.assoc, hcor_res, Category.comp_id, hcor_res]
    calc u • 𝟙 (groupCohomology (Rep.res N.subtype A) n)
        = u • ((N.index : ZMod p) • 𝟙 _) := by rw [hmul]
      _ = 𝟙 _ := by rw [← mul_smul, hu, one_smul]

/-- **Mod-`p` Corestriction Swan's Theorem**: for a `p`-normal finite group `G`, a Sylow
`p`-subgroup `P`, and `N = N_G(Z(P))`, corestriction `Hⁿ(N, ℤ/p) ⟶ Hⁿ(G, ℤ/p)` is an isomorphism
in every degree `n : ℕ`. -/
theorem IsPNormal.isIso_corestriction_normalizer_center_zmod (hG : IsPNormal p G) (P : Sylow p G)
    (n : ℕ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    IsIso (TauCeti.groupCohomology.corestriction N (Rep.trivial (ZMod p) G (ZMod p)) n) := by
  intro N
  have := hG.isIso_res_normalizer_center_zmod P n
  have hnot_dvd : ¬ p ∣ N.index := fun hdvd ↦ P.not_dvd_index <|
    hdvd.trans (Subgroup.index_dvd_of_le P.le_normalizer_center)
  obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime N.index p).2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hnot_dvd).symm).exists_left_inv
  have hcomp : groupCohomology.map N.subtype
      (𝟙 (Rep.res N.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n ≫
      (u • TauCeti.groupCohomology.corestriction N (Rep.trivial (ZMod p) G (ZMod p)) n) = 𝟙 _ := by
    rw [Linear.comp_smul, TauCeti.groupCohomology.map_subtype_id_comp_corestriction,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ← mul_smul, hu, one_smul]
  have : IsIso (u • TauCeti.groupCohomology.corestriction N
      (Rep.trivial (ZMod p) G (ZMod p)) n) := by
    rw [IsIso.eq_inv_of_hom_inv_id hcomp]
    infer_instance
  refine ⟨⟨u • inv (u • TauCeti.groupCohomology.corestriction N
      (Rep.trivial (ZMod p) G (ZMod p)) n), ?_, ?_⟩⟩
  · rw [Linear.comp_smul, ← Linear.smul_comp, IsIso.hom_inv_id]
  · rw [Linear.smul_comp, ← Linear.comp_smul, IsIso.inv_hom_id]

private theorem finite_groupHomology_of_finite {K : Type} [Group K] [Finite K]
    (B : Rep.{0} (ZMod p) K) [Finite B.V] (n : ℕ) : Finite (groupHomology B n) := by
  have hX : Finite ((groupHomology.inhomogeneousChains B).X n) := by
    change Finite ((Fin n → _) →₀ B.V)
    exact Finite.of_injective _ DFunLike.coe_injective
  have hZ : Finite ((groupHomology.inhomogeneousChains B).cycles n) :=
    .of_injective _ <| (ModuleCat.mono_iff_injective
      ((groupHomology.inhomogeneousChains B).iCycles n)).1 inferInstance
  exact .of_surjective _ <| (ModuleCat.epi_iff_surjective
    ((groupHomology.inhomogeneousChains B).homologyπ n)).1 inferInstance

/-- **Mod-`p` Homology Finrank–Transfer Criterion**: for any subgroup `H ≤ G` of a finite group
with `¬ p ∣ H.index`, if `Hₙ(H, ℤ/p)` and `Hₙ(G, ℤ/p)` have equal `ℤ/p`-dimension, then inclusion
`H.subtype` induces an isomorphism `Hₙ(H, ℤ/p) ⟶ Hₙ(G, ℤ/p)`. -/
theorem isIso_groupHomology_map_zmod_of_finrank_eq {H : Subgroup G}
    (hidx : ¬ p ∣ H.index) (n : ℕ)
    (hfin : Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) H (ZMod p)) n) =
      Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) n)) :
    IsIso (groupHomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let k := ZMod p
  let A : Rep.{0} k G := Rep.trivial k G k
  obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime H.index p).2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx).symm).exists_left_inv
  have hsurj :
      Function.Surjective (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n).hom := by
    intro y
    refine ⟨u • (TauCeti.groupHomology.transfer A H n).hom y, ?_⟩
    rw [map_smul]
    change u • ((TauCeti.groupHomology.transfer A H n ≫
      groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n).hom y) = y
    rw [TauCeti.groupHomology.transfer_comp_map_subtype_id]
    have hsmul : ((H.index • 𝟙 (groupHomology A n)).hom y) = (H.index : k) • y := by
      simp [Nat.cast_smul_eq_nsmul]
    rw [hsmul, ← mul_smul, hu, one_smul]
  have : Finite (groupHomology A n) := finite_groupHomology_of_finite A n
  have : Finite (groupHomology (Rep.res H.subtype A) n) :=
    finite_groupHomology_of_finite (Rep.res H.subtype A) n
  have : Module.Finite k (groupHomology A n) := Module.Finite.of_finite
  have : Module.Finite k (groupHomology (Rep.res H.subtype A) n) := Module.Finite.of_finite
  have eH : groupHomology (Rep.res H.subtype A) n ≅ groupHomology (Rep.trivial k H k) n :=
    groupHomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl k k) (fun _ ↦ rfl) n
  have hfr : Module.finrank k (groupHomology (Rep.res H.subtype A) n) =
      Module.finrank k (groupHomology A n) :=
    eH.toLinearEquiv.finrank_eq.trans hfin
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsurj, hsurj⟩

/-- **Mod-`p` Homology Transfer–Inclusion Criterion**: for any subgroup `H ≤ G` of a finite group
with `¬ p ∣ H.index`, if `Hⁿ(G, ℤ/p) ⟶ Hⁿ(H, ℤ/p)` is an isomorphism, then
`Hₙ(H, ℤ/p) ⟶ Hₙ(G, ℤ/p)` is also an isomorphism. -/
theorem isIso_groupHomology_map_zmod_of_isIso_res {H : Subgroup G}
    (hidx : ¬ p ∣ H.index) (n : ℕ)
    (hres : IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n)) :
    IsIso (groupHomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let k := ZMod p
  let A : Rep.{0} k G := Rep.trivial k G k
  have : Finite (groupHomology A n) := finite_groupHomology_of_finite A n
  have : Finite (groupHomology (Rep.trivial k H k) n) :=
    finite_groupHomology_of_finite (Rep.trivial k H k) n
  have : Module.Finite k (groupHomology A n) := Module.Finite.of_finite
  have : Module.Finite k (groupHomology (Rep.trivial k H k) n) := Module.Finite.of_finite
  have eC_H_triv :
      groupCohomology (Rep.res H.subtype A) n ≅ groupCohomology (Rep.trivial k H k) n :=
    groupCohomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl k k) (fun _ ↦ rfl) n
  refine isIso_groupHomology_map_zmod_of_finrank_eq hidx n ?_
  have hC_eq : Module.finrank k (groupCohomology A n) =
      Module.finrank k (groupCohomology (Rep.res H.subtype A) n) :=
    (@asIso _ _ _ _ _ hres).toLinearEquiv.finrank_eq
  rw [← Subspace.dual_finrank_eq (K := k) (V := groupHomology (Rep.trivial k H k) n),
    ← Subspace.dual_finrank_eq (K := k) (V := groupHomology A n),
    ← (groupHomology.groupCohomologyIsoDualGroupHomology k H n).toLinearEquiv.finrank_eq,
    ← (groupHomology.groupCohomologyIsoDualGroupHomology k G n).toLinearEquiv.finrank_eq,
    ← eC_H_triv.toLinearEquiv.finrank_eq, hC_eq]

/-- **Mod-`p` Homology Swan's Theorem**: for a `p`-normal finite group `G`, a Sylow `p`-subgroup
`P`, and `N = N_G(Z(P))`, inclusion induces an isomorphism `Hₙ(N, ℤ/p) ⟶ Hₙ(G, ℤ/p)` in every
degree `n : ℕ`. -/
theorem IsPNormal.isIso_map_normalizer_center_groupHomology_zmod (hG : IsPNormal p G)
    (P : Sylow p G) (n : ℕ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    IsIso (groupHomology.map N.subtype
      (𝟙 (Rep.res N.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) :=
  isIso_groupHomology_map_zmod_of_isIso_res
    (fun hdvd ↦ P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le P.le_normalizer_center)))
    n (hG.isIso_res_normalizer_center_zmod P n)

end ModPSwan

end Group

end
