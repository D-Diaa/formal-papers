module

public import PaperLib.GroupTheory.Amenable.Elementary
public import PaperLib.GroupTheory.LimitGroup.Baumslag
public import PaperLib.GroupTheory.Nilpotent.ResiduallyP
public import PaperLib.GroupTheory.Quotient.SurfaceRACG

import PaperLib.Topology.Surface.SurfaceGroup
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI
import TauCeti.GroupTheory.FreeGroup.MaximalRoot.Basic
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic
import TauCeti.GroupTheory.HNNExtension
import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.Discrimination
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Residual Freeness, Limit Group Structure, and Amenability of Closed Surface Groups

This module establishes residual `p`-finiteness for arbitrary residually free groups, Gilbert
Baumslag's 1962 theorem that every closed orientable surface group `Orientable g 0` is fully
residually free (and hence a limit group and residually `p`-finite for every prime `p`), and the
complete discrete and elementary amenability classifications of closed orientable and
non-orientable surface groups.

## Main declarations

- `TauCeti.LimitGroup.IsResiduallyFree.isResiduallyPFinite`: every residually free group is
  residually `p`-finite for every prime `p`.
- `TauCeti.SurfaceGroup.Orientable.exists_injective_orientable_two`: for every `g ≥ 2`, the closed
  orientable surface group `Orientable g 0` embeds injectively into the genus-two surface group
  `Orientable 2 0` via a cyclic `(g - 1)`-sheeted covering homomorphism.
- `TauCeti.SurfaceGroup.Orientable.isFullyResiduallyFree`,
  `TauCeti.SurfaceGroup.Orientable.isLimitGroup`,
  `TauCeti.SurfaceGroup.Orientable.isResiduallyFree`,
  `TauCeti.SurfaceGroup.Orientable.isResiduallyPFinite`,
  `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree`,
  `TauCeti.SurfaceGroup.Orientable.hasUniqueRoots`,
  `TauCeti.SurfaceGroup.Orientable.isCSA`,
  `TauCeti.SurfaceGroup.Orientable.isCommTransitive`: Gilbert Baumslag's theorem (1962) and its
  structural consequences for all closed orientable surface groups `Orientable g 0`.
- `TauCeti.SurfaceGroup.Orientable.isMulCommutative_iff`,
  `TauCeti.SurfaceGroup.Orientable.isNilpotent_iff`,
  `TauCeti.SurfaceGroup.Orientable.isSolvable_iff`,
  `TauCeti.SurfaceGroup.Orientable.isElementaryAmenable_iff`,
  `TauCeti.SurfaceGroup.Orientable.amenable_iff`: a closed orientable surface group
  `Orientable g 0` is commutative, nilpotent, solvable, elementary amenable, or discretely
  amenable if and only if `g ≤ 1`.
- `TauCeti.SurfaceGroup.Nonorientable.subsingleton_zero_zero`,
  `TauCeti.SurfaceGroup.Nonorientable.isElementaryAmenable_iff`,
  `TauCeti.SurfaceGroup.Nonorientable.amenable_iff`: a closed non-orientable surface group
  `Nonorientable g 0` is elementary amenable or discretely amenable if and only if `g ≤ 2`.
-/

public section

open scoped commutatorElement

/-! ### 1. Residual `p`-Finiteness of Residually Free Groups -/

namespace TauCeti.LimitGroup.IsResiduallyFree

/-- Every residually free group is residually `p`-finite for every prime `p`: each non-identity
element survives in `FreeGroup (Fin 2)` and hence in a finite `p`-group quotient of
`FreeGroup (Fin 2)` by Takahasi–Gruenberg's theorem. -/
theorem isResiduallyPFinite {G : Type*} [Group G]
    (h : TauCeti.LimitGroup.IsResiduallyFree G) (p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite G p := by
  refine Group.isResiduallyPFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  obtain ⟨φ, hφ⟩ := TauCeti.LimitGroup.isResiduallyFree_iff_fin_two.mp h g hg
  have hF : Group.IsResiduallyPFinite (FreeGroup (Fin 2)) p := FreeGroup.isResiduallyPFinite p
  obtain ⟨N, _, hfin, hP, hgN⟩ :=
    Group.isResiduallyPFinite_iff_finite_quotient.mp hF (φ g) hφ
  refine ⟨FreeGroup (Fin 2) ⧸ N, inferInstance, hfin, hP, (QuotientGroup.mk' N).comp φ, ?_⟩
  simpa [QuotientGroup.eq_one_iff] using hgN

end TauCeti.LimitGroup.IsResiduallyFree

/-! ### 2. Gilbert Baumslag's Theorem on Closed Orientable Surface Groups -/

namespace TauCeti.SurfaceGroup.Orientable

section DoubledAmalgamToHNN

private def doubleFactorToHNN {G : Type*} [Group G] (C : Subgroup G) :
    Bool → (G →* HNNExtension G C C (.refl C))
  | false => HNNExtension.of
  | true => (MulAut.conj HNNExtension.t).toMonoidHom.comp HNNExtension.of

private def doubleToHNN {G : Type*} [Group G] (C : Subgroup G) :
    Monoid.PushoutI (fun _ : Bool ↦ C.subtype) →* HNNExtension G C C (.refl C) :=
  Monoid.PushoutI.lift (doubleFactorToHNN C) (HNNExtension.of.comp C.subtype) fun b ↦ by
    ext c
    cases b
    · rfl
    · simpa [doubleFactorToHNN, MulAut.conj_apply] using
        (HNNExtension.equiv_eq_conj (φ := MulEquiv.refl C) c).symm

@[simp]
private lemma doubleToHNN_of_false {G : Type*} [Group G] (C : Subgroup G) (g : G) :
    doubleToHNN C (Monoid.PushoutI.of (φ := fun _ : Bool ↦ C.subtype) false g) =
      HNNExtension.of g := by
  simp [doubleToHNN, doubleFactorToHNN]

@[simp]
private lemma doubleToHNN_of_true {G : Type*} [Group G] (C : Subgroup G) (g : G) :
    doubleToHNN C (Monoid.PushoutI.of (φ := fun _ : Bool ↦ C.subtype) true g) =
      HNNExtension.t * HNNExtension.of g * (HNNExtension.t)⁻¹ := by
  simp [doubleToHNN, doubleFactorToHNN, MulAut.conj_apply]

@[simp]
private lemma doubleToHNN_base {G : Type*} [Group G] (C : Subgroup G) (c : C) :
    doubleToHNN C (Monoid.PushoutI.base (fun _ : Bool ↦ C.subtype) c) =
      HNNExtension.of (c : G) := by
  simp [doubleToHNN]

private lemma normalWord_exists_reducedWord {G : Type*} [Group G] (C : Subgroup G)
    (d : Monoid.PushoutI.NormalWord.Transversal (fun _ : Bool ↦ C.subtype))
    (w : Monoid.PushoutI.NormalWord d) :
    ∃ rw : HNNExtension.NormalWord.ReducedWord G C C,
      rw.prod (.refl C) = doubleToHNN C w.prod ∧
      (w.fstIdx = none → rw.toList = [] ∧ rw.head = (w.head : G)) ∧
      (rw.toList = [] →
        (w.fstIdx = none ∧ rw.head = (w.head : G)) ∨
        (∃ g : G, g ∉ C ∧ w.fstIdx = some false ∧ rw.head = (w.head : G) * g)) ∧
      (w.head = 1 → w.fstIdx = some false → rw.head ∉ C) ∧
      (w.head = 1 → w.fstIdx = some true → rw.head = 1 ∧ rw.toList ≠ []) := by
  classical
  induction w using Monoid.PushoutI.NormalWord.consRecOn with
  | empty =>
    refine ⟨HNNExtension.NormalWord.ReducedWord.empty G C C, ?_, ?_, ?_, ?_, ?_⟩
    · simp [HNNExtension.NormalWord.ReducedWord.prod]
    · intro _
      exact ⟨rfl, rfl⟩
    · intro _
      exact Or.inl ⟨rfl, rfl⟩
    · intro _ h
      simp [Monoid.CoprodI.Word.fstIdx] at h
    · intro _ h
      simp [Monoid.CoprodI.Word.fstIdx] at h
  | cons i g w hmw hgn hgr hw1 ih =>
    have hgC : g ∉ C := by
      simpa [Subgroup.range_subtype] using hgr
    have hcons_fst : (Monoid.PushoutI.NormalWord.cons g w hmw hgr).fstIdx = some i := by
      simp [Monoid.PushoutI.NormalWord.cons, Monoid.CoprodI.Word.cons,
        Monoid.CoprodI.Word.fstIdx]
    have hcons_head : (Monoid.PushoutI.NormalWord.cons g w hmw hgr).head = 1 := by
      apply d.injective i
      simp only [Monoid.PushoutI.NormalWord.cons, Subgroup.IsComplement.equiv_fst_eq_mul_inv,
        MonoidHom.apply_ofInjective_symm, hw1, map_one, mul_one, mul_inv_cancel,
        (Subgroup.IsComplement.equiv_snd_eq_self_iff_mem (d.compl i) (one_mem _)).2 hgn]
    obtain ⟨rw, hprod, hnone, hnil, hfalse, htrue⟩ := ih
    cases i with
    | false =>
      rcases hfst : w.fstIdx with _ | j
      · obtain ⟨hrw_nil, hrw_head⟩ := hnone hfst
        rw [hw1, OneMemClass.coe_one] at hrw_head
        refine ⟨⟨g, [], List.isChain_nil⟩, ?_, ?_, ?_, ?_, ?_⟩
        · have hrw_prod : rw.prod (.refl C) = 1 := by
            simp [HNNExtension.NormalWord.ReducedWord.prod, hrw_nil, hrw_head]
          rw [Monoid.PushoutI.NormalWord.prod_cons, map_mul, doubleToHNN_of_false, ← hprod,
            hrw_prod, mul_one]
          simp [HNNExtension.NormalWord.ReducedWord.prod]
        · intro h
          rw [hcons_fst] at h
          cases h
        · intro _
          exact Or.inr ⟨g, hgC, hcons_fst, by rw [hcons_head, OneMemClass.coe_one, one_mul]⟩
        · intro _ _
          exact hgC
        · intro _ h
          rw [hcons_fst] at h
          cases h
      · cases j with
        | false => exact absurd hfst hmw
        | true =>
          obtain ⟨hrw_head, hrw_ne⟩ := htrue hw1 hfst
          refine ⟨⟨g, rw.toList, rw.chain⟩, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Monoid.PushoutI.NormalWord.prod_cons, map_mul, doubleToHNN_of_false, ← hprod]
            simp [HNNExtension.NormalWord.ReducedWord.prod, hrw_head]
          · intro h
            rw [hcons_fst] at h
            cases h
          · intro h
            exact absurd h hrw_ne
          · intro _ _
            exact hgC
          · intro _ h
            rw [hcons_fst] at h
            cases h
    | true =>
      have hchain' :
          (((1 : ℤˣ), g) :: ((-1 : ℤˣ), rw.head) :: rw.toList).IsChain
            (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup C C a.1 → a.1 = b.1) := by
        refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
        · intro hmem
          rw [HNNExtension.toSubgroup_one] at hmem
          exact absurd hmem hgC
        · rcases hlist : rw.toList with _ | ⟨p, ps⟩
          · exact List.isChain_singleton _
          · rw [← hlist]
            refine List.isChain_cons.mpr ⟨?_, rw.chain⟩
            intro p' _ hmem
            rw [HNNExtension.toSubgroup_neg_one] at hmem
            rcases hfst : w.fstIdx with _ | j
            · obtain ⟨hrw_nil, _⟩ := hnone hfst
              rw [hrw_nil] at hlist
              cases hlist
            · cases j with
              | false => exact absurd hmem (hfalse hw1 hfst)
              | true => exact absurd hfst hmw
      refine ⟨⟨1, ((1 : ℤˣ), g) :: ((-1 : ℤˣ), rw.head) :: rw.toList, hchain'⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [Monoid.PushoutI.NormalWord.prod_cons, map_mul, doubleToHNN_of_true, ← hprod]
        simp [HNNExtension.NormalWord.ReducedWord.prod, mul_assoc]
      · intro h
        rw [hcons_fst] at h
        cases h
      · intro h
        cases h
      · intro _ h
        rw [hcons_fst] at h
        cases h
      · intro _ _
        exact ⟨rfl, List.cons_ne_nil _ _⟩
  | base h w hw1 ih =>
    obtain ⟨rw, hprod, hnone, hnil, hfalse, htrue⟩ := ih
    have hsmul_fst :
        (Monoid.PushoutI.base (fun _ : Bool ↦ C.subtype) h • w).fstIdx = w.fstIdx := by
      simp [Monoid.PushoutI.NormalWord.base_smul_def, Monoid.CoprodI.Word.fstIdx]
    have hsmul_head :
        (Monoid.PushoutI.base (fun _ : Bool ↦ C.subtype) h • w).head = h := by
      simp [Monoid.PushoutI.NormalWord.base_smul_def, hw1]
    refine ⟨⟨(h : G) * rw.head, rw.toList, rw.chain⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Monoid.PushoutI.NormalWord.prod_smul, map_mul, doubleToHNN_base, ← hprod]
      simp [HNNExtension.NormalWord.ReducedWord.prod, mul_assoc]
    · intro hfst
      rw [hsmul_fst] at hfst
      obtain ⟨hrw_nil, hrw_head⟩ := hnone hfst
      exact ⟨hrw_nil, by rw [hrw_head, hw1, hsmul_head, OneMemClass.coe_one, mul_one]⟩
    · intro hrw_nil
      rcases hnil hrw_nil with ⟨hfst, hrw_head⟩ | ⟨g, hgC, hfst, hrw_head⟩
      · exact Or.inl ⟨hsmul_fst.trans hfst,
          by rw [hrw_head, hw1, hsmul_head, OneMemClass.coe_one, mul_one]⟩
      · exact Or.inr ⟨g, hgC, hsmul_fst.trans hfst,
          by rw [hrw_head, hw1, hsmul_head, OneMemClass.coe_one, one_mul]⟩
    · intro hh hfst
      rw [hsmul_head] at hh
      subst hh
      rw [hsmul_fst] at hfst
      simpa using hfalse hw1 hfst
    · intro hh hfst
      rw [hsmul_head] at hh
      subst hh
      rw [hsmul_fst] at hfst
      simpa using htrue hw1 hfst

private lemma doubleToHNN_injective {G : Type*} [Group G] (C : Subgroup G) :
    Function.Injective (doubleToHNN C) := by
  classical
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨d⟩ :=
    Monoid.PushoutI.NormalWord.transversal_nonempty (fun _ : Bool ↦ C.subtype)
      (fun _ ↦ C.subtype_injective)
  let w : Monoid.PushoutI.NormalWord d := Monoid.PushoutI.NormalWord.equiv x
  have hw_prod : w.prod = x :=
    (Monoid.PushoutI.NormalWord.equiv (d := d)).symm_apply_apply x
  obtain ⟨rw, hprod, _, hnil, _, _⟩ := normalWord_exists_reducedWord C d w
  rw [hw_prod, hx] at hprod
  have hmem : rw.prod (.refl C) ∈
      (HNNExtension.of.range : Subgroup (HNNExtension G C C (.refl C))) := by
    rw [hprod]
    exact one_mem _
  have hrw_nil : rw.toList = [] :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (.refl C) rw hmem
  have hrw_head : rw.head = 1 := by
    apply HNNExtension.of_injective (G := G) (A := C) (B := C) (φ := .refl C)
    simpa [HNNExtension.NormalWord.ReducedWord.prod, hrw_nil] using hprod
  rcases hnil hrw_nil with ⟨hfst, hhead⟩ | ⟨g, hgC, _, hhead⟩
  · have hw_head : w.head = 1 := Subtype.ext (by simpa [hrw_head] using hhead.symm)
    have hw_list : w.toList = [] := by
      rcases h : w.toList with _ | ⟨p, ps⟩
      · rfl
      · simp [Monoid.CoprodI.Word.fstIdx, h] at hfst
    have hw_empty : w = Monoid.PushoutI.NormalWord.empty :=
      Monoid.PushoutI.NormalWord.ext hw_head hw_list
    rw [← hw_prod, hw_empty, Monoid.PushoutI.NormalWord.prod_empty]
  · rw [hrw_head] at hhead
    have hg_eq : g = (w.head : G)⁻¹ := eq_inv_of_mul_eq_one_right hhead.symm
    exact absurd (hg_eq ▸ inv_mem w.head.2) hgC

end DoubledAmalgamToHNN

section GenusTwo

private lemma orientableTwo_commutator_zero :
    (a 2 0 0)⁻¹ * (b 2 0 0)⁻¹ * a 2 0 0 * b 2 0 0 =
      (b 2 0 1)⁻¹ * (a 2 0 1)⁻¹ * b 2 0 1 * a 2 0 1 := by
  have hrel := orientableWord_a_b_peripheral 2 0
  rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one] at hrel
  have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  rw [h1] at hrel
  calc
    (a 2 0 0)⁻¹ * (b 2 0 0)⁻¹ * a 2 0 0 * b 2 0 0
      = (((a 2 0 0)⁻¹ * (b 2 0 0)⁻¹ * a 2 0 0 * b 2 0 0) *
          ((a 2 0 1)⁻¹ * (b 2 0 1)⁻¹ * a 2 0 1 * b 2 0 1)) *
          ((b 2 0 1)⁻¹ * (a 2 0 1)⁻¹ * b 2 0 1 * a 2 0 1) := by group
    _ = (b 2 0 1)⁻¹ * (a 2 0 1)⁻¹ * b 2 0 1 * a 2 0 1 := by rw [hrel, one_mul]

private abbrev F2 : Type := FreeGroup (Fin 2)

private def invCommutatorF2 : F2 :=
  (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1

private def invertGenMulEquiv : F2 ≃* F2 :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ (FreeGroup.of i)⁻¹)
    (FreeGroup.lift fun i : Fin 2 ↦ (FreeGroup.of i)⁻¹)
    (FreeGroup.ext_hom _ _ fun i ↦ by simp)
    (FreeGroup.ext_hom _ _ fun i ↦ by simp)

private lemma invertGenMulEquiv_commutator :
    invertGenMulEquiv ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ = invCommutatorF2 := by
  simp [invertGenMulEquiv, commutatorElement_def, invCommutatorF2, mul_assoc]

private lemma not_isProperPower_invCommutatorF2 : ¬ Group.IsProperPower invCommutatorF2 := by
  intro hpp
  rw [Group.isProperPower_iff] at hpp
  rcases hpp with ⟨r, n, hn, hrn⟩
  apply FreeGroup.not_isProperPower_commutator (a := (0 : Fin 2)) (b := 1) (by decide)
  rw [Group.isProperPower_iff]
  refine ⟨invertGenMulEquiv.symm r, n, hn, ?_⟩
  apply invertGenMulEquiv.injective
  rw [map_pow, invertGenMulEquiv.apply_symm_apply, ← hrn, invertGenMulEquiv_commutator]

private lemma invCommutatorF2_ne_one : invCommutatorF2 ≠ 1 :=
  (TauCeti.LimitGroup.isAdmissibleCentralizerStep_iff.mpr
    ⟨not_isProperPower_invCommutatorF2, Nat.zero_lt_one⟩).ne_one

private lemma centralizer_invCommutatorF2 :
    Subgroup.centralizer ({invCommutatorF2} : Set F2) = Subgroup.zpowers invCommutatorF2 :=
  IsFreeGroup.centralizer_singleton_eq_zpowers_self not_isProperPower_invCommutatorF2

private abbrev CentInvComm : Subgroup F2 :=
  Subgroup.centralizer ({invCommutatorF2} : Set F2)

private abbrev GenusTwoPushout : Type :=
  Monoid.PushoutI (fun _ : Bool ↦ CentInvComm.subtype)

private def orientableTwoGenA : Fin 2 → GenusTwoPushout
  | 0 => Monoid.PushoutI.of (φ := fun _ : Bool ↦ CentInvComm.subtype) false
      (FreeGroup.of (0 : Fin 2))
  | 1 => Monoid.PushoutI.of (φ := fun _ : Bool ↦ CentInvComm.subtype) true
      (FreeGroup.of (1 : Fin 2))

private def orientableTwoGenB : Fin 2 → GenusTwoPushout
  | 0 => Monoid.PushoutI.of (φ := fun _ : Bool ↦ CentInvComm.subtype) false
      (FreeGroup.of (1 : Fin 2))
  | 1 => Monoid.PushoutI.of (φ := fun _ : Bool ↦ CentInvComm.subtype) true
      (FreeGroup.of (0 : Fin 2))

private def orientableTwoToPushout : Orientable 2 0 →* GenusTwoPushout :=
  lift orientableTwoGenA orientableTwoGenB Fin.elim0 <| by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    rw [h1]
    simp only [orientableTwoGenA, orientableTwoGenB, ← map_inv, ← map_mul]
    have hu_mem : invCommutatorF2 ∈ CentInvComm :=
      Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have hbase :
        Monoid.PushoutI.of (φ := fun _ : Bool ↦ CentInvComm.subtype) false invCommutatorF2 =
          Monoid.PushoutI.of (φ := fun _ : Bool ↦ CentInvComm.subtype) true invCommutatorF2 :=
      (Monoid.PushoutI.of_apply_eq_base (φ := fun _ : Bool ↦ CentInvComm.subtype)
        false ⟨invCommutatorF2, hu_mem⟩).trans
        (Monoid.PushoutI.of_apply_eq_base (φ := fun _ : Bool ↦ CentInvComm.subtype)
          true ⟨invCommutatorF2, hu_mem⟩).symm
    have hinv :
        (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2))⁻¹ *
            FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) =
          invCommutatorF2⁻¹ := by
      simp only [invCommutatorF2]
      group
    have hdef :
        (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹ *
            FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) = invCommutatorF2 := rfl
    rw [hdef, hinv, map_inv, hbase, mul_inv_cancel]

private def pushoutFactorToOrientableTwo : Bool → (F2 →* Orientable 2 0)
  | false => FreeGroup.lift ![a 2 0 0, b 2 0 0]
  | true => FreeGroup.lift ![b 2 0 1, a 2 0 1]

private def pushoutToOrientableTwo : GenusTwoPushout →* Orientable 2 0 :=
  Monoid.PushoutI.lift pushoutFactorToOrientableTwo
    ((pushoutFactorToOrientableTwo false).comp CentInvComm.subtype) fun i ↦ by
      cases i with
      | false => rfl
      | true =>
        ext c
        have hc : (c : F2) ∈ Subgroup.zpowers invCommutatorF2 := by
          rw [← centralizer_invCommutatorF2]
          exact c.2
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hc
        have hu_eq :
            pushoutFactorToOrientableTwo true invCommutatorF2 =
              pushoutFactorToOrientableTwo false invCommutatorF2 := by
          simp only [pushoutFactorToOrientableTwo, invCommutatorF2, map_mul, map_inv,
            FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact orientableTwo_commutator_zero.symm
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hn, map_zpow, hu_eq]

private lemma orientableTwoToPushout_injective : Function.Injective orientableTwoToPushout := by
  have hleft : pushoutToOrientableTwo.comp orientableTwoToPushout = .id (Orientable 2 0) := by
    refine hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ j.elim0)
    · fin_cases i <;>
        simp [orientableTwoToPushout, orientableTwoGenA, pushoutToOrientableTwo,
          pushoutFactorToOrientableTwo]
    · fin_cases i <;>
        simp [orientableTwoToPushout, orientableTwoGenB, pushoutToOrientableTwo,
          pushoutFactorToOrientableTwo]
  exact Function.LeftInverse.injective (DFunLike.congr_fun hleft)

private lemma isFullyResiduallyFree_two :
    TauCeti.LimitGroup.IsFullyResiduallyFree (Orientable 2 0) := by
  have hF2 : TauCeti.LimitGroup.IsFullyResiduallyFree F2 :=
    TauCeti.LimitGroup.isFullyResiduallyFree_of_isFreeGroup
  have hExt :
      TauCeti.LimitGroup.IsFullyResiduallyFree
        (TauCeti.LimitGroup.CentralizerExt invCommutatorF2 1) :=
    TauCeti.LimitGroup.isFullyResiduallyFree_centralizerExt hF2 invCommutatorF2_ne_one
  let φ : Orientable 2 0 →* TauCeti.LimitGroup.CentralizerExt invCommutatorF2 1 :=
    TauCeti.LimitGroup.CentralizerExt.equivHNNExtension.symm.toMonoidHom.comp
      ((doubleToHNN CentInvComm).comp orientableTwoToPushout)
  have hφ : Function.Injective φ :=
    TauCeti.LimitGroup.CentralizerExt.equivHNNExtension.symm.injective.comp
      ((doubleToHNN_injective CentInvComm).comp orientableTwoToPushout_injective)
  exact hExt.of_injective hφ

end GenusTwo

/-! ### 3. Cyclic Covering Embeddings `Orientable g 0 ↪* Orientable 2 0` -/

section CyclicCover

private def cyclicCoverGenA (d : ℕ) : Fin (d + 1) → Orientable 2 0 :=
  Fin.lastCases ((b 2 0 1 ^ d)⁻¹) fun k ↦
    b 2 0 1 ^ (k.val + 1) * a 2 0 0 * (b 2 0 1 ^ (k.val + 1))⁻¹

private def cyclicCoverGenB (d : ℕ) : Fin (d + 1) → Orientable 2 0 :=
  Fin.lastCases (a 2 0 1) fun k ↦
    b 2 0 1 ^ (k.val + 1) * b 2 0 0 * (b 2 0 1 ^ (k.val + 1))⁻¹

private lemma prod_conj_telescope {G : Type*} [Group G] (x y : G) :
    ∀ n : ℕ,
      (List.ofFn fun k : Fin n ↦
        (y ^ k.val * x⁻¹ * (y ^ k.val)⁻¹) *
          (y ^ (k.val + 1) * x * (y ^ (k.val + 1))⁻¹)).prod =
        x⁻¹ * y ^ n * x * (y ^ n)⁻¹
  | 0 => by simp
  | n + 1 => by
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_conj_telescope x y n]
    group

private def cyclicCoverHom (d : ℕ) : Orientable (d + 1) 0 →* Orientable 2 0 :=
  lift (cyclicCoverGenA d) (cyclicCoverGenB d) Fin.elim0 <| by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      List.ofFn_succ', List.prod_concat]
    have hstep :
        (fun i : Fin d ↦
          (cyclicCoverGenA d i.castSucc)⁻¹ * (cyclicCoverGenB d i.castSucc)⁻¹ *
            cyclicCoverGenA d i.castSucc * cyclicCoverGenB d i.castSucc) =
        fun k : Fin d ↦
          (b 2 0 1 ^ k.val * (a 2 0 1)⁻¹ * (b 2 0 1 ^ k.val)⁻¹) *
            (b 2 0 1 ^ (k.val + 1) * a 2 0 1 * (b 2 0 1 ^ (k.val + 1))⁻¹) := by
      funext k
      simp only [cyclicCoverGenA, cyclicCoverGenB, Fin.lastCases_castSucc]
      calc
        (b 2 0 1 ^ (k.val + 1) * a 2 0 0 * (b 2 0 1 ^ (k.val + 1))⁻¹)⁻¹ *
            (b 2 0 1 ^ (k.val + 1) * b 2 0 0 * (b 2 0 1 ^ (k.val + 1))⁻¹)⁻¹ *
            (b 2 0 1 ^ (k.val + 1) * a 2 0 0 * (b 2 0 1 ^ (k.val + 1))⁻¹) *
            (b 2 0 1 ^ (k.val + 1) * b 2 0 0 * (b 2 0 1 ^ (k.val + 1))⁻¹)
          = b 2 0 1 ^ (k.val + 1) *
              ((a 2 0 0)⁻¹ * (b 2 0 0)⁻¹ * a 2 0 0 * b 2 0 0) *
              (b 2 0 1 ^ (k.val + 1))⁻¹ := by group
        _ = (b 2 0 1 ^ k.val * b 2 0 1) *
              ((b 2 0 1)⁻¹ * (a 2 0 1)⁻¹ * b 2 0 1 * a 2 0 1) *
              (b 2 0 1 ^ (k.val + 1))⁻¹ := by
          rw [orientableTwo_commutator_zero, pow_succ]
        _ = (b 2 0 1 ^ k.val * (a 2 0 1)⁻¹ * (b 2 0 1 ^ k.val)⁻¹) *
              (b 2 0 1 ^ (k.val + 1) * a 2 0 1 * (b 2 0 1 ^ (k.val + 1))⁻¹) := by
          rw [pow_succ]
          group
    rw [hstep, prod_conj_telescope]
    simp only [cyclicCoverGenA, cyclicCoverGenB, Fin.lastCases_last]
    group

private def wreathPerm {Q H : Type*} [AddGroup Q] [Group H] (δ : Q) (c : Q → H) :
    Equiv.Perm (Q × H) where
  toFun p := (p.1 + δ, c p.1 * p.2)
  invFun p := (p.1 - δ, (c (p.1 - δ))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp]
private lemma wreathPerm_apply {Q H : Type*} [AddGroup Q] [Group H] (δ : Q) (c : Q → H)
    (q : Q) (h : H) :
    wreathPerm δ c (q, h) = (q + δ, c q * h) := rfl

@[simp]
private lemma wreathPerm_symm_apply {Q H : Type*} [AddGroup Q] [Group H] (δ : Q) (c : Q → H)
    (q : Q) (h : H) :
    (wreathPerm δ c)⁻¹ (q, h) = (q - δ, (c (q - δ))⁻¹ * h) := rfl

private def handleComm (d : ℕ) (k : Fin d) : Orientable (d + 1) 0 :=
  (a (d + 1) 0 k.castSucc)⁻¹ * (b (d + 1) 0 k.castSucc)⁻¹ *
    a (d + 1) 0 k.castSucc * b (d + 1) 0 k.castSucc

private def prefixComm (d : ℕ) : ℕ → Orientable (d + 1) 0
  | 0 => 1
  | n + 1 =>
    if hn : n < d then prefixComm d n * handleComm d ⟨n, hn⟩ else prefixComm d n

private lemma prefixComm_zero (d : ℕ) : prefixComm d 0 = 1 := rfl

private lemma prefixComm_succ_of_lt {d n : ℕ} (hn : n < d) :
    prefixComm d (n + 1) = prefixComm d n * handleComm d ⟨n, hn⟩ := by
  simp [prefixComm, hn]

private lemma prefixComm_eq_prod_take (d : ℕ) :
    ∀ (n : ℕ) (hn : n ≤ d),
      prefixComm d n =
        (List.ofFn fun k : Fin n ↦ handleComm d ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).prod
  | 0, _ => by simp [prefixComm]
  | n + 1, hn => by
    have hlt : n < d := Nat.lt_of_succ_le hn
    rw [prefixComm_succ_of_lt hlt, List.ofFn_succ', List.prod_concat,
      prefixComm_eq_prod_take d n (Nat.le_of_lt hlt)]
    rfl

private lemma prefixComm_self_mul_last (d : ℕ) :
    prefixComm d d *
      ((a (d + 1) 0 (Fin.last d))⁻¹ * (b (d + 1) 0 (Fin.last d))⁻¹ *
        a (d + 1) 0 (Fin.last d) * b (d + 1) 0 (Fin.last d)) = 1 := by
  have hrel := orientableWord_a_b_peripheral (d + 1) 0
  rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
    List.ofFn_succ', List.prod_concat] at hrel
  rw [prefixComm_eq_prod_take d d le_rfl]
  exact hrel

private def sheetCocycleA (d : ℕ) (hd : 0 < d) (q : ZMod d) : Orientable (d + 1) 0 :=
  if h0 : q.val = 0 then
    a (d + 1) 0 (Fin.last d) *
      a (d + 1) 0 (Fin.castSucc ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) *
      (a (d + 1) 0 (Fin.last d))⁻¹
  else
    let _ : NeZero d := ⟨hd.ne'⟩
    a (d + 1) 0 (Fin.castSucc ⟨q.val - 1, by have := q.val_lt; omega⟩)

private lemma sheetCocycleA_of_val_eq_zero {d : ℕ} (hd : 0 < d) {q : ZMod d} (hq : q.val = 0) :
    sheetCocycleA d hd q =
      a (d + 1) 0 (Fin.last d) *
        a (d + 1) 0 (Fin.castSucc ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) *
        (a (d + 1) 0 (Fin.last d))⁻¹ := by
  simp only [sheetCocycleA]
  split_ifs
  rfl

private lemma sheetCocycleA_of_succ {d : ℕ} (hd : 0 < d) {q : ZMod d} (k : Fin d)
    (hq : q.val = k.val + 1) :
    sheetCocycleA d hd q = a (d + 1) 0 k.castSucc := by
  simp only [sheetCocycleA]
  split_ifs with h0
  · omega
  · congr 2
    apply Fin.ext
    dsimp
    omega

private def sheetCocycleB (d : ℕ) (hd : 0 < d) (q : ZMod d) : Orientable (d + 1) 0 :=
  if h0 : q.val = 0 then
    a (d + 1) 0 (Fin.last d) *
      b (d + 1) 0 (Fin.castSucc ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) *
      (a (d + 1) 0 (Fin.last d))⁻¹
  else
    let _ : NeZero d := ⟨hd.ne'⟩
    b (d + 1) 0 (Fin.castSucc ⟨q.val - 1, by have := q.val_lt; omega⟩)

private lemma sheetCocycleB_of_val_eq_zero {d : ℕ} (hd : 0 < d) {q : ZMod d} (hq : q.val = 0) :
    sheetCocycleB d hd q =
      a (d + 1) 0 (Fin.last d) *
        b (d + 1) 0 (Fin.castSucc ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) *
        (a (d + 1) 0 (Fin.last d))⁻¹ := by
  simp only [sheetCocycleB]
  split_ifs
  rfl

private lemma sheetCocycleB_of_succ {d : ℕ} (hd : 0 < d) {q : ZMod d} (k : Fin d)
    (hq : q.val = k.val + 1) :
    sheetCocycleB d hd q = b (d + 1) 0 k.castSucc := by
  simp only [sheetCocycleB]
  split_ifs with h0
  · omega
  · congr 2
    apply Fin.ext
    dsimp
    omega

private def sheetPermYInv (d : ℕ) : Equiv.Perm (ZMod d × Orientable (d + 1) 0) :=
  wreathPerm 1 fun q ↦ if q.val + 1 = d then a (d + 1) 0 (Fin.last d) else 1

private def sheetPermHom (d : ℕ) (hd : 0 < d) :
    Orientable 2 0 →* Equiv.Perm (ZMod d × Orientable (d + 1) 0) :=
  let _ : NeZero d := ⟨hd.ne'⟩
  let σa₀ := wreathPerm 0 (sheetCocycleA d hd)
  let σb₀ := wreathPerm 0 (sheetCocycleB d hd)
  let σx := wreathPerm (0 : ZMod d) fun q ↦ b (d + 1) 0 (Fin.last d) * prefixComm d q.val
  let σy := (sheetPermYInv d)⁻¹
  lift ![σa₀, σx] ![σb₀, σy] Fin.elim0 <| by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    rw [h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Equiv.Perm.ext fun ⟨q', h⟩ ↦ ?_
    obtain ⟨q, rfl⟩ : ∃ q : ZMod d, q + 1 = q' := ⟨q' - 1, sub_add_cancel q' 1⟩
    have hq_lt : q.val < d := q.val_lt
    let e : Orientable (d + 1) 0 :=
      if q.val + 1 = d then a (d + 1) 0 (Fin.last d) else 1
    have hσy_step : σy (q + 1, h) = (q, e⁻¹ * h) := by
      simp [σy, sheetPermYInv, e]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hσy_step]
    have hσyInv_step :
        σy⁻¹ (q, b (d + 1) 0 (Fin.last d) * prefixComm d q.val * (e⁻¹ * h)) =
          (q + 1, e * (b (d + 1) 0 (Fin.last d) * prefixComm d q.val * (e⁻¹ * h))) := by
      simp [σy, sheetPermYInv, e]
    simp only [σx, wreathPerm_apply, add_zero, hσyInv_step, wreathPerm_symm_apply, sub_zero,
      σa₀, σb₀, Prod.mk.injEq, true_and]
    by_cases hwrap : q.val + 1 = d
    · have hq1_zero : q + 1 = (0 : ZMod d) := by
        calc
          q + 1 = ((q.val : ZMod d) + 1) := by rw [ZMod.natCast_zmod_val]
          _ = ((q.val + 1 : ℕ) : ZMod d) := by push_cast; rfl
          _ = (d : ZMod d) := by rw [hwrap]
          _ = 0 := ZMod.natCast_self d
      have hval0 : (q + 1).val = 0 := by rw [hq1_zero, ZMod.val_zero]
      have hq_eq : q.val = d - 1 := by omega
      have he : e = a (d + 1) 0 (Fin.last d) :=
        ite_eq_left_iff.mpr fun hne ↦ absurd hwrap hne
      rw [sheetCocycleA_of_val_eq_zero hd hval0, sheetCocycleB_of_val_eq_zero hd hval0,
        hval0, prefixComm_zero, mul_one, he, hq_eq]
      have hcomm_d :
          prefixComm d (d - 1) * handleComm d ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ *
            ((a (d + 1) 0 (Fin.last d))⁻¹ * (b (d + 1) 0 (Fin.last d))⁻¹ *
              a (d + 1) 0 (Fin.last d) * b (d + 1) 0 (Fin.last d)) = 1 := by
        have hp : prefixComm d d = prefixComm d (d - 1 + 1) :=
          congrArg (prefixComm d) (Nat.sub_add_cancel hd).symm
        have h := prefixComm_self_mul_last d
        rw [hp, prefixComm_succ_of_lt (Nat.sub_lt hd Nat.zero_lt_one)] at h
        exact h
      have hcyc :
          handleComm d ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ *
            ((a (d + 1) 0 (Fin.last d))⁻¹ * (b (d + 1) 0 (Fin.last d))⁻¹ *
              a (d + 1) 0 (Fin.last d) * b (d + 1) 0 (Fin.last d)) *
            prefixComm d (d - 1) = 1 := by
        calc
          _ = (prefixComm d (d - 1))⁻¹ *
                (prefixComm d (d - 1) * handleComm d ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ *
                  ((a (d + 1) 0 (Fin.last d))⁻¹ * (b (d + 1) 0 (Fin.last d))⁻¹ *
                    a (d + 1) 0 (Fin.last d) * b (d + 1) 0 (Fin.last d))) *
                prefixComm d (d - 1) := by group
          _ = 1 := by rw [hcomm_d]; group
      calc
        _ = a (d + 1) 0 (Fin.last d) *
              (handleComm d ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ *
                ((a (d + 1) 0 (Fin.last d))⁻¹ * (b (d + 1) 0 (Fin.last d))⁻¹ *
                  a (d + 1) 0 (Fin.last d) * b (d + 1) 0 (Fin.last d)) *
                prefixComm d (d - 1)) *
              (a (d + 1) 0 (Fin.last d))⁻¹ * h := by
          simp only [handleComm]
          group
        _ = h := by rw [hcyc]; group
    · have hlt : q.val + 1 < d := by omega
      have hq1_val : (q + 1).val = (⟨q.val, hq_lt⟩ : Fin d).val + 1 := by
        have hcast : q + 1 = ((q.val + 1 : ℕ) : ZMod d) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast_of_lt hlt]
      have he : e = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hwrap
      rw [sheetCocycleA_of_succ hd ⟨q.val, hq_lt⟩ hq1_val,
        sheetCocycleB_of_succ hd ⟨q.val, hq_lt⟩ hq1_val,
        hq1_val, he, show (⟨q.val, hq_lt⟩ : Fin d).val = q.val from rfl,
        prefixComm_succ_of_lt hq_lt]
      simp only [handleComm]
      group

private lemma perm_pow_apply_congr {α : Type*} (f : Equiv.Perm α) {a b : ℕ} (hab : a = b)
    (x : α) : (f ^ a) x = (f ^ b) x := by
  subst hab
  rfl

private lemma sheetPermYInv_pow_zero {d : ℕ} (hd : 0 < d) :
    ∀ m : ℕ, m < d → ∀ h : Orientable (d + 1) 0,
      (sheetPermYInv d ^ m) (0, h) = ((m : ZMod d), h)
  | 0, _, h => by simp
  | m + 1, hm, h => by
    let _ : NeZero d := ⟨hd.ne'⟩
    have hm_lt : m < d := Nat.lt_of_succ_lt hm
    rw [pow_succ', Equiv.Perm.mul_apply, sheetPermYInv_pow_zero hd m hm_lt h]
    have hval : (m : ZMod d).val = m := ZMod.val_natCast_of_lt hm_lt
    simp only [sheetPermYInv, wreathPerm_apply, hval, Nat.cast_add, Nat.cast_one]
    split_ifs with hwrap
    · omega
    · simp

private lemma sheetPermYInv_pow_self {d : ℕ} (hd : 0 < d) (h : Orientable (d + 1) 0) :
    (sheetPermYInv d ^ d) (0, h) = (0, a (d + 1) 0 (Fin.last d) * h) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  rw [perm_pow_apply_congr (sheetPermYInv d) hd_eq, pow_succ', Equiv.Perm.mul_apply,
    sheetPermYInv_pow_zero hd (d - 1) (Nat.sub_lt hd Nat.zero_lt_one) h]
  have hval : ((d - 1 : ℕ) : ZMod d).val = d - 1 :=
    ZMod.val_natCast_of_lt (Nat.sub_lt hd Nat.zero_lt_one)
  have hzero : ((d - 1 : ℕ) : ZMod d) + 1 = 0 := by
    calc
      ((d - 1 : ℕ) : ZMod d) + 1 = (((d - 1) + 1 : ℕ) : ZMod d) := by push_cast; rfl
      _ = (d : ZMod d) := by rw [← hd_eq]
      _ = 0 := ZMod.natCast_self d
  simp only [sheetPermYInv, wreathPerm_apply, hval, hzero]
  split_ifs with hwrap
  · rfl
  · omega

private lemma cyclicCoverHom_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (cyclicCoverHom d) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let σ := sheetPermHom d hd
  let ρ := σ.comp (cyclicCoverHom d)
  let S : Subgroup (Orientable (d + 1) 0) :=
    { carrier := {x | ∀ h : Orientable (d + 1) 0, ρ x (0, h) = (0, x * h)}
      one_mem' := fun h ↦ by simp [ρ]
      mul_mem' := fun {x y} hx hy h ↦ by
        rw [map_mul, Equiv.Perm.mul_apply, hy h, hx (y * h), mul_assoc]
      inv_mem' := fun {x} hx h ↦ by
        apply (ρ x).injective
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
          hx (x⁻¹ * h), mul_inv_cancel_left] }
  have haS : ∀ i : Fin (d + 1), a (d + 1) 0 i ∈ S := by
    refine Fin.lastCases ?_ (fun k ↦ ?_)
    · intro h
      have hρ : ρ (a (d + 1) 0 (Fin.last d)) = sheetPermYInv d ^ d := by
        simp [ρ, σ, cyclicCoverHom, cyclicCoverGenA, sheetPermHom]
      rw [hρ, sheetPermYInv_pow_self hd h]
    · intro h
      have hρ :
          ρ (a (d + 1) 0 k.castSucc) =
            (sheetPermYInv d ^ (k.val + 1))⁻¹ *
              (wreathPerm 0 (sheetCocycleA d hd) *
                (sheetPermYInv d ^ (k.val + 1))) := by
        simp [ρ, σ, cyclicCoverHom, cyclicCoverGenA, sheetPermHom, mul_assoc]
      rw [hρ]
      apply (sheetPermYInv d ^ (k.val + 1)).injective
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul, Equiv.Perm.mul_apply]
      by_cases hk : k.val + 1 = d
      · have hk_eq : k = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [perm_pow_apply_congr (sheetPermYInv d) hk,
          perm_pow_apply_congr (sheetPermYInv d) hk,
          sheetPermYInv_pow_self hd h, sheetPermYInv_pow_self hd,
          wreathPerm_apply, add_zero, sheetCocycleA_of_val_eq_zero hd ZMod.val_zero, hk_eq]
        group
      · have hlt : k.val + 1 < d := by have := k.isLt; omega
        rw [sheetPermYInv_pow_zero hd (k.val + 1) hlt h,
          sheetPermYInv_pow_zero hd (k.val + 1) hlt,
          wreathPerm_apply, add_zero,
          sheetCocycleA_of_succ hd k (ZMod.val_natCast_of_lt hlt)]
  have hbS : ∀ i : Fin (d + 1), b (d + 1) 0 i ∈ S := by
    refine Fin.lastCases ?_ (fun k ↦ ?_)
    · intro h
      have hρ :
          ρ (b (d + 1) 0 (Fin.last d)) =
            wreathPerm (0 : ZMod d) fun q ↦ b (d + 1) 0 (Fin.last d) * prefixComm d q.val := by
        simp [ρ, σ, cyclicCoverHom, cyclicCoverGenB, sheetPermHom]
      rw [hρ, wreathPerm_apply, add_zero, ZMod.val_zero, prefixComm_zero, mul_one]
    · intro h
      have hρ :
          ρ (b (d + 1) 0 k.castSucc) =
            (sheetPermYInv d ^ (k.val + 1))⁻¹ *
              (wreathPerm 0 (sheetCocycleB d hd) *
                (sheetPermYInv d ^ (k.val + 1))) := by
        simp [ρ, σ, cyclicCoverHom, cyclicCoverGenB, sheetPermHom, mul_assoc]
      rw [hρ]
      apply (sheetPermYInv d ^ (k.val + 1)).injective
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul, Equiv.Perm.mul_apply]
      by_cases hk : k.val + 1 = d
      · have hk_eq : k = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [perm_pow_apply_congr (sheetPermYInv d) hk,
          perm_pow_apply_congr (sheetPermYInv d) hk,
          sheetPermYInv_pow_self hd h, sheetPermYInv_pow_self hd,
          wreathPerm_apply, add_zero, sheetCocycleB_of_val_eq_zero hd ZMod.val_zero, hk_eq]
        group
      · have hlt : k.val + 1 < d := by have := k.isLt; omega
        rw [sheetPermYInv_pow_zero hd (k.val + 1) hlt h,
          sheetPermYInv_pow_zero hd (k.val + 1) hlt,
          wreathPerm_apply, add_zero,
          sheetCocycleB_of_succ hd k (ZMod.val_natCast_of_lt hlt)]
  have hS_top : ∀ x : Orientable (d + 1) 0, x ∈ S := by
    let ιS : Orientable (d + 1) 0 →* S :=
      lift (fun i ↦ ⟨a (d + 1) 0 i, haS i⟩) (fun i ↦ ⟨b (d + 1) 0 i, hbS i⟩) Fin.elim0 <| by
        apply Subtype.ext
        change S.subtype (TauCeti.SurfaceGroup.orientableWord _ _ _) = 1
        rw [TauCeti.SurfaceGroup.map_orientableWord]
        dsimp only [Subgroup.coe_subtype]
        have h0 : (fun j : Fin 0 ↦ ((Fin.elim0 j : S) : Orientable (d + 1) 0)) =
            peripheral (d + 1) 0 := funext fun j ↦ j.elim0
        rw [h0]
        exact orientableWord_a_b_peripheral (d + 1) 0
    have hcomp : S.subtype.comp ιS = .id (Orientable (d + 1) 0) :=
      hom_ext (fun i ↦ by simp [ιS]) (fun i ↦ by simp [ιS]) (fun j ↦ j.elim0)
    intro x
    have hx : (ιS x : Orientable (d + 1) 0) = x := DFunLike.congr_fun hcomp x
    exact hx ▸ (ιS x).2
  rw [injective_iff_map_eq_one]
  intro x hx
  have hact := hS_top x 1
  have h1 : ρ x (0, 1) = (0, 1) := by simp [ρ, hx]
  rw [h1, mul_one, Prod.mk.injEq] at hact
  exact hact.2.symm

/-- Every closed orientable surface group `Orientable g 0` of genus `g ≥ 2` embeds injectively into
the genus-two closed orientable surface group `Orientable 2 0` via the `(g - 1)`-sheeted cyclic
covering homomorphism. -/
theorem exists_injective_orientable_two {g : ℕ} (hg : 2 ≤ g) :
    ∃ ψ : Orientable g 0 →* Orientable 2 0, Function.Injective ψ := by
  obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ g = d + 1 := ⟨g - 1, by omega, by omega⟩
  exact ⟨cyclicCoverHom d, cyclicCoverHom_injective hd⟩

end CyclicCover

/-! ### 4. Baumslag's Theorem and Structural Corollaries for `Orientable g 0` -/

/-- **Gilbert Baumslag's theorem (1962)**: every closed orientable surface group `Orientable g 0`
is fully residually free. -/
theorem isFullyResiduallyFree (g : ℕ) :
    TauCeti.LimitGroup.IsFullyResiduallyFree (Orientable g 0) := by
  rcases g with _ | _ | n
  · exact TauCeti.LimitGroup.isFullyResiduallyFree_of_subsingleton
  · exact (TauCeti.LimitGroup.isLimitGroup_multiplicative_fin_int 2).isFullyResiduallyFree
      |>.of_injective (f := torusEquiv.toMonoidHom) torusEquiv.injective
  · obtain ⟨ψ, hψ⟩ := exists_injective_orientable_two (g := n + 2) (by omega)
    exact isFullyResiduallyFree_two.of_injective hψ

/-- Every closed orientable surface group `Orientable g 0` is a limit group. -/
theorem isLimitGroup (g : ℕ) : TauCeti.LimitGroup.IsLimitGroup (Orientable g 0) :=
  (isFullyResiduallyFree g).isLimitGroup

/-- Every closed orientable surface group `Orientable g 0` is residually free. -/
theorem isResiduallyFree (g : ℕ) : TauCeti.LimitGroup.IsResiduallyFree (Orientable g 0) :=
  (isFullyResiduallyFree g).isResiduallyFree

/-- Every closed orientable surface group `Orientable g 0` is residually `p`-finite for every
prime `p`. -/
theorem isResiduallyPFinite (g p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite (Orientable g 0) p :=
  (isResiduallyFree g).isResiduallyPFinite p

/-- Every closed orientable surface group `Orientable g 0` is torsion-free. -/
theorem isMulTorsionFree (g : ℕ) : IsMulTorsionFree (Orientable g 0) :=
  (isResiduallyFree g).isMulTorsionFree

/-- Every closed orientable surface group `Orientable g 0` has unique roots. -/
theorem hasUniqueRoots (g : ℕ) : HasUniqueRoots (Orientable g 0) :=
  (isResiduallyFree g).hasUniqueRoots

/-- Every closed orientable surface group `Orientable g 0` satisfies the CSA (conjugately separated
abelian) property. -/
theorem isCSA (g : ℕ) : Group.IsCSA (Orientable g 0) :=
  (isFullyResiduallyFree g).isCSA

/-- Every closed orientable surface group `Orientable g 0` is commutative-transitive on non-identity
elements. -/
theorem isCommTransitive (g : ℕ) : Group.IsCommTransitive (Orientable g 0) :=
  (isFullyResiduallyFree g).isCommTransitive

/-! ### 5. Commutativity, Solvability, and Amenability of `Orientable g 0` -/

/-- A closed orientable surface group `Orientable g 0` is commutative if and only if `g ≤ 1`. -/
theorem isMulCommutative_iff {g : ℕ} : IsMulCommutative (Orientable g 0) ↔ g ≤ 1 := by
  refine ⟨fun hcomm ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    have hg : 2 ≤ g := by omega
    let α : Fin g → FreeGroup (Fin 2) := fun i ↦
      if i.val = 0 then FreeGroup.of 0 else if i.val = 1 then FreeGroup.of 1 else 1
    let π : Orientable g 0 →* FreeGroup (Fin 2) :=
      lift α (fun _ ↦ 1) Fin.elim0 <| by
        rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
        apply List.prod_eq_one
        rintro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        simp
    have hi0 : (⟨0, by omega⟩ : Fin g).val = 0 := rfl
    have hi1 : (⟨1, by omega⟩ : Fin g).val = 1 := rfl
    have hmul :
        a g 0 ⟨0, by omega⟩ * a g 0 ⟨1, by omega⟩ =
          a g 0 ⟨1, by omega⟩ * a g 0 ⟨0, by omega⟩ := mul_comm' _ _
    have hF :
        FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 =
          FreeGroup.of 1 * FreeGroup.of 0 := by
      have := congrArg π hmul
      simpa [π, α, hi0, hi1] using this
    have hcomm_one : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr hF
    have hpp1 : Group.IsProperPower (1 : FreeGroup (Fin 2)) := by
      rw [Group.isProperPower_iff]
      exact ⟨1, 2, by omega, by simp⟩
    exact FreeGroup.not_isProperPower_commutator (a := (0 : Fin 2)) (b := 1) (by decide)
      (hcomm_one ▸ hpp1)
  · interval_cases g
    · exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · exact torusEquiv.symm.surjective.isMulCommutative

/-- A closed orientable surface group `Orientable g 0` is nilpotent if and only if `g ≤ 1`. -/
theorem isNilpotent_iff {g : ℕ} : Group.IsNilpotent (Orientable g 0) ↔ g ≤ 1 :=
  (isResiduallyFree g).isNilpotent_iff_isMulCommutative.trans isMulCommutative_iff

/-- A closed orientable surface group `Orientable g 0` is solvable if and only if `g ≤ 1`. -/
theorem isSolvable_iff {g : ℕ} : Group.IsSolvable (Orientable g 0) ↔ g ≤ 1 :=
  (isResiduallyFree g).isSolvable_iff_isMulCommutative.trans isMulCommutative_iff

/-- A discrete closed orientable surface group `Orientable g 0` is amenable if and only if
`g ≤ 1`. -/
theorem amenable_iff (g : ℕ)
    [TopologicalSpace (Orientable g 0)] [DiscreteTopology (Orientable g 0)] :
    TauCeti.Amenable (Orientable g 0) ↔ g ≤ 1 :=
  (isResiduallyFree g).amenable_iff_isMulCommutative.trans isMulCommutative_iff

/-- A closed orientable surface group `Orientable g 0` is elementary amenable if and only if
`g ≤ 1`. -/
theorem isElementaryAmenable_iff {g : ℕ} :
    Group.IsElementaryAmenable (Orientable g 0) ↔ g ≤ 1 := by
  let _ : TopologicalSpace (Orientable g 0) := ⊥
  have : DiscreteTopology (Orientable g 0) := ⟨rfl⟩
  refine ⟨fun h ↦ (amenable_iff g).mp h.amenable, fun hle ↦ ?_⟩
  have : Group.IsSolvable (Orientable g 0) := isSolvable_iff.mpr hle
  exact Group.IsElementaryAmenable.of_isSolvable

end TauCeti.SurfaceGroup.Orientable

/-! ### 6. Elementary and Discrete Amenability of `Nonorientable g 0` -/

namespace TauCeti.SurfaceGroup.Nonorientable

/-- The closed zero-crosscap surface group `Nonorientable 0 0` is trivial. -/
theorem subsingleton_zero_zero : Subsingleton (Nonorientable 0 0) := by
  refine ⟨fun x y ↦ ?_⟩
  have hid : MonoidHom.id (Nonorientable 0 0) = 1 :=
    hom_ext (fun i ↦ i.elim0) (fun j ↦ j.elim0)
  calc
    x = MonoidHom.id (Nonorientable 0 0) x := rfl
    _ = (1 : Nonorientable 0 0 →* Nonorientable 0 0) x := DFunLike.congr_fun hid x
    _ = 1 := rfl
    _ = (1 : Nonorientable 0 0 →* Nonorientable 0 0) y := rfl
    _ = MonoidHom.id (Nonorientable 0 0) y := (DFunLike.congr_fun hid y).symm
    _ = y := rfl

private abbrev FreeThreeInv :=
  (⊥ : SimpleGraph (Fin 3)).RightAngledCoxeterGroup

private noncomputable def freeTwoToFreeThreeInv : FreeGroup (Fin 2) →* FreeThreeInv :=
  FreeGroup.lift
    ![(⊥ : SimpleGraph (Fin 3)).racgSimple 1 * (⊥ : SimpleGraph (Fin 3)).racgSimple 0,
      (⊥ : SimpleGraph (Fin 3)).racgSimple 2 * (⊥ : SimpleGraph (Fin 3)).racgSimple 0]

private lemma freeTwoToFreeThreeInv_injective :
    Function.Injective freeTwoToFreeThreeInv := by
  let αx : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun a ↦ (FreeGroup.of a)⁻¹
  have hαx : αx.comp αx = .id _ := FreeGroup.ext_hom _ _ fun a ↦ by simp [αx]
  have hαy : (MonoidHom.id (FreeGroup (Fin 2))).comp (MonoidHom.id _) = .id _ := rfl
  have hcomm : αx.comp (.id _) = (MonoidHom.id _).comp αx := rfl
  let g : Fin 3 → FreeGroup (Fin 2) := ![1, FreeGroup.of 0, FreeGroup.of 1]
  let ρ : Fin 3 → Equiv.Perm (FreeGroup (Fin 2) × Bool × Bool) := fun v ↦
    Group.kleinFourPerm αx (.id _) hαx hαy hcomm (g v) true false
  have hsq : ∀ v : Fin 3, ρ v * ρ v = 1 := fun v ↦ by
    fin_cases v <;>
      (dsimp only [ρ]
       rw [Group.kleinFourPerm_mul]
       simp [αx, g, Group.kleinFourPerm_one])
  refine SimpleGraph.injective_of_racgLift_comp_eq_kleinFourLeftReg
    (⊥ : SimpleGraph (Fin 3)) αx (.id _) hαx hαy hcomm freeTwoToFreeThreeInv ρ hsq False.elim
    (FreeGroup.ext_hom _ _ fun a ↦ ?_)
  fin_cases a <;>
    (simp only [Fin.zero_eta, Fin.mk_one, MonoidHom.comp_apply, freeTwoToFreeThreeInv,
      FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
      SimpleGraph.racgLift_racgSimple, ρ, g]
     rw [Group.kleinFourPerm_mul]
     simp [αx, Group.kleinFourLeftReg_def])

private lemma isElementaryAmenable_of_le_two {g : ℕ} (hle : g ≤ 2) :
    Group.IsElementaryAmenable (Nonorientable g 0) := by
  interval_cases g
  · have := subsingleton_zero_zero
    exact .of_finite _
  · exact (Group.isElementaryAmenable_congr projectivePlaneEquiv).mpr (.of_finite _)
  · have hK :
        Group.IsElementaryAmenable
          (FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))) := by
      refine Group.IsElementaryAmenable.of_ker_le_range
        SemidirectProduct.inl SemidirectProduct.rightHom ?_
        Group.isElementaryAmenable_multiplicative_int
        Group.isElementaryAmenable_multiplicative_int
      intro x hx
      refine ⟨x.left, ?_⟩
      ext
      · rfl
      · exact hx.symm
    exact Group.IsElementaryAmenable.of_injective
      kleinBottleSemidirectEquiv.toMonoidHom kleinBottleSemidirectEquiv.injective hK

/-- A discrete closed non-orientable surface group `Nonorientable g 0` is amenable if and only if
`g ≤ 2`. -/
theorem amenable_iff (g : ℕ)
    [TopologicalSpace (Nonorientable g 0)] [DiscreteTopology (Nonorientable g 0)] :
    TauCeti.Amenable (Nonorientable g 0) ↔ g ≤ 2 := by
  refine ⟨fun ham ↦ ?_, fun hle ↦ (isElementaryAmenable_of_le_two hle).amenable⟩
  by_contra hgt
  have hg : 3 ≤ g := by omega
  let s : Fin 3 → FreeThreeInv := (⊥ : SimpleGraph (Fin 3)).racgSimple
  let κ : Fin g → FreeThreeInv := fun i ↦
    if i.val = 0 then s 0
    else if i.val = 1 then s 1
    else if i.val = 2 then s 2
    else 1
  let π : Nonorientable g 0 →* FreeThreeInv :=
    lift κ Fin.elim0 <| by
      rw [TauCeti.SurfaceGroup.nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
      apply List.prod_eq_one
      rintro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      dsimp only [κ]
      split_ifs <;> simp [s]
  have hs_mem : ∀ v : Fin 3, s v ∈ π.range := fun v ↦ by
    fin_cases v
    · exact ⟨c g 0 ⟨0, by omega⟩, by simp [π, κ]⟩
    · exact ⟨c g 0 ⟨1, by omega⟩, by simp [π, κ]⟩
    · exact ⟨c g 0 ⟨2, by omega⟩, by simp [π, κ]⟩
  have hπ_surj : Function.Surjective π := by
    let r : FreeThreeInv →* π.range :=
      (⊥ : SimpleGraph (Fin 3)).racgLift (fun v ↦ ⟨s v, hs_mem v⟩)
        (fun v ↦ Subtype.ext ((⊥ : SimpleGraph (Fin 3)).racgSimple_mul_self v))
        False.elim
    have hcomp : π.range.subtype.comp r = .id FreeThreeInv :=
      (⊥ : SimpleGraph (Fin 3)).racg_hom_ext fun v ↦ by simp [r, s]
    intro w
    obtain ⟨u, hu⟩ := (r w).2
    have hwu : (r w : FreeThreeInv) = w := DFunLike.congr_fun hcomp w
    exact ⟨u, hu.trans hwu⟩
  let _ : TopologicalSpace FreeThreeInv := ⊥
  have : DiscreteTopology FreeThreeInv := ⟨rfl⟩
  have hW_am : TauCeti.Amenable FreeThreeInv :=
    TauCeti.Amenable.of_denseRange
      ⟨π, continuous_of_discreteTopology⟩
      (fun w ↦ subset_closure (hπ_surj w))
  exact TauCeti.not_amenable_of_injective_freeGroup
    freeTwoToFreeThreeInv freeTwoToFreeThreeInv_injective hW_am

/-- A closed non-orientable surface group `Nonorientable g 0` is elementary amenable if and only if
`g ≤ 2`. -/
theorem isElementaryAmenable_iff {g : ℕ} :
    Group.IsElementaryAmenable (Nonorientable g 0) ↔ g ≤ 2 := by
  let _ : TopologicalSpace (Nonorientable g 0) := ⊥
  have : DiscreteTopology (Nonorientable g 0) := ⟨rfl⟩
  exact ⟨fun h ↦ (amenable_iff g).mp h.amenable, isElementaryAmenable_of_le_two⟩

end TauCeti.SurfaceGroup.Nonorientable
