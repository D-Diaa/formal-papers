/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Exponent.AssociatedLieRingKostrik.MultilinearAlgebra
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Multilinear Commutator Subgroups and Left-Normed Spanning in `FreeGroup (Fin p)`

This module establishes the free-group multilinear commutator calculus underlying the Magnus–Sanov
`(p - 1)`-Engel theorem:

* `multKer S`, `multCommSub S`, and `multErrSub S`: coordinate-erasing kernel intersection,
  inductively defined multilinear commutator subgroup, and higher-weight error subgroup in
  `FreeGroup (Fin p)`.
* `multKer_eq_multCommSub`: every element annihilated by all single-letter erasures `i ∈ S`
  belongs to `multCommSub S`.
* `multCommSub_map_le_lcs` and `multErrSub_map_le_lcs`: weight bounds mapping `multCommSub S`
  and `multErrSub S` into the lower central series of any group `G`.
* `magnusHom_eq_one_of_mem_multErrSub_univ`: the full-support error subgroup `multErrSub univ`
  lies in the kernel of `magnusHom p`.
* `leftNormedSub S i₀` and `multCommSub_le_leftNormed_sup_err`: modulo `multErrSub S`, every
  element of `multCommSub S` is a product of duplicate-free left-normed commutators rooted at `i₀`.

All proofs use standard Lean axioms.
-/

public section

namespace GroupTheory.EngelNobelingPrimeGraph

open Subgroup
open scoped commutatorElement

universe u

/-- Intersection of the coordinate-erasing kernels over all `i ∈ S`. -/
def multKer {p : ℕ} (S : Finset (Fin p)) : Subgroup (FreeGroup (Fin p)) :=
  ⨅ i ∈ S, (projFree (Finset.univ.erase i)).ker

/-- Membership characterization for `multKer S`. -/
@[simp] theorem mem_multKer_iff {p : ℕ} {S : Finset (Fin p)} {w : FreeGroup (Fin p)} :
    w ∈ multKer S ↔ ∀ i ∈ S, projFree (Finset.univ.erase i) w = 1 := by
  simp [multKer, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- Inductively defined multilinear commutator subgroup on `S ⊆ Fin p`. -/
def multCommSub {p : ℕ} (S : Finset (Fin p)) : Subgroup (FreeGroup (Fin p)) :=
  if h0 : S.card = 0 then ⊤
  else if h1 : S.card = 1 then
    ⨆ i ∈ S, Subgroup.normalClosure ({FreeGroup.of i} : Set (FreeGroup (Fin p)))
  else
    ⨆ (A : Finset (Fin p)) (hAS : A ⊂ S) (_ : A.Nonempty),
      have hA_lt : A.card < S.card := Finset.card_lt_card hAS
      have hSA_lt : (S \ A).card < S.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 ‹A.Nonempty›)
      ⁅multCommSub A, multCommSub (S \ A)⁆
termination_by S.card

/-- Inductively defined higher-weight error subgroup inside `multCommSub S`. -/
def multErrSub {p : ℕ} (S : Finset (Fin p)) : Subgroup (FreeGroup (Fin p)) :=
  if h0 : S.card = 0 then ⊤
  else if h1 : S.card = 1 then ⁅multCommSub S, ⊤⁆
  else
    ⁅multCommSub S, ⊤⁆ ⊔
      ⨆ (A : Finset (Fin p)) (hAS : A ⊂ S) (_ : A.Nonempty),
        have hA_lt : A.card < S.card := Finset.card_lt_card hAS
        have hSA_lt : (S \ A).card < S.card :=
          Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 ‹A.Nonempty›)
        ⁅multErrSub A, multCommSub (S \ A)⁆ ⊔ ⁅multCommSub A, multErrSub (S \ A)⁆
termination_by S.card

private lemma multCommSub_singleton {p : ℕ} (i : Fin p) :
    multCommSub ({i} : Finset (Fin p)) =
      Subgroup.normalClosure ({FreeGroup.of i} : Set (FreeGroup (Fin p))) := by
  rw [multCommSub]; simp

private lemma multCommSub_eq_iSup {p : ℕ} {S : Finset (Fin p)} (h2 : 2 ≤ S.card) :
    multCommSub S =
      ⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
        ⁅multCommSub A, multCommSub (S \ A)⁆ := by
  conv_lhs => rw [multCommSub]
  have h0 : S.card ≠ 0 := by omega
  have h1 : S.card ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte]

private lemma multErrSub_singleton {p : ℕ} (i : Fin p) :
    multErrSub ({i} : Finset (Fin p)) = ⁅multCommSub ({i} : Finset (Fin p)), ⊤⁆ := by
  rw [multErrSub]; simp

/-- Unfolding of `multErrSub S` when `2 ≤ S.card`. -/
theorem multErrSub_eq_sup {p : ℕ} {S : Finset (Fin p)} (h2 : 2 ≤ S.card) :
    multErrSub S = ⁅multCommSub S, ⊤⁆ ⊔
      ⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
        ⁅multErrSub A, multCommSub (S \ A)⁆ ⊔ ⁅multCommSub A, multErrSub (S \ A)⁆ := by
  conv_lhs => rw [multErrSub]
  have h0 : S.card ≠ 0 := by omega
  have h1 : S.card ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte]

private lemma comm_le_multCommSub_union {p : ℕ} {A B : Finset (Fin p)} (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ⁅multCommSub A, multCommSub B⁆ ≤ multCommSub (A ∪ B) := by
  have hc2 : 2 ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hAB]; have := hAne.card_pos; have := hBne.card_pos; omega
  have hss : A ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun h ↦ by
      obtain ⟨j, hj⟩ := hBne
      exact Finset.disjoint_right.mp hAB hj (by rw [h]; exact Finset.mem_union_right _ hj)⟩
  rw [multCommSub_eq_iSup hc2]
  refine le_iSup_of_le A (le_iSup_of_le hss (le_iSup_of_le hAne ?_))
  rw [Finset.union_sdiff_cancel_left hAB]

private lemma normal_iSup_of_normal {G : Type*} [Group G] {ι : Sort*} {H : ι → Subgroup G}
    (h : ∀ i, (H i).Normal) : (⨆ i, H i).Normal where
  conj_mem x hx g := by
    rw [Subgroup.iSup_eq_closure] at hx ⊢
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, (h i).conj_mem y hi g⟩)
    | one => simp
    | mul a b _ _ ha hb =>
      rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
      exact Subgroup.mul_mem _ ha hb
    | inv a _ ha =>
      rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ ha

private lemma normalClosure_singleton_le {G : Type*} [Group G] {a : G} {H : Subgroup G}
    (h : ∀ u : G, u * a * u⁻¹ ∈ H) : Subgroup.normalClosure ({a} : Set G) ≤ H := by
  rw [Subgroup.normalClosure, Subgroup.closure_le]
  intro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
  rcases Set.mem_singleton_iff.mp hy with rfl
  rcases isConj_iff.mp hxy with ⟨u, rfl⟩
  exact h u

private lemma err_comm_le_multErrSub_union {p : ℕ} {A B : Finset (Fin p)} (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ⁅multErrSub A, multCommSub B⁆ ≤ multErrSub (A ∪ B) := by
  have hc2 : 2 ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hAB]; have := hAne.card_pos; have := hBne.card_pos; omega
  have hss : A ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun h ↦ by
      obtain ⟨j, hj⟩ := hBne
      exact Finset.disjoint_right.mp hAB hj (by rw [h]; exact Finset.mem_union_right _ hj)⟩
  rw [multErrSub_eq_sup hc2]
  refine le_trans ?_ le_sup_right
  refine le_iSup_of_le A (le_iSup_of_le hss (le_iSup_of_le hAne ?_))
  rw [Finset.union_sdiff_cancel_left hAB]
  exact le_sup_left

private lemma comm_top_le_multErrSub {p : ℕ} {S : Finset (Fin p)} (hS : S.Nonempty) :
    ⁅multCommSub S, ⊤⁆ ≤ multErrSub S := by
  rcases Nat.lt_or_ge S.card 2 with hlt | hge
  · have hc1 : S.card = 1 := by have := hS.card_pos; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [multErrSub_singleton]
  · rw [multErrSub_eq_sup hge]; exact le_sup_left

/-- `multCommSub S` is normal in `FreeGroup (Fin p)`. -/
theorem multCommSub_normal {p : ℕ} (S : Finset (Fin p)) : (multCommSub S).Normal := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [multCommSub]; simp [hcard]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [multCommSub_singleton]; infer_instance
    · rw [multCommSub_eq_iSup (by omega)]
      refine normal_iSup_of_normal fun A ↦ normal_iSup_of_normal fun hAS ↦
        normal_iSup_of_normal fun hAne ↦ ?_
      have := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) A rfl
      have hltB : (S \ A).card < n + 2 := by
        rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
      have := ih (S \ A).card hltB (S \ A) rfl
      infer_instance

/-- `multErrSub S` is normal in `FreeGroup (Fin p)`. -/
theorem multErrSub_normal {p : ℕ} (S : Finset (Fin p)) : (multErrSub S).Normal := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [multErrSub]; simp [hcard]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [multErrSub_singleton]
      have := multCommSub_normal ({i} : Finset (Fin p))
      infer_instance
    · rw [multErrSub_eq_sup (by omega)]
      have := multCommSub_normal S
      have : (⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
          ⁅multErrSub A, multCommSub (S \ A)⁆ ⊔ ⁅multCommSub A, multErrSub (S \ A)⁆).Normal := by
        refine normal_iSup_of_normal fun A ↦ normal_iSup_of_normal fun hAS ↦
          normal_iSup_of_normal fun hAne ↦ ?_
        have := multCommSub_normal A
        have := multCommSub_normal (S \ A)
        have := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) A rfl
        have hltB : (S \ A).card < n + 2 := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
        have := ih (S \ A).card hltB (S \ A) rfl
        infer_instance
      infer_instance

private lemma multCommSub_le_multKer {p : ℕ} (S : Finset (Fin p)) :
    multCommSub S ≤ multKer S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [Finset.card_eq_zero.mp hcard]; simp [multKer]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [multCommSub_singleton, multKer]
      simp only [Finset.mem_singleton, iInf_iInf_eq_left]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl; simp [MonoidHom.mem_ker, projFree_of]
    · rw [multCommSub_eq_iSup (by omega)]
      refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
      have hA := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) A rfl
      have hltB : (S \ A).card < n + 2 := by
        rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
      have hB := ih (S \ A).card hltB (S \ A) rfl
      rw [multKer]
      refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
      have : ((projFree (Finset.univ.erase i)).ker).Normal := MonoidHom.normal_ker _
      by_cases hiA : i ∈ A
      · exact (Subgroup.commutator_mono (hA.trans (iInf₂_le i hiA)) le_top).trans
          (Subgroup.commutator_le_left _ _)
      · exact (Subgroup.commutator_mono le_top
          (hB.trans (iInf₂_le i (Finset.mem_sdiff.mpr ⟨hi, hiA⟩)))).trans
          (Subgroup.commutator_le_right _ _)

private lemma multKer_singleton {p : ℕ} (i : Fin p) :
    multKer ({i} : Finset (Fin p)) = multCommSub ({i} : Finset (Fin p)) := by
  refine le_antisymm ?_ (multCommSub_le_multKer _)
  rw [multCommSub_singleton, multKer]
  simp only [Finset.mem_singleton, iInf_iInf_eq_left]
  set N : Subgroup (FreeGroup (Fin p)) := Subgroup.normalClosure {FreeGroup.of i}
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  let q : FreeGroup (Fin p) →* FreeGroup (Fin p) ⧸ N := QuotientGroup.mk' N
  have hcomp : q.comp (projFree (Finset.univ.erase i)) = q := by
    ext j; simp only [MonoidHom.comp_apply, projFree_of]
    by_cases hji : j = i
    · subst hji
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, map_one]
      symm; rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    · simp [hji]
  have hq : q g = 1 := by
    have := congrArg (fun f : FreeGroup (Fin p) →* FreeGroup (Fin p) ⧸ N ↦ f g) hcomp
    simpa [hg] using this.symm
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hq
  exact hq

private lemma projFree_mem_multCommSub {p : ℕ} {S : Finset (Fin p)} {k : Fin p} (hk : k ∉ S)
    (hS : S.Nonempty) : ∀ a ∈ multCommSub S, projFree (Finset.univ.erase k) a ∈ multCommSub S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact absurd (Finset.card_eq_zero.mp hcard) hS.ne_empty
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      have hik : i ≠ k := fun h ↦ hk (by simp [h])
      rw [multCommSub_singleton]; intro a ha
      have hsub : ({FreeGroup.of i} : Set (FreeGroup (Fin p))) ⊆
          ((Subgroup.normalClosure ({FreeGroup.of i} :
            Set (FreeGroup (Fin p)))).comap (projFree (Finset.univ.erase k)) :
            Set (FreeGroup (Fin p))) := by
        rintro _ rfl
        simp only [SetLike.mem_coe, Subgroup.mem_comap, projFree_of, Finset.mem_erase,
          Finset.mem_univ, and_true, ne_eq, hik, not_false_eq_true, ↓reduceIte]
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
      exact Subgroup.normalClosure_le_normal hsub ha
    · rw [multCommSub_eq_iSup (by omega)]
      intro a ha
      let H : Subgroup (FreeGroup (Fin p)) :=
        (⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
          ⁅multCommSub A, multCommSub (S \ A)⁆).comap (projFree (Finset.univ.erase k))
      have hle : (⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
          ⁅multCommSub A, multCommSub (S \ A)⁆) ≤ H := by
        refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
        have hkA : k ∉ A := fun h ↦ hk (hAS.1 h)
        have hkB : k ∉ S \ A := fun h ↦ hk (Finset.mem_sdiff.mp h).1
        have hBne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAS.2 h)
        have hA_ih := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) hkA hAne rfl
        have hltB : (S \ A).card < n + 2 := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
        have hB_ih := ih (S \ A).card hltB hkB hBne rfl
        rw [Subgroup.commutator_le]; intro x hx y hy
        simp only [H, Subgroup.mem_comap, map_commutatorElement]
        have hle' : ⁅multCommSub A, multCommSub (S \ A)⁆ ≤
            ⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
              ⁅multCommSub A, multCommSub (S \ A)⁆ :=
          le_iSup_of_le A (le_iSup_of_le hAS (le_iSup_of_le hAne le_rfl))
        exact hle' (Subgroup.commutator_mem_commutator (hA_ih x hx) (hB_ih y hy))
      exact hle ha

private lemma mul_inv_projFree_mem_multCommSub_insert {p : ℕ} {S : Finset (Fin p)} {k : Fin p}
    (hk : k ∉ S) (hS : S.Nonempty) :
    ∀ a ∈ multCommSub S, a * (projFree (Finset.univ.erase k) a)⁻¹ ∈ multCommSub (insert k S) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have hNins : (multCommSub (insert k S)).Normal := multCommSub_normal _
    have hkS : ⁅multCommSub ({k} : Finset (Fin p)), multCommSub S⁆ ≤ multCommSub (insert k S) := by
      have hU : ({k} : Finset (Fin p)) ∪ S = insert k S := Finset.singleton_union k S
      rw [← hU]
      exact comm_le_multCommSub_union (Finset.disjoint_singleton_left.mpr hk)
        (Finset.singleton_nonempty k) hS
    let Gprop : Subgroup (FreeGroup (Fin p)) :=
      { carrier := { a | a * (projFree (Finset.univ.erase k) a)⁻¹ ∈ multCommSub (insert k S) }
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          change x * y * (projFree (Finset.univ.erase k) (x * y))⁻¹ ∈ multCommSub (insert k S)
          rw [map_mul, mul_inv_rev]
          have hEq : x * y * ((projFree (Finset.univ.erase k) y)⁻¹ *
              (projFree (Finset.univ.erase k) x)⁻¹) =
              (x * (projFree (Finset.univ.erase k) x)⁻¹) *
              ((projFree (Finset.univ.erase k) x) *
                (y * (projFree (Finset.univ.erase k) y)⁻¹) *
                (projFree (Finset.univ.erase k) x)⁻¹) := by group
          rw [hEq]; exact (multCommSub _).mul_mem hx (hNins.conj_mem _ hy _)
        inv_mem' := fun {x} hx ↦ by
          change x⁻¹ * (projFree (Finset.univ.erase k) x⁻¹)⁻¹ ∈ multCommSub (insert k S)
          rw [map_inv, inv_inv]
          have hEq : x⁻¹ * projFree (Finset.univ.erase k) x =
              x⁻¹ * (x * (projFree (Finset.univ.erase k) x)⁻¹)⁻¹ * x := by group
          rw [hEq]; exact hNins.conj_mem' _ ((multCommSub _).inv_mem hx) _ }
    rcases n with _ | _ | n
    · exact absurd (Finset.card_eq_zero.mp hcard) hS.ne_empty
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      have hik : i ≠ k := fun h ↦ hk (by simp [h])
      intro a ha; change a ∈ Gprop; rw [multCommSub_singleton] at ha
      have hconj : ∀ u : FreeGroup (Fin p), u * FreeGroup.of i * u⁻¹ ∈ Gprop := by
        intro u
        change (u * FreeGroup.of i * u⁻¹) *
            (projFree (Finset.univ.erase k) (u * FreeGroup.of i * u⁻¹))⁻¹ ∈
            multCommSub (insert k {i})
        set u₀ := projFree (Finset.univ.erase k) u
        set v := u * u₀⁻¹
        have hv : v ∈ multCommSub ({k} : Finset (Fin p)) := by
          rw [← multKer_singleton, multKer]
          simp only [Finset.mem_singleton, iInf_iInf_eq_left, MonoidHom.mem_ker, map_mul, map_inv,
            v, u₀]
          have hidem := congrArg (fun f : FreeGroup (Fin p) →* FreeGroup (Fin p) ↦ f u)
            (projFree_comp (Finset.univ.erase k) (Finset.univ.erase k))
          simp only [MonoidHom.comp_apply, Finset.inter_self] at hidem
          rw [hidem, mul_inv_cancel]
        have hi0 : projFree (Finset.univ.erase k) (FreeGroup.of i) = FreeGroup.of i := by
          simp [projFree_of, hik]
        have hEq : (u * FreeGroup.of i * u⁻¹) *
            (projFree (Finset.univ.erase k) (u * FreeGroup.of i * u⁻¹))⁻¹ =
            ⁅v, u₀ * FreeGroup.of i * u₀⁻¹⁆ := by
          rw [map_mul, map_mul, map_inv, hi0, commutatorElement_def]; simp only [v, u₀]; group
        rw [hEq]
        exact hkS (Subgroup.commutator_mem_commutator hv (by
          rw [multCommSub_singleton]
          exact (inferInstance : (Subgroup.normalClosure ({FreeGroup.of i} :
            Set (FreeGroup (Fin p)))).Normal).conj_mem _
            (Subgroup.subset_normalClosure (Set.mem_singleton _)) u₀))
      exact normalClosure_singleton_le hconj ha
    · rw [multCommSub_eq_iSup (by omega)]
      intro a ha; change a ∈ Gprop
      have hle : (⨆ (A : Finset (Fin p)) (_ : A ⊂ S) (_ : A.Nonempty),
          ⁅multCommSub A, multCommSub (S \ A)⁆) ≤ Gprop := by
        refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
        have hkA : k ∉ A := fun h ↦ hk (hAS.1 h)
        have hkB : k ∉ S \ A := fun h ↦ hk (Finset.mem_sdiff.mp h).1
        have hBne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAS.2 h)
        have hA_ih := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) hkA hAne rfl
        have hltB : (S \ A).card < n + 2 := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
        have hB_ih := ih (S \ A).card hltB hkB hBne rfl
        have hle_k : ∀ T : Finset (Fin p),
            multCommSub (insert k T) ≤ multCommSub ({k} : Finset (Fin p)) :=
          fun T ↦ by
            rw [← multKer_singleton]
            refine (multCommSub_le_multKer _).trans ?_
            rw [multKer, multKer]; simp only [Finset.mem_singleton, iInf_iInf_eq_left]
            exact iInf₂_le k (Finset.mem_insert_self k T)
        have hAkB :
            ⁅multCommSub (insert k A), multCommSub (S \ A)⁆ ≤ multCommSub (insert k S) := by
          have hU : insert k A ∪ (S \ A) = insert k S := by
            rw [Finset.insert_union, Finset.union_sdiff_of_subset hAS.1]
          rw [← hU]
          exact comm_le_multCommSub_union
            (Finset.disjoint_insert_left.mpr ⟨hkB, Finset.disjoint_sdiff⟩)
            (Finset.insert_nonempty k A) hBne
        have hABk :
            ⁅multCommSub A, multCommSub (insert k (S \ A))⁆ ≤ multCommSub (insert k S) := by
          have hU : A ∪ insert k (S \ A) = insert k S := by
            rw [Finset.union_insert, Finset.union_sdiff_of_subset hAS.1]
          rw [← hU]
          exact comm_le_multCommSub_union
            (Finset.disjoint_insert_right.mpr ⟨hkA, Finset.disjoint_sdiff⟩)
            hAne (Finset.insert_nonempty k _)
        rw [Subgroup.commutator_le]; intro x hx y hy
        change ⁅x, y⁆ * (projFree (Finset.univ.erase k) ⁅x, y⁆)⁻¹ ∈ multCommSub (insert k S)
        set x₀ := projFree (Finset.univ.erase k) x
        set y₀ := projFree (Finset.univ.erase k) y
        set x' := x * x₀⁻¹
        set y' := y * y₀⁻¹
        have hx' : x' ∈ multCommSub (insert k A) := hA_ih x hx
        have hy' : y' ∈ multCommSub (insert k (S \ A)) := hB_ih y hy
        have hx₀ : x₀ ∈ multCommSub A := projFree_mem_multCommSub hkA hAne x hx
        have hy₀ : y₀ ∈ multCommSub (S \ A) := projFree_mem_multCommSub hkB hBne y hy
        have hc₀ : ⁅x₀, y₀⁆ ∈ multCommSub S := by
          rw [← Finset.union_sdiff_of_subset hAS.1]
          exact comm_le_multCommSub_union Finset.disjoint_sdiff hAne hBne
            (Subgroup.commutator_mem_commutator hx₀ hy₀)
        have hcomm_eq : ⁅x, y⁆ * (projFree (Finset.univ.erase k) ⁅x, y⁆)⁻¹ =
            (x' * ⁅x₀, y'⁆ * x'⁻¹) * (x' * ⁅y', ⁅x₀, y₀⁆⁆ * x'⁻¹) *
            ⁅x', ⁅x₀, y₀⁆⁆ * (⁅x₀, y₀⁆ * ⁅x', y⁆ * ⁅x₀, y₀⁆⁻¹) := by
          rw [map_commutatorElement]; simp only [commutatorElement_def, x', y', x₀, y₀]; group
        rw [hcomm_eq]
        exact (multCommSub _).mul_mem ((multCommSub _).mul_mem ((multCommSub _).mul_mem
          (hNins.conj_mem _ (hABk (Subgroup.commutator_mem_commutator hx₀ hy')) _)
          (hNins.conj_mem _ (hkS (Subgroup.commutator_mem_commutator (hle_k _ hy') hc₀)) _))
          (hkS (Subgroup.commutator_mem_commutator (hle_k _ hx') hc₀)))
          (hNins.conj_mem _ (hAkB (Subgroup.commutator_mem_commutator hx' hy)) _)
      exact hle ha

/-- **Multilinear kernel theorem**: for every nonempty `S ⊆ Fin p`, `multKer S = multCommSub S`. -/
theorem multKer_eq_multCommSub {p : ℕ} {S : Finset (Fin p)} (hS : S.Nonempty) :
    multKer S = multCommSub S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd rfl hS.ne_empty
  | @insert k S hk ih =>
    by_cases hSne : S.Nonempty
    · refine le_antisymm ?_ (multCommSub_le_multKer _)
      intro w hw
      have hwS : w ∈ multCommSub S := by
        rw [← ih hSne, multKer]
        refine Subgroup.mem_iInf.mpr fun i ↦ Subgroup.mem_iInf.mpr fun hi ↦ ?_
        have hle : multKer (insert k S) ≤ (projFree (Finset.univ.erase i)).ker :=
          iInf₂_le i (Finset.mem_insert_of_mem hi)
        exact hle hw
      have hwk : projFree (Finset.univ.erase k) w = 1 := by
        have hle : multKer (insert k S) ≤ (projFree (Finset.univ.erase k)).ker :=
          iInf₂_le k (Finset.mem_insert_self k S)
        exact MonoidHom.mem_ker.mp (hle hw)
      simpa [hwk] using mul_inv_projFree_mem_multCommSub_insert hk hSne w hwS
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; exact multKer_singleton k

private lemma nonempty_finset_strong_ind {α : Type*} [DecidableEq α] {P : Finset α → Prop}
    (h1 : ∀ i : α, P {i})
    (hstep : ∀ S : Finset α, 2 ≤ S.card →
      (∀ A ⊂ S, A.Nonempty → P A ∧ P (S \ A) ∧ (S \ A).Nonempty) → P S)
    {S : Finset α} (hS : S.Nonempty) : P S := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact absurd (Finset.card_eq_zero.mp hcard) hS.ne_empty
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard; exact h1 i
    · refine hstep S (by omega) fun A hAS hAne ↦ ?_
      have hBne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAS.2 h)
      exact ⟨ih A.card (hcard ▸ Finset.card_lt_card hAS) hAne rfl,
        ih (S \ A).card (hcard ▸ Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)) hBne rfl,
        hBne⟩

/-- Weight bound for `multCommSub S` under any homomorphism mapping `of i` into `γ_{m i}(G)`. -/
theorem multCommSub_map_le_lcs {p : ℕ} {G : Type u} [Group G] (m : Fin p → ℕ)
    (φ : FreeGroup (Fin p) →* G)
    (hφ : ∀ i : Fin p, φ (FreeGroup.of i) ∈ (⊤ : Subgroup G).lowerCentralSeries (m i))
    {S : Finset (Fin p)} (hS : S.Nonempty) :
    (multCommSub S).map φ ≤
      (⊤ : Subgroup G).lowerCentralSeries ((∑ i ∈ S, (m i + 1)) - 1) := by
  classical
  refine nonempty_finset_strong_ind
    (P := fun S ↦ (multCommSub S).map φ ≤
      (⊤ : Subgroup G).lowerCentralSeries ((∑ i ∈ S, (m i + 1)) - 1))
    (fun i ↦ ?_) (fun S h2 ih ↦ ?_) hS
  · rw [multCommSub_singleton, Finset.sum_singleton, Nat.add_sub_cancel,
      Subgroup.map_le_iff_le_comap]
    exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact hφ i)
  · rw [multCommSub_eq_iSup h2, Subgroup.map_le_iff_le_comap]
    refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
    obtain ⟨hA, hB, hBne⟩ := ih A hAS hAne
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator]
    refine (Subgroup.commutator_mono hA hB).trans
      ((Subgroup.commutator_top_lowerCentralSeries_le G _ _).trans ?_)
    have hsum : ∑ i ∈ A, (m i + 1) + ∑ i ∈ S \ A, (m i + 1) = ∑ i ∈ S, (m i + 1) := by
      rw [add_comm]; exact Finset.sum_sdiff hAS.1
    have hApos : 1 ≤ ∑ i ∈ A, (m i + 1) := by
      obtain ⟨a, ha⟩ := hAne
      exact le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
        (fun _ _ ↦ Nat.zero_le _) ha)
    have hBpos : 1 ≤ ∑ i ∈ S \ A, (m i + 1) := by
      obtain ⟨b, hb⟩ := hBne
      exact le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
        (fun _ _ ↦ Nat.zero_le _) hb)
    rw [show ((∑ i ∈ A, (m i + 1)) - 1) + ((∑ i ∈ S \ A, (m i + 1)) - 1) + 1 =
      (∑ i ∈ S, (m i + 1)) - 1 by omega]

/-- Higher-weight bound for `multErrSub S` under any homomorphism mapping `of i`
into `γ_{m i}(G)`. -/
theorem multErrSub_map_le_lcs {p : ℕ} {G : Type u} [Group G] (m : Fin p → ℕ)
    (φ : FreeGroup (Fin p) →* G)
    (hφ : ∀ i : Fin p, φ (FreeGroup.of i) ∈ (⊤ : Subgroup G).lowerCentralSeries (m i))
    {S : Finset (Fin p)} (hS : S.Nonempty) :
    (multErrSub S).map φ ≤ (⊤ : Subgroup G).lowerCentralSeries (∑ i ∈ S, (m i + 1)) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have hSpos : 1 ≤ ∑ i ∈ S, (m i + 1) := by
      obtain ⟨a, ha⟩ := hS
      exact le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
        (fun _ _ ↦ Nat.zero_le _) ha)
    have htop : (⁅multCommSub S, ⊤⁆ : Subgroup (FreeGroup (Fin p))).map φ ≤
        (⊤ : Subgroup G).lowerCentralSeries (∑ i ∈ S, (m i + 1)) := by
      rw [Subgroup.map_commutator]
      refine (Subgroup.commutator_mono (multCommSub_map_le_lcs m φ hφ hS) le_top).trans ?_
      simpa [show (∑ i ∈ S, (m i + 1)) - 1 + 0 + 1 = ∑ i ∈ S, (m i + 1) by omega] using
        Subgroup.commutator_top_lowerCentralSeries_le G ((∑ i ∈ S, (m i + 1)) - 1) 0
    rcases n with _ | _ | n
    · exact absurd (Finset.card_eq_zero.mp hcard) hS.ne_empty
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [multErrSub_singleton]; exact htop
    · rw [multErrSub_eq_sup (by omega), Subgroup.map_sup]
      refine sup_le htop ?_
      rw [Subgroup.map_le_iff_le_comap]
      refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
      have hBne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAS.2 h)
      have hsum : ∑ i ∈ A, (m i + 1) + ∑ i ∈ S \ A, (m i + 1) = ∑ i ∈ S, (m i + 1) := by
        rw [add_comm]; exact Finset.sum_sdiff hAS.1
      have hApos : 1 ≤ ∑ i ∈ A, (m i + 1) := by
        obtain ⟨a, ha⟩ := hAne
        exact le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
          (fun _ _ ↦ Nat.zero_le _) ha)
      have hBpos : 1 ≤ ∑ i ∈ S \ A, (m i + 1) := by
        obtain ⟨b, hb⟩ := hBne
        exact le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
          (fun _ _ ↦ Nat.zero_le _) hb)
      rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_sup, Subgroup.map_commutator,
        Subgroup.map_commutator]
      refine sup_le ?_ ?_
      · have h1 := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) hAne rfl
        refine (Subgroup.commutator_mono h1 (multCommSub_map_le_lcs m φ hφ hBne)).trans ?_
        simpa [show (∑ i ∈ A, (m i + 1)) + ((∑ i ∈ S \ A, (m i + 1)) - 1) + 1 =
          ∑ i ∈ S, (m i + 1) by omega] using Subgroup.commutator_top_lowerCentralSeries_le G
          (∑ i ∈ A, (m i + 1)) ((∑ i ∈ S \ A, (m i + 1)) - 1)
      · have hltB : (S \ A).card < n + 2 := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
        have h2 := ih (S \ A).card hltB hBne rfl
        refine (Subgroup.commutator_mono (multCommSub_map_le_lcs m φ hφ hAne) h2).trans ?_
        simpa [show ((∑ i ∈ A, (m i + 1)) - 1) + (∑ i ∈ S \ A, (m i + 1)) + 1 =
          ∑ i ∈ S, (m i + 1) by omega] using Subgroup.commutator_top_lowerCentralSeries_le G
          ((∑ i ∈ A, (m i + 1)) - 1) (∑ i ∈ S \ A, (m i + 1))

private def mlMinLenSub (p k : ℕ) : Subgroup (FreeGroup (Fin p)) where
  carrier := { g | MLMinLen k ((magnusHom p g : MLAlg p) - 1) }
  one_mem' := by
    change MLMinLen k ((magnusHom p 1 : MLAlg p) - 1)
    rw [map_one, Units.val_one, sub_self]; exact mlMinLen_zero
  mul_mem' := fun {x y} hx hy ↦ by
    change MLMinLen k ((magnusHom p (x * y) : MLAlg p) - 1)
    have hEq : (magnusHom p (x * y) : MLAlg p) - 1 =
        ((magnusHom p x : MLAlg p) - 1) + ((magnusHom p y : MLAlg p) - 1) +
        ((magnusHom p x : MLAlg p) - 1) * ((magnusHom p y : MLAlg p) - 1) := by
      rw [map_mul, Units.val_mul]; noncomm_ring
    rw [hEq]
    exact mlMinLen_add (mlMinLen_add hx hy)
      (mlMinLen_mono (Nat.le_add_right k k) (mlMinLen_mul hx hy))
  inv_mem' := fun {x} hx ↦ by
    change MLMinLen k ((magnusHom p x⁻¹ : MLAlg p) - 1)
    have hEq : (magnusHom p x⁻¹ : MLAlg p) - 1 =
        -((magnusHom p x : MLAlg p) - 1) * (magnusHom p x⁻¹ : MLAlg p) := by
      rw [neg_mul, sub_mul, one_mul, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]; abel
    rw [hEq]
    simpa using mlMinLen_mul (mlMinLen_neg hx) (mlMinLen_zero_all _)

private lemma multCommSub_le_mlMinLenSub {p : ℕ} {S : Finset (Fin p)} (hS : S.Nonempty) :
    multCommSub S ≤ mlMinLenSub p S.card := by
  classical
  refine nonempty_finset_strong_ind (P := fun S ↦ multCommSub S ≤ mlMinLenSub p S.card)
    (fun _ g _ ↦ mlMinLen_one_magnusHom g) (fun S h2 ih ↦ ?_) hS
  rw [multCommSub_eq_iSup h2]
  refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
  obtain ⟨hA, hB, _⟩ := ih A hAS hAne
  rw [Subgroup.commutator_le]; intro x hx y hy
  have hcard_eq : A.card + (S \ A).card = S.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hAS.1
  rw [← hcard_eq]
  exact mlMinLen_commutator_magnusHom (hA hx) (hB hy)

private lemma multErrSub_le_mlMinLenSub {p : ℕ} {S : Finset (Fin p)} (hS : S.Nonempty) :
    multErrSub S ≤ mlMinLenSub p (S.card + 1) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have htop : ⁅multCommSub S, ⊤⁆ ≤ mlMinLenSub p (n + 1) := by
      rw [← hcard, Subgroup.commutator_le]; intro x hx y _
      exact mlMinLen_commutator_magnusHom (multCommSub_le_mlMinLenSub hS hx)
        (mlMinLen_one_magnusHom y)
    rcases n with _ | _ | n
    · exact absurd (Finset.card_eq_zero.mp hcard) hS.ne_empty
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [multErrSub_singleton]; exact htop
    · rw [multErrSub_eq_sup (by omega)]
      refine sup_le htop (iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_)
      have hBne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAS.2 h)
      have hcard_eq : A.card + (S \ A).card = S.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hAS.1
      refine sup_le ?_ ?_
      · rw [Subgroup.commutator_le]; intro x hx y hy
        have h1 := ih A.card (by rw [← hcard]; exact Finset.card_lt_card hAS) hAne rfl hx
        change MLMinLen (n + 1 + 1 + 1) ((magnusHom p ⁅x, y⁆ : MLAlg p) - 1)
        rw [show n + 1 + 1 + 1 = (A.card + 1) + (S \ A).card by omega]
        exact mlMinLen_commutator_magnusHom h1 (multCommSub_le_mlMinLenSub hBne hy)
      · rw [Subgroup.commutator_le]; intro x hx y hy
        have hltB : (S \ A).card < n + 2 := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hAS.1 hAne)
        have h2 := ih (S \ A).card hltB hBne rfl hy
        change MLMinLen (n + 1 + 1 + 1) ((magnusHom p ⁅x, y⁆ : MLAlg p) - 1)
        rw [show n + 1 + 1 + 1 = A.card + ((S \ A).card + 1) by omega]
        exact mlMinLen_commutator_magnusHom (multCommSub_le_mlMinLenSub hAne hx) h2

/-- Every element of `multErrSub Finset.univ` is in the kernel of `magnusHom p`. -/
theorem magnusHom_eq_one_of_mem_multErrSub_univ {p : ℕ} (hp : 0 < p)
    {e : FreeGroup (Fin p)} (he : e ∈ multErrSub (Finset.univ : Finset (Fin p))) :
    magnusHom p e = 1 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hlen : MLMinLen (p + 1) ((magnusHom p e : MLAlg p) - 1) := by
    have hmem : e ∈ mlMinLenSub p ((Finset.univ : Finset (Fin p)).card + 1) :=
      multErrSub_le_mlMinLenSub Finset.univ_nonempty he
    rw [Finset.card_univ, Fintype.card_fin] at hmem
    exact hmem
  exact Units.ext (sub_eq_zero.mp (mlMinLen_eq_zero hlen))

/-- Subgroup generated by duplicate-free left-normed commutators on `S` rooted at `i₀`. -/
def leftNormedSub {p : ℕ} (S : Finset (Fin p)) (i₀ : Fin p) :
    Subgroup (FreeGroup (Fin p)) :=
  Subgroup.closure { leftNormedComm ((i₀ :: ls).map FreeGroup.of) |
    (ls : List (Fin p)) (_ : (i₀ :: ls).Nodup) (_ : (i₀ :: ls).toFinset = S) }

/-- Subgroup inclusion characterization for `leftNormedSub S i₀`. -/
theorem leftNormedSub_le_iff {p : ℕ} {S : Finset (Fin p)} {i₀ : Fin p}
    {H : Subgroup (FreeGroup (Fin p))} :
    leftNormedSub S i₀ ≤ H ↔
      ∀ (ls : List (Fin p)), (i₀ :: ls).Nodup → (i₀ :: ls).toFinset = S →
        leftNormedComm ((i₀ :: ls).map FreeGroup.of) ∈ H := by
  rw [leftNormedSub, Subgroup.closure_le]
  constructor
  · intro h ls hnd hset; exact h ⟨ls, hnd, hset, rfl⟩
  · rintro h _ ⟨ls, hnd, hset, rfl⟩; exact h ls hnd hset

private lemma multErrSub_le_multCommSub {p : ℕ} {S : Finset (Fin p)} (hS : S.Nonempty) :
    multErrSub S ≤ multCommSub S := by
  classical
  refine nonempty_finset_strong_ind (P := fun S ↦ multErrSub S ≤ multCommSub S)
    (fun i ↦ by
      have := multCommSub_normal ({i} : Finset (Fin p))
      rw [multErrSub_singleton]; exact Subgroup.commutator_le_left _ _)
    (fun S h2 ih ↦ ?_) hS
  have := multCommSub_normal S
  have htop : ⁅multCommSub S, ⊤⁆ ≤ multCommSub S := Subgroup.commutator_le_left _ _
  rw [multErrSub_eq_sup h2]
  refine sup_le htop (iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_)
  obtain ⟨hA, hB, hBne⟩ := ih A hAS hAne
  have hle : ⁅multCommSub A, multCommSub (S \ A)⁆ ≤ multCommSub S := by
    conv_rhs => rw [← Finset.union_sdiff_of_subset hAS.1]
    exact comm_le_multCommSub_union Finset.disjoint_sdiff hAne hBne
  exact sup_le ((Subgroup.commutator_mono hA le_rfl).trans hle)
    ((Subgroup.commutator_mono le_rfl hB).trans hle)

/-- Every duplicate-free left-normed commutator on `i :: ls` belongs to `multCommSub`. -/
theorem leftNormedComm_mem_multCommSub {p : ℕ} (i : Fin p) :
    ∀ (ls : List (Fin p)), (i :: ls).Nodup →
      leftNormedComm ((i :: ls).map FreeGroup.of) ∈ multCommSub (i :: ls).toFinset := by
  intro ls
  induction ls using List.reverseRecOn with
  | nil =>
    intro _
    simp only [List.map_cons, List.map_nil, leftNormedComm_singleton,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [multCommSub_singleton]; exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  | append_singleton xs j ih =>
    intro hnod
    have hnd := List.nodup_append.mp (show ((i :: xs) ++ [j]).Nodup from hnod)
    have hjnot : j ∉ (i :: xs).toFinset := by
      rw [List.mem_toFinset]; intro hm; exact hnd.2.2 j hm j (List.mem_singleton_self j) rfl
    have hset : (i :: (xs ++ [j])).toFinset = (i :: xs).toFinset ∪ {j} := by ext k; simp
    have hmap : ((i :: (xs ++ [j])).map FreeGroup.of) =
        FreeGroup.of i :: (xs.map FreeGroup.of ++ [FreeGroup.of j]) := by simp
    rw [hset, hmap, leftNormedComm_cons_append_singleton]
    refine comm_le_multCommSub_union (Finset.disjoint_singleton_right.mpr hjnot)
      ⟨i, by simp⟩ (Finset.singleton_nonempty j) ?_
    rw [multCommSub_singleton]
    exact Subgroup.commutator_mem_commutator (ih hnd.1)
      (Subgroup.subset_normalClosure (Set.mem_singleton _))

private def leftBracketGood {p : ℕ} {T₁ T₂ S : Finset (Fin p)} (hD : Disjoint T₁ T₂)
    (h1 : T₁.Nonempty) (h2 : T₂.Nonempty) (hU : T₁ ∪ T₂ = S) (K : Subgroup (FreeGroup (Fin p)))
    (hEK : multErrSub S ≤ K) (b : FreeGroup (Fin p)) (hb : b ∈ multCommSub T₂) :
    Subgroup (FreeGroup (Fin p)) where
  carrier := { x | x ∈ multCommSub T₁ ∧ ⁅x, b⁆ ∈ K }
  one_mem' := ⟨(multCommSub T₁).one_mem, by simp⟩
  mul_mem' := fun {x y} hx hy ↦ by
    refine ⟨(multCommSub T₁).mul_mem hx.1 hy.1, ?_⟩
    have hEq : ⁅x * y, b⁆ = ⁅⁅y, b⁆, x⁆⁻¹ * ⁅y, b⁆ * ⁅x, b⁆ := by
      simp only [commutatorElement_def]; group
    rw [hEq]
    have hcomm : ⁅y, b⁆ ∈ multCommSub S := by
      rw [← hU]
      exact comm_le_multCommSub_union hD h1 h2 (Subgroup.commutator_mem_commutator hy.1 hb)
    have hS : S.Nonempty := hU ▸ h1.mono Finset.subset_union_left
    have herr : ⁅⁅y, b⁆, x⁆⁻¹ ∈ multErrSub S :=
      (multErrSub S).inv_mem (comm_top_le_multErrSub hS
        (Subgroup.commutator_mem_commutator hcomm (Subgroup.mem_top x)))
    exact K.mul_mem (K.mul_mem (hEK herr) hy.2) hx.2
  inv_mem' := fun {x} hx ↦ by
    refine ⟨(multCommSub T₁).inv_mem hx.1, ?_⟩
    have hEq : ⁅x⁻¹, b⁆ = ⁅⁅x, b⁆⁻¹, x⁻¹⁆⁻¹ * ⁅x, b⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [hEq]
    have hcomm : ⁅x, b⁆ ∈ multCommSub S := by
      rw [← hU]
      exact comm_le_multCommSub_union hD h1 h2 (Subgroup.commutator_mem_commutator hx.1 hb)
    have hS : S.Nonempty := hU ▸ h1.mono Finset.subset_union_left
    have herr : ⁅⁅x, b⁆⁻¹, x⁻¹⁆⁻¹ ∈ multErrSub S :=
      (multErrSub S).inv_mem (comm_top_le_multErrSub hS
        (Subgroup.commutator_mem_commutator ((multCommSub S).inv_mem hcomm) (Subgroup.mem_top x⁻¹)))
    exact K.mul_mem (hEK herr) (K.inv_mem hx.2)

private lemma commutator_commutator_mod_multErrSub {p : ℕ} {A B C S : Finset (Fin p)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hU : A ∪ B ∪ C = S) {u v w : FreeGroup (Fin p)}
    (hu : u ∈ multCommSub A) (hv : v ∈ multCommSub B) (hw : w ∈ multCommSub C) :
    ⁅u, ⁅v, w⁆⁆ * (⁅⁅u, w⁆, v⁆⁻¹ * ⁅⁅u, v⁆, w⁆)⁻¹ ∈ multErrSub S := by
  have hNE := multErrSub_normal S
  have hS : S.Nonempty := hU ▸ hA.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  let q : FreeGroup (Fin p) →* FreeGroup (Fin p) ⧸ multErrSub S := QuotientGroup.mk' (multErrSub S)
  have hq_cent : ∀ z ∈ multCommSub S, ∀ g : FreeGroup (Fin p), q (g * z * g⁻¹) = q z := by
    intro z hz g
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have : g * z * g⁻¹ * z⁻¹ = ⁅z, g⁆⁻¹ := by simp only [commutatorElement_def]; group
    rw [this]; exact (multErrSub S).inv_mem (comm_top_le_multErrSub hS
      (Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)))
  have hq_inv_left : ∀ {T₁ T₂ : Finset (Fin p)} (hD : Disjoint T₁ T₂) (h1 : T₁.Nonempty)
      (h2 : T₂.Nonempty) (hT : T₁ ∪ T₂ = S) {a b : FreeGroup (Fin p)},
      a ∈ multCommSub T₁ → b ∈ multCommSub T₂ → q ⁅a⁻¹, b⁆ = (q ⁅a, b⁆)⁻¹ := by
    intro T₁ T₂ hD h1 h2 hT a b ha hb
    have hEq : ⁅a⁻¹, b⁆ = a⁻¹ * ⁅a, b⁆⁻¹ * (a⁻¹)⁻¹ := by simp only [commutatorElement_def]; group
    rw [hEq, hq_cent _ ((multCommSub S).inv_mem
      (hT ▸ comm_le_multCommSub_union hD h1 h2 (Subgroup.commutator_mem_commutator ha hb))) a⁻¹,
      map_inv]
  have hq_inv_nested : ∀ {T₁ T₂ T₃ : Finset (Fin p)} (h12 : Disjoint T₁ T₂)
      (h12_3 : Disjoint (T₁ ∪ T₂) T₃) (h1 : T₁.Nonempty) (h2 : T₂.Nonempty) (h3 : T₃.Nonempty)
      (hT : (T₁ ∪ T₂) ∪ T₃ = S) {a b c : FreeGroup (Fin p)},
      a ∈ multCommSub T₁ → b ∈ multCommSub T₂ → c ∈ multCommSub T₃ →
      q (a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹) = (q ⁅⁅a, b⁆, c⁆)⁻¹ := by
    intro T₁ T₂ T₃ h12 h12_3 h1 h2 h3 hT a b c ha hb hc
    have h12ne : (T₁ ∪ T₂).Nonempty := h1.mono Finset.subset_union_left
    have hab : ⁅a, b⁆ ∈ multCommSub (T₁ ∪ T₂) :=
      comm_le_multCommSub_union h12 h1 h2 (Subgroup.commutator_mem_commutator ha hb)
    have haib : ⁅a⁻¹, b⁆ ∈ multCommSub (T₁ ∪ T₂) :=
      comm_le_multCommSub_union h12 h1 h2
        (Subgroup.commutator_mem_commutator ((multCommSub _).inv_mem ha) hb)
    rw [hq_cent _ (hT ▸ comm_le_multCommSub_union h12_3 h12ne h3
      (Subgroup.commutator_mem_commutator haib hc)) a]
    have herr : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ * (⁅a, b⁆ * ⁅a⁻¹, b⁆) := by group
    have herr_mem : ⁅a, b⁆ * ⁅a⁻¹, b⁆ ∈ multErrSub (T₁ ∪ T₂) := by
      have hEq : ⁅a, b⁆ * ⁅a⁻¹, b⁆ = ⁅a, b⁆ * ⁅⁅a, b⁆⁻¹, a⁻¹⁆⁻¹ * ⁅a, b⁆⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [hEq]
      exact (multErrSub_normal _).conj_mem _ ((multErrSub _).inv_mem
        (comm_top_le_multErrSub h12ne (Subgroup.commutator_mem_commutator
          ((multCommSub _).inv_mem hab) (Subgroup.mem_top a⁻¹)))) _
    have hq_err : q ⁅⁅a, b⁆⁻¹ * (⁅a, b⁆ * ⁅a⁻¹, b⁆), c⁆ = q ⁅⁅a, b⁆⁻¹, c⁆ := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      have hEq : ⁅⁅a, b⁆⁻¹ * (⁅a, b⁆ * ⁅a⁻¹, b⁆), c⁆ * ⁅⁅a, b⁆⁻¹, c⁆⁻¹ =
          ⁅a, b⁆⁻¹ * ⁅⁅a, b⁆ * ⁅a⁻¹, b⁆, c⁆ * ⁅a, b⁆ := by
        simp only [commutatorElement_def]; group
      rw [hEq]
      exact hNE.conj_mem' _ (hT ▸ err_comm_le_multErrSub_union h12_3 h12ne h3
        (Subgroup.commutator_mem_commutator herr_mem hc)) _
    rw [herr, hq_err, hq_inv_left h12_3 h12ne h3 hT hab hc]
  have hHW := congrArg q (by
    have h : (v * ⁅⁅v⁻¹, u⁆, w⁆ * v⁻¹) * (w * ⁅⁅w⁻¹, v⁆, u⁆ * w⁻¹) *
        (u * ⁅⁅u⁻¹, w⁆, v⁆ * u⁻¹) = 1 := by simp only [commutatorElement_def]; group
    exact h)
  rw [map_mul, map_mul, map_one] at hHW
  have h1 := hq_inv_nested hAB.symm (Finset.disjoint_union_left.mpr ⟨hBC, hAC⟩) hB hA hC
    (by rw [Finset.union_comm B A]; exact hU) hv hu hw
  have h2 := hq_inv_nested hBC.symm (Finset.disjoint_union_left.mpr ⟨hAC.symm, hAB.symm⟩) hC hB hA
    (by rw [← hU]; ext x; simp only [Finset.mem_union]; tauto) hw hv hu
  have h3 := hq_inv_nested hAC (Finset.disjoint_union_left.mpr ⟨hAB, hBC.symm⟩) hA hC hB
    (by rw [← hU]; ext x; simp only [Finset.mem_union]; tauto) hu hw hv
  have hflip1 : q ⁅⁅v, u⁆, w⁆ = (q ⁅⁅u, v⁆, w⁆)⁻¹ := by
    rw [show ⁅v, u⁆ = ⁅u, v⁆⁻¹ by simp only [commutatorElement_def]; group]
    exact hq_inv_left (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩) (hA.mono Finset.subset_union_left)
      hC hU (comm_le_multCommSub_union hAB hA hB (Subgroup.commutator_mem_commutator hu hv)) hw
  have hflip2 : q ⁅⁅w, v⁆, u⁆ = q ⁅u, ⁅v, w⁆⁆ := by
    rw [show ⁅w, v⁆ = ⁅v, w⁆⁻¹ by simp only [commutatorElement_def]; group,
      hq_inv_left (Finset.disjoint_union_left.mpr ⟨hAB.symm, hAC.symm⟩)
        (hB.mono Finset.subset_union_left) hA
        (by rw [← hU]; ext x; simp only [Finset.mem_union]; tauto)
        (comm_le_multCommSub_union hBC hB hC (Subgroup.commutator_mem_commutator hv hw)) hu,
      show ⁅⁅v, w⁆, u⁆ = ⁅u, ⁅v, w⁆⁆⁻¹ by simp only [commutatorElement_def]; group,
      map_inv, inv_inv]
  rw [h1, h2, h3, hflip1, hflip2, inv_inv] at hHW
  rw [← QuotientGroup.ker_mk' (multErrSub S), MonoidHom.mem_ker, map_mul, map_inv]
  change q ⁅u, ⁅v, w⁆⁆ * (q (⁅⁅u, w⁆, v⁆⁻¹ * ⁅⁅u, v⁆, w⁆))⁻¹ = 1
  rw [map_mul, map_inv]
  have hq_eq : q ⁅u, ⁅v, w⁆⁆ = (q ⁅⁅u, w⁆, v⁆)⁻¹ * q ⁅⁅u, v⁆, w⁆ := by
    have hstep := congrArg (· * q ⁅⁅u, w⁆, v⁆) hHW
    simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at hstep
    rw [← hstep]; group
  rw [hq_eq, mul_inv_cancel]

/-- **Multilinear spanning theorem**: modulo `multErrSub S`, every element of `multCommSub S`
is a product of left-normed commutators on `S` rooted at any chosen `i₀ ∈ S`. -/
theorem multCommSub_le_leftNormed_sup_err {p : ℕ} {S : Finset (Fin p)} {i₀ : Fin p}
    (hi₀ : i₀ ∈ S) :
    multCommSub S ≤ leftNormedSub S i₀ ⊔ multErrSub S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S i₀ with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact absurd (Finset.card_eq_zero.mp hcard) (Finset.ne_empty_of_mem hi₀)
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      obtain rfl : i₀ = i := Finset.mem_singleton.mp hi₀
      rw [multCommSub_singleton, multErrSub_singleton]
      refine normalClosure_singleton_le fun u ↦ ?_
      rw [show u * FreeGroup.of i₀ * u⁻¹ = ⁅FreeGroup.of i₀, u⁆⁻¹ * FreeGroup.of i₀ by
        simp only [commutatorElement_def]; group]
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.inv_mem _
        (Subgroup.commutator_mem_commutator
          (by rw [multCommSub_singleton]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
          (Subgroup.mem_top u))))
        (Subgroup.mem_sup_left
          (Subgroup.subset_closure ⟨[], List.nodup_singleton i₀, by simp, by simp⟩))
    · set K := leftNormedSub S i₀ ⊔ multErrSub S
      have hbracket_ln : ∀ (k : ℕ) (ls₁ ls₂ : List (Fin p)),
          ls₂.length = k → (i₀ :: ls₁).Nodup → ls₂.Nodup →
          Disjoint (i₀ :: ls₁).toFinset ls₂.toFinset →
          (i₀ :: ls₁).toFinset ∪ ls₂.toFinset = S → ls₂ ≠ [] →
          ⁅leftNormedComm ((i₀ :: ls₁).map FreeGroup.of),
            leftNormedComm (ls₂.map FreeGroup.of)⁆ ∈ K := by
        intro k; induction k with
        | zero => intro _ ls₂ hl _ _ _ _ hne; exact absurd (List.eq_nil_of_length_eq_zero hl) hne
        | succ k ihk =>
          intro ls₁ ls₂ hlen hnd₁ hnd₂ hdisj hunion _
          cases ls₂ using List.reverseRecOn with
          | nil => simp at hlen
          | append_singleton bs j =>
            cases bs with
            | nil =>
              refine Subgroup.mem_sup_left
                (Subgroup.subset_closure ⟨ls₁ ++ [j], ?_, ?_, by simp⟩)
              · have hj : j ∉ i₀ :: ls₁ := fun hm ↦
                  Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm) (by simp)
                exact List.nodup_append.mpr ⟨hnd₁, List.nodup_singleton j,
                  fun x hx y hy hxy ↦ hj (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
              · rw [← hunion]; ext x; simp
            | cons b₀ bs' =>
              set u := leftNormedComm ((i₀ :: ls₁).map FreeGroup.of)
              set v₁ := leftNormedComm ((b₀ :: bs').map FreeGroup.of)
              set w := FreeGroup.of j
              have hnd₂_app := List.nodup_append.mp (show ((b₀ :: bs') ++ [j]).Nodup from hnd₂)
              have hu := leftNormedComm_mem_multCommSub i₀ ls₁ hnd₁
              have hv₁ := leftNormedComm_mem_multCommSub b₀ bs' hnd₂_app.1
              have hw : w ∈ multCommSub ({j} : Finset (Fin p)) := by
                rw [multCommSub_singleton]
                exact Subgroup.subset_normalClosure (Set.mem_singleton _)
              have hdisj_v₁j : Disjoint (b₀ :: bs').toFinset ({j} : Finset (Fin p)) :=
                Finset.disjoint_singleton_right.mpr (fun hm ↦
                  hnd₂_app.2.2 j (List.mem_toFinset.mp hm) j (List.mem_singleton_self j) rfl)
              have hdisj_uj : Disjoint (i₀ :: ls₁).toFinset ({j} : Finset (Fin p)) :=
                Finset.disjoint_singleton_right.mpr (fun hm ↦
                  Finset.disjoint_left.mp hdisj hm (by simp))
              have hdisj_uv₁ : Disjoint (i₀ :: ls₁).toFinset (b₀ :: bs').toFinset :=
                Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp hdisj hx₁ (by
                  rw [List.mem_toFinset] at hx₂ ⊢; exact List.mem_append_left [j] hx₂)
              have hS_eq : ((i₀ :: ls₁).toFinset ∪ (b₀ :: bs').toFinset) ∪ {j} = S := by
                rw [← hunion, Finset.union_assoc]; congr 1; ext x; simp
              have hdisj_Aj : Disjoint ((i₀ :: ls₁).toFinset ∪ (b₀ :: bs').toFinset) {j} :=
                Finset.disjoint_union_left.mpr ⟨hdisj_uj, hdisj_v₁j⟩
              have hterm1 : ⁅⁅u, v₁⁆, w⁆ ∈ K := by
                set A := (i₀ :: ls₁).toFinset ∪ (b₀ :: bs').toFinset
                have hA_lt : A.card < n + 2 := by
                  rw [← hcard, ← hS_eq, Finset.card_union_of_disjoint hdisj_Aj,
                    Finset.card_singleton]; omega
                have hi₀A : i₀ ∈ A := Finset.mem_union_left _ (by simp)
                have huv₁_sp := ih A.card hA_lt hi₀A rfl
                  (comm_le_multCommSub_union hdisj_uv₁ ⟨i₀, by simp⟩ ⟨b₀, by simp⟩
                    (Subgroup.commutator_mem_commutator hu hv₁))
                let LG := leftBracketGood hdisj_Aj ⟨i₀, hi₀A⟩
                  (Finset.singleton_nonempty j) hS_eq K le_sup_right w hw
                have hle : leftNormedSub A i₀ ⊔ multErrSub A ≤ LG := by
                  refine sup_le ?_ (fun z hz ↦
                    ⟨multErrSub_le_multCommSub ⟨i₀, hi₀A⟩ hz,
                      Subgroup.mem_sup_right (hS_eq ▸ err_comm_le_multErrSub_union hdisj_Aj
                        ⟨i₀, hi₀A⟩ (Finset.singleton_nonempty j)
                        (Subgroup.commutator_mem_commutator hz hw))⟩)
                  rw [leftNormedSub, Subgroup.closure_le]
                  rintro _ ⟨ls', hnd', hset', rfl⟩
                  refine ⟨hset' ▸ leftNormedComm_mem_multCommSub i₀ ls' hnd',
                    Subgroup.mem_sup_left
                      (Subgroup.subset_closure ⟨ls' ++ [j], ?_, ?_, by simp [w]⟩)⟩
                  · have hj : j ∉ i₀ :: ls' := fun hm ↦ Finset.disjoint_left.mp hdisj_Aj
                      (by rw [← hset', List.mem_toFinset]; exact hm) (Finset.mem_singleton_self j)
                    exact List.nodup_append.mpr ⟨hnd', List.nodup_singleton j,
                      fun x hx y hy hxy ↦ hj (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
                  · rw [← hS_eq, ← hset']; ext x; simp
                exact (hle huv₁_sp).2
              have hterm2 : ⁅⁅u, w⁆, v₁⁆ ∈ K := by
                have hnd_uj : (i₀ :: (ls₁ ++ [j])).Nodup := List.nodup_append.mpr
                  ⟨hnd₁, List.nodup_singleton j, fun x hx y hy hxy ↦
                    Finset.disjoint_left.mp hdisj_uj (List.mem_toFinset.mpr
                      (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx))
                      (Finset.mem_singleton_self j)⟩
                have hset_uj : (i₀ :: (ls₁ ++ [j])).toFinset = (i₀ :: ls₁).toFinset ∪ {j} := by
                  ext x; simp
                have hres := ihk (ls₁ ++ [j]) (b₀ :: bs') (by simpa using hlen) hnd_uj hnd₂_app.1
                  (by rw [hset_uj]
                      exact Finset.disjoint_union_left.mpr ⟨hdisj_uv₁, hdisj_v₁j.symm⟩)
                  (by rw [hset_uj, ← hS_eq]; ext x; simp only [Finset.mem_union]; tauto)
                  (List.cons_ne_nil b₀ bs')
                simpa [u, w, v₁] using hres
              have hmap_ls₂ :
                  leftNormedComm (((b₀ :: bs') ++ [j]).map FreeGroup.of) = ⁅v₁, w⁆ := by
                simp [v₁, w]
              rw [hmap_ls₂]
              have herr := commutator_commutator_mod_multErrSub hdisj_uv₁ hdisj_uj hdisj_v₁j
                ⟨i₀, by simp⟩ ⟨b₀, by simp⟩ (Finset.singleton_nonempty j) hS_eq hu hv₁ hw
              rw [show ⁅u, ⁅v₁, w⁆⁆ =
                (⁅u, ⁅v₁, w⁆⁆ * (⁅⁅u, w⁆, v₁⁆⁻¹ * ⁅⁅u, v₁⁆, w⁆)⁻¹) *
                (⁅⁅u, w⁆, v₁⁆⁻¹ * ⁅⁅u, v₁⁆, w⁆) by group]
              exact K.mul_mem (Subgroup.mem_sup_right herr) (K.mul_mem (K.inv_mem hterm2) hterm1)
      have hcomm_sub : ∀ {T₁ T₂ : Finset (Fin p)} (hD : Disjoint T₁ T₂) (h1 : T₁.Nonempty)
          (h2 : T₂.Nonempty) (hU : T₁ ∪ T₂ = S) (hiT₁ : i₀ ∈ T₁),
          ⁅multCommSub T₁, multCommSub T₂⁆ ≤ K := by
        intro T₁ T₂ hD h1 h2 hU hiT₁
        have ⟨j₀, hj₀⟩ := h2
        have hT₁_sp := ih T₁.card (by
          rw [← hcard, ← hU, Finset.card_union_of_disjoint hD]; have := h2.card_pos; omega) hiT₁ rfl
        have hT₂_sp := ih T₂.card (by
          rw [← hcard, ← hU, Finset.card_union_of_disjoint hD]; have := h1.card_pos; omega) hj₀ rfl
        rw [Subgroup.commutator_le]; intro a ha b hb
        let LG := leftBracketGood hD h1 h2 hU K le_sup_right b hb
        have hLeft : leftNormedSub T₁ i₀ ⊔ multErrSub T₁ ≤ LG := by
          refine sup_le ?_ (fun z hz ↦ ⟨multErrSub_le_multCommSub h1 hz,
            Subgroup.mem_sup_right (hU ▸ err_comm_le_multErrSub_union hD h1 h2
              (Subgroup.commutator_mem_commutator hz hb))⟩)
          rw [leftNormedSub, Subgroup.closure_le]
          rintro _ ⟨ls₁, hnd₁, hset₁, rfl⟩
          have ha₁ := hset₁ ▸ leftNormedComm_mem_multCommSub i₀ ls₁ hnd₁
          refine ⟨ha₁, ?_⟩
          let RG := leftBracketGood hD.symm h2 h1 (by rw [Finset.union_comm]; exact hU) K
            le_sup_right (leftNormedComm ((i₀ :: ls₁).map FreeGroup.of)) ha₁
          have hRight : leftNormedSub T₂ j₀ ⊔ multErrSub T₂ ≤ RG := by
            refine sup_le ?_ (fun z hz ↦ ⟨multErrSub_le_multCommSub h2 hz,
              Subgroup.mem_sup_right ((by rw [Finset.union_comm]; exact hU : T₂ ∪ T₁ = S) ▸
                err_comm_le_multErrSub_union hD.symm h2 h1
                  (Subgroup.commutator_mem_commutator hz ha₁))⟩)
            rw [leftNormedSub, Subgroup.closure_le]
            rintro _ ⟨ls₂, hnd₂, hset₂, rfl⟩
            refine ⟨hset₂ ▸ leftNormedComm_mem_multCommSub j₀ ls₂ hnd₂, ?_⟩
            rw [show ⁅leftNormedComm ((j₀ :: ls₂).map FreeGroup.of),
              leftNormedComm ((i₀ :: ls₁).map FreeGroup.of)⁆ =
              ⁅leftNormedComm ((i₀ :: ls₁).map FreeGroup.of),
                leftNormedComm ((j₀ :: ls₂).map FreeGroup.of)⁆⁻¹ by
              simp only [commutatorElement_def]; group]
            exact K.inv_mem (hbracket_ln (j₀ :: ls₂).length ls₁ (j₀ :: ls₂) rfl hnd₁ hnd₂
              (by rw [hset₁, hset₂]; exact hD) (by rw [hset₁, hset₂]; exact hU)
              (List.cons_ne_nil j₀ ls₂))
          have hba := (hRight (hT₂_sp hb)).2
          rw [show ⁅leftNormedComm ((i₀ :: ls₁).map FreeGroup.of), b⁆ =
            ⁅b, leftNormedComm ((i₀ :: ls₁).map FreeGroup.of)⁆⁻¹ by
            simp only [commutatorElement_def]; group]
          exact K.inv_mem hba
        exact (hLeft (hT₁_sp ha)).2
      rw [multCommSub_eq_iSup (by omega)]
      refine iSup_le fun A ↦ iSup_le fun hAS ↦ iSup_le fun hAne ↦ ?_
      have hBne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAS.2 h)
      by_cases hiA : i₀ ∈ A
      · exact hcomm_sub Finset.disjoint_sdiff hAne hBne (Finset.union_sdiff_of_subset hAS.1) hiA
      · rw [Subgroup.commutator_comm]
        exact hcomm_sub Finset.disjoint_sdiff.symm hBne hAne
          (by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hAS.1)
          (Finset.mem_sdiff.mpr ⟨hi₀, hiA⟩)

end GroupTheory.EngelNobelingPrimeGraph
