module

public import PaperLib.GroupTheory.GeometricHyperbolic.GroupEnds
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Classification of Two-Ended Groups (Hopf--Stallings--Wall)

This module proves the classification of two-ended groups under standard Lean axioms: a group
with `Group.groupEndCount Γ = 2` has a finite normal subgroup `Δ` whose quotient `Γ ⧸ Δ` is
isomorphic either to `Multiplicative ℤ` or to the infinite dihedral group `DihedralGroup 0`, and
is therefore virtually cyclic (`Group.IsVirtuallyCyclic Γ`).

## Main declarations

* `Group.groupEndCount_dihedralGroup_zero`: the infinite dihedral group `DihedralGroup 0` has two
  ends (`groupEndCount (DihedralGroup 0) = 2`).
* `Group.exists_finite_normal_quotient_int_or_dihedral_of_groupEndCount_eq_two`: every group with
  `groupEndCount Γ = 2` admits a finite normal subgroup `Δ : Subgroup Γ` such that
  `Γ ⧸ Δ ≃* Multiplicative ℤ` or `Γ ⧸ Δ ≃* DihedralGroup 0`.
* `Group.isVirtuallyCyclic_of_groupEndCount_eq_two`: every group with `groupEndCount Γ = 2` is
  virtually cyclic.
* Concrete witnesses: `Group.exists_finite_normal_quotient_int`,
  `Group.exists_finite_normal_quotient_dihedralGroup_zero`,
  `Group.isVirtuallyCyclic_dihedralGroup_zero`, `Group.groupEndCount_zmod2_ne_two`,
  `Group.groupEndCount_intProd_ne_two`, and `Group.not_isVirtuallyCyclic_intProd`.
-/

public section

open Filter Function Set

namespace Group

/-! ### 1. End Count of the Infinite Dihedral Group -/

private def dihedralZeroGenSet : Set (DihedralGroup 0) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1}

private lemma finite_dihedralZeroGenSet : dihedralZeroGenSet.Finite :=
  (Set.finite_singleton _).insert _

private lemma closure_dihedralZeroGenSet : Subgroup.closure dihedralZeroGenSet = ⊤ := by
  rw [eq_top_iff]; intro g _
  have hsr0 : DihedralGroup.sr (0 : ZMod 0) ∈ Subgroup.closure dihedralZeroGenSet :=
    Subgroup.subset_closure (by simp [dihedralZeroGenSet])
  have hsr1 : DihedralGroup.sr (1 : ZMod 0) ∈ Subgroup.closure dihedralZeroGenSet :=
    Subgroup.subset_closure (by simp [dihedralZeroGenSet])
  have hr1 : DihedralGroup.r (1 : ZMod 0) ∈ Subgroup.closure dihedralZeroGenSet :=
    (by simp : DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.sr 1 = DihedralGroup.r 1) ▸
      Subgroup.mul_mem _ hsr0 hsr1
  have hr_mem : ∀ i : ZMod 0, DihedralGroup.r i ∈ Subgroup.closure dihedralZeroGenSet := fun i ↦
    (by rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast] :
      DihedralGroup.r (1 : ZMod 0) ^ (ZMod.cast i : ℤ) = DihedralGroup.r i) ▸
      Subgroup.zpow_mem _ hr1 (ZMod.cast i : ℤ)
  cases g with
  | r i => exact hr_mem i
  | sr i =>
    exact (by simp : DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.r i = DihedralGroup.sr i) ▸
      Subgroup.mul_mem _ hsr0 (hr_mem i)

private def toZ0 (k : ℤ) : ZMod 0 := Int.cast k

private lemma toZ0_inj {a b : ℤ} (h : toZ0 a = toZ0 b) : a = b := by
  simpa [Int.ModEq] using (ZMod.intCast_eq_intCast_iff a b 0).mp h

private def rInt (k : ℤ) : DihedralGroup 0 := DihedralGroup.r (toZ0 k)

private def srInt (k : ℤ) : DihedralGroup 0 := DihedralGroup.sr (toZ0 k)

private lemma rInt_inj {a b : ℤ} (h : rInt a = rInt b) : a = b := toZ0_inj (DihedralGroup.r.inj h)

private lemma srInt_inj {a b : ℤ} (h : srInt a = srInt b) : a = b :=
  toZ0_inj (DihedralGroup.sr.inj h)

private lemma rInt_ne_srInt (a b : ℤ) : rInt a ≠ srInt b := by simp [rInt, srInt]

private lemma dihedralZero_no_match {a b : ℤ} (hno : a ≠ b) {x : DihedralGroup 0}
    (ha : x = rInt a ∨ x = srInt a) (hb : x = rInt b ∨ x = srInt b) : False := by
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> first
    | exact hno (rInt_inj h) | exact hno (srInt_inj h)
    | exact rInt_ne_srInt _ _ h | exact rInt_ne_srInt _ _ h.symm

private lemma sr0_mul_srInt (k : ℤ) : DihedralGroup.sr 0 * srInt k = rInt k := by
  rw [srInt, rInt, DihedralGroup.sr_mul_sr, sub_zero]

private lemma sr0_mul_rInt (k : ℤ) : DihedralGroup.sr 0 * rInt k = srInt k := by
  rw [rInt, srInt, DihedralGroup.sr_mul_r, zero_add]

private lemma sr1_mul_srInt (k : ℤ) : DihedralGroup.sr 1 * srInt k = rInt (k - 1) := by
  rw [srInt, rInt, DihedralGroup.sr_mul_sr]; congr 1

private lemma sr1_mul_rInt (k : ℤ) : DihedralGroup.sr 1 * rInt k = srInt (k + 1) := by
  rw [rInt, srInt, DihedralGroup.sr_mul_r]; congr 1; dsimp [toZ0]; push_cast; ring

private lemma rInt_mul_sr0 (k : ℤ) : rInt k * DihedralGroup.sr 0 = srInt (-k) := by
  rw [rInt, srInt, DihedralGroup.r_mul_sr, zero_sub]; rfl

private lemma srInt_mul_sr0 (k : ℤ) : srInt k * DihedralGroup.sr 0 = rInt (-k) := by
  rw [srInt, rInt, DihedralGroup.sr_mul_sr, zero_sub]; rfl

private def posStepInt (n : ℕ) : ℤ := ((n / 2 : ℕ) : ℤ) + 1

private def dihedralZeroPosSeq (n : ℕ) : DihedralGroup 0 :=
  if n % 2 = 0 then srInt (posStepInt n) else rInt (posStepInt n)

private lemma posSeq_even (m : ℕ) : dihedralZeroPosSeq (2 * m) = srInt ((m : ℤ) + 1) := by
  simp [dihedralZeroPosSeq, posStepInt]

private lemma posSeq_odd (m : ℕ) : dihedralZeroPosSeq (2 * m + 1) = rInt ((m : ℤ) + 1) := by
  simp [dihedralZeroPosSeq, posStepInt, show (2 * m + 1) / 2 = m by omega]

private lemma dihedralZeroPosSeq_injective : Function.Injective dihedralZeroPosSeq := by
  intro m n h; dsimp only [dihedralZeroPosSeq] at h
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;> simp only [hm, hn, ↓reduceIte] at h
  · have := srInt_inj h; dsimp only [posStepInt] at this; omega
  · exact absurd h.symm (rInt_ne_srInt _ _)
  · exact absurd h (rInt_ne_srInt _ _)
  · have := rInt_inj h; dsimp only [posStepInt] at this; omega

private lemma dihedralZeroPosSeq_adj (n : ℕ) :
    (SimpleGraph.rightCayley dihedralZeroGenSet).Adj
      (dihedralZeroPosSeq n) (dihedralZeroPosSeq (n + 1)) := by
  rw [SimpleGraph.rightCayley_adj]; by_cases hn : n % 2 = 0
  · have hn1 : (n + 1) % 2 ≠ 0 := by omega
    refine ⟨fun heq ↦ ?_, DihedralGroup.sr 0, by simp [dihedralZeroGenSet], Or.inl ?_⟩
    · simp only [dihedralZeroPosSeq, hn, hn1, ↓reduceIte] at heq; exact rInt_ne_srInt _ _ heq.symm
    · simp only [dihedralZeroPosSeq, hn, hn1, ↓reduceIte, sr0_mul_srInt]
      exact congrArg rInt (by dsimp only [posStepInt]; omega)
  · have hn1 : (n + 1) % 2 = 0 := by omega
    refine ⟨fun heq ↦ ?_, DihedralGroup.sr 1, by simp [dihedralZeroGenSet], Or.inl ?_⟩
    · simp only [dihedralZeroPosSeq, hn, hn1, ↓reduceIte] at heq; exact rInt_ne_srInt _ _ heq
    · simp only [dihedralZeroPosSeq, hn, hn1, ↓reduceIte, sr1_mul_rInt]
      exact congrArg srInt (by dsimp only [posStepInt]; omega)

private def dihedralZeroPosRay : (SimpleGraph.rightCayley dihedralZeroGenSet).Ray :=
  ⟨dihedralZeroPosSeq, dihedralZeroPosSeq_injective, dihedralZeroPosSeq_adj⟩

private def dihedralZeroNegRay : (SimpleGraph.rightCayley dihedralZeroGenSet).Ray :=
  (SimpleGraph.rightCayleyMulRightIso dihedralZeroGenSet (DihedralGroup.sr 0)).mapRay
    dihedralZeroPosRay

private lemma negSeq_even (m : ℕ) : dihedralZeroNegRay.1 (2 * m) = rInt (-((m : ℤ) + 1)) := by
  rw [dihedralZeroNegRay, SimpleGraph.Iso.mapRay_apply, SimpleGraph.rightCayleyMulRightIso_apply]
  change dihedralZeroPosSeq (2 * m) * _ = _; rw [posSeq_even, srInt_mul_sr0]

private lemma negSeq_odd (m : ℕ) : dihedralZeroNegRay.1 (2 * m + 1) = srInt (-((m : ℤ) + 1)) := by
  rw [dihedralZeroNegRay, SimpleGraph.Iso.mapRay_apply, SimpleGraph.rightCayleyMulRightIso_apply]
  change dihedralZeroPosSeq (2 * m + 1) * _ = _; rw [posSeq_odd, rInt_mul_sr0]

private lemma dihedralZeroGenSet_mul_nonneg {u s : DihedralGroup 0}
    (hs : s ∈ dihedralZeroGenSet) (hu : ∃ k : ℤ, 1 ≤ k ∧ (u = rInt k ∨ u = srInt k)) :
    ∃ k : ℤ, 0 ≤ k ∧ (s * u = rInt k ∨ s * u = srInt k) := by
  obtain ⟨k, hk, rfl | rfl⟩ := hu <;> rcases hs with rfl | rfl
  · exact ⟨k, by omega, Or.inr (sr0_mul_rInt k)⟩
  · exact ⟨k + 1, by omega, Or.inr (sr1_mul_rInt k)⟩
  · exact ⟨k, by omega, Or.inl (sr0_mul_srInt k)⟩
  · exact ⟨k - 1, by omega, Or.inl (sr1_mul_srInt k)⟩

/-- The infinite dihedral group `DihedralGroup 0` has two ends:
`Group.groupEndCount (DihedralGroup 0) = 2`. -/
theorem groupEndCount_dihedralGroup_zero : groupEndCount (DihedralGroup 0) = 2 := by
  classical
  let G := SimpleGraph.rightCayley dihedralZeroGenSet
  let : G.LocallyFinite := SimpleGraph.locallyFiniteRightCayley finite_dihedralZeroGenSet
  have hconn := SimpleGraph.connected_rightCayley_of_closure_eq_top closure_dihedralZeroGenSet
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  let K₀ : Finset (DihedralGroup 0) := {rInt 0, srInt 0}
  let r : Fin 2 → G.Ray := ![dihedralZeroPosRay, dihedralZeroNegRay]
  have hpos_ge : ∀ x ∈ Set.range dihedralZeroPosRay.1,
      ∃ k : ℤ, 1 ≤ k ∧ (x = rInt k ∨ x = srInt k) := by
    rintro _ ⟨n, rfl⟩; refine ⟨posStepInt n, by dsimp only [posStepInt]; omega, ?_⟩
    by_cases hn : n % 2 = 0 <;> simp [dihedralZeroPosRay, dihedralZeroPosSeq, hn]
  have hneg_le : ∀ x ∈ Set.range dihedralZeroNegRay.1,
      ∃ k : ℤ, k ≤ -1 ∧ (x = rInt k ∨ x = srInt k) := by
    rintro _ ⟨n, rfl⟩; obtain ⟨k, hk, h⟩ := hpos_ge _ ⟨n, rfl⟩; refine ⟨-k, by omega, ?_⟩
    rw [dihedralZeroNegRay, SimpleGraph.Iso.mapRay_apply,
      SimpleGraph.rightCayleyMulRightIso_apply]
    rcases h with h | h <;> rw [h]
    · exact Or.inr (rInt_mul_sr0 k)
    · exact Or.inl (srInt_mul_sr0 k)
  have hdisj01 : Disjoint (Set.range (r 0).1) (Set.range (r 1).1) :=
    Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
      obtain ⟨k₁, _, h1⟩ := hpos_ge x hx0; obtain ⟨k₂, _, h2⟩ := hneg_le x hx1
      exact dihedralZero_no_match (by omega) h1 h2
  have hdisj : Pairwise fun i j : Fin 2 ↦ Disjoint (Set.range (r i).1) (Set.range (r j).1) :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hdisj01 | exact hdisj01.symm
  have hpart : (K₀ : Set (DihedralGroup 0))ᶜ = ⋃ i : Fin 2, Set.range (r i).1 := by
    ext x
    simp only [Set.mem_compl_iff, Finset.mem_coe, K₀, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hxK; cases x with
      | r k =>
        let kz : ℤ := (ZMod.cast k : ℤ)
        have hkz : rInt kz = DihedralGroup.r k := by simp [rInt, toZ0, kz]
        rcases lt_trichotomy kz 0 with _ | hk0 | _
        · refine ⟨1, 2 * (-kz - 1).toNat, ?_⟩
          change dihedralZeroNegRay.1 _ = _; rw [negSeq_even, ← hkz]; congr 1; omega
        · exact absurd (Or.inl (hkz ▸ congrArg rInt hk0)) hxK
        · refine ⟨0, 2 * (kz - 1).toNat + 1, ?_⟩
          change dihedralZeroPosSeq _ = _; rw [posSeq_odd, ← hkz]; congr 1; omega
      | sr k =>
        let kz : ℤ := (ZMod.cast k : ℤ)
        have hkz : srInt kz = DihedralGroup.sr k := by simp [srInt, toZ0, kz]
        rcases lt_trichotomy kz 0 with _ | hk0 | _
        · refine ⟨1, 2 * (-kz - 1).toNat + 1, ?_⟩
          change dihedralZeroNegRay.1 _ = _; rw [negSeq_odd, ← hkz]; congr 1; omega
        · exact absurd (Or.inr (hkz ▸ congrArg srInt hk0)) hxK
        · refine ⟨0, 2 * (kz - 1).toNat, ?_⟩
          change dihedralZeroPosSeq _ = _; rw [posSeq_even, ← hkz]; congr 1; omega
    · rintro ⟨i, n, rfl⟩ hmem; fin_cases i
      · obtain ⟨k, _, h1⟩ := hpos_ge _ ⟨n, rfl⟩; exact dihedralZero_no_match (by omega) h1 hmem
      · obtain ⟨k, _, h1⟩ := hneg_le _ ⟨n, rfl⟩; exact dihedralZero_no_match (by omega) h1 hmem
  have hno_01 : ∀ u ∈ Set.range (r 0).1, ∀ v ∈ Set.range (r 1).1, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨_, s, hsS, hmul⟩ := (SimpleGraph.rightCayley_adj).mp hadj
    have hv_eq : v = s * u := hmul.elim id fun h ↦ by
      rcases hsS with rfl | rfl <;> simp [h, ← mul_assoc]
    obtain ⟨_, _, hv1⟩ := dihedralZeroGenSet_mul_nonneg hsS (hpos_ge u hu)
    obtain ⟨_, _, hv2⟩ := hneg_le v hv
    exact dihedralZero_no_match (by omega) (hv_eq ▸ hv1) hv2
  have hnoedge : ∀ i j : Fin 2, i ≠ j → ∀ u ∈ Set.range (r i).1, ∀ v ∈ Set.range (r j).1,
      ¬ G.Adj u v := fun i j hij u hu v hv hadj ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl | exact hno_01 u hu v hv hadj | exact hno_01 v hv u hu hadj.symm
  rw [groupEndCount_eq_endCount_rightCayley finite_dihedralZeroGenSet closure_dihedralZeroGenSet]
  simpa using SimpleGraph.endCount_eq_of_ray_decomposition G K₀ r hdisj hpart hnoedge

/-! ### 2. Classification of Two-Ended Groups -/

private lemma rayEquiv_mapRay {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r₁ r₂ : G.Ray} (h : G.RayEquiv r₁ r₂) :
    H.RayEquiv (e.mapRay r₁) (e.mapRay r₂) := by
  intro L hL; have hK : (e.symm '' L).Finite := hL.image e.symm; have hcomp := h hK
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK
  obtain ⟨M₁, hM₁⟩ := (e.mapRay r₁).eventually_mem_endComponent hL
  obtain ⟨M₂, hM₂⟩ := (e.mapRay r₂).eventually_mem_endComponent hL
  let N := max (max N₁ N₂) (max M₁ M₂)
  obtain ⟨p, hp⟩ := (r₁.endComponent hK).exists_walk_avoiding
    (hN₁ N ((le_max_left _ _).trans (le_max_left _ _)))
    (hcomp ▸ hN₂ N ((le_max_right _ _).trans (le_max_left _ _)))
  have he_mem : (e.mapRay r₂).1 N ∈ (e.mapRay r₁).endComponent hL := by
    refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding
      (hM₁ N ((le_max_left _ _).trans (le_max_right _ _))) (p.map e.toHom) fun w hw hwL ↦ ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map e.toHom p ▸ hw)
    exact hp z hz ⟨e z, hwL, e.symm_apply_apply z⟩
  exact SimpleGraph.ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr
    ⟨_, he_mem, hM₂ N ((le_max_right _ _).trans (le_max_right _ _))⟩)

private noncomputable def mapGraphEnd {V : Type*} {G : SimpleGraph V} (e : G ≃g G) :
    G.GraphEnd → G.GraphEnd :=
  Quotient.lift (fun r ↦ (e.mapRay r).toEnd) fun _ _ (h : G.RayEquiv _ _) ↦
    SimpleGraph.Ray.toEnd_eq_iff.mpr (rayEquiv_mapRay e h)

private lemma mapGraphEnd_toEnd {V : Type*} {G : SimpleGraph V} (e : G ≃g G) (r : G.Ray) :
    mapGraphEnd e r.toEnd = (e.mapRay r).toEnd := rfl

private lemma mapGraphEnd_trans {V : Type*} {G : SimpleGraph V} (e₁ e₂ : G ≃g G)
    (ω : G.GraphEnd) : mapGraphEnd (e₁.trans e₂) ω = mapGraphEnd e₂ (mapGraphEnd e₁ ω) := by
  induction ω using SimpleGraph.GraphEnd.ind with | h r => simp only [mapGraphEnd_toEnd]; congr 1

private lemma mapGraphEnd_refl {V : Type*} {G : SimpleGraph V} (ω : G.GraphEnd) :
    mapGraphEnd SimpleGraph.Iso.refl ω = ω := by
  induction ω using SimpleGraph.GraphEnd.ind with | h r => simp only [mapGraphEnd_toEnd]; congr 1

private lemma mem_mapGraphEnd_endComponent_iff {V : Type*} {G : SimpleGraph V} (e : G ≃g G)
    (ω : G.GraphEnd) {L : Set V} (hL : L.Finite) (v : V) :
    v ∈ (mapGraphEnd e ω).endComponent hL ↔ e.symm v ∈ ω.endComponent (hL.image e.symm) := by
  induction ω using SimpleGraph.GraphEnd.ind with
  | h r =>
    rw [mapGraphEnd_toEnd, SimpleGraph.GraphEnd.endComponent_toEnd,
      SimpleGraph.GraphEnd.endComponent_toEnd]
    have hK : (e.symm '' L).Finite := hL.image e.symm
    obtain ⟨N₁, hN₁⟩ := (e.mapRay r).eventually_mem_endComponent hL
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK
    have heN := hN₁ (max N₁ N₂) (le_max_left _ _)
    have hrN := hN₂ (max N₁ N₂) (le_max_right _ _)
    constructor
    · intro hv
      obtain ⟨p, hp⟩ := ((e.mapRay r).endComponent hL).exists_walk_avoiding hv heN
      refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding hrN
        ((p.map e.symm.toHom).reverse.copy (e.symm_apply_apply _) rfl) fun z hz hzK ↦ ?_
      have hz' := SimpleGraph.Walk.support_reverse _ ▸
        (SimpleGraph.Walk.support_copy _ (e.symm_apply_apply _) rfl ▸ hz)
      rw [List.mem_reverse] at hz'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map e.symm.toHom p ▸ hz')
      obtain ⟨u, huL, hu_eq⟩ := hzK; exact hp w hw (e.symm.injective hu_eq ▸ huL)
    · intro hv
      obtain ⟨p, hp⟩ := (r.endComponent hK).exists_walk_avoiding hv hrN
      refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding heN
        ((p.map e.toHom).reverse.copy rfl (e.apply_symm_apply v)) fun z hz hzL ↦ ?_
      have hz' := SimpleGraph.Walk.support_reverse _ ▸
        (SimpleGraph.Walk.support_copy _ rfl (e.apply_symm_apply v) ▸ hz)
      rw [List.mem_reverse] at hz'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map e.toHom p ▸ hz')
      exact hp w hw ⟨e w, hzL, e.symm_apply_apply w⟩

private noncomputable def rightCayleyEndAction {Γ : Type*} [Group Γ] (S : Set Γ) :
    Γ →* Equiv.Perm (SimpleGraph.rightCayley S).GraphEnd where
  toFun g :=
    { toFun := mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g⁻¹)
      invFun := mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g)
      left_inv ω := by
        rw [← mapGraphEnd_trans, ← SimpleGraph.rightCayleyMulRightIso_mul, inv_mul_cancel,
          SimpleGraph.rightCayleyMulRightIso_one, mapGraphEnd_refl]
      right_inv ω := by
        rw [← mapGraphEnd_trans, ← SimpleGraph.rightCayleyMulRightIso_mul, mul_inv_cancel,
          SimpleGraph.rightCayleyMulRightIso_one, mapGraphEnd_refl] }
  map_one' := by
    ext ω; change mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S (1 : Γ)⁻¹) ω = ω
    rw [inv_one, SimpleGraph.rightCayleyMulRightIso_one, mapGraphEnd_refl]
  map_mul' g₁ g₂ := by
    ext ω; change mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S (g₁ * g₂)⁻¹) ω =
      mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g₁⁻¹)
        (mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g₂⁻¹) ω)
    rw [mul_inv_rev, SimpleGraph.rightCayleyMulRightIso_mul, mapGraphEnd_trans]

private lemma endComponent_mulRight_eq {Γ : Type*} [Group Γ] {S : Set Γ} (g : Γ)
    {ω₁ ω₂ : (SimpleGraph.rightCayley S).GraphEnd}
    (hact : rightCayleyEndAction S g⁻¹ ω₁ = ω₂)
    {K L : Set Γ} (hK : K.Finite) (hL : L.Finite) (hKL : L = (· * g) '' K) :
    (ω₂.endComponent hL : Set Γ) = (· * g) '' (ω₁.endComponent hK : Set Γ) := by
  subst hact
  have himg : (SimpleGraph.rightCayleyMulRightIso S (g⁻¹)⁻¹).symm '' L = K := by
    ext x; exact ⟨fun ⟨_, hyL, hy⟩ ↦ by obtain ⟨z, hzK, rfl⟩ := hKL ▸ hyL; simpa [← hy] using hzK,
      fun hxK ↦ ⟨x * g, hKL ▸ ⟨x, hxK, rfl⟩, by simp⟩⟩
  ext v
  have hmem' : v ∈ ((rightCayleyEndAction S g⁻¹ ω₁).endComponent hL : Set Γ) ↔
      v * g⁻¹ ∈ (ω₁.endComponent (hL.image
        (SimpleGraph.rightCayleyMulRightIso S (g⁻¹)⁻¹).symm) : Set Γ) := by
    simpa [rightCayleyEndAction, SimpleGraph.rightCayleyMulRightIso_symm_apply] using
      mem_mapGraphEnd_endComponent_iff (SimpleGraph.rightCayleyMulRightIso S (g⁻¹)⁻¹) ω₁ hL v
  have heq : ∀ {S₁ S₂ : Set Γ} (h₁ : S₁.Finite) (h₂ : S₂.Finite), S₁ = S₂ →
      (ω₁.endComponent h₁ : Set Γ) = (ω₁.endComponent h₂ : Set Γ) := fun _ _ hs ↦ by subst hs; rfl
  rw [hmem', heq (hL.image _) hK himg]
  exact ⟨fun hv ↦ ⟨v * g⁻¹, hv, inv_mul_cancel_right v g⟩,
    fun ⟨_, hw, hweq⟩ ↦ by simpa [← hweq] using hw⟩

private lemma exists_reachable_induce_closedBall {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (o : V) (R : ℕ) {w : V} (hw : G.dist o w ≤ R) :
    let B : Set V := {v : V | G.dist o v ≤ R}
    (G.induce B).Reachable ⟨o, by simp [B]⟩ ⟨w, hw⟩ := by
  classical
  intro B; obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o w
  exact ⟨SimpleGraph.Walk.induce B p fun z hz ↦ (SimpleGraph.dist_le (p.takeUntil z hz)).trans
    ((p.length_takeUntil_le_length hz).trans (hp ▸ hw))⟩

private lemma subset_componentCompl_of_connected_disjoint {V : Type*} {G : SimpleGraph V}
    {K A : Set V} (hAne : A.Nonempty) (hAconn : (G.induce A).Connected) (hdisj : Disjoint A K) :
    ∃ C : G.ComponentCompl K, A ⊆ (C : Set V) := by
  obtain ⟨a, ha⟩ := hAne; have haK : a ∉ K := Set.disjoint_left.mp hdisj ha
  refine ⟨G.componentComplMk haK, fun b hb ↦ ?_⟩
  obtain ⟨p⟩ := hAconn ⟨a, ha⟩ ⟨b, hb⟩
  refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding (G.componentComplMk_mem haK)
    (p.map (SimpleGraph.Embedding.induce A).toHom) fun z hz hzK ↦ ?_
  obtain ⟨w, _, rfl⟩ :=
    List.mem_map.mp (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce A).toHom p ▸ hz)
  exact Set.disjoint_left.mp hdisj w.2 hzK

private lemma subset_of_connected_inter_componentCompl {V : Type*} {G : SimpleGraph V}
    {L : Set V} {D₀ D₁ : G.ComponentCompl L} (hdisjD : Disjoint (D₀ : Set V) (D₁ : Set V))
    (hcomp : ∀ D : G.ComponentCompl L, D = D₀ ∨ D = D₁) {A : Set V} (hAne : A.Nonempty)
    (hAconn : (G.induce A).Connected) (hdisjAL : Disjoint A L)
    (hinter : (A ∩ (D₀ : Set V)).Nonempty) : A ⊆ (D₀ : Set V) := by
  obtain ⟨D, hD⟩ := subset_componentCompl_of_connected_disjoint hAne hAconn hdisjAL
  rcases hcomp D with rfl | rfl
  · exact hD
  · obtain ⟨_, hxA, hx0⟩ := hinter; exact absurd hx0 (Set.disjoint_left.mp hdisjD.symm (hD hxA))

private lemma connected_induce_image_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A : Set V} (hA : (G.induce A).Connected) : (H.induce (e '' A)).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, let ⟨a, ha⟩ := hA.nonempty; ⟨⟨e a, a, ha, rfl⟩⟩⟩
  rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩; obtain ⟨p⟩ := hA ⟨u, hu⟩ ⟨v, hv⟩
  let φ : (G.induce A) →g (H.induce (e '' A)) :=
    { toFun := fun z ↦ ⟨e z.1, z.1, z.2, rfl⟩, map_rel' := fun hab ↦ e.map_rel_iff.mpr hab }
  exact ⟨p.map φ⟩

private lemma exists_connected_separating_finset {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (h2 : G.endCount = 2) :
    ∃ (K : Finset V) (e₀ e₁ : G.GraphEnd),
      (K : Set V).Nonempty ∧ (G.induce (K : Set V)).Connected ∧ e₀ ≠ e₁ ∧
      (∀ e : G.GraphEnd, e = e₀ ∨ e = e₁) ∧
      e₀.endComponent K.finite_toSet ≠ e₁.endComponent K.finite_toSet ∧
      (∀ C : G.ComponentCompl (K : Set V),
        C = e₀.endComponent K.finite_toSet ∨ C = e₁.endComponent K.finite_toSet) := by
  classical
  have hpre : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have : Finite G.end := by rw [SimpleGraph.finite_end_iff_endCount_lt_top, h2]; decide
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨K₀, _, hbij₀, _⟩ :=
    SimpleGraph.exists_finset_end_bijective_infinite_componentCompl G {v₀}
  let R : ℕ := K₀.sup (G.dist v₀)
  have hball_fin : {v : V | G.dist v₀ v ≤ R}.Finite := hconn.finite_dist_le v₀ R
  let B : Finset V := hball_fin.toFinset
  have hB_coe : (B : Set V) = {v : V | G.dist v₀ v ≤ R} := hball_fin.coe_toFinset
  have hv₀B : v₀ ∈ (B : Set V) := by rw [hB_coe]; simp
  have hK₀_sub_B : K₀ ⊆ B := fun _ hu ↦
    Finset.mem_coe.mp (hB_coe.symm ▸ (Finset.le_sup (f := G.dist v₀) hu : _))
  have hB_conn : (G.induce (B : Set V)).Connected := by
    have : Nonempty (B : Set V) := ⟨⟨v₀, hv₀B⟩⟩
    have hreachB : ∀ {w : V} (hw : w ∈ (B : Set V)),
        (G.induce (B : Set V)).Reachable ⟨v₀, hv₀B⟩ ⟨w, hw⟩ := fun {w} hw ↦
      (exists_reachable_induce_closedBall hconn v₀ R
        (hB_coe ▸ hw : w ∈ {v | G.dist v₀ v ≤ R})).map
        (SimpleGraph.induceHom .id fun _ hx ↦ hB_coe.symm ▸ hx)
    exact ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ (hreachB hu).symm.trans (hreachB hv)⟩
  have : Finite (G.ComponentCompl (B : Set V)) := G.componentCompl_finite B
  let finComps : Set (G.ComponentCompl (B : Set V)) := {C | (C : Set V).Finite}
  let finUnion : Set V := ⋃ C ∈ finComps, (C : Set V)
  have hfinUnion_fin : finUnion.Finite := (Set.toFinite finComps).biUnion fun _ hC ↦ hC
  let K : Finset V := B ∪ hfinUnion_fin.toFinset
  have hB_sub_K : (B : Set V) ⊆ (K : Set V) := Finset.coe_subset.mpr Finset.subset_union_left
  have hv₀K : v₀ ∈ (K : Set V) := hB_sub_K hv₀B
  have hK_conn : (G.induce (K : Set V)).Connected := by
    have : Nonempty (K : Set V) := ⟨⟨v₀, hv₀K⟩⟩
    have hreach : ∀ u : K, (G.induce (K : Set V)).Reachable ⟨v₀, hv₀K⟩ u := fun ⟨u, hu⟩ ↦ by
      have hu_mem : u ∈ (B : Set V) ∨ u ∈ finUnion := by
        simpa [K, Finset.mem_coe, Finset.mem_union, hfinUnion_fin.mem_toFinset] using hu
      rcases hu_mem with huB | huF
      · obtain ⟨p⟩ := hB_conn ⟨v₀, hv₀B⟩ ⟨u, huB⟩
        exact ⟨p.map (SimpleGraph.induceHom .id hB_sub_K)⟩
      · obtain ⟨C, hCfin, huC⟩ := Set.mem_iUnion₂.mp huF
        obtain ⟨⟨vC, bC⟩, hvC, hbC, hadj⟩ :=
          SimpleGraph.ComponentCompl.exists_adj_boundary_pair hconn.preconnected ⟨v₀, hv₀B⟩ C
        have hC_sub_K : (C : Set V) ⊆ (K : Set V) := fun w hw ↦ Finset.mem_coe.mpr
          (Finset.mem_union_right _ (hfinUnion_fin.mem_toFinset.mpr (Set.mem_biUnion hCfin hw)))
        obtain ⟨pB⟩ := hB_conn ⟨v₀, hv₀B⟩ ⟨bC, hbC⟩
        obtain ⟨pC⟩ := C.connected_induce_supp ⟨vC, hvC⟩ ⟨u, huC⟩
        have hr1 : (G.induce (K : Set V)).Reachable ⟨v₀, hv₀K⟩ ⟨bC, hB_sub_K hbC⟩ :=
          ⟨pB.map (SimpleGraph.induceHom .id hB_sub_K)⟩
        have hadj' : (G.induce (K : Set V)).Adj ⟨bC, hB_sub_K hbC⟩ ⟨vC, hC_sub_K hvC⟩ := hadj.symm
        exact (hr1.trans (SimpleGraph.Adj.reachable hadj')).trans
          ⟨pC.map (SimpleGraph.induceHom .id hC_sub_K)⟩
    exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  have hcomp_inf : ∀ C : G.ComponentCompl (K : Set V), (C : Set V).Infinite := fun C ↦ by
    obtain ⟨w, hwC⟩ := C.nonempty
    have hwK : w ∉ (K : Set V) := C.notMem_of_mem hwC
    have hwB : w ∉ (B : Set V) := fun h ↦ hwK (hB_sub_K h)
    let C_B := G.componentComplMk hwB; have hwCB : w ∈ C_B := G.componentComplMk_mem hwB
    have hCB_inf : (C_B : Set V).Infinite := fun hfin ↦ hwK (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (hfinUnion_fin.mem_toFinset.mpr (Set.mem_biUnion hfin hwCB))))
    have hCB_disj_K : Disjoint (C_B : Set V) (K : Set V) :=
      Set.disjoint_left.mpr fun z hzCB hzK ↦ by
        rcases (by simpa [K, Finset.mem_coe, Finset.mem_union,
            hfinUnion_fin.mem_toFinset] using hzK : z ∈ (B : Set V) ∨ z ∈ finUnion) with
          hzB | hzF
        · exact C_B.notMem_of_mem hzCB hzB
        · obtain ⟨D, hDfin, hzD⟩ := Set.mem_iUnion₂.mp hzF
          exact hCB_inf ((SimpleGraph.ComponentCompl.pairwise_disjoint.eq
            (Set.not_disjoint_iff.mpr ⟨z, hzCB, hzD⟩)) ▸ hDfin)
    exact hCB_inf.mono fun z hz ↦ by
      obtain ⟨p, hp⟩ := C_B.exists_walk_mem hwCB hz
      exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding hwC p fun y hy hyK ↦
        Set.disjoint_left.mp hCB_disj_K (hp y hy) hyK
  have : Finite G.GraphEnd := Finite.of_equiv G.end G.graphEndEquivEnd.symm
  let : Fintype G.GraphEnd := Fintype.ofFinite G.GraphEnd
  have hnat_card : Nat.card G.GraphEnd = 2 := ENat.natCast_inj.mp (by
    rw [← ENat.card_eq_coe_natCard, ← SimpleGraph.endCount_eq_enatCard_graphEnd, h2]; rfl)
  obtain ⟨e₀, e₁, hne, huniv⟩ := Nat.card_eq_two_iff.mp hnat_card
  have hall : ∀ e : G.GraphEnd, e = e₀ ∨ e = e₁ := fun e ↦ by
    have he : e ∈ ({e₀, e₁} : Set G.GraphEnd) := huniv ▸ Set.mem_univ e; simpa using he
  have hinj_end : Function.Injective (fun e : G.GraphEnd ↦ e.endComponent K.finite_toSet) := by
    intro a b hab
    have hhab : a.endComponent K.finite_toSet = b.endComponent K.finite_toSet := hab
    have hK₀K : K₀ ⊆ K := hK₀_sub_B.trans (Finset.coe_subset.mp hB_sub_K)
    have hhom : (SimpleGraph.«end».component a.toEnd K).hom (Finset.coe_subset.mpr hK₀K) =
        (SimpleGraph.«end».component b.toEnd K).hom (Finset.coe_subset.mpr hK₀K) := by
      rw [SimpleGraph.GraphEnd.toEnd_component, SimpleGraph.GraphEnd.toEnd_component, hhab]
    rw [SimpleGraph.«end».hom_component a.toEnd hK₀K,
      SimpleGraph.«end».hom_component b.toEnd hK₀K] at hhom
    exact SimpleGraph.GraphEnd.toEnd_injective (hbij₀.1 (Subtype.ext hhom))
  refine ⟨K, e₀, e₁, ⟨v₀, hv₀K⟩, hK_conn, hne, hall, fun heq ↦ hne (hinj_end heq), fun C ↦ ?_⟩
  obtain ⟨d, hd⟩ := SimpleGraph.eval_end_surjective_infinite_componentCompl G K ⟨C, hcomp_inf C⟩
  let e := G.graphEndEquivEnd.symm d
  have heC : e.endComponent K.finite_toSet = C := by
    simpa [e, SimpleGraph.endComponent_graphEndEquivEnd_symm] using congrArg Subtype.val hd
  exact (hall e).elim (fun h ↦ Or.inl (h ▸ heC.symm)) (fun h ↦ Or.inr (h ▸ heC.symm))

private noncomputable def setDiffIndex {α : Type*} (A B : Set α) : ℤ :=
  ((A \ B).ncard : ℤ) - ((B \ A).ncard : ℤ)

private lemma setDiffIndex_symm {α : Type*} (A B : Set α) :
    setDiffIndex B A = -setDiffIndex A B := by dsimp only [setDiffIndex]; ring

private lemma setDiffIndex_image {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (A B : Set α) : setDiffIndex (f '' A) (f '' B) = setDiffIndex A B := by
  dsimp only [setDiffIndex]
  rw [← Set.image_sdiff hf, ← Set.image_sdiff hf,
    Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hf]

private lemma setDiffIndex_compl {α : Type*} (A B : Set α) :
    setDiffIndex Aᶜ Bᶜ = -setDiffIndex A B := by
  dsimp only [setDiffIndex]
  rw [show Aᶜ \ Bᶜ = B \ A by ext x; simp [and_comm],
    show Bᶜ \ Aᶜ = A \ B by ext x; simp [and_comm]]; ring

private lemma setDiffIndex_add {α : Type*} {A B C : Set α}
    (hAB₁ : (A \ B).Finite) (hAB₂ : (B \ A).Finite)
    (hBC₁ : (B \ C).Finite) (hBC₂ : (C \ B).Finite) :
    setDiffIndex A C = setDiffIndex A B + setDiffIndex B C := by
  classical
  let U : Set α := (A \ B) ∪ (B \ A) ∪ (B \ C) ∪ (C \ B)
  have hU_fin : U.Finite := ((hAB₁.union hAB₂).union hBC₁).union hBC₂
  let Uf : Finset α := hU_fin.toFinset
  have hdiff_eq : ∀ X Y : Set α, (X \ Y ⊆ U) → (Y \ X ⊆ U) → setDiffIndex X Y =
      ((Uf.filter (· ∈ X)).card : ℤ) - ((Uf.filter (· ∈ Y)).card : ℤ) := fun X Y hXY hYX ↦ by
    have hcard : ∀ P Q : Set α, P \ Q ⊆ U →
        (P \ Q).ncard = ((Uf.filter (· ∈ P)) \ (Uf.filter (· ∈ Q))).card := fun P Q hPQ ↦ by
      have h1 : (((Uf.filter (· ∈ P)) \ (Uf.filter (· ∈ Q)) : Finset α) : Set α) = P \ Q := by
        ext z; simp only [Uf, Finset.coe_sdiff, Finset.coe_filter, Set.mem_sdiff,
          Set.mem_ofPred_eq, hU_fin.mem_toFinset]
        exact ⟨fun ⟨⟨_, hzP⟩, hnot⟩ ↦ ⟨hzP, fun hzQ ↦ hnot ⟨‹_›, hzQ⟩⟩,
          fun ⟨hzP, hzQ⟩ ↦ ⟨⟨hPQ ⟨hzP, hzQ⟩, hzP⟩, fun ⟨_, h⟩ ↦ hzQ h⟩⟩
      rw [← h1, Set.ncard_coe_finset]
    let Xf := Uf.filter (· ∈ X); let Yf := Uf.filter (· ∈ Y)
    have hs1 := Finset.card_sdiff_add_card_inter Xf Yf
    have hs2 := Finset.card_sdiff_add_card_inter Yf Xf; rw [Finset.inter_comm] at hs2
    dsimp only [setDiffIndex, Xf, Yf] at hs1 hs2 ⊢; rw [hcard X Y hXY, hcard Y X hYX]; omega
  rw [hdiff_eq A C (fun x ⟨hA, hC⟩ ↦ if hB : x ∈ B then Or.inl (Or.inr ⟨hB, hC⟩)
      else Or.inl (Or.inl (Or.inl ⟨hA, hB⟩)))
    (fun x ⟨hC, hA⟩ ↦ if hB : x ∈ B then Or.inl (Or.inl (Or.inr ⟨hB, hA⟩)) else Or.inr ⟨hC, hB⟩),
    hdiff_eq A B (fun _ h ↦ Or.inl (Or.inl (Or.inl h))) (fun _ h ↦ Or.inl (Or.inl (Or.inr h))),
    hdiff_eq B C (fun _ h ↦ Or.inl (Or.inr h)) (fun _ h ↦ Or.inr h)]
  ring

private lemma setDiffIndex_mul_cocycle {Γ : Type*} [Group Γ] (C₀ : Set Γ) {g h : Γ}
    (hg1 : (((· * g) '' C₀) \ C₀).Finite) (hg2 : (C₀ \ ((· * g) '' C₀)).Finite)
    (hh1 : (((· * h) '' C₀) \ C₀).Finite) (hh2 : (C₀ \ ((· * h) '' C₀)).Finite) :
    setDiffIndex C₀ ((· * (g * h)) '' C₀) =
      setDiffIndex C₀ ((· * g) '' C₀) + setDiffIndex C₀ ((· * h) '' C₀) := by
  have hcomp_eq : (· * (g * h)) '' C₀ = (· * h) '' ((· * g) '' C₀) := by ext x; simp [mul_assoc]
  have h3 : (((· * h) '' C₀) \ ((· * (g * h)) '' C₀)).Finite := by
    rw [hcomp_eq, ← Set.image_sdiff (mul_left_injective h)]; exact hg2.image _
  have h4 : (((· * (g * h)) '' C₀) \ ((· * h) '' C₀)).Finite := by
    rw [hcomp_eq, ← Set.image_sdiff (mul_left_injective h)]; exact hg1.image _
  rw [setDiffIndex_add hh2 hh1 h3 h4, hcomp_eq, setDiffIndex_image (mul_left_injective h)]; ring

private lemma setDiffIndex_conj_neg {Γ : Type*} [Group Γ] (C₀ : Set Γ) {s r : Γ}
    (hs1 : (((· * s) '' C₀) \ C₀ᶜ).Finite) (hs2 : (C₀ᶜ \ ((· * s) '' C₀)).Finite)
    (hr1 : (((· * r) '' C₀) \ C₀).Finite) (hr2 : (C₀ \ ((· * r) '' C₀)).Finite) :
    setDiffIndex C₀ ((· * (s * r * s⁻¹)) '' C₀) = -setDiffIndex C₀ ((· * r) '' C₀) := by
  classical
  let A := (· * s) '' C₀; let B := C₀ᶜ; let A' := (· * r) '' A; let B' := (· * r) '' B
  have hA_eq : (· * s) '' ((· * (s * r * s⁻¹)) '' C₀) = A' := by ext x; simp [A, A', mul_assoc]
  have himgB : B' = ((· * r) '' C₀)ᶜ := Set.image_compl_eq (Equiv.mulRight r).bijective
  have h3 : (B \ B').Finite :=
    (show B \ B' = ((· * r) '' C₀) \ C₀ by ext x; simp [B, himgB, and_comm]) ▸ hr1
  have h4 : (B' \ B).Finite :=
    (show B' \ B = C₀ \ ((· * r) '' C₀) by ext x; simp [B, himgB, and_comm]) ▸ hr2
  have h5 : (B' \ A').Finite := by
    rw [show B' \ A' = (· * r) '' (B \ A) from (Set.image_sdiff (mul_left_injective r) B A).symm]
    exact hs2.image _
  have h6 : (A' \ B').Finite := by
    rw [show A' \ B' = (· * r) '' (A \ B) from (Set.image_sdiff (mul_left_injective r) A B).symm]
    exact hs1.image _
  have hBA'1 : (B \ A').Finite := (h3.union h5).subset fun x ⟨hxB, hxA'⟩ ↦
    if hxB' : x ∈ B' then Or.inr ⟨hxB', hxA'⟩ else Or.inl ⟨hxB, hxB'⟩
  have hBA'2 : (A' \ B).Finite := (h6.union h4).subset fun x ⟨hxA', hxB⟩ ↦
    if hxB' : x ∈ B' then Or.inr ⟨hxB', hxB⟩ else Or.inl ⟨hxA', hxB'⟩
  rw [← setDiffIndex_image (mul_left_injective s), hA_eq]
  change setDiffIndex A A' = -setDiffIndex C₀ ((· * r) '' C₀)
  rw [setDiffIndex_add hs1 hs2 hBA'1 hBA'2, setDiffIndex_add h3 h4 h5 h6,
    show setDiffIndex B' A' = -setDiffIndex A B by
      dsimp only [B', A']; rw [setDiffIndex_image (mul_left_injective r), setDiffIndex_symm],
    show setDiffIndex B B' = -setDiffIndex C₀ ((· * r) '' C₀) by
      dsimp only [B]; rw [himgB, setDiffIndex_compl]]; ring

private lemma image_endComponent_inter_finite {Γ : Type*} [Group Γ] {S : Set Γ}
    (hLF : (SimpleGraph.rightCayley S).LocallyFinite)
    (hpre : Fact (SimpleGraph.rightCayley S).Preconnected)
    {K : Finset Γ} {e₀ e₁ e' e'' : (SimpleGraph.rightCayley S).GraphEnd}
    (hne' : e' ≠ e'') (hall' : ∀ e : (SimpleGraph.rightCayley S).GraphEnd, e = e' ∨ e = e'')
    (hC_ne' : e'.endComponent K.finite_toSet ≠ e''.endComponent K.finite_toSet)
    {g : Γ} (hact0 : rightCayleyEndAction S g⁻¹ e₀ = e')
    (hact1 : rightCayleyEndAction S g⁻¹ e₁ = e'') :
    (((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ)) ∩
      (e''.endComponent K.finite_toSet : Set Γ)).Finite := by
  classical
  let G := SimpleGraph.rightCayley S; let Kg : Finset Γ := K.image (· * g)
  have hKg_coe : (Kg : Set Γ) = (· * g) '' (K : Set Γ) := Finset.coe_image
  have hC₀g : (e'.endComponent Kg.finite_toSet : Set Γ) =
      (· * g) '' (e₀.endComponent K.finite_toSet : Set Γ) :=
    endComponent_mulRight_eq g hact0 K.finite_toSet Kg.finite_toSet hKg_coe
  have hC₁g : (e''.endComponent Kg.finite_toSet : Set Γ) =
      (· * g) '' (e₁.endComponent K.finite_toSet : Set Γ) :=
    endComponent_mulRight_eq g hact1 K.finite_toSet Kg.finite_toSet hKg_coe
  have h01 : e₀ ≠ e₁ := fun h ↦ hne' (by rw [← hact0, ← hact1, h])
  have hC_ne : e₀.endComponent K.finite_toSet ≠ e₁.endComponent K.finite_toSet := fun h ↦ by
    rcases hall' e₀ with rfl | rfl <;> rcases hall' e₁ with rfl | rfl <;>
      first | exact h01 rfl | exact hC_ne' h | exact hC_ne'.symm h
  have hdisj_g : Disjoint ((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ))
      ((· * g) '' (e₁.endComponent K.finite_toSet : Set Γ)) :=
    Set.disjoint_image_of_injective (mul_left_injective g)
      (SimpleGraph.ComponentCompl.pairwise_disjoint hC_ne)
  let L : Finset Γ := K ∪ Kg
  have : Finite (G.ComponentCompl (L : Set Γ)) := G.componentCompl_finite L
  have hfinL_fin : (⋃ D ∈ {D : G.ComponentCompl (L : Set Γ) | (D : Set Γ).Finite},
      (D : Set Γ)).Finite :=
    (Set.toFinite {D : G.ComponentCompl (L : Set Γ) | (D : Set Γ).Finite}).biUnion fun _ h ↦ h
  refine hfinL_fin.subset fun x ⟨hx0g, hx''⟩ ↦ ?_
  have hxK : x ∉ (K : Set Γ) := (e''.endComponent K.finite_toSet).notMem_of_mem hx''
  have hxKg : x ∉ (Kg : Set Γ) := (e'.endComponent Kg.finite_toSet).notMem_of_mem
    (by change x ∈ (e'.endComponent Kg.finite_toSet : Set Γ); rw [hC₀g]; exact hx0g)
  have hxL : x ∉ (L : Set Γ) := fun h ↦ (Finset.mem_union.mp (Finset.mem_coe.mp h)).elim hxK hxKg
  let D := G.componentComplMk hxL; refine Set.mem_biUnion ?_ (G.componentComplMk_mem hxL)
  change (D : Set Γ).Finite; by_contra hDinf
  obtain ⟨d, hd⟩ := SimpleGraph.eval_end_surjective_infinite_componentCompl G L ⟨D, hDinf⟩
  let ω := G.graphEndEquivEnd.symm d
  have hωL : (ω.endComponent L.finite_toSet : Set Γ) = D := by
    simpa [ω, SimpleGraph.endComponent_graphEndEquivEnd_symm] using congrArg Subtype.val hd
  have hxωL : x ∈ ω.endComponent L.finite_toSet := by
    change x ∈ (ω.endComponent L.finite_toSet : Set Γ); rw [hωL]; exact G.componentComplMk_mem hxL
  have hωK : ω.endComponent K.finite_toSet = e''.endComponent K.finite_toSet := by
    have hxK' : x ∈ ω.endComponent K.finite_toSet := by
      rw [← SimpleGraph.GraphEnd.toEnd_component]
      exact SimpleGraph.«end».component_subset_of_subset ω.toEnd Finset.subset_union_left hxωL
    exact SimpleGraph.ComponentCompl.pairwise_disjoint.eq
      (Set.not_disjoint_iff.mpr ⟨x, hxK', hx''⟩)
  have hω_eq : ω = e'' := (hall' ω).elim (fun h ↦ absurd hωK (h ▸ hC_ne')) id
  have hxKg' : x ∈ e''.endComponent Kg.finite_toSet := by
    rw [← hω_eq, ← SimpleGraph.GraphEnd.toEnd_component]
    exact SimpleGraph.«end».component_subset_of_subset ω.toEnd Finset.subset_union_right hxωL
  exact Set.disjoint_left.mp hdisj_g hx0g (hC₁g ▸ hxKg')

private lemma sdiff_finite_of_endComponent {Γ : Type*} [Group Γ] {S : Set Γ}
    (hLF : (SimpleGraph.rightCayley S).LocallyFinite)
    (hpre : Fact (SimpleGraph.rightCayley S).Preconnected)
    {K : Finset Γ} {e₀ e₁ e' e'' : (SimpleGraph.rightCayley S).GraphEnd}
    (hne' : e' ≠ e'') (hall' : ∀ e : (SimpleGraph.rightCayley S).GraphEnd, e = e' ∨ e = e'')
    (hC_ne' : e'.endComponent K.finite_toSet ≠ e''.endComponent K.finite_toSet)
    (hcomp' : ∀ C : (SimpleGraph.rightCayley S).ComponentCompl (K : Set Γ),
      C = e'.endComponent K.finite_toSet ∨ C = e''.endComponent K.finite_toSet)
    {g : Γ} (hact0 : rightCayleyEndAction S g⁻¹ e₀ = e')
    (hact1 : rightCayleyEndAction S g⁻¹ e₁ = e'') :
    (((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ)) \
      (e'.endComponent K.finite_toSet : Set Γ)).Finite ∧
    ((e'.endComponent K.finite_toSet : Set Γ) \
      ((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ))).Finite := by
  classical
  let G := SimpleGraph.rightCayley S; let Kg : Finset Γ := K.image (· * g)
  have hKg_coe : (Kg : Set Γ) = (· * g) '' (K : Set Γ) := Finset.coe_image
  let C₀ : Set Γ := (e₀.endComponent K.finite_toSet : Set Γ)
  let C₁ : Set Γ := (e₁.endComponent K.finite_toSet : Set Γ)
  let C' : Set Γ := (e'.endComponent K.finite_toSet : Set Γ)
  let C'' : Set Γ := (e''.endComponent K.finite_toSet : Set Γ)
  have h01 : e₀ ≠ e₁ := fun h ↦ hne' (by rw [← hact0, ← hact1, h])
  have hmem : ∀ {x : Γ} (hx : x ∉ (K : Set Γ)) {e : G.GraphEnd},
      G.componentComplMk hx = e.endComponent K.finite_toSet →
      x ∈ (e.endComponent K.finite_toSet : Set Γ) := fun {x} hx {e} h ↦ by
    rw [← h]; exact G.componentComplMk_mem hx
  have hpartK : ∀ x : Γ, x ∈ (K : Set Γ) ∨ x ∈ C' ∨ x ∈ C'' := fun x ↦
    if hxK : x ∈ (K : Set Γ) then Or.inl hxK else Or.inr <|
      (hcomp' (G.componentComplMk hxK)).elim (fun h ↦ Or.inl (hmem hxK h))
        (fun h ↦ Or.inr (hmem hxK h))
  have hcomp_orig : ∀ C : G.ComponentCompl (K : Set Γ),
      C = e₀.endComponent K.finite_toSet ∨ C = e₁.endComponent K.finite_toSet := fun C ↦ by
    rcases hall' e₀ with rfl | rfl <;> rcases hall' e₁ with rfl | rfl <;>
      first | exact absurd rfl h01 | exact hcomp' C | exact (hcomp' C).symm
  have hpartKg : ∀ x : Γ, x ∈ (Kg : Set Γ) ∨ x ∈ (· * g) '' C₀ ∨ x ∈ (· * g) '' C₁ := fun x ↦
    if hxKg : x ∈ (Kg : Set Γ) then Or.inl hxKg else Or.inr <| by
      have hxK : x * g⁻¹ ∉ (K : Set Γ) := fun h ↦ hxKg (hKg_coe ▸ ⟨x * g⁻¹, h, by simp⟩)
      exact (hcomp_orig (G.componentComplMk hxK)).elim
        (fun h ↦ Or.inl ⟨x * g⁻¹, hmem hxK h, inv_mul_cancel_right x g⟩)
        (fun h ↦ Or.inr ⟨x * g⁻¹, hmem hxK h, inv_mul_cancel_right x g⟩)
  have hfin1 := image_endComponent_inter_finite hLF hpre hne' hall' hC_ne' hact0 hact1
  have hfin2 : (C' ∩ ((· * g) '' C₁)).Finite := Set.inter_comm _ _ ▸
    image_endComponent_inter_finite hLF hpre hne'.symm (fun e ↦ (hall' e).symm)
      hC_ne'.symm hact1 hact0
  exact ⟨(K.finite_toSet.union hfin1).subset fun x ⟨hx0g, hxnot'⟩ ↦
      (hpartK x).elim Or.inl fun h ↦ h.elim (fun hx' ↦ absurd hx' hxnot')
        fun hx'' ↦ Or.inr ⟨hx0g, hx''⟩,
    (Kg.finite_toSet.union hfin2).subset fun x ⟨hx', hxnot0g⟩ ↦
      (hpartKg x).elim Or.inl fun h ↦ h.elim (fun hx0g ↦ absurd hx0g hxnot0g)
        fun hx1g ↦ Or.inr ⟨hx', hx1g⟩⟩

private lemma boundary_contra_of_eq_shift {Γ : Type*} [Group Γ] {S : Set Γ}
    (hconn : (SimpleGraph.rightCayley S).Connected) {K Kg : Finset Γ}
    (hKne : (K : Set Γ).Nonempty) (hdisjK : Disjoint (K : Set Γ) (Kg : Set Γ))
    {C : (SimpleGraph.rightCayley S).ComponentCompl (K : Set Γ)}
    {D : (SimpleGraph.rightCayley S).ComponentCompl (Kg : Set Γ)}
    {Cg Cg' : Set Γ} (hDCg : (D : Set Γ) = Cg) (hdisj_g : Disjoint Cg' Cg)
    (hCeq : (C : Set Γ) = Cg) (hKsub : (K : Set Γ) ⊆ Cg') : False := by
  obtain ⟨⟨v, k⟩, hvC, hkK, hadj⟩ :=
    SimpleGraph.ComponentCompl.exists_adj_boundary_pair hconn.preconnected hKne C
  have hvD : v ∈ D := by change v ∈ (D : Set Γ); rw [hDCg, ← hCeq]; exact hvC
  have hk_notKg : k ∉ (Kg : Set Γ) := fun h ↦ Set.disjoint_left.mp hdisjK hkK h
  exact Set.disjoint_left.mp hdisj_g (hKsub hkK)
    (hDCg ▸ SimpleGraph.ComponentCompl.mem_of_adj v k hvD hk_notKg hadj)

private lemma cocycle_ne_zero_of_disjoint {Γ : Type*} [Group Γ] {S : Set Γ}
    (hconn : (SimpleGraph.rightCayley S).Connected)
    {K : Finset Γ} (hKne : (K : Set Γ).Nonempty)
    (hKconn : (SimpleGraph.rightCayley S |>.induce (K : Set Γ)).Connected)
    {e₀ e₁ : (SimpleGraph.rightCayley S).GraphEnd}
    (hC_ne : e₀.endComponent K.finite_toSet ≠ e₁.endComponent K.finite_toSet)
    (hcomp : ∀ C : (SimpleGraph.rightCayley S).ComponentCompl (K : Set Γ),
      C = e₀.endComponent K.finite_toSet ∨ C = e₁.endComponent K.finite_toSet)
    {g : Γ} (hact0 : rightCayleyEndAction S g⁻¹ e₀ = e₀)
    (hact1 : rightCayleyEndAction S g⁻¹ e₁ = e₁)
    (hfin0 : (((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ)) \
      (e₀.endComponent K.finite_toSet : Set Γ)).Finite)
    (hfin1 : ((e₀.endComponent K.finite_toSet : Set Γ) \
      ((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ))).Finite)
    (hfin_c1 : ((e₁.endComponent K.finite_toSet : Set Γ) \
      ((· * g) '' (e₁.endComponent K.finite_toSet : Set Γ))).Finite)
    (hdisjK : Disjoint (K : Set Γ) ((· * g) '' (K : Set Γ))) :
    setDiffIndex (e₀.endComponent K.finite_toSet : Set Γ)
      ((· * g) '' (e₀.endComponent K.finite_toSet : Set Γ)) ≠ 0 := by
  classical
  let G := SimpleGraph.rightCayley S
  let C₀ : G.ComponentCompl (K : Set Γ) := e₀.endComponent K.finite_toSet
  let C₁ : G.ComponentCompl (K : Set Γ) := e₁.endComponent K.finite_toSet
  let Kg : Finset Γ := K.image (· * g)
  have hKg_coe : (Kg : Set Γ) = (· * g) '' (K : Set Γ) := Finset.coe_image
  let C₀g : Set Γ := (· * g) '' (C₀ : Set Γ); let C₁g : Set Γ := (· * g) '' (C₁ : Set Γ)
  have hC₀g_comp : (e₀.endComponent Kg.finite_toSet : Set Γ) = C₀g :=
    endComponent_mulRight_eq g hact0 K.finite_toSet Kg.finite_toSet hKg_coe
  have hC₁g_comp : (e₁.endComponent Kg.finite_toSet : Set Γ) = C₁g :=
    endComponent_mulRight_eq g hact1 K.finite_toSet Kg.finite_toSet hKg_coe
  have hdisj_C01 : Disjoint (C₀ : Set Γ) (C₁ : Set Γ) :=
    SimpleGraph.ComponentCompl.pairwise_disjoint hC_ne
  have hdisj_g : Disjoint C₀g C₁g :=
    Set.disjoint_image_of_injective (mul_left_injective g) hdisj_C01
  have hinter_inf : ∀ {A B : Set Γ}, A.Infinite → (A \ B).Finite → (A ∩ B).Infinite :=
    fun {A B} hA hAB hfin ↦ hA ((hfin.union hAB).subset fun x hx ↦
      if h : x ∈ B then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩)
  have hC₀_inter_inf := hinter_inf (SimpleGraph.«end».component_infinite e₀.toEnd K) hfin1
  have hC₁_inter_inf := hinter_inf (SimpleGraph.«end».component_infinite e₁.toEnd K) hfin_c1
  let iso := SimpleGraph.rightCayleyMulRightIso S g
  have hKg_conn : (G.induce (Kg : Set Γ)).Connected :=
    hKg_coe ▸ connected_induce_image_of_iso iso hKconn
  have hC₀g_conn := connected_induce_image_of_iso iso C₀.connected_induce_supp
  have hC₁g_conn := connected_induce_image_of_iso iso C₁.connected_induce_supp
  have hcomp_Kg : ∀ D : G.ComponentCompl (Kg : Set Γ),
      D = e₀.endComponent Kg.finite_toSet ∨ D = e₁.endComponent Kg.finite_toSet := fun D ↦ by
    obtain ⟨x, hxD⟩ := D.nonempty
    have hxKg : x ∉ (Kg : Set Γ) := D.notMem_of_mem hxD
    have hxK : x * g⁻¹ ∉ (K : Set Γ) := fun h ↦ hxKg (hKg_coe ▸ ⟨x * g⁻¹, h, by simp⟩)
    have step : ∀ {e : G.GraphEnd}, G.componentComplMk hxK = e.endComponent K.finite_toSet →
        (e.endComponent Kg.finite_toSet : Set Γ) =
          (· * g) '' (e.endComponent K.finite_toSet : Set Γ) →
        D = e.endComponent Kg.finite_toSet := fun hc hcg ↦
      SimpleGraph.ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr
        ⟨x, hxD, hcg ▸ ⟨x * g⁻¹, by rw [← hc]; exact G.componentComplMk_mem hxK,
          inv_mul_cancel_right x g⟩⟩)
    exact (hcomp (G.componentComplMk hxK)).elim
      (fun h ↦ Or.inl (step h hC₀g_comp)) (fun h ↦ Or.inr (step h hC₁g_comp))
  have hdisj_Kg_comp : Disjoint (e₀.endComponent Kg.finite_toSet : Set Γ)
      (e₁.endComponent Kg.finite_toSet : Set Γ) := hC₀g_comp ▸ hC₁g_comp ▸ hdisj_g
  have hKg_sub : (Kg : Set Γ) ⊆ (C₀ : Set Γ) ∨ (Kg : Set Γ) ⊆ (C₁ : Set Γ) := by
    obtain ⟨k, hk⟩ := hKne
    obtain ⟨D, hD⟩ := subset_componentCompl_of_connected_disjoint
      ⟨k * g, hKg_coe ▸ ⟨k, hk, rfl⟩⟩ hKg_conn (hKg_coe ▸ hdisjK.symm)
    rcases hcomp D with rfl | rfl <;> [exact Or.inl hD; exact Or.inr hD]
  have hK_sub : (K : Set Γ) ⊆ C₀g ∨ (K : Set Γ) ⊆ C₁g := by
    obtain ⟨D, hD⟩ := subset_componentCompl_of_connected_disjoint hKne hKconn (hKg_coe ▸ hdisjK)
    rcases hcomp_Kg D with rfl | rfl
    · exact Or.inl (hC₀g_comp ▸ hD)
    · exact Or.inr (hC₁g_comp ▸ hD)
  have hC1_sub : (Kg : Set Γ) ⊆ (C₀ : Set Γ) → (C₁ : Set Γ) ⊆ C₁g := fun hKg0 ↦
    hC₁g_comp ▸ subset_of_connected_inter_componentCompl hdisj_Kg_comp.symm
      (fun D ↦ (hcomp_Kg D).symm) ⟨C₁.nonempty.some, C₁.nonempty.some_mem⟩
      C₁.connected_induce_supp (Set.disjoint_of_subset_right hKg0 hdisj_C01.symm)
      (let ⟨x, hx1, hx1g⟩ := hC₁_inter_inf.nonempty; ⟨x, hx1, hC₁g_comp ▸ hx1g⟩)
  have hC0_sub : (Kg : Set Γ) ⊆ (C₁ : Set Γ) → (C₀ : Set Γ) ⊆ C₀g := fun hKg1 ↦
    hC₀g_comp ▸ subset_of_connected_inter_componentCompl hdisj_Kg_comp hcomp_Kg
      ⟨C₀.nonempty.some, C₀.nonempty.some_mem⟩ C₀.connected_induce_supp
      (Set.disjoint_of_subset_right hKg1 hdisj_C01)
      (let ⟨x, hx0, hx0g⟩ := hC₀_inter_inf.nonempty; ⟨x, hx0, hC₀g_comp ▸ hx0g⟩)
  have hC0g_sub : (K : Set Γ) ⊆ C₁g → C₀g ⊆ (C₀ : Set Γ) := fun hK1 ↦
    subset_of_connected_inter_componentCompl hdisj_C01 hcomp
      ⟨C₀.nonempty.some * g, C₀.nonempty.some, C₀.nonempty.some_mem, rfl⟩ hC₀g_conn
      (Set.disjoint_of_subset_right hK1 hdisj_g)
      (let ⟨x, hx0, hx0g⟩ := hC₀_inter_inf.nonempty; ⟨x, hx0g, hx0⟩)
  have hC1g_sub : (K : Set Γ) ⊆ C₀g → C₁g ⊆ (C₁ : Set Γ) := fun hK0 ↦
    subset_of_connected_inter_componentCompl hdisj_C01.symm (fun D ↦ (hcomp D).symm)
      ⟨C₁.nonempty.some * g, C₁.nonempty.some, C₁.nonempty.some_mem, rfl⟩ hC₁g_conn
      (Set.disjoint_of_subset_right hK0 hdisj_g.symm)
      (let ⟨x, hx1, hx1g⟩ := hC₁_inter_inf.nonempty; ⟨x, hx1g, hx1⟩)
  obtain ⟨k, hk⟩ := hKne
  rcases hKg_sub with hKg0 | hKg1 <;> rcases hK_sub with hK0 | hK1
  · exact absurd (boundary_contra_of_eq_shift hconn ⟨k, hk⟩ (hKg_coe ▸ hdisjK) hC₁g_comp
      hdisj_g (le_antisymm (hC1_sub hKg0) (hC1g_sub hK0)) hK0) id
  · have hkg : k * g ∈ (Kg : Set Γ) := hKg_coe ▸ ⟨k, hk, rfl⟩
    have hpos : 0 < ((C₀ : Set Γ) \ C₀g).ncard := (Set.ncard_pos hfin1).mpr
      ⟨k * g, hKg0 hkg, fun hxg ↦ (e₀.endComponent Kg.finite_toSet).notMem_of_mem
        (SetLike.mem_coe.mp (hC₀g_comp ▸ hxg)) hkg⟩
    change setDiffIndex (C₀ : Set Γ) C₀g ≠ 0
    dsimp only [setDiffIndex]; rw [Set.sdiff_eq_empty.mpr (hC0g_sub hK1), Set.ncard_empty]; omega
  · have hpos : 0 < (C₀g \ (C₀ : Set Γ)).ncard := (Set.ncard_pos hfin0).mpr
      ⟨k, hK0 hk, fun hx0 ↦ C₀.notMem_of_mem hx0 hk⟩
    change setDiffIndex (C₀ : Set Γ) C₀g ≠ 0
    dsimp only [setDiffIndex]; rw [Set.sdiff_eq_empty.mpr (hC0_sub hKg1), Set.ncard_empty]; omega
  · exact absurd (boundary_contra_of_eq_shift hconn ⟨k, hk⟩ (hKg_coe ▸ hdisjK) hC₀g_comp
      hdisj_g.symm (le_antisymm (hC0_sub hKg1) (hC0g_sub hK1)) hK1) id

private lemma orderOf_gen_int {Q : Type*} [Group Q] {Q₀ : Subgroup Q}
    (e_Q₀_Z : Q₀ ≃* Multiplicative ℤ) :
    orderOf ((e_Q₀_Z.symm (Multiplicative.ofAdd 1) : Q₀) : Q) = 0 := by
  rw [Subgroup.orderOf_coe, ← e_Q₀_Z.orderOf_eq _, MulEquiv.apply_symm_apply,
    orderOf_eq_zero_iff']
  intro n hn hpow; have h := congrArg Multiplicative.toAdd hpow
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one, Nat.cast_eq_zero] at h
  exact hn.ne' h

private lemma mem_iff_zpow_gen_int {Q : Type*} [Group Q] {Q₀ : Subgroup Q}
    (e_Q₀_Z : Q₀ ≃* Multiplicative ℤ) {q : Q} (hq : q ∈ Q₀) :
    ∃ k : ℤ, q = ((e_Q₀_Z.symm (Multiplicative.ofAdd 1) : Q₀) : Q) ^ k := by
  let k : ℤ := Multiplicative.toAdd (e_Q₀_Z ⟨q, hq⟩)
  refine ⟨k, ?_⟩; change (⟨q, hq⟩ : Q₀).1 = (e_Q₀_Z.symm (Multiplicative.ofAdd 1) ^ k : Q₀).1
  refine congrArg Subtype.val (e_Q₀_Z.injective ?_)
  rw [map_zpow, MulEquiv.apply_symm_apply]; apply Multiplicative.toAdd.injective; simp [k]

private lemma zpow_eq_one_iff_zero_of_orderOf_zero {Q : Type*} [Group Q] {r : Q}
    (hr : orderOf r = 0) {k : ℤ} (hk : r ^ k = 1) : k = 0 := by
  have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hk; rw [hr] at hdvd; exact zero_dvd_iff.mp hdvd

private lemma dihedral_of_index_two_normal_int {Q : Type*} [Group Q]
    (Q₀ : Subgroup Q) [Q₀.Normal] (hQ₀_idx : Q₀.index = 2)
    (e_Q₀_Z : Q₀ ≃* Multiplicative ℤ) {s : Q} (hs_notQ₀ : s ∉ Q₀)
    (hsrs : s * (e_Q₀_Z.symm (Multiplicative.ofAdd 1) : Q) * s⁻¹ =
      ((e_Q₀_Z.symm (Multiplicative.ofAdd 1) : Q))⁻¹) :
    Nonempty (Q ≃* DihedralGroup 0) := by
  classical
  let r₀ : Q₀ := e_Q₀_Z.symm (Multiplicative.ofAdd 1); let r : Q := (r₀ : Q)
  have hr_order : orderOf r = 0 := orderOf_gen_int e_Q₀_Z
  have : Nat.card (Q ⧸ Q₀) = 2 := by rw [← Subgroup.index, hQ₀_idx]
  have : Finite (Q ⧸ Q₀) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (Q ⧸ Q₀) := Fintype.ofFinite _
  have hft_q : Fintype.card (Q ⧸ Q₀) = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hs_sq : s * s = 1 := by
    have hs2_Q₀ : s * s ∈ Q₀ := by
      have hmk := pow_card_eq_one (x := QuotientGroup.mk' Q₀ s)
      rw [hft_q, ← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hmk
      simpa [sq] using hmk
    obtain ⟨m, hm⟩ := mem_iff_zpow_gen_int e_Q₀_Z hs2_Q₀
    have hm_neg : r ^ m = r ^ (-m) := by
      calc r ^ m = s * s := hm.symm
        _ = s * (s * s) * s⁻¹ := by group
        _ = s * (r ^ m) * s⁻¹ := by rw [hm]
        _ = (s * r * s⁻¹) ^ m := by rw [← conj_zpow]
        _ = r ^ (-m) := by rw [hsrs, inv_zpow, zpow_neg]
    have hm0 := zpow_eq_one_iff_zero_of_orderOf_zero hr_order
      (by rw [zpow_sub, hm_neg, mul_inv_cancel] : r ^ (m - (-m)) = 1)
    rw [hm, (by omega : m = 0), zpow_zero]
  let t : Q := s * r
  have ht_sq : t * t = 1 := by
    calc t * t = (s * r * s⁻¹) * (s * s) * r := by dsimp only [t]; group
      _ = 1 := by rw [hsrs, hs_sq]; simp [r, r₀]
  have hs1 : s ≠ 1 := fun h1 ↦ hs_notQ₀ (h1 ▸ Q₀.one_mem)
  have ht1 : t ≠ 1 := fun h1 ↦ hs_notQ₀ ((eq_inv_of_mul_eq_one_left h1) ▸ Q₀.inv_mem r₀.2)
  have hst : s * t = r := by dsimp only [t]; rw [← mul_assoc, hs_sq, one_mul]
  have hst_order : orderOf (s * t) = 0 := by rwa [hst]
  have hgen : Subgroup.closure ({s, t} : Set Q) = ⊤ := by
    rw [eq_top_iff]; intro q _
    have hs_mem : s ∈ Subgroup.closure ({s, t} : Set Q) := Subgroup.subset_closure (by simp)
    have hr_clos : r ∈ Subgroup.closure ({s, t} : Set Q) :=
      hst ▸ Subgroup.mul_mem _ hs_mem (Subgroup.subset_closure (by simp))
    have hQ₀_le : Q₀ ≤ Subgroup.closure ({s, t} : Set Q) := fun x hx ↦ by
      obtain ⟨k, rfl⟩ := mem_iff_zpow_gen_int e_Q₀_Z hx; exact Subgroup.zpow_mem _ hr_clos k
    have hne_coset : (QuotientGroup.mk' Q₀ 1) ≠ (QuotientGroup.mk' Q₀ s) := fun heq ↦ by
      rw [eq_comm, QuotientGroup.mk'_eq_mk'] at heq; obtain ⟨z, hz, hzs⟩ := heq
      exact hs_notQ₀ ((eq_inv_of_mul_eq_one_left (by simpa using hzs)) ▸ Q₀.inv_mem hz)
    have hq_mem : QuotientGroup.mk' Q₀ q ∈
        ({QuotientGroup.mk' Q₀ 1, QuotientGroup.mk' Q₀ s} : Finset (Q ⧸ Q₀)) :=
      (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne_coset, hft_q])).symm ▸
        Finset.mem_univ _
    rcases Finset.mem_insert.mp hq_mem with hq1 | hqs
    · rw [map_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hq1; exact hQ₀_le hq1
    · rw [Finset.mem_singleton] at hqs
      have hsq_mem : s⁻¹ * q ∈ Q₀ := by
        rw [← QuotientGroup.ker_mk' Q₀, MonoidHom.mem_ker, map_mul, map_inv, hqs, inv_mul_cancel]
      exact (mul_inv_cancel_left s q) ▸ Subgroup.mul_mem _ hs_mem (hQ₀_le hsq_mem)
  exact ⟨(TauCeti.dihedralGroupMulEquiv hs_sq ht_sq hs1 ht1 hst_order hgen).symm⟩

/-- **Hopf--Stallings--Wall classification of two-ended groups**: any group $\Gamma$ with
`Group.groupEndCount Γ = 2` contains a finite normal subgroup $\Delta \trianglelefteq \Gamma$
such that $\Gamma / \Delta$ is isomorphic either to `Multiplicative ℤ` or to the infinite dihedral
group `DihedralGroup 0`. -/
theorem exists_finite_normal_quotient_int_or_dihedral_of_groupEndCount_eq_two
    {Γ : Type*} [Group Γ] (h : groupEndCount Γ = 2) :
    ∃ (Δ : Subgroup Γ) (_ : Δ.Normal), Finite Δ ∧
      (Nonempty (Γ ⧸ Δ ≃* Multiplicative ℤ) ∨ Nonempty (Γ ⧸ Δ ≃* DihedralGroup 0)) := by
  classical
  have hfg : Group.FG Γ := by_contra fun hnot ↦ by
    rw [groupEndCount_eq_zero_of_not_fg hnot] at h; exact absurd h (by decide)
  have hinf : Infinite Γ := not_finite_iff_infinite.mp fun hfin ↦ by
    rw [groupEndCount_eq_zero_iff_finite.mpr hfin] at h; exact absurd h (by decide)
  obtain ⟨S, hGen, hFinS⟩ := Group.fg_iff.mp hfg
  let G := SimpleGraph.rightCayley S
  have hLF : G.LocallyFinite := SimpleGraph.locallyFiniteRightCayley hFinS
  have hconn : G.Connected := SimpleGraph.connected_rightCayley_of_closure_eq_top hGen
  have hpre : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have hG2 : G.endCount = 2 := by rwa [← groupEndCount_eq_endCount_rightCayley hFinS hGen]
  obtain ⟨K, e₀, e₁, hKne, hKconn, he_ne, he_all, hC_ne, hcomp⟩ :=
    exists_connected_separating_finset hconn hG2
  let act : Γ →* Equiv.Perm G.GraphEnd := rightCayleyEndAction S
  let Γ₀ : Subgroup Γ := act.ker; have hΓ₀_norm : Γ₀.Normal := act.normal_ker
  have : Finite G.GraphEnd := Finite.of_equiv G.end G.graphEndEquivEnd.symm
    (h := by rw [SimpleGraph.finite_end_iff_endCount_lt_top, hG2]; decide)
  let : Fintype G.GraphEnd := Fintype.ofFinite G.GraphEnd
  have hft_card : Fintype.card G.GraphEnd = 2 := ENat.natCast_inj.mp (by
    rw [← ENat.card_eq_coe_fintype_card, ← SimpleGraph.endCount_eq_enatCard_graphEnd, hG2]; rfl)
  have : Finite (Γ ⧸ Γ₀) := (QuotientGroup.quotientKerEquivRange act).finite_iff.mpr inferInstance
  have hΓ₀_fi : Γ₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hΓ₀_idx : Γ₀.index = 1 ∨ Γ₀.index = 2 := by
    have hdvd : Γ₀.index ∣ 2 := by
      rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv,
        ← show Nat.card (Equiv.Perm G.GraphEnd) = 2 by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, hft_card]; decide]
      exact ⟨act.range.index, act.range.card_mul_index.symm⟩
    have := Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp hΓ₀_fi)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hΓ₀_inf : Infinite Γ₀ := not_finite_iff_infinite.mp fun hfin0 ↦
    not_finite_iff_infinite.mpr hinf
      ((Subgroup.finite_iff_finite_and_finiteIndex Γ₀).mpr ⟨hfin0, hΓ₀_fi⟩)
  let C₀ : Set Γ := (e₀.endComponent K.finite_toSet : Set Γ)
  let C₁ : Set Γ := (e₁.endComponent K.finite_toSet : Set Γ)
  have hact_fix : ∀ g ∈ Γ₀, ∀ e : G.GraphEnd, act g⁻¹ e = e := fun g hg e ↦ by
    rw [MonoidHom.mem_ker.mp (Γ₀.inv_mem hg)]; rfl
  have hsdiff_Γ₀ : ∀ g ∈ Γ₀, (((· * g) '' C₀) \ C₀).Finite ∧ (C₀ \ ((· * g) '' C₀)).Finite :=
    fun g hg ↦ sdiff_finite_of_endComponent hLF hpre he_ne he_all hC_ne hcomp
      (hact_fix g hg e₀) (hact_fix g hg e₁)
  have hsdiff_Γ₀_c1 : ∀ g ∈ Γ₀, (C₁ \ ((· * g) '' C₁)).Finite := fun g hg ↦
    (sdiff_finite_of_endComponent hLF hpre he_ne.symm (fun e ↦ (he_all e).symm)
      hC_ne.symm (fun C ↦ (hcomp C).symm) (hact_fix g hg e₁) (hact_fix g hg e₀)).2
  let φVal : Γ → ℤ := fun g ↦ setDiffIndex C₀ ((· * g) '' C₀)
  have hφVal_mul : ∀ g h : Γ, g ∈ Γ₀ → h ∈ Γ₀ → φVal (g * h) = φVal g + φVal h :=
    fun g h hg hh ↦ setDiffIndex_mul_cocycle C₀
      (hsdiff_Γ₀ g hg).1 (hsdiff_Γ₀ g hg).2 (hsdiff_Γ₀ h hh).1 (hsdiff_Γ₀ h hh).2
  let φ : Γ₀ →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (φVal g.1)
      map_one' := by
        change Multiplicative.ofAdd (setDiffIndex C₀ ((· * (1 : Γ)) '' C₀)) = 1
        simp [setDiffIndex]
      map_mul' := fun g h ↦ by
        simp only [Subgroup.coe_mul, ← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (hφVal_mul g.1 h.1 g.2 h.2) }
  have hφ_ker_iff : ∀ g : Γ₀, g ∈ φ.ker ↔ φVal g.1 = 0 := fun g ↦ by
    rw [MonoidHom.mem_ker]
    exact ⟨fun h ↦ Multiplicative.ofAdd.injective (by simpa [φ] using h),
      fun h ↦ Multiplicative.toAdd.injective (by simpa [φ] using h)⟩
  have hφ_ne_zero : ∀ g ∈ Γ₀, Disjoint (K : Set Γ) ((· * g) '' (K : Set Γ)) → φVal g ≠ 0 :=
    fun g hg hdisjK ↦ cocycle_ne_zero_of_disjoint hconn hKne hKconn hC_ne hcomp
      (hact_fix g hg e₀) (hact_fix g hg e₁)
      (hsdiff_Γ₀ g hg).1 (hsdiff_Γ₀ g hg).2 (hsdiff_Γ₀_c1 g hg) hdisjK
  have hker_fin : Finite φ.ker := by
    let B : Finset Γ := (K ×ˢ K).image fun p ↦ p.2⁻¹ * p.1
    refine Finite.of_injective (f := fun g : φ.ker ↦ (⟨(g : Γ), ?_⟩ : B))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : B → Γ) h)))
    rcases g with ⟨⟨g, hgΓ₀⟩, hgker⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, hk_eq⟩ := Set.not_disjoint_iff.mp fun hd ↦
      hφ_ne_zero g hgΓ₀ hd ((hφ_ker_iff ⟨g, hgΓ₀⟩).mp hgker)
    exact Finset.mem_image.mpr ⟨(k₁, k₂),
      Finset.mem_product.mpr ⟨Finset.mem_coe.mp hk₁, Finset.mem_coe.mp hk₂⟩,
      (eq_inv_mul_of_mul_eq hk_eq).symm⟩
  have hrange_ne_bot : φ.range ≠ ⊥ := fun hbot ↦ by
    have hker_top : φ.ker = ⊤ := MonoidHom.ker_eq_top_iff.mpr (by
      ext g; exact (Subgroup.eq_bot_iff_forall _).mp hbot (φ g) ⟨g, rfl⟩)
    have : Finite (⊤ : Subgroup Γ₀) := hker_top ▸ hker_fin
    exact not_finite_iff_infinite.mpr hΓ₀_inf (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)
  have : Nontrivial φ.range := (Subgroup.nontrivial_iff_ne_bot _).mpr hrange_ne_bot
  have : IsCyclic φ.range := inferInstance; have : Infinite φ.range := inferInstance
  let e_quot_Z : Γ₀ ⧸ φ.ker ≃* Multiplicative ℤ :=
    (QuotientGroup.quotientKerEquivRange φ).trans intCyclicMulEquiv.symm
  let Δ : Subgroup Γ := φ.ker.map Γ₀.subtype
  have hΔ_fin : Finite Δ := ((Set.toFinite (φ.ker : Set Γ₀)).image Γ₀.subtype).to_subtype
  have hΔ_char : ∀ x : Γ, x ∈ Δ ↔ ∃ hx : x ∈ Γ₀, IsOfFinOrder x := fun x ↦ ⟨by
    rintro ⟨y, hyker, rfl⟩
    exact ⟨y.2, Δ.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨y.1, ⟨y, hyker, rfl⟩⟩ : Δ))⟩,
    fun ⟨hxΓ₀, hxfin⟩ ↦ by
      obtain ⟨n, hn_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hxfin
      have hadd : (n : ℤ) * φVal x = 0 := by
        simpa [φ, nsmul_eq_mul] using congrArg Multiplicative.toAdd (by
          rw [← map_pow, (Subtype.ext hpow : (⟨x, hxΓ₀⟩ : Γ₀) ^ n = 1), map_one] :
            φ ⟨x, hxΓ₀⟩ ^ n = 1)
      exact ⟨⟨x, hxΓ₀⟩, (hφ_ker_iff ⟨x, hxΓ₀⟩).mpr
        ((mul_eq_zero.mp hadd).resolve_left (by exact_mod_cast hn_pos.ne')), rfl⟩⟩
  have hΔ_norm : Δ.Normal := ⟨fun x hx g ↦ by
    obtain ⟨hxΓ₀, hxfin⟩ := (hΔ_char x).mp hx
    exact (hΔ_char _).mpr
      ⟨hΓ₀_norm.conj_mem x hxΓ₀ g, (MulAut.conj g).toMonoidHom.isOfFinOrder hxfin⟩⟩
  let Q := Γ ⧸ Δ; let π : Γ →* Q := QuotientGroup.mk' Δ; let Q₀ : Subgroup Q := Γ₀.map π
  have hQ₀_norm : Q₀.Normal := Subgroup.Normal.map hΓ₀_norm π (QuotientGroup.mk'_surjective Δ)
  have hcomap_Q₀ : Q₀.comap π = Γ₀ := Subgroup.comap_map_eq_self
    (by rw [QuotientGroup.ker_mk']; exact fun x hx ↦ ((hΔ_char x).mp hx).1)
  have hQ₀_idx : Q₀.index = Γ₀.index :=
    hcomap_Q₀ ▸ (Subgroup.index_comap_of_surjective Q₀ (QuotientGroup.mk'_surjective Δ)).symm
  let ψ : Γ₀ →* Q := π.comp Γ₀.subtype
  have hψ_range : ψ.range = Q₀ := by ext q; simp [MonoidHom.mem_range, ψ, Q₀, Subgroup.mem_map]
  have hψ_ker : ψ.ker = φ.ker := by
    ext x; rw [MonoidHom.mem_ker]; change π x.1 = 1 ↔ x ∈ φ.ker
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact ⟨fun ⟨y, hyker, hyx⟩ ↦ (Subtype.ext hyx) ▸ hyker, fun hxker ↦ ⟨x, hxker, rfl⟩⟩
  have : ψ.ker.Normal := MonoidHom.normal_ker ψ
  let e_Q₀_Z : Q₀ ≃* Multiplicative ℤ :=
    ((QuotientGroup.quotientKerEquivRange ψ).trans (MulEquiv.subgroupCongr hψ_range)).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hψ_ker).trans e_quot_Z)
  refine ⟨Δ, hΔ_norm, hΔ_fin, ?_⟩
  rcases hΓ₀_idx with h1 | h2
  · exact Or.inl ⟨(Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr (Subgroup.index_eq_one.mp (hQ₀_idx.trans h1)).symm)).trans e_Q₀_Z⟩
  · right
    let r₀ : Q₀ := e_Q₀_Z.symm (Multiplicative.ofAdd 1); let r : Q := (r₀ : Q)
    have hr_order : orderOf r = 0 := orderOf_gen_int e_Q₀_Z
    obtain ⟨rLift, hrLift⟩ : r ∈ ψ.range := hψ_range.symm ▸ r₀.2
    have hΓ₀_ne_top : Γ₀ ≠ ⊤ := fun htop ↦ by
      rw [htop, Subgroup.index_top] at h2; exact absurd h2 (by decide)
    obtain ⟨sLift, hsLift⟩ := not_forall.mp fun hfa ↦ hΓ₀_ne_top (eq_top_iff.mpr fun x _ ↦ hfa x)
    let s : Q := π sLift
    have hs_notQ₀ : s ∉ Q₀ := fun hsQ₀ ↦ hsLift (hcomap_Q₀ ▸ hsQ₀)
    have hact_s : act sLift⁻¹ ≠ 1 := fun h1 ↦
      hsLift (Γ₀.inv_mem_iff.mp (MonoidHom.mem_ker.mpr h1))
    have hact_s0 : act sLift⁻¹ e₀ = e₁ := (he_all _).resolve_left fun h0 ↦
      have hfix1 : act sLift⁻¹ e₁ = e₁ := (he_all _).resolve_left fun h10 ↦
        he_ne ((act sLift⁻¹).injective (h0.trans h10.symm))
      hact_s (by ext ω; rcases he_all ω with rfl | rfl <;> assumption)
    have hact_s1 : act sLift⁻¹ e₁ = e₀ := (he_all _).resolve_right fun h1 ↦
      he_ne ((act sLift⁻¹).injective (hact_s0.trans h1.symm))
    have hsdiff_sLift := sdiff_finite_of_endComponent hLF hpre he_ne.symm
      (fun e ↦ (he_all e).symm) hC_ne.symm (fun C ↦ (hcomp C).symm) hact_s0 hact_s1
    have hC0_compl_eq : C₀ᶜ = (K : Set Γ) ∪ C₁ := by
      ext x; refine ⟨fun hx0 ↦ Classical.byContradiction fun hx ↦ ?_, ?_⟩
      · simp only [Set.mem_union, not_or] at hx
        rcases hcomp (G.componentComplMk hx.1) with hc | hc
        · exact hx0 (SetLike.mem_coe.mpr (hc ▸ G.componentComplMk_mem hx.1))
        · exact hx.2 (SetLike.mem_coe.mpr (hc ▸ G.componentComplMk_mem hx.1))
      · rintro (hxK | hx1) hx0
        · exact (e₀.endComponent K.finite_toSet).notMem_of_mem hx0 hxK
        · exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hC_ne) hx0 hx1
    have hC0s_compl : (((· * sLift) '' C₀) \ C₀ᶜ).Finite ∧ (C₀ᶜ \ ((· * sLift) '' C₀)).Finite :=
      ⟨hsdiff_sLift.1.subset fun x ⟨hx0s, hxnotc⟩ ↦
        ⟨hx0s, fun hx1 ↦ hxnotc (hC0_compl_eq ▸ Or.inr hx1)⟩,
      (K.finite_toSet.union hsdiff_sLift.2).subset fun x ⟨hxc, hxnot⟩ ↦
        (hC0_compl_eq ▸ hxc).elim Or.inl fun hx1 ↦ Or.inr ⟨hx1, hxnot⟩⟩
    have hφ_conj : φVal (sLift * rLift.1 * sLift⁻¹) = -φVal rLift.1 :=
      setDiffIndex_conj_neg C₀ hC0s_compl.1 hC0s_compl.2
        (hsdiff_Γ₀ rLift.1 rLift.2).1 (hsdiff_Γ₀ rLift.1 rLift.2).2
    have hsrs : s * r * s⁻¹ = r⁻¹ := by
      obtain ⟨k, hk⟩ := mem_iff_zpow_gen_int e_Q₀_Z (hQ₀_norm.conj_mem r r₀.2 s)
      obtain ⟨l, hl⟩ := mem_iff_zpow_gen_int e_Q₀_Z (by simpa using hQ₀_norm.conj_mem r r₀.2 s⁻¹)
      have hkl : r ^ (k * l) = r := by
        calc r ^ (k * l) = (r ^ k) ^ l := by rw [zpow_mul]
          _ = (s * r * s⁻¹) ^ l := by rw [← hk]
          _ = s * (r ^ l) * s⁻¹ := by rw [← conj_zpow]
          _ = r := by rw [← hl]; group
      have hkl1 := zpow_eq_one_iff_zero_of_orderOf_zero hr_order
        (by rw [zpow_sub, hkl, zpow_one, mul_inv_cancel] : r ^ (k * l - 1) = 1)
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by omega : k * l = 1) with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exfalso
        let c : Γ := sLift * rLift.1 * sLift⁻¹
        have hcr_Δ : c * rLift.1⁻¹ ∈ Δ := by
          rw [← QuotientGroup.ker_mk' Δ, MonoidHom.mem_ker]; change π c * (π rLift.1)⁻¹ = 1
          have hπc : π c = s * r * s⁻¹ := by
            simp only [c, map_mul, map_inv]; change s * ψ rLift * s⁻¹ = _; rw [hrLift]
          rw [hπc, show π rLift.1 = r from hrLift, (by simpa using hk : s * r * s⁻¹ = r),
            mul_inv_cancel]
        have hφ_prod : φVal (c * rLift.1⁻¹) = 0 := by
          obtain ⟨y, hyker, hy_eq⟩ := hcr_Δ; exact hy_eq ▸ (hφ_ker_iff y).mp hyker
        have hφ_inv : φVal rLift.1⁻¹ = -φVal rLift.1 := by
          simpa [φ] using congrArg Multiplicative.toAdd (map_inv φ rLift)
        have hadd := hφVal_mul c rLift.1⁻¹ (hΓ₀_norm.conj_mem rLift.1 rLift.2 sLift)
          (Γ₀.inv_mem rLift.2)
        rw [hφ_prod, hφ_inv, hφ_conj] at hadd
        have hφr_ne : φVal rLift.1 ≠ 0 := fun h0 ↦ by
          have hr1 : r = 1 := hrLift ▸ MonoidHom.mem_ker.mp (hψ_ker ▸ (hφ_ker_iff rLift).mpr h0)
          have hord := hr_order; rw [hr1, orderOf_one] at hord; exact zero_ne_one hord.symm
        omega
      · simpa using hk
    exact dihedral_of_index_two_normal_int Q₀ (hQ₀_idx.trans h2) e_Q₀_Z hs_notQ₀ hsrs

/-- Every two-ended group (`Group.groupEndCount Γ = 2`) is virtually cyclic. -/
theorem isVirtuallyCyclic_of_groupEndCount_eq_two {Γ : Type*} [Group Γ]
    (h : groupEndCount Γ = 2) : IsVirtuallyCyclic Γ := by
  obtain ⟨Δ, hΔ_norm, _, hq⟩ :=
    exists_finite_normal_quotient_int_or_dihedral_of_groupEndCount_eq_two h
  have : Δ.Normal := hΔ_norm; let π := QuotientGroup.mk' Δ
  have hcyc_sub : ∃ (C₀ : Subgroup (Γ ⧸ Δ)) (c₀ : Γ ⧸ Δ),
      C₀.FiniteIndex ∧ c₀ ∈ C₀ ∧ ∀ x ∈ C₀, x ∈ Subgroup.zpowers c₀ := by
    rcases hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · refine ⟨⊤, e.symm (Multiplicative.ofAdd 1), inferInstance, Subgroup.mem_top _, fun x _ ↦ ?_⟩
      refine ⟨Multiplicative.toAdd (e x), e.injective ?_⟩
      rw [map_zpow, MulEquiv.apply_symm_apply]; apply Multiplicative.toAdd.injective; simp
    · refine ⟨(TauCeti.dihedralRotations 0).comap e.toMonoidHom, e.symm (DihedralGroup.r 1),
        inferInstance, ?_, fun x hx ↦ ?_⟩
      · change e (e.symm (DihedralGroup.r 1)) ∈ TauCeti.dihedralRotations 0
        rw [MulEquiv.apply_symm_apply]; exact TauCeti.r_mem_dihedralRotations 1
      · obtain ⟨i, hi⟩ := TauCeti.mem_dihedralRotations_iff.mp hx
        refine ⟨(ZMod.cast i : ℤ), e.injective ?_⟩
        rw [map_zpow, MulEquiv.apply_symm_apply, show e x = DihedralGroup.r i from hi,
          DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast]
  obtain ⟨C₀, c₀, _, hc₀_mem, hc₀_gen⟩ := hcyc_sub
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk'_surjective Δ c₀
  let H : Subgroup Γ := Subgroup.zpowers γ; let K : Subgroup Γ := C₀.comap π
  have hHK : H ≤ K := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change π (γ ^ k) ∈ C₀; rw [map_zpow, hγ]; exact Subgroup.zpow_mem C₀ hc₀_mem k
  have hΔ_le_K : Δ ≤ K := fun d hd ↦ by
    change π d ∈ C₀
    rw [MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hd)]; exact C₀.one_mem
  let f : Δ → K ⧸ H.subgroupOf K := fun d ↦ QuotientGroup.mk ⟨d.1, hΔ_le_K d.2⟩
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨x, hxK⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hc₀_gen (π x) hxK)
    let d : Γ := x * (γ ^ k)⁻¹
    have hdΔ : d ∈ Δ := by
      rw [← QuotientGroup.ker_mk' Δ, MonoidHom.mem_ker]; change π (x * (γ ^ k)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, hγ, ← hk, mul_inv_cancel]
    refine ⟨⟨d, hdΔ⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf]; change (d⁻¹ * x) ∈ H
    exact (by dsimp only [d]; group : d⁻¹ * x = γ ^ k) ▸ Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  have : Finite (K ⧸ H.subgroupOf K) := Finite.of_surjective f hf_surj
  have hrel_fi : (H.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨H, inferInstance, by
    rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index hHK]
    exact mul_ne_zero hrel_fi.index_ne_zero (inferInstance : K.FiniteIndex).index_ne_zero⟩

/-! ### 3. Concrete Positive and Negative Witnesses -/

/-- Positive non-vacuity witness: `Multiplicative ℤ` has two ends and satisfies the
classification theorem. -/
theorem exists_finite_normal_quotient_int :
    ∃ (Δ : Subgroup (Multiplicative ℤ)) (_ : Δ.Normal), Finite Δ ∧
      (Nonempty ((Multiplicative ℤ) ⧸ Δ ≃* Multiplicative ℤ) ∨
        Nonempty ((Multiplicative ℤ) ⧸ Δ ≃* DihedralGroup 0)) :=
  exists_finite_normal_quotient_int_or_dihedral_of_groupEndCount_eq_two groupEndCount_int

/-- Positive non-vacuity witness: `DihedralGroup 0` has two ends and satisfies the
classification theorem. -/
theorem exists_finite_normal_quotient_dihedralGroup_zero :
    ∃ (Δ : Subgroup (DihedralGroup 0)) (_ : Δ.Normal), Finite Δ ∧
      (Nonempty ((DihedralGroup 0) ⧸ Δ ≃* Multiplicative ℤ) ∨
        Nonempty ((DihedralGroup 0) ⧸ Δ ≃* DihedralGroup 0)) :=
  exists_finite_normal_quotient_int_or_dihedral_of_groupEndCount_eq_two
    groupEndCount_dihedralGroup_zero

/-- The infinite dihedral group `DihedralGroup 0` is virtually cyclic. -/
theorem isVirtuallyCyclic_dihedralGroup_zero : IsVirtuallyCyclic (DihedralGroup 0) :=
  isVirtuallyCyclic_of_groupEndCount_eq_two groupEndCount_dihedralGroup_zero

/-- Negative two-endedness witness: `Multiplicative (ZMod 2)` is finite ($0$-ended). -/
theorem groupEndCount_zmod2_ne_two : groupEndCount (Multiplicative (ZMod 2)) ≠ 2 := by
  rw [groupEndCount_zmod2]; decide

/-- Negative two-endedness witness: `Multiplicative (ℤ × ℤ)` is $1$-ended. -/
theorem groupEndCount_intProd_ne_two : groupEndCount (Multiplicative (ℤ × ℤ)) ≠ 2 := by
  rw [groupEndCount_intProd]; decide

private lemma exists_pos_pow_mem_of_finite_quot {G : Type*} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] (x : G) : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ H := by
  obtain ⟨i, j, hij, hij_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ QuotientGroup.mk (s := H) (x ^ n))
  wlog huv : i < j generalizing i j
  · exact this j i hij.symm hij_eq.symm (lt_of_le_of_ne (not_lt.mp huv) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt huv, ?_⟩
  have hsub : (x ^ i)⁻¹ * x ^ j = x ^ (j - i) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]; congr 1; omega
  exact hsub ▸ QuotientGroup.eq.mp hij_eq

/-- Negative virtual-cyclicity witness: `Multiplicative (ℤ × ℤ)` is not virtually cyclic. -/
theorem not_isVirtuallyCyclic_intProd : ¬ IsVirtuallyCyclic (Multiplicative (ℤ × ℤ)) := by
  rintro ⟨H, hHcyc, _⟩
  let a : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))
  let b : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))
  have : Finite ((Multiplicative (ℤ × ℤ)) ⧸ H) := inferInstance
  obtain ⟨m, _, hmH⟩ := exists_pos_pow_mem_of_finite_quot H a
  obtain ⟨r, _, hrH⟩ := exists_pos_pow_mem_of_finite_quot H b
  obtain ⟨z, hz⟩ := hHcyc.exists_generator
  obtain ⟨p, hp⟩ := hz ⟨a ^ m, hmH⟩; obtain ⟨q, hq⟩ := hz ⟨b ^ r, hrH⟩
  have hpc := congrArg (fun x : H ↦ Multiplicative.toAdd x.1) hp
  have hqc := congrArg (fun x : H ↦ Multiplicative.toAdd x.1) hq
  simp only [Subgroup.coe_zpow, toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul,
    Prod.smul_mk, mul_one, mul_zero, a, b] at hpc hqc
  have hpu : p * (Multiplicative.toAdd z.1).1 = (m : ℤ) := congrArg Prod.fst hpc
  have hpv : p * (Multiplicative.toAdd z.1).2 = 0 := congrArg Prod.snd hpc
  have hqv : q * (Multiplicative.toAdd z.1).2 = (r : ℤ) := congrArg Prod.snd hqc
  have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, zero_mul] at hpu; omega
  rw [(mul_eq_zero.mp hpv).resolve_left hp_ne, mul_zero] at hqv; omega

end Group
