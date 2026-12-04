module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidCancel

/-!
# Type $A_2$ Yang–Baxter Transformation: Case 4 / Case 6 Surviving Bijection

Constructs the cross-path invariant-preserving bijection `ybCase46Equiv` on surviving Case 4 and
Case 6 walks (`4.3↔6.3`, `4.4↔6.4`, `4.7↔6.7`, `4.8↔4.8`, `6.8↔6.9`, `6.9↔6.8`, `6.10↔6.10`) and
proves equality of filtered `walkTerm` sums for Cases 4 and 6 of the type $A_2$ Yang–Baxter
transformation.

## Main declarations

* Cross-path invariant-preserving bijection: `ybCase46Equiv`, `ybCase46Equiv_sameInv`
* Combined Case 4 / Case 6 predicate & filtered `walkTerm` sum equality: `IsYBCase4Or6`,
  `sum_walkTerm_ybCase4_or_threeStep_eq`
* Non-vacuity witnesses on simple rank-2 pairs (`⟨α, β^∨⟩ = -1`):
  `exists_ybCase46Surviving_of_simple`, `exists_ybCase46Cancel_of_simple`
-/

public section

namespace RootPairing.SemiInfiniteFlag

open PaperLib.SemiInfiniteFlag
open PaperLib.RootPairing.SemiInfiniteFlag
open RootPairing.weylGroup (ofIdx)
open TauCeti

/-! ### Cross-path surviving bijection (`4.3↔6.3`, `4.4↔6.4`, `4.7↔6.7`, `4.8↔4.8`,
`6.8↔6.9`, `6.10↔6.10`) -/

section CrossPathSurviving

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma perm_apply_inv_eq {u : P.weylGroup} {r : ι} :
    P.weylGroupToPerm u (P.weylGroupToPerm u⁻¹ r) = r := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq]

private noncomputable def sub43To63Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase43 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBSubcase63 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  obtain ⟨hact, hc, hα, hmid⟩ := (isYBSubcase43_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  rw [g0] at hc hα; rw [g2] at hc
  obtain ⟨hq0, hb1, hb2, hlt⟩ := (qbg_qbbq_iff P b hcomm hab _).mpr
    ⟨hsupp, hc, by rwa [perm_apply_inv_eq], hq.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨_, _, _, hw3', eq0, _, _, eb1, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3
  rw [hu] at hw3' eq0 eb1 eb2
  have hcomm_ac := (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab).symm
  exact ⟨d', (isYBSubcase63_iff P b pre.length (by simp) d').mpr
    ⟨h3, eq0.mpr hq0, eb1.mpr hb1, eb2.mpr hb2, by rw [hu, hw3', hcomm_ac]; exact hlt⟩, hout⟩

private noncomputable def sub63To43Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w)
    (h : IsYBSubcase63 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase43 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2, hlt⟩ := (isYBSubcase63_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  obtain ⟨_, _, hw3, hw3', eq0, _, _, eb1, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  have hcomm_ac := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab
  rw [hw3', ← hcomm_ac] at hlt
  obtain ⟨hsupp, hc', hα, hqmid⟩ :=
    (qbg_qbbq_iff P b hcomm hab _).mp ⟨eq0.mp hd0, eb1.mp hd1, eb2.mp hd2, hlt⟩
  rw [perm_apply_inv_eq] at hα
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [β, P.reflectionPerm α β, α]
      [α, P.reflectionPerm α β, β] suf rfl ht hout) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [β, P.reflectionPerm α β, α]
      [α, P.reflectionPerm α β, β] suf rfl ht hout) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨_, _, _, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hq
  exact ⟨d', (isYBSubcase43_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0, g2]; exact hc', by rw [hu, g0]; exact hα, hq.mpr hqmid⟩, hout⟩

private noncomputable def sub44To64Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase44 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBSubcase64 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  obtain ⟨hact, hc, _, hβ, hmid⟩ := (isYBSubcase44_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  rw [g0, g2] at hc hβ
  obtain ⟨hb0, hb1, hq2, hlt⟩ := (qbg_bbqq_iff P b hcomm hab _).mpr
    ⟨hsupp, hc, by rwa [perm_apply_inv_eq], hq.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨_, _, _, hw3', _, eb0, _, eb1, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3
  rw [hu] at hw3' eb0 eb1 eq2
  have hcomm_ac := (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab).symm
  exact ⟨d', (isYBSubcase64_iff P b pre.length (by simp) d').mpr
    ⟨h3, eb0.mpr hb0, eb1.mpr hb1, eq2.mpr hq2, by rw [hu, hw3', hcomm_ac]; exact hlt⟩, hout⟩

private noncomputable def sub64To44Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w)
    (h : IsYBSubcase64 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase44 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2, hlt⟩ := (isYBSubcase64_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  obtain ⟨_, _, hw3, hw3', _, eb0, _, eb1, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  have hcomm_ac := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab
  rw [hw3', ← hcomm_ac] at hlt
  have hbbqq : IsBruhatEdge P b (d.1.1 ⟨pre.length, by simp⟩) _ ∧ _ ∧ _ ∧ _ :=
    ⟨eb0.mp hd0, eb1.mp hd1, eq2.mp hd2, hlt⟩
  obtain ⟨hsupp, hc', hβ, hqmid⟩ := (qbg_bbqq_iff P b hcomm hab _).mp hbbqq
  obtain ⟨_, _, hα, _, _⟩ := qbg_bbqq_signs P b hcomm hab hbbqq
  rw [perm_apply_inv_eq] at hα hβ
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [β, P.reflectionPerm α β, α]
      [α, P.reflectionPerm α β, β] suf rfl ht hout) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [β, P.reflectionPerm α β, α]
      [α, P.reflectionPerm α β, β] suf rfl ht hout) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨_, _, _, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hq
  exact ⟨d', (isYBSubcase44_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0, g2]; exact hc', by rw [hu, g0]; exact hα,
      by rw [hu, g0, g2]; exact hβ, hq.mpr hqmid⟩, hout⟩

private noncomputable def sub47To67Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase47 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBSubcase67 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  obtain ⟨hact, hα, hβ, hmid⟩ := (isYBSubcase47_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, _, hbr⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  rw [g0] at hα hβ; rw [g2] at hβ
  obtain ⟨hb0, hq1, hb2, hgt⟩ := (qbg_bqbb_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], by rwa [perm_apply_inv_eq], hbr.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨_, _, _, hw3', _, eb0, eq1, _, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3
  rw [hu] at hw3' eb0 eq1 eb2
  have hcomm_ac := (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab).symm
  exact ⟨d', (isYBSubcase67_iff P b pre.length (by simp) d').mpr
    ⟨h3, eb0.mpr hb0, eq1.mpr hq1, eb2.mpr hb2, by rw [hu, hw3', hcomm_ac]; exact hgt⟩, hout⟩

private noncomputable def sub67To47Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w)
    (h : IsYBSubcase67 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase47 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2, hgt⟩ := (isYBSubcase67_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  obtain ⟨_, _, hw3, hw3', _, eb0, eq1, _, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  have hcomm_ac := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab
  rw [hw3', ← hcomm_ac] at hgt
  obtain ⟨hsupp, hα, hβ, hbmid⟩ :=
    (qbg_bqbb_iff P b hcomm hab _).mp ⟨eb0.mp hd0, eq1.mp hd1, eb2.mp hd2, hgt⟩
  rw [perm_apply_inv_eq] at hα hβ
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [β, P.reflectionPerm α β, α]
      [α, P.reflectionPerm α β, β] suf rfl ht hout) d hw3
    (qbgEdge_of_bruhat P b (by rw [hc]; exact hbmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [β, P.reflectionPerm α β, α]
      [α, P.reflectionPerm α β, β] suf rfl ht hout) d hw3
    (qbgEdge_of_bruhat P b (by rw [hc]; exact hbmid)) hsupp
  obtain ⟨_, _, _, _, hbr⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hbr
  exact ⟨d', (isYBSubcase47_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0]; exact hα, by rw [hu, g0, g2]; exact hβ, hbr.mpr hbmid⟩, hout⟩

private noncomputable def sub68To69Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase68 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBSubcase69 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  obtain ⟨h3, hd0, hd1, hd2⟩ := (isYBSubcase68_iff P b pre.length (by simp) d).mp h
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  obtain ⟨_, _, hw3, _, _, eb0, eq1, _, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  have hab : P.pairingIn ℤ (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β) = -1 := by
    rw [pairingIn_weylGroupToPerm, hαβ]
  obtain ⟨hp0, hp1, hp2⟩ :=
    (qbg_bqq_iff P b hcomm hab _).mp ⟨eb0.mp hd0, eq1.mp hd1, eq2.mp hd2⟩
  let d' := mkThreeStepWalk P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d hw3
    (qbgEdge_of_quantum P b hp0) (qbgEdge_of_quantum P b hp1) (qbgEdge_of_bruhat P b hp2)
  obtain ⟨h3', hu, hout⟩ := mkThreeStepWalk_props P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d hw3
    (qbgEdge_of_quantum P b hp0) (qbgEdge_of_quantum P b hp1) (qbgEdge_of_bruhat P b hp2)
  obtain ⟨_, _, _, _, eq0', _, eq1', _, _, eb2'⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3'
  rw [hu] at eq0' eq1' eb2'
  exact ⟨d', (isYBSubcase69_iff P b pre.length (by simp) d').mpr
    ⟨h3', eq0'.mpr hp0, eq1'.mpr hp1, eb2'.mpr hp2⟩, hout⟩

private noncomputable def sub69To68Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase69 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBSubcase68 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  obtain ⟨h3, hd0, hd1, hd2⟩ := (isYBSubcase69_iff P b pre.length (by simp) d).mp h
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  obtain ⟨_, _, hw3, _, eq0, _, eq1, _, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  have hba : P.pairingIn ℤ (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β)
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) = -1 := by
    rw [pairingIn_weylGroupToPerm, hβα]
  obtain ⟨hp0, hp1, hp2⟩ :=
    (qbg_bqq_iff P b hcomm hba _).mpr ⟨eq0.mp hd0, eq1.mp hd1, eb2.mp hd2⟩
  let d' := mkThreeStepWalk P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d hw3
    (qbgEdge_of_bruhat P b hp0) (qbgEdge_of_quantum P b hp1) (qbgEdge_of_quantum P b hp2)
  obtain ⟨h3', hu, hout⟩ := mkThreeStepWalk_props P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d hw3
    (qbgEdge_of_bruhat P b hp0) (qbgEdge_of_quantum P b hp1) (qbgEdge_of_quantum P b hp2)
  obtain ⟨_, _, _, _, _, eb0', eq1', _, eq2', _⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3'
  rw [hu] at eb0' eq1' eq2'
  exact ⟨d', (isYBSubcase68_iff P b pre.length (by simp) d').mpr
    ⟨h3', eb0'.mpr hp0, eq1'.mpr hp1, eq2'.mpr hp2⟩, hout⟩

private noncomputable def sub610Cross (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase610 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBSubcase610 P b pre.length (by simp) d' ∧
        YBOutsideAgree P b pre.length (by simp) d d' } := by
  obtain ⟨h3, hd0, hd1, hd2⟩ := (isYBSubcase610_iff P b pre.length (by simp) d).mp h
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  obtain ⟨_, _, hw3, _, _, eb0, _, eb1, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  have hab : P.pairingIn ℤ (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β) = -1 := by
    rw [pairingIn_weylGroupToPerm, hαβ]
  obtain ⟨hp0, hp1, hp2⟩ :=
    (qbg_bbb_iff P b hcomm hab _).mp ⟨eb0.mp hd0, eb1.mp hd1, eb2.mp hd2⟩
  let d' := mkThreeStepWalk P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d hw3
    (qbgEdge_of_bruhat P b hp0) (qbgEdge_of_bruhat P b hp1) (qbgEdge_of_bruhat P b hp2)
  obtain ⟨h3', hu, hout⟩ := mkThreeStepWalk_props P b hcomm hβα hγ' (by simp)
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout) d hw3
    (qbgEdge_of_bruhat P b hp0) (qbgEdge_of_bruhat P b hp1) (qbgEdge_of_bruhat P b hp2)
  obtain ⟨_, _, _, _, _, eb0', _, eb1', _, eb2'⟩ := isYBThreeStep_edges_iff P b hcomm hβα hγ' h3'
  rw [hu] at eb0' eb1' eb2'
  exact ⟨d', (isYBSubcase610_iff P b pre.length (by simp) d').mpr
    ⟨h3', eb0'.mpr hp0, eb1'.mpr hp1, eb2'.mpr hp2⟩, hout⟩

/-- Generic cross-path map on surviving Case 4 / Case 6 walks from `pre ++ [α, γ, β] ++ suf` to
`pre ++ [β, γ, α] ++ suf`. -/
private noncomputable def ybCase46SurvivingMap
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d }) :
    { d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d } := by
  classical
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  exact
    if h : IsYBSubcase43 P b pre.length (by simp) d.1 then
      let r := sub43To63Cross P b hcomm hαβ hγ d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase44 P b pre.length (by simp) d.1 then
      let r := sub44To64Cross P b hcomm hαβ hγ d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase47 P b pre.length (by simp) d.1 then
      let r := sub47To67Cross P b hcomm hαβ hγ d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase48 P b pre.length (by simp) d.1 then
      ⟨mkCase4InactiveWalk P b d.1 h, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl (mkCase4InactiveWalk_props P b d.1 h).1⟩
    else if h : IsYBSubcase63 P b pre.length (by simp) d.1 then
      let r := sub63To43Cross P b hcomm hβα hγ' d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase64 P b pre.length (by simp) d.1 then
      let r := sub64To44Cross P b hcomm hβα hγ' d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase67 P b pre.length (by simp) d.1 then
      let r := sub67To47Cross P b hcomm hβα hγ' d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase68 P b pre.length (by simp) d.1 then
      let r := sub68To69Cross P b hcomm hαβ hγ d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl r.2.1⟩
    else if h : IsYBSubcase69 P b pre.length (by simp) d.1 then
      let r := sub69To68Cross P b hcomm hαβ hγ d.1 h
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else
      let h610 : IsYBSubcase610 P b pre.length (by simp) d.1 := by
        rcases (isYBCase46Surviving_iff P b pre.length (by simp) d.1).mp d.2 with
          h | h | h | h | h | h | h | h | h | h <;> first | contradiction | exact h
      let r := sub610Cross P b hcomm hαβ hγ d.1 h610
      ⟨r.1, (isYBCase46Surviving_iff ..).mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr r.2.1⟩

private lemma ybCase46SurvivingMap_eval
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d }) :
    have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
    have hγ' : γ = P.reflectionPerm β α :=
      hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
    (∀ h : IsYBSubcase43 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub43To63Cross P b hcomm hαβ hγ d.1 h).1) ∧
    (∀ h : IsYBSubcase44 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub44To64Cross P b hcomm hαβ hγ d.1 h).1) ∧
    (∀ h : IsYBSubcase47 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub47To67Cross P b hcomm hαβ hγ d.1 h).1) ∧
    (∀ h : IsYBSubcase48 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        mkCase4InactiveWalk P b d.1 h) ∧
    (∀ h : IsYBSubcase63 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub63To43Cross P b hcomm hβα hγ' d.1 h).1) ∧
    (∀ h : IsYBSubcase64 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub64To44Cross P b hcomm hβα hγ' d.1 h).1) ∧
    (∀ h : IsYBSubcase67 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub67To47Cross P b hcomm hβα hγ' d.1 h).1) ∧
    (∀ h : IsYBSubcase68 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub68To69Cross P b hcomm hαβ hγ d.1 h).1) ∧
    (∀ h : IsYBSubcase69 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub69To68Cross P b hcomm hαβ hγ d.1 h).1) ∧
    (∀ h : IsYBSubcase610 P b pre.length (by simp) d.1,
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 =
        (sub610Cross P b hcomm hαβ hγ d.1 h).1) := by
  have hd4 := isYBSubcase4_pairwise_disjoint P b hcomm hαβ hγ d.1
  have hu6 := isYBSubcase6_unique P b pre.length (by simp) d.1
  have h46 : IsWindowMiddleMove P b pre.length (by simp) d.1 →
      IsWindowAllMove P b pre.length (by simp) d.1 → False :=
    not_isYBCase4_and_isYBThreeStep P b (by simp)
  have a43 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase43_iff P b pre.length (by simp) d.1).mp h).1).1
  have a44 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase44_iff P b pre.length (by simp) d.1).mp h).1).1
  have a47 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase47_iff P b pre.length (by simp) d.1).mp h).1).1
  have a48 := fun h ↦ ((isYBSubcase48_iff P b pre.length (by simp) d.1).mp h).1
  have t63 := fun h ↦ ((isYBSubcase63_iff P b pre.length (by simp) d.1).mp h).1
  have t64 := fun h ↦ ((isYBSubcase64_iff P b pre.length (by simp) d.1).mp h).1
  have t67 := fun h ↦ ((isYBSubcase67_iff P b pre.length (by simp) d.1).mp h).1
  have t68 := fun h ↦ ((isYBSubcase68_iff P b pre.length (by simp) d.1).mp h).1
  have t69 := fun h ↦ ((isYBSubcase69_iff P b pre.length (by simp) d.1).mp h).1
  have t610 := fun h ↦ ((isYBSubcase610_iff P b pre.length (by simp) d.1).mp h).1
  have n4 : IsWindowAllMove P b pre.length (by simp) d.1 →
      ¬ IsYBSubcase43 P b pre.length (by simp) d.1 ∧
      ¬ IsYBSubcase44 P b pre.length (by simp) d.1 ∧
      ¬ IsYBSubcase47 P b pre.length (by simp) d.1 ∧
      ¬ IsYBSubcase48 P b pre.length (by simp) d.1 := fun h3 ↦
    ⟨fun h ↦ h46 (a43 h) h3, fun h ↦ h46 (a44 h) h3,
     fun h ↦ h46 (a47 h) h3, fun h ↦ h46 (a48 h) h3⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> unfold ybCase46SurvivingMap
  · rw [dite_eq_left h]
  · rw [dite_eq_right (fun h3 ↦ hd4.2.2.2.2.2.1 ⟨h3, h⟩), dite_eq_left h]
  · rw [dite_eq_right (fun h3 ↦ hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inr <| Or.inl h3)
        (Or.inr <| Or.inr h)),
      dite_eq_right (fun h4 ↦ hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inr <| Or.inr h4)
        (Or.inr <| Or.inr h)),
      dite_eq_left h]
  · rw [dite_eq_right (fun h3 ↦ hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase43_iff ..).mp h3).1 h),
      dite_eq_right (fun h4 ↦ hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase44_iff ..).mp h4).1 h),
      dite_eq_right (fun h7 ↦ hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase47_iff ..).mp h7).1 h),
      dite_eq_left h]
  · obtain ⟨n3, n4', n7, n8⟩ := n4 (t63 h)
    rw [dite_eq_right n3, dite_eq_right n4', dite_eq_right n7, dite_eq_right n8, dite_eq_left h]
  · obtain ⟨n3, n4', n7, n8⟩ := n4 (t64 h)
    rw [dite_eq_right n3, dite_eq_right n4', dite_eq_right n7, dite_eq_right n8,
      dite_eq_right (fun k3 : IsYBSubcase63 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (2 : Fin 10) (3 : Fin 10) k3 h) (by decide)),
      dite_eq_left h]
  · obtain ⟨n3, n4', n7, n8⟩ := n4 (t67 h)
    rw [dite_eq_right n3, dite_eq_right n4', dite_eq_right n7, dite_eq_right n8,
      dite_eq_right (fun k3 : IsYBSubcase63 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (2 : Fin 10) (6 : Fin 10) k3 h) (by decide)),
      dite_eq_right (fun k4 : IsYBSubcase64 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (3 : Fin 10) (6 : Fin 10) k4 h) (by decide)),
      dite_eq_left h]
  · obtain ⟨n3, n4', n7, n8⟩ := n4 (t68 h)
    rw [dite_eq_right n3, dite_eq_right n4', dite_eq_right n7, dite_eq_right n8,
      dite_eq_right (fun k3 : IsYBSubcase63 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (2 : Fin 10) (7 : Fin 10) k3 h) (by decide)),
      dite_eq_right (fun k4 : IsYBSubcase64 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (3 : Fin 10) (7 : Fin 10) k4 h) (by decide)),
      dite_eq_right (fun k7 : IsYBSubcase67 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (6 : Fin 10) (7 : Fin 10) k7 h) (by decide)),
      dite_eq_left h]
  · obtain ⟨n3, n4', n7, n8⟩ := n4 (t69 h)
    rw [dite_eq_right n3, dite_eq_right n4', dite_eq_right n7, dite_eq_right n8,
      dite_eq_right (fun k3 : IsYBSubcase63 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (2 : Fin 10) (8 : Fin 10) k3 h) (by decide)),
      dite_eq_right (fun k4 : IsYBSubcase64 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (3 : Fin 10) (8 : Fin 10) k4 h) (by decide)),
      dite_eq_right (fun k7 : IsYBSubcase67 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (6 : Fin 10) (8 : Fin 10) k7 h) (by decide)),
      dite_eq_right (fun k8 : IsYBSubcase68 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (7 : Fin 10) (8 : Fin 10) k8 h) (by decide)),
      dite_eq_left h]
  · obtain ⟨n3, n4', n7, n8⟩ := n4 (t610 h)
    rw [dite_eq_right n3, dite_eq_right n4', dite_eq_right n7, dite_eq_right n8,
      dite_eq_right (fun k3 : IsYBSubcase63 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (2 : Fin 10) (9 : Fin 10) k3 h) (by decide)),
      dite_eq_right (fun k4 : IsYBSubcase64 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (3 : Fin 10) (9 : Fin 10) k4 h) (by decide)),
      dite_eq_right (fun k7 : IsYBSubcase67 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (6 : Fin 10) (9 : Fin 10) k7 h) (by decide)),
      dite_eq_right (fun k8 : IsYBSubcase68 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (7 : Fin 10) (9 : Fin 10) k8 h) (by decide)),
      dite_eq_right (fun k9 : IsYBSubcase69 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (8 : Fin 10) (9 : Fin 10) k9 h) (by decide))]

private lemma ybCase46SurvivingMap_outside
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d }) :
    YBOutsideAgree P b pre.length (by simp) d.1
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d).1 := by
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  have ev := ybCase46SurvivingMap_eval P b hcomm pre suf hαβ hγ w d
  rcases (isYBCase46Surviving_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h | h | h
  · exact (ev.1 h).symm ▸ (sub43To63Cross P b hcomm hαβ hγ d.1 h).2.2
  · exact (ev.2.1 h).symm ▸ (sub44To64Cross P b hcomm hαβ hγ d.1 h).2.2
  · exact (ev.2.2.1 h).symm ▸ (sub47To67Cross P b hcomm hαβ hγ d.1 h).2.2
  · exact (ev.2.2.2.1 h).symm ▸ (mkCase4InactiveWalk_props P b d.1 h).2
  · exact (ev.2.2.2.2.1 h).symm ▸ (sub63To43Cross P b hcomm hβα hγ' d.1 h).2.2
  · exact (ev.2.2.2.2.2.1 h).symm ▸ (sub64To44Cross P b hcomm hβα hγ' d.1 h).2.2
  · exact (ev.2.2.2.2.2.2.1 h).symm ▸ (sub67To47Cross P b hcomm hβα hγ' d.1 h).2.2
  · exact (ev.2.2.2.2.2.2.2.1 h).symm ▸ (sub68To69Cross P b hcomm hαβ hγ d.1 h).2.2
  · exact (ev.2.2.2.2.2.2.2.2.1 h).symm ▸ (sub69To68Cross P b hcomm hαβ hγ d.1 h).2.2
  · exact (ev.2.2.2.2.2.2.2.2.2 h).symm ▸ (sub610Cross P b hcomm hαβ hγ d.1 h).2.2

private lemma ybCase46SurvivingMap_comp
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d }) :
    ybCase46SurvivingMap P b hcomm pre suf ((hcomm β α).trans hαβ)
      (hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)) w
      (ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d) = d := by
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : γ = P.reflectionPerm β α :=
    hγ.trans (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ)
  set y := ybCase46SurvivingMap P b hcomm pre suf hαβ hγ w d
  set z := ybCase46SurvivingMap P b hcomm pre suf hβα hγ' w y
  have ev := ybCase46SurvivingMap_eval P b hcomm pre suf hαβ hγ w d
  have ev' := ybCase46SurvivingMap_eval P b hcomm pre suf hβα hγ' w y
  have hout : YBOutsideAgree P b pre.length rfl d.1 z.1 :=
    ybOutsideAgree_trans P b (ybCase46SurvivingMap_outside P b hcomm pre suf hαβ hγ w d)
      (ybCase46SurvivingMap_outside P b hcomm pre suf hβα hγ' w y)
  refine Subtype.ext ?_
  rcases (isYBCase46Surviving_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h | h | h
  · have h63 : IsYBSubcase63 P b pre.length (by simp) y.1 :=
      (ev.1 h).symm ▸ (sub43To63Cross P b hcomm hαβ hγ d.1 h).2.1
    have h43' : IsYBSubcase43 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.2.1 h63).symm ▸ (sub63To43Cross P b hcomm hαβ hγ y.1 h63).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ hγ
      ((isYBSubcase43_iff ..).mp h).1 ((isYBSubcase43_iff ..).mp h43').1 hout
  · have h64 : IsYBSubcase64 P b pre.length (by simp) y.1 :=
      (ev.2.1 h).symm ▸ (sub44To64Cross P b hcomm hαβ hγ d.1 h).2.1
    have h44' : IsYBSubcase44 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.2.2.1 h64).symm ▸ (sub64To44Cross P b hcomm hαβ hγ y.1 h64).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ hγ
      ((isYBSubcase44_iff ..).mp h).1 ((isYBSubcase44_iff ..).mp h44').1 hout
  · have h67 : IsYBSubcase67 P b pre.length (by simp) y.1 :=
      (ev.2.2.1 h).symm ▸ (sub47To67Cross P b hcomm hαβ hγ d.1 h).2.1
    have h47' : IsYBSubcase47 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.2.2.2.1 h67).symm ▸ (sub67To47Cross P b hcomm hαβ hγ y.1 h67).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ hγ
      ((isYBSubcase47_iff ..).mp h).1 ((isYBSubcase47_iff ..).mp h47').1 hout
  · have h48 : IsYBSubcase48 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.1 h).symm ▸ (mkCase4InactiveWalk_props P b d.1 h).1
    have h48' : IsYBSubcase48 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.1 h48).symm ▸ (mkCase4InactiveWalk_props P b y.1 h48).1
    exact eq_of_isYBSubcase48_outside P b h h48' hout
  · have h43 : IsYBSubcase43 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.2.1 h).symm ▸ (sub63To43Cross P b hcomm hβα hγ' d.1 h).2.1
    have h63' : IsYBSubcase63 P b pre.length (by simp) z.1 :=
      (ev'.1 h43).symm ▸ (sub43To63Cross P b hcomm hβα hγ' y.1 h43).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ hγ
      ((isYBSubcase63_iff ..).mp h).1 ((isYBSubcase63_iff ..).mp h63').1 hout
  · have h44 : IsYBSubcase44 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.2.2.1 h).symm ▸ (sub64To44Cross P b hcomm hβα hγ' d.1 h).2.1
    have h64' : IsYBSubcase64 P b pre.length (by simp) z.1 :=
      (ev'.2.1 h44).symm ▸ (sub44To64Cross P b hcomm hβα hγ' y.1 h44).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ hγ
      ((isYBSubcase64_iff ..).mp h).1 ((isYBSubcase64_iff ..).mp h64').1 hout
  · have h47 : IsYBSubcase47 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.2.2.2.1 h).symm ▸ (sub67To47Cross P b hcomm hβα hγ' d.1 h).2.1
    have h67' : IsYBSubcase67 P b pre.length (by simp) z.1 :=
      (ev'.2.2.1 h47).symm ▸ (sub47To67Cross P b hcomm hβα hγ' y.1 h47).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ hγ
      ((isYBSubcase67_iff ..).mp h).1 ((isYBSubcase67_iff ..).mp h67').1 hout
  · have h69 : IsYBSubcase69 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.2.2.2.2.1 h).symm ▸ (sub68To69Cross P b hcomm hαβ hγ d.1 h).2.1
    have h68' : IsYBSubcase68 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.2.2.2.2.2.1 h69).symm ▸ (sub69To68Cross P b hcomm hβα hγ' y.1 h69).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ hγ
      ((isYBSubcase68_iff ..).mp h).1 ((isYBSubcase68_iff ..).mp h68').1 hout
  · have h68 : IsYBSubcase68 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.2.2.2.2.2.1 h).symm ▸ (sub69To68Cross P b hcomm hαβ hγ d.1 h).2.1
    have h69' : IsYBSubcase69 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.2.2.2.2.1 h68).symm ▸ (sub68To69Cross P b hcomm hβα hγ' y.1 h68).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ hγ
      ((isYBSubcase69_iff ..).mp h).1 ((isYBSubcase69_iff ..).mp h69').1 hout
  · have h610 : IsYBSubcase610 P b pre.length (by simp) y.1 :=
      (ev.2.2.2.2.2.2.2.2.2 h).symm ▸ (sub610Cross P b hcomm hαβ hγ d.1 h).2.1
    have h610' : IsYBSubcase610 P b pre.length (by simp) z.1 :=
      (ev'.2.2.2.2.2.2.2.2.2 h610).symm ▸ (sub610Cross P b hcomm hβα hγ' y.1 h610).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ hγ
      ((isYBSubcase610_iff ..).mp h).1 ((isYBSubcase610_iff ..).mp h610').1 hout

/-- **Surviving Case 4 / Case 6 bijection (`S_Γ ∩ (Case 4 ∪ Case 6) ≃ S_Ξ ∩ (Case 4 ∪ Case 6)`)**:
pairs `4.3 ↔ 6.3`, `4.4 ↔ 6.4`, `4.7 ↔ 6.7`, `4.8 ↔ 4.8`, `6.8 ↔ 6.9`, `6.9 ↔ 6.8`,
and `6.10 ↔ 6.10`. -/
noncomputable def ybCase46Equiv (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d } ≃
    { d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d } where
  toFun := ybCase46SurvivingMap P b hcomm pre suf hαβ rfl w
  invFun := ybCase46SurvivingMap P b hcomm pre suf ((hcomm β α).trans hαβ)
    (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ) w
  left_inv := ybCase46SurvivingMap_comp P b hcomm pre suf hαβ rfl w
  right_inv := ybCase46SurvivingMap_comp P b hcomm pre suf ((hcomm β α).trans hαβ)
    (reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ) w

private lemma sub43To63Cross_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase43 P b pre.length (by simp) d) :
    YBSameInv P b lam d (sub43To63Cross P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hc', hα, hmid⟩ := (isYBSubcase43_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  rw [g0] at hc' hα; rw [g2] at hc'
  have hqbbq := (qbg_qbbq_iff P b hcomm hab _).mpr
    ⟨hsupp, hc', by rwa [perm_apply_inv_eq], hq.mp hmid⟩
  obtain ⟨hc_na, hac_na, _, _, _⟩ := qbg_qbbq_signs P b hcomm hab hqbbq
  have hs1 := rootSign_eq_neg_of_iff_not P b hc_na
  have hs2 := rootSign_eq_neg_of_iff_not P b hac_na
  have hr := (sub43To63Cross P b hcomm hαβ rfl d h).2
  obtain ⟨hws, hbb⟩ := (ybOutsideAgree_iff ..).mp hr.2
  exact ybCase4_vs_threeStep_crossPath_sameInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase63_iff ..).mp hr.1).1 hws hbb
    (ybInd_pos (by rw [hc]; exact hq.mp hmid)) (ybInd_pos hqbbq.1)
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hqbbq.2.1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hqbbq.2.2.1))
    (by rw [hc, hs2]) (by rw [hc, hs2]; ring) (by rw [hc, hs1, hs2]; ring)

private lemma sub44To64Cross_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase44 P b pre.length (by simp) d) :
    YBSameInv P b lam d (sub44To64Cross P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hc', _, hβ, hmid⟩ := (isYBSubcase44_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [(ybWindow_get pre suf α _ β).1, (ybWindow_get pre suf α _ β).2.2] at hc' hβ
  have hbbqq := (qbg_bbqq_iff P b hcomm hab _).mpr
    ⟨hsupp, hc', by rwa [perm_apply_inv_eq], hq.mp hmid⟩
  obtain ⟨hc_na, hac_na, _, _, _⟩ := qbg_bbqq_signs P b hcomm hab hbbqq
  have hs1 := rootSign_eq_neg_of_iff_not P b hc_na
  have hs2 := rootSign_eq_neg_of_iff_not P b hac_na
  have hr := (sub44To64Cross P b hcomm hαβ rfl d h).2
  obtain ⟨hws, hbb⟩ := (ybOutsideAgree_iff ..).mp hr.2
  exact ybCase4_vs_threeStep_crossPath_sameInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase64_iff ..).mp hr.1).1 hws hbb
    (ybInd_pos (by rw [hc]; exact hq.mp hmid))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbqq.1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbqq.2.1))
    (ybInd_pos hbbqq.2.2.1)
    (by rw [hc, hs2]) (by rw [hc, hs2]; ring) (by rw [hc, hs1, hs2]; ring)

private lemma sub47To67Cross_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase47 P b pre.length (by simp) d) :
    YBSameInv P b lam d (sub47To67Cross P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hα, hβ, hmid⟩ := (isYBSubcase47_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, _, hbr⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  rw [g0] at hα hβ; rw [g2] at hβ
  have hbqbb := (qbg_bqbb_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], by rwa [perm_apply_inv_eq], hbr.mp hmid⟩
  obtain ⟨_, hac_na, _, _, _⟩ := qbg_bqbb_signs P b hcomm hab hbqbb
  have hs2 := rootSign_eq_neg_of_iff_not P b hac_na
  have hr := (sub47To67Cross P b hcomm hαβ rfl d h).2
  obtain ⟨hws, hbb⟩ := (ybOutsideAgree_iff ..).mp hr.2
  exact ybCase4_vs_threeStep_crossPath_sameInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase67_iff ..).mp hr.1).1 hws hbb
    (ybInd_neg (by rw [hc]; exact ybNot_isQuantumEdge_of_isBruhatEdge P b (hbr.mp hmid)))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbqbb.1)) (ybInd_pos hbqbb.2.1)
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbqbb.2.2.1))
    (by rw [hc, hs2]) (by ring) (by ring)

private lemma sub68To69Cross_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase68 P b pre.length (by simp) d) :
    YBSameInv P b lam d (sub68To69Cross P b hcomm hαβ rfl d h).1 := by
  obtain ⟨h3, hd0, hd1, hd2⟩ := (isYBSubcase68_iff P b pre.length (by simp) d).mp h
  obtain ⟨_, _, _, _, _, eb0, eq1, _, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  have hab : P.pairingIn ℤ (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β) = -1 := by
    rw [pairingIn_weylGroupToPerm, hαβ]
  have hbqq : IsBruhatEdge P b (d.1.1 ⟨pre.length, by simp⟩) _ ∧ _ ∧ _ :=
    ⟨eb0.mp hd0, eq1.mp hd1, eq2.mp hd2⟩
  obtain ⟨hp0, hp1, hp2⟩ := (qbg_bqq_iff P b hcomm hab _).mp hbqq
  obtain ⟨hc_a, _, _, _, _⟩ := qbg_bqq_signs P b hcomm hab hbqq
  have hr := (sub68To69Cross P b hcomm hαβ rfl d h).2
  obtain ⟨hws, hbb⟩ := (ybOutsideAgree_iff ..).mp hr.2
  exact ybThreeStep_vs_threeStep_crossPath_sameInv P b hcomm hlam hαβ hΓ h3
    ((isYBSubcase69_iff ..).mp hr.1).1 hws hbb
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbqq.1))
    (ybInd_pos hbqq.2.1) (ybInd_pos hbqq.2.2) (ybInd_pos hp0) (ybInd_pos hp1)
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hp2))
    (rootSign_eq_of_iff P b hc_a.symm) (by ring) (by ring)

private lemma sub610Cross_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase610 P b pre.length (by simp) d) :
    YBSameInv P b lam d (sub610Cross P b hcomm hαβ rfl d h).1 := by
  obtain ⟨h3, hd0, hd1, hd2⟩ := (isYBSubcase610_iff P b pre.length (by simp) d).mp h
  obtain ⟨_, _, _, _, _, eb0, _, eb1, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  have hab : P.pairingIn ℤ (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β) = -1 := by
    rw [pairingIn_weylGroupToPerm, hαβ]
  have hbbb : IsBruhatEdge P b (d.1.1 ⟨pre.length, by simp⟩) _ ∧ _ ∧ _ :=
    ⟨eb0.mp hd0, eb1.mp hd1, eb2.mp hd2⟩
  obtain ⟨hp0, hp1, hp2⟩ := (qbg_bbb_iff P b hcomm hab _).mp hbbb
  obtain ⟨hc_a, _, _, _, _⟩ := qbg_bbb_signs P b hcomm hab hbbb
  have hr := (sub610Cross P b hcomm hαβ rfl d h).2
  obtain ⟨hws, hbb⟩ := (ybOutsideAgree_iff ..).mp hr.2
  exact ybThreeStep_vs_threeStep_crossPath_sameInv P b hcomm hlam hαβ hΓ h3
    ((isYBSubcase610_iff ..).mp hr.1).1 hws hbb
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbb.1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbb.2.1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbb.2.2))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hp0))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hp1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hp2))
    (rootSign_eq_of_iff P b hc_a.symm) (by ring) (by ring)

private lemma ybCase46SurvivingMap_forward_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d })
    (hfwd : IsYBSubcase43 P b pre.length (by simp) d.1 ∨
      IsYBSubcase44 P b pre.length (by simp) d.1 ∨
      IsYBSubcase47 P b pre.length (by simp) d.1 ∨
      IsYBSubcase48 P b pre.length (by simp) d.1 ∨
      IsYBSubcase68 P b pre.length (by simp) d.1 ∨
      IsYBSubcase610 P b pre.length (by simp) d.1) :
    YBSameInv P b lam d.1 (ybCase46SurvivingMap P b hcomm pre suf hαβ rfl w d).1 := by
  have ev := ybCase46SurvivingMap_eval P b hcomm pre suf hαβ rfl w d
  rcases hfwd with h | h | h | h | h | h
  · rw [ev.1 h]; exact sub43To63Cross_sameInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.1 h]; exact sub44To64Cross_sameInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.2.1 h]; exact sub47To67Cross_sameInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.2.2.1 h]
    have hpr := mkCase4InactiveWalk_props P b d.1 h
    obtain ⟨hws, hbb⟩ := (ybOutsideAgree_iff ..).mp hpr.2
    exact ybCase4_inactive_crossPath_sameInv P b hcomm hlam hαβ hΓ h hpr.1 hws hbb
  · rw [ev.2.2.2.2.2.2.2.1 h]; exact sub68To69Cross_sameInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.2.2.2.2.2.2.2.2 h]; exact sub610Cross_sameInv P b hcomm hlam hαβ hΓ d.1 h

/-- `ybCase46Equiv` preserves all six decorated-walk invariants (`walkSign`, `walkEnd`, `qwt`,
`qwtCoroot`, `walkWt`, `walkDeg`). -/
theorem ybCase46Equiv_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d }) :
    YBSameInv P b lam d.1 (ybCase46Equiv P b hcomm pre suf hαβ w d).1 := by
  dsimp only [ybCase46Equiv, Equiv.coe_fn_mk]
  have hΞ : AlcovePath.IsAlcovePath P b lam (pre ++ [β, P.reflectionPerm α β, α] ++ suf) :=
    hΓ.of_yangBaxterStep P b (yangBaxterStep_ybA2 P pre suf hαβ (hcomm α β ▸ hαβ))
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  have hback : ∀ (γ : ι) (hγ_eq : P.reflectionPerm β α = γ)
      (hΞ' : AlcovePath.IsAlcovePath P b lam (pre ++ [β, γ, α] ++ suf))
      (y : { d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
        IsYBCase46Surviving P b pre.length (by simp) d }),
      (IsYBSubcase43 P b pre.length (by simp) y.1 ∨
        IsYBSubcase44 P b pre.length (by simp) y.1 ∨
        IsYBSubcase47 P b pre.length (by simp) y.1 ∨
        IsYBSubcase48 P b pre.length (by simp) y.1 ∨
        IsYBSubcase68 P b pre.length (by simp) y.1 ∨
        IsYBSubcase610 P b pre.length (by simp) y.1) →
      YBSameInv P b lam y.1
        (ybCase46SurvivingMap P b hcomm pre suf hβα hγ_eq.symm w y).1 := by
    rintro _ rfl hΞ' y hy
    exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hβα hΞ' w y hy
  have hcomp := ybCase46SurvivingMap_comp P b hcomm pre suf hαβ rfl w d
  have ev := ybCase46SurvivingMap_eval P b hcomm pre suf hαβ rfl w d
  rcases (isYBCase46Surviving_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h | h | h
  · exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hαβ hΓ w d (Or.inl h)
  · exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hαβ hΓ w d
      (Or.inr <| Or.inl h)
  · exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hαβ hΓ w d
      (Or.inr <| Or.inr <| Or.inl h)
  · exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hαβ hΓ w d
      (Or.inr <| Or.inr <| Or.inr <| Or.inl h)
  · have hy : IsYBSubcase43 P b pre.length (by simp)
        (ybCase46SurvivingMap P b hcomm pre suf hαβ rfl w d).1 :=
      (ev.2.2.2.2.1 h) ▸ (sub63To43Cross P b hcomm hβα hγ' d.1 h).2.1
    have hsi := hback _ hγ'.symm hΞ _ (Or.inl hy)
    rw [hcomp] at hsi; exact hsi.symm
  · have hy : IsYBSubcase44 P b pre.length (by simp)
        (ybCase46SurvivingMap P b hcomm pre suf hαβ rfl w d).1 :=
      (ev.2.2.2.2.2.1 h) ▸ (sub64To44Cross P b hcomm hβα hγ' d.1 h).2.1
    have hsi := hback _ hγ'.symm hΞ _ (Or.inr <| Or.inl hy)
    rw [hcomp] at hsi; exact hsi.symm
  · have hy : IsYBSubcase47 P b pre.length (by simp)
        (ybCase46SurvivingMap P b hcomm pre suf hαβ rfl w d).1 :=
      (ev.2.2.2.2.2.2.1 h) ▸ (sub67To47Cross P b hcomm hβα hγ' d.1 h).2.1
    have hsi := hback _ hγ'.symm hΞ _ (Or.inr <| Or.inr <| Or.inl hy)
    rw [hcomp] at hsi; exact hsi.symm
  · exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hαβ hΓ w d
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h)
  · have hy : IsYBSubcase68 P b pre.length (by simp)
        (ybCase46SurvivingMap P b hcomm pre suf hαβ rfl w d).1 :=
      (ev.2.2.2.2.2.2.2.2.1 h) ▸ (sub69To68Cross P b hcomm hαβ rfl d.1 h).2.1
    have hsi := hback _ hγ'.symm hΞ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl hy)
    rw [hcomp] at hsi; exact hsi.symm
  · exact ybCase46SurvivingMap_forward_sameInv P b hcomm hlam pre suf hαβ hΓ w d
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr h)

end CrossPathSurviving

/-! ### Main Case 4 + Case 6 filtered sum equality -/

section MainSumTheorem

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] (b : P.Base)

/-- Combined predicate for Case 4 and Case 6 (3-step) walks on a 3-step window. -/
def IsYBCase4Or6 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowMiddleMove P b s hs d ∨ IsWindowAllMove P b s hs d

omit [Archimedean R] [Nonempty ι] [P.IsIrreducible] [P.IsRootSystem] in
@[simp, grind =] theorem isYBCase4Or6_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBCase4Or6 P b s hs d ↔ IsWindowMiddleMove P b s hs d ∨ IsWindowAllMove P b s hs d := Iff.rfl

omit [P.IsRootSystem] in
private lemma ybCase46CancelInv_on_path
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL : AlcovePath.IsAlcovePath P b lam (pre ++ [α, γ, β] ++ suf)) (w : P.weylGroup) :
    let P46 := IsYBCase4Or6 P b pre.length (by simp : pre.length + 3 ≤
      (pre ++ [α, γ, β] ++ suf).length) (w := w)
    let S : Set { d // P46 d } := { d | IsYBCase46Surviving P b pre.length (by simp) d.1 }
    ∃ f : ↑Sᶜ → ↑Sᶜ, ∀ x : ↑Sᶜ,
      f (f x) = x ∧ f x ≠ x ∧ YBPairInvariants P b lam (-1) x.1.1 (f x).1.1 := by
  subst hγ
  intro P46 S
  have toC : ∀ x : ↑Sᶜ, IsYBCase46Cancel P b pre.length (by simp) x.1.1 := fun x ↦
    ((isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ rfl x.1.1).mp
      x.1.2).resolve_left x.2
  let f : ↑Sᶜ → ↑Sᶜ := fun x ↦
    let y := ybCase46CancelInv P b hcomm pre suf hαβ w ⟨x.1.1, toC x⟩
    ⟨⟨y.1, (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ rfl y.1).mpr
      (Or.inr y.2)⟩, fun hs ↦ not_isYBCase46Surviving_and_cancel P b hcomm hαβ rfl hs y.2⟩
  refine ⟨f, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    have hinv := congrArg Subtype.val
      (ybCase46CancelInv_involutive P b hcomm pre suf hαβ w ⟨x.1.1, toC x⟩)
    simpa only [f] using hinv
  · intro heq
    exact ybCase46CancelInv_ne P b hcomm pre suf hαβ w ⟨x.1.1, toC x⟩
      (Subtype.ext (congrArg (fun z : ↑Sᶜ ↦ z.1.1) heq))
  · have hopp := ybCase46CancelInv_oppInv P b hcomm hlam pre suf hαβ hL w ⟨x.1.1, toC x⟩
    simpa only [ybPairInvariants_iff, ybOppInv_iff, neg_one_mul] using hopp

/-- **Case 4 and Case 6 filtered `walkTerm` sum equality**: the sum of `walkTerm` over all Case 4
and 3-step (Case 6) decorated walks is preserved under the type-$A_2$ Yang–Baxter transformation
`pre ++ [α, s_α(β), β] ++ suf ↦ pre ++ [β, s_α(β), α] ++ suf`. -/
theorem sum_walkTerm_ybCase4_or_threeStep_eq
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup)
    [DecidablePred (IsYBCase4Or6 P b pre.length
      (by simp : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length) (w := w))]
    [DecidablePred (IsYBCase4Or6 P b pre.length
      (by simp : pre.length + 3 ≤ (pre ++ [β, P.reflectionPerm α β, α] ++ suf).length) (w := w))] :
    (∑ d ∈ Finset.univ.filter (IsYBCase4Or6 P b pre.length (by simp)),
      walkTerm P b lam hlam (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w d) =
    (∑ d ∈ Finset.univ.filter (IsYBCase4Or6 P b pre.length (by simp)),
      walkTerm P b lam hlam (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w d) := by
  let P₁ := IsYBCase4Or6 P b pre.length
    (by simp : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length) (w := w)
  let P₂ := IsYBCase4Or6 P b pre.length
    (by simp : pre.length + 3 ≤ (pre ++ [β, P.reflectionPerm α β, α] ++ suf).length) (w := w)
  let S₁ : Set { d // P₁ d } := { d | IsYBCase46Surviving P b pre.length (by simp) d.1 }
  let S₂ : Set { d // P₂ d } := { d | IsYBCase46Surviving P b pre.length (by simp) d.1 }
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  have hΞ : AlcovePath.IsAlcovePath P b lam (pre ++ [β, P.reflectionPerm α β, α] ++ suf) :=
    hΓ.of_yangBaxterStep P b (yangBaxterStep_ybA2 P pre suf hαβ (hcomm α β ▸ hαβ))
  let e1 : S₁ ≃ { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d } :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ
        rfl y.1).mpr (Or.inl y.2)⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : { d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase46Surviving P b pre.length (by simp) d } ≃ S₂ :=
    { toFun := fun y ↦ ⟨⟨y.1, (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hβα
        hγ' y.1).mpr (Or.inl y.2)⟩, y.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : S₁ ≃ S₂ := (e1.trans (ybCase46Equiv P b hcomm pre suf hαβ w)).trans e2
  obtain ⟨f₁, hf₁⟩ := ybCase46CancelInv_on_path P b hcomm hlam pre suf hαβ rfl hΓ w
  obtain ⟨f₂, hf₂⟩ := ybCase46CancelInv_on_path P b hcomm hlam pre suf hβα hγ' hΞ w
  refine sum_filter_eq_of_bij_and_involutions P b hlam S₁ S₂ e f₁ f₂ (fun x ↦ ?_) hf₁ hf₂
  have hsi := ybCase46Equiv_sameInv P b hcomm hlam pre suf hαβ hΓ w (e1 x)
  have hx1 : (e1 x).1 = x.1.1 := rfl
  have hx2 : (e x).1.1 = (ybCase46Equiv P b hcomm pre suf hαβ w (e1 x)).1 := rfl
  rw [hx2, ← hx1]
  simpa only [ybPairInvariants_iff, ybSameInv_iff, one_mul] using hsi

end MainSumTheorem

/-! ### Non-vacuity witnesses for surviving and canceling Case 4 / Case 6 walks -/

section NonVacuity

private lemma isPos_reflectionPerm_of_simple
    {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hα : α ∈ b.support) (hβ : β ∈ b.support) (hαβ : P.pairingIn ℤ α β = -1) :
    b.IsPos (P.reflectionPerm α β) := by
  have hht : b.height (P.reflectionPerm α β) = 2 := by
    rw [b.height_reflectionPerm α β, b.height_one_of_mem_support hβ,
      b.height_one_of_mem_support hα, (hcomm β α).trans hαβ]
    norm_num
  exact (RootPairing.Base.isPos_iff ..).mpr (by omega)

/-- **Non-vacuity witness for surviving Case 4 / Case 6 walks**: for any pair of simple roots
`α, β ∈ b.support` with `⟨α, β^∨⟩ = -1`, the 3-step Bruhat walk `1 → s_α → s_α s_β → s_{α+β}`
along `[α, α+β, β]` satisfies `IsYBSubcase610` and hence `IsYBCase46Surviving`. -/
theorem exists_ybCase46Surviving_of_simple
    {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hα : α ∈ b.support) (hβ : β ∈ b.support) (hαβ : P.pairingIn ℤ α β = -1) :
    ∃ d : DecoratedWalk P b [α, P.reflectionPerm α β, β] (1 : P.weylGroup),
      IsYBCase46Surviving P b 0 (by simp) d := by
  have hposα : b.IsPos α := b.isPos_of_mem_support hα
  have hposβ : b.IsPos β := b.isPos_of_mem_support hβ
  have hγ_pos : b.IsPos (P.reflectionPerm α β) :=
    isPos_reflectionPerm_of_simple P b hcomm hα hβ hαβ
  have hb0 : IsBruhatEdge P b 1 (posRootAbs P b α) := by
    rw [posRootAbs_of_isPos P b hposα, isBruhatEdge_of_mem_support_iff P b 1 hα]
    simpa only [map_one, Equiv.Perm.coe_one, id_eq] using hposα
  have hb1 : IsBruhatEdge P b (ofIdx P α) (posRootAbs P b β) := by
    rw [posRootAbs_of_isPos P b hposβ, isBruhatEdge_of_mem_support_iff P b _ hβ,
      RootPairing.weylGroupToPerm_ofIdx_apply]
    exact hγ_pos
  have hb2 : IsBruhatEdge P b (ofIdx P α * ofIdx P β) (posRootAbs P b α) := by
    rw [posRootAbs_of_isPos P b hposα, isBruhatEdge_of_mem_support_iff P b _ hα,
      map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply,
      ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ,
      RootPairing.reflectionPerm_self]
    exact hposβ
  have hα_s : P.weylGroupToPerm (ofIdx P α)⁻¹ (P.reflectionPerm α β) = β := by
    simpa only [mul_one, inv_one, map_one, Equiv.Perm.coe_one, id_eq] using
      (a2_local_roots P hcomm hαβ (1 : P.weylGroup)).2.2.2.2.1
  have hprod : ofIdx P (P.reflectionPerm α β) * ofIdx P α = ofIdx P α * ofIdx P β := by
    simpa only [mul_one, one_mul, inv_one, map_one, Equiv.Perm.coe_one, id_eq] using
      (a2_local_roots P hcomm hαβ (1 : P.weylGroup)).2.2.2.2.2.2.2.2.1
  have hbraid : ofIdx P β * (ofIdx P (P.reflectionPerm α β) * ofIdx P α) =
      ofIdx P (P.reflectionPerm α β) := by
    simpa only [mul_one] using
      (a2_local_roots P hcomm hαβ (1 : P.weylGroup)).2.2.2.2.2.2.2.2.2.2.2
  have h2 : P.weylGroupToPerm (ofIdx P α * ofIdx P β)⁻¹ β = α := by
    rw [← hprod]
    simpa only [mul_one, inv_one, map_one, Equiv.Perm.coe_one, id_eq] using
      (a2_local_roots P hcomm hαβ (1 : P.weylGroup)).2.2.2.2.2.2.2.1
  let ws : Fin 4 → P.weylGroup :=
    ![1, ofIdx P α, ofIdx P α * ofIdx P β, ofIdx P (P.reflectionPerm α β)]
  have hqw : IsQuantumWalk P b [α, P.reflectionPerm α β, β] 1 ws := by
    refine (isQuantumWalk_iff P b [α, P.reflectionPerm α β, β] 1 ws).mpr ⟨rfl, fun t ↦ ?_⟩
    fin_cases t
    · refine Or.inr ⟨by simp [ws], ?_⟩
      change QBGEdge P b 1 (posRootAbs P b (P.weylGroupToPerm (1 : P.weylGroup)⁻¹ α))
      simpa only [inv_one, map_one, Equiv.Perm.coe_one, id_eq] using qbgEdge_of_bruhat P b hb0
    · refine Or.inr ⟨by simp [ws, hprod], ?_⟩
      change QBGEdge P b (ofIdx P α)
        (posRootAbs P b (P.weylGroupToPerm (ofIdx P α)⁻¹ (P.reflectionPerm α β)))
      rw [hα_s]; exact qbgEdge_of_bruhat P b hb1
    · refine Or.inr ⟨by simp [ws, ← hprod, hbraid], ?_⟩
      change QBGEdge P b (ofIdx P α * ofIdx P β)
        (posRootAbs P b (P.weylGroupToPerm (ofIdx P α * ofIdx P β)⁻¹ β))
      rw [h2]; exact qbgEdge_of_bruhat P b hb2
  let d : DecoratedWalk P b [α, P.reflectionPerm α β, β] 1 :=
    ⟨(ws, fun _ ↦ false),
      (isDecoratedWalk_iff P b [α, P.reflectionPerm α β, β] 1 ws (fun _ ↦ false)).mpr
        ⟨hqw, fun _ _ ↦ rfl⟩⟩
  have h3 : IsWindowAllMove P b 0 (by simp) d :=
    (isWindowAllMove_iff P b 0 (by simp) d).mpr ⟨
      by change ofIdx P α ≠ 1; simpa only [mul_one] using ne_ofIdx_mul P (1 : P.weylGroup),
      by change ofIdx P α * ofIdx P β ≠ ofIdx P α
         rw [← hprod]; exact ne_ofIdx_mul P (ofIdx P α),
      by change ofIdx P (P.reflectionPerm α β) ≠ ofIdx P α * ofIdx P β
         have hne := ne_ofIdx_mul P (ofIdx P (P.reflectionPerm α β) * ofIdx P α) (γ := β)
         rwa [hbraid, hprod] at hne⟩
  obtain ⟨_, _, _, _, _, eb0, _, eb1, _, eb2⟩ :=
    isYBThreeStep_edges_iff P b hcomm hαβ rfl (pre := []) (suf := []) h3
  have hd0 : d.1.1 ⟨0, by simp⟩ = 1 := rfl
  simp only [List.length_nil] at eb0 eb1 eb2
  simp only [hd0, inv_one, map_one, Equiv.Perm.coe_one, id_eq, one_mul] at eb0 eb1 eb2
  exact ⟨d, (isYBCase46Surviving_iff P b 0 (by simp) d).mpr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      (isYBSubcase610_iff P b 0 (by simp) d).mpr ⟨h3, eb0.mpr hb0, eb1.mpr hb1, eb2.mpr hb2⟩⟩

/-- **Non-vacuity witness for canceling Case 4 / Case 6 walks**: for any pair of simple roots
`α, β ∈ b.support` with `⟨α, β^∨⟩ = -1`, the 3-step quantum walk starting at `s_{α+β}` along
`[α, α+β, β]` satisfies `IsYBSubcase61` and hence `IsYBCase46Cancel`. -/
theorem exists_ybCase46Cancel_of_simple
    {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hα : α ∈ b.support) (hβ : β ∈ b.support) (hαβ : P.pairingIn ℤ α β = -1) :
    ∃ d : DecoratedWalk P b [α, P.reflectionPerm α β, β] (ofIdx P (P.reflectionPerm α β)),
      IsYBCase46Cancel P b 0 (by simp) d := by
  have hposα : b.IsPos α := b.isPos_of_mem_support hα
  have hposβ : b.IsPos β := b.isPos_of_mem_support hβ
  have hγ_pos : b.IsPos (P.reflectionPerm α β) :=
    isPos_reflectionPerm_of_simple P b hcomm hα hβ hαβ
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ_comm := reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  set u := ofIdx P (P.reflectionPerm α β)
  have hu_inv : u⁻¹ = u := by
    simp only [u, inv_eq_iff_mul_eq_one, RootPairing.weylGroup.ofIdx_mul_self]
  have hua : P.weylGroupToPerm u⁻¹ α = negRoot P β := by
    have h := (a2_local_roots P hcomm hβα (1 : P.weylGroup)).2.2.2.2.2.2.1
    simpa only [mul_one, ← hγ_comm, inv_one, map_one, Equiv.Perm.coe_one, id_eq] using h
  have hub : P.weylGroupToPerm u⁻¹ β = negRoot P α := by
    have h := (a2_local_roots P hcomm hαβ (1 : P.weylGroup)).2.2.2.2.2.2.1
    simpa only [mul_one, inv_one, map_one, Equiv.Perm.coe_one, id_eq] using h
  have hq0 : IsQuantumEdge P b u (posRootAbs P b (P.weylGroupToPerm u⁻¹ α)) := by
    rw [hua, posRootAbs_negRoot, posRootAbs_of_isPos P b hposβ,
      isQuantumEdge_of_mem_support_iff P b u hβ, ← hu_inv, hub]
    exact (isPos_negRoot_iff P b α).not.mpr (not_not.mpr hposα)
  have hq1 : IsQuantumEdge P b (u * ofIdx P (P.weylGroupToPerm u⁻¹ α))
      (posRootAbs P b (P.weylGroupToPerm u⁻¹ β)) := by
    rw [hua, hub, posRootAbs_negRoot, posRootAbs_of_isPos P b hposα,
      ofIdx_negRoot, isQuantumEdge_of_mem_support_iff P b _ hα,
      map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply, ← hγ_comm]
    exact (isPos_reflectionPerm_self_iff P b _).not.mpr (not_not.mpr hγ_pos)
  have hq2 : IsQuantumEdge P b
      (u * ofIdx P (P.weylGroupToPerm u⁻¹ α) * ofIdx P (P.weylGroupToPerm u⁻¹ β))
      (posRootAbs P b (P.weylGroupToPerm u⁻¹ α)) := by
    rw [hua, hub, posRootAbs_negRoot, posRootAbs_of_isPos P b hposβ,
      ofIdx_negRoot, ofIdx_negRoot, isQuantumEdge_of_mem_support_iff P b _ hβ,
      map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply]
    have h2 : P.reflectionPerm β (P.reflectionPerm α β) = α := by
      rw [hγ_comm, RootPairing.reflectionPerm_self]
    have h1 : P.reflectionPerm (P.reflectionPerm α β) α = negRoot P β := by
      rw [← RootPairing.weylGroupToPerm_ofIdx_apply]
      change P.weylGroupToPerm u α = negRoot P β
      rwa [← hu_inv]
    rw [h2, h1]
    exact (isPos_negRoot_iff P b β).not.mpr (not_not.mpr hposβ)
  let hbase : DecoratedWalk P b [α, P.reflectionPerm α β, β] u :=
    ⟨(fun i ↦ if i.1 = 0 ∨ i.1 = 1 then u else ofIdx P (P.reflectionPerm α β) * u,
      fun _ ↦ false), by
      refine (isDecoratedWalk_iff P b _ u _ _).mpr ⟨(isQuantumWalk_iff P b _ u _).mpr ⟨rfl, ?_⟩,
        fun _ _ ↦ rfl⟩
      intro t; fin_cases t
      · exact Or.inl rfl
      · refine Or.inr ⟨rfl, qbgEdge_of_quantum P b ?_⟩
        change IsQuantumEdge P b u
          (posRootAbs P b (P.weylGroupToPerm u⁻¹ (P.reflectionPerm α β)))
        have hqm := (qbg_qqq_iff P b hcomm (by rw [pairingIn_weylGroupToPerm, hαβ]) u).mp
          ⟨hq0, hq1, hq2⟩
        rw [(a2_local_roots P hcomm hαβ u).2.1]
        exact hqm.2.2
      · exact Or.inl rfl⟩
  have hw3 : hbase.1.1 ⟨0 + 3, by simp⟩ = ofIdx P (P.reflectionPerm α β) * hbase.1.1 ⟨0, by simp⟩ :=
    rfl
  let d := mkThreeStepWalk P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) (pre := []) (suf := [])
    hbase hw3 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨h3, hu0, _⟩ := mkThreeStepWalk_props P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl)
    (pre := []) (suf := []) hbase hw3 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨_, _, _, _, eq0, _, eq1, _, eq2, _⟩ :=
    isYBThreeStep_edges_iff P b hcomm hαβ rfl (pre := []) (suf := []) h3
  rw [hu0] at eq0 eq1 eq2
  exact ⟨d, (isYBCase46Cancel_iff P b 0 (by simp) d).mpr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      (isYBSubcase61_iff P b 0 (by simp) d).mpr ⟨h3, eq0.mpr hq0, eq1.mpr hq1, eq2.mpr hq2⟩⟩

end NonVacuity

end RootPairing.SemiInfiniteFlag
