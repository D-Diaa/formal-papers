module

public import PaperLib.LinearAlgebra.RootSystem.AlcovePathYBD
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DeletionMap

import TauCeti.LinearAlgebra.RootSystem.Classification
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Deletion Invariance of Alcove-Path Walk Sums

Constructs the sign-reversing involution `delInv` on `(delGoodSet)ᶜ` and proves deletion invariance
 for decorated quantum walks along an
alcove path `Γ = pre ++ [α, -α] ++ suf ∈ AP(λ)` with deletion `Ξ = pre ++ suf ∈ AP(λ)`, building
on `PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DeletionMap`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.delInv`, `RootPairing.SemiInfiniteFlag.delInv_involutive`:
  explicit fixed-point-free sign-reversing involution on `(delGoodSet)ᶜ`.
* `RootPairing.SemiInfiniteFlag.exists_deletion_equiv_and_involution`: combined bijection and
  cancellation involution for a deletion move.
* `RootPairing.SemiInfiniteFlag.walkSum_eq_of_deletion`,
  `RootPairing.SemiInfiniteFlag.walkSum_eq_of_deletionStep`: invariance of `walkSum` under deletion.
* `RootPairing.SemiInfiniteFlag.exists_delGoodSet_and_compl_typeA_two`: type `A₂` non-vacuity
  witness showing both `delGoodSet` and its complement are nonempty.
-/

public section

namespace RootPairing.SemiInfiniteFlag

/-! ### Sign-reversing involution on `(delGoodSet)ᶜ` -/

section DeletionInvolution

section PairIndexHelpers

variable {ι : Type*} (pre suf : List ι) (α β : ι)

private lemma zero_ne_delVtx1 :
    (0 : Fin ((pre ++ [α, β] ++ suf).length + 1)) ≠ delVtx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h; rw [Fin.val_zero, delVtx1_val] at this; omega

private lemma delVtx0_ne_delVtx1 : delVtx0 pre suf α β ≠ delVtx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h; rw [delVtx0_val, delVtx1_val] at this; omega

private lemma delVtx2_ne_delVtx1 : delVtx2 pre suf α β ≠ delVtx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h; rw [delVtx2_val, delVtx1_val] at this; omega

private lemma last_ne_delVtx1 :
    Fin.last (pre ++ [α, β] ++ suf).length ≠ delVtx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h
  rw [Fin.val_last, delVtx1_val] at this
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

private lemma delEmbed_castSucc_ne_delVtx1 (t : Fin (pre ++ suf).length) :
    (delEmbed pre suf α β t).castSucc ≠ delVtx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h
  rw [Fin.val_castSucc, delEmbed_val, delVtx1_val] at this
  split_ifs at this <;> omega

private lemma delEmbed_succ_ne_delVtx1 (t : Fin (pre ++ suf).length) :
    (delEmbed pre suf α β t).succ ≠ delVtx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h
  rw [Fin.val_succ, delEmbed_val, delVtx1_val] at this
  split_ifs at this <;> omega

private def setMidVtx {W : Type*} (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → W) (x : W) :
    Fin ((pre ++ [α, β] ++ suf).length + 1) → W := Function.update ws (delVtx1 pre suf α β) x

private def setPairBool (bb : Fin (pre ++ [α, β] ++ suf).length → Bool) (b0 b1 : Bool) :
    Fin (pre ++ [α, β] ++ suf).length → Bool :=
  Function.update (Function.update bb (delIdx0 pre suf α β) b0) (delIdx1 pre suf α β) b1

private lemma setPairBool_i0 (bb : Fin (pre ++ [α, β] ++ suf).length → Bool) (b0 b1 : Bool) :
    setPairBool pre suf α β bb b0 b1 (delIdx0 pre suf α β) = b0 := by
  simp [setPairBool, delIdx0_ne_delIdx1]

private lemma setPairBool_i1 (bb : Fin (pre ++ [α, β] ++ suf).length → Bool) (b0 b1 : Bool) :
    setPairBool pre suf α β bb b0 b1 (delIdx1 pre suf α β) = b1 := by simp [setPairBool]

private lemma setPairBool_embed (bb : Fin (pre ++ [α, β] ++ suf).length → Bool) (b0 b1 : Bool)
    (t : Fin (pre ++ suf).length) :
    setPairBool pre suf α β bb b0 b1 (delEmbed pre suf α β t) = bb (delEmbed pre suf α β t) := by
  simp [setPairBool, delEmbed_ne_idx0, delEmbed_ne_idx1]

private lemma setPairBool_idem (bb : Fin (pre ++ [α, β] ++ suf).length → Bool)
    (b0 b1 c0 c1 : Bool) :
    setPairBool pre suf α β (setPairBool pre suf α β bb b0 b1) c0 c1 =
      setPairBool pre suf α β bb c0 c1 := by
  funext u
  by_cases h0 : u = delIdx0 pre suf α β
  · subst h0; simp [setPairBool_i0]
  · by_cases h1 : u = delIdx1 pre suf α β
    · subst h1; simp [setPairBool_i1]
    · obtain ⟨t, rfl⟩ := exists_delEmbed_of_ne pre suf α β h0 h1; simp [setPairBool_embed]

private lemma setPairBool_eq_self (bb : Fin (pre ++ [α, β] ++ suf).length → Bool) :
    setPairBool pre suf α β bb (bb (delIdx0 pre suf α β)) (bb (delIdx1 pre suf α β)) = bb := by
  funext u
  by_cases h0 : u = delIdx0 pre suf α β
  · subst h0; exact setPairBool_i0 pre suf α β bb _ _
  · by_cases h1 : u = delIdx1 pre suf α β
    · subst h1; exact setPairBool_i1 pre suf α β bb _ _
    · obtain ⟨t, rfl⟩ := exists_delEmbed_of_ne pre suf α β h0 h1
      exact setPairBool_embed pre suf α β bb _ _ t

end PairIndexHelpers

section WeylHelpers

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

private lemma weylGroupToPerm_inv_ofIdx_mul_negRoot (u : P.weylGroup) (α : ι) :
    P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P α * u)⁻¹ (negRoot P α) =
      P.weylGroupToPerm u⁻¹ α := by
  rw [weylGroupToPerm_negRoot, weylGroupToPerm_inv_ofIdx_mul, negRoot_negRoot]

private lemma ofIdx_mul_ne_self [CharZero R] [NoZeroDivisors R] (α : ι) (u : P.weylGroup) :
    RootPairing.weylGroup.ofIdx P α * u ≠ u := fun h ↦
  RootPairing.weylGroup.ofIdx_ne_one P α (mul_right_cancel (h.trans (one_mul u).symm))

private lemma ofIdx_mul_ofIdx_mul (α : ι) (u : P.weylGroup) :
    RootPairing.weylGroup.ofIdx P α * (RootPairing.weylGroup.ofIdx P α * u) = u := by
  rw [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]

private noncomputable def delInvVtx {pre suf : List ι} {α : ι}
    (ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup) :
    Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup :=
  @ite _ (ws (delVtx1 pre suf α (negRoot P α)) = ws (delVtx0 pre suf α (negRoot P α)))
    (Classical.propDecidable _)
    (setMidVtx pre suf α (negRoot P α) ws
      (RootPairing.weylGroup.ofIdx P α * ws (delVtx0 pre suf α (negRoot P α))))
    (setMidVtx pre suf α (negRoot P α) ws (ws (delVtx0 pre suf α (negRoot P α))))

private noncomputable def delInvBool [CharZero R] (b : P.Base) {pre suf : List ι} {α : ι}
    (ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup)
    (bb : Fin (pre ++ [α, negRoot P α] ++ suf).length → Bool) :
    Fin (pre ++ [α, negRoot P α] ++ suf).length → Bool :=
  @ite _ (ws (delVtx1 pre suf α (negRoot P α)) = ws (delVtx0 pre suf α (negRoot P α)))
    (Classical.propDecidable _)
    (@ite _ (ws (delVtx2 pre suf α (negRoot P α)) = ws (delVtx1 pre suf α (negRoot P α)))
      (Classical.propDecidable _)
      (setPairBool pre suf α (negRoot P α) bb false false)
      (setPairBool pre suf α (negRoot P α) bb false (bb (delIdx0 pre suf α (negRoot P α)))))
    (@ite _ (ws (delVtx2 pre suf α (negRoot P α)) = ws (delVtx1 pre suf α (negRoot P α)))
      (Classical.propDecidable _)
      (setPairBool pre suf α (negRoot P α) bb (bb (delIdx1 pre suf α (negRoot P α))) false)
      (let pos := @decide (b.IsPos (P.weylGroupToPerm
        (ws (delVtx0 pre suf α (negRoot P α)))⁻¹ α)) (Classical.propDecidable _)
       setPairBool pre suf α (negRoot P α) bb (!pos) pos))

private lemma delInvVtx_eq_of_ne {pre suf : List ι} {α : ι}
    (ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup)
    {k : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1)}
    (hk : k ≠ delVtx1 pre suf α (negRoot P α)) : delInvVtx P ws k = ws k := by
  dsimp only [delInvVtx]; split_ifs <;> exact Function.update_of_ne hk _ _

private lemma delInvVtx_v0 {pre suf : List ι} {α : ι}
    (ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup) :
    delInvVtx P ws (delVtx0 pre suf α (negRoot P α)) = ws (delVtx0 pre suf α (negRoot P α)) :=
  delInvVtx_eq_of_ne P ws (delVtx0_ne_delVtx1 _ _ _ _)

private lemma delInvVtx_v2 {pre suf : List ι} {α : ι}
    (ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup) :
    delInvVtx P ws (delVtx2 pre suf α (negRoot P α)) = ws (delVtx2 pre suf α (negRoot P α)) :=
  delInvVtx_eq_of_ne P ws (delVtx2_ne_delVtx1 _ _ _ _)

private lemma delInvVtx_v1_of_eq {pre suf : List ι} {α : ι}
    {ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup}
    (h : ws (delVtx1 pre suf α (negRoot P α)) = ws (delVtx0 pre suf α (negRoot P α))) :
    delInvVtx P ws (delVtx1 pre suf α (negRoot P α)) =
      RootPairing.weylGroup.ofIdx P α * ws (delVtx0 pre suf α (negRoot P α)) := by
  dsimp only [delInvVtx]; rw [ite_eq_left h]; simp [setMidVtx]

private lemma delInvVtx_v1_of_ne {pre suf : List ι} {α : ι}
    {ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup}
    (h : ws (delVtx1 pre suf α (negRoot P α)) ≠ ws (delVtx0 pre suf α (negRoot P α))) :
    delInvVtx P ws (delVtx1 pre suf α (negRoot P α)) = ws (delVtx0 pre suf α (negRoot P α)) := by
  dsimp only [delInvVtx]; rw [ite_eq_right h]; simp [setMidVtx]

private lemma delInvBool_embed [CharZero R] (b : P.Base) {pre suf : List ι} {α : ι}
    (ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup)
    (bb : Fin (pre ++ [α, negRoot P α] ++ suf).length → Bool) (t : Fin (pre ++ suf).length) :
    delInvBool P b ws bb (delEmbed pre suf α (negRoot P α) t) =
      bb (delEmbed pre suf α (negRoot P α) t) := by
  dsimp only [delInvBool]; split_ifs <;> exact setPairBool_embed pre suf α _ bb _ _ t

end WeylHelpers

section InvolutionCore

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma delPair_step0 {pre suf : List ι} {α : ι} {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, negRoot P α] ++ suf) w ws)
    (hne : ws (delVtx1 pre suf α (negRoot P α)) ≠ ws (delVtx0 pre suf α (negRoot P α))) :
    ws (delVtx1 pre suf α (negRoot P α)) =
        RootPairing.weylGroup.ofIdx P α * ws (delVtx0 pre suf α (negRoot P α)) ∧
      TauCeti.QBGEdge P b (ws (delVtx0 pre suf α (negRoot P α)))
        (TauCeti.posRootAbs P b
          (P.weylGroupToPerm (ws (delVtx0 pre suf α (negRoot P α)))⁻¹ α)) := by
  have hstep := ((isQuantumWalk_iff P b _ w ws).mp hws).2 (delIdx0 pre suf α (negRoot P α))
  rw [getElem_delIdx0_fin, delIdx0_castSucc, delIdx0_succ] at hstep
  exact hstep.resolve_left hne

private lemma delPair_step1 {pre suf : List ι} {α : ι} {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, negRoot P α] ++ suf) w ws)
    (hne : ws (delVtx2 pre suf α (negRoot P α)) ≠ ws (delVtx1 pre suf α (negRoot P α))) :
    ws (delVtx2 pre suf α (negRoot P α)) =
        RootPairing.weylGroup.ofIdx P α * ws (delVtx1 pre suf α (negRoot P α)) ∧
      TauCeti.QBGEdge P b (ws (delVtx1 pre suf α (negRoot P α)))
        (TauCeti.posRootAbs P b
          (P.weylGroupToPerm (ws (delVtx1 pre suf α (negRoot P α)))⁻¹ α)) := by
  have hstep := ((isQuantumWalk_iff P b _ w ws).mp hws).2 (delIdx1 pre suf α (negRoot P α))
  rw [getElem_delIdx1_fin, delIdx1_castSucc, delIdx1_succ, ofIdx_negRoot,
    weylGroupToPerm_negRoot, posRootAbs_negRoot] at hstep
  exact hstep.resolve_left hne

private lemma case4_mem_support {pre suf : List ι} {α : ι} {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, negRoot P α] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, negRoot P α] ++ suf) w ws)
    (hp1 : ws (delVtx1 pre suf α (negRoot P α)) ≠ ws (delVtx0 pre suf α (negRoot P α)))
    (hp2 : ws (delVtx2 pre suf α (negRoot P α)) ≠ ws (delVtx1 pre suf α (negRoot P α))) :
    TauCeti.posRootAbs P b
      (P.weylGroupToPerm (ws (delVtx0 pre suf α (negRoot P α)))⁻¹ α) ∈ b.support := by
  have hst0 := delPair_step0 P b hws hp1; have hst1 := delPair_step1 P b hws hp2
  refine mem_support_of_qbgEdge_roundTrip P b hst0.2 ?_
  rw [mul_ofIdx_posRootAbs_inv]; have h2 := hst1.2
  rwa [hst0.1, weylGroupToPerm_inv_ofIdx_mul, posRootAbs_negRoot] at h2

private lemma subcase12_facts {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _))
    (hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) = d.1.1.1 (delVtx0 pre suf α (negRoot P α)))
    (hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) = d.1.1.1 (delVtx1 pre suf α (negRoot P α))) :
    let γ := P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α
    TauCeti.posRootAbs P b γ ∈ b.support ∧
      d.1.1.2 (delIdx0 pre suf α (negRoot P α)) =
        !(@decide (b.IsPos γ) (Classical.propDecidable _)) ∧
      d.1.1.2 (delIdx1 pre suf α (negRoot P α)) =
        @decide (b.IsPos γ) (Classical.propDecidable _) := by
  intro γ
  have hd := (isDecoratedWalk_iff P b _ w _ _).mp d.1.2
  have hnotgood : ¬ (d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false ∧
      d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false) := fun ⟨hb0, hb1⟩ ↦
    d.2 ((mem_delGoodSet_del P b).mpr ⟨hp1, hp2.trans hp1, hb0, hb1⟩)
  have hor : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = true ∨
      d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = true := by
    cases hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) <;>
      cases hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) <;> simp_all
  have hstay0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = true → negRoot P γ ∈ b.support := by
    intro hb0
    have hmem : delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
      by_contra hnot; exact Bool.false_ne_true ((hd.2 _ hnot).symm.trans hb0)
    rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hp1] at hmem
    exact hmem.2
  have hstay1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = true → γ ∈ b.support := by
    intro hb1
    have hmem : delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
      by_contra hnot; exact Bool.false_ne_true ((hd.2 _ hnot).symm.trans hb1)
    rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hp2, hp1,
      weylGroupToPerm_negRoot, negRoot_negRoot] at hmem; exact hmem.2
  by_cases hpos : b.IsPos γ
  · have hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false := by
      cases hb0' : d.1.1.2 (delIdx0 pre suf α (negRoot P α))
      · rfl
      · exact absurd hpos ((isPos_negRoot_iff P b γ).mp (b.isPos_of_mem_support (hstay0 hb0')))
    have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = true := hor.resolve_left (by simp [hb0])
    refine ⟨by rw [TauCeti.posRootAbs_of_isPos P b hpos]; exact hstay1 hb1,
      by simp [hb0, hpos], by simp [hb1, hpos]⟩
  · have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false := by
      cases hb1' : d.1.1.2 (delIdx1 pre suf α (negRoot P α))
      · rfl
      · exact absurd (b.isPos_of_mem_support (hstay1 hb1')) hpos
    have hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = true := hor.resolve_right (by simp [hb1])
    refine ⟨by rw [TauCeti.posRootAbs_of_isNeg P b hpos]; exact hstay0 hb0,
      by simp [hb0, hpos], by simp [hb1, hpos]⟩

private lemma isDecoratedWalk_delInv {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    IsDecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w
      (delInvVtx P d.1.1.1) (delInvBool P b d.1.1.1 d.1.1.2) := by
  have hd := (isDecoratedWalk_iff P b _ w _ _).mp d.1.2
  have hqw := (isQuantumWalk_iff P b _ w _).mp hd.1
  have hv0 := delInvVtx_v0 P d.1.1.1
  have hv2 := delInvVtx_v2 P d.1.1.1
  refine (isDecoratedWalk_iff P b _ w _ _).mpr
    ⟨(isQuantumWalk_iff P b _ w _).mpr ⟨?_, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [delInvVtx_eq_of_ne P d.1.1.1 (zero_ne_delVtx1 _ _ _ _)]; exact hqw.1
  · by_cases h0 : t = delIdx0 pre suf α (negRoot P α)
    · subst h0; rw [getElem_delIdx0_fin, delIdx0_castSucc, delIdx0_succ, hv0]
      by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          d.1.1.1 (delVtx0 pre suf α (negRoot P α))
      · rw [delInvVtx_v1_of_eq P hp1]; right; refine ⟨rfl, ?_⟩
        by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
            d.1.1.1 (delVtx1 pre suf α (negRoot P α))
        · exact qbgEdge_of_mem_support P b _ (subcase12_facts P b d hp1 hp2).1
        · have hst := (delPair_step1 P b hd.1 hp2).2; rwa [hp1] at hst
      · exact Or.inl (delInvVtx_v1_of_ne P hp1)
    · by_cases h1 : t = delIdx1 pre suf α (negRoot P α)
      · subst h1
        rw [getElem_delIdx1_fin, delIdx1_castSucc, delIdx1_succ, ofIdx_negRoot, hv2,
          weylGroupToPerm_negRoot, posRootAbs_negRoot]
        by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
            d.1.1.1 (delVtx0 pre suf α (negRoot P α))
        · rw [delInvVtx_v1_of_eq P hp1]
          by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
              d.1.1.1 (delVtx1 pre suf α (negRoot P α))
          · right; refine ⟨by rw [hp2, hp1]; exact (ofIdx_mul_ofIdx_mul P α _).symm, ?_⟩
            rw [weylGroupToPerm_inv_ofIdx_mul, posRootAbs_negRoot]
            exact qbgEdge_of_mem_support P b _ (subcase12_facts P b d hp1 hp2).1
          · left; have hst := (delPair_step1 P b hd.1 hp2).1; rwa [hp1] at hst
        · rw [delInvVtx_v1_of_ne P hp1]; have hst0 := delPair_step0 P b hd.1 hp1
          by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
              d.1.1.1 (delVtx1 pre suf α (negRoot P α))
          · exact Or.inr ⟨hp2.trans hst0.1, hst0.2⟩
          · left; rw [(delPair_step1 P b hd.1 hp2).1, hst0.1, ofIdx_mul_ofIdx_mul]
      · obtain ⟨j, rfl⟩ := exists_delEmbed_of_ne pre suf α (negRoot P α) h0 h1
        rw [delInvVtx_eq_of_ne P d.1.1.1 (delEmbed_castSucc_ne_delVtx1 _ _ _ _ j),
          delInvVtx_eq_of_ne P d.1.1.1 (delEmbed_succ_ne_delVtx1 _ _ _ _ j)]
        exact hqw.2 (delEmbed pre suf α (negRoot P α) j)
  · by_cases h0 : t = delIdx0 pre suf α (negRoot P α)
    · subst h0; dsimp only [delInvBool]
      by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          d.1.1.1 (delVtx0 pre suf α (negRoot P α))
      · by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
            d.1.1.1 (delVtx1 pre suf α (negRoot P α))
        · rw [ite_eq_left hp1, ite_eq_left hp2, setPairBool_i0]
        · rw [ite_eq_left hp1, ite_eq_right hp2, setPairBool_i0]
      · have hv1 := delInvVtx_v1_of_ne P hp1; have hst0 := delPair_step0 P b hd.1 hp1
        by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
            d.1.1.1 (delVtx1 pre suf α (negRoot P α))
        · rw [ite_eq_right hp1, ite_eq_left hp2, setPairBool_i0]
          apply hd.2 (delIdx1 pre suf α (negRoot P α)); intro hmem; apply ht
          rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hp2, hst0.1,
            weylGroupToPerm_inv_ofIdx_mul_negRoot] at hmem
          rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hv0, hv1]
          exact ⟨rfl, hmem.2⟩
        · rw [ite_eq_right hp1, ite_eq_right hp2, setPairBool_i0]
          have hβ := case4_mem_support P b hd.1 hp1 hp2
          by_cases hpos : b.IsPos
              (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)
          · simp only [@decide_eq_true _ (Classical.propDecidable _) hpos, Bool.not_true]
          · exfalso; apply ht
            rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hv0, hv1]
            exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isNeg P b hpos] at hβ⟩
    · by_cases h1 : t = delIdx1 pre suf α (negRoot P α)
      · subst h1; dsimp only [delInvBool]
        by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
            d.1.1.1 (delVtx0 pre suf α (negRoot P α))
        · by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
              d.1.1.1 (delVtx1 pre suf α (negRoot P α))
          · rw [ite_eq_left hp1, ite_eq_left hp2, setPairBool_i1]
          · rw [ite_eq_left hp1, ite_eq_right hp2, setPairBool_i1]
            apply hd.2 (delIdx0 pre suf α (negRoot P α)); intro hmem; apply ht
            have hst1 := (delPair_step1 P b hd.1 hp2).1; rw [hp1] at hst1
            rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hp1] at hmem
            rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hv2,
              delInvVtx_v1_of_eq P hp1, hst1, weylGroupToPerm_inv_ofIdx_mul_negRoot]
            exact ⟨rfl, hmem.2⟩
        · by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
              d.1.1.1 (delVtx1 pre suf α (negRoot P α))
          · rw [ite_eq_right hp1, ite_eq_left hp2, setPairBool_i1]
          · rw [ite_eq_right hp1, ite_eq_right hp2, setPairBool_i1]
            have hβ := case4_mem_support P b hd.1 hp1 hp2
            by_cases hpos : b.IsPos
                (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)
            · exfalso; apply ht
              have hv2u : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
                  d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := by
                rw [(delPair_step1 P b hd.1 hp2).1, (delPair_step0 P b hd.1 hp1).1,
                  ofIdx_mul_ofIdx_mul]
              rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hv2,
                delInvVtx_v1_of_ne P hp1, hv2u, weylGroupToPerm_negRoot, negRoot_negRoot]
              exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isPos P b hpos] at hβ⟩
            · exact @decide_eq_false _ (Classical.propDecidable _) hpos
      · obtain ⟨j, rfl⟩ := exists_delEmbed_of_ne pre suf α (negRoot P α) h0 h1
        rw [delInvBool_embed]; apply hd.2 (delEmbed pre suf α (negRoot P α) j)
        intro hmem; apply ht; rw [mem_staySimpleSet] at hmem ⊢
        rwa [delInvVtx_eq_of_ne P d.1.1.1 (delEmbed_castSucc_ne_delVtx1 _ _ _ _ j),
          delInvVtx_eq_of_ne P d.1.1.1 (delEmbed_succ_ne_delVtx1 _ _ _ _ j)]

private lemma delInv_mem_compl {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    (⟨(delInvVtx P d.1.1.1, delInvBool P b d.1.1.1 d.1.1.2), isDecoratedWalk_delInv P b d⟩ :
      DecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w) ∉ delGoodSet P b pre suf α w := by
  intro hmem
  rw [mem_delGoodSet_del] at hmem
  have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
  have hv0 := delInvVtx_v0 P d.1.1.1
  have hv2 := delInvVtx_v2 P d.1.1.1
  by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx0 pre suf α (negRoot P α))
  · have h1 : delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
        delInvVtx P d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := hmem.1
    rw [delInvVtx_v1_of_eq P hp1, hv0] at h1; exact ofIdx_mul_ne_self P α _ h1
  · by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
        d.1.1.1 (delVtx1 pre suf α (negRoot P α))
    · have h2 : delInvVtx P d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
          delInvVtx P d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := hmem.2.1
      rw [hv2, hv0, hp2, (delPair_step0 P b hd hp1).1] at h2; exact ofIdx_mul_ne_self P α _ h2
    · have hb0 : delInvBool P b d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false :=
        hmem.2.2.1
      have hb1 : delInvBool P b d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false :=
        hmem.2.2.2
      dsimp only [delInvBool] at hb0 hb1
      rw [ite_eq_right hp1, ite_eq_right hp2, setPairBool_i0] at hb0
      rw [ite_eq_right hp1, ite_eq_right hp2, setPairBool_i1] at hb1
      by_cases hpos : b.IsPos (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)
      · rw [@decide_eq_true _ (Classical.propDecidable _) hpos] at hb1; exact nomatch hb1
      · rw [@decide_eq_false _ (Classical.propDecidable _) hpos] at hb0; exact nomatch hb0

/-- Explicit sign-reversing involution `delInv` on `(delGoodSet)ᶜ` pairing stationary decorated
walks with single-step moves across `[α, -α]`, and left-moving walks with right-moving walks. -/
noncomputable def delInv (pre suf : List ι) (α : ι) (w : P.weylGroup) :
    ((delGoodSet P b pre suf α w)ᶜ : Set _) → ((delGoodSet P b pre suf α w)ᶜ : Set _) :=
  fun d ↦ ⟨⟨(delInvVtx P d.1.1.1, delInvBool P b d.1.1.1 d.1.1.2), isDecoratedWalk_delInv P b d⟩,
    delInv_mem_compl P b d⟩

private lemma delInv_fst {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    (delInv P b pre suf α w d).1.1.1 = delInvVtx P d.1.1.1 := rfl

private lemma delInv_snd {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    (delInv P b pre suf α w d).1.1.2 = delInvBool P b d.1.1.1 d.1.1.2 := rfl

private lemma delInv_v0 {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    (delInv P b pre suf α w d).1.1.1 (delVtx0 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := delInvVtx_v0 P d.1.1.1

private lemma delInv_v2 {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    (delInv P b pre suf α w d).1.1.1 (delVtx2 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx2 pre suf α (negRoot P α)) := delInvVtx_v2 P d.1.1.1

private lemma delInv_v1_of_eq {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _))
    (h : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx0 pre suf α (negRoot P α))) :
    (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) =
      RootPairing.weylGroup.ofIdx P α * d.1.1.1 (delVtx0 pre suf α (negRoot P α)) :=
  delInvVtx_v1_of_eq P h

private lemma delInv_v1_of_ne {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _))
    (h : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) ≠
      d.1.1.1 (delVtx0 pre suf α (negRoot P α))) :
    (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx0 pre suf α (negRoot P α)) :=
  delInvVtx_v1_of_ne P h

private lemma delInv_zero {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    (delInv P b pre suf α w d).1.1.1 0 = d.1.1.1 0 :=
  delInvVtx_eq_of_ne P d.1.1.1 (zero_ne_delVtx1 _ _ _ _)

private lemma delInv_castSucc_embed {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) (t : Fin (pre ++ suf).length) :
    (delInv P b pre suf α w d).1.1.1 (delEmbed pre suf α (negRoot P α) t).castSucc =
      d.1.1.1 (delEmbed pre suf α (negRoot P α) t).castSucc :=
  delInvVtx_eq_of_ne P d.1.1.1 (delEmbed_castSucc_ne_delVtx1 _ _ _ _ t)

/-- `delInv` is an involution on `(delGoodSet)ᶜ`. -/
theorem delInv_involutive (pre suf : List ι) (α : ι) (w : P.weylGroup) :
    Function.Involutive (delInv P b pre suf α w) := by
  intro d
  have hd := (isDecoratedWalk_iff P b _ w _ _).mp d.1.2
  have hv0 := delInvVtx_v0 P d.1.1.1
  have hv2 := delInvVtx_v2 P d.1.1.1
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · change delInvVtx P (delInvVtx P d.1.1.1) = d.1.1.1
    by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
        d.1.1.1 (delVtx0 pre suf α (negRoot P α))
    · have hne' : delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) ≠
          delInvVtx P d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := by
        rw [delInvVtx_v1_of_eq P hp1, hv0]; exact ofIdx_mul_ne_self P α _
      rw [delInvVtx, ite_eq_right hne', hv0, delInvVtx, ite_eq_left hp1, setMidVtx, setMidVtx,
        Function.update_idem, ← hp1, Function.update_eq_self]
    · have heq' : delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          delInvVtx P d.1.1.1 (delVtx0 pre suf α (negRoot P α)) :=
        (delInvVtx_v1_of_ne P hp1).trans hv0.symm
      rw [delInvVtx, ite_eq_left heq', hv0, delInvVtx, ite_eq_right hp1, setMidVtx, setMidVtx,
        Function.update_idem, ← (delPair_step0 P b hd.1 hp1).1, Function.update_eq_self]
  · change delInvBool P b (delInvVtx P d.1.1.1) (delInvBool P b d.1.1.1 d.1.1.2) = d.1.1.2
    by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
        d.1.1.1 (delVtx0 pre suf α (negRoot P α))
    · have hv1 := delInvVtx_v1_of_eq P hp1
      have hne' : delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) ≠
          delInvVtx P d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := by
        rw [hv1, hv0]; exact ofIdx_mul_ne_self P α _
      by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
          d.1.1.1 (delVtx1 pre suf α (negRoot P α))
      · have hne2' : delInvVtx P d.1.1.1 (delVtx2 pre suf α (negRoot P α)) ≠
            delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) := by
          rw [hv2, hp2, hp1, hv1]; exact (ofIdx_mul_ne_self P α _).symm
        have hf := subcase12_facts P b d hp1 hp2
        rw [delInvBool, ite_eq_right hne', ite_eq_right hne2', hv0, delInvBool, ite_eq_left hp1,
          ite_eq_left hp2, setPairBool_idem, ← hf.2.1, ← hf.2.2, setPairBool_eq_self]
      · have hst1 := (delPair_step1 P b hd.1 hp2).1; rw [hp1] at hst1
        have heq2' : delInvVtx P d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
            delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) := by rw [hv2, hst1, hv1]
        have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false :=
          hd.2 _ (Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b _ _)
            ((mem_stepSet P).mpr (by simpa [delIdx1_succ, delIdx1_castSucc] using hp2)))
        rw [delInvBool, ite_eq_right hne', ite_eq_left heq2', delInvBool, ite_eq_left hp1,
          ite_eq_right hp2, setPairBool_i1, setPairBool_idem, ← hb1, setPairBool_eq_self]
    · have hv1 := delInvVtx_v1_of_ne P hp1
      have heq' : delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          delInvVtx P d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := hv1.trans hv0.symm
      have hst0 := (delPair_step0 P b hd.1 hp1).1
      have hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false :=
        hd.2 _ (Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b _ _)
          ((mem_stepSet P).mpr (by simpa [delIdx0_succ, delIdx0_castSucc] using hp1)))
      by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
          d.1.1.1 (delVtx1 pre suf α (negRoot P α))
      · have hne2' : delInvVtx P d.1.1.1 (delVtx2 pre suf α (negRoot P α)) ≠
            delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) := by
          rw [hv2, hp2, hst0, hv1]; exact ofIdx_mul_ne_self P α _
        rw [delInvBool, ite_eq_left heq', ite_eq_right hne2', delInvBool, ite_eq_right hp1,
          ite_eq_left hp2, setPairBool_i0, setPairBool_idem, ← hb0, setPairBool_eq_self]
      · have hst1 := (delPair_step1 P b hd.1 hp2).1
        have heq2' : delInvVtx P d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
            delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) := by
          rw [hv2, hst1, hst0, ofIdx_mul_ofIdx_mul, hv1]
        have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false :=
          hd.2 _ (Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b _ _)
            ((mem_stepSet P).mpr (by simpa [delIdx1_succ, delIdx1_castSucc] using hp2)))
        rw [delInvBool, ite_eq_left heq', ite_eq_left heq2', delInvBool, ite_eq_right hp1,
          ite_eq_right hp2, setPairBool_idem]
        have hself := setPairBool_eq_self pre suf α (negRoot P α) d.1.1.2
        rwa [hb0, hb1] at hself

private lemma delInv_rel_of_subcase12_and_case2 {pre suf : List ι} {α : ι} {w : P.weylGroup}
    {A : Type*} (R : A → A → Prop) (hR : ∀ {x y}, R x y → R y x)
    (F : ((delGoodSet P b pre suf α w)ᶜ : Set _) → A)
    (h12 : ∀ d : ((delGoodSet P b pre suf α w)ᶜ : Set _),
      d.1.1.1 (delVtx1 pre suf α (negRoot P α)) = d.1.1.1 (delVtx0 pre suf α (negRoot P α)) →
      d.1.1.1 (delVtx2 pre suf α (negRoot P α)) = d.1.1.1 (delVtx1 pre suf α (negRoot P α)) →
      R (F (delInv P b pre suf α w d)) (F d))
    (h2 : ∀ d : ((delGoodSet P b pre suf α w)ᶜ : Set _),
      d.1.1.1 (delVtx1 pre suf α (negRoot P α)) ≠ d.1.1.1 (delVtx0 pre suf α (negRoot P α)) →
      d.1.1.1 (delVtx2 pre suf α (negRoot P α)) = d.1.1.1 (delVtx1 pre suf α (negRoot P α)) →
      R (F (delInv P b pre suf α w d)) (F d))
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    R (F (delInv P b pre suf α w d)) (F d) := by
  have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
  have hv0 : (delInv P b pre suf α w d).1.1.1 (delVtx0 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx0 pre suf α (negRoot P α)) :=
    delInvVtx_eq_of_ne P d.1.1.1 (delVtx0_ne_delVtx1 _ _ _ _)
  have hv2 : (delInv P b pre suf α w d).1.1.1 (delVtx2 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx2 pre suf α (negRoot P α)) :=
    delInvVtx_eq_of_ne P d.1.1.1 (delVtx2_ne_delVtx1 _ _ _ _)
  by_cases hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
      d.1.1.1 (delVtx0 pre suf α (negRoot P α))
  · by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
        d.1.1.1 (delVtx1 pre suf α (negRoot P α))
    · exact h12 d hp1 hp2
    · have hv1 : (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          RootPairing.weylGroup.ofIdx P α * d.1.1.1 (delVtx0 pre suf α (negRoot P α)) :=
        delInvVtx_v1_of_eq P hp1
      have hne' : (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) ≠
          (delInv P b pre suf α w d).1.1.1 (delVtx0 pre suf α (negRoot P α)) := by
        rw [hv1, hv0]; exact ofIdx_mul_ne_self P α _
      have heq2' : (delInv P b pre suf α w d).1.1.1 (delVtx2 pre suf α (negRoot P α)) =
          (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) := by
        rw [hv2, (delPair_step1 P b hd hp2).1, hp1, hv1]
      have h := h2 (delInv P b pre suf α w d) hne' heq2'
      rw [delInv_involutive] at h; exact hR h
  · by_cases hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) =
        d.1.1.1 (delVtx1 pre suf α (negRoot P α))
    · exact h2 d hp1 hp2
    · have hv1 : (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          d.1.1.1 (delVtx0 pre suf α (negRoot P α)) := delInvVtx_v1_of_ne P hp1
      have heq1' : (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) =
          (delInv P b pre suf α w d).1.1.1 (delVtx0 pre suf α (negRoot P α)) := hv1.trans hv0.symm
      have heq2' : (delInv P b pre suf α w d).1.1.1 (delVtx2 pre suf α (negRoot P α)) =
          (delInv P b pre suf α w d).1.1.1 (delVtx1 pre suf α (negRoot P α)) := by
        rw [hv2, (delPair_step1 P b hd hp2).1, (delPair_step0 P b hd hp1).1, ofIdx_mul_ofIdx_mul,
          hv1]
      have h := h12 (delInv P b pre suf α w d) heq1' heq2'
      rw [delInv_involutive] at h; exact hR h

private lemma delInv_walkEnd {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    walkEnd P (delInv P b pre suf α w d).1.1.1 = walkEnd P d.1.1.1 := by
  rw [walkEnd_def, walkEnd_def, delInv_fst]
  exact delInvVtx_eq_of_ne P d.1.1.1 (last_ne_delVtx1 _ _ _ _)

private lemma delInv_stepSet_embed_iff {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) (t : Fin (pre ++ suf).length) :
    delEmbed pre suf α (negRoot P α) t ∈ stepSet P _ (delInv P b pre suf α w d).1.1.1 ↔
      delEmbed pre suf α (negRoot P α) t ∈ stepSet P _ d.1.1.1 := by
  simp only [mem_stepSet, delInv_fst,
    delInvVtx_eq_of_ne P _ (delEmbed_castSucc_ne_delVtx1 _ _ _ _ t),
    delInvVtx_eq_of_ne P _ (delEmbed_succ_ne_delVtx1 _ _ _ _ t)]

private lemma delInv_downStepSet_embed_iff {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) (t : Fin (pre ++ suf).length) :
    delEmbed pre suf α (negRoot P α) t ∈ downStepSet P b _ (delInv P b pre suf α w d).1.1.1 ↔
      delEmbed pre suf α (negRoot P α) t ∈ downStepSet P b _ d.1.1.1 := by
  simp only [mem_downStepSet, delInv_fst,
    delInvVtx_eq_of_ne P _ (delEmbed_castSucc_ne_delVtx1 _ _ _ _ t),
    delInvVtx_eq_of_ne P _ (delEmbed_succ_ne_delVtx1 _ _ _ _ t)]

private lemma delInv_staySimpleSet_embed_iff {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) (t : Fin (pre ++ suf).length) :
    delEmbed pre suf α (negRoot P α) t ∈ staySimpleSet P b _ (delInv P b pre suf α w d).1.1.1 ↔
      delEmbed pre suf α (negRoot P α) t ∈ staySimpleSet P b _ d.1.1.1 := by
  simp only [mem_staySimpleSet, delInv_fst,
    delInvVtx_eq_of_ne P _ (delEmbed_castSucc_ne_delVtx1 _ _ _ _ t),
    delInvVtx_eq_of_ne P _ (delEmbed_succ_ne_delVtx1 _ _ _ _ t)]

private lemma delInv_qwtStepMap_embed {A : Type*} [Zero A] (f : ι → A)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) (t : Fin (pre ++ suf).length) :
    qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
        (delEmbed pre suf α (negRoot P α) t) =
      qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delEmbed pre suf α (negRoot P α) t) := by
  rw [qwtStepMap_def, qwtStepMap_def, delInv_downStepSet_embed_iff P b d t,
    delInv_staySimpleSet_embed_iff P b d t, delInv_fst, delInv_snd,
    delInvVtx_eq_of_ne P _ (delEmbed_succ_ne_delVtx1 _ _ _ _ t), delInvBool_embed]

private lemma delInv_subcase12_facts {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _))
    (hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) = d.1.1.1 (delVtx0 pre suf α (negRoot P α)))
    (hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) = d.1.1.1 (delVtx1 pre suf α (negRoot P α))) :
    let u := d.1.1.1 (delVtx0 pre suf α (negRoot P α))
    let β := TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ α)
    delIdx0 pre suf α (negRoot P α) ∉ stepSet P _ d.1.1.1 ∧
    delIdx1 pre suf α (negRoot P α) ∉ stepSet P _ d.1.1.1 ∧
    delIdx0 pre suf α (negRoot P α) ∈ stepSet P _ (delInv P b pre suf α w d).1.1.1 ∧
    delIdx1 pre suf α (negRoot P α) ∈ stepSet P _ (delInv P b pre suf α w d).1.1.1 ∧
    (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) = false ∧
    (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) = false ∧
    (delIdx0 pre suf α (negRoot P α) ∈ downStepSet P b _ (delInv P b pre suf α w d).1.1.1 ↔
        ¬ b.IsPos (P.weylGroupToPerm u β)) ∧
    (delIdx1 pre suf α (negRoot P α) ∈ downStepSet P b _ (delInv P b pre suf α w d).1.1.1 ↔
        b.IsPos (P.weylGroupToPerm u β)) := by
  intro u β
  have hv1 : delInvVtx P d.1.1.1 (delVtx1 pre suf α (negRoot P α)) =
      u * RootPairing.weylGroup.ofIdx P β := by
    rw [delInvVtx_v1_of_eq P hp1, mul_ofIdx_posRootAbs_inv]
  refine ⟨by rw [mem_stepSet, delIdx0_castSucc, delIdx0_succ, not_not]; exact hp1,
    by rw [mem_stepSet, delIdx1_castSucc, delIdx1_succ, not_not]; exact hp2,
    by rw [mem_stepSet, delIdx0_castSucc, delIdx0_succ, delInv_fst, delInvVtx_v0,
        delInvVtx_v1_of_eq P hp1]; exact ofIdx_mul_ne_self P α _,
    by rw [mem_stepSet, delIdx1_castSucc, delIdx1_succ, delInv_fst, delInvVtx_v2,
        delInvVtx_v1_of_eq P hp1, hp2, hp1]; exact (ofIdx_mul_ne_self P α _).symm,
    by rw [delInv_snd, delInvBool, ite_eq_left hp1, ite_eq_left hp2, setPairBool_i0],
    by rw [delInv_snd, delInvBool, ite_eq_left hp1, ite_eq_left hp2, setPairBool_i1],
    by rw [mem_downStepSet, delIdx0_castSucc, delIdx0_succ, delInv_fst, delInvVtx_v0, hv1]
       change (TauCeti.weylCoxeterSystem P b).length (u * RootPairing.weylGroup.ofIdx P β) <
           (TauCeti.weylCoxeterSystem P b).length u ↔ _
       exact (TauCeti.length_mul_ofIdx_lt_length_iff P b u β).trans
         (iff_false_right (not_not.mpr (TauCeti.isPos_posRootAbs P b _))),
    by rw [mem_downStepSet, delIdx1_castSucc, delIdx1_succ, delInv_fst, delInvVtx_v2, hp2, hp1, hv1]
       change (TauCeti.weylCoxeterSystem P b).length u <
           (TauCeti.weylCoxeterSystem P b).length (u * RootPairing.weylGroup.ofIdx P β) ↔ _
       exact (TauCeti.length_lt_length_mul_ofIdx_iff P b u β).trans
         (iff_true_right (TauCeti.isPos_posRootAbs P b _))⟩

private lemma delInv_case2_facts {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _))
    (hp1 : d.1.1.1 (delVtx1 pre suf α (negRoot P α)) ≠ d.1.1.1 (delVtx0 pre suf α (negRoot P α)))
    (hp2 : d.1.1.1 (delVtx2 pre suf α (negRoot P α)) = d.1.1.1 (delVtx1 pre suf α (negRoot P α))) :
    delIdx0 pre suf α (negRoot P α) ∈ stepSet P _ d.1.1.1 ∧
    delIdx1 pre suf α (negRoot P α) ∉ stepSet P _ d.1.1.1 ∧
    delIdx0 pre suf α (negRoot P α) ∉ stepSet P _ (delInv P b pre suf α w d).1.1.1 ∧
    delIdx1 pre suf α (negRoot P α) ∈ stepSet P _ (delInv P b pre suf α w d).1.1.1 ∧
    (delIdx1 pre suf α (negRoot P α) ∈ downStepSet P b _ (delInv P b pre suf α w d).1.1.1 ↔
        delIdx0 pre suf α (negRoot P α) ∈ downStepSet P b _ d.1.1.1) ∧
    (delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _ (delInv P b pre suf α w d).1.1.1 ↔
        delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1) ∧
    (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) =
      d.1.1.2 (delIdx1 pre suf α (negRoot P α)) ∧
    (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) = false ∧
    d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false := by
  have hd := (isDecoratedWalk_iff P b _ w _ _).mp d.1.2
  have hst0 := (delPair_step0 P b hd.1 hp1).1
  refine ⟨(mem_stepSet P).mpr (by simpa [delIdx0_succ, delIdx0_castSucc] using hp1),
    by rw [mem_stepSet, delIdx1_castSucc, delIdx1_succ, not_not]; exact hp2,
    by rw [mem_stepSet, delIdx0_castSucc, delIdx0_succ, not_not, delInv_fst, delInvVtx_v0,
        delInvVtx_v1_of_ne P hp1],
    by rw [mem_stepSet, delIdx1_castSucc, delIdx1_succ, delInv_fst, delInvVtx_v2,
        delInvVtx_v1_of_ne P hp1, hp2]; exact hp1,
    by simp only [mem_downStepSet, delIdx1_castSucc, delIdx1_succ, delIdx0_castSucc, delIdx0_succ,
        delInv_fst, delInvVtx_v1_of_ne P hp1, delInvVtx_v2, hp2],
    by rw [mem_staySimpleSet, mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, delIdx1_castSucc,
        delIdx1_succ, getElem_delIdx0_fin, getElem_delIdx1_fin, delInv_fst, delInvVtx_v0,
        delInvVtx_v1_of_ne P hp1, hp2, hst0, weylGroupToPerm_inv_ofIdx_mul_negRoot]
       simp only [true_and],
    by rw [delInv_snd, delInvBool, ite_eq_right hp1, ite_eq_left hp2, setPairBool_i0],
    by rw [delInv_snd, delInvBool, ite_eq_right hp1, ite_eq_left hp2, setPairBool_i1],
    hd.2 _ (Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b _ _)
      ((mem_stepSet P).mpr (by simpa [delIdx0_succ, delIdx0_castSucc] using hp1)))⟩

private lemma delInv_walkSign {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    walkSign P b _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 =
      -walkSign P b _ d.1.1.1 d.1.1.2 := by
  refine delInv_rel_of_subcase12_and_case2 P b (fun x y : ℤ ↦ x = -y) (fun h ↦ by linarith)
    (fun d ↦ walkSign P b _ d.1.1.1 d.1.1.2) (fun d hp1 hp2 ↦ ?_) (fun d hp1 hp2 ↦ ?_) d
  · have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
    have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
    rw [walkSign_eq_prod P b hfd, walkSign_eq_prod P b hd]
    refine prod_eq_neg_of_del_pair pre suf α (negRoot P α) _ _ (fun t ↦ walkSignFactor_congr P b
      (delInv_stepSet_embed_iff P b d t) (delInv_staySimpleSet_embed_iff P b d t)
      (delInvVtx_eq_of_ne P _ (delEmbed_castSucc_ne_delVtx1 _ _ _ _ t)) rfl
      (delInvBool_embed P b _ _ t)) ?_
    obtain ⟨hβ, hb0_eq, hb1_eq⟩ := subcase12_facts P b d hp1 hp2
    obtain ⟨hns0, hns1, hs0', hs1', hbc0, hbc1, _, _⟩ := delInv_subcase12_facts P b d hp1 hp2
    rw [walkSignFactor_def, walkSignFactor_def, walkSignFactor_def, walkSignFactor_def,
      delIdx0_castSucc, delIdx1_castSucc, getElem_delIdx0_fin, getElem_delIdx1_fin,
      delInv_v0 P b d, delInv_v1_of_eq P b d hp1, weylGroupToPerm_inv_ofIdx_mul_negRoot]
    by_cases hpos : b.IsPos (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)
    · have hst1 : delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
        rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hp2, hp1,
          weylGroupToPerm_negRoot, negRoot_negRoot]
        exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isPos P b hpos] at hβ⟩
      rw [@decide_eq_true _ (Classical.propDecidable _) hpos] at hb0_eq hb1_eq
      simp only [hs0', hs1', hns0, hns1, hpos, hst1, hb0_eq, hb1_eq,
        Bool.not_true, Bool.false_eq_true, true_and, false_and, and_false, ↓reduceIte]
      norm_num
    · have hst0 : delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
        rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hp1]
        exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isNeg P b hpos] at hβ⟩
      rw [@decide_eq_false _ (Classical.propDecidable _) hpos] at hb0_eq hb1_eq
      simp only [hs0', hs1', hns0, hns1, hpos, hst0, hb0_eq, hb1_eq, hbc0, hbc1,
        Bool.not_false, Bool.false_eq_true, true_and, false_and, and_false, ↓reduceIte]
      norm_num
  · have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
    have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
    rw [walkSign_eq_prod P b hfd, walkSign_eq_prod P b hd]
    refine prod_eq_neg_of_del_pair pre suf α (negRoot P α) _ _ (fun t ↦ walkSignFactor_congr P b
      (delInv_stepSet_embed_iff P b d t) (delInv_staySimpleSet_embed_iff P b d t)
      (delInvVtx_eq_of_ne P _ (delEmbed_castSucc_ne_delVtx1 _ _ _ _ t)) rfl
      (delInvBool_embed P b _ _ t)) ?_
    obtain ⟨hs0, hns1, hns0', hs1', _, hstay_iff, hbc0, hbc1, hbb0⟩ :=
      delInv_case2_facts P b d hp1 hp2
    have hf0 : walkSignFactor P b _ (delInv P b pre suf α w d).1.1.1
        (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) =
        walkSignFactor P b _ d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)) := by
      rw [walkSignFactor_def, walkSignFactor_def]
      simp only [hns0', hns1, hstay_iff, hbc0, false_and, ↓reduceIte]
      split_ifs <;> rfl
    have hf1 : walkSignFactor P b _ (delInv P b pre suf α w d).1.1.1
        (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) =
        -walkSignFactor P b _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) := by
      rw [walkSignFactor_def, walkSignFactor_def, delIdx1_castSucc, delIdx0_castSucc,
        getElem_delIdx1_fin, getElem_delIdx0_fin, delInv_v1_of_ne P b d hp1,
        weylGroupToPerm_negRoot, isPos_negRoot_iff]
      simp only [hs1', hs0, hbc1, hbb0, true_and, and_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp_all
    rw [hf0, hf1]; ring

private lemma delInv_qwtStepMap_pair_sum {A : Type*} [AddCommMonoid A] (f : ι → A)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
        (delIdx0 pre suf α (negRoot P α)) +
      qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
        (delIdx1 pre suf α (negRoot P α)) =
    qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) +
      qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)) := by
  refine delInv_rel_of_subcase12_and_case2 P b Eq (fun h ↦ h.symm)
    (fun d ↦ qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) +
      qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)))
    (fun d hp1 hp2 ↦ ?_) (fun d hp1 hp2 ↦ ?_) d
  · obtain ⟨hβ, hb0_eq, hb1_eq⟩ := subcase12_facts P b d hp1 hp2
    obtain ⟨hns0, hns1, _, _, hbc0, hbc1, hd0', hd1'⟩ := delInv_subcase12_facts P b d hp1 hp2
    have hnd0 : delIdx0 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
      fun h ↦ hns0 (downStepSet_subset_stepSet P b _ _ h)
    have hnd1 : delIdx1 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
      fun h ↦ hns1 (downStepSet_subset_stepSet P b _ _ h)
    have hL : qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
          (delIdx0 pre suf α (negRoot P α)) +
        qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
          (delIdx1 pre suf α (negRoot P α)) =
        f (TauCeti.posRootAbs P b
          (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)) := by
      rw [qwtStepMap_def, qwtStepMap_def, delIdx0_succ, delIdx1_succ, getElem_delIdx0_fin,
        getElem_delIdx1_fin, hbc0, hbc1]
      by_cases hu : b.IsPos (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))
          (TauCeti.posRootAbs P b
            (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)))
      · rw [ite_eq_right (mt hd0'.mp (not_not.mpr hu)), ite_eq_left (hd1'.mpr hu)]
        simp only [and_false, ↓reduceIte, zero_add, delInv_fst, delInvVtx_v2, hp2, hp1,
          weylGroupToPerm_negRoot, posRootAbs_negRoot, Bool.false_eq_true]
      · rw [ite_eq_left (hd0'.mpr hu), ite_eq_right (mt hd1'.mp hu)]
        simp only [and_false, ↓reduceIte, add_zero, delInv_fst, delInvVtx_v1_of_eq P hp1,
          weylGroupToPerm_inv_ofIdx_mul, posRootAbs_negRoot, Bool.false_eq_true]
    rw [hL, qwtStepMap_def, qwtStepMap_def, delIdx0_succ, delIdx1_succ, getElem_delIdx0_fin,
      getElem_delIdx1_fin]
    by_cases hpos : b.IsPos (P.weylGroupToPerm (d.1.1.1 (delVtx0 pre suf α (negRoot P α)))⁻¹ α)
    · have hst1 : delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
        rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hp2, hp1,
          weylGroupToPerm_negRoot, negRoot_negRoot]
        exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isPos P b hpos] at hβ⟩
      rw [@decide_eq_true _ (Classical.propDecidable _) hpos] at hb0_eq hb1_eq
      simp only [hnd0, hnd1, hb0_eq, hb1_eq, hst1, Bool.not_true, and_false, and_true, ↓reduceIte,
        zero_add, hp2, hp1, weylGroupToPerm_negRoot, negRoot_negRoot,
        TauCeti.posRootAbs_of_isPos P b hpos, Bool.false_eq_true]
    · have hst0 : delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
        rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hp1]
        exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isNeg P b hpos] at hβ⟩
      rw [@decide_eq_false _ (Classical.propDecidable _) hpos] at hb0_eq hb1_eq
      simp only [hnd0, hnd1, hb0_eq, hb1_eq, hst0, Bool.not_false, and_false, and_true, ↓reduceIte,
        add_zero, hp1, TauCeti.posRootAbs_of_isNeg P b hpos, Bool.false_eq_true]
  · obtain ⟨_, hns1, hns0', _, hdown_iff, hstay_iff, hbc0, hbc1, hbb0⟩ :=
      delInv_case2_facts P b d hp1 hp2
    have hst0 := (delPair_step0 P b ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1 hp1).1
    have hnd0' : delIdx0 pre suf α (negRoot P α) ∉ downStepSet P b _
        (delInv P b pre suf α w d).1.1.1 := fun h ↦ hns0' (downStepSet_subset_stepSet P b _ _ h)
    have hnd1 : delIdx1 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
      fun h ↦ hns1 (downStepSet_subset_stepSet P b _ _ h)
    have h01 : qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
          (delIdx0 pre suf α (negRoot P α)) =
        qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)) := by
      rw [qwtStepMap_def, qwtStepMap_def, ite_eq_right hnd0', ite_eq_right hnd1, delIdx0_succ,
        delIdx1_succ, getElem_delIdx0_fin, getElem_delIdx1_fin, delInv_v1_of_ne P b d hp1, hp2,
        hst0, weylGroupToPerm_inv_ofIdx_mul_negRoot]
      by_cases hst : delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 ∧
          d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = true
      · have hst' : delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _
            (delInv P b pre suf α w d).1.1.1 ∧
            (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) = true :=
          ⟨hstay_iff.mpr hst.1, hbc0.trans hst.2⟩
        rw [ite_eq_left hst', ite_eq_left hst]
      · have hst' : ¬ (delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _
            (delInv P b pre suf α w d).1.1.1 ∧
            (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) = true) :=
          fun h ↦ hst ⟨hstay_iff.mp h.1, hbc0.symm.trans h.2⟩
        rw [ite_eq_right hst', ite_eq_right hst]
    have h10 : qwtStepMap P b f _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2
          (delIdx1 pre suf α (negRoot P α)) =
        qwtStepMap P b f _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) := by
      rw [qwtStepMap_def, qwtStepMap_def, delIdx1_succ, delIdx0_succ, getElem_delIdx1_fin,
        getElem_delIdx0_fin, hbc1, hbb0, delInv_v2 P b d, hp2, weylGroupToPerm_negRoot,
        posRootAbs_negRoot]
      by_cases hd0 : delIdx0 pre suf α (negRoot P α) ∈ downStepSet P b _ d.1.1.1
      · simp only [hdown_iff, hd0, ↓reduceIte]
      · simp only [hdown_iff, hd0, and_false, ↓reduceIte, Bool.false_eq_true]
    rw [h01, h10, add_comm]

private lemma delInv_qwt {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    qwt P b _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 =
      qwt P b _ d.1.1.1 d.1.1.2 := by
  rw [qwt_eq_sum, qwt_eq_sum]; simp only [qwtStep_eq_map]
  exact sum_eq_of_del_pair pre suf α (negRoot P α) _ _
    (fun t ↦ delInv_qwtStepMap_embed P b P.root d t) (delInv_qwtStepMap_pair_sum P b P.root d)

private lemma delInv_qwtCoroot {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    qwtCoroot P b _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 =
      qwtCoroot P b _ d.1.1.1 d.1.1.2 := by
  rw [qwtCoroot_eq_sum, qwtCoroot_eq_sum]; simp only [qwtCorootStep_eq_map]
  exact sum_eq_of_del_pair pre suf α (negRoot P α) _ _
    (fun t ↦ delInv_qwtStepMap_embed P b P.coroot d t) (delInv_qwtStepMap_pair_sum P b P.coroot d)

private lemma delInv_qwtCorootPrefix_eq {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) {k : ℕ}
    (hk : k ≤ pre.length ∨ pre.length + 2 ≤ k) :
    qwtCorootPrefix P b _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 k =
      qwtCorootPrefix P b _ d.1.1.1 d.1.1.2 k := by
  classical
  rw [qwtCorootPrefix_def, qwtCorootPrefix_def, Finset.sum_filter, Finset.sum_filter]
  refine sum_eq_of_del_pair pre suf α (negRoot P α) _ _ (fun t ↦ by
    simp only [qwtCorootStep_eq_map, delInv_qwtStepMap_embed P b P.coroot d t]) ?_
  rcases hk with hle | hge
  · have h0 : ¬ (pre.length < k) := by omega
    have h1 : ¬ (pre.length + 1 < k) := by omega
    simp [delIdx0_val, delIdx1_val, h0, h1]
  · have h0 : (delIdx0 pre suf α (negRoot P α)).1 < k := by rw [delIdx0_val]; omega
    have h1 : (delIdx1 pre suf α (negRoot P α)).1 < k := by rw [delIdx1_val]; omega
    simp only [h0, h1, ↓reduceIte, qwtCorootStep_eq_map]
    exact delInv_qwtStepMap_pair_sum P b P.coroot d

end InvolutionCore

section InvolutionWeightDeg

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma delInv_wtStep_embed {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) (t : Fin (pre ++ suf).length) :
    wtStep P b lam _ (delInv P b pre suf α w d).1.1.1 (delEmbed pre suf α (negRoot P α) t) =
      wtStep P b lam _ d.1.1.1 (delEmbed pre suf α (negRoot P α) t) := by
  have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
  have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
  rw [wtStep_eq P b hfd hlam, wtStep_eq P b hd hlam, delInv_stepSet_embed_iff P b d t,
    delInv_castSucc_embed P b d t]

variable [Archimedean R] [P.IsIrreducible]

private lemma delInv_walkWt {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    walkWt P b lam _ (delInv P b pre suf α w d).1.1.1 = walkWt P b lam _ d.1.1.1 := by
  have hcol : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
        (delIdx1 pre suf α (negRoot P α)).1]'(by
          rw [AlcovePath.length_alcoveStepCoLevels]; exact Fin.isLt _) =
      -(AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
        (delIdx0 pre suf α (negRoot P α)).1]'(by
          rw [AlcovePath.length_alcoveStepCoLevels]; exact Fin.isLt _) := by
    simpa only [delIdx1_val, delIdx0_val] using getElem_alcoveStepCoLevels_deletion_pair P b hlam hΓ
  refine delInv_rel_of_subcase12_and_case2 P b Eq (fun h ↦ h.symm)
    (fun d ↦ walkWt P b lam _ d.1.1.1) (fun d hp1 hp2 ↦ ?_) (fun d hp1 hp2 ↦ ?_) d
  · have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
    have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
    obtain ⟨hns0, hns1, hs0', hs1', _, _, _, _⟩ := delInv_subcase12_facts P b d hp1 hp2
    rw [walkWt_eq_sum, walkWt_eq_sum, delInv_zero P b d]
    congr 1
    refine sum_eq_of_del_pair pre suf α (negRoot P α) _ _ (delInv_wtStep_embed P b hlam d) ?_
    rw [wtStep_eq P b hfd hlam, wtStep_eq P b hfd hlam,
      wtStep_eq P b hd hlam, wtStep_eq P b hd hlam,
      ite_eq_left hs0', ite_eq_left hs1', ite_eq_right hns0, ite_eq_right hns1,
      delIdx0_castSucc, delIdx1_castSucc, getElem_delIdx0_fin, getElem_delIdx1_fin,
      delInv_v0 P b d, delInv_v1_of_eq P b d hp1, weylGroupToPerm_inv_ofIdx_mul_negRoot,
      hcol, neg_neg, add_zero, neg_zsmul, neg_add_cancel]
  · have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
    have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
    obtain ⟨hs0, hns1, hns0', hs1', _, _, _, _, _⟩ := delInv_case2_facts P b d hp1 hp2
    rw [walkWt_eq_sum, walkWt_eq_sum, delInv_zero P b d]
    congr 1
    refine sum_eq_of_del_pair pre suf α (negRoot P α) _ _ (delInv_wtStep_embed P b hlam d) ?_
    rw [wtStep_eq P b hfd hlam, wtStep_eq P b hfd hlam,
      wtStep_eq P b hd hlam, wtStep_eq P b hd hlam,
      ite_eq_right hns0', ite_eq_left hs1', ite_eq_left hs0, ite_eq_right hns1,
      delIdx0_castSucc, delIdx1_castSucc, getElem_delIdx0_fin, getElem_delIdx1_fin,
      delInv_v1_of_ne P b d hp1, weylGroupToPerm_negRoot, root_negRoot,
      hcol, neg_neg, zero_add, add_zero, smul_neg, neg_zsmul]

private lemma delInv_walkDeg {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (d : ((delGoodSet P b pre suf α w)ᶜ : Set _)) :
    walkDeg P b lam _ (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 =
      walkDeg P b lam _ d.1.1.1 d.1.1.2 := by
  have hcol := getElem_alcoveStepCoLevels_deletion_pair P b hlam hΓ
  refine delInv_rel_of_subcase12_and_case2 P b Eq (fun h ↦ h.symm)
    (fun d ↦ walkDeg P b lam _ d.1.1.1 d.1.1.2) (fun d hp1 hp2 ↦ ?_) (fun d hp1 hp2 ↦ ?_) d
  · rw [walkDeg_def, walkDeg_def, delInv_qwt P b d, delInv_qwtCoroot P b d]; congr 1
    rw [walkDeg'_eq_sum, walkDeg'_eq_sum]
    refine sum_eq_of_del_pair pre suf α (negRoot P α) _ _ (fun t ↦ walkDeg'Term_congr P b
      (delInv_wtStep_embed P b hlam d t)
      (delInv_qwtCorootPrefix_eq P b d (by rw [delEmbed_val]; split_ifs <;> omega))
      (delInv_downStepSet_embed_iff P b d t) (delInv_staySimpleSet_embed_iff P b d t)
      rfl (delInvBool_embed P b _ _ t) rfl) ?_
    have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
    have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
    obtain ⟨hβ, hb0_eq, hb1_eq⟩ := subcase12_facts P b d hp1 hp2
    obtain ⟨hns0, hns1, hs0', hs1', hbc0, hbc1, hd0', hd1'⟩ := delInv_subcase12_facts P b d hp1 hp2
    have hnd0 : delIdx0 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
      fun h ↦ hns0 (downStepSet_subset_stepSet P b _ _ h)
    have hnd1 : delIdx1 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
      fun h ↦ hns1 (downStepSet_subset_stepSet P b _ _ h)
    set u := d.1.1.1 (delVtx0 pre suf α (negRoot P α))
    set γ := P.weylGroupToPerm u⁻¹ α
    set l₀ := (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
      pre.length]'(by simp)
    have hcol0 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
        (delIdx0 pre suf α (negRoot P α)).1]'(by
          rw [AlcovePath.length_alcoveStepCoLevels]; exact Fin.isLt _) = l₀ := by
      simp only [delIdx0_val, l₀]
    have hcol1 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
        (delIdx1 pre suf α (negRoot P α)).1]'(by
          rw [AlcovePath.length_alcoveStepCoLevels]; exact Fin.isLt _) = -l₀ := by
      simpa only [delIdx1_val, l₀] using hcol
    have hwt0' : wtStep P b lam _ (delInv P b pre suf α w d).1.1.1
        (delIdx0 pre suf α (negRoot P α)) = (-l₀) • P.root γ := by
      rw [wtStep_eq P b hfd hlam, ite_eq_left hs0', delIdx0_castSucc, getElem_delIdx0_fin,
        delInv_v0 P b d, hcol0]
    have hwt1' : wtStep P b lam _ (delInv P b pre suf α w d).1.1.1
        (delIdx1 pre suf α (negRoot P α)) = l₀ • P.root γ := by
      rw [wtStep_eq P b hfd hlam, ite_eq_left hs1', delIdx1_castSucc, getElem_delIdx1_fin,
        delInv_v1_of_eq P b d hp1, weylGroupToPerm_inv_ofIdx_mul_negRoot, hcol1, neg_neg]
    have hwt0 : wtStep P b lam _ d.1.1.1 (delIdx0 pre suf α (negRoot P α)) = 0 := by
      rw [wtStep_eq P b hd hlam, ite_eq_right hns0]
    have hwt1 : wtStep P b lam _ d.1.1.1 (delIdx1 pre suf α (negRoot P α)) = 0 := by
      rw [wtStep_eq P b hd hlam, ite_eq_right hns1]
    have hpair_tel : intPairing P ((-l₀) • P.root γ) (qwtCorootPrefix P b _
          (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 (pre.length + 1)) +
        intPairing P (l₀ • P.root γ) (qwtCorootPrefix P b _
          (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 (pre.length + 2)) =
        l₀ * intPairing P (P.root γ) (qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
          (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α))) := by
      have hrm := P.root_mem_weightLattice γ
      have hqm := qwtCorootPrefix_mem_corootSpan P b _ (delInv P b pre suf α w d).1.1.1
        (delInv P b pre suf α w d).1.1.2 (pre.length + 1)
      have hcm := qwtCorootStep_mem_corootSpan P b _ (delInv P b pre suf α w d).1.1.1
        (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α))
      rw [qwtCorootPrefix_succ P b _ _ _ (by simp : pre.length + 1 < _),
        show (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, negRoot P α] ++ suf).length) =
          delIdx1 pre suf α (negRoot P α) from Fin.ext (by simp),
        intPairing_zsmul_left P (-l₀) hrm hqm,
        intPairing_zsmul_left P l₀ hrm (Submodule.add_mem _ hqm hcm),
        intPairing_add_right P hrm hqm hcm]; ring
    have hcanc : P.weylGroupToPerm u γ = α := by
      dsimp only [γ]; rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [walkDeg'Term_def, walkDeg'Term_def, walkDeg'Term_def, walkDeg'Term_def,
      hwt0', hwt1', hwt0, hwt1, intPairing_zero_left, intPairing_zero_left,
      getElem_delIdx0_fin, getElem_delIdx1_fin, rootSign_negRoot, hbc0, hbc1, hcol0, hcol1,
      show (delIdx0 pre suf α (negRoot P α)).1 + 1 = pre.length + 1 by simp,
      show (delIdx1 pre suf α (negRoot P α)).1 + 1 = pre.length + 2 by simp]
    have hdown_sum : (@ite ℤ (delIdx0 pre suf α (negRoot P α) ∈
          downStepSet P b _ (delInv P b pre suf α w d).1.1.1) (Classical.propDecidable _)
          (rootSign P b α * l₀) 0) +
        (@ite ℤ (delIdx1 pre suf α (negRoot P α) ∈
          downStepSet P b _ (delInv P b pre suf α w d).1.1.1) (Classical.propDecidable _)
          (-rootSign P b α * -l₀) 0) = rootSign P b α * l₀ := by
      by_cases hu : b.IsPos (P.weylGroupToPerm u (TauCeti.posRootAbs P b γ))
      · rw [ite_eq_right (mt hd0'.mp (not_not.mpr hu)), ite_eq_left (hd1'.mpr hu)]; ring
      · rw [ite_eq_left (hd0'.mpr hu), ite_eq_right (mt hd1'.mp hu)]; ring
    have hL : (intPairing P ((-l₀) • P.root γ) (qwtCorootPrefix P b _
          (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 (pre.length + 1)) -
        (@ite ℤ (delIdx0 pre suf α (negRoot P α) ∈
          downStepSet P b _ (delInv P b pre suf α w d).1.1.1) (Classical.propDecidable _)
          (rootSign P b α * l₀) 0) - 0) +
        (intPairing P (l₀ • P.root γ) (qwtCorootPrefix P b _
          (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 (pre.length + 2)) -
        (@ite ℤ (delIdx1 pre suf α (negRoot P α) ∈
          downStepSet P b _ (delInv P b pre suf α w d).1.1.1) (Classical.propDecidable _)
          (-rootSign P b α * -l₀) 0) - 0) =
        l₀ * intPairing P (P.root γ) (qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
          (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α))) -
        rootSign P b α * l₀ := by linarith [hpair_tel, hdown_sum]
    simp only [and_false, ↓reduceIte, hnd0, hnd1, Bool.false_eq_true]
    rw [hL]
    by_cases hpos : b.IsPos γ
    · have hst1 : delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
        rw [mem_staySimpleSet, delIdx1_castSucc, delIdx1_succ, getElem_delIdx1_fin, hp2, hp1,
          weylGroupToPerm_negRoot, negRoot_negRoot]
        exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isPos P b hpos] at hβ⟩
      rw [@decide_eq_true _ (Classical.propDecidable _) hpos] at hb0_eq hb1_eq
      have hu_eq : P.weylGroupToPerm u (TauCeti.posRootAbs P b γ) = α := by
        rw [TauCeti.posRootAbs_of_isPos P b hpos, hcanc]
      by_cases hα : b.IsPos α
      · have hc1 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
            (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) = P.coroot γ := by
          rw [qwtCorootStep_def, ite_eq_left (hd1'.mpr (hu_eq ▸ hα)), delIdx1_succ,
            getElem_delIdx1_fin, delInv_v2 P b d, hp2, hp1, weylGroupToPerm_negRoot,
            posRootAbs_negRoot, TauCeti.posRootAbs_of_isPos P b hpos]
        rw [hc1, intPairing_root_coroot, P.pairingIn_same, rootSign_of_isPos P b hα]
        simp only [hb0_eq, hb1_eq, hst1, Bool.not_true, and_false, and_true, ↓reduceIte,
          Bool.false_eq_true]; ring
      · have hc1 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
            (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) = 0 := by
          rw [qwtCorootStep_def, ite_eq_right (fun h ↦ hα (hu_eq ▸ hd1'.mp h)), hbc1]; simp
        rw [hc1, intPairing_zero_right, rootSign_of_isNeg P b hα]
        simp only [hb0_eq, hb1_eq, hst1, Bool.not_true, and_false, and_true, ↓reduceIte,
          Bool.false_eq_true]; ring
    · have hst0 : delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 := by
        rw [mem_staySimpleSet, delIdx0_castSucc, delIdx0_succ, getElem_delIdx0_fin, hp1]
        exact ⟨rfl, by rwa [TauCeti.posRootAbs_of_isNeg P b hpos] at hβ⟩
      rw [@decide_eq_false _ (Classical.propDecidable _) hpos] at hb0_eq hb1_eq
      have hu_eq : P.weylGroupToPerm u (TauCeti.posRootAbs P b γ) = negRoot P α := by
        rw [TauCeti.posRootAbs_of_isNeg P b hpos, weylGroupToPerm_negRoot, hcanc]
      by_cases hα : b.IsPos α
      · have hc1 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
            (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) = 0 := by
          rw [qwtCorootStep_def, ite_eq_right (fun h ↦
            ((isPos_negRoot_iff P b α).mp (hu_eq ▸ hd1'.mp h)) hα), hbc1]; simp
        rw [hc1, intPairing_zero_right, rootSign_of_isPos P b hα]
        simp only [hb0_eq, hb1_eq, hst0, Bool.not_false, and_false, and_true, ↓reduceIte,
          Bool.false_eq_true]; ring
      · have hc1 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
            (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) = -P.coroot γ := by
          rw [qwtCorootStep_def, ite_eq_left (hd1'.mpr (hu_eq ▸ (isPos_negRoot_iff P b α).mpr hα)),
            delIdx1_succ, getElem_delIdx1_fin, delInv_v2 P b d, hp2, hp1,
            weylGroupToPerm_negRoot, posRootAbs_negRoot, TauCeti.posRootAbs_of_isNeg P b hpos,
            coroot_negRoot]
        rw [hc1,
          intPairing_neg_right P (P.root_mem_weightLattice γ) (Submodule.subset_span ⟨γ, rfl⟩),
          intPairing_root_coroot, P.pairingIn_same, rootSign_of_isNeg P b hα]
        simp only [hb0_eq, hb1_eq, hst0, Bool.not_false, and_false, and_true, ↓reduceIte,
          Bool.false_eq_true]; ring
  · rw [walkDeg_def, walkDeg_def, delInv_qwt P b d, delInv_qwtCoroot P b d]; congr 1
    rw [walkDeg'_eq_sum, walkDeg'_eq_sum]
    refine sum_eq_of_del_pair pre suf α (negRoot P α) _ _ (fun t ↦ walkDeg'Term_congr P b
      (delInv_wtStep_embed P b hlam d t)
      (delInv_qwtCorootPrefix_eq P b d (by rw [delEmbed_val]; split_ifs <;> omega))
      (delInv_downStepSet_embed_iff P b d t) (delInv_staySimpleSet_embed_iff P b d t)
      rfl (delInvBool_embed P b _ _ t) rfl) ?_
    have hd := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
    have hfd := ((isDecoratedWalk_iff P b _ w _ _).mp (delInv P b pre suf α w d).1.2).1
    obtain ⟨hs0, hns1, hns0', hs1', hdown_iff, hstay_iff, hbc0, hbc1, hbb0⟩ :=
      delInv_case2_facts P b d hp1 hp2
    have hnd0' : delIdx0 pre suf α (negRoot P α) ∉ downStepSet P b _
        (delInv P b pre suf α w d).1.1.1 := fun h ↦ hns0' (downStepSet_subset_stepSet P b _ _ h)
    have hnd1 : delIdx1 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
      fun h ↦ hns1 (downStepSet_subset_stepSet P b _ _ h)
    set u := d.1.1.1 (delVtx0 pre suf α (negRoot P α))
    set γ := P.weylGroupToPerm u⁻¹ α
    set l₀ := (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
      pre.length]'(by simp)
    have hcol0 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
        (delIdx0 pre suf α (negRoot P α)).1]'(by
          rw [AlcovePath.length_alcoveStepCoLevels]; exact Fin.isLt _) = l₀ := by
      simp only [delIdx0_val, l₀]
    have hcol1 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[
        (delIdx1 pre suf α (negRoot P α)).1]'(by
          rw [AlcovePath.length_alcoveStepCoLevels]; exact Fin.isLt _) = -l₀ := by
      simpa only [delIdx1_val, l₀] using hcol
    have hwt0 : wtStep P b lam _ d.1.1.1 (delIdx0 pre suf α (negRoot P α)) = (-l₀) • P.root γ := by
      rw [wtStep_eq P b hd hlam, ite_eq_left hs0, delIdx0_castSucc, getElem_delIdx0_fin, hcol0]
    have hwt1' : wtStep P b lam _ (delInv P b pre suf α w d).1.1.1
        (delIdx1 pre suf α (negRoot P α)) = (-l₀) • P.root γ := by
      rw [wtStep_eq P b hfd hlam, ite_eq_left hs1', delIdx1_castSucc, getElem_delIdx1_fin,
        delInv_v1_of_ne P b d hp1, weylGroupToPerm_negRoot, root_negRoot,
        hcol1, neg_neg, smul_neg, neg_zsmul]
    have hwt0' : wtStep P b lam _ (delInv P b pre suf α w d).1.1.1
        (delIdx0 pre suf α (negRoot P α)) = 0 := by
      rw [wtStep_eq P b hfd hlam, ite_eq_right hns0']
    have hwt1 : wtStep P b lam _ d.1.1.1 (delIdx1 pre suf α (negRoot P α)) = 0 := by
      rw [wtStep_eq P b hd hlam, ite_eq_right hns1]
    have hpref_fd : qwtCorootPrefix P b _ (delInv P b pre suf α w d).1.1.1
        (delInv P b pre suf α w d).1.1.2 (pre.length + 2) =
        qwtCorootPrefix P b _ d.1.1.1 d.1.1.2 (pre.length + 1) +
        qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
          (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) := by
      have h10 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
            (delInv P b pre suf α w d).1.1.2 (delIdx1 pre suf α (negRoot P α)) =
          qwtCorootStep P b _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) := by
        rw [qwtCorootStep_def, qwtCorootStep_def, delIdx1_succ, delIdx0_succ,
          getElem_delIdx1_fin, getElem_delIdx0_fin, hbc1, hbb0, delInv_v2 P b d, hp2,
          weylGroupToPerm_negRoot, posRootAbs_negRoot]
        by_cases hd0 : delIdx0 pre suf α (negRoot P α) ∈ downStepSet P b _ d.1.1.1
        · simp only [hdown_iff, hd0, ↓reduceIte]
        · simp only [hdown_iff, hd0, and_false, ↓reduceIte, Bool.false_eq_true]
      rw [qwtCorootPrefix_succ P b _ _ _ (by simp : pre.length + 1 < _),
        qwtCorootPrefix_succ P b _ _ _ (by simp : pre.length < _),
        delInv_qwtCorootPrefix_eq P b d (Or.inl le_rfl),
        qwtCorootPrefix_succ P b _ _ _ (by simp : pre.length < _),
        show (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, negRoot P α] ++ suf).length) =
          delIdx1 pre suf α (negRoot P α) from Fin.ext (by simp),
        show (⟨pre.length, by simp⟩ : Fin (pre ++ [α, negRoot P α] ++ suf).length) =
          delIdx0 pre suf α (negRoot P α) from Fin.ext (by simp),
        h10]; abel
    have hpair_diff : intPairing P ((-l₀) • P.root γ) (qwtCorootPrefix P b _
          (delInv P b pre suf α w d).1.1.1 (delInv P b pre suf α w d).1.1.2 (pre.length + 2)) =
        intPairing P ((-l₀) • P.root γ) (qwtCorootPrefix P b _ d.1.1.1 d.1.1.2 (pre.length + 1)) +
        (-l₀) * intPairing P (P.root γ) (qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
          (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α))) := by
      have hrm := P.root_mem_weightLattice γ
      have hqm := qwtCorootPrefix_mem_corootSpan P b _ d.1.1.1 d.1.1.2 (pre.length + 1)
      have hcm := qwtCorootStep_mem_corootSpan P b _ (delInv P b pre suf α w d).1.1.1
        (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α))
      rw [hpref_fd, intPairing_zsmul_left P (-l₀) hrm (Submodule.add_mem _ hqm hcm),
        intPairing_add_right P hrm hqm hcm, intPairing_zsmul_left P (-l₀) hrm hqm]; ring
    rw [walkDeg'Term_def, walkDeg'Term_def, walkDeg'Term_def, walkDeg'Term_def,
      hwt0', hwt1', hwt0, hwt1, intPairing_zero_left, intPairing_zero_left,
      getElem_delIdx0_fin, getElem_delIdx1_fin, rootSign_negRoot, hbc1, hbb0, hcol0, hcol1,
      show (delIdx0 pre suf α (negRoot P α)).1 + 1 = pre.length + 1 by simp,
      show (delIdx1 pre suf α (negRoot P α)).1 + 1 = pre.length + 2 by simp]
    simp only [hnd0', hnd1, and_false, ↓reduceIte, Bool.false_eq_true]
    have hdown_eq : (@ite ℤ (delIdx1 pre suf α (negRoot P α) ∈ downStepSet P b _
          (delInv P b pre suf α w d).1.1.1) (Classical.propDecidable _)
          (-rootSign P b α * -l₀) 0) =
        (@ite ℤ (delIdx0 pre suf α (negRoot P α) ∈ downStepSet P b _ d.1.1.1)
          (Classical.propDecidable _) (rootSign P b α * l₀) 0) := by
      by_cases hd0 : delIdx0 pre suf α (negRoot P α) ∈ downStepSet P b _ d.1.1.1
      · simp only [hdown_iff, hd0, ↓reduceIte]; ring
      · simp only [hdown_iff, hd0, ↓reduceIte]
    rw [hpair_diff, hdown_eq]
    by_cases hst : delIdx0 pre suf α (negRoot P α) ∈ staySimpleSet P b _
        (delInv P b pre suf α w d).1.1.1 ∧
        (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) = true
    · have hc0 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
          (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) = -P.coroot γ := by
        rw [qwtCorootStep_def, ite_eq_right hnd0', ite_eq_left hst, delIdx0_succ,
          getElem_delIdx0_fin, delInv_fst, delInvVtx_v1_of_ne P hp1, coroot_negRoot]
      have hst' : delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 ∧
          d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = true :=
        ⟨hstay_iff.mp hst.1, hbc0.symm.trans hst.2⟩
      rw [ite_eq_left hst, ite_eq_left hst', hc0,
        intPairing_neg_right P (P.root_mem_weightLattice γ) (Submodule.subset_span ⟨γ, rfl⟩),
        intPairing_root_coroot, P.pairingIn_same]; ring
    · have hc0 : qwtCorootStep P b _ (delInv P b pre suf α w d).1.1.1
          (delInv P b pre suf α w d).1.1.2 (delIdx0 pre suf α (negRoot P α)) = 0 := by
        rw [qwtCorootStep_def, ite_eq_right hnd0', ite_eq_right hst]
      have hst' : ¬ (delIdx1 pre suf α (negRoot P α) ∈ staySimpleSet P b _ d.1.1.1 ∧
          d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = true) :=
        fun h ↦ hst ⟨hstay_iff.mpr h.1, hbc0.trans h.2⟩
      rw [ite_eq_right hst, ite_eq_right hst', hc0, intPairing_zero_right]; ring

end InvolutionWeightDeg

end DeletionInvolution

/-! ### Main deletion reduction theorems and `A₂` witness -/

section MainTheorems

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

/-- **Deletion equivalence and canceling involution**: for an alcove path
`Γ = pre ++ [α, -α] ++ suf ∈ AP(λ)` with deletion `Ξ = pre ++ suf`, there exist a subset
`S₁ ⊆ DecoratedWalk P b Γ w`, a bijection `e : S₁ ≃ DecoratedWalk P b Ξ w` preserving all 6 walk
invariants, and an involution `f₁` on `S₁ᶜ` reversing `walkSign` and preserving the remaining 5
invariants. -/
theorem exists_deletion_equiv_and_involution {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf)) (w : P.weylGroup) :
    ∃ (S₁ : Set (DecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w))
      (e : S₁ ≃ DecoratedWalk P b (pre ++ suf) w)
      (f₁ : (S₁ᶜ : Set _) → (S₁ᶜ : Set _)),
      (∀ d : S₁,
        walkSign P b _ (e d).1.1 (e d).1.2 = walkSign P b _ d.1.1.1 d.1.1.2 ∧
        walkEnd P (e d).1.1 = walkEnd P d.1.1.1 ∧
        qwt P b _ (e d).1.1 (e d).1.2 = qwt P b _ d.1.1.1 d.1.1.2 ∧
        qwtCoroot P b _ (e d).1.1 (e d).1.2 = qwtCoroot P b _ d.1.1.1 d.1.1.2 ∧
        walkWt P b lam _ (e d).1.1 = walkWt P b lam _ d.1.1.1 ∧
        walkDeg P b lam _ (e d).1.1 (e d).1.2 = walkDeg P b lam _ d.1.1.1 d.1.1.2) ∧
      Function.Involutive f₁ ∧
      (∀ d : (S₁ᶜ : Set _),
        walkSign P b _ (f₁ d).1.1.1 (f₁ d).1.1.2 = -walkSign P b _ d.1.1.1 d.1.1.2 ∧
        walkEnd P (f₁ d).1.1.1 = walkEnd P d.1.1.1 ∧
        qwt P b _ (f₁ d).1.1.1 (f₁ d).1.1.2 = qwt P b _ d.1.1.1 d.1.1.2 ∧
        qwtCoroot P b _ (f₁ d).1.1.1 (f₁ d).1.1.2 = qwtCoroot P b _ d.1.1.1 d.1.1.2 ∧
        walkWt P b lam _ (f₁ d).1.1.1 = walkWt P b lam _ d.1.1.1 ∧
        walkDeg P b lam _ (f₁ d).1.1.1 (f₁ d).1.1.2 = walkDeg P b lam _ d.1.1.1 d.1.1.2) :=
  ⟨delGoodSet P b pre suf α w, delEquiv P b pre suf α w, delInv P b pre suf α w,
    fun d ↦ ⟨delEquiv_walkSign P b d, delEquiv_walkEnd P b d, delEquiv_qwt P b d,
      delEquiv_qwtCoroot P b d, delEquiv_walkWt P b hlam hΓ d, delEquiv_walkDeg P b hlam hΓ d⟩,
    delInv_involutive P b pre suf α w,
    fun d ↦ ⟨delInv_walkSign P b d, delInv_walkEnd P b d, delInv_qwt P b d,
      delInv_qwtCoroot P b d, delInv_walkWt P b hlam hΓ d, delInv_walkDeg P b hlam hΓ d⟩⟩

/-- Invariance of `walkSum` under deleting an opposite-root pair `[α, -α]` from an alcove path
`pre ++ [α, -α] ++ suf ∈ AP(λ)`. -/
theorem walkSum_eq_of_deletion {lam : M} (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf)) (w : P.weylGroup) :
    walkSum P b lam hlam (pre ++ [α, negRoot P α] ++ suf) w =
      walkSum P b lam hlam (pre ++ suf) w :=
  walkSum_eq_of_bij_and_left_involution P b hlam
    (delGoodSet P b pre suf α w) (delEquiv P b pre suf α w)
    (delEquiv_walkSign P b) (delEquiv_walkEnd P b) (delEquiv_qwt P b) (delEquiv_qwtCoroot P b)
    (delEquiv_walkWt P b hlam hΓ) (delEquiv_walkDeg P b hlam hΓ)
    (delInv P b pre suf α w) (delInv_involutive P b pre suf α w)
    (delInv_walkSign P b) (delInv_walkEnd P b) (delInv_qwt P b) (delInv_qwtCoroot P b)
    (delInv_walkWt P b hlam hΓ) (delInv_walkDeg P b hlam hΓ)

/-- Any deletion step `Γ →_D Ξ` (`AlcovePath.DeletionStep`) on an alcove path `Γ ∈ AP(λ)` leaves
`walkSum` invariant. -/
theorem walkSum_eq_of_deletionStep {lam : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (hD : AlcovePath.DeletionStep P Γ Ξ) (hΓ : AlcovePath.IsAlcovePath P b lam Γ)
    (w : P.weylGroup) :
    walkSum P b lam hlam Γ w = walkSum P b lam hlam Ξ w := by
  cases hD with
  | mk pre suf α => exact walkSum_eq_of_deletion P b hlam hΓ w

end MainTheorems

section Witness

open scoped TauCeti.DynkinType in
/-- Concrete `[Nontrivial]` type `A₂` non-vacuity witness for the deletion reduction: on the valid
alcove path `Γ = [] ++ [-α₀, α₀] ++ [] ∈ AP(0)` with deletion `[]`, both `delGoodSet` and its
complement `(delGoodSet)ᶜ` are nonempty at `w = 1`. -/
theorem exists_delGoodSet_and_compl_typeA_two :
    let ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    let α := negRoot P ((TauCeti.DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩)
    AlcovePath.IsAlcovePath P b 0 ([] ++ [α, negRoot P α] ++ []) ∧
      (delGoodSet P b [] [] α 1).Nonempty ∧
      ((delGoodSet P b [] [] α 1)ᶜ : Set _).Nonempty := by
  dsimp only
  have ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 2).rationalBase ht
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  have hα₀ : α₀ ∈ b.support := (TauCeti.DynkinType.A 2).simpleIndex_mem_support ⟨0, by decide⟩
  have hα₀_flip : α₀ ∈ b.flip.support := by rwa [RootPairing.Base.flip_support]
  let a : Option b.flip.support := some ⟨α₀, hα₀_flip⟩
  let α := negRoot P α₀
  have hΓ_eq : AlcovePath.wordToAlcoveRoots P b [a, a] = [] ++ [α, negRoot P α] ++ [] := by
    rw [AlcovePath.wordToAlcoveRoots_def, AlcovePath.wordToAlcoveRootsFrom_cons,
      AlcovePath.wordToAlcoveRootsFrom_cons, AlcovePath.wordToAlcoveRootsFrom_nil,
      AlcovePath.affRootPerm_one, one_mul, AlcovePath.affRootPerm_affineSimpleRefl,
      AlcovePath.wallNegRoot_some, P.reflectionPerm_reflectionPerm_self]
    rw [List.nil_append, List.append_nil]
    dsimp only [α]
    rw [negRoot_negRoot]
  have hpath : AlcovePath.IsAlcovePath P b 0 ([] ++ [α, negRoot P α] ++ []) := by
    rw [← hΓ_eq]
    exact AlcovePath.isAlcovePath_wordToAlcoveRoots P b (zero_mem _) (by
      rw [AffineCoxeter.affineWordProd_cons, AffineCoxeter.affineWordProd_cons,
        AffineCoxeter.affineWordProd_nil, mul_one, AffineCoxeter.affineSimpleRefl_mul_self,
        AlcovePath.alcoveTranslation_zero])
  have hgood : (delGoodSet P b [] [] α 1).Nonempty :=
    ⟨⟨(fun _ ↦ 1, fun _ ↦ false), (isDecoratedWalk_iff P b _ 1 _ _).mpr
      ⟨(isQuantumWalk_iff P b _ 1 _).mpr ⟨rfl, fun _ ↦ Or.inl rfl⟩, fun _ _ ↦ rfl⟩⟩,
      (mem_delGoodSet P b).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  let ws : Fin (([] ++ [α, negRoot P α] ++ []).length + 1) → P.weylGroup :=
    ![1, RootPairing.weylGroup.ofIdx P α, RootPairing.weylGroup.ofIdx P α]
  have hqw : IsQuantumWalk P b ([] ++ [α, negRoot P α] ++ []) 1 ws := by
    refine (isQuantumWalk_iff P b _ 1 ws).mpr ⟨rfl, fun t ↦ ?_⟩
    fin_cases t
    · right; refine ⟨(mul_one _).symm, ?_⟩
      change TauCeti.QBGEdge P b 1
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (1 : P.weylGroup)⁻¹ α))
      rw [inv_one, map_one, Equiv.Perm.coe_one, id_eq]
      exact qbgEdge_of_mem_support P b 1 (by
        rw [posRootAbs_negRoot, TauCeti.posRootAbs_of_isPos P b (b.isPos_of_mem_support hα₀)]
        exact hα₀)
    · exact Or.inl rfl
  have hcompl : ((delGoodSet P b [] [] α 1)ᶜ : Set _).Nonempty :=
    ⟨⟨(ws, fun _ ↦ false), (isDecoratedWalk_iff P b _ 1 _ _).mpr ⟨hqw, fun _ _ ↦ rfl⟩⟩,
      fun h ↦ RootPairing.weylGroup.ofIdx_ne_one P α ((mem_delGoodSet P b).mp h).1⟩
  exact ⟨hpath, hgood, hcompl⟩

end Witness

end RootPairing.SemiInfiniteFlag
