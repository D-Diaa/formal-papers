module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DecoratedWalk
public import PaperLib.LinearAlgebra.RootSystem.AlcovePathYBD
public import PaperLib.LinearAlgebra.RootSystem.QuantumBruhatPaths

import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Type $A_2$ Yang–Baxter Transformation: Local Window Engine and Window-Strata Bijections

Local setup, 3-step window invariance engine, and invariant-preserving window-strata bijections
(`windowAllStayEquiv`, `windowFirstToLastMoveEquiv`, `windowLastToFirstMoveEquiv`) together with
the middle-move and all-move window predicates (`IsWindowMiddleMove`, `IsWindowAllMove`) for the
type $A_2$ Yang–Baxter move `pre ++ [α, α+β, β] ++ suf ↦ pre ++ [β, α+β, α] ++ suf` with
`⟨α, β^∨⟩ = ⟨β, α^∨⟩ = -1`.

## Main declarations

* `PaperLib.SemiInfiniteFlag.YBSameInv`, `YBOppInv`,
  `yangBaxterSeq_three_of_pairingIn_neg_one`, `yangBaxterStep_ybA2`
* `PaperLib.SemiInfiniteFlag.alcoveStepLevels_ybA2_outside`, `alcoveStepLevels_ybA2_window`,
  `alcoveStepCoLevels_ybA2_outside`, `alcoveStepCoLevels_ybA2_window`
* `PaperLib.SemiInfiniteFlag.ybReplaceWs`, `ybReplaceBb`, `ybWindowSign`, `ybWindowQwt`,
  `ybWindowQwtCoroot`, `ybWindowWt`, `ybWindowLocalDeg'`, `ybSameInv_of_window`,
  `ybOppInv_of_window`
* `PaperLib.SemiInfiniteFlag.IsWindowAllStay`, `windowAllStayEquiv`,
  `windowAllStayEquiv_sameInv`, `IsWindowFirstMove`, `IsWindowLastMove`,
  `windowFirstToLastMoveEquiv`, `windowFirstToLastMoveEquiv_sameInv`,
  `windowLastToFirstMoveEquiv`, `windowLastToFirstMoveEquiv_sameInv`
* `PaperLib.SemiInfiniteFlag.IsWindowMiddleMove`, `IsWindowAllMove`
-/

public section

namespace PaperLib.SemiInfiniteFlag

open RootPairing
open RootPairing.weylGroup (ofIdx)
open RootPairing.SemiInfiniteFlag

/-! ### Invariant predicates and rank-2 identities -/

section Invariants

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Agreement of all six decorated-walk invariants (`walkSign`, `walkEnd`, `qwt`, `qwtCoroot`,
`walkWt`, `walkDeg`) with equal signs. -/
def YBSameInv (lam : M) {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ w) : Prop :=
  walkSign P b Ξ d₂.1.1 d₂.1.2 = walkSign P b Γ d₁.1.1 d₁.1.2 ∧
  walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
  qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
  walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
  walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2

@[grind =] theorem ybSameInv_iff (lam : M) {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ w) :
    YBSameInv P b lam d₁ d₂ ↔ walkSign P b Ξ d₂.1.1 d₂.1.2 = walkSign P b Γ d₁.1.1 d₁.1.2 ∧
      walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
      qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
      walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
      walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2 := Iff.rfl

theorem YBSameInv.symm {lam : M} {Γ Ξ : List ι} {w : P.weylGroup}
    {d₁ : DecoratedWalk P b Γ w} {d₂ : DecoratedWalk P b Ξ w}
    (h : YBSameInv P b lam d₁ d₂) : YBSameInv P b lam d₂ d₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Sign-reversing agreement of decorated-walk invariants on `Γ`: opposite `walkSign`, matching
`walkEnd`, `qwt`, `qwtCoroot`, `walkWt`, and `walkDeg`. -/
def YBOppInv (lam : M) {Γ : List ι} {w : P.weylGroup} (d₁ d₂ : DecoratedWalk P b Γ w) : Prop :=
  walkSign P b Γ d₂.1.1 d₂.1.2 = -walkSign P b Γ d₁.1.1 d₁.1.2 ∧
  walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Γ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
  qwtCoroot P b Γ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
  walkWt P b lam Γ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
  walkDeg P b lam Γ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2

@[grind =] theorem ybOppInv_iff (lam : M) {Γ : List ι} {w : P.weylGroup}
    (d₁ d₂ : DecoratedWalk P b Γ w) :
    YBOppInv P b lam d₁ d₂ ↔ walkSign P b Γ d₂.1.1 d₂.1.2 = -walkSign P b Γ d₁.1.1 d₁.1.2 ∧
      walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Γ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
      qwtCoroot P b Γ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
      walkWt P b lam Γ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
      walkDeg P b lam Γ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2 := Iff.rfl

theorem YBOppInv.symm {lam : M} {Γ : List ι} {w : P.weylGroup}
    {d₁ d₂ : DecoratedWalk P b Γ w} (h : YBOppInv P b lam d₁ d₂) : YBOppInv P b lam d₂ d₁ :=
  ⟨by linarith [h.1], h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

end Invariants

section ListHelpers

private lemma ybLen_eq {ι : Type*} (pre suf : List ι) (x y z x' y' z' : ι) :
    (pre ++ [x, y, z] ++ suf).length = (pre ++ [x', y', z'] ++ suf).length := by simp

private lemma ybRoot_out {ι : Type*} (pre suf : List ι) (x y z x' y' z' : ι) (t : ℕ)
    (ht₁ : t < (pre ++ [x, y, z] ++ suf).length) (ht₂ : t < (pre ++ [x', y', z'] ++ suf).length)
    (h0 : t ≠ pre.length) (h1 : t ≠ pre.length + 1) (h2 : t ≠ pre.length + 2) :
    (pre ++ [x', y', z'] ++ suf)[t]'ht₂ = (pre ++ [x, y, z] ++ suf)[t]'ht₁ := by
  by_cases hlt : t < pre.length
  · simp [List.append_assoc, List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp

private lemma ybRoot_get {ι : Type*} (pre suf : List ι) (x y z : ι) :
    (pre ++ [x, y, z] ++ suf)[pre.length]'(by simp) = x ∧
    (pre ++ [x, y, z] ++ suf)[pre.length + 1]'(by simp) = y ∧
    (pre ++ [x, y, z] ++ suf)[pre.length + 2]'(by simp) = z :=
  ⟨by simp [List.append_assoc, List.getElem_append_right],
   by simp [List.append_assoc, List.getElem_append_right],
   by simp [List.append_assoc, List.getElem_append_right]⟩

end ListHelpers

section A2Basic

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

private lemma weylGroupToPerm_reflectionPerm (u : P.weylGroup) (i j : ι) :
    P.weylGroupToPerm u (P.reflectionPerm i j) =
      P.reflectionPerm (P.weylGroupToPerm u i) (P.weylGroupToPerm u j) := by
  apply P.root.injective
  have h : P.pairing (P.weylGroupToPerm u j) (P.weylGroupToPerm u i) = P.pairing j i := by
    rw [← P.root_coroot'_eq_pairing, ← P.root_coroot'_eq_pairing, ← P.weylGroup_apply_root,
      P.coroot'_weylGroupToPerm_smul]
  rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_apply,
    P.reflection_apply, smul_sub, P.weylGroup_apply_root, P.root_coroot'_eq_pairing,
    P.root_coroot'_eq_pairing, h, smul_comm, P.weylGroup_apply_root]

private lemma ofIdx_sum_mul_left_mul_u (α β : ι) (u : P.weylGroup) :
    ofIdx P (P.reflectionPerm α β) * (ofIdx P α * u) =
      u * ofIdx P (P.weylGroupToPerm u⁻¹ α) * ofIdx P (P.weylGroupToPerm u⁻¹ β) := by
  symm; rw [mul_ofIdx_inv_weylGroupToPerm, mul_assoc, mul_ofIdx_inv_weylGroupToPerm, ← mul_assoc,
    PaperLib.ofIdx_mul_ofIdx_eq_left, mul_assoc]

private lemma perm_inv_ofIdx_mul_apply (u : P.weylGroup) (r x : ι) :
    P.weylGroupToPerm (ofIdx P r * u)⁻¹ x = P.weylGroupToPerm u⁻¹ (P.reflectionPerm r x) := by
  rw [mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq, map_mul, Equiv.Perm.mul_apply,
    RootPairing.weylGroupToPerm_ofIdx_apply]

variable [P.IsCrystallographic]

/-- For `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = -1`, the length-3 dihedral sequence is `[α, s_α(β), β]`. -/
theorem yangBaxterSeq_three_of_pairingIn_neg_one {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    AlcovePath.yangBaxterSeq P α β 3 = [α, P.reflectionPerm α β, β] := by
  simp only [AlcovePath.yangBaxterSeq_succ, AlcovePath.yangBaxterSeq_zero, List.map_nil,
    List.map_cons]
  rw [← PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα,
    RootPairing.reflectionPerm_self]

private lemma reflectionPerm_sum_left {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    P.reflectionPerm (P.reflectionPerm α β) α = negRoot P β := by
  apply P.root.injective
  have h1 : P.pairing α β = (-1 : R) := by simpa [hαβ] using (P.algebraMap_pairingIn ℤ α β).symm
  rw [P.root_reflectionPerm, root_negRoot, P.reflection_apply,
    PaperLib.root_reflectionPerm_of_pairingIn_neg_one P hβα,
    PaperLib.coroot'_reflectionPerm_of_pairingIn_neg_one P hαβ, P.root_coroot'_eq_pairing,
    P.root_coroot'_eq_pairing, P.pairing_same, h1]; module

private lemma reflectionPerm_sum_right {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    P.reflectionPerm (P.reflectionPerm α β) β = negRoot P α := by
  rw [PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα]
  exact reflectionPerm_sum_left P hβα hαβ

private lemma ofIdx_right_mul_sum_mul_left {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    ofIdx P β * (ofIdx P (P.reflectionPerm α β) * ofIdx P α) = ofIdx P (P.reflectionPerm α β) := by
  rw [← PaperLib.ofIdx_mul_ofIdx_eq_left, ← mul_assoc,
    ← PaperLib.ofIdx_braid_of_pairingIn_neg_one P hαβ hβα,
    ← PaperLib.ofIdx_reflectionPerm_eq_mul_mul]

private lemma perm_inv_mul_ofIdx_sum_left {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) (u : P.weylGroup) :
    P.weylGroupToPerm (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * u))⁻¹ β =
      P.weylGroupToPerm u⁻¹ α := by
  rw [perm_inv_ofIdx_mul_apply, perm_inv_ofIdx_mul_apply, reflectionPerm_sum_right P hαβ hβα]
  congr 1; exact P.reflectionPerm_self α α

variable [CharZero R]

/-- Replacing `[α, α+β, β]` by `[β, α+β, α]` when `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = -1` is a Yang–Baxter
step `AlcovePath.YangBaxterStep`. -/
theorem yangBaxterStep_ybA2 (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    AlcovePath.YangBaxterStep P (pre ++ [α, P.reflectionPerm α β, β] ++ suf)
      (pre ++ [β, P.reflectionPerm α β, α] ++ suf) := by
  have hord : orderOf (ofIdx P α * ofIdx P β) = 3 := by
    refine RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_three P α β ?_ (by norm_num)
    have h1 : P.pairing α β = (-1 : R) := by simpa [hαβ] using (P.algebraMap_pairingIn ℤ α β).symm
    have h2 : P.pairing β α = (-1 : R) := by simpa [hβα] using (P.algebraMap_pairingIn ℤ β α).symm
    rw [h1, h2]; norm_num
  have h1 := yangBaxterSeq_three_of_pairingIn_neg_one P hαβ hβα
  have h2 := yangBaxterSeq_three_of_pairingIn_neg_one P hβα hαβ
  rw [← PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα] at h2
  rw [← h1, ← h2]; exact AlcovePath.YangBaxterStep.mk pre suf α β 3 (by omega) (by decide) hord

private lemma pairingIn_weylGroupToPerm (u : P.weylGroup) (i j : ι) :
    P.pairingIn ℤ (P.weylGroupToPerm u i) (P.weylGroupToPerm u j) = P.pairingIn ℤ i j := by
  have h : P.pairing (P.weylGroupToPerm u i) (P.weylGroupToPerm u j) = P.pairing i j := by
    rw [← P.root_coroot'_eq_pairing, ← P.root_coroot'_eq_pairing, ← P.weylGroup_apply_root,
      P.coroot'_weylGroupToPerm_smul]
  exact FaithfulSMul.algebraMap_injective ℤ R <| by simpa only [← P.algebraMap_pairingIn ℤ] using h

private lemma pairingIn_left_sum {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) :
    P.pairingIn ℤ α (P.reflectionPerm α β) = 1 := by
  rw [P.pairingIn_reflectionPerm ℤ α α β, P.pairingIn_reflectionPerm_self_left, hαβ]; ring

end A2Basic

/-! ### Level and colevel identities -/

section LevelIdentities

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

omit [Archimedean R] [Finite ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
private lemma affRootAct_weightAffineRefl_neg_one {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (l₀ l₂ : ℤ) :
    AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
      (AlcovePath.weightAffineRefl_mem_affineWeylGroup P α l₀)) (β, l₂) =
      (P.reflectionPerm α β, l₀ + l₂) := by
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun y ↦ ?_
  obtain ⟨z, rfl⟩ := (AlcovePath.weightAffineRefl P α l₀).surjective y
  rw [AffineCoxeter.root'_affRootAct_sub]
  change P.coroot' β z - (l₂ : R) =
    P.coroot' (P.reflectionPerm α β) (AlcovePath.weightAffineRefl P α l₀ z) - ((l₀ + l₂ : ℤ) : R)
  have h1 : P.pairing α β = (-1 : R) := by simpa [hαβ] using (P.algebraMap_pairingIn ℤ α β).symm
  rw [AlcovePath.weightAffineRefl_apply, PaperLib.coroot'_reflectionPerm_of_pairingIn_neg_one P hαβ,
    map_add, map_add, map_smul, map_smul, P.reflection_apply, map_sub, map_sub, map_smul, map_smul,
    P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, P.pairing_same, h1, Int.cast_add]; ring

private lemma alcoveStepLevelsFrom_ybA2_side
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (gg : P.flip.affineWeylGroup) (a₁ a₂ : Option b.flip.support) (l₀ l₂ : ℤ)
    (hp₁ : AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2)
      (AlcovePath.wallNegRoot P b a₁) = (α, l₀))
    (hp₂ : AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2)
      (AlcovePath.wallNegRoot P b a₂) = (β, l₂)) :
    AlcovePath.alcoveStepLevelsFrom P b (gg.1 '' AlcovePath.weightAlcove P b)
      [α, P.reflectionPerm α β, β] = [l₀, l₀ + l₂, l₂] := by
  have hgg := P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2
  have hmk : ∀ (u : P.flip.affineWeylGroup) (a : Option b.flip.support) (r : ι) (k : ℤ),
      AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup u.2)
        (AlcovePath.wallNegRoot P b a) = (r, k) →
      AlcovePath.IsAlcoveStep P b (u.1 '' AlcovePath.weightAlcove P b)
        ((u * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 '' AlcovePath.weightAlcove P b)
        r k := fun u a r k h ↦
    (AlcovePath.isAlcoveStep_iff_exists_affineSimpleRefl P b u _ r k).mpr ⟨a, rfl, h.symm⟩
  have hconj : ∀ (a : Option b.flip.support) (r : ι) (k : ℤ),
      AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a) = (r, k) →
      (gg * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 =
        AlcovePath.weightAffineRefl P r k * gg.1 := fun a r k hrk ↦ by
    have himg := (hmk gg a r k hrk).eq_image_weightAffineRefl P b
    rw [← Set.image_comp, ← AffineEquiv.coe_mul] at himg
    exact congrArg Subtype.val (AlcovePath.eq_of_image_weightAlcove_eq P b
      (g₂ := ⟨AlcovePath.weightAffineRefl P r k * gg.1,
        mul_mem (AlcovePath.weightAffineRefl_mem_affineWeylGroup P r k) gg.2⟩) himg)
  have hgs₁ := hconj a₁ α l₀ hp₁; have hgs₂ := hconj a₂ β l₂ hp₂
  have hrα := P.flip.affineWeylGroup_le_extendedAffineWeylGroup
    (AlcovePath.weightAffineRefl_mem_affineWeylGroup P α l₀)
  have hrβ := P.flip.affineWeylGroup_le_extendedAffineWeylGroup
    (AlcovePath.weightAffineRefl_mem_affineWeylGroup P β l₂)
  have hact1 := affRootAct_weightAffineRefl_neg_one P hαβ l₀ l₂
  have hact2 : AffineCoxeter.affRootAct P.flip (mul_mem hrα hrβ) (α, l₀) = (β, l₂) := by
    rw [AffineCoxeter.affRootAct_mul P.flip hrα hrβ,
      affRootAct_weightAffineRefl_neg_one P hβα l₂ l₀,
      ← PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα, add_comm l₂ l₀]
    have hinv := AffineCoxeter.affRootAct_mul P.flip hrα hrα (β, l₂); rw [hact1] at hinv
    simpa [AlcovePath.weightAffineRefl_mul_self P α l₀] using hinv.symm
  have h12 : (gg * AffineCoxeter.affineSimpleRefl P.flip b.flip a₁ *
      AffineCoxeter.affineSimpleRefl P.flip b.flip a₂).1 =
      (AlcovePath.weightAffineRefl P α l₀ * AlcovePath.weightAffineRefl P β l₂) * gg.1 := by
    change gg.1 * (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).1 *
      (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂).1 = _
    rw [show gg.1 * (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).1 = _ from hgs₁, mul_assoc,
      show gg.1 * (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂).1 = _ from hgs₂, ← mul_assoc]
  rw [AlcovePath.alcoveStepLevelsFrom_cons_of_step P b (hmk gg a₁ α l₀ hp₁),
    AlcovePath.alcoveStepLevelsFrom_cons_of_step P b (hmk _ a₂ _ _ <| by
      simpa only [hgs₁] using (AffineCoxeter.affRootAct_mul P.flip hrα hgg _).trans
        (by rw [hp₂, hact1])),
    AlcovePath.alcoveStepLevelsFrom_cons_of_step P b (hmk _ a₁ β l₂ <| by
      simpa only [h12] using (AffineCoxeter.affRootAct_mul P.flip (mul_mem hrα hrβ) hgg _).trans
        (by rw [hp₁, hact2])), AlcovePath.alcoveStepLevelsFrom_nil]

private lemma alcoveStepLevels_ybA2_decomp
    {lam : M} {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf)) :
    ∃ (p q : List ℤ) (l₀ l₂ : ℤ), p.length = pre.length ∧ q.length = suf.length ∧
      AlcovePath.alcoveStepLevels P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) =
        p ++ [l₀, l₀ + l₂, l₂] ++ q ∧
      AlcovePath.alcoveStepLevels P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) =
        p ++ [l₂, l₀ + l₂, l₀] ++ q := by
  rw [AlcovePath.isAlcovePath_def, List.append_assoc] at hΓ
  obtain ⟨A₁, hpre, hrest⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hΓ
  obtain ⟨A₂, hmid, _⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hrest
  have hmid' : AlcovePath.IsAlcovePathFrom P b A₁ A₂ [β, P.reflectionPerm α β, α] :=
    hmid.of_yangBaxterStep P b (by simpa using yangBaxterStep_ybA2 P [] [] hαβ hβα)
  obtain ⟨g, hg, rfl⟩ := (AlcovePath.isAlcove_iff P b).mp (hmid.start_isAlcove P b)
  obtain ⟨h, hh, rfl⟩ := (AlcovePath.isAlcove_iff P b).mp (hmid.end_isAlcove P b)
  let gg : P.flip.affineWeylGroup := ⟨g, hg⟩
  have hgg := P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2
  obtain ⟨ω₁, _, hω₁⟩ :=
    AlcovePath.exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom P b gg ⟨h, hh⟩ hmid
  have hlen₁ : ω₁.length = 3 := by simpa using congrArg List.length hω₁
  rcases ω₁ with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen₁
  simp only [AlcovePath.wordToAlcoveRootsFrom_cons, AlcovePath.wordToAlcoveRootsFrom_nil,
    List.cons.injEq, and_true] at hω₁
  obtain ⟨hα_eq, hγ_eq, _⟩ := hω₁
  have hβ_w₂ : AlcovePath.affRootPerm P hgg (AlcovePath.wallNegRoot P b a₂).1 = β := by
    rw [AlcovePath.affRootPerm_mul P hgg (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).2),
      AlcovePath.affRootPerm_affineSimpleRefl, AlcovePath.affRootPerm_reflectionPerm,
      hα_eq] at hγ_eq
    exact (P.reflectionPerm α).injective hγ_eq
  set l₀ := (AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₁)).2
  set l₂ := (AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₂)).2
  have hp₁ : AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₁) = (α, l₀) :=
    Prod.ext ((AlcovePath.affRootAct_fst_eq_affRootPerm P hgg _).trans hα_eq) rfl
  have hp₂ : AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₂) = (β, l₂) :=
    Prod.ext ((AlcovePath.affRootAct_fst_eq_affRootPerm P hgg _).trans hβ_w₂) rfl
  have hL := alcoveStepLevelsFrom_ybA2_side P b hαβ hβα gg a₁ a₂ l₀ l₂ hp₁ hp₂
  have hR := alcoveStepLevelsFrom_ybA2_side P b hβα hαβ gg a₂ a₁ l₂ l₀ hp₂ hp₁
  rw [← PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα, add_comm l₂ l₀] at hR
  refine ⟨AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre,
    AlcovePath.alcoveStepLevelsFrom P b (h '' AlcovePath.weightAlcove P b) suf, l₀, l₂,
    AlcovePath.length_alcoveStepLevelsFrom P b _ pre,
    AlcovePath.length_alcoveStepLevelsFrom P b _ suf, ?_, ?_⟩
  · rw [AlcovePath.alcoveStepLevels_def, List.append_assoc,
      AlcovePath.alcoveStepLevelsFrom_append P b hpre,
      AlcovePath.alcoveStepLevelsFrom_append P b hmid, hL, List.append_assoc]
  · rw [AlcovePath.alcoveStepLevels_def, List.append_assoc,
      AlcovePath.alcoveStepLevelsFrom_append P b hpre,
      AlcovePath.alcoveStepLevelsFrom_append P b hmid', hR, List.append_assoc]

/-- **Outside-window level agreement for a type $A_2$ Yang–Baxter move**. -/
theorem alcoveStepLevels_ybA2_outside
    {lam : M} {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {t : ℕ} (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length)
    (h0 : t ≠ pre.length) (h1 : t ≠ pre.length + 1) (h2 : t ≠ pre.length + 2) :
    (AlcovePath.alcoveStepLevels P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepLevels, List.length_append, List.length_cons,
          List.length_nil] at ht ⊢; omega) =
      (AlcovePath.alcoveStepLevels P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepLevels]; exact ht) := by
  obtain ⟨p, q, l₀, l₂, hp, hq, hL, hR⟩ := alcoveStepLevels_ybA2_decomp P b hαβ hβα hΓ
  simp only [hL, hR]
  exact ybRoot_out p q l₀ (l₀ + l₂) l₂ l₂ (l₀ + l₂) l₀ t (by simp [hp, hq] at ht ⊢; omega)
    (by simp [hp, hq] at ht ⊢; omega) (by omega) (by omega) (by omega)

/-- **Window level identities**: `k_{s+3} = l_{s+1}`, `k_{s+1} = l_{s+3}`, and
`l_{s+2} = l_{s+1} + l_{s+3} = k_{s+2}`. -/
theorem alcoveStepLevels_ybA2_window
    {lam : M} {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf)) :
    let Γ := pre ++ [α, P.reflectionPerm α β, β] ++ suf
    let Ξ := pre ++ [β, P.reflectionPerm α β, α] ++ suf
    let s := pre.length
    (AlcovePath.alcoveStepLevels P b Ξ)[s + 2]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Ξ)[s]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Γ)[s + 1]'(by simp [Γ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s]'(by simp [Γ, s]) +
        (AlcovePath.alcoveStepLevels P b Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Ξ)[s + 1]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s + 1]'(by simp [Γ, s]) := by
  dsimp only
  obtain ⟨p, q, l₀, l₂, hp, _, hL, hR⟩ := alcoveStepLevels_ybA2_decomp P b hαβ hβα hΓ
  obtain ⟨g0, g1, g2⟩ := ybRoot_get p q l₀ (l₀ + l₂) l₂
  obtain ⟨x0, x1, x2⟩ := ybRoot_get p q l₂ (l₀ + l₂) l₀
  simp only [hL, hR, ← hp, g0, g1, g2, x0, x1, x2, and_self]

/-- **Outside-window colevel agreement for a type $A_2$ Yang–Baxter move**. -/
theorem alcoveStepCoLevels_ybA2_outside
    {lam : M} {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {t : ℕ} (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length)
    (h0 : t ≠ pre.length) (h1 : t ≠ pre.length + 1) (h2 : t ≠ pre.length + 2) :
    (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, P.reflectionPerm α β, α] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepCoLevels, List.length_append, List.length_cons,
          List.length_nil] at ht ⊢; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepCoLevels]; exact ht) := by
  rw [AlcovePath.getElem_alcoveStepCoLevels, AlcovePath.getElem_alcoveStepCoLevels,
    alcoveStepLevels_ybA2_outside P b hαβ hβα hΓ ht h0 h1 h2,
    ybRoot_out pre suf α (P.reflectionPerm α β) β β (P.reflectionPerm α β) α t ht _ h0 h1 h2]

/-- **Window colevel identities**: for `λ ∈ P.weightLattice`,
`k'_{s+3} = l'_{s+1}`, `k'_{s+1} = l'_{s+3}`, and `l'_{s+2} = l'_{s+1} + l'_{s+3} = k'_{s+2}`. -/
theorem alcoveStepCoLevels_ybA2_window
    {lam : M} (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf)) :
    let Γ := pre ++ [α, P.reflectionPerm α β, β] ++ suf
    let Ξ := pre ++ [β, P.reflectionPerm α β, α] ++ suf
    let s := pre.length
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s + 2]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 1]'(by simp [Γ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s]'(by simp [Γ, s]) +
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s + 1]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 1]'(by simp [Γ, s]) := by
  dsimp only
  obtain ⟨hl0, hl2, hl1, hk1⟩ := alcoveStepLevels_ybA2_window P b hαβ hβα hΓ
  have hcor : AlcovePath.corootInt P (P.reflectionPerm α β) lam =
      AlcovePath.corootInt P α lam + AlcovePath.corootInt P β lam :=
    AlcovePath.corootInt_eq_of_eq P <| by
      rw [PaperLib.coroot'_reflectionPerm_of_pairingIn_neg_one P hαβ, Int.cast_add,
        AlcovePath.cast_corootInt P hlam, AlcovePath.cast_corootInt P hlam]
  obtain ⟨hg0, hg1, hg2⟩ := ybRoot_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨hx0, hx1, hx2⟩ := ybRoot_get pre suf β (P.reflectionPerm α β) α
  simp only [AlcovePath.getElem_alcoveStepCoLevels, hg0, hg1, hg2, hx0, hx1, hx2,
    hl0, hl2, hl1, hk1, hcor]
  exact ⟨trivial, trivial, by ring, trivial⟩

end LevelIdentities

/-! ### Generic 3-step local window replacement and invariance reduction -/

section WindowReplace

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Replaces `w_{s+1}, w_{s+2}` of `ws` by `u₁, u₂`. -/
def ybReplaceWs {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (u₁ u₂ : P.weylGroup) :
    Fin (Ξ.length + 1) → P.weylGroup := fun k ↦
  if k.1 = s + 1 then u₁ else if k.1 = s + 2 then u₂ else ws ⟨k.1, by omega⟩

lemma ybReplaceWs_def {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (u₁ u₂ : P.weylGroup) (k : Fin (Ξ.length + 1)) :
    ybReplaceWs P hlen s ws u₁ u₂ k =
      if k.1 = s + 1 then u₁ else if k.1 = s + 2 then u₂ else ws ⟨k.1, by omega⟩ := (rfl)

@[simp, grind =] theorem ybReplaceWs_mid1 {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 3 ≤ Ξ.length) (ws : Fin (Γ.length + 1) → P.weylGroup) (u₁ u₂ : P.weylGroup) :
    ybReplaceWs P hlen s ws u₁ u₂ ⟨s + 1, by omega⟩ = u₁ := by simp [ybReplaceWs_def]

@[simp, grind =] theorem ybReplaceWs_mid2 {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 3 ≤ Ξ.length) (ws : Fin (Γ.length + 1) → P.weylGroup) (u₁ u₂ : P.weylGroup) :
    ybReplaceWs P hlen s ws u₁ u₂ ⟨s + 2, by omega⟩ = u₂ := by simp [ybReplaceWs_def]

@[simp, grind =] theorem ybReplaceWs_of_ne {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (ws : Fin (Γ.length + 1) → P.weylGroup) (u₁ u₂ : P.weylGroup) {k : Fin (Ξ.length + 1)}
    (h1 : k.1 ≠ s + 1) (h2 : k.1 ≠ s + 2) :
    ybReplaceWs P hlen s ws u₁ u₂ k = ws ⟨k.1, by omega⟩ := by simp [ybReplaceWs_def, h1, h2]

private lemma ybReplaceWs_invol {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (ws : Fin (Γ.length + 1) → P.weylGroup) (u₁ u₂ v₁ v₂ : P.weylGroup)
    (hv₁ : v₁ = ws ⟨s + 1, by omega⟩) (hv₂ : v₂ = ws ⟨s + 2, by omega⟩) :
    ybReplaceWs P hlen.symm s (ybReplaceWs P hlen s ws u₁ u₂) v₁ v₂ = ws := by
  funext k
  by_cases h1 : k.1 = s + 1
  · have hk : k = ⟨s + 1, by omega⟩ := Fin.ext h1
    rw [hk, ybReplaceWs_mid1 P hlen.symm (by omega), hv₁]
  · by_cases h2 : k.1 = s + 2
    · have hk : k = ⟨s + 2, by omega⟩ := Fin.ext h2
      rw [hk, ybReplaceWs_mid2 P hlen.symm (by omega), hv₂]
    · rw [ybReplaceWs_of_ne P hlen.symm _ _ _ h1 h2, ybReplaceWs_of_ne P hlen _ _ _ h1 h2]

/-- Replaces decoration values on `{s, s+1, s+2}` by `c₀, c₁, c₂`. -/
def ybReplaceBb {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ : Bool) : Fin Ξ.length → Bool := fun t ↦
  if t.1 = s then c₀ else if t.1 = s + 1 then c₁ else if t.1 = s + 2 then c₂
    else bb ⟨t.1, by omega⟩

lemma ybReplaceBb_def {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ : Bool) (t : Fin Ξ.length) :
    ybReplaceBb hlen s bb c₀ c₁ c₂ t =
      if t.1 = s then c₀ else if t.1 = s + 1 then c₁ else if t.1 = s + 2 then c₂
        else bb ⟨t.1, by omega⟩ := (rfl)

@[simp, grind =] theorem ybReplaceBb_zero {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 3 ≤ Ξ.length) (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ : Bool) :
    ybReplaceBb hlen s bb c₀ c₁ c₂ ⟨s, by omega⟩ = c₀ := by simp [ybReplaceBb_def]

@[simp, grind =] theorem ybReplaceBb_one {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 3 ≤ Ξ.length) (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ : Bool) :
    ybReplaceBb hlen s bb c₀ c₁ c₂ ⟨s + 1, by omega⟩ = c₁ := by simp [ybReplaceBb_def]

@[simp, grind =] theorem ybReplaceBb_two {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 3 ≤ Ξ.length) (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ : Bool) :
    ybReplaceBb hlen s bb c₀ c₁ c₂ ⟨s + 2, by omega⟩ = c₂ := by simp [ybReplaceBb_def]

@[simp, grind =] theorem ybReplaceBb_of_ne {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ : Bool) {t : Fin Ξ.length}
    (h0 : t.1 ≠ s) (h1 : t.1 ≠ s + 1) (h2 : t.1 ≠ s + 2) :
    ybReplaceBb hlen s bb c₀ c₁ c₂ t = bb ⟨t.1, by omega⟩ := by simp [ybReplaceBb_def, h0, h1, h2]

private lemma ybReplaceBb_invol {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (bb : Fin Γ.length → Bool) (c₀ c₁ c₂ d₀ d₁ d₂ : Bool)
    (hd₀ : d₀ = bb ⟨s, by omega⟩) (hd₁ : d₁ = bb ⟨s + 1, by omega⟩)
    (hd₂ : d₂ = bb ⟨s + 2, by omega⟩) :
    ybReplaceBb hlen.symm s (ybReplaceBb hlen s bb c₀ c₁ c₂) d₀ d₁ d₂ = bb := by
  ext t
  by_cases h0 : t.1 = s
  · have ht : t = ⟨s, by omega⟩ := Fin.ext h0
    rw [ht, ybReplaceBb_zero hlen.symm (by omega), hd₀]
  · by_cases h1 : t.1 = s + 1
    · have ht : t = ⟨s + 1, by omega⟩ := Fin.ext h1
      rw [ht, ybReplaceBb_one hlen.symm (by omega), hd₁]
    · by_cases h2 : t.1 = s + 2
      · have ht : t = ⟨s + 2, by omega⟩ := Fin.ext h2
        rw [ht, ybReplaceBb_two hlen.symm (by omega), hd₂]
      · rw [ybReplaceBb_of_ne hlen.symm _ _ _ _ h0 h1 h2, ybReplaceBb_of_ne hlen _ _ _ _ h0 h1 h2]

end WindowReplace

section LocalWindow

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma ite_congr_any {α : Type*} {p q : Prop} {hp : Decidable p} {hq : Decidable q}
    {a₁ a₂ b₁ b₂ : α} (h : p ↔ q) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    @ite α p hp a₁ b₁ = @ite α q hq a₂ b₂ := by
  by_cases hp' : p <;> simp [hp', h.mp, mt h.mpr, ha, hb]

omit [Finite ι] [Nonempty ι] [P.IsReduced] in
private lemma intPairing_zsmul_root_coroot (k m : ℤ) (i j : ι) :
    intPairing P (k • P.root i) (m • P.coroot j) = k * m * P.pairingIn ℤ i j := by
  rw [intPairing_zsmul_left P k (P.root_mem_weightLattice _)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)),
    intPairing_zsmul_right P m (P.root_mem_weightLattice _) (Submodule.subset_span ⟨_, rfl⟩),
    intPairing_root_coroot]; ring

@[to_additive]
private lemma fin_prod_ite_eq_filter {α β : Type*} [CommMonoid β] [Fintype α]
    (p : α → Prop) (f : α → β) :
    ∏ x : α, @ite β (p x) (Classical.propDecidable _) (f x) 1 =
      ∏ x ∈ @Finset.filter α p (Classical.decPred p) Finset.univ, f x := by
  let _ : DecidablePred p := Classical.decPred p; exact (Finset.prod_filter p f).symm

@[to_additive]
private lemma fin_prod_bool_ite {α β : Type*} [CommMonoid β] [Fintype α]
    (S : Finset α) (bb : α → Bool) (f : α → β) :
    (∏ x ∈ S, if bb x then f x else 1) =
      ∏ x : α, @ite β (x ∈ S ∧ bb x = true) (Classical.propDecidable _) (f x) 1 := by
  rw [fin_prod_ite_eq_filter, ← Finset.prod_filter_mul_prod_filter_not S (fun x ↦ bb x = true)]
  have hp1 : (∏ x ∈ S.filter (fun x ↦ bb x = true), if bb x then f x else 1) =
      ∏ x ∈ S.filter (fun x ↦ bb x = true), f x :=
    Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  have hp2 : (∏ x ∈ S.filter (fun x ↦ ¬ bb x = true), if bb x then f x else 1) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hp1, hp2, mul_one]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext x; simp [Finset.mem_filter]

@[to_additive]
private lemma fin_prod_window_split {α : Type*} [CommMonoid α] {n s : ℕ} (hs : s + 3 ≤ n)
    (f : Fin n → α) :
    ∏ t : Fin n, f t = (f ⟨s, by omega⟩ * f ⟨s + 1, by omega⟩ * f ⟨s + 2, by omega⟩) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2), f t := by
  classical
  set W : Finset (Fin n) := {⟨s, by omega⟩, ⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩}
  have hc : Finset.univ.filter (fun t : Fin n ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2) =
      Finset.univ \ W := by ext t; simp [W, Fin.ext_iff]
  rw [hc, ← Finset.prod_sdiff (Finset.subset_univ W), mul_comm]; congr 1
  rw [Finset.prod_insert (by simp [Fin.ext_iff]),
    Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton, mul_assoc]

@[to_additive]
private lemma fin_prod_outside_eq {α : Type*} [CommMonoid α] {n₁ n₂ s : ℕ} (hlen : n₁ = n₂)
    (f : Fin n₁ → α) (g : Fin n₂ → α)
    (heq : ∀ (t : ℕ) (ht₁ : t < n₁) (ht₂ : t < n₂), t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      g ⟨t, ht₂⟩ = f ⟨t, ht₁⟩) :
    ∏ t ∈ Finset.univ.filter (fun t : Fin n₂ ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2), g t =
      ∏ t ∈ Finset.univ.filter (fun t : Fin n₁ ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2), f t := by
  subst hlen; refine Finset.prod_congr rfl fun t ht ↦ ?_
  have h := (Finset.mem_filter.mp ht).2; exact heq t.1 t.2 t.2 h.1 h.2.1 h.2.2

private noncomputable def stepSignFactor (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ stepSet P Γ ws ∧ b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
      (Classical.propDecidable _) (-1) 1 *
    @ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _) (-1) 1

omit [Nonempty ι] in
private lemma walkSign_eq_prod_stepSignFactor {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) :
    walkSign P b Γ ws bb = ∏ t : Fin Γ.length, stepSignFactor P b Γ ws bb t := by
  rw [walkSign_eq_step_pos P b hws bb, fin_prod_bool_ite]
  have h1 : (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
      b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) (Classical.decPred _)
        (stepSet P Γ ws), (-1 : ℤ)) =
      ∏ t : Fin Γ.length, @ite ℤ (t ∈ stepSet P Γ ws ∧
        b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) (Classical.propDecidable _) (-1) 1 := by
    symm; rw [fin_prod_ite_eq_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, ← Finset.prod_mul_distrib]; rfl

/-- Local 3-step sign factor on the window `{s, s+1, s+2}`. -/
noncomputable def ybWindowSign (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s : ℕ} (hs : s + 3 ≤ Γ.length) : ℤ :=
  stepSignFactor P b Γ ws bb ⟨s, by omega⟩ * stepSignFactor P b Γ ws bb ⟨s + 1, by omega⟩ *
    stepSignFactor P b Γ ws bb ⟨s + 2, by omega⟩

/-- Local 3-step quantum weight sum on `{s, s+1, s+2}`. -/
noncomputable def ybWindowQwt (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s : ℕ} (hs : s + 3 ≤ Γ.length) : M :=
  qwtStep P b Γ ws bb ⟨s, by omega⟩ + qwtStep P b Γ ws bb ⟨s + 1, by omega⟩ +
    qwtStep P b Γ ws bb ⟨s + 2, by omega⟩

/-- Local 3-step quantum coweight sum on `{s, s+1, s+2}`. -/
noncomputable def ybWindowQwtCoroot (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s : ℕ} (hs : s + 3 ≤ Γ.length) : N :=
  qwtCorootStep P b Γ ws bb ⟨s, by omega⟩ + qwtCorootStep P b Γ ws bb ⟨s + 1, by omega⟩ +
    qwtCorootStep P b Γ ws bb ⟨s + 2, by omega⟩

/-- Local 3-step weight-step sum on `{s, s+1, s+2}`. -/
noncomputable def ybWindowWt (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    {s : ℕ} (hs : s + 3 ≤ Γ.length) : M :=
  wtStep P b lam Γ ws ⟨s, by omega⟩ + wtStep P b lam Γ ws ⟨s + 1, by omega⟩ +
    wtStep P b lam Γ ws ⟨s + 2, by omega⟩

private noncomputable def degDownTerm (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
    (rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0

private noncomputable def degStayTerm (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _)
    ((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0

/-- Purely local 3-step degree contribution on `{s, s+1, s+2}` (prefix coweight factored out). -/
noncomputable def ybWindowLocalDeg' (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool)
    {s : ℕ} (hs : s + 3 ≤ Γ.length) : ℤ :=
  let t₀ : Fin Γ.length := ⟨s, by omega⟩; let t₁ : Fin Γ.length := ⟨s + 1, by omega⟩
  let t₂ : Fin Γ.length := ⟨s + 2, by omega⟩
  let d₀ := qwtCorootStep P b Γ ws bb t₀; let d₁ := d₀ + qwtCorootStep P b Γ ws bb t₁
  intPairing P (wtStep P b lam Γ ws t₀) d₀ + intPairing P (wtStep P b lam Γ ws t₁) d₁ +
    intPairing P (wtStep P b lam Γ ws t₂) (d₁ + qwtCorootStep P b Γ ws bb t₂) -
    (degDownTerm P b lam Γ ws t₀ + degDownTerm P b lam Γ ws t₁ + degDownTerm P b lam Γ ws t₂) -
    (degStayTerm P b lam Γ ws bb t₀ + degStayTerm P b lam Γ ws bb t₁ +
      degStayTerm P b lam Γ ws bb t₂)

private lemma walkDeg'_eq_sum (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) :
    walkDeg' P b lam Γ ws bb =
      (∑ t : Fin Γ.length,
        intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1))) -
      (∑ t : Fin Γ.length, degDownTerm P b lam Γ ws t) -
      (∑ t : Fin Γ.length, degStayTerm P b lam Γ ws bb t) := by
  rw [walkDeg'_def, fin_sum_bool_ite]
  have h2 : ∑ t ∈ downStepSet P b Γ ws,
      rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) =
      ∑ t : Fin Γ.length, degDownTerm P b lam Γ ws t := by
    symm; simp only [degDownTerm]; rw [fin_sum_ite_eq_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h2]; rfl

private lemma yb_window_core_invariants {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {w : P.weylGroup}
    {d₁ : DecoratedWalk P b Γ w} {d₂ : DecoratedWalk P b Ξ w} {s : ℕ} (hs : s + 3 ≤ Γ.length)
    (hroot : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → Ξ[t]'ht₂ = Γ[t]'ht₁)
    (hcolv : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      (AlcovePath.alcoveStepCoLevels P b lam Ξ)[t]'(by simp [ht₂]) =
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[t]'(by simp [ht₁]))
    (hws_out : ∀ (k : ℕ) (hk₁ : k < Γ.length + 1) (hk₂ : k < Ξ.length + 1),
      k ≠ s + 1 → k ≠ s + 2 → d₂.1.1 ⟨k, hk₂⟩ = d₁.1.1 ⟨k, hk₁⟩)
    (hbb_out : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → d₂.1.2 ⟨t, ht₂⟩ = d₁.1.2 ⟨t, ht₁⟩)
    (hqwt : ybWindowQwt P b Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) = ybWindowQwt P b Γ d₁.1.1 d₁.1.2 hs)
    (hqwtC : ybWindowQwtCoroot P b Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) =
      ybWindowQwtCoroot P b Γ d₁.1.1 d₁.1.2 hs)
    (hwt : ybWindowWt P b lam Ξ d₂.1.1 (hlen ▸ hs) = ybWindowWt P b lam Γ d₁.1.1 hs)
    (hdeg : ybWindowLocalDeg' P b lam Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) =
      ybWindowLocalDeg' P b lam Γ d₁.1.1 d₁.1.2 hs) :
    walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
    qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
    walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
    walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2 := by
  have hqw₁ := ((isDecoratedWalk_iff P b Γ w d₁.1.1 d₁.1.2).mp d₁.2).1
  have hqw₂ := ((isDecoratedWalk_iff P b Ξ w d₂.1.1 d₂.1.2).mp d₂.2).1
  have hst : ∀ {t} (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length), t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      d₂.1.1 (⟨t, ht₂⟩ : Fin Ξ.length).castSucc = d₁.1.1 (⟨t, ht₁⟩ : Fin Γ.length).castSucc ∧
      d₂.1.1 (⟨t, ht₂⟩ : Fin Ξ.length).succ = d₁.1.1 (⟨t, ht₁⟩ : Fin Γ.length).succ :=
    fun _ _ _ h1 h2 ↦ ⟨hws_out _ (by omega) (by omega) h1 h2,
      hws_out (_ + 1) (by omega) (by omega) (by omega) (by omega)⟩
  have hss : ∀ {t} (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length), t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      ((⟨t, ht₂⟩ : Fin Ξ.length) ∈ staySimpleSet P b Ξ d₂.1.1 ↔
        (⟨t, ht₁⟩ : Fin Γ.length) ∈ staySimpleSet P b Γ d₁.1.1) := fun ht₁ ht₂ h0 h1 h2 ↦ by
    obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1 h2
    rw [mem_staySimpleSet P b, mem_staySimpleSet P b, hc, hsuc]; simp [hroot _ ht₁ ht₂ h0 h1 h2]
  have hqwt_out : ∀ t ht₁ ht₂, t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      qwtStep P b Ξ d₂.1.1 d₂.1.2 ⟨t, ht₂⟩ = qwtStep P b Γ d₁.1.1 d₁.1.2 ⟨t, ht₁⟩ :=
    fun t ht₁ ht₂ h0 h1 h2 ↦ by
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1 h2; rw [qwtStep_def, qwtStep_def]
      exact ite_congr_any (by rw [mem_downStepSet, mem_downStepSet, hc, hsuc])
        (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1 h2])
        (ite_congr_any (by rw [hss ht₁ ht₂ h0 h1 h2, hbb_out t ht₁ ht₂ h0 h1 h2])
          (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1 h2]) rfl)
  have hqwtC_out : ∀ t ht₁ ht₂, t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      qwtCorootStep P b Ξ d₂.1.1 d₂.1.2 ⟨t, ht₂⟩ = qwtCorootStep P b Γ d₁.1.1 d₁.1.2 ⟨t, ht₁⟩ :=
    fun t ht₁ ht₂ h0 h1 h2 ↦ by
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1 h2; rw [qwtCorootStep_def, qwtCorootStep_def]
      exact ite_congr_any (by rw [mem_downStepSet, mem_downStepSet, hc, hsuc])
        (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1 h2])
        (ite_congr_any (by rw [hss ht₁ ht₂ h0 h1 h2, hbb_out t ht₁ ht₂ h0 h1 h2])
          (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1 h2]) rfl)
  have hwt_out : ∀ t ht₁ ht₂, t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      wtStep P b lam Ξ d₂.1.1 ⟨t, ht₂⟩ = wtStep P b lam Γ d₁.1.1 ⟨t, ht₁⟩ :=
    fun t ht₁ ht₂ h0 h1 h2 ↦ by
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1 h2
      rw [wtStep_eq P b hqw₂ hlam, wtStep_eq P b hqw₁ hlam]
      exact ite_congr_any (by rw [mem_stepSet P, mem_stepSet P, hc, hsuc])
        (by rw [hc]; simp [hroot t ht₁ ht₂ h0 h1 h2, hcolv t ht₁ ht₂ h0 h1 h2]) rfl
  have hend : walkEnd P d₂.1.1 = walkEnd P d₁.1.1 := by
    rw [walkEnd_def, walkEnd_def, show Fin.last Γ.length = ⟨Ξ.length, by omega⟩ from Fin.ext hlen]
    exact hws_out Ξ.length (by omega) (by omega) (by omega) (by omega)
  have hqwt_tot : qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 := by
    rw [qwt_eq_sum, qwt_eq_sum, fin_sum_window_split (hlen ▸ hs), fin_sum_window_split hs]
    exact congrArg₂ (· + ·) hqwt (fin_sum_outside_eq hlen _ _ hqwt_out)
  have hqwtC_tot : qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 := by
    rw [qwtCoroot_eq_sum, qwtCoroot_eq_sum, fin_sum_window_split (hlen ▸ hs),
      fin_sum_window_split hs]
    exact congrArg₂ (· + ·) hqwtC (fin_sum_outside_eq hlen _ _ hqwtC_out)
  have hwt_tot : walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 := by
    rw [walkWt_eq_sum, walkWt_eq_sum, ((isQuantumWalk_iff P b Ξ w _).mp hqw₂).1,
      ((isQuantumWalk_iff P b Γ w _).mp hqw₁).1, fin_sum_window_split (hlen ▸ hs),
      fin_sum_window_split hs]
    exact congrArg _ (congrArg₂ (· + ·) hwt (fin_sum_outside_eq hlen _ _ hwt_out))
  have hpref_le : ∀ k ≤ s,
      qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 k = qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
        ih (by omega), hqwtC_out k (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hpref_ge : ∀ k, s + 3 ≤ k → k ≤ Γ.length →
      qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 k = qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 k := by
    intro k hk hle; induction k with
    | zero => omega
    | succ k ih =>
      by_cases heq : k + 1 = s + 3
      · obtain rfl : k = s + 2 := by omega
        rw [qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Ξ _ _ (by omega),
          qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
          qwtCorootPrefix_succ P b Γ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
          hpref_le s le_rfl]
        have ha : ∀ (a x y z : N), ((a + x) + y) + z = a + ((x + y) + z) := fun _ _ _ _ ↦ by abel
        rw [ha, ha]; exact congrArg _ hqwtC
      · rw [qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
          ih (by omega) (by omega),
          hqwtC_out k (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hsplit_deg : ∀ {L : List ι} {d : DecoratedWalk P b L w} (hsL : s + 3 ≤ L.length),
      walkDeg' P b lam L d.1.1 d.1.2 =
        intPairing P (ybWindowWt P b lam L d.1.1 hsL) (qwtCorootPrefix P b L d.1.1 d.1.2 s) +
        ybWindowLocalDeg' P b lam L d.1.1 d.1.2 hsL +
        ((∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2),
            intPairing P (wtStep P b lam L d.1.1 t)
              (qwtCorootPrefix P b L d.1.1 d.1.2 (t.1 + 1))) -
         (∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2),
            degDownTerm P b lam L d.1.1 t) -
         (∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2),
            degStayTerm P b lam L d.1.1 d.1.2 t)) := fun {L} {d} hsL ↦ by
    have hqwL := ((isDecoratedWalk_iff P b L w d.1.1 d.1.2).mp d.2).1
    rw [walkDeg'_eq_sum, fin_sum_window_split hsL, fin_sum_window_split hsL,
      fin_sum_window_split hsL]
    set q₀ := qwtCorootPrefix P b L d.1.1 d.1.2 s
    have hq₀ := qwtCorootPrefix_mem_corootSpan P b L d.1.1 d.1.2 s
    have hm : ∀ t : Fin L.length, wtStep P b lam L d.1.1 t ∈ P.weightLattice := fun t ↦
      P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hqwL hlam t)
    have hc := qwtCorootStep_mem_corootSpan P b L d.1.1 d.1.2
    have hp0 := qwtCorootPrefix_succ P b L d.1.1 d.1.2 (k := s) (by omega)
    have hp1 : qwtCorootPrefix P b L d.1.1 d.1.2 (s + 2) = q₀ +
        (qwtCorootStep P b L d.1.1 d.1.2 ⟨s, by omega⟩ +
          qwtCorootStep P b L d.1.1 d.1.2 ⟨s + 1, by omega⟩) := by
      rw [qwtCorootPrefix_succ P b L _ _ (by omega), hp0, add_assoc]
    have hp2 : qwtCorootPrefix P b L d.1.1 d.1.2 (s + 3) = q₀ +
        (qwtCorootStep P b L d.1.1 d.1.2 ⟨s, by omega⟩ +
          qwtCorootStep P b L d.1.1 d.1.2 ⟨s + 1, by omega⟩ +
          qwtCorootStep P b L d.1.1 d.1.2 ⟨s + 2, by omega⟩) := by
      rw [qwtCorootPrefix_succ P b L _ _ (by omega), hp1, add_assoc, add_assoc]
    simp only [ybWindowLocalDeg', ybWindowWt]
    rw [intPairing_add_left P (add_mem (hm _) (hm _)) (hm _) hq₀,
      intPairing_add_left P (hm _) (hm _) hq₀, hp0, hp1, hp2,
      intPairing_add_right P (hm _) hq₀ (hc _),
      intPairing_add_right P (hm _) hq₀ (add_mem (hc _) (hc _)),
      intPairing_add_right P (hm _) hq₀ (add_mem (add_mem (hc _) (hc _)) (hc _))]; ring
  have hdeg' : walkDeg' P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg' P b lam Γ d₁.1.1 d₁.1.2 := by
    rw [hsplit_deg (hlen ▸ hs), hsplit_deg hs, hwt, hpref_le s le_rfl, hdeg]
    refine congrArg _ (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_)
    · refine fin_sum_outside_eq hlen _ _ fun t ht₁ ht₂ h0 h1 h2 ↦ ?_
      rw [hwt_out t ht₁ ht₂ h0 h1 h2]
      by_cases hlt : t < s
      · rw [hpref_le (t + 1) (by omega)]
      · rw [hpref_ge (t + 1) (by omega) (by omega)]
    · refine fin_sum_outside_eq hlen _ _ fun t ht₁ ht₂ h0 h1 h2 ↦ ?_
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1 h2; rw [degDownTerm, degDownTerm]
      exact ite_congr_any (by rw [mem_downStepSet, mem_downStepSet, hc, hsuc])
        (by simp [hroot t ht₁ ht₂ h0 h1 h2, hcolv t ht₁ ht₂ h0 h1 h2]) rfl
    · refine fin_sum_outside_eq hlen _ _ fun t ht₁ ht₂ h0 h1 h2 ↦ ?_
      rw [degStayTerm, degStayTerm]
      exact ite_congr_any (by rw [hss ht₁ ht₂ h0 h1 h2, hbb_out t ht₁ ht₂ h0 h1 h2])
        (by simp [hcolv t ht₁ ht₂ h0 h1 h2]) rfl
  exact ⟨hend, hqwt_tot, hqwtC_tot, hwt_tot,
    by rw [walkDeg_def, walkDeg_def, hqwt_tot, hqwtC_tot, hdeg']⟩

omit [Nonempty ι] in
private lemma yb_window_sign_outside {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length)
    {w : P.weylGroup} {d₁ : DecoratedWalk P b Γ w} {d₂ : DecoratedWalk P b Ξ w} {s : ℕ}
    (hroot : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → Ξ[t]'ht₂ = Γ[t]'ht₁)
    (hws_out : ∀ (k : ℕ) (hk₁ : k < Γ.length + 1) (hk₂ : k < Ξ.length + 1),
      k ≠ s + 1 → k ≠ s + 2 → d₂.1.1 ⟨k, hk₂⟩ = d₁.1.1 ⟨k, hk₁⟩)
    (hbb_out : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → d₂.1.2 ⟨t, ht₂⟩ = d₁.1.2 ⟨t, ht₁⟩) :
    ∏ t ∈ Finset.univ.filter (fun t : Fin Ξ.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2),
        stepSignFactor P b Ξ d₂.1.1 d₂.1.2 t =
      ∏ t ∈ Finset.univ.filter (fun t : Fin Γ.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1 ∧ t.1 ≠ s + 2),
        stepSignFactor P b Γ d₁.1.1 d₁.1.2 t := by
  refine fin_prod_outside_eq hlen _ _ fun t ht₁ ht₂ h0 h1 h2 ↦ ?_
  have hc : d₂.1.1 (⟨t, ht₂⟩ : Fin Ξ.length).castSucc = d₁.1.1 (⟨t, ht₁⟩ : Fin Γ.length).castSucc :=
    hws_out t (by omega) (by omega) h1 h2
  have hsuc : d₂.1.1 (⟨t, ht₂⟩ : Fin Ξ.length).succ = d₁.1.1 (⟨t, ht₁⟩ : Fin Γ.length).succ :=
    hws_out (t + 1) (by omega) (by omega) (by omega) (by omega)
  rw [stepSignFactor, stepSignFactor]
  exact congrArg₂ (· * ·)
    (ite_congr_any (by rw [mem_stepSet P, mem_stepSet P, hc, hsuc]; simp [hroot t ht₁ ht₂ h0 h1 h2])
      rfl rfl)
    (ite_congr_any (by rw [mem_staySimpleSet P b, mem_staySimpleSet P b, hc, hsuc,
      hbb_out t ht₁ ht₂ h0 h1 h2]; simp [hroot t ht₁ ht₂ h0 h1 h2]) rfl rfl)

/-- **Generic 3-step local-window reduction for `YBSameInv`**. -/
theorem ybSameInv_of_window {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {w : P.weylGroup}
    {d₁ : DecoratedWalk P b Γ w} {d₂ : DecoratedWalk P b Ξ w} {s : ℕ} (hs : s + 3 ≤ Γ.length)
    (hroot : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → Ξ[t]'ht₂ = Γ[t]'ht₁)
    (hcolv : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 →
      (AlcovePath.alcoveStepCoLevels P b lam Ξ)[t]'(by simp [ht₂]) =
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[t]'(by simp [ht₁]))
    (hws_out : ∀ (k : ℕ) (hk₁ : k < Γ.length + 1) (hk₂ : k < Ξ.length + 1),
      k ≠ s + 1 → k ≠ s + 2 → d₂.1.1 ⟨k, hk₂⟩ = d₁.1.1 ⟨k, hk₁⟩)
    (hbb_out : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → d₂.1.2 ⟨t, ht₂⟩ = d₁.1.2 ⟨t, ht₁⟩)
    (hsign : ybWindowSign P b Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) =
      ybWindowSign P b Γ d₁.1.1 d₁.1.2 hs)
    (hqwt : ybWindowQwt P b Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) = ybWindowQwt P b Γ d₁.1.1 d₁.1.2 hs)
    (hqwtC : ybWindowQwtCoroot P b Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) =
      ybWindowQwtCoroot P b Γ d₁.1.1 d₁.1.2 hs)
    (hwt : ybWindowWt P b lam Ξ d₂.1.1 (hlen ▸ hs) = ybWindowWt P b lam Γ d₁.1.1 hs)
    (hdeg : ybWindowLocalDeg' P b lam Ξ d₂.1.1 d₂.1.2 (hlen ▸ hs) =
      ybWindowLocalDeg' P b lam Γ d₁.1.1 d₁.1.2 hs) :
    YBSameInv P b lam d₁ d₂ := by
  refine ⟨?_, yb_window_core_invariants P b hlam hlen hs hroot hcolv hws_out hbb_out
    hqwt hqwtC hwt hdeg⟩
  rw [walkSign_eq_prod_stepSignFactor P b ((isDecoratedWalk_iff P b Ξ w _ _).mp d₂.2).1,
    walkSign_eq_prod_stepSignFactor P b ((isDecoratedWalk_iff P b Γ w _ _).mp d₁.2).1,
    fin_prod_window_split (hlen ▸ hs), fin_prod_window_split hs]
  exact congrArg₂ (· * ·) hsign (yb_window_sign_outside P b hlen hroot hws_out hbb_out)

/-- **Generic 3-step local-window reduction for `YBOppInv`**. -/
theorem ybOppInv_of_window {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ : List ι} {w : P.weylGroup} {d₁ d₂ : DecoratedWalk P b Γ w} {s : ℕ}
    (hs : s + 3 ≤ Γ.length)
    (hws_out : ∀ (k : ℕ) (hk : k < Γ.length + 1),
      k ≠ s + 1 → k ≠ s + 2 → d₂.1.1 ⟨k, hk⟩ = d₁.1.1 ⟨k, hk⟩)
    (hbb_out : ∀ (t : ℕ) (ht : t < Γ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → d₂.1.2 ⟨t, ht⟩ = d₁.1.2 ⟨t, ht⟩)
    (hsign : ybWindowSign P b Γ d₂.1.1 d₂.1.2 hs = -ybWindowSign P b Γ d₁.1.1 d₁.1.2 hs)
    (hqwt : ybWindowQwt P b Γ d₂.1.1 d₂.1.2 hs = ybWindowQwt P b Γ d₁.1.1 d₁.1.2 hs)
    (hqwtC : ybWindowQwtCoroot P b Γ d₂.1.1 d₂.1.2 hs =
      ybWindowQwtCoroot P b Γ d₁.1.1 d₁.1.2 hs)
    (hwt : ybWindowWt P b lam Γ d₂.1.1 hs = ybWindowWt P b lam Γ d₁.1.1 hs)
    (hdeg : ybWindowLocalDeg' P b lam Γ d₂.1.1 d₂.1.2 hs =
      ybWindowLocalDeg' P b lam Γ d₁.1.1 d₁.1.2 hs) :
    YBOppInv P b lam d₁ d₂ := by
  refine ⟨?_, yb_window_core_invariants P b hlam rfl hs (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ rfl) (fun k hk₁ _ h1 h2 ↦ hws_out k hk₁ h1 h2)
    (fun t ht₁ _ h0 h1 h2 ↦ hbb_out t ht₁ h0 h1 h2) hqwt hqwtC hwt hdeg⟩
  rw [walkSign_eq_prod_stepSignFactor P b ((isDecoratedWalk_iff P b Γ w _ _).mp d₂.2).1,
    walkSign_eq_prod_stepSignFactor P b ((isDecoratedWalk_iff P b Γ w _ _).mp d₁.2).1,
    fin_prod_window_split hs, fin_prod_window_split hs]
  have hout := yb_window_sign_outside P b (Γ := Γ) (Ξ := Γ) rfl (d₁ := d₁) (d₂ := d₂) (s := s)
    (fun _ _ _ _ _ _ ↦ rfl) (fun k hk₁ _ h1 h2 ↦ hws_out k hk₁ h1 h2)
    (fun t ht₁ _ h0 h1 h2 ↦ hbb_out t ht₁ h0 h1 h2)
  change ybWindowSign P b Γ d₂.1.1 d₂.1.2 hs * _ = -(ybWindowSign P b Γ d₁.1.1 d₁.1.2 hs * _)
  rw [hsign, hout, neg_mul]

private lemma step_stay_eval {lam : M} (hlam : lam ∈ P.weightLattice) {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) {t : Fin Γ.length} (heq : ws t.succ = ws t.castSucc) :
    let p := negRoot P (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) ∈ b.support ∧ bb t = true
    stepSignFactor P b Γ ws bb t = @ite ℤ p (Classical.propDecidable _) (-1) 1 ∧
    qwtStep P b Γ ws bb t = @ite M p (Classical.propDecidable _)
      (P.root (negRoot P (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))) 0 ∧
    qwtCorootStep P b Γ ws bb t = @ite N p (Classical.propDecidable _)
      (P.coroot (negRoot P (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))) 0 ∧
    wtStep P b lam Γ ws t = 0 ∧ degDownTerm P b lam Γ ws t = 0 ∧
    degStayTerm P b lam Γ ws bb t = @ite ℤ p (Classical.propDecidable _)
      ((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0 := by
  have hns : t ∉ stepSet P Γ ws := by simp [mem_stepSet, heq]
  have hnd : t ∉ downStepSet P b Γ ws := fun h ↦ hns (downStepSet_subset_stepSet P b Γ ws h)
  have hss : t ∈ staySimpleSet P b Γ ws ↔
      negRoot P (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) ∈ b.support := by
    simp [mem_staySimpleSet, heq]
  refine ⟨?_, ?_, ?_, by simp [wtStep_eq P b hws hlam, hns], by simp [degDownTerm, hnd], ?_⟩
  · simp only [stepSignFactor, hns, false_and, ↓reduceIte, one_mul]
    exact ite_congr_any (by rw [hss]) rfl rfl
  · simp only [qwtStep_def, hnd, ↓reduceIte, heq]; exact ite_congr_any (by rw [hss]) rfl rfl
  · simp only [qwtCorootStep_def, hnd, ↓reduceIte, heq]; exact ite_congr_any (by rw [hss]) rfl rfl
  · simp only [degStayTerm]; exact ite_congr_any (by rw [hss]) rfl rfl

private lemma step_move_eval {lam : M} (hlam : lam ∈ P.weightLattice) {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) {t : Fin Γ.length} (hne : ws t.succ ≠ ws t.castSucc) :
    let x := P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]
    let q : ℤ := @ite ℤ (t ∈ downStepSet P b Γ ws) (Classical.propDecidable _) 1 0
    stepSignFactor P b Γ ws bb t = -rootSign P b x ∧
    qwtStep P b Γ ws bb t = q • (rootSign P b x • P.root x) ∧
    qwtCorootStep P b Γ ws bb t = q • (rootSign P b x • P.coroot x) ∧
    wtStep P b lam Γ ws t =
      (-((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp))) • P.root x ∧
    degDownTerm P b lam Γ ws t =
      -q * rootSign P b x * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) ∧
    degStayTerm P b lam Γ ws bb t = 0 := by
  dsimp only
  have hs : t ∈ stepSet P Γ ws := (mem_stepSet P).mpr hne
  have hns : t ∉ staySimpleSet P b Γ ws := fun h ↦ hne ((mem_staySimpleSet P b).mp h).1
  have hperm : P.weylGroupToPerm (ws t.succ)⁻¹ Γ[t] =
      negRoot P (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) := by
    rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp hs, weylGroupToPerm_inv_ofIdx_mul]
  refine ⟨?_, ?_, ?_, by simp only [wtStep_eq P b hws hlam, hs, ↓reduceIte], ?_,
    by simp only [degStayTerm, hns, false_and, ↓reduceIte]⟩
  · by_cases hx : b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) <;>
      simp only [stepSignFactor, hs, hns, true_and, false_and, ↓reduceIte, mul_one,
        rootSign_def, hx]; norm_num
  · by_cases hd : t ∈ downStepSet P b Γ ws <;>
      simp only [qwtStep_def, hd, hns, false_and, ↓reduceIte, hperm, posRootAbs_negRoot,
        rootSign_smul_root, one_zsmul, zero_zsmul]
  · by_cases hd : t ∈ downStepSet P b Γ ws <;>
      simp only [qwtCorootStep_def, hd, hns, false_and, ↓reduceIte, hperm, posRootAbs_negRoot,
        rootSign_smul_coroot, one_zsmul, zero_zsmul]
  · by_cases hd : t ∈ downStepSet P b Γ ws
    · have hpos :=
        ((mem_downStepSet_iff_isQuantumEdge P b hws).mp hd).2.isPos_weylGroupToPerm_iff_not P b
      have heq : P.weylGroupToPerm (ws t.castSucc) (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) =
          Γ[t] := by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [heq] at hpos
      have hrs : rootSign P b Γ[t] = -rootSign P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) := by
        rw [rootSign_def, rootSign_def]
        by_cases hx : b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) <;>
          simp only [hx, hpos, not_true_eq_false, not_false_eq_true, ↓reduceIte]; norm_num
      simp only [degDownTerm, hd, ↓reduceIte, hrs]; ring
    · simp only [degDownTerm, hd, ↓reduceIte]; ring

private def mkDecoratedWalk_ybReplace {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length)
    {w : P.weylGroup} (d : DecoratedWalk P b Γ w) {s : ℕ} (hs : s + 3 ≤ Ξ.length)
    (hroot : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → t ≠ s + 2 → Ξ[t]'ht₂ = Γ[t]'ht₁)
    (u₁ u₂ : P.weylGroup) (c₀ c₁ c₂ : Bool)
    (hstep0 : u₁ = d.1.1 ⟨s, by omega⟩ ∨ (u₁ = ofIdx P (Ξ[s]'(by omega)) * d.1.1 ⟨s, by omega⟩ ∧
        TauCeti.QBGEdge P b (d.1.1 ⟨s, by omega⟩)
          (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Ξ[s]'(by omega))))))
    (hstep1 : u₂ = u₁ ∨ (u₂ = ofIdx P (Ξ[s + 1]'(by omega)) * u₁ ∧ TauCeti.QBGEdge P b u₁
          (TauCeti.posRootAbs P b (P.weylGroupToPerm u₁⁻¹ (Ξ[s + 1]'(by omega))))))
    (hstep2 : d.1.1 ⟨s + 3, by omega⟩ = u₂ ∨
      (d.1.1 ⟨s + 3, by omega⟩ = ofIdx P (Ξ[s + 2]'(by omega)) * u₂ ∧ TauCeti.QBGEdge P b u₂
          (TauCeti.posRootAbs P b (P.weylGroupToPerm u₂⁻¹ (Ξ[s + 2]'(by omega))))))
    (hbb0 : ¬ (u₁ = d.1.1 ⟨s, by omega⟩ ∧
      negRoot P (P.weylGroupToPerm u₁⁻¹ (Ξ[s]'(by omega))) ∈ b.support) → c₀ = false)
    (hbb1 : ¬ (u₂ = u₁ ∧
      negRoot P (P.weylGroupToPerm u₂⁻¹ (Ξ[s + 1]'(by omega))) ∈ b.support) → c₁ = false)
    (hbb2 : ¬ (d.1.1 ⟨s + 3, by omega⟩ = u₂ ∧
      negRoot P (P.weylGroupToPerm (d.1.1 ⟨s + 3, by omega⟩)⁻¹ (Ξ[s + 2]'(by omega))) ∈
        b.support) → c₂ = false) :
    DecoratedWalk P b Ξ w := by
  refine ⟨⟨ybReplaceWs P hlen s d.1.1 u₁ u₂, ybReplaceBb hlen s d.1.2 c₀ c₁ c₂⟩, ?_⟩
  obtain ⟨hqw, hbb⟩ := (isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2
  obtain ⟨h0, hsteps⟩ := (isQuantumWalk_iff P b Γ w d.1.1).mp hqw
  have hout : ∀ (t : Fin Ξ.length), t.1 ≠ s → t.1 ≠ s + 1 → t.1 ≠ s + 2 →
      ybReplaceWs P hlen s d.1.1 u₁ u₂ t.castSucc =
        d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).castSucc ∧
      ybReplaceWs P hlen s d.1.1 u₁ u₂ t.succ = d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).succ ∧
      Ξ[t] = Γ[(⟨t.1, by omega⟩ : Fin Γ.length)] := fun t ht0 ht1 ht2 ↦
    ⟨ybReplaceWs_of_ne P hlen d.1.1 u₁ u₂ ht1 ht2,
     ybReplaceWs_of_ne P hlen d.1.1 u₁ u₂ (by simp; omega) (by simp; omega),
     hroot t.1 (by omega) t.2 ht0 ht1 ht2⟩
  refine (isDecoratedWalk_iff P b Ξ w _ _).mpr ⟨(isQuantumWalk_iff P b Ξ w _).mpr ⟨?_, ?_⟩, ?_⟩
  · simpa [ybReplaceWs_def] using h0
  · intro t
    by_cases ht0 : t.1 = s
    · simpa [ybReplaceWs_def, ht0] using hstep0
    · by_cases ht1 : t.1 = s + 1
      · simpa [ybReplaceWs_def, ht1] using hstep1
      · by_cases ht2 : t.1 = s + 2
        · simpa [ybReplaceWs_def, ht2] using hstep2
        · obtain ⟨hc, hsuc, hr⟩ := hout t ht0 ht1 ht2
          dsimp only; rw [hc, hsuc, hr]; exact hsteps ⟨t.1, by omega⟩
  · intro t ht; rw [mem_staySimpleSet P b] at ht
    by_cases ht0 : t.1 = s
    · dsimp only; rw [ybReplaceBb_def]; simp only [ht0, ↓reduceIte]
      exact hbb0 fun h ↦ ht (by simpa [ybReplaceWs_def, ht0] using h)
    · by_cases ht1 : t.1 = s + 1
      · dsimp only; rw [ybReplaceBb_def]; simp only [ht1, show s + 1 ≠ s by omega, ↓reduceIte]
        exact hbb1 fun h ↦ ht (by simpa [ybReplaceWs_def, ht1] using h)
      · by_cases ht2 : t.1 = s + 2
        · dsimp only; rw [ybReplaceBb_def]
          simp only [ht2, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte]
          exact hbb2 fun h ↦ ht (by simpa [ybReplaceWs_def, ht2] using h)
        · obtain ⟨hc, hsuc, hr⟩ := hout t ht0 ht1 ht2
          dsimp only; rw [ybReplaceBb_of_ne hlen d.1.2 c₀ c₁ c₂ ht0 ht1 ht2]
          exact hbb ⟨t.1, by omega⟩ fun hm ↦ ht <| by
            rw [mem_staySimpleSet P b] at hm; dsimp only; rw [hc, hsuc, hr]; exact hm

end LocalWindow

/-! ### Window-move strata and invariant-preserving bijections -/

section WindowStrata

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Predicate holding when all three window steps stay (`w_s = w_{s+1} = w_{s+2} = w_{s+3}`). -/
def IsWindowAllStay {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  d.1.1 ⟨s + 1, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧ d.1.1 ⟨s + 2, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
  d.1.1 ⟨s + 3, by omega⟩ = d.1.1 ⟨s, by omega⟩

@[grind =] theorem isWindowAllStay_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) : IsWindowAllStay P b s hs d ↔
      d.1.1 ⟨s + 1, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 2, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 3, by omega⟩ = d.1.1 ⟨s, by omega⟩ := Iff.rfl

/-- Predicate holding when only the first window step `s` moves
(`w_s ≠ w_{s+1} = w_{s+2} = w_{s+3}`). -/
def IsWindowFirstMove {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  d.1.1 ⟨s + 1, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ ∧
  d.1.1 ⟨s + 2, by omega⟩ = d.1.1 ⟨s + 1, by omega⟩ ∧
  d.1.1 ⟨s + 3, by omega⟩ = d.1.1 ⟨s + 1, by omega⟩

@[grind =] theorem isWindowFirstMove_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) : IsWindowFirstMove P b s hs d ↔
      d.1.1 ⟨s + 1, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 2, by omega⟩ = d.1.1 ⟨s + 1, by omega⟩ ∧
      d.1.1 ⟨s + 3, by omega⟩ = d.1.1 ⟨s + 1, by omega⟩ := Iff.rfl

/-- Predicate holding when only the last window step `s+2` moves
(`w_s = w_{s+1} = w_{s+2} ≠ w_{s+3}`). -/
def IsWindowLastMove {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  d.1.1 ⟨s + 1, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧ d.1.1 ⟨s + 2, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
  d.1.1 ⟨s + 3, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩

@[grind =] theorem isWindowLastMove_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) : IsWindowLastMove P b s hs d ↔
      d.1.1 ⟨s + 1, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 2, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 3, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ := Iff.rfl

/-- Predicate holding when only the middle window step `s+1` moves
(`w_s = w_{s+1} ≠ w_{s+2} = w_{s+3}`). -/
def IsWindowMiddleMove {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  d.1.1 ⟨s + 1, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧ d.1.1 ⟨s + 2, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ ∧
  d.1.1 ⟨s + 3, by omega⟩ = d.1.1 ⟨s + 2, by omega⟩

@[grind =] theorem isWindowMiddleMove_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) : IsWindowMiddleMove P b s hs d ↔
      d.1.1 ⟨s + 1, by omega⟩ = d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 2, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 3, by omega⟩ = d.1.1 ⟨s + 2, by omega⟩ := Iff.rfl

/-- Predicate holding when all three window steps move (`w_s ≠ w_{s+1} ≠ w_{s+2} ≠ w_{s+3}`). -/
def IsWindowAllMove {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  d.1.1 ⟨s + 1, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ ∧
  d.1.1 ⟨s + 2, by omega⟩ ≠ d.1.1 ⟨s + 1, by omega⟩ ∧
  d.1.1 ⟨s + 3, by omega⟩ ≠ d.1.1 ⟨s + 2, by omega⟩

@[grind =] theorem isWindowAllMove_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) : IsWindowAllMove P b s hs d ↔
      d.1.1 ⟨s + 1, by omega⟩ ≠ d.1.1 ⟨s, by omega⟩ ∧
      d.1.1 ⟨s + 2, by omega⟩ ≠ d.1.1 ⟨s + 1, by omega⟩ ∧
      d.1.1 ⟨s + 3, by omega⟩ ≠ d.1.1 ⟨s + 2, by omega⟩ := Iff.rfl

variable [Nonempty ι]

private def windowAllStayMap (pre suf : List ι) (α β γ : ι) {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsWindowAllStay P b pre.length (by simp) d }) :
    { d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsWindowAllStay P b pre.length (by simp) d } := by
  have h1 := (isWindowAllStay_iff P b pre.length (by simp) d.1).mp d.2
  have hbb := ((isDecoratedWalk_iff P b _ w d.1.1.1 d.1.1.2).mp d.1.2).2
  obtain ⟨g0, g1, g2⟩ := ybRoot_get pre suf α γ β; obtain ⟨x0, x1, x2⟩ := ybRoot_get pre suf β γ α
  refine ⟨mkDecoratedWalk_ybReplace P b (ybLen_eq pre suf α γ β β γ α) d.1 (by simp)
      (ybRoot_out pre suf α γ β β γ α) (d.1.1.1 ⟨pre.length, by simp⟩)
      (d.1.1.1 ⟨pre.length, by simp⟩) (d.1.1.2 ⟨pre.length + 2, by simp⟩)
      (d.1.1.2 ⟨pre.length + 1, by simp⟩) (d.1.1.2 ⟨pre.length, by simp⟩)
      (Or.inl rfl) (Or.inl rfl) (Or.inl h1.2.2) ?_ ?_ ?_, ?_⟩
  · intro hn; refine hbb ⟨pre.length + 2, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm; simpa [x0, g2, h1.2.1, h1.2.2] using hm
  · intro hn; refine hbb ⟨pre.length + 1, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm; simpa [x1, g1, h1.1, h1.2.1] using hm
  · intro hn; refine hbb ⟨pre.length, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm; simpa [x2, g0, h1.1, h1.2.2] using hm
  · refine (isWindowAllStay_iff P b pre.length (by simp) _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp [mkDecoratedWalk_ybReplace, ybReplaceWs_def, h1.2.2]

omit [Nonempty ι] in
private lemma windowAllStayMap_invol (pre suf : List ι) (α β γ : ι) {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsWindowAllStay P b pre.length (by simp) d }) :
    windowAllStayMap P b pre suf β α γ (windowAllStayMap P b pre suf α β γ d) = d := by
  have h1 := (isWindowAllStay_iff P b pre.length (by simp) d.1).mp d.2
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · exact ybReplaceWs_invol P (ybLen_eq pre suf α γ β β γ α) pre.length (by simp) d.1.1.1 _ _ _ _
      (by simp [windowAllStayMap, mkDecoratedWalk_ybReplace, h1.1])
      (by simp [windowAllStayMap, mkDecoratedWalk_ybReplace, h1.2.1])
  · exact ybReplaceBb_invol (ybLen_eq pre suf α γ β β γ α) pre.length (by simp) d.1.1.2 _ _ _ _ _ _
      (by simp [windowAllStayMap, mkDecoratedWalk_ybReplace])
      (by simp [windowAllStayMap, mkDecoratedWalk_ybReplace])
      (by simp [windowAllStayMap, mkDecoratedWalk_ybReplace])

/-- **All-stay window bijection**: swaps `b_s ↔ b_{s+2}` on all-stay walks between
`pre ++ [α, α+β, β] ++ suf` and `pre ++ [β, α+β, α] ++ suf`. -/
noncomputable def windowAllStayEquiv (pre suf : List ι) (α β : ι) (w : P.weylGroup) :
    { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
        IsWindowAllStay P b pre.length (by simp) d } ≃
    { d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
        IsWindowAllStay P b pre.length (by simp) d } where
  toFun := windowAllStayMap P b pre suf α β (P.reflectionPerm α β)
  invFun := windowAllStayMap P b pre suf β α (P.reflectionPerm α β)
  left_inv := windowAllStayMap_invol P b pre suf α β (P.reflectionPerm α β)
  right_inv := windowAllStayMap_invol P b pre suf β α (P.reflectionPerm α β)

/-- **Invariant preservation for `windowAllStayEquiv`**. -/
theorem windowAllStayEquiv_sameInv [Archimedean R] [P.IsIrreducible] {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsWindowAllStay P b pre.length (by simp) d }) :
    YBSameInv P b lam d.1 (windowAllStayEquiv P b pre suf α β w d).1 := by
  classical
  have hΓs : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  set d₂ := (windowAllStayEquiv P b pre suf α β w d).1
  have h1 := (isWindowAllStay_iff P b pre.length (by simp) d.1).mp d.2
  have h1' :=
    (isWindowAllStay_iff P b pre.length (by simp) d₂).mp (windowAllStayEquiv P b pre suf α β w d).2
  have hqw₁ := ((isDecoratedWalk_iff P b _ w d.1.1.1 d.1.1.2).mp d.1.2).1
  have hqw₂ := ((isDecoratedWalk_iff P b _ w d₂.1.1 d₂.1.2).mp d₂.2).1
  obtain ⟨g0, g1, g2⟩ := ybRoot_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨x0, x1, x2⟩ := ybRoot_get pre suf β (P.reflectionPerm α β) α
  obtain ⟨hk2, hk0, _, hk1⟩ := alcoveStepCoLevels_ybA2_window P b hlam hαβ hβα hΓ
  have hws₂ : d₂.1.1 = ybReplaceWs P (ybLen_eq pre suf α _ β β _ α) pre.length d.1.1.1
      (d.1.1.1 ⟨pre.length, by simp⟩) (d.1.1.1 ⟨pre.length, by simp⟩) := rfl
  have hbb₂ : d₂.1.2 = ybReplaceBb (ybLen_eq pre suf α _ β β _ α) pre.length d.1.1.2
      (d.1.1.2 ⟨pre.length + 2, by simp⟩) (d.1.1.2 ⟨pre.length + 1, by simp⟩)
      (d.1.1.2 ⟨pre.length, by simp⟩) := rfl
  have hw0 : d₂.1.1 ⟨pre.length, by simp⟩ = d.1.1.1 ⟨pre.length, by simp⟩ := by
    rw [hws₂]; exact ybReplaceWs_of_ne P _ _ _ _ (by simp) (by simp)
  have hb0 : d₂.1.2 ⟨pre.length, by simp⟩ = d.1.1.2 ⟨pre.length + 2, by simp⟩ := by rw [hbb₂]; simp
  have hb1 : d₂.1.2 ⟨pre.length + 1, by simp⟩ = d.1.1.2 ⟨pre.length + 1, by simp⟩ := by
    rw [hbb₂]; simp
  have hb2 : d₂.1.2 ⟨pre.length + 2, by simp⟩ = d.1.1.2 ⟨pre.length, by simp⟩ := by
    rw [hbb₂]; simp
  obtain ⟨sΓ0, qΓ0, cΓ0, wΓ0, dΓ0, stΓ0⟩ :=
    step_stay_eval P b hlam hqw₁ d.1.1.2 (t := ⟨pre.length, by simp⟩) h1.1
  obtain ⟨sΓ1, qΓ1, cΓ1, wΓ1, dΓ1, stΓ1⟩ :=
    step_stay_eval P b hlam hqw₁ d.1.1.2 (t := ⟨pre.length + 1, by simp⟩) (h1.2.1.trans h1.1.symm)
  obtain ⟨sΓ2, qΓ2, cΓ2, wΓ2, dΓ2, stΓ2⟩ :=
    step_stay_eval P b hlam hqw₁ d.1.1.2 (t := ⟨pre.length + 2, by simp⟩)
      (h1.2.2.trans h1.2.1.symm)
  obtain ⟨sΞ0, qΞ0, cΞ0, wΞ0, dΞ0, stΞ0⟩ :=
    step_stay_eval P b hlam hqw₂ d₂.1.2 (t := ⟨pre.length, by simp⟩) h1'.1
  obtain ⟨sΞ1, qΞ1, cΞ1, wΞ1, dΞ1, stΞ1⟩ :=
    step_stay_eval P b hlam hqw₂ d₂.1.2 (t := ⟨pre.length + 1, by simp⟩) (h1'.2.1.trans h1'.1.symm)
  obtain ⟨sΞ2, qΞ2, cΞ2, wΞ2, dΞ2, stΞ2⟩ :=
    step_stay_eval P b hlam hqw₂ d₂.1.2 (t := ⟨pre.length + 2, by simp⟩)
      (h1'.2.2.trans h1'.2.1.symm)
  refine ybSameInv_of_window P b hlam (ybLen_eq pre suf α _ β β _ α) hΓs
    (ybRoot_out pre suf α _ β β _ α)
    (fun t ht₁ _ h0 h1 h2 ↦ alcoveStepCoLevels_ybA2_outside P b hαβ hβα hΓ ht₁ h0 h1 h2)
    (fun k _ _ h1 h2 ↦ by rw [hws₂]; exact ybReplaceWs_of_ne P _ _ _ _ h1 h2)
    (fun t _ _ h0 h1 h2 ↦ by rw [hbb₂]; exact ybReplaceBb_of_ne _ _ _ _ _ h0 h1 h2)
    ?_ ?_ ?_ ?_ ?_
  · simp only [ybWindowSign, sΓ0, sΓ1, sΓ2, sΞ0, sΞ1, sΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h1.1, h1.2.1, h1'.1, h1'.2.1, hw0, hb0, hb1, hb2, g0, g1, g2, x0, x1, x2]; ring
  · simp only [ybWindowQwt, qΓ0, qΓ1, qΓ2, qΞ0, qΞ1, qΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h1.1, h1.2.1, h1'.1, h1'.2.1, hw0, hb0, hb1, hb2, g0, g1, g2, x0, x1, x2]; abel
  · simp only [ybWindowQwtCoroot, cΓ0, cΓ1, cΓ2, cΞ0, cΞ1, cΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h1.1, h1.2.1, h1'.1, h1'.2.1, hw0, hb0, hb1, hb2, g0, g1, g2, x0, x1, x2]; abel
  · simp only [ybWindowWt, wΓ0, wΓ1, wΓ2, wΞ0, wΞ1, wΞ2]
  · dsimp only [ybWindowLocalDeg']
    rw [wΓ0, wΓ1, wΓ2, wΞ0, wΞ1, wΞ2, dΓ0, dΓ1, dΓ2, dΞ0, dΞ1, dΞ2, stΓ0, stΓ1, stΓ2,
      stΞ0, stΞ1, stΞ2]
    simp only [intPairing_zero_left, Fin.castSucc_mk, Fin.getElem_fin, h1.1, h1.2.1, h1'.1,
      h1'.2.1, hw0, hb0, hb1, hb2, g0, g1, g2, x0, x1, x2, hk0, hk1, hk2]; ring

private def windowFirstToLastMap (pre suf : List ι) (α β γ : ι) (hαγ : P.reflectionPerm α γ = β)
    {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsWindowFirstMove P b pre.length (by simp) d }) :
    { d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsWindowLastMove P b pre.length (by simp) d } := by
  have h2 := (isWindowFirstMove_iff P b pre.length (by simp) d.1).mp d.2
  obtain ⟨hqw, hbb⟩ := (isDecoratedWalk_iff P b _ w d.1.1.1 d.1.1.2).mp d.1.2
  obtain ⟨g0, g1, g2⟩ := ybRoot_get pre suf α γ β; obtain ⟨x0, x1, x2⟩ := ybRoot_get pre suf β γ α
  obtain ⟨hw1, hqbg0⟩ :=
    (((isQuantumWalk_iff P b _ w d.1.1.1).mp hqw).2 ⟨pre.length, by simp⟩).resolve_left h2.1
  simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g0] at hw1 hqbg0
  have hαβ : P.reflectionPerm α β = γ := by rw [← hαγ, RootPairing.reflectionPerm_self]
  refine ⟨mkDecoratedWalk_ybReplace P b (ybLen_eq pre suf α γ β β γ α) d.1 (by simp)
      (ybRoot_out pre suf α γ β β γ α) (d.1.1.1 ⟨pre.length, by simp⟩)
      (d.1.1.1 ⟨pre.length, by simp⟩) (d.1.1.2 ⟨pre.length + 1, by simp⟩)
      (d.1.1.2 ⟨pre.length + 2, by simp⟩) false (Or.inl rfl) (Or.inl rfl)
      (Or.inr ⟨by rw [h2.2.2, x2, hw1], by simpa [x2] using hqbg0⟩) ?_ ?_ (fun _ ↦ rfl), ?_⟩
  · intro hn; refine hbb ⟨pre.length + 1, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm
    have hp : P.weylGroupToPerm (d.1.1.1 ⟨pre.length + 2, by simp⟩)⁻¹ γ =
        P.weylGroupToPerm (d.1.1.1 ⟨pre.length, by simp⟩)⁻¹ β := by
      rw [h2.2.1, hw1, perm_inv_ofIdx_mul_apply, hαγ]
    exact ⟨rfl, by simpa only [Fin.succ_mk, Fin.getElem_fin, g1, x0, hp] using hm.2⟩
  · intro hn; refine hbb ⟨pre.length + 2, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm
    have hp : P.weylGroupToPerm (d.1.1.1 ⟨pre.length + 3, by simp⟩)⁻¹ β =
        P.weylGroupToPerm (d.1.1.1 ⟨pre.length, by simp⟩)⁻¹ γ := by
      rw [h2.2.2, hw1, perm_inv_ofIdx_mul_apply, hαβ]
    exact ⟨rfl, by simpa only [Fin.succ_mk, Fin.getElem_fin, g2, x1, hp] using hm.2⟩
  · refine (isWindowLastMove_iff P b pre.length (by simp) _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp [mkDecoratedWalk_ybReplace, ybReplaceWs_def, h2.2.2, h2.1]

private def windowLastToFirstMap (pre suf : List ι) (α β γ : ι) (hαγ : P.reflectionPerm α γ = β)
    {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
      IsWindowLastMove P b pre.length (by simp) d }) :
    { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsWindowFirstMove P b pre.length (by simp) d } := by
  have h3 := (isWindowLastMove_iff P b pre.length (by simp) d.1).mp d.2
  obtain ⟨hqw, hbb⟩ := (isDecoratedWalk_iff P b _ w d.1.1.1 d.1.1.2).mp d.1.2
  obtain ⟨g0, g1, g2⟩ := ybRoot_get pre suf α γ β; obtain ⟨x0, x1, x2⟩ := ybRoot_get pre suf β γ α
  obtain ⟨hw3, hqbg2⟩ :=
    (((isQuantumWalk_iff P b _ w d.1.1.1).mp hqw).2 ⟨pre.length + 2, by simp⟩).resolve_left
      (by simpa [h3.2.1] using h3.2.2)
  simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h3.2.1, x2] at hw3 hqbg2
  have hαβ : P.reflectionPerm α β = γ := by rw [← hαγ, RootPairing.reflectionPerm_self]
  refine ⟨mkDecoratedWalk_ybReplace P b (ybLen_eq pre suf β γ α α γ β) d.1 (by simp)
      (ybRoot_out pre suf β γ α α γ β) (d.1.1.1 ⟨pre.length + 3, by simp⟩)
      (d.1.1.1 ⟨pre.length + 3, by simp⟩) false (d.1.1.2 ⟨pre.length, by simp⟩)
      (d.1.1.2 ⟨pre.length + 1, by simp⟩) (Or.inr ⟨by rw [g0, hw3], by simpa [g0] using hqbg2⟩)
      (Or.inl rfl) (Or.inl rfl) (fun _ ↦ rfl) ?_ ?_, ?_⟩
  · intro hn; refine hbb ⟨pre.length, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm
    have hp : P.weylGroupToPerm (d.1.1.1 ⟨pre.length + 3, by simp⟩)⁻¹ γ =
        P.weylGroupToPerm (d.1.1.1 ⟨pre.length, by simp⟩)⁻¹ β := by
      rw [hw3, perm_inv_ofIdx_mul_apply, hαγ]
    exact ⟨rfl, by simpa only [Fin.succ_mk, Fin.getElem_fin, g1, x0, hp, h3.1] using hm.2⟩
  · intro hn; refine hbb ⟨pre.length + 1, by simp⟩ fun hm ↦ hn ?_
    rw [mem_staySimpleSet P b] at hm
    have hp : P.weylGroupToPerm (d.1.1.1 ⟨pre.length + 3, by simp⟩)⁻¹ β =
        P.weylGroupToPerm (d.1.1.1 ⟨pre.length, by simp⟩)⁻¹ γ := by
      rw [hw3, perm_inv_ofIdx_mul_apply, hαβ]
    exact ⟨rfl, by simpa only [Fin.succ_mk, Fin.getElem_fin, g2, x1, hp, h3.2.1] using hm.2⟩
  · refine (isWindowFirstMove_iff P b pre.length (by simp) _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp [mkDecoratedWalk_ybReplace, ybReplaceWs_def, h3.2.2]

private noncomputable def windowFirstToLastEquiv_gen (pre suf : List ι) (α β γ : ι)
    (hαγ : P.reflectionPerm α γ = β) (w : P.weylGroup) :
    { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
        IsWindowFirstMove P b pre.length (by simp) d } ≃
    { d : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w //
        IsWindowLastMove P b pre.length (by simp) d } where
  toFun := windowFirstToLastMap P b pre suf α β γ hαγ
  invFun := windowLastToFirstMap P b pre suf α β γ hαγ
  left_inv d := by
    have h2 := (isWindowFirstMove_iff P b pre.length (by simp) d.1).mp d.2
    have hbb0 : d.1.1.2 ⟨pre.length, by simp⟩ = false :=
      ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).2 ⟨pre.length, by simp⟩ (by
        simp [mem_staySimpleSet, h2.1])
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact ybReplaceWs_invol P (ybLen_eq pre suf α γ β β γ α) pre.length (by simp) d.1.1.1 _ _ _ _
        (by simp [windowFirstToLastMap, mkDecoratedWalk_ybReplace, h2.2.2])
        (by simp [windowFirstToLastMap, mkDecoratedWalk_ybReplace, h2.2.2, h2.2.1])
    · exact ybReplaceBb_invol (ybLen_eq pre suf α γ β β γ α) pre.length (by simp) d.1.1.2 _ _ _ _ _
        _ (by simp [hbb0]) (by simp [windowFirstToLastMap, mkDecoratedWalk_ybReplace])
        (by simp [windowFirstToLastMap, mkDecoratedWalk_ybReplace])
  right_inv d := by
    have h3 := (isWindowLastMove_iff P b pre.length (by simp) d.1).mp d.2
    have hbb2 : d.1.1.2 ⟨pre.length + 2, by simp⟩ = false :=
      ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).2 ⟨pre.length + 2, by simp⟩ (by
        simp [mem_staySimpleSet, h3.2.1, h3.2.2])
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact ybReplaceWs_invol P (ybLen_eq pre suf β γ α α γ β) pre.length (by simp) d.1.1.1 _ _ _ _
        (by simp [windowLastToFirstMap, mkDecoratedWalk_ybReplace, h3.1])
        (by simp [windowLastToFirstMap, mkDecoratedWalk_ybReplace, h3.2.1])
    · exact ybReplaceBb_invol (ybLen_eq pre suf β γ α α γ β) pre.length (by simp) d.1.1.2 _ _ _ _ _
        _ (by simp [windowLastToFirstMap, mkDecoratedWalk_ybReplace])
        (by simp [windowLastToFirstMap, mkDecoratedWalk_ybReplace]) (by simp [hbb2])

/-- **First-move ↔ last-move window bijection**: maps first-move walks on
`pre ++ [α, α+β, β] ++ suf` bijectively to last-move walks on `pre ++ [β, α+β, α] ++ suf`. -/
noncomputable def windowFirstToLastMoveEquiv (pre suf : List ι) (α β : ι) (w : P.weylGroup) :
    { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
        IsWindowFirstMove P b pre.length (by simp) d } ≃
    { d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
        IsWindowLastMove P b pre.length (by simp) d } :=
  windowFirstToLastEquiv_gen P b pre suf α β (P.reflectionPerm α β)
    (RootPairing.reflectionPerm_self P α β) w

/-- **Invariant preservation for `windowFirstToLastMoveEquiv`**. -/
theorem windowFirstToLastMoveEquiv_sameInv [Archimedean R] [P.IsIrreducible] {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsWindowFirstMove P b pre.length (by simp) d }) :
    YBSameInv P b lam d.1 (windowFirstToLastMoveEquiv P b pre suf α β w d).1 := by
  classical
  have hΓs : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  set d₂ := (windowFirstToLastMoveEquiv P b pre suf α β w d).1
  have h2 := (isWindowFirstMove_iff P b pre.length (by simp) d.1).mp d.2
  have h3 := (isWindowLastMove_iff P b pre.length (by simp) d₂).mp
    (windowFirstToLastMoveEquiv P b pre suf α β w d).2
  have hqw₁ := ((isDecoratedWalk_iff P b _ w d.1.1.1 d.1.1.2).mp d.1.2).1
  have hqw₂ := ((isDecoratedWalk_iff P b _ w d₂.1.1 d₂.1.2).mp d₂.2).1
  obtain ⟨g0, g1, g2⟩ := ybRoot_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨x0, x1, x2⟩ := ybRoot_get pre suf β (P.reflectionPerm α β) α
  obtain ⟨hk2, hk0, hl1, hk1⟩ := alcoveStepCoLevels_ybA2_window P b hlam hαβ hβα hΓ
  have hws₂ : d₂.1.1 = ybReplaceWs P (ybLen_eq pre suf α _ β β _ α) pre.length d.1.1.1
      (d.1.1.1 ⟨pre.length, by simp⟩) (d.1.1.1 ⟨pre.length, by simp⟩) := rfl
  have hbb₂ : d₂.1.2 = ybReplaceBb (ybLen_eq pre suf α _ β β _ α) pre.length d.1.1.2
      (d.1.1.2 ⟨pre.length + 1, by simp⟩) (d.1.1.2 ⟨pre.length + 2, by simp⟩) false := rfl
  set u := d.1.1.1 ⟨pre.length, by simp⟩
  have hw1 : d.1.1.1 ⟨pre.length + 1, by simp⟩ = ofIdx P α * u := by
    have hm := (mem_stepSet_iff_eq_ofIdx_mul P b hqw₁ (t := ⟨pre.length, by simp⟩)).mp
      ((mem_stepSet P).mpr h2.1)
    simpa only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, g0] using hm
  have hu₂ : d₂.1.1 ⟨pre.length, by simp⟩ = u := by
    rw [hws₂]; exact ybReplaceWs_of_ne P _ _ _ _ (by simp) (by simp)
  have hv3 : d₂.1.1 ⟨pre.length + 3, by simp⟩ = ofIdx P α * u := by
    rw [hws₂, ybReplaceWs_of_ne P _ _ _ _ (by simp) (by simp), h2.2.2, hw1]
  have hp1 : P.weylGroupToPerm (ofIdx P α * u)⁻¹ (P.reflectionPerm α β) =
      P.weylGroupToPerm u⁻¹ β := by
    rw [perm_inv_ofIdx_mul_apply, RootPairing.reflectionPerm_self]
  have hp2 : P.weylGroupToPerm (ofIdx P α * u)⁻¹ β =
      P.weylGroupToPerm u⁻¹ (P.reflectionPerm α β) :=
    perm_inv_ofIdx_mul_apply P u α β
  have hc0 : d₂.1.2 ⟨pre.length, by simp⟩ = d.1.1.2 ⟨pre.length + 1, by simp⟩ := by rw [hbb₂]; simp
  have hc1 : d₂.1.2 ⟨pre.length + 1, by simp⟩ = d.1.1.2 ⟨pre.length + 2, by simp⟩ := by
    rw [hbb₂]; simp
  have hqeq : (@ite ℤ ((⟨pre.length + 2, by simp⟩ : Fin _) ∈ downStepSet P b _ d₂.1.1)
      (Classical.propDecidable _) 1 0) =
      @ite ℤ ((⟨pre.length, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1.1)
        (Classical.propDecidable _) 1 0 :=
    ite_congr_any (by
      rw [mem_downStepSet, mem_downStepSet]; simp only [Fin.castSucc_mk, Fin.succ_mk, h3.2.1,
        hu₂, hv3, hw1, u]) rfl rfl
  obtain ⟨sΓ0, qΓ0, cΓ0, wΓ0, dΓ0, stΓ0⟩ :=
    step_move_eval P b hlam hqw₁ d.1.1.2 (t := ⟨pre.length, by simp⟩) h2.1
  obtain ⟨sΓ1, qΓ1, cΓ1, wΓ1, dΓ1, stΓ1⟩ :=
    step_stay_eval P b hlam hqw₁ d.1.1.2 (t := ⟨pre.length + 1, by simp⟩) h2.2.1
  obtain ⟨sΓ2, qΓ2, cΓ2, wΓ2, dΓ2, stΓ2⟩ :=
    step_stay_eval P b hlam hqw₁ d.1.1.2 (t := ⟨pre.length + 2, by simp⟩)
      (h2.2.2.trans h2.2.1.symm)
  obtain ⟨sΞ0, qΞ0, cΞ0, wΞ0, dΞ0, stΞ0⟩ :=
    step_stay_eval P b hlam hqw₂ d₂.1.2 (t := ⟨pre.length, by simp⟩) h3.1
  obtain ⟨sΞ1, qΞ1, cΞ1, wΞ1, dΞ1, stΞ1⟩ :=
    step_stay_eval P b hlam hqw₂ d₂.1.2 (t := ⟨pre.length + 1, by simp⟩) (h3.2.1.trans h3.1.symm)
  obtain ⟨sΞ2, qΞ2, cΞ2, wΞ2, dΞ2, stΞ2⟩ :=
    step_move_eval P b hlam hqw₂ d₂.1.2 (t := ⟨pre.length + 2, by simp⟩) (by
      simpa [Fin.castSucc_mk, Fin.succ_mk, h3.2.1] using h3.2.2)
  refine ybSameInv_of_window P b hlam (ybLen_eq pre suf α _ β β _ α) hΓs
    (ybRoot_out pre suf α _ β β _ α)
    (fun t ht₁ _ h0 h1 h2' ↦ alcoveStepCoLevels_ybA2_outside P b hαβ hβα hΓ ht₁ h0 h1 h2')
    (fun k _ _ h1 h2' ↦ by rw [hws₂]; exact ybReplaceWs_of_ne P _ _ _ _ h1 h2')
    (fun t _ _ h0 h1 h2' ↦ by rw [hbb₂]; exact ybReplaceBb_of_ne _ _ _ _ _ h0 h1 h2')
    ?_ ?_ ?_ ?_ ?_
  · simp only [ybWindowSign, sΓ0, sΓ1, sΓ2, sΞ0, sΞ1, sΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h2.2.1, h3.1, h3.2.1, hw1, hu₂, hc0, hc1, g0, g1, g2, x0, x1, x2, hp1, hp2]; ring
  · simp only [ybWindowQwt, qΓ0, qΓ1, qΓ2, qΞ0, qΞ1, qΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h2.2.1, h3.1, h3.2.1, hw1, hu₂, hc0, hc1, g0, g1, g2, x0, x1, x2, hp1, hp2, hqeq]; abel
  · simp only [ybWindowQwtCoroot, cΓ0, cΓ1, cΓ2, cΞ0, cΞ1, cΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h2.2.1, h3.1, h3.2.1, hw1, hu₂, hc0, hc1, g0, g1, g2, x0, x1, x2, hp1, hp2, hqeq]; abel
  · simp only [ybWindowWt, wΓ0, wΓ1, wΓ2, wΞ0, wΞ1, wΞ2, Fin.castSucc_mk, Fin.getElem_fin,
      h3.2.1, hu₂, g0, x2, hk2]; abel
  · dsimp only [ybWindowLocalDeg']
    rw [wΓ1, wΓ2, wΞ0, wΞ1, dΓ1, dΓ2, dΞ0, dΞ1, stΓ0, stΞ2, wΓ0, wΞ2, dΓ0, dΞ2,
      cΓ0, cΓ1, cΓ2, cΞ0, cΞ1, cΞ2, stΓ1, stΓ2, stΞ0, stΞ1]
    simp only [intPairing_zero_left, Fin.castSucc_mk, Fin.getElem_fin, h2.2.1, h3.1, h3.2.1,
      hw1, hu₂, hc0, hc1, g0, g1, g2, x0, x1, x2, hp1, hp2, hqeq, hk0, hk1, hk2]
    set l₀' := (AlcovePath.alcoveStepCoLevels P b lam
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf))[pre.length]'(by simp)
    set a := P.weylGroupToPerm u⁻¹ α; set c := P.weylGroupToPerm u⁻¹ β
    set ac := P.weylGroupToPerm u⁻¹ (P.reflectionPerm α β)
    have hm : (-l₀') • P.root a ∈ P.weightLattice :=
      Submodule.smul_mem _ _ (P.root_mem_weightLattice _)
    have hcs1 : (if negRoot P c ∈ b.support ∧ d.1.1.2 ⟨pre.length + 1, by simp⟩ = true then
        P.coroot (negRoot P c) else 0) ∈ P.corootSpan ℤ := by
      split_ifs <;> [exact Submodule.subset_span ⟨_, rfl⟩; exact zero_mem _]
    have hcs2 : (if negRoot P ac ∈ b.support ∧ d.1.1.2 ⟨pre.length + 2, by simp⟩ = true then
        P.coroot (negRoot P ac) else 0) ∈ P.corootSpan ℤ := by
      split_ifs <;> [exact Submodule.subset_span ⟨_, rfl⟩; exact zero_mem _]
    have hcq : (@ite ℤ ((⟨pre.length, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1.1)
        (Classical.propDecidable _) 1 0) • (rootSign P b a • P.coroot a) ∈ P.corootSpan ℤ :=
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    rw [intPairing_add_right P hm (add_mem hcs1 hcs2) hcq, intPairing_add_right P hm hcs1 hcs2]
    have hp_c : intPairing P ((-l₀') • P.root a) (P.coroot (negRoot P c)) = -l₀' := by
      rw [coroot_negRoot, ← neg_one_zsmul (P.coroot c), intPairing_zsmul_root_coroot,
        pairingIn_weylGroupToPerm, hαβ]; ring
    have hp_ac : intPairing P ((-l₀') • P.root a) (P.coroot (negRoot P ac)) = l₀' := by
      rw [coroot_negRoot, ← neg_one_zsmul (P.coroot ac), intPairing_zsmul_root_coroot,
        pairingIn_weylGroupToPerm, pairingIn_left_sum P hαβ]; ring
    split_ifs <;> simp only [intPairing_zero_right, hp_c, hp_ac, hl1] <;> ring

/-- **Last-move ↔ first-move window bijection**: maps last-move walks on
`pre ++ [α, α+β, β] ++ suf` bijectively to first-move walks on `pre ++ [β, α+β, α] ++ suf`. -/
noncomputable def windowLastToFirstMoveEquiv (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) (w : P.weylGroup) :
    { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
        IsWindowLastMove P b pre.length (by simp) d } ≃
    { d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
        IsWindowFirstMove P b pre.length (by simp) d } :=
  (windowFirstToLastEquiv_gen P b pre suf β α (P.reflectionPerm α β)
    (by rw [PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα,
      RootPairing.reflectionPerm_self]) w).symm

/-- **Invariant preservation for `windowLastToFirstMoveEquiv`**. -/
theorem windowLastToFirstMoveEquiv_sameInv [Archimedean R] [P.IsIrreducible] {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsWindowLastMove P b pre.length (by simp) d }) :
    YBSameInv P b lam d.1
      (windowLastToFirstMoveEquiv P b pre suf hαβ hβα w d).1 := by
  have hΞ : AlcovePath.IsAlcovePath P b lam (pre ++ [β, P.reflectionPerm α β, α] ++ suf) :=
    hΓ.of_yangBaxterStep P b (yangBaxterStep_ybA2 P pre suf hαβ hβα)
  have hmain : ∀ (γ : ι) (hγ_eq : P.reflectionPerm β α = γ)
      (hΞ' : AlcovePath.IsAlcovePath P b lam (pre ++ [β, γ, α] ++ suf))
      (d' : { d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
        IsWindowLastMove P b pre.length (by simp) d }),
      YBSameInv P b lam d'.1
        ((windowFirstToLastEquiv_gen P b pre suf β α γ
          (by rw [← hγ_eq, RootPairing.reflectionPerm_self]) w).symm d').1 := by
    rintro _ rfl hΞ' d'
    simpa [windowFirstToLastMoveEquiv] using
      (windowFirstToLastMoveEquiv_sameInv P b hlam pre suf hβα hαβ hΞ'
        ((windowFirstToLastMoveEquiv P b pre suf β α w).symm d')).symm
  exact hmain (P.reflectionPerm α β)
    (PaperLib.reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα).symm hΞ d

end WindowStrata

end PaperLib.SemiInfiniteFlag
