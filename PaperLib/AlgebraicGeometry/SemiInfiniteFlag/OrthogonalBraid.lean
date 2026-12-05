module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidCases

import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Type $A_1 \times A_1$ Yang–Baxter Invariance

Formalizes the orthogonal (`⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0`, `m = 2`) case of the Yang–Baxter
transformation `pre ++ [α, β] ++ suf ↦ pre ++ [β, α] ++ suf` for decorated quantum walks
 and proves invariance of `walkSum`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.yangBaxterSeq_two_of_pairingIn_zero`, `yangBaxterStep_ybA1A1`
* `RootPairing.SemiInfiniteFlag.qbgEdge_orthogonal_comm`
* `RootPairing.SemiInfiniteFlag.alcoveStepLevels_ybA1A1_outside`,
  `alcoveStepLevels_ybA1A1_window`, `alcoveStepCoLevels_ybA1A1_outside`,
  `alcoveStepCoLevels_ybA1A1_window`
* `RootPairing.SemiInfiniteFlag.yb2ReplaceWs`, `yb2ReplaceBb`
* `RootPairing.SemiInfiniteFlag.ybA1A1Equiv`, `ybA1A1Equiv_symm`, `ybA1A1Equiv_apply_ws_mid`,
  `ybA1A1Equiv_sameInv`
* `RootPairing.SemiInfiniteFlag.exists_yangBaxter_A1A1_equiv`, `walkSum_eq_of_yangBaxter_A1A1`
* `RootPairing.SemiInfiniteFlag.exists_ybA1A1Equiv_nontrivial_typeA_three`
-/

public section

namespace RootPairing.SemiInfiniteFlag

open PaperLib.SemiInfiniteFlag
open RootPairing.weylGroup (ofIdx)

/-! ### List indexing helpers for a 2-step window -/

section ListHelpers

private lemma yb2Len_eq {ι : Type*} (pre suf : List ι) (x y x' y' : ι) :
    (pre ++ [x, y] ++ suf).length = (pre ++ [x', y'] ++ suf).length := by simp

private lemma yb2Root_out {ι : Type*} (pre suf : List ι) (x y x' y' : ι) (t : ℕ)
    (ht₁ : t < (pre ++ [x, y] ++ suf).length) (ht₂ : t < (pre ++ [x', y'] ++ suf).length)
    (h0 : t ≠ pre.length) (h1 : t ≠ pre.length + 1) :
    (pre ++ [x', y'] ++ suf)[t]'ht₂ = (pre ++ [x, y] ++ suf)[t]'ht₁ := by
  by_cases hlt : t < pre.length
  · simp [List.append_assoc, List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp

private lemma yb2Root_get {ι : Type*} (pre suf : List ι) (x y : ι) :
    (pre ++ [x, y] ++ suf)[pre.length]'(by simp) = x ∧
    (pre ++ [x, y] ++ suf)[pre.length + 1]'(by simp) = y :=
  ⟨by simp [List.append_assoc, List.getElem_append_right],
   by simp [List.append_assoc, List.getElem_append_right]⟩

end ListHelpers

/-! ### Orthogonal rank-2 root, Weyl-group, and QBG diamond identities -/

section OrthogonalBasic

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

private lemma perm_inv_ofIdx_mul_apply₂ (u : P.weylGroup) (r x : ι) :
    P.weylGroupToPerm (ofIdx P r * u)⁻¹ x = P.weylGroupToPerm u⁻¹ (P.reflectionPerm r x) := by
  rw [mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq, map_mul, Equiv.Perm.mul_apply,
    RootPairing.weylGroupToPerm_ofIdx_apply]

variable [P.IsCrystallographic]

private lemma reflectionPerm_of_pairingIn_zero
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0) : P.reflectionPerm α β = β := by
  apply P.root.injective
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, hcomm β α, hαβ,
    zero_smul, sub_zero]

private lemma commute_ofIdx_of_pairingIn_zero
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0) : Commute (ofIdx P α) (ofIdx P β) :=
  RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal P ⟨by
    rw [← P.algebraMap_pairingIn ℤ, hαβ, map_zero], by
    rw [← P.algebraMap_pairingIn ℤ, hcomm β α, hαβ, map_zero]⟩

private lemma ofIdx_mul_comm_of_pairingIn_zero
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0) : ofIdx P α * ofIdx P β = ofIdx P β * ofIdx P α :=
  (commute_ofIdx_of_pairingIn_zero P hcomm hαβ).eq

/-- For orthogonal roots `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0`, the length-2 dihedral sequence is `[α, β]`. -/
theorem yangBaxterSeq_two_of_pairingIn_zero
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0) :
    AlcovePath.yangBaxterSeq P α β 2 = [α, β] := by
  simp only [AlcovePath.yangBaxterSeq_succ, AlcovePath.yangBaxterSeq_zero, List.map_nil,
    List.map_cons, reflectionPerm_of_pairingIn_zero P hcomm hαβ]

variable [CharZero R]

private lemma pairingIn_weylGroupToPerm₂ (u : P.weylGroup) (i j : ι) :
    P.pairingIn ℤ (P.weylGroupToPerm u i) (P.weylGroupToPerm u j) = P.pairingIn ℤ i j := by
  have h : P.pairing (P.weylGroupToPerm u i) (P.weylGroupToPerm u j) = P.pairing i j := by
    rw [← P.root_coroot'_eq_pairing, ← P.root_coroot'_eq_pairing, ← P.weylGroup_apply_root,
      P.coroot'_weylGroupToPerm_smul]
  exact FaithfulSMul.algebraMap_injective ℤ R <| by simpa only [← P.algebraMap_pairingIn ℤ] using h

private lemma pairingIn_posRootAbs_zero (b : P.Base) {i j : ι}
    (hij : P.pairingIn ℤ i j = 0) :
    P.pairingIn ℤ (TauCeti.posRootAbs P b i) (TauCeti.posRootAbs P b j) = 0 := by
  by_cases hi : b.IsPos i <;> by_cases hj : b.IsPos j
  · rwa [TauCeti.posRootAbs_of_isPos P b hi, TauCeti.posRootAbs_of_isPos P b hj]
  · rw [TauCeti.posRootAbs_of_isPos P b hi, TauCeti.posRootAbs_of_isNeg P b hj,
      P.pairingIn_reflectionPerm_self_right, hij, neg_zero]
  · rw [TauCeti.posRootAbs_of_isNeg P b hi, TauCeti.posRootAbs_of_isPos P b hj,
      P.pairingIn_reflectionPerm_self_left, hij, neg_zero]
  · rw [TauCeti.posRootAbs_of_isNeg P b hi, TauCeti.posRootAbs_of_isNeg P b hj,
      P.pairingIn_reflectionPerm_self_left, P.pairingIn_reflectionPerm_self_right, hij, neg_zero,
      neg_zero]

/-- Replacing `[α, β]` by `[β, α]` when `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0` is a Yang–Baxter step
`AlcovePath.YangBaxterStep`. -/
theorem yangBaxterStep_ybA1A1 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) :
    AlcovePath.YangBaxterStep P (pre ++ [α, β] ++ suf) (pre ++ [β, α] ++ suf) := by
  have hc := commute_ofIdx_of_pairingIn_zero P hcomm hαβ
  have hsq : (ofIdx P α * ofIdx P β) ^ 2 = 1 := by
    rw [hc.mul_pow, pow_two, pow_two, RootPairing.weylGroup.ofIdx_mul_self,
      RootPairing.weylGroup.ofIdx_mul_self, one_mul]
  have hne : ofIdx P α * ofIdx P β ≠ 1 := by
    intro h1
    have heq : ofIdx P β = ofIdx P α := by
      simpa [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self] using congrArg (ofIdx P α * ·) h1
    have hperm : P.reflectionPerm β β = P.reflectionPerm α β := by
      simpa only [RootPairing.weylGroupToPerm_ofIdx_apply] using
        congrArg (fun g ↦ P.weylGroupToPerm g β) heq
    rw [reflectionPerm_of_pairingIn_zero P hcomm hαβ] at hperm
    have h2 := congrArg (fun k ↦ P.pairingIn ℤ k β) hperm
    rw [P.pairingIn_reflectionPerm_self_left, P.pairingIn_same] at h2; omega
  have h1 := yangBaxterSeq_two_of_pairingIn_zero P hcomm hαβ
  have h2 := yangBaxterSeq_two_of_pairingIn_zero P hcomm (hcomm α β ▸ hαβ)
  rw [← h1, ← h2]
  exact AlcovePath.YangBaxterStep.mk pre suf α β 2 (by omega) le_rfl (orderOf_eq_prime hsq hne)

end OrthogonalBasic

section OrthogonalQBG

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma qbgEdge_orthogonal_mp
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0) (x : P.weylGroup)
    (h1 : TauCeti.QBGEdge P b x α) (h2 : TauCeti.QBGEdge P b (x * ofIdx P α) β) :
    TauCeti.QBGEdge P b x β ∧ TauCeti.QBGEdge P b (x * ofIdx P β) α := by
  have hα : b.IsPos α := h1.isPos; have hβ : b.IsPos β := h2.isPos
  have hmul : x * ofIdx P β * ofIdx P α = x * ofIdx P α * ofIdx P β := by
    rw [mul_assoc, ofIdx_mul_comm_of_pairingIn_zero P hcomm (hcomm α β ▸ hαβ), ← mul_assoc]
  have hperm_αβ : P.weylGroupToPerm (x * ofIdx P α) β = P.weylGroupToPerm x β := by
    rw [map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      reflectionPerm_of_pairingIn_zero P hcomm hαβ]
  have hperm_βα : P.weylGroupToPerm (x * ofIdx P β) α = P.weylGroupToPerm x α := by
    rw [map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      reflectionPerm_of_pairingIn_zero P hcomm (hcomm α β ▸ hαβ)]
  have hlb_β : ((TauCeti.weylCoxeterSystem P b).length x : ℤ) - 2 * b.height β + 1 ≤
      ((TauCeti.weylCoxeterSystem P b).length (x * ofIdx P β) : ℤ) := by
    simpa only [TauCeti.posRootAbs_of_isPos P b hβ] using
      TauCeti.intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm x β
  have hlb_α : ((TauCeti.weylCoxeterSystem P b).length (x * ofIdx P β) : ℤ) - 2 * b.height α + 1 ≤
      ((TauCeti.weylCoxeterSystem P b).length (x * ofIdx P α * ofIdx P β) : ℤ) := by
    rw [← hmul]; simpa only [TauCeti.posRootAbs_of_isPos P b hα] using
      TauCeti.intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm (x * ofIdx P β) α
  have hhf_α := TauCeti.height_flip_eq_height_of_comm P b hcomm α
  have hhf_β := TauCeti.height_flip_eq_height_of_comm P b hcomm β
  have mkB : ∀ (y : P.weylGroup) (r : ι), b.IsPos r →
      (TauCeti.weylCoxeterSystem P b).length (y * ofIdx P r) =
        (TauCeti.weylCoxeterSystem P b).length y + 1 → TauCeti.QBGEdge P b y r :=
    fun y r hr hl ↦ (TauCeti.qbgEdge_iff P b y r).mpr
      (Or.inl ((TauCeti.isBruhatEdge_iff P b y r).mpr ⟨hr, hl⟩))
  have mkQ : ∀ (y : P.weylGroup) (r : ι), b.IsPos r →
      ((TauCeti.weylCoxeterSystem P b).length (y * ofIdx P r) : ℤ) =
        ((TauCeti.weylCoxeterSystem P b).length y : ℤ) - 2 * b.flip.height r + 1 →
      TauCeti.QBGEdge P b y r :=
    fun y r hr hl ↦ (TauCeti.qbgEdge_iff P b y r).mpr
      (Or.inr ((TauCeti.isQuantumEdge_iff P b y r).mpr ⟨hr, hl⟩))
  rcases (TauCeti.qbgEdge_iff P b _ _).mp h1 with hb1 | hq1 <;>
    rcases (TauCeti.qbgEdge_iff P b _ _).mp h2 with hb2 | hq2
  · have hlt1 := (TauCeti.length_lt_length_mul_ofIdx_iff P b x β).mpr
      (iff_of_true (hperm_αβ ▸ hb2.isPos_weylGroupToPerm P b) hβ)
    have hlt2 := (TauCeti.length_lt_length_mul_ofIdx_iff P b (x * ofIdx P β) α).mpr
      (iff_of_true (hperm_βα.symm ▸ hb1.isPos_weylGroupToPerm P b) hα)
    rw [hmul] at hlt2; have hl1 := hb1.length_eq; have hl2 := hb2.length_eq
    exact ⟨mkB x β hβ (by omega), mkB (x * ofIdx P β) α hα (by rw [hmul]; omega)⟩
  · have hlt2 := (TauCeti.length_lt_length_mul_ofIdx_iff P b (x * ofIdx P β) α).mpr
      (iff_of_true (hperm_βα.symm ▸ hb1.isPos_weylGroupToPerm P b) hα)
    rw [hmul] at hlt2; have hl1 := hb1.length_eq; have hl2 := hq2.length_eq
    exact ⟨mkQ x β hβ (by omega), mkB (x * ofIdx P β) α hα (by rw [hmul]; omega)⟩
  · have hlt1 := (TauCeti.length_lt_length_mul_ofIdx_iff P b x β).mpr
      (iff_of_true (hperm_αβ ▸ hb2.isPos_weylGroupToPerm P b) hβ)
    have hl1 := hq1.length_eq; have hl2 := hb2.length_eq
    exact ⟨mkB x β hβ (by omega), mkQ (x * ofIdx P β) α hα (by rw [hmul]; omega)⟩
  · have hl1 := hq1.length_eq; have hl2 := hq2.length_eq
    exact ⟨mkQ x β hβ (by omega), mkQ (x * ofIdx P β) α hα (by rw [hmul]; omega)⟩

/-- **Orthogonal QBG diamond equivalence**: for orthogonal roots `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0`,
a 2-step QBG path `x →^α x s_α →^β x s_α s_β` exists if and only if
`x →^β x s_β →^α x s_β s_α` exists. -/
theorem qbgEdge_orthogonal_comm
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0) (x : P.weylGroup) :
    (TauCeti.QBGEdge P b x α ∧ TauCeti.QBGEdge P b (x * ofIdx P α) β) ↔
      (TauCeti.QBGEdge P b x β ∧ TauCeti.QBGEdge P b (x * ofIdx P β) α) :=
  ⟨fun ⟨h1, h2⟩ ↦ qbgEdge_orthogonal_mp P b hcomm hαβ x h1 h2,
   fun ⟨h1, h2⟩ ↦ qbgEdge_orthogonal_mp P b hcomm (hcomm α β ▸ hαβ) x h1 h2⟩

end OrthogonalQBG

/-! ### Level and colevel swap identities for type $A_1 \times A_1$ -/

section LevelIdentities

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

omit [Archimedean R] [Finite ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
private lemma affRootAct_weightAffineRefl_zero {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (l₀ l₁ : ℤ) :
    AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
      (AlcovePath.weightAffineRefl_mem_affineWeylGroup P α l₀)) (β, l₁) = (β, l₁) := by
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun y ↦ ?_
  obtain ⟨z, rfl⟩ := (AlcovePath.weightAffineRefl P α l₀).surjective y
  rw [AffineCoxeter.root'_affRootAct_sub]
  change P.coroot' β z - (l₁ : R) =
    P.coroot' β (AlcovePath.weightAffineRefl P α l₀ z) - (l₁ : R)
  have h0 : P.pairing α β = (0 : R) := by simpa [hαβ] using (P.algebraMap_pairingIn ℤ α β).symm
  rw [AlcovePath.weightAffineRefl_apply, map_add, map_smul, P.reflection_apply, map_sub, map_smul,
    P.root_coroot'_eq_pairing, h0]; ring

private lemma alcoveStepLevelsFrom_ybA1A1_side {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (gg : P.flip.affineWeylGroup) (a₁ a₂ : Option b.flip.support) (l₀ l₁ : ℤ)
    (hp₁ : AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2)
      (AlcovePath.wallNegRoot P b a₁) = (α, l₀))
    (hp₂ : AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2)
      (AlcovePath.wallNegRoot P b a₂) = (β, l₁)) :
    AlcovePath.alcoveStepLevelsFrom P b (gg.1 '' AlcovePath.weightAlcove P b) [α, β] =
      [l₀, l₁] := by
  have hgg := P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2
  have hmk : ∀ (u : P.flip.affineWeylGroup) (a : Option b.flip.support) (r : ι) (k : ℤ),
      AffineCoxeter.affRootAct P.flip (P.flip.affineWeylGroup_le_extendedAffineWeylGroup u.2)
        (AlcovePath.wallNegRoot P b a) = (r, k) →
      AlcovePath.IsAlcoveStep P b (u.1 '' AlcovePath.weightAlcove P b)
        ((u * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 '' AlcovePath.weightAlcove P b)
        r k := fun u a r k h ↦
    (AlcovePath.isAlcoveStep_iff_exists_affineSimpleRefl P b u _ r k).mpr ⟨a, rfl, h.symm⟩
  have hgs₁ : (gg * AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).1 =
      AlcovePath.weightAffineRefl P α l₀ * gg.1 := by
    have himg := (hmk gg a₁ α l₀ hp₁).eq_image_weightAffineRefl P b
    rw [← Set.image_comp, ← AffineEquiv.coe_mul] at himg
    exact congrArg Subtype.val (AlcovePath.eq_of_image_weightAlcove_eq P b
      (g₂ := ⟨AlcovePath.weightAffineRefl P α l₀ * gg.1,
        mul_mem (AlcovePath.weightAffineRefl_mem_affineWeylGroup P α l₀) gg.2⟩) himg)
  have hrα := P.flip.affineWeylGroup_le_extendedAffineWeylGroup
    (AlcovePath.weightAffineRefl_mem_affineWeylGroup P α l₀)
  rw [AlcovePath.alcoveStepLevelsFrom_cons_of_step P b (hmk gg a₁ α l₀ hp₁),
    AlcovePath.alcoveStepLevelsFrom_cons_of_step P b (hmk _ a₂ β l₁ <| by
      simpa only [hgs₁] using (AffineCoxeter.affRootAct_mul P.flip hrα hgg _).trans
        (by rw [hp₂, affRootAct_weightAffineRefl_zero P hαβ l₀ l₁])),
    AlcovePath.alcoveStepLevelsFrom_nil]

private lemma alcoveStepLevels_ybA1A1_decomp (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf)) :
    ∃ (p q : List ℤ) (l₀ l₁ : ℤ), p.length = pre.length ∧ q.length = suf.length ∧
      AlcovePath.alcoveStepLevels P b (pre ++ [α, β] ++ suf) = p ++ [l₀, l₁] ++ q ∧
      AlcovePath.alcoveStepLevels P b (pre ++ [β, α] ++ suf) = p ++ [l₁, l₀] ++ q := by
  rw [AlcovePath.isAlcovePath_def, List.append_assoc] at hΓ
  obtain ⟨A₁, hpre, hrest⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hΓ
  obtain ⟨A₂, hmid, _⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hrest
  have hmid' : AlcovePath.IsAlcovePathFrom P b A₁ A₂ [β, α] :=
    hmid.of_yangBaxterStep P b (by simpa using yangBaxterStep_ybA1A1 P hcomm [] [] hαβ)
  obtain ⟨g, hg, rfl⟩ := (AlcovePath.isAlcove_iff P b).mp (hmid.start_isAlcove P b)
  obtain ⟨h, hh, rfl⟩ := (AlcovePath.isAlcove_iff P b).mp (hmid.end_isAlcove P b)
  let gg : P.flip.affineWeylGroup := ⟨g, hg⟩
  have hgg := P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg.2
  obtain ⟨ω₁, _, hω₁⟩ :=
    AlcovePath.exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom P b gg ⟨h, hh⟩ hmid
  have hlen₁ : ω₁.length = 2 := by simpa using congrArg List.length hω₁
  rcases ω₁ with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen₁
  simp only [AlcovePath.wordToAlcoveRootsFrom_cons, AlcovePath.wordToAlcoveRootsFrom_nil,
    List.cons.injEq, and_true] at hω₁
  obtain ⟨hα_eq, hβ_eq⟩ := hω₁
  have hβ_w₂ : AlcovePath.affRootPerm P hgg (AlcovePath.wallNegRoot P b a₂).1 = β := by
    rw [AlcovePath.affRootPerm_mul P hgg (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).2),
      AlcovePath.affRootPerm_affineSimpleRefl, AlcovePath.affRootPerm_reflectionPerm,
      hα_eq] at hβ_eq
    exact (P.reflectionPerm α).injective
      (hβ_eq.trans (reflectionPerm_of_pairingIn_zero P hcomm hαβ).symm)
  set l₀ := (AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₁)).2
  set l₁ := (AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₂)).2
  have hp₁ : AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₁) = (α, l₀) :=
    Prod.ext ((AlcovePath.affRootAct_fst_eq_affRootPerm P hgg _).trans hα_eq) rfl
  have hp₂ : AffineCoxeter.affRootAct P.flip hgg (AlcovePath.wallNegRoot P b a₂) = (β, l₁) :=
    Prod.ext ((AlcovePath.affRootAct_fst_eq_affRootPerm P hgg _).trans hβ_w₂) rfl
  have hL := alcoveStepLevelsFrom_ybA1A1_side P b hαβ gg a₁ a₂ l₀ l₁ hp₁ hp₂
  have hR := alcoveStepLevelsFrom_ybA1A1_side P b (hcomm α β ▸ hαβ) gg a₂ a₁ l₁ l₀ hp₂ hp₁
  refine ⟨AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre,
    AlcovePath.alcoveStepLevelsFrom P b (h '' AlcovePath.weightAlcove P b) suf, l₀, l₁,
    AlcovePath.length_alcoveStepLevelsFrom P b _ pre,
    AlcovePath.length_alcoveStepLevelsFrom P b _ suf, ?_, ?_⟩
  · rw [AlcovePath.alcoveStepLevels_def, List.append_assoc,
      AlcovePath.alcoveStepLevelsFrom_append P b hpre,
      AlcovePath.alcoveStepLevelsFrom_append P b hmid, hL, List.append_assoc]
  · rw [AlcovePath.alcoveStepLevels_def, List.append_assoc,
      AlcovePath.alcoveStepLevelsFrom_append P b hpre,
      AlcovePath.alcoveStepLevelsFrom_append P b hmid', hR, List.append_assoc]

/-- **Outside-window level agreement for a type $A_1 \times A_1$ Yang–Baxter move**. -/
theorem alcoveStepLevels_ybA1A1_outside (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf))
    {t : ℕ} (ht : t < (pre ++ [α, β] ++ suf).length)
    (h0 : t ≠ pre.length) (h1 : t ≠ pre.length + 1) :
    (AlcovePath.alcoveStepLevels P b (pre ++ [β, α] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepLevels, List.length_append, List.length_cons,
          List.length_nil] at ht ⊢; omega) =
      (AlcovePath.alcoveStepLevels P b (pre ++ [α, β] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepLevels]; exact ht) := by
  obtain ⟨p, q, l₀, l₁, hp, hq, hL, hR⟩ := alcoveStepLevels_ybA1A1_decomp P b hcomm hαβ hΓ
  simp only [hL, hR]
  exact yb2Root_out p q l₀ l₁ l₁ l₀ t (by simp [hp, hq] at ht ⊢; omega)
    (by simp [hp, hq] at ht ⊢; omega) (by omega) (by omega)

/-- **Window level swap identities for type $A_1 \times A_1$**: `k_{s+2} = l_{s+1}` and
`k_{s+1} = l_{s+2}`. -/
theorem alcoveStepLevels_ybA1A1_window (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf)) :
    let Γ := pre ++ [α, β] ++ suf; let Ξ := pre ++ [β, α] ++ suf; let s := pre.length
    (AlcovePath.alcoveStepLevels P b Ξ)[s + 1]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Ξ)[s]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s + 1]'(by simp [Γ, s]) := by
  dsimp only
  obtain ⟨p, q, l₀, l₁, hp, _, hL, hR⟩ := alcoveStepLevels_ybA1A1_decomp P b hcomm hαβ hΓ
  obtain ⟨g0, g1⟩ := yb2Root_get p q l₀ l₁; obtain ⟨x0, x1⟩ := yb2Root_get p q l₁ l₀
  simp only [hL, hR, ← hp, g0, g1, x0, x1, and_self]

/-- **Outside-window colevel agreement for a type $A_1 \times A_1$ Yang–Baxter move**. -/
theorem alcoveStepCoLevels_ybA1A1_outside (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf))
    {t : ℕ} (ht : t < (pre ++ [α, β] ++ suf).length)
    (h0 : t ≠ pre.length) (h1 : t ≠ pre.length + 1) :
    (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, α] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepCoLevels, List.length_append, List.length_cons,
          List.length_nil] at ht ⊢; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, β] ++ suf))[t]'(by
        simp only [AlcovePath.length_alcoveStepCoLevels]; exact ht) := by
  rw [AlcovePath.getElem_alcoveStepCoLevels, AlcovePath.getElem_alcoveStepCoLevels,
    alcoveStepLevels_ybA1A1_outside P b hcomm hαβ hΓ ht h0 h1,
    yb2Root_out pre suf α β β α t ht _ h0 h1]

/-- **Window colevel swap identities for type $A_1 \times A_1$**: `k'_{s+2} = l'_{s+1}` and
`k'_{s+1} = l'_{s+2}`. -/
theorem alcoveStepCoLevels_ybA1A1_window (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf)) :
    let Γ := pre ++ [α, β] ++ suf; let Ξ := pre ++ [β, α] ++ suf; let s := pre.length
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s + 1]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 1]'(by simp [Γ, s]) := by
  dsimp only
  obtain ⟨hl0, hl1⟩ := alcoveStepLevels_ybA1A1_window P b hcomm hαβ hΓ
  obtain ⟨hg0, hg1⟩ := yb2Root_get pre suf α β; obtain ⟨hx0, hx1⟩ := yb2Root_get pre suf β α
  simp only [AlcovePath.getElem_alcoveStepCoLevels, hg0, hg1, hx0, hx1, hl0, hl1, and_self]

end LevelIdentities

/-! ### 2-step local window replacements -/

section WindowReplace2

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Replaces the middle vertex `w_{s+1}` of a walk `ws` by `u` across a 2-step window `{s, s+1}`. -/
def yb2ReplaceWs {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (u : P.weylGroup) :
    Fin (Ξ.length + 1) → P.weylGroup := fun k ↦
  if k.1 = s + 1 then u else ws ⟨k.1, by omega⟩

lemma yb2ReplaceWs_def {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (u : P.weylGroup) (k : Fin (Ξ.length + 1)) :
    yb2ReplaceWs P hlen s ws u k = if k.1 = s + 1 then u else ws ⟨k.1, by omega⟩ := (rfl)

@[simp, grind =] theorem yb2ReplaceWs_mid {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 2 ≤ Ξ.length) (ws : Fin (Γ.length + 1) → P.weylGroup) (u : P.weylGroup) :
    yb2ReplaceWs P hlen s ws u ⟨s + 1, by omega⟩ = u := by simp [yb2ReplaceWs_def]

@[simp, grind =] theorem yb2ReplaceWs_of_ne {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (ws : Fin (Γ.length + 1) → P.weylGroup) (u : P.weylGroup) {k : Fin (Ξ.length + 1)}
    (h1 : k.1 ≠ s + 1) :
    yb2ReplaceWs P hlen s ws u k = ws ⟨k.1, by omega⟩ := by simp [yb2ReplaceWs_def, h1]

/-- Replaces decoration values on `{s, s+1}` by `c₀, c₁`. -/
def yb2ReplaceBb {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (bb : Fin Γ.length → Bool) (c₀ c₁ : Bool) : Fin Ξ.length → Bool := fun t ↦
  if t.1 = s then c₀ else if t.1 = s + 1 then c₁ else bb ⟨t.1, by omega⟩

lemma yb2ReplaceBb_def {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) (s : ℕ)
    (bb : Fin Γ.length → Bool) (c₀ c₁ : Bool) (t : Fin Ξ.length) :
    yb2ReplaceBb hlen s bb c₀ c₁ t =
      if t.1 = s then c₀ else if t.1 = s + 1 then c₁ else bb ⟨t.1, by omega⟩ := (rfl)

@[simp, grind =] theorem yb2ReplaceBb_zero {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 2 ≤ Ξ.length) (bb : Fin Γ.length → Bool) (c₀ c₁ : Bool) :
    yb2ReplaceBb hlen s bb c₀ c₁ ⟨s, by omega⟩ = c₀ := by simp [yb2ReplaceBb_def]

@[simp, grind =] theorem yb2ReplaceBb_one {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (hs : s + 2 ≤ Ξ.length) (bb : Fin Γ.length → Bool) (c₀ c₁ : Bool) :
    yb2ReplaceBb hlen s bb c₀ c₁ ⟨s + 1, by omega⟩ = c₁ := by simp [yb2ReplaceBb_def]

@[simp, grind =] theorem yb2ReplaceBb_of_ne {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {s : ℕ}
    (bb : Fin Γ.length → Bool) (c₀ c₁ : Bool) {t : Fin Ξ.length}
    (h0 : t.1 ≠ s) (h1 : t.1 ≠ s + 1) :
    yb2ReplaceBb hlen s bb c₀ c₁ t = bb ⟨t.1, by omega⟩ := by simp [yb2ReplaceBb_def, h0, h1]

end WindowReplace2

/-! ### Type $A_1 \times A_1$ Yang–Baxter bijection `ybA1A1Equiv` -/

section A1A1Bijection

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

private noncomputable def ybA1A1MidVtx (pre suf : List ι) (α β : ι)
    (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup) : P.weylGroup :=
  @ite P.weylGroup (ws ⟨pre.length + 2, by simp⟩ = ws ⟨pre.length + 1, by simp⟩)
    (Classical.propDecidable _) (ws ⟨pre.length, by simp⟩) (ofIdx P β * ws ⟨pre.length, by simp⟩)

private lemma ybA1A1_perm_mid_alpha [P.IsCrystallographic]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0)
    (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup) :
    P.weylGroupToPerm (ybA1A1MidVtx P pre suf α β ws)⁻¹ α =
      P.weylGroupToPerm (ws ⟨pre.length, by simp⟩)⁻¹ α := by
  unfold ybA1A1MidVtx; split_ifs
  · rfl
  · rw [perm_inv_ofIdx_mul_apply₂, reflectionPerm_of_pairingIn_zero P hcomm (hcomm α β ▸ hαβ)]

private lemma ybA1A1_mid_eq_start_iff [CharZero R] [NoZeroDivisors R] (pre suf : List ι) (α β : ι)
    (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup) :
    ybA1A1MidVtx P pre suf α β ws = ws ⟨pre.length, by simp⟩ ↔
      ws ⟨pre.length + 2, by simp⟩ = ws ⟨pre.length + 1, by simp⟩ := by
  unfold ybA1A1MidVtx; split_ifs with h
  · exact iff_of_true rfl h
  · refine iff_of_false (fun heq ↦ RootPairing.weylGroup.ofIdx_ne_one P β ?_) h
    exact mul_right_cancel (b := ws ⟨pre.length, by simp⟩) (by rwa [one_mul])

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma ybA1A1_perm_ws1_beta (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, β] ++ suf) w ws) :
    P.weylGroupToPerm (ws ⟨pre.length + 1, by simp⟩)⁻¹ β =
      P.weylGroupToPerm (ws ⟨pre.length, by simp⟩)⁻¹ β := by
  have hstep := ((isQuantumWalk_iff P b _ w ws).mp hws).2 ⟨pre.length, by simp⟩
  have hget := (yb2Root_get pre suf α β).1
  rcases hstep with heq | ⟨heq, _⟩
  · change ws ⟨pre.length + 1, by simp⟩ = ws ⟨pre.length, by simp⟩ at heq; rw [heq]
  · simp only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hget] at heq
    rw [heq, perm_inv_ofIdx_mul_apply₂, reflectionPerm_of_pairingIn_zero P hcomm hαβ]

private lemma ybA1A1_end_eq_mid_iff {pre suf : List ι} {α β : ι} {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, β] ++ suf) w ws) :
    ws ⟨pre.length + 2, by simp⟩ = ybA1A1MidVtx P pre suf α β ws ↔
      ws ⟨pre.length + 1, by simp⟩ = ws ⟨pre.length, by simp⟩ := by
  have hg1 := (yb2Root_get pre suf α β).2
  have hst1 := ((isQuantumWalk_iff P b _ w ws).mp hws).2 ⟨pre.length + 1, by simp⟩
  unfold ybA1A1MidVtx; split_ifs with h21
  · rw [h21]
  · have h2 : ws ⟨pre.length + 2, by simp⟩ = ofIdx P β * ws ⟨pre.length + 1, by simp⟩ := by
      rcases hst1 with heq | ⟨heq, _⟩
      · exact absurd heq h21
      · simpa only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hg1] using heq
    rw [h2]; exact mul_right_inj (ofIdx P β)

private lemma ybA1A1_qbg_diamond (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) (u : P.weylGroup)
    (hq0 : TauCeti.QBGEdge P b u (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ α)))
    (hq1 : TauCeti.QBGEdge P b (ofIdx P α * u)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ β))) :
    TauCeti.QBGEdge P b u (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ β)) ∧
    TauCeti.QBGEdge P b (ofIdx P β * u)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ α)) := by
  have horth : P.pairingIn ℤ
      (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ α))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ β)) = 0 :=
    pairingIn_posRootAbs_zero P b (by rw [pairingIn_weylGroupToPerm₂, hαβ])
  rw [← mul_ofIdx_posRootAbs_inv P b u α] at hq1
  rw [← mul_ofIdx_posRootAbs_inv P b u β]
  exact (qbgEdge_orthogonal_comm P b hcomm horth u).mp ⟨hq0, hq1⟩

private lemma ybA1A1_isQuantumWalk (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, β] ++ suf) w ws) :
    IsQuantumWalk P b (pre ++ [β, α] ++ suf) w
      (yb2ReplaceWs P (yb2Len_eq pre suf α β β α) pre.length ws
        (ybA1A1MidVtx P pre suf α β ws)) := by
  have hqw := (isQuantumWalk_iff P b _ w ws).mp hws
  have hβp := ybA1A1_perm_ws1_beta P b hcomm hαβ hws
  have hαp := ybA1A1_perm_mid_alpha P hcomm pre suf hαβ ws
  obtain ⟨hg0, hg1⟩ := yb2Root_get pre suf α β; obtain ⟨hx0, hx1⟩ := yb2Root_get pre suf β α
  have hst0 := hqw.2 ⟨pre.length, by simp⟩; have hst1 := hqw.2 ⟨pre.length + 1, by simp⟩
  let hlen := yb2Len_eq pre suf α β β α
  have hs : pre.length + 2 ≤ (pre ++ [β, α] ++ suf).length := by simp
  refine (isQuantumWalk_iff P b _ w _).mpr ⟨?_, fun t ↦ ?_⟩
  · rw [yb2ReplaceWs_of_ne P hlen ws _ (by rw [Fin.val_zero]; omega)]; exact hqw.1
  · by_cases ht0 : t.1 = pre.length
    · have ht_eq : t = ⟨pre.length, by simp⟩ := Fin.ext ht0
      rw [ht_eq]; simp only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hx0]
      rw [yb2ReplaceWs_mid P hlen hs, yb2ReplaceWs_of_ne P hlen ws _ (by simp)]
      by_cases h21 : ws ⟨pre.length + 2, by simp⟩ = ws ⟨pre.length + 1, by simp⟩
      · exact Or.inl ((ybA1A1_mid_eq_start_iff P pre suf α β ws).mpr h21)
      · have hu_eq : ybA1A1MidVtx P pre suf α β ws = ofIdx P β * ws ⟨pre.length, by simp⟩ := by
          unfold ybA1A1MidVtx; simp [h21]
        have hqbg1 : TauCeti.QBGEdge P b (ws ⟨pre.length + 1, by simp⟩)
            (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws ⟨pre.length, by simp⟩)⁻¹ β)) := by
          rcases hst1 with heq | ⟨_, hq⟩
          · exact absurd heq h21
          · simpa only [Fin.castSucc_mk, Fin.getElem_fin, hg1, hβp] using hq
        refine Or.inr ⟨hu_eq, ?_⟩
        rcases hst0 with h10 | ⟨h10, hq0⟩
        · exact (show ws ⟨pre.length + 1, by simp⟩ = ws ⟨pre.length, by simp⟩ from h10) ▸ hqbg1
        · simp only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hg0] at h10 hq0
          exact (ybA1A1_qbg_diamond P b hcomm hαβ _ hq0 (h10 ▸ hqbg1)).1
    · by_cases ht1 : t.1 = pre.length + 1
      · have ht_eq : t = ⟨pre.length + 1, by simp⟩ := Fin.ext ht1
        rw [ht_eq]; simp only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hx1]
        rw [yb2ReplaceWs_of_ne P hlen ws _ (by simp), yb2ReplaceWs_mid P hlen hs, hαp]
        by_cases h10 : ws ⟨pre.length + 1, by simp⟩ = ws ⟨pre.length, by simp⟩
        · exact Or.inl ((ybA1A1_end_eq_mid_iff P b hws).mpr h10)
        · obtain ⟨h10_eq, hq0⟩ :
              ws ⟨pre.length + 1, by simp⟩ = ofIdx P α * ws ⟨pre.length, by simp⟩ ∧
              TauCeti.QBGEdge P b (ws ⟨pre.length, by simp⟩)
                (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws ⟨pre.length, by simp⟩)⁻¹ α)) := by
            rcases hst0 with heq | ⟨heq, hq⟩
            · exact absurd heq h10
            · exact ⟨by simpa only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hg0] using heq,
                by simpa only [Fin.castSucc_mk, Fin.getElem_fin, hg0] using hq⟩
          by_cases h21 : ws ⟨pre.length + 2, by simp⟩ = ws ⟨pre.length + 1, by simp⟩
          · have hu_eq : ybA1A1MidVtx P pre suf α β ws = ws ⟨pre.length, by simp⟩ :=
              (ybA1A1_mid_eq_start_iff P pre suf α β ws).mpr h21
            exact Or.inr ⟨by rw [hu_eq, h21, h10_eq], hu_eq.symm ▸ hq0⟩
          · have hu_eq : ybA1A1MidVtx P pre suf α β ws = ofIdx P β * ws ⟨pre.length, by simp⟩ := by
              unfold ybA1A1MidVtx; simp [h21]
            obtain ⟨h21_eq, hq1⟩ :
                ws ⟨pre.length + 2, by simp⟩ = ofIdx P β * ws ⟨pre.length + 1, by simp⟩ ∧
                TauCeti.QBGEdge P b (ws ⟨pre.length + 1, by simp⟩)
                  (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws ⟨pre.length, by simp⟩)⁻¹ β)) := by
              rcases hst1 with heq | ⟨heq, hq⟩
              · exact absurd heq h21
              · exact ⟨by simpa only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hg1] using heq,
                  by simpa only [Fin.castSucc_mk, Fin.getElem_fin, hg1, hβp] using hq⟩
            refine Or.inr ⟨?_,
              hu_eq.symm ▸ (ybA1A1_qbg_diamond P b hcomm hαβ _ hq0 (h10_eq ▸ hq1)).2⟩
            rw [h21_eq, h10_eq, hu_eq, ← mul_assoc, ← mul_assoc,
              ofIdx_mul_comm_of_pairingIn_zero P hcomm hαβ]
      · have ht_lt : t.1 < (pre ++ [α, β] ++ suf).length := by have := t.isLt; simp at this ⊢; omega
        have hc : yb2ReplaceWs P hlen pre.length ws (ybA1A1MidVtx P pre suf α β ws) t.castSucc =
            ws ⟨t.1, by omega⟩ := yb2ReplaceWs_of_ne P hlen ws _ (by simp [ht1])
        have hsuc : yb2ReplaceWs P hlen pre.length ws (ybA1A1MidVtx P pre suf α β ws) t.succ =
            ws ⟨t.1 + 1, by omega⟩ := yb2ReplaceWs_of_ne P hlen ws _ (by simp [ht0])
        rw [hc, hsuc, Fin.getElem_fin, yb2Root_out pre suf α β β α t.1 ht_lt t.2 ht0 ht1]
        exact hqw.2 ⟨t.1, ht_lt⟩

private lemma ybA1A1_staySimpleSet_iff (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    {ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b (pre ++ [α, β] ++ suf) w ws) :
    let vs := yb2ReplaceWs P (yb2Len_eq pre suf α β β α) pre.length ws
      (ybA1A1MidVtx P pre suf α β ws)
    ((⟨pre.length, by simp⟩ : Fin (pre ++ [β, α] ++ suf).length) ∈
        staySimpleSet P b (pre ++ [β, α] ++ suf) vs ↔
      (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, β] ++ suf).length) ∈
        staySimpleSet P b (pre ++ [α, β] ++ suf) ws) ∧
    ((⟨pre.length + 1, by simp⟩ : Fin (pre ++ [β, α] ++ suf).length) ∈
        staySimpleSet P b (pre ++ [β, α] ++ suf) vs ↔
      (⟨pre.length, by simp⟩ : Fin (pre ++ [α, β] ++ suf).length) ∈
        staySimpleSet P b (pre ++ [α, β] ++ suf) ws) := by
  dsimp only
  let hlen := yb2Len_eq pre suf α β β α
  have hs : pre.length + 2 ≤ (pre ++ [β, α] ++ suf).length := by simp
  obtain ⟨hg0, hg1⟩ := yb2Root_get pre suf α β; obtain ⟨hx0, hx1⟩ := yb2Root_get pre suf β α
  have hβp := ybA1A1_perm_ws1_beta P b hcomm hαβ hws
  have hαp := ybA1A1_perm_mid_alpha P hcomm pre suf hαβ ws
  have hm0 := ybA1A1_mid_eq_start_iff P pre suf α β ws; have hm1 := ybA1A1_end_eq_mid_iff P b hws
  constructor
  · rw [mem_staySimpleSet P b, mem_staySimpleSet P b]
    simp only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hx0, hg1]
    rw [yb2ReplaceWs_mid P hlen hs, yb2ReplaceWs_of_ne P hlen ws _ (by simp)]
    refine ⟨fun ⟨heq, hp⟩ ↦ ?_, fun ⟨heq, hp⟩ ↦ ?_⟩
    · have h21 := hm0.mp heq; exact ⟨h21, by rwa [h21, hβp, ← heq]⟩
    · have heq' := hm0.mpr heq; exact ⟨heq', by rwa [heq', ← hβp, ← heq]⟩
  · rw [mem_staySimpleSet P b, mem_staySimpleSet P b]
    simp only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hx1, hg0]
    rw [yb2ReplaceWs_of_ne P hlen ws _ (by simp), yb2ReplaceWs_mid P hlen hs]
    refine ⟨fun ⟨heq, hp⟩ ↦ ?_, fun ⟨heq, hp⟩ ↦ ?_⟩
    · have h10 := hm1.mp heq; exact ⟨h10, by rwa [h10, ← hαp, ← heq]⟩
    · have heq' := hm1.mpr heq; exact ⟨heq', by rwa [heq', hαp, ← heq]⟩

private noncomputable def ybA1A1Map (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) (w : P.weylGroup)
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w) :
    DecoratedWalk P b (pre ++ [β, α] ++ suf) w := by
  let hlen := yb2Len_eq pre suf α β β α
  let u := ybA1A1MidVtx P pre suf α β d.1.1
  let vs := yb2ReplaceWs P hlen pre.length d.1.1 u
  let cc := yb2ReplaceBb hlen pre.length d.1.2
    (d.1.2 ⟨pre.length + 1, by simp⟩) (d.1.2 ⟨pre.length, by simp⟩)
  refine ⟨(vs, cc), (isDecoratedWalk_iff P b _ w vs cc).mpr ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact ybA1A1_isQuantumWalk P b hcomm hαβ ((isDecoratedWalk_iff P b _ w _ _).mp d.2).1
  · have hd := (isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2
    obtain ⟨hs0, hs1⟩ := ybA1A1_staySimpleSet_iff P b hcomm hαβ hd.1
    by_cases ht0 : t.1 = pre.length
    · have ht_eq : t = ⟨pre.length, by simp⟩ := Fin.ext ht0
      rw [ht_eq] at ht ⊢; dsimp only [cc]; rw [yb2ReplaceBb_zero hlen (by simp)]
      exact hd.2 _ (mt hs0.mpr ht)
    · by_cases ht1 : t.1 = pre.length + 1
      · have ht_eq : t = ⟨pre.length + 1, by simp⟩ := Fin.ext ht1
        rw [ht_eq] at ht ⊢; dsimp only [cc]; rw [yb2ReplaceBb_one hlen (by simp)]
        exact hd.2 _ (mt hs1.mpr ht)
      · dsimp only [cc]; rw [yb2ReplaceBb_of_ne hlen _ _ _ ht0 ht1]
        have ht_lt : t.1 < (pre ++ [α, β] ++ suf).length := by have := t.isLt; simp at this ⊢; omega
        refine hd.2 ⟨t.1, ht_lt⟩ fun hmem ↦ ht ?_
        rw [mem_staySimpleSet P b] at hmem ⊢
        have hc : vs t.castSucc = d.1.1 ⟨t.1, by omega⟩ :=
          yb2ReplaceWs_of_ne P hlen d.1.1 u (by simp [ht1])
        have hsuc : vs t.succ = d.1.1 ⟨t.1 + 1, by omega⟩ :=
          yb2ReplaceWs_of_ne P hlen d.1.1 u (by simp [ht0])
        rw [hc, hsuc, Fin.getElem_fin, yb2Root_out pre suf α β β α t.1 ht_lt t.2 ht0 ht1]
        exact hmem

private lemma ybA1A1Map_comp (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) (w : P.weylGroup)
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w) :
    ybA1A1Map P b hcomm pre suf (hcomm α β ▸ hαβ) w (ybA1A1Map P b hcomm pre suf hαβ w d) = d := by
  let hlen := yb2Len_eq pre suf α β β α
  have hs : pre.length + 2 ≤ (pre ++ [α, β] ++ suf).length := by simp
  have hs' : pre.length + 2 ≤ (pre ++ [β, α] ++ suf).length := by simp
  have hqw := ((isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2).1
  have hmap_ws : (ybA1A1Map P b hcomm pre suf hαβ w d).1.1 =
      yb2ReplaceWs P hlen pre.length d.1.1 (ybA1A1MidVtx P pre suf α β d.1.1) := rfl
  have hmap_bb : (ybA1A1Map P b hcomm pre suf hαβ w d).1.2 =
      yb2ReplaceBb hlen pre.length d.1.2
        (d.1.2 ⟨pre.length + 1, by simp⟩) (d.1.2 ⟨pre.length, by simp⟩) := rfl
  apply Subtype.ext; apply Prod.ext
  · funext k
    change yb2ReplaceWs P hlen.symm pre.length (ybA1A1Map P b hcomm pre suf hαβ w d).1.1 _ k =
      d.1.1 k
    by_cases hk : k.1 = pre.length + 1
    · have hk_eq : k = ⟨pre.length + 1, by omega⟩ := Fin.ext hk
      rw [hk_eq, yb2ReplaceWs_mid P hlen.symm hs]
      unfold ybA1A1MidVtx; rw [hmap_ws]
      rw [yb2ReplaceWs_of_ne P hlen d.1.1 _ (by simp), yb2ReplaceWs_mid P hlen hs',
        yb2ReplaceWs_of_ne P hlen d.1.1 _ (by simp)]
      split_ifs with h
      · exact ((ybA1A1_end_eq_mid_iff P b hqw).mp h).symm
      · have hne : d.1.1 ⟨pre.length + 1, by simp⟩ ≠ d.1.1 ⟨pre.length, by simp⟩ :=
          mt (ybA1A1_end_eq_mid_iff P b hqw).mpr h
        rcases ((isQuantumWalk_iff P b _ w d.1.1).mp hqw).2 ⟨pre.length, by simp⟩ with
          heq | ⟨heq, _⟩
        · exact absurd heq hne
        · have hg0 := (yb2Root_get pre suf α β).1
          symm; simpa only [Fin.succ_mk, Fin.castSucc_mk, Fin.getElem_fin, hg0] using heq
    · rw [yb2ReplaceWs_of_ne P hlen.symm _ _ hk, hmap_ws, yb2ReplaceWs_of_ne P hlen _ _ hk]
  · funext t
    change yb2ReplaceBb hlen.symm pre.length (ybA1A1Map P b hcomm pre suf hαβ w d).1.2 _ _ t =
      d.1.2 t
    by_cases ht0 : t.1 = pre.length
    · have ht_eq : t = ⟨pre.length, by omega⟩ := Fin.ext ht0
      rw [ht_eq, yb2ReplaceBb_zero hlen.symm hs, hmap_bb, yb2ReplaceBb_one hlen hs']
    · by_cases ht1 : t.1 = pre.length + 1
      · have ht_eq : t = ⟨pre.length + 1, by omega⟩ := Fin.ext ht1
        rw [ht_eq, yb2ReplaceBb_one hlen.symm hs, hmap_bb, yb2ReplaceBb_zero hlen hs']
      · rw [yb2ReplaceBb_of_ne hlen.symm _ _ _ ht0 ht1, hmap_bb,
          yb2ReplaceBb_of_ne hlen _ _ _ ht0 ht1]

/-- **Type $A_1 \times A_1$ Yang–Baxter bijection**: canonical bijection
`DecoratedWalk (pre ++ [α, β] ++ suf) w ≃ DecoratedWalk (pre ++ [β, α] ++ suf) w` for orthogonal
roots `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0`. -/
noncomputable def ybA1A1Equiv (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) (w : P.weylGroup) :
    DecoratedWalk P b (pre ++ [α, β] ++ suf) w ≃
      DecoratedWalk P b (pre ++ [β, α] ++ suf) w where
  toFun := ybA1A1Map P b hcomm pre suf hαβ w
  invFun := ybA1A1Map P b hcomm pre suf (hcomm α β ▸ hαβ) w
  left_inv := ybA1A1Map_comp P b hcomm pre suf hαβ w
  right_inv := ybA1A1Map_comp P b hcomm pre suf (hcomm α β ▸ hαβ) w

@[simp] theorem ybA1A1Equiv_symm (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) (w : P.weylGroup) :
    (ybA1A1Equiv P b hcomm pre suf hαβ w).symm =
      ybA1A1Equiv P b hcomm pre suf (hcomm α β ▸ hαβ) w :=
  _root_.Equiv.ext fun _ ↦ rfl

@[simp] theorem ybA1A1Equiv_apply_ws_of_ne (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w)
    {k : Fin ((pre ++ [β, α] ++ suf).length + 1)} (hk : k.1 ≠ pre.length + 1) :
    (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 k =
      d.1.1 ⟨k.1, by have := k.isLt; simp at this ⊢; omega⟩ :=
  yb2ReplaceWs_of_ne P (yb2Len_eq pre suf α β β α) d.1.1 _ hk

@[simp] theorem ybA1A1Equiv_apply_bb_zero (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w) :
    (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.2 ⟨pre.length, by simp⟩ =
      d.1.2 ⟨pre.length + 1, by simp⟩ :=
  yb2ReplaceBb_zero (yb2Len_eq pre suf α β β α) (by simp) d.1.2 _ _

@[simp] theorem ybA1A1Equiv_apply_bb_one (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w) :
    (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.2 ⟨pre.length + 1, by simp⟩ =
      d.1.2 ⟨pre.length, by simp⟩ :=
  yb2ReplaceBb_one (yb2Len_eq pre suf α β β α) (by simp) d.1.2 _ _

@[simp] theorem ybA1A1Equiv_apply_bb_of_ne (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w)
    {t : Fin (pre ++ [β, α] ++ suf).length} (h0 : t.1 ≠ pre.length) (h1 : t.1 ≠ pre.length + 1) :
    (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.2 t =
      d.1.2 ⟨t.1, by have := t.isLt; simp at this ⊢; omega⟩ :=
  yb2ReplaceBb_of_ne (yb2Len_eq pre suf α β β α) d.1.2 _ _ h0 h1

/-- Explicit middle-vertex formula for `ybA1A1Equiv` covering cases (i)–(iv):
`v_{s+1} = w_s` if `w_{s+2} = w_{s+1}` (cases (i)–(ii)), and `v_{s+1} = s_β w_s` otherwise
(cases (iii)–(iv)). -/
theorem ybA1A1Equiv_apply_ws_mid (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = 0) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w) :
    (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ⟨pre.length + 1, by simp⟩ =
      @ite P.weylGroup
        (d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length + 1, by simp⟩)
        (Classical.propDecidable _)
        (d.1.1 ⟨pre.length, by simp⟩)
        (ofIdx P β * d.1.1 ⟨pre.length, by simp⟩) :=
  yb2ReplaceWs_mid P (yb2Len_eq pre suf α β β α) (by simp) d.1.1 _

end A1A1Bijection

/-! ### Invariant preservation and orthogonal `walkSum` equality -/

section InvariantPreservation

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma ite_congr_any₂ {α : Type*} {p q : Prop} {hp : Decidable p} {hq : Decidable q}
    {a₁ a₂ b₁ b₂ : α} (h : p ↔ q) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    @ite α p hp a₁ b₁ = @ite α q hq a₂ b₂ := by
  by_cases hp' : p <;> simp [hp', h.mp, mt h.mpr, ha, hb]

@[to_additive]
private lemma fin_prod_ite_eq_filter₂ {α β : Type*} [CommMonoid β] [Fintype α]
    (p : α → Prop) (f : α → β) :
    ∏ x : α, @ite β (p x) (Classical.propDecidable _) (f x) 1 =
      ∏ x ∈ @Finset.filter α p (Classical.decPred p) Finset.univ, f x := by
  let _ : DecidablePred p := Classical.decPred p; exact (Finset.prod_filter p f).symm

@[to_additive]
private lemma fin_prod_bool_ite₂ {α β : Type*} [CommMonoid β] [Fintype α]
    (S : Finset α) (bb : α → Bool) (f : α → β) :
    (∏ x ∈ S, if bb x then f x else 1) =
      ∏ x : α, @ite β (x ∈ S ∧ bb x = true) (Classical.propDecidable _) (f x) 1 := by
  rw [fin_prod_ite_eq_filter₂, ← Finset.prod_filter_mul_prod_filter_not S (fun x ↦ bb x = true)]
  have hp1 : (∏ x ∈ S.filter (fun x ↦ bb x = true), if bb x then f x else 1) =
      ∏ x ∈ S.filter (fun x ↦ bb x = true), f x :=
    Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  have hp2 : (∏ x ∈ S.filter (fun x ↦ ¬ bb x = true), if bb x then f x else 1) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hp1, hp2, mul_one]; exact Finset.prod_congr (by ext x; simp [Finset.mem_filter]) fun _ _ ↦ rfl

@[to_additive]
private lemma fin_prod_window2_split {α : Type*} [CommMonoid α] {n s : ℕ} (hs : s + 2 ≤ n)
    (f : Fin n → α) :
    ∏ t : Fin n, f t = (f ⟨s, by omega⟩ * f ⟨s + 1, by omega⟩) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 ≠ s ∧ t.1 ≠ s + 1), f t := by
  classical
  set W : Finset (Fin n) := {⟨s, by omega⟩, ⟨s + 1, by omega⟩}
  have hc : Finset.univ.filter (fun t : Fin n ↦ t.1 ≠ s ∧ t.1 ≠ s + 1) = Finset.univ \ W := by
    ext t; simp [W, Fin.ext_iff]
  rw [hc, ← Finset.prod_sdiff (Finset.subset_univ W), mul_comm]; congr 1
  rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]

@[to_additive]
private lemma fin_prod_outside2_eq {α : Type*} [CommMonoid α] {n₁ n₂ s : ℕ} (hlen : n₁ = n₂)
    (f : Fin n₁ → α) (g : Fin n₂ → α)
    (heq : ∀ (t : ℕ) (ht₁ : t < n₁) (ht₂ : t < n₂), t ≠ s → t ≠ s + 1 → g ⟨t, ht₂⟩ = f ⟨t, ht₁⟩) :
    ∏ t ∈ Finset.univ.filter (fun t : Fin n₂ ↦ t.1 ≠ s ∧ t.1 ≠ s + 1), g t =
      ∏ t ∈ Finset.univ.filter (fun t : Fin n₁ ↦ t.1 ≠ s ∧ t.1 ≠ s + 1), f t := by
  subst hlen; refine Finset.prod_congr rfl fun t ht ↦ ?_
  have h := (Finset.mem_filter.mp ht).2; exact heq t.1 t.2 t.2 h.1 h.2

private noncomputable def stepSignFactor₂ (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ stepSet P Γ ws ∧ b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
      (Classical.propDecidable _) (-1) 1 *
    @ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _) (-1) 1

private noncomputable def degDownTerm₂ (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
    (rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0

private noncomputable def degStayTerm₂ (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _)
    ((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0

omit [Nonempty ι] in
private lemma walkSign_eq_prod_stepSignFactor₂ {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) :
    walkSign P b Γ ws bb = ∏ t : Fin Γ.length, stepSignFactor₂ P b Γ ws bb t := by
  rw [walkSign_eq_step_pos P b hws bb, fin_prod_bool_ite₂]
  have h1 : (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
      b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) (Classical.decPred _)
        (stepSet P Γ ws), (-1 : ℤ)) =
      ∏ t : Fin Γ.length, @ite ℤ (t ∈ stepSet P Γ ws ∧
        b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) (Classical.propDecidable _) (-1) 1 := by
    symm; rw [fin_prod_ite_eq_filter₂]
    exact Finset.prod_congr (by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      fun _ _ ↦ rfl
  rw [h1, ← Finset.prod_mul_distrib]; rfl

private lemma walkDeg'_split_window2 {lam : M} (hlam : lam ∈ P.weightLattice)
    {L : List ι} {w : P.weylGroup} (d : DecoratedWalk P b L w) {s : ℕ} (hs : s + 2 ≤ L.length) :
    walkDeg' P b lam L d.1.1 d.1.2 =
      intPairing P (wtStep P b lam L d.1.1 ⟨s, by omega⟩ +
          wtStep P b lam L d.1.1 ⟨s + 1, by omega⟩) (qwtCorootPrefix P b L d.1.1 d.1.2 s) +
      (intPairing P (wtStep P b lam L d.1.1 ⟨s, by omega⟩)
          (qwtCorootStep P b L d.1.1 d.1.2 ⟨s, by omega⟩) +
        intPairing P (wtStep P b lam L d.1.1 ⟨s + 1, by omega⟩)
          (qwtCorootStep P b L d.1.1 d.1.2 ⟨s, by omega⟩) +
        intPairing P (wtStep P b lam L d.1.1 ⟨s + 1, by omega⟩)
          (qwtCorootStep P b L d.1.1 d.1.2 ⟨s + 1, by omega⟩) -
        (degDownTerm₂ P b lam L d.1.1 ⟨s, by omega⟩ +
          degDownTerm₂ P b lam L d.1.1 ⟨s + 1, by omega⟩) -
        (degStayTerm₂ P b lam L d.1.1 d.1.2 ⟨s, by omega⟩ +
          degStayTerm₂ P b lam L d.1.1 d.1.2 ⟨s + 1, by omega⟩)) +
      ((∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1),
          intPairing P (wtStep P b lam L d.1.1 t) (qwtCorootPrefix P b L d.1.1 d.1.2 (t.1 + 1))) -
       (∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1),
          degDownTerm₂ P b lam L d.1.1 t) -
       (∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 ≠ s ∧ t.1 ≠ s + 1),
          degStayTerm₂ P b lam L d.1.1 d.1.2 t)) := by
  have hqwL := ((isDecoratedWalk_iff P b L w d.1.1 d.1.2).mp d.2).1
  have hdeg_sum : walkDeg' P b lam L d.1.1 d.1.2 =
      (∑ t : Fin L.length,
        intPairing P (wtStep P b lam L d.1.1 t) (qwtCorootPrefix P b L d.1.1 d.1.2 (t.1 + 1))) -
      (∑ t : Fin L.length, degDownTerm₂ P b lam L d.1.1 t) -
      (∑ t : Fin L.length, degStayTerm₂ P b lam L d.1.1 d.1.2 t) := by
    rw [walkDeg'_def, fin_sum_bool_ite₂]
    have h2 : ∑ t ∈ downStepSet P b L d.1.1,
        rootSign P b L[t] * (AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp) =
        ∑ t : Fin L.length, degDownTerm₂ P b lam L d.1.1 t := by
      symm; simp only [degDownTerm₂]; rw [fin_sum_ite_eq_filter₂]
      exact Finset.sum_congr (by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        fun _ _ ↦ rfl
    rw [h2]; rfl
  rw [hdeg_sum, fin_sum_window2_split hs, fin_sum_window2_split hs, fin_sum_window2_split hs]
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
  rw [intPairing_add_left P (hm _) (hm _) hq₀, hp0, hp1,
    intPairing_add_right P (hm _) hq₀ (hc _),
    intPairing_add_right P (hm _) hq₀ (add_mem (hc _) (hc _)),
    intPairing_add_right P (hm _) (hc _) (hc _)]; ring

private lemma ybSameInv_of_twoStep_swap {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} (hlen : Γ.length = Ξ.length) {w : P.weylGroup}
    {d₁ : DecoratedWalk P b Γ w} {d₂ : DecoratedWalk P b Ξ w} {s : ℕ} (hs : s + 2 ≤ Γ.length)
    (hroot : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → Ξ[t]'ht₂ = Γ[t]'ht₁)
    (hcolv : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 →
      (AlcovePath.alcoveStepCoLevels P b lam Ξ)[t]'(by simp [ht₂]) =
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[t]'(by simp [ht₁]))
    (hws_out : ∀ (k : ℕ) (hk₁ : k < Γ.length + 1) (hk₂ : k < Ξ.length + 1),
      k ≠ s + 1 → d₂.1.1 ⟨k, hk₂⟩ = d₁.1.1 ⟨k, hk₁⟩)
    (hbb_out : ∀ (t : ℕ) (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length),
      t ≠ s → t ≠ s + 1 → d₂.1.2 ⟨t, ht₂⟩ = d₁.1.2 ⟨t, ht₁⟩)
    (hsign0 : stepSignFactor₂ P b Ξ d₂.1.1 d₂.1.2 ⟨s, by omega⟩ =
      stepSignFactor₂ P b Γ d₁.1.1 d₁.1.2 ⟨s + 1, by omega⟩)
    (hsign1 : stepSignFactor₂ P b Ξ d₂.1.1 d₂.1.2 ⟨s + 1, by omega⟩ =
      stepSignFactor₂ P b Γ d₁.1.1 d₁.1.2 ⟨s, by omega⟩)
    (hqwt0 : qwtStep P b Ξ d₂.1.1 d₂.1.2 ⟨s, by omega⟩ =
      qwtStep P b Γ d₁.1.1 d₁.1.2 ⟨s + 1, by omega⟩)
    (hqwt1 : qwtStep P b Ξ d₂.1.1 d₂.1.2 ⟨s + 1, by omega⟩ =
      qwtStep P b Γ d₁.1.1 d₁.1.2 ⟨s, by omega⟩)
    (hqwtC0 : qwtCorootStep P b Ξ d₂.1.1 d₂.1.2 ⟨s, by omega⟩ =
      qwtCorootStep P b Γ d₁.1.1 d₁.1.2 ⟨s + 1, by omega⟩)
    (hqwtC1 : qwtCorootStep P b Ξ d₂.1.1 d₂.1.2 ⟨s + 1, by omega⟩ =
      qwtCorootStep P b Γ d₁.1.1 d₁.1.2 ⟨s, by omega⟩)
    (hwt0 : wtStep P b lam Ξ d₂.1.1 ⟨s, by omega⟩ = wtStep P b lam Γ d₁.1.1 ⟨s + 1, by omega⟩)
    (hwt1 : wtStep P b lam Ξ d₂.1.1 ⟨s + 1, by omega⟩ = wtStep P b lam Γ d₁.1.1 ⟨s, by omega⟩)
    (hdd0 : degDownTerm₂ P b lam Ξ d₂.1.1 ⟨s, by omega⟩ =
      degDownTerm₂ P b lam Γ d₁.1.1 ⟨s + 1, by omega⟩)
    (hdd1 : degDownTerm₂ P b lam Ξ d₂.1.1 ⟨s + 1, by omega⟩ =
      degDownTerm₂ P b lam Γ d₁.1.1 ⟨s, by omega⟩)
    (hds0 : degStayTerm₂ P b lam Ξ d₂.1.1 d₂.1.2 ⟨s, by omega⟩ =
      degStayTerm₂ P b lam Γ d₁.1.1 d₁.1.2 ⟨s + 1, by omega⟩)
    (hds1 : degStayTerm₂ P b lam Ξ d₂.1.1 d₂.1.2 ⟨s + 1, by omega⟩ =
      degStayTerm₂ P b lam Γ d₁.1.1 d₁.1.2 ⟨s, by omega⟩)
    (hcross₁ : intPairing P (wtStep P b lam Γ d₁.1.1 ⟨s + 1, by omega⟩)
      (qwtCorootStep P b Γ d₁.1.1 d₁.1.2 ⟨s, by omega⟩) = 0)
    (hcross₂ : intPairing P (wtStep P b lam Ξ d₂.1.1 ⟨s + 1, by omega⟩)
      (qwtCorootStep P b Ξ d₂.1.1 d₂.1.2 ⟨s, by omega⟩) = 0) :
    YBSameInv P b lam d₁ d₂ := by
  have hqw₁ := ((isDecoratedWalk_iff P b Γ w d₁.1.1 d₁.1.2).mp d₁.2).1
  have hqw₂ := ((isDecoratedWalk_iff P b Ξ w d₂.1.1 d₂.1.2).mp d₂.2).1
  have hst : ∀ {t} (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length), t ≠ s → t ≠ s + 1 →
      d₂.1.1 (⟨t, ht₂⟩ : Fin Ξ.length).castSucc = d₁.1.1 (⟨t, ht₁⟩ : Fin Γ.length).castSucc ∧
      d₂.1.1 (⟨t, ht₂⟩ : Fin Ξ.length).succ = d₁.1.1 (⟨t, ht₁⟩ : Fin Γ.length).succ :=
    fun _ _ h0 h1 ↦ ⟨hws_out _ (by omega) (by omega) h1,
      hws_out (_ + 1) (by omega) (by omega) (by omega)⟩
  have hss : ∀ {t} (ht₁ : t < Γ.length) (ht₂ : t < Ξ.length), t ≠ s → t ≠ s + 1 →
      ((⟨t, ht₂⟩ : Fin Ξ.length) ∈ staySimpleSet P b Ξ d₂.1.1 ↔
        (⟨t, ht₁⟩ : Fin Γ.length) ∈ staySimpleSet P b Γ d₁.1.1) := fun ht₁ ht₂ h0 h1 ↦ by
    obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1
    rw [mem_staySimpleSet P b, mem_staySimpleSet P b, hc, hsuc]; simp [hroot _ ht₁ ht₂ h0 h1]
  have hqwt_out : ∀ t ht₁ ht₂, t ≠ s → t ≠ s + 1 →
      qwtStep P b Ξ d₂.1.1 d₂.1.2 ⟨t, ht₂⟩ = qwtStep P b Γ d₁.1.1 d₁.1.2 ⟨t, ht₁⟩ :=
    fun t ht₁ ht₂ h0 h1 ↦ by
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1; rw [qwtStep_def, qwtStep_def]
      exact ite_congr_any₂ (by rw [mem_downStepSet, mem_downStepSet, hc, hsuc])
        (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1])
        (ite_congr_any₂ (by rw [hss ht₁ ht₂ h0 h1, hbb_out t ht₁ ht₂ h0 h1])
          (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1]) rfl)
  have hqwtC_out : ∀ t ht₁ ht₂, t ≠ s → t ≠ s + 1 →
      qwtCorootStep P b Ξ d₂.1.1 d₂.1.2 ⟨t, ht₂⟩ = qwtCorootStep P b Γ d₁.1.1 d₁.1.2 ⟨t, ht₁⟩ :=
    fun t ht₁ ht₂ h0 h1 ↦ by
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1; rw [qwtCorootStep_def, qwtCorootStep_def]
      exact ite_congr_any₂ (by rw [mem_downStepSet, mem_downStepSet, hc, hsuc])
        (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1])
        (ite_congr_any₂ (by rw [hss ht₁ ht₂ h0 h1, hbb_out t ht₁ ht₂ h0 h1])
          (by rw [hsuc]; simp [hroot t ht₁ ht₂ h0 h1]) rfl)
  have hwt_out : ∀ t ht₁ ht₂, t ≠ s → t ≠ s + 1 →
      wtStep P b lam Ξ d₂.1.1 ⟨t, ht₂⟩ = wtStep P b lam Γ d₁.1.1 ⟨t, ht₁⟩ :=
    fun t ht₁ ht₂ h0 h1 ↦ by
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1
      rw [wtStep_eq P b hqw₂ hlam, wtStep_eq P b hqw₁ hlam]
      exact ite_congr_any₂ (by rw [mem_stepSet P, mem_stepSet P, hc, hsuc])
        (by rw [hc]; simp [hroot t ht₁ ht₂ h0 h1, hcolv t ht₁ ht₂ h0 h1]) rfl
  have hsign : walkSign P b Ξ d₂.1.1 d₂.1.2 = walkSign P b Γ d₁.1.1 d₁.1.2 := by
    rw [walkSign_eq_prod_stepSignFactor₂ P b hqw₂, walkSign_eq_prod_stepSignFactor₂ P b hqw₁,
      fin_prod_window2_split (hlen ▸ hs), fin_prod_window2_split hs]
    refine congrArg₂ (· * ·) (by rw [hsign0, hsign1, mul_comm])
      (fin_prod_outside2_eq hlen _ _ fun t ht₁ ht₂ h0 h1 ↦ ?_)
    obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1; rw [stepSignFactor₂, stepSignFactor₂]
    exact congrArg₂ (· * ·)
      (ite_congr_any₂ (by rw [mem_stepSet P, mem_stepSet P, hc, hsuc]; simp [hroot t ht₁ ht₂ h0 h1])
        rfl rfl)
      (ite_congr_any₂ (by rw [hss ht₁ ht₂ h0 h1, hbb_out t ht₁ ht₂ h0 h1]) rfl rfl)
  have hend : walkEnd P d₂.1.1 = walkEnd P d₁.1.1 := by
    rw [walkEnd_def, walkEnd_def, show Fin.last Γ.length = ⟨Ξ.length, by omega⟩ from Fin.ext hlen]
    exact hws_out Ξ.length (by omega) (by omega) (by omega)
  have hqwt_tot : qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 := by
    rw [qwt_eq_sum, qwt_eq_sum, fin_sum_window2_split (hlen ▸ hs), fin_sum_window2_split hs]
    exact congrArg₂ (· + ·) (by rw [hqwt0, hqwt1, add_comm]) (fin_sum_outside2_eq hlen _ _ hqwt_out)
  have hqwtC_tot : qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 := by
    rw [qwtCoroot_eq_sum, qwtCoroot_eq_sum, fin_sum_window2_split (hlen ▸ hs),
      fin_sum_window2_split hs]
    exact congrArg₂ (· + ·) (by rw [hqwtC0, hqwtC1, add_comm])
      (fin_sum_outside2_eq hlen _ _ hqwtC_out)
  have hwt_tot : walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 := by
    rw [walkWt_eq_sum, walkWt_eq_sum, ((isQuantumWalk_iff P b Ξ w _).mp hqw₂).1,
      ((isQuantumWalk_iff P b Γ w _).mp hqw₁).1, fin_sum_window2_split (hlen ▸ hs),
      fin_sum_window2_split hs]
    exact congrArg _ (congrArg₂ (· + ·) (by rw [hwt0, hwt1, add_comm])
      (fin_sum_outside2_eq hlen _ _ hwt_out))
  have hpref_le : ∀ k ≤ s,
      qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 k = qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
        ih (by omega), hqwtC_out k (by omega) (by omega) (by omega) (by omega)]
  have hpref_ge : ∀ k, s + 2 ≤ k → k ≤ Γ.length →
      qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 k = qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 k := by
    intro k hk hle; induction k with
    | zero => omega
    | succ k ih =>
      by_cases heq : k + 1 = s + 2
      · obtain rfl : k = s + 1 := by omega
        rw [qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Ξ _ _ (by omega),
          qwtCorootPrefix_succ P b Γ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
          hpref_le s le_rfl, hqwtC0, hqwtC1, add_assoc, add_assoc,
          add_comm (qwtCorootStep P b Γ d₁.1.1 d₁.1.2 ⟨s + 1, by omega⟩)]
      · rw [qwtCorootPrefix_succ P b Ξ _ _ (by omega), qwtCorootPrefix_succ P b Γ _ _ (by omega),
          ih (by omega) (by omega), hqwtC_out k (by omega) (by omega) (by omega) (by omega)]
  have hdeg' : walkDeg' P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg' P b lam Γ d₁.1.1 d₁.1.2 := by
    rw [walkDeg'_split_window2 P b hlam d₂ (hlen ▸ hs), walkDeg'_split_window2 P b hlam d₁ hs,
      hpref_le s le_rfl]
    refine congrArg₂ (· + ·) (by
      rw [hcross₁, hcross₂, hwt0, hwt1, hqwtC0, hqwtC1, hdd0, hdd1, hds0, hds1,
        add_comm (wtStep P b lam Γ d₁.1.1 ⟨s + 1, by omega⟩)]; ring)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_)
    · refine fin_sum_outside2_eq hlen _ _ fun t ht₁ ht₂ h0 h1 ↦ ?_
      rw [hwt_out t ht₁ ht₂ h0 h1]
      by_cases hlt : t < s
      · rw [hpref_le (t + 1) (by omega)]
      · rw [hpref_ge (t + 1) (by omega) (by omega)]
    · refine fin_sum_outside2_eq hlen _ _ fun t ht₁ ht₂ h0 h1 ↦ ?_
      obtain ⟨hc, hsuc⟩ := hst ht₁ ht₂ h0 h1; rw [degDownTerm₂, degDownTerm₂]
      exact ite_congr_any₂ (by rw [mem_downStepSet, mem_downStepSet, hc, hsuc])
        (by simp [hroot t ht₁ ht₂ h0 h1, hcolv t ht₁ ht₂ h0 h1]) rfl
    · refine fin_sum_outside2_eq hlen _ _ fun t ht₁ ht₂ h0 h1 ↦ ?_
      rw [degStayTerm₂, degStayTerm₂]
      exact ite_congr_any₂ (by rw [hss ht₁ ht₂ h0 h1, hbb_out t ht₁ ht₂ h0 h1])
        (by simp [hcolv t ht₁ ht₂ h0 h1]) rfl
  exact (ybSameInv_iff P b lam d₁ d₂).mpr ⟨hsign, hend, hqwt_tot, hqwtC_tot, hwt_tot,
    by rw [walkDeg_def, walkDeg_def, hqwt_tot, hqwtC_tot, hdeg']⟩

private lemma intPairing_wtStep_qwtCorootStep_zero {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ : List ι} {w : P.weylGroup} {ws : Fin (Γ.length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b Γ w ws) (bb : Fin Γ.length → Bool) {t₁ t₂ : Fin Γ.length}
    (horth : P.pairingIn ℤ (P.weylGroupToPerm (ws t₁.castSucc)⁻¹ Γ[t₁])
      (P.weylGroupToPerm (ws t₂.succ)⁻¹ Γ[t₂]) = 0) :
    intPairing P (wtStep P b lam Γ ws t₁) (qwtCorootStep P b Γ ws bb t₂) = 0 := by
  rw [wtStep_eq P b hws hlam t₁, qwtCorootStep_def]
  have hzero : ∀ (c : ℤ) (r : ι),
      P.pairingIn ℤ (P.weylGroupToPerm (ws t₁.castSucc)⁻¹ Γ[t₁]) r = 0 →
      intPairing P (c • P.root (P.weylGroupToPerm (ws t₁.castSucc)⁻¹ Γ[t₁])) (P.coroot r) = 0 :=
    fun c r hr ↦ by
      rw [intPairing_zsmul_left P c (P.root_mem_weightLattice _) (Submodule.subset_span ⟨_, rfl⟩),
        intPairing_root_coroot, hr, mul_zero]
  split_ifs
  · refine hzero _ _ ?_
    by_cases hp : b.IsPos (P.weylGroupToPerm (ws t₂.succ)⁻¹ Γ[t₂])
    · rwa [TauCeti.posRootAbs_of_isPos P b hp]
    · rw [TauCeti.posRootAbs_of_isNeg P b hp, P.pairingIn_reflectionPerm_self_right, horth,
        neg_zero]
  · exact hzero _ _ (by rw [P.pairingIn_reflectionPerm_self_right, horth, neg_zero])
  · exact intPairing_zero_right P _
  · exact intPairing_zero_left P _
  · exact intPairing_zero_left P _
  · exact intPairing_zero_left P _

omit [Nonempty ι] in
private lemma downStep_and_succ_perm_of_step_iff {Γ₁ Γ₂ : List ι} {w : P.weylGroup}
    {ws₁ : Fin (Γ₁.length + 1) → P.weylGroup} {ws₂ : Fin (Γ₂.length + 1) → P.weylGroup}
    (hws₁ : IsQuantumWalk P b Γ₁ w ws₁) (hws₂ : IsQuantumWalk P b Γ₂ w ws₂)
    {t₁ : Fin Γ₁.length} {t₂ : Fin Γ₂.length}
    (hr : Γ₁[t₁] = Γ₂[t₂]) (hstep : t₁ ∈ stepSet P Γ₁ ws₁ ↔ t₂ ∈ stepSet P Γ₂ ws₂)
    (hperm : P.weylGroupToPerm (ws₁ t₁.castSucc)⁻¹ Γ₁[t₁] =
      P.weylGroupToPerm (ws₂ t₂.castSucc)⁻¹ Γ₂[t₂]) :
    (t₁ ∈ downStepSet P b Γ₁ ws₁ ↔ t₂ ∈ downStepSet P b Γ₂ ws₂) ∧
    P.weylGroupToPerm (ws₁ t₁.succ)⁻¹ Γ₁[t₁] = P.weylGroupToPerm (ws₂ t₂.succ)⁻¹ Γ₂[t₂] := by
  by_cases hm : t₁ ∈ stepSet P Γ₁ ws₁
  · have h1 := (mem_stepSet_iff_eq_ofIdx_mul P b hws₁).mp hm
    have h2 := (mem_stepSet_iff_eq_ofIdx_mul P b hws₂).mp (hstep.mp hm)
    constructor
    · rw [mem_downStepSet, mem_downStepSet, h1, h2, ← mul_ofIdx_inv_weylGroupToPerm,
        ← mul_ofIdx_inv_weylGroupToPerm, TauCeti.length_mul_ofIdx_lt_length_iff,
        TauCeti.length_mul_ofIdx_lt_length_iff]
      have hc : ∀ (u : P.weylGroup) (γ : ι), P.weylGroupToPerm u (P.weylGroupToPerm u⁻¹ γ) = γ :=
        fun u γ ↦ by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hc, hc, hperm, hr]
    · rw [h1, h2, weylGroupToPerm_inv_ofIdx_mul, weylGroupToPerm_inv_ofIdx_mul, hperm]
  · have hm₂ := mt hstep.mpr hm
    constructor
    · exact iff_of_false (fun h ↦ hm (downStepSet_subset_stepSet P b _ _ h))
        (fun h ↦ hm₂ (downStepSet_subset_stepSet P b _ _ h))
    · rw [not_ne_iff.mp (mt (mem_stepSet P).mpr hm), not_ne_iff.mp (mt (mem_stepSet P).mpr hm₂),
        hperm]

variable [Archimedean R] [P.IsIrreducible]

/-- Invariant preservation for the type $A_1 \times A_1$ Yang–Baxter bijection `ybA1A1Equiv`. -/
theorem ybA1A1Equiv_sameInv (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, β] ++ suf) w) :
    YBSameInv P b lam d (ybA1A1Equiv P b hcomm pre suf hαβ w d) := by
  have hlen : (pre ++ [α, β] ++ suf).length = (pre ++ [β, α] ++ suf).length :=
    yb2Len_eq pre suf α β β α
  have hs : pre.length + 2 ≤ (pre ++ [α, β] ++ suf).length := by simp
  have hqw := ((isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2).1
  have hqw' := ((isDecoratedWalk_iff P b _ w _ _).mp
    (ybA1A1Equiv P b hcomm pre suf hαβ w d).2).1
  obtain ⟨hg0, hg1⟩ := yb2Root_get pre suf α β; obtain ⟨hx0, hx1⟩ := yb2Root_get pre suf β α
  obtain ⟨hcol1, hcol0⟩ := alcoveStepCoLevels_ybA1A1_window P b hcomm hαβ hΓ
  have hβp := ybA1A1_perm_ws1_beta P b hcomm hαβ hqw
  have hαp : P.weylGroupToPerm ((ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1
      ⟨pre.length + 1, by simp⟩)⁻¹ α = P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α := by
    rw [ybA1A1Equiv_apply_ws_mid]; exact ybA1A1_perm_mid_alpha P hcomm pre suf hαβ d.1.1
  have hv0 : (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ⟨pre.length, by simp⟩ =
      d.1.1 ⟨pre.length, by simp⟩ :=
    ybA1A1Equiv_apply_ws_of_ne P b hcomm pre suf hαβ d (by simp)
  have hv2 : (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ⟨pre.length + 2, by simp⟩ =
      d.1.1 ⟨pre.length + 2, by simp⟩ :=
    ybA1A1Equiv_apply_ws_of_ne P b hcomm pre suf hαβ d (by simp)
  have hstay :
      ((⟨pre.length, by simp⟩ : Fin (pre ++ [β, α] ++ suf).length) ∈
          staySimpleSet P b (pre ++ [β, α] ++ suf) (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ↔
        (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, β] ++ suf).length) ∈
          staySimpleSet P b (pre ++ [α, β] ++ suf) d.1.1) ∧
      ((⟨pre.length + 1, by simp⟩ : Fin (pre ++ [β, α] ++ suf).length) ∈
          staySimpleSet P b (pre ++ [β, α] ++ suf) (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ↔
        (⟨pre.length, by simp⟩ : Fin (pre ++ [α, β] ++ suf).length) ∈
          staySimpleSet P b (pre ++ [α, β] ++ suf) d.1.1) :=
    ybA1A1_staySimpleSet_iff P b hcomm hαβ hqw
  have hstep0 : (⟨pre.length, by simp⟩ : Fin (pre ++ [β, α] ++ suf).length) ∈
      stepSet P _ (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ↔
      (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, β] ++ suf).length) ∈ stepSet P _ d.1.1 := by
    rw [mem_stepSet, mem_stepSet]; simp only [Fin.succ_mk, Fin.castSucc_mk]
    rw [hv0, ybA1A1Equiv_apply_ws_mid]
    exact not_congr (ybA1A1_mid_eq_start_iff P pre suf α β d.1.1)
  have hstep1 : (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [β, α] ++ suf).length) ∈
      stepSet P _ (ybA1A1Equiv P b hcomm pre suf hαβ w d).1.1 ↔
      (⟨pre.length, by simp⟩ : Fin (pre ++ [α, β] ++ suf).length) ∈ stepSet P _ d.1.1 := by
    rw [mem_stepSet, mem_stepSet]; simp only [Fin.succ_mk, Fin.castSucc_mk]
    rw [hv2, ybA1A1Equiv_apply_ws_mid]; exact not_congr (ybA1A1_end_eq_mid_iff P b hqw)
  obtain ⟨hdown0, hsucc0⟩ := downStep_and_succ_perm_of_step_iff P b hqw' hqw
    (by simp only [Fin.getElem_fin, hx0, hg1]) hstep0
    (by simp only [Fin.castSucc_mk, Fin.getElem_fin, hx0, hg1, hv0, hβp])
  obtain ⟨hdown1, hsucc1⟩ := downStep_and_succ_perm_of_step_iff P b hqw' hqw
    (by simp only [Fin.getElem_fin, hx1, hg0]) hstep1
    (by simp only [Fin.castSucc_mk, Fin.getElem_fin, hx1, hg0, hαp])
  have hbb0 := ybA1A1Equiv_apply_bb_zero P b hcomm pre suf hαβ d
  have hbb1 := ybA1A1Equiv_apply_bb_one P b hcomm pre suf hαβ d
  refine ybSameInv_of_twoStep_swap P b hlam hlen hs
    (fun t ht₁ ht₂ h0 h1 ↦ yb2Root_out pre suf α β β α t ht₁ ht₂ h0 h1)
    (fun t ht₁ ht₂ h0 h1 ↦ alcoveStepCoLevels_ybA1A1_outside P b hcomm hαβ hΓ ht₁ h0 h1)
    (fun k _ hk₂ h1 ↦ ybA1A1Equiv_apply_ws_of_ne P b hcomm pre suf hαβ d (k := ⟨k, hk₂⟩) h1)
    (fun t _ ht₂ h0 h1 ↦ ybA1A1Equiv_apply_bb_of_ne P b hcomm pre suf hαβ d (t := ⟨t, ht₂⟩) h0 h1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [stepSignFactor₂, stepSignFactor₂]
    exact congrArg₂ (· * ·)
      (ite_congr_any₂ (by simp only [Fin.castSucc_mk, Fin.getElem_fin, hx0, hg1, hv0, hβp, hstep0])
        rfl rfl) (ite_congr_any₂ (by rw [hstay.1, hbb0]) rfl rfl)
  · rw [stepSignFactor₂, stepSignFactor₂]
    exact congrArg₂ (· * ·)
      (ite_congr_any₂ (by simp only [Fin.castSucc_mk, Fin.getElem_fin, hx1, hg0, hαp, hstep1])
        rfl rfl) (ite_congr_any₂ (by rw [hstay.2, hbb1]) rfl rfl)
  · rw [qwtStep_def, qwtStep_def]
    exact ite_congr_any₂ hdown0 (by rw [hsucc0])
      (ite_congr_any₂ (by rw [hstay.1, hbb0]) (by rw [hsucc0]) rfl)
  · rw [qwtStep_def, qwtStep_def]
    exact ite_congr_any₂ hdown1 (by rw [hsucc1])
      (ite_congr_any₂ (by rw [hstay.2, hbb1]) (by rw [hsucc1]) rfl)
  · rw [qwtCorootStep_def, qwtCorootStep_def]
    exact ite_congr_any₂ hdown0 (by rw [hsucc0])
      (ite_congr_any₂ (by rw [hstay.1, hbb0]) (by rw [hsucc0]) rfl)
  · rw [qwtCorootStep_def, qwtCorootStep_def]
    exact ite_congr_any₂ hdown1 (by rw [hsucc1])
      (ite_congr_any₂ (by rw [hstay.2, hbb1]) (by rw [hsucc1]) rfl)
  · rw [wtStep_eq P b hqw' hlam, wtStep_eq P b hqw hlam]
    exact ite_congr_any₂ hstep0
      (by simp only [Fin.castSucc_mk, Fin.getElem_fin, hx0, hg1, hv0, hβp, hcol0]) rfl
  · rw [wtStep_eq P b hqw' hlam, wtStep_eq P b hqw hlam]
    exact ite_congr_any₂ hstep1
      (by simp only [Fin.castSucc_mk, Fin.getElem_fin, hx1, hg0, hαp, hcol1]) rfl
  · rw [degDownTerm₂, degDownTerm₂]
    exact ite_congr_any₂ hdown0 (by simp only [Fin.getElem_fin, hx0, hg1, hcol0]) rfl
  · rw [degDownTerm₂, degDownTerm₂]
    exact ite_congr_any₂ hdown1 (by simp only [Fin.getElem_fin, hx1, hg0, hcol1]) rfl
  · rw [degStayTerm₂, degStayTerm₂]
    exact ite_congr_any₂ (by rw [hstay.1, hbb0]) hcol0 rfl
  · rw [degStayTerm₂, degStayTerm₂]
    exact ite_congr_any₂ (by rw [hstay.2, hbb1]) hcol1 rfl
  · refine intPairing_wtStep_qwtCorootStep_zero P b hlam hqw d.1.2 ?_
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hg0, hg1]
    rw [pairingIn_weylGroupToPerm₂, hcomm β α, hαβ]
  · refine intPairing_wtStep_qwtCorootStep_zero P b hlam hqw' _ ?_
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hx0, hx1]
    rw [pairingIn_weylGroupToPerm₂, hαβ]

/-- **Type $A_1 \times A_1$ Yang–Baxter invariant bijection**: for an alcove path
`Γ = pre ++ [α, β] ++ suf ∈ AP(λ)` with `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0`, there is a bijection
`DecoratedWalk P b Γ w ≃ DecoratedWalk P b (pre ++ [β, α] ++ suf) w` preserving all six
decorated-walk invariants (`YBSameInv`). -/
theorem exists_yangBaxter_A1A1_equiv (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf)) (w : P.weylGroup) :
    ∃ e : DecoratedWalk P b (pre ++ [α, β] ++ suf) w ≃
        DecoratedWalk P b (pre ++ [β, α] ++ suf) w,
      ∀ d, YBSameInv P b lam d (e d) :=
  ⟨ybA1A1Equiv P b hcomm pre suf hαβ w, ybA1A1Equiv_sameInv P b hcomm hlam hαβ hΓ⟩

/-- **Type $A_1 \times A_1$ Yang–Baxter invariance of `walkSum`**: swapping adjacent orthogonal
roots `[α, β] ↦ [β, α]` with `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = 0` in an alcove path `Γ ∈ AP(λ)` leaves
`walkSum` invariant. -/
theorem walkSum_eq_of_yangBaxter_A1A1 [P.IsRootSystem]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι}
    (hαβ : P.pairingIn ℤ α β = 0)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, β] ++ suf)) (w : P.weylGroup) :
    walkSum P b lam hlam (pre ++ [α, β] ++ suf) w =
      walkSum P b lam hlam (pre ++ [β, α] ++ suf) w := by
  let e := ybA1A1Equiv P b hcomm pre suf hαβ w
  have hinv := fun d ↦ (ybSameInv_iff P b lam d (e d)).mp
    (ybA1A1Equiv_sameInv P b hcomm hlam hαβ hΓ d)
  exact walkSum_eq_of_bij_and_left_involution P b hlam Set.univ
    ((_root_.Equiv.Set.univ _).trans e)
    (fun d ↦ (hinv d.1).1) (fun d ↦ (hinv d.1).2.1) (fun d ↦ (hinv d.1).2.2.1)
    (fun d ↦ (hinv d.1).2.2.2.1) (fun d ↦ (hinv d.1).2.2.2.2.1) (fun d ↦ (hinv d.1).2.2.2.2.2)
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))

end InvariantPreservation

/-! ### Non-vacuity witness on type $A_3$ -/

section Witness

open scoped TauCeti.DynkinType in
/-- Concrete `[Nontrivial]` type $A_3$ non-vacuity witness for `ybA1A1Equiv` and
`ybA1A1Equiv_sameInv`: for the orthogonal simple roots `α₀, α₂` (`⟨α₀, α₂^∨⟩ = 0`),
`Γ = [] ++ [-α₀, -α₂] ++ [α₂, α₀]` is a valid alcove path in `AP(0)` and `ybA1A1Equiv` maps a
Case (iv) walk `1 → s₀ → s₂ s₀ → s₂ s₀ → s₂ s₀` to a walk with distinct middle vertex `s₂ ≠ s₀`. -/
theorem exists_ybA1A1Equiv_nontrivial_typeA_three :
    let ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 3)
    let P := (TauCeti.DynkinType.A 3).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 3).rationalBase ht
    have : Nonempty (Fin (TauCeti.DynkinType.A 3).numRoots) := ⟨⟨0, by decide⟩⟩
    let α := negRoot P ((TauCeti.DynkinType.A 3).simpleIndex ht ⟨0, by decide⟩)
    let β := negRoot P ((TauCeti.DynkinType.A 3).simpleIndex ht ⟨2, by decide⟩)
    ∃ (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
      (hαβ : P.pairingIn ℤ α β = 0),
      AlcovePath.IsAlcovePath P b 0 ([] ++ [α, β] ++ [negRoot P β, negRoot P α]) ∧
      ∃ d : DecoratedWalk P b ([] ++ [α, β] ++ [negRoot P β, negRoot P α]) 1,
        (ybA1A1Equiv P b hcomm [] [negRoot P β, negRoot P α] hαβ 1 d).1.1 ⟨1, by decide⟩ ≠
          d.1.1 ⟨1, by decide⟩ := by
  dsimp only
  have ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 3)
  have : Nonempty (Fin (TauCeti.DynkinType.A 3).numRoots) := ⟨⟨0, by decide⟩⟩
  let P := (TauCeti.DynkinType.A 3).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 3).rationalBase ht
  let α₀ := (TauCeti.DynkinType.A 3).simpleIndex ht ⟨0, by decide⟩
  let α₂ := (TauCeti.DynkinType.A 3).simpleIndex ht ⟨2, by decide⟩
  have hα₀ : α₀ ∈ b.support := (TauCeti.DynkinType.A 3).simpleIndex_mem_support ⟨0, by decide⟩
  have hα₂ : α₂ ∈ b.support := (TauCeti.DynkinType.A 3).simpleIndex_mem_support ⟨2, by decide⟩
  have hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i :=
    TauCeti.pairingIn_comm_of_isSimplyLaced_cartanMatrix P b
      ((((TauCeti.DynkinType.A 3).hasCartanType_rationalRootSystem ht).isSimplyLaced_iff_of_valid
        ht).mpr (TauCeti.DynkinType.isSimplyLaced_A 3))
  have h02 : P.pairingIn ℤ α₀ α₂ = 0 := by
    change ((TauCeti.DynkinType.A 3).rationalRootSystem ht).pairingIn ℤ α₀ α₂ = 0
    rw [TauCeti.DynkinType.pairingIn_rationalRootSystem]
    have h1 : ((TauCeti.DynkinType.A 3).simplyConnectedRootDatum ht).pairingIn ℤ α₀ α₂ =
        ((TauCeti.DynkinType.A 3).simplyConnectedRootDatum ht).pairing α₀ α₂ := by
      simpa using ((TauCeti.DynkinType.A 3).simplyConnectedRootDatum ht).algebraMap_pairingIn ℤ
        α₀ α₂
    rw [h1, (TauCeti.DynkinType.A 3).pairing_simpleIndex ht ⟨0, by decide⟩ ⟨2, by decide⟩,
      TauCeti.DynkinType.cartanMatrix_A]
    simp [CartanMatrix.A]
  let α := negRoot P α₀; let β := negRoot P α₂
  have hαβ : P.pairingIn ℤ α β = 0 := by
    dsimp only [α, β]
    rw [P.pairingIn_reflectionPerm_self_left, P.pairingIn_reflectionPerm_self_right, neg_neg, h02]
  let a₀ : Option b.flip.support := some ⟨α₀, by rwa [RootPairing.Base.flip_support]⟩
  let a₂ : Option b.flip.support := some ⟨α₂, by rwa [RootPairing.Base.flip_support]⟩
  have hrefl02 : P.reflectionPerm α₀ α₂ = α₂ := reflectionPerm_of_pairingIn_zero P hcomm h02
  have hrefl0_neg2 : P.reflectionPerm α₀ β = β :=
    reflectionPerm_of_pairingIn_zero P hcomm
      (by rw [P.pairingIn_reflectionPerm_self_right, h02, neg_zero])
  have hΓ_eq : AlcovePath.wordToAlcoveRoots P b [a₀, a₂, a₂, a₀] =
      [] ++ [α, β] ++ [negRoot P β, negRoot P α] := by
    rw [AlcovePath.wordToAlcoveRoots_def, AlcovePath.wordToAlcoveRootsFrom_cons,
      AlcovePath.wordToAlcoveRootsFrom_cons, AlcovePath.wordToAlcoveRootsFrom_cons,
      AlcovePath.wordToAlcoveRootsFrom_cons, AlcovePath.wordToAlcoveRootsFrom_nil]
    have hmul02 : (1 * AffineCoxeter.affineSimpleRefl P.flip b.flip a₀ *
        AffineCoxeter.affineSimpleRefl P.flip b.flip a₂ *
        AffineCoxeter.affineSimpleRefl P.flip b.flip a₂) =
        AffineCoxeter.affineSimpleRefl P.flip b.flip a₀ := by
      rw [one_mul, mul_assoc, AffineCoxeter.affineSimpleRefl_mul_self, mul_one]
    rw [hmul02, AlcovePath.affRootPerm_one, one_mul,
      AlcovePath.affRootPerm_mul P
        (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a₀).2)
        (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂).2)]
    simp only [AlcovePath.affRootPerm_affineSimpleRefl, a₀, a₂, AlcovePath.wallNegRoot_some]
    have hneg_refl (i : Fin _) : P.reflectionPerm (P.reflectionPerm i i) = P.reflectionPerm i :=
      _root_.Equiv.ext fun j ↦ by
        simpa only [RootPairing.weylGroupToPerm_ofIdx_apply] using
          congrArg (fun g ↦ P.weylGroupToPerm g j) (ofIdx_negRoot P i)
    have hself (i : Fin _) : P.reflectionPerm i (negRoot P i) = i := by
      rw [← hneg_refl i]; exact negRoot_negRoot P i
    simp only [hneg_refl]
    change [negRoot P α₀, P.reflectionPerm α₀ (negRoot P α₂),
      P.reflectionPerm α₀ (P.reflectionPerm α₂ (negRoot P α₂)),
      P.reflectionPerm α₀ (negRoot P α₀)] = [α, β, negRoot P β, negRoot P α]
    rw [hrefl0_neg2, hself α₂, hrefl02, hself α₀]
    simp only [α, β, negRoot_negRoot]
  have hpath : AlcovePath.IsAlcovePath P b 0 ([] ++ [α, β] ++ [negRoot P β, negRoot P α]) := by
    rw [← hΓ_eq]
    exact AlcovePath.isAlcovePath_wordToAlcoveRoots P b (zero_mem _) (by
      rw [AffineCoxeter.affineWordProd_cons, AffineCoxeter.affineWordProd_cons,
        AffineCoxeter.affineWordProd_cons, AffineCoxeter.affineWordProd_cons,
        AffineCoxeter.affineWordProd_nil, mul_one]
      change AffineCoxeter.affineSimpleRefl P.flip b.flip a₀ *
        (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂ *
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂ *
            AffineCoxeter.affineSimpleRefl P.flip b.flip a₀)) = _
      rw [← mul_assoc (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂),
        AffineCoxeter.affineSimpleRefl_mul_self, one_mul,
        AffineCoxeter.affineSimpleRefl_mul_self, AlcovePath.alcoveTranslation_zero])
  let s₀ := ofIdx P α₀; let s₂ := ofIdx P α₂
  let ws : Fin (([] ++ [α, β] ++ [negRoot P β, negRoot P α]).length + 1) → P.weylGroup :=
    ![1, s₀, s₂ * s₀, s₂ * s₀, s₂ * s₀]
  have hqw : IsQuantumWalk P b ([] ++ [α, β] ++ [negRoot P β, negRoot P α]) 1 ws := by
    refine (isQuantumWalk_iff P b _ 1 ws).mpr ⟨rfl, fun t ↦ ?_⟩
    fin_cases t
    · right
      refine ⟨by change s₀ = ofIdx P (negRoot P α₀) * 1; rw [ofIdx_negRoot, mul_one], ?_⟩
      change TauCeti.QBGEdge P b 1
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (1 : P.weylGroup)⁻¹ α))
      rw [inv_one, map_one, Equiv.Perm.coe_one, id_eq,
        show TauCeti.posRootAbs P b α = α₀ by
          dsimp only [α]; rw [posRootAbs_negRoot,
            TauCeti.posRootAbs_of_isPos P b (b.isPos_of_mem_support hα₀)]]
      exact (TauCeti.qbgEdge_iff P b _ _).mpr (Or.inl <|
        (TauCeti.isBruhatEdge_of_mem_support_iff P b 1 hα₀).mpr (by
          rw [map_one, Equiv.Perm.coe_one, id_eq]; exact b.isPos_of_mem_support hα₀))
    · right
      refine ⟨by change s₂ * s₀ = ofIdx P (negRoot P α₂) * s₀; rw [ofIdx_negRoot], ?_⟩
      change TauCeti.QBGEdge P b s₀ (TauCeti.posRootAbs P b (P.weylGroupToPerm s₀⁻¹ β))
      have hperm : P.weylGroupToPerm s₀⁻¹ β = β := by
        dsimp only [s₀]
        rw [RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_apply,
          hrefl0_neg2]
      rw [hperm, show TauCeti.posRootAbs P b β = α₂ by
        dsimp only [β]; rw [posRootAbs_negRoot,
          TauCeti.posRootAbs_of_isPos P b (b.isPos_of_mem_support hα₂)]]
      exact (TauCeti.qbgEdge_iff P b _ _).mpr (Or.inl <|
        (TauCeti.isBruhatEdge_of_mem_support_iff P b s₀ hα₂).mpr (by
          dsimp only [s₀]; rw [RootPairing.weylGroupToPerm_ofIdx_apply, hrefl02]
          exact b.isPos_of_mem_support hα₂))
    · exact Or.inl rfl
    · exact Or.inl rfl
  let d : DecoratedWalk P b ([] ++ [α, β] ++ [negRoot P β, negRoot P α]) 1 :=
    ⟨(ws, fun _ ↦ false), (isDecoratedWalk_iff P b _ 1 ws _).mpr ⟨hqw, fun _ _ ↦ rfl⟩⟩
  refine ⟨hcomm, hαβ, hpath, d, ?_⟩
  let pre : List (Fin (TauCeti.DynkinType.A 3).numRoots) := []
  have h1 : pre.length + 1 < (pre ++ [β, α] ++ [negRoot P β, negRoot P α]).length + 1 := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil]; omega
  have h1' : pre.length + 1 < (pre ++ [α, β] ++ [negRoot P β, negRoot P α]).length + 1 := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil]; omega
  have h2' : pre.length + 2 < (pre ++ [α, β] ++ [negRoot P β, negRoot P α]).length + 1 := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil]; omega
  change (ybA1A1Equiv P b hcomm pre [negRoot P β, negRoot P α] hαβ 1 d).1.1
      ⟨pre.length + 1, h1⟩ ≠ d.1.1 ⟨1, h1'⟩
  rw [ybA1A1Equiv_apply_ws_mid]
  have hne21 : d.1.1 ⟨pre.length + 2, h2'⟩ ≠ d.1.1 ⟨pre.length + 1, h1'⟩ := fun h ↦
    RootPairing.weylGroup.ofIdx_ne_one P α₂ (mul_right_cancel (b := s₀) (by rwa [one_mul]))
  simp only [hne21, ↓reduceIte]
  change ofIdx P (negRoot P α₂) * 1 ≠ s₀
  rw [ofIdx_negRoot, mul_one]
  intro h
  have hperm : P.reflectionPerm α₂ α₀ = P.reflectionPerm α₀ α₀ := by
    simpa only [s₀, RootPairing.weylGroupToPerm_ofIdx_apply] using
      congrArg (fun g ↦ P.weylGroupToPerm g α₀) h
  rw [reflectionPerm_of_pairingIn_zero P hcomm (hcomm α₀ α₂ ▸ h02)] at hperm
  have h2 := congrArg (fun k ↦ P.pairingIn ℤ k α₀) hperm
  rw [P.pairingIn_same, P.pairingIn_reflectionPerm_self_left, P.pairingIn_same] at h2; omega

end Witness

end RootPairing.SemiInfiniteFlag
