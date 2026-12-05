module

public import PaperLib.LinearAlgebra.RootSystem.AlcovePathYBD
public import PaperLib.LinearAlgebra.RootSystem.QuantumBruhatPaths
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DecoratedWalk

import Mathlib.Tactic.Group

/-!
# Type $A_2$ Yang–Baxter Transformation: Level Relations and Window Helpers

Shared infrastructure for type $A_2$ Yang–Baxter invariance: alcove-step level/colevel identities,
local window invariance (`window_invariants`, `YBPairInvariants`,
`sum_filter_eq_of_bij_and_involutions`), 3-step patching (`patchWs3`, `patchBb3`,
`patch_isDecoratedWalk`), and $A_2$ window evaluation (`a2_eval_win4`, `a2_eval_win5a`–`c`,
`a2_eval_win6`).

## Main declarations

* `RootPairing.SemiInfiniteFlag.ybA2_alcoveStepLevels`
* `RootPairing.SemiInfiniteFlag.ybA2_alcoveStepCoLevels`
* `RootPairing.SemiInfiniteFlag.YBPairInvariants`
-/

public section

namespace RootPairing.SemiInfiniteFlag

open RootPairing.weylGroup (ofIdx)
open TauCeti (posRootAbs isPos_posRootAbs ofIdx_posRootAbs posRootAbs_of_isPos posRootAbs_of_isNeg
  posRootAbs_reflectionPerm_self IsBruhatEdge IsQuantumEdge QBGEdge isBruhatEdge_iff
  isQuantumEdge_iff qbgEdge_iff not_isQuantumEdge_of_isBruhatEdge)

/-! ### Rank-2 root/coroot algebra and alcove-step level relations -/

section RankTwoAlgebra

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- For `⟨α, β^∨⟩ = -1`, the coroot of `s_α(β)` is `α^∨ + β^∨`. -/
private lemma coroot_reflectionPerm_of_pairingIn_neg_one {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) :
    P.coroot (P.reflectionPerm α β) = P.coroot α + P.coroot β := by
  rw [P.coroot_reflectionPerm, RootPairing.coreflection_apply, P.root'_coroot_eq_pairing,
    ← P.algebraMap_pairingIn ℤ, hαβ]
  simp only [map_neg, map_one, neg_smul, one_smul, sub_neg_eq_add, add_comm]

private lemma yangBaxterSeq_three_eq (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) :
    AlcovePath.yangBaxterSeq P α β 3 = [α, P.reflectionPerm α β, β] := by
  simp only [AlcovePath.yangBaxterSeq_succ, AlcovePath.yangBaxterSeq_zero, List.map_nil,
    List.map_cons, List.cons.injEq, true_and, and_true]
  rw [← TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ,
    RootPairing.reflectionPerm_self]

variable [CharZero R]

/-- The Weyl group action preserves `P.pairingIn ℤ`. -/
lemma pairingIn_weylGroupToPerm (w : P.weylGroup) (i j : ι) :
    P.pairingIn ℤ (P.weylGroupToPerm w i) (P.weylGroupToPerm w j) = P.pairingIn ℤ i j := by
  rw [← intPairing_root_coroot P, ← intPairing_root_coroot P, ← P.weylGroup_apply_root,
    intPairing_weylGroup_smul]

private lemma reflection_apply_of_pairingIn_neg_one
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    P.reflection (P.reflectionPerm α β) (P.root α) = -P.root β := by
  have hpair : P.pairingIn ℤ α (P.reflectionPerm α β) = 1 := by
    rw [P.pairingIn_reflectionPerm, P.pairingIn_reflectionPerm_self_left, hαβ]; ring
  rw [RootPairing.reflection_apply_root' ℤ, hpair,
    TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ]; module

private lemma ybA2_affine_eval_zero (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (l₁ l₂ l₃ : ℤ) :
    (AlcovePath.weightAffineRefl P β l₃ *
      AlcovePath.weightAffineRefl P (P.reflectionPerm α β) l₂ *
      AlcovePath.weightAffineRefl P α l₁) 0 =
      (l₂ : R) • P.root α + ((l₁ + l₃ : ℤ) : R) • P.root β := by
  have hγ := TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ
  have hsγα := reflection_apply_of_pairingIn_neg_one P hcomm hαβ
  have hsβα : P.reflection β (P.root α) = P.root α + P.root β := by
    rw [RootPairing.reflection_apply_root' ℤ, hαβ]; module
  change AlcovePath.weightAffineRefl P β l₃
    (AlcovePath.weightAffineRefl P _ l₂ (AlcovePath.weightAffineRefl P α l₁ 0)) = _
  simp only [AlcovePath.weightAffineRefl_apply, map_zero, zero_add, map_add, map_smul, map_neg,
    hsγα, hγ, hsβα, P.reflection_apply_self, Int.cast_add]; module

end RankTwoAlgebra

section LevelRelations

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [P.IsReduced] in
private lemma sep_level_eq_of_chain {A₀ A₁ A₂ B₁ B₂ A₃ : Set M} {α β γ : ι} {l₁ l₂ l₃ k₁ k₂ k₃ : ℤ}
    (hst1 : AlcovePath.IsAlcoveStep P b A₀ A₁ α l₁) (hst2 : AlcovePath.IsAlcoveStep P b A₁ A₂ γ l₂)
    (hst3 : AlcovePath.IsAlcoveStep P b A₂ A₃ β l₃) (hsk1 : AlcovePath.IsAlcoveStep P b A₀ B₁ β k₁)
    (hsk2 : AlcovePath.IsAlcoveStep P b B₁ B₂ γ k₂) (hsk3 : AlcovePath.IsAlcoveStep P b B₂ A₃ α k₃)
    (hαβ : P.pairingIn ℤ α β = -1) (hαγ : P.pairingIn ℤ α γ = 1) : l₁ = k₃ := by
  have htr : ∀ {A B : Set M} {δ : ι} {l : ℤ}, AlcovePath.IsAlcoveStep P b A B δ l →
      P.pairingIn ℤ α δ ≠ 2 → P.pairingIn ℤ α δ ≠ -2 →
      ∀ {x y : M}, x ∈ A → y ∈ B → ((l₁ : R) < P.coroot' α x ↔ (l₁ : R) < P.coroot' α y) := by
    intro A B δ l hs h2 hn2 x y hx hy
    rw [AlcovePath.isAlcoveStep_def] at hs
    refine hs.2.2.2.2 α l₁ (fun h ↦ h2 ((Prod.mk.inj h).1 ▸ P.pairingIn_same ℤ α))
      (fun h ↦ hn2 ?_) x hx y hy
    rw [(Prod.mk.inj h).1, P.pairingIn_reflectionPerm_self_left, P.pairingIn_same]
  have hne : ∀ {A : Set M}, AlcovePath.IsAlcove P b A → A.Nonempty := fun hA ↦ by
    obtain ⟨g, _, rfl⟩ := (AlcovePath.isAlcove_iff P b).mp hA
    exact (AlcovePath.weightAlcove_nonempty P b).image g
  have s1 := (AlcovePath.isAlcoveStep_def P b ..).mp hst1
  have s2 := (AlcovePath.isAlcoveStep_def P b ..).mp hst2
  have s3 := (AlcovePath.isAlcoveStep_def P b ..).mp hst3
  have t1 := (AlcovePath.isAlcoveStep_def P b ..).mp hsk1
  have t2 := (AlcovePath.isAlcoveStep_def P b ..).mp hsk2
  have t3 := (AlcovePath.isAlcoveStep_def P b ..).mp hsk3
  obtain ⟨x₀, hx₀⟩ := hne s1.1; obtain ⟨x₁, hx₁⟩ := hne s1.2.1; obtain ⟨x₂, hx₂⟩ := hne s2.2.1
  obtain ⟨x₃, hx₃⟩ := hne s3.2.1; obtain ⟨y₁, hy₁⟩ := hne t1.2.1; obtain ⟨y₂, hy₂⟩ := hne t2.2.1
  have hy₂' : ¬ ((l₁ : R) < P.coroot' α y₂) :=
    mt (htr hsk2 (by omega) (by omega) hy₁ hy₂).mpr <|
      mt (htr hsk1 (by omega) (by omega) hx₀ hy₁).mpr (not_lt.mpr (le_of_lt (s1.2.2.1 x₀ hx₀)))
  have hx₃' : (l₁ : R) < P.coroot' α x₃ :=
    (htr hst3 (by omega) (by omega) hx₂ hx₃).mp <|
      (htr hst2 (by omega) (by omega) hx₁ hx₂).mp (s1.2.2.2.1 x₁ hx₁)
  by_contra hne'
  refine hy₂' ((t3.2.2.2.2 α l₁ (fun h ↦ hne' (Prod.mk.inj h).2)
    (fun h ↦ ?_) y₂ hy₂ x₃ hx₃).mpr hx₃')
  have h1 := congrArg (fun j ↦ P.pairingIn ℤ α j) (Prod.mk.inj h).1
  rw [P.pairingIn_same, P.pairingIn_reflectionPerm_self_right, P.pairingIn_same] at h1; omega

variable [P.IsIrreducible] [Archimedean R]

private lemma isAlcovePathFrom_unique_end {A B₁ B₂ : Set M} {L : List ι}
    (h₁ : AlcovePath.IsAlcovePathFrom P b A B₁ L) (h₂ : AlcovePath.IsAlcovePathFrom P b A B₂ L) :
    B₁ = B₂ := by
  induction L generalizing A with
  | nil => rw [AlcovePath.isAlcovePathFrom_nil] at h₁ h₂; exact h₁.2.symm.trans h₂.2
  | cons _ _ ih =>
    rw [AlcovePath.isAlcovePathFrom_cons] at h₁ h₂
    obtain ⟨_, _, hs₁, hr₁⟩ := h₁; obtain ⟨_, _, hs₂, hr₂⟩ := h₂
    obtain ⟨rfl, _⟩ := hs₁.unique P b hs₂; exact ih hr₁ hr₂

/-- Indexing outside a replaced middle block `m₁ ↦ m₂` of equal length. -/
lemma getElem_pre_mid_suf {α : Type*} (pre m₁ m₂ suf : List α) (hlen : m₁.length = m₂.length)
    {t : ℕ} (ht : t < (pre ++ m₁ ++ suf).length)
    (hout : t < pre.length ∨ pre.length + m₁.length ≤ t) :
    (pre ++ m₂ ++ suf)[t]'(by simp [List.length_append] at ht ⊢; omega) =
      (pre ++ m₁ ++ suf)[t]'ht := by
  rcases hout with hlt | hge
  · rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hlt,
      List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by rw [List.length_append, ← hlen]; omega),
      List.getElem_append_right (by rw [List.length_append]; omega)]
    congr 1; simp [List.length_append, hlen]

/-- Indexing inside the middle block `mid` of `pre ++ mid ++ suf`. -/
lemma getElem_pre_mid_suf_mid' {α : Type*} (pre mid suf : List α) {s k : ℕ} (hs : pre.length = s)
    (hk : k < mid.length) (h : s + k < (pre ++ mid ++ suf).length) :
    (pre ++ mid ++ suf)[s + k]'h = mid[k]'hk := by
  subst hs
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]; simp

/-- **Alcove-step level relations for a type-$A_2$ Yang–Baxter move**:
for `Γ = pre ++ [α, α+β, β] ++ suf` and `Ξ = pre ++ [β, α+β, α] ++ suf` with `⟨α, β^∨⟩ = -1`,
step levels coincide outside the 3-step window and satisfy `k₁ = l₃`, `k₃ = l₁`, and
`l₂ = l₁ + l₃ = k₂`. -/
theorem ybA2_alcoveStepLevels
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf)) :
    let Γ := pre ++ [α, P.reflectionPerm α β, β] ++ suf
    let Ξ := pre ++ [β, P.reflectionPerm α β, α] ++ suf
    let s := pre.length
    (∀ t : ℕ, (ht : t < Γ.length) → (t < s ∨ s + 3 ≤ t) →
      (AlcovePath.alcoveStepLevels P b Ξ)[t]'(by simp [Ξ, Γ] at ht ⊢; omega) =
        (AlcovePath.alcoveStepLevels P b Γ)[t]'(by simp [ht])) ∧
    (AlcovePath.alcoveStepLevels P b Ξ)[s]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Ξ)[s + 2]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Γ)[s + 1]'(by simp [Γ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s]'(by simp [Γ, s]) +
        (AlcovePath.alcoveStepLevels P b Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepLevels P b Ξ)[s + 1]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepLevels P b Γ)[s + 1]'(by simp [Γ, s]) := by
  dsimp only
  set γ := P.reflectionPerm α β; set Γ := pre ++ [α, γ, β] ++ suf
  set Ξ := pre ++ [β, γ, α] ++ suf; set s := pre.length
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ_sym : P.reflectionPerm β α = γ :=
    (TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ).symm
  have hord : orderOf (ofIdx P α * ofIdx P β) = 3 := by
    refine RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_three P α β ?_ (by norm_num)
    rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, hαβ, hβα]; norm_num
  have h1 := yangBaxterSeq_three_eq P hcomm hαβ
  have h2 := yangBaxterSeq_three_eq P hcomm hβα; rw [hγ_sym] at h2
  have hyb0 : AlcovePath.YangBaxterStep P [α, γ, β] [β, γ, α] := by
    have hst := AlcovePath.YangBaxterStep.mk [] [] α β 3 (by omega) (by decide) hord
    simpa only [h1, h2, List.nil_append, List.append_nil] using hst
  have hyb : AlcovePath.YangBaxterStep P Γ Ξ := by
    have hst := AlcovePath.YangBaxterStep.mk pre suf α β 3 (by omega) (by decide) hord
    rwa [h1, h2] at hst
  have hΞ := hΓ.of_yangBaxterStep P b hyb
  have hΓ' : AlcovePath.IsAlcovePathFrom P b (AlcovePath.weightAlcove P b)
      (AlcovePath.weightAlcoveShift P b lam) (pre ++ ([α, γ, β] ++ suf)) :=
    List.append_assoc pre [α, γ, β] suf ▸ (AlcovePath.isAlcovePath_def P b ..).mp hΓ
  have hΞ' : AlcovePath.IsAlcovePathFrom P b (AlcovePath.weightAlcove P b)
      (AlcovePath.weightAlcoveShift P b lam) (pre ++ ([β, γ, α] ++ suf)) :=
    List.append_assoc pre [β, γ, α] suf ▸ (AlcovePath.isAlcovePath_def P b ..).mp hΞ
  obtain ⟨A₀, hpre, hrest₁⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hΓ'
  obtain ⟨A₃, hmid₁, _⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hrest₁
  obtain ⟨A₀', hpre', hrest₂⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hΞ'
  obtain ⟨A₃', hmid₂, _⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hrest₂
  obtain rfl := isAlcovePathFrom_unique_end P b hpre hpre'
  obtain rfl := isAlcovePathFrom_unique_end P b (hmid₁.of_yangBaxterStep P b hyb0) hmid₂
  simp only [AlcovePath.isAlcovePathFrom_cons, AlcovePath.isAlcovePathFrom_nil] at hmid₁ hmid₂
  obtain ⟨_, l₁, hst1, _, l₂, hst2, A₃₁, l₃, hst3, _, rfl⟩ := hmid₁
  obtain ⟨_, k₁, hsk1, _, k₂, hsk2, B₃₁, k₃, hsk3, _, rfl⟩ := hmid₂
  have hLΓ : AlcovePath.alcoveStepLevels P b Γ =
      AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre ++
        [l₁, l₂, l₃] ++ AlcovePath.alcoveStepLevelsFrom P b B₃₁ suf := by
    rw [AlcovePath.alcoveStepLevels_def, show Γ = pre ++ (α :: γ :: β :: suf) by simp [Γ],
      AlcovePath.alcoveStepLevelsFrom_append P b hpre,
      AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hst1,
      AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hst2,
      AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hst3, List.append_assoc]; rfl
  have hLΞ : AlcovePath.alcoveStepLevels P b Ξ =
      AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre ++
        [k₁, k₂, k₃] ++ AlcovePath.alcoveStepLevelsFrom P b B₃₁ suf := by
    rw [AlcovePath.alcoveStepLevels_def, show Ξ = pre ++ (β :: γ :: α :: suf) by simp [Ξ],
      AlcovePath.alcoveStepLevelsFrom_append P b hpre,
      AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hsk1,
      AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hsk2,
      AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hsk3, List.append_assoc]; rfl
  have hp_αγ : P.pairingIn ℤ α γ = 1 := by
    rw [P.pairingIn_reflectionPerm, P.pairingIn_reflectionPerm_self_left, hαβ]; ring
  have hp_βγ : P.pairingIn ℤ β γ = 1 := by
    rw [← hγ_sym, P.pairingIn_reflectionPerm, P.pairingIn_reflectionPerm_self_left, hβα]; ring
  have hl1_eq_k3 := sep_level_eq_of_chain P b hst1 hst2 hst3 hsk1 hsk2 hsk3 hαβ hp_αγ
  have hk1_eq_l3 := sep_level_eq_of_chain P b hsk1 hsk2 hsk3 hst1 hst2 hst3 hβα hp_βγ
  have hr_mem : ∀ r₁ r₂ r₃ : M ≃ᵃ[R] M,
      r₁ ∈ P.flip.affineWeylGroup → r₂ ∈ P.flip.affineWeylGroup →
      r₃ ∈ P.flip.affineWeylGroup → ∀ g ∈ P.flip.affineWeylGroup,
      r₁ * r₂ * r₃ * g ∈ P.flip.affineWeylGroup :=
    fun _ _ _ h1 h2 h3 _ hg ↦ mul_mem (mul_mem (mul_mem h1 h2) h3) hg
  have hl2_eq : l₂ = l₁ + l₃ ∧ k₂ = l₁ + l₃ := by
    obtain ⟨g, hg, rfl⟩ :=
      (AlcovePath.isAlcove_iff P b).mp ((AlcovePath.isAlcoveStep_def P b ..).mp hst1).1
    set rL := AlcovePath.weightAffineRefl P β l₃ *
      AlcovePath.weightAffineRefl P γ l₂ * AlcovePath.weightAffineRefl P α l₁
    set rR := AlcovePath.weightAffineRefl P α k₃ *
      AlcovePath.weightAffineRefl P γ k₂ * AlcovePath.weightAffineRefl P β k₁
    have hA3_L : B₃₁ = (rL * g) '' AlcovePath.weightAlcove P b := by
      rw [hst3.eq_image_weightAffineRefl P b, hst2.eq_image_weightAffineRefl P b,
        hst1.eq_image_weightAffineRefl P b]; simp [rL, AffineEquiv.coe_mul, Set.image_image]
    have hA3_R : B₃₁ = (rR * g) '' AlcovePath.weightAlcove P b := by
      rw [hsk3.eq_image_weightAffineRefl P b, hsk2.eq_image_weightAffineRefl P b,
        hsk1.eq_image_weightAffineRefl P b]; simp [rR, AffineEquiv.coe_mul, Set.image_image]
    have heq_aff : rL = rR := mul_right_cancel <| congrArg Subtype.val <|
      AlcovePath.eq_of_image_weightAlcove_eq P b
        (g₁ := ⟨rL * g, hr_mem _ _ _ (AlcovePath.weightAffineRefl_mem_affineWeylGroup ..)
          (AlcovePath.weightAffineRefl_mem_affineWeylGroup ..)
          (AlcovePath.weightAffineRefl_mem_affineWeylGroup ..) _ hg⟩)
        (g₂ := ⟨rR * g, hr_mem _ _ _ (AlcovePath.weightAffineRefl_mem_affineWeylGroup ..)
          (AlcovePath.weightAffineRefl_mem_affineWeylGroup ..)
          (AlcovePath.weightAffineRefl_mem_affineWeylGroup ..) _ hg⟩)
        (hA3_L.symm.trans hA3_R)
    have h0 := congrArg (fun f : M ≃ᵃ[R] M ↦ f 0) heq_aff
    have h0R := ybA2_affine_eval_zero P hcomm hβα k₁ k₂ k₃; rw [hγ_sym] at h0R
    rw [ybA2_affine_eval_zero P hcomm hαβ l₁ l₂ l₃, h0R] at h0
    have hlin : ((l₂ : R) - ((k₁ + k₃ : ℤ) : R)) • P.root α +
        (((l₁ + l₃ : ℤ) : R) - (k₂ : R)) • P.root β = 0 := by
      calc _ = ((l₂ : R) • P.root α + ((l₁ + l₃ : ℤ) : R) • P.root β) -
              ((k₂ : R) • P.root β + ((k₁ + k₃ : ℤ) : R) • P.root α) := by module
        _ = 0 := sub_eq_zero.mpr h0
    have hli : LinearIndependent R ![P.root α, P.root β] := by
      rw [P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ, RootPairing.coxeterWeightIn,
        hcomm β α, hαβ]; decide
    have hc := Fintype.linearIndependent_iff.mp hli
      ![(l₂ : R) - ((k₁ + k₃ : ℤ) : R), ((l₁ + l₃ : ℤ) : R) - (k₂ : R)]
      (by simpa [Fin.sum_univ_two] using hlin)
    have hc0 : l₂ = k₁ + k₃ := Int.cast_injective (sub_eq_zero.mp (hc 0))
    have hc1 : l₁ + l₃ = k₂ := Int.cast_injective (sub_eq_zero.mp (hc 1))
    exact ⟨by omega, by omega⟩
  have hpre_len := AlcovePath.length_alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre
  have hLΞ' : AlcovePath.alcoveStepLevels P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) =
      AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre ++
        [k₁, k₂, k₃] ++ AlcovePath.alcoveStepLevelsFrom P b B₃₁ suf := hLΞ
  have hLΓ' : AlcovePath.alcoveStepLevels P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) =
      AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre ++
        [l₁, l₂, l₃] ++ AlcovePath.alcoveStepLevelsFrom P b B₃₁ suf := hLΓ
  have hmid := fun (k : ℕ) (hk : k < 3) (m : List ℤ) (hm : m.length = 3) ↦
    getElem_pre_mid_suf_mid' (k := k)
      (AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre) m
      (AlcovePath.alcoveStepLevelsFrom P b B₃₁ suf) hpre_len (hm ▸ hk)
      (by simp [hpre_len, hm]; omega)
  have hmid0 : ∀ (m : List ℤ) (hm : m.length = 3),
      (AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre ++ m ++
        AlcovePath.alcoveStepLevelsFrom P b B₃₁ suf)[pre.length]'(by simp [hpre_len, hm]) =
        m[0]'(by omega) :=
    fun m hm ↦ by simpa only [add_zero] using hmid 0 (by omega) m hm
  refine ⟨fun t ht hout ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hLΞ', hLΓ']
    exact getElem_pre_mid_suf _ [l₁, l₂, l₃] [k₁, k₂, k₃] _ rfl
      (by simpa [hLΓ] using (show t < (AlcovePath.alcoveStepLevels P b Γ).length by
        rw [AlcovePath.length_alcoveStepLevels]; exact ht))
      (by simpa [hpre_len] using hout)
  · simp only [hLΞ', hLΓ', hmid0 [k₁, k₂, k₃] rfl, hmid 2 (by omega) [l₁, l₂, l₃] rfl]
    exact hk1_eq_l3
  · simp only [hLΞ', hLΓ', hmid 2 (by omega) [k₁, k₂, k₃] rfl, hmid0 [l₁, l₂, l₃] rfl]
    exact hl1_eq_k3.symm
  · simp only [hLΓ', hmid0 [l₁, l₂, l₃] rfl, hmid 1 (by omega) [l₁, l₂, l₃] rfl,
      hmid 2 (by omega) [l₁, l₂, l₃] rfl]; exact hl2_eq.1
  · simp only [hLΞ', hLΓ', hmid 1 (by omega) [k₁, k₂, k₃] rfl, hmid 1 (by omega) [l₁, l₂, l₃] rfl]
    exact hl2_eq.2.trans hl2_eq.1.symm

/-- **Alcove-step colevel relations for a type-$A_2$ Yang–Baxter move**. -/
theorem ybA2_alcoveStepCoLevels
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf)) :
    let Γ := pre ++ [α, P.reflectionPerm α β, β] ++ suf
    let Ξ := pre ++ [β, P.reflectionPerm α β, α] ++ suf
    let s := pre.length
    (∀ t : ℕ, (ht : t < Γ.length) → (t < s ∨ s + 3 ≤ t) →
      (AlcovePath.alcoveStepCoLevels P b lam Ξ)[t]'(by simp [Ξ, Γ] at ht ⊢; omega) =
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[t]'(by simp [ht])) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s + 2]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 1]'(by simp [Γ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s]'(by simp [Γ, s]) +
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 2]'(by simp [Γ, s]) ∧
    (AlcovePath.alcoveStepCoLevels P b lam Ξ)[s + 1]'(by simp [Ξ, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + 1]'(by simp [Γ, s]) := by
  dsimp only
  obtain ⟨hout, hk1, hk3, hl2, hk2⟩ := ybA2_alcoveStepLevels P b hcomm hαβ hΓ
  have hcor : AlcovePath.corootInt P (P.reflectionPerm α β) lam =
      AlcovePath.corootInt P α lam + AlcovePath.corootInt P β lam := by
    apply AlcovePath.corootInt_eq_of_eq P
    have hval := LinearMap.congr_fun
      (congrArg P.flip.toPerfPair (coroot_reflectionPerm_of_pairingIn_neg_one P hαβ)) lam
    simp only [map_add, LinearMap.add_apply] at hval
    change P.coroot' (P.reflectionPerm α β) lam = P.coroot' α lam + P.coroot' β lam at hval
    rw [hval, Int.cast_add, AlcovePath.cast_corootInt P hlam, AlcovePath.cast_corootInt P hlam]
  have hm := fun (m : List ι) (hm : m.length = 3) (k : ℕ) (hk : k < 3) ↦
    getElem_pre_mid_suf_mid' (k := k) pre m suf rfl (hm ▸ hk) (by simp [hm]; omega)
  have hm0 : ∀ (m : List ι) (hm : m.length = 3),
      (pre ++ m ++ suf)[pre.length]'(by simp [hm]) = m[0]'(by omega) :=
    fun m hml ↦ by simpa only [add_zero] using hm m hml 0 (by omega)
  refine ⟨fun t ht h ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [AlcovePath.getElem_alcoveStepCoLevels, AlcovePath.getElem_alcoveStepCoLevels, hout t ht h,
      getElem_pre_mid_suf pre [α, P.reflectionPerm α β, β]
        [β, P.reflectionPerm α β, α] suf rfl ht h]
  · simp only [AlcovePath.getElem_alcoveStepCoLevels, hk1,
      hm0 [β, P.reflectionPerm α β, α] rfl, hm [α, P.reflectionPerm α β, β] rfl 2 (by omega)]; rfl
  · simp only [AlcovePath.getElem_alcoveStepCoLevels, hk3,
      hm [β, P.reflectionPerm α β, α] rfl 2 (by omega), hm0 [α, P.reflectionPerm α β, β] rfl]; rfl
  · simp only [AlcovePath.getElem_alcoveStepCoLevels, hm0 [α, P.reflectionPerm α β, β] rfl,
      hm [α, P.reflectionPerm α β, β] rfl 1 (by omega),
      hm [α, P.reflectionPerm α β, β] rfl 2 (by omega)]
    change AlcovePath.corootInt P (P.reflectionPerm α β) lam - _ =
      (AlcovePath.corootInt P α lam - _) + (AlcovePath.corootInt P β lam - _)
    rw [hcor, hl2]; ring
  · simp only [AlcovePath.getElem_alcoveStepCoLevels, hk2,
      hm [β, P.reflectionPerm α β, α] rfl 1 (by omega),
      hm [α, P.reflectionPerm α β, β] rfl 1 (by omega)]; rfl

end LevelRelations

/-! ### Local window invariance and patching helpers -/

section WindowInvariance

/-- Window index embedding `i ↦ s + i`. -/
def winIdx {n s k : ℕ} (hsk : s + k ≤ n) (i : Fin k) : Fin n := ⟨s + i.1, by omega⟩

private lemma winIdx_injective {n s k : ℕ} (hsk : s + k ≤ n) :
    Function.Injective (winIdx hsk) := fun _ _ h ↦ Fin.ext (by
  have := congrArg Fin.val h; dsimp [winIdx] at this; omega)

@[to_additive]
private lemma prod_split_window {A : Type*} [CommMonoid A] {n s k : ℕ} (hsk : s + k ≤ n)
    (f : Fin n → A) :
    ∏ t : Fin n, f t =
      (∏ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < s ∨ s + k ≤ t.1), f t) *
      ∏ i : Fin k, f (winIdx hsk i) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n ↦ t.1 < s ∨ s + k ≤ t.1)]
  congr 1
  refine (Finset.prod_nbij (winIdx hsk) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp [winIdx]; omega⟩) (fun _ _ _ _ h ↦ winIdx_injective hsk h) (fun t ht ↦ ?_)
    fun _ _ ↦ rfl).symm
  rw [Finset.mem_coe, Finset.mem_filter] at ht
  exact ⟨⟨t.1 - s, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
    Fin.ext (by dsimp [winIdx]; omega)⟩

private lemma sum_filter_lt_winIdx {A : Type*} [AddCommMonoid A] {n s k : ℕ} (hsk : s + k ≤ n)
    (f : Fin n → A) (i : Fin k) :
    ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < s + i.1 + 1), f t =
      (∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < s), f t) +
      ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ j.1 ≤ i.1), f (winIdx hsk j) := by
  set S := (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < s + i.1 + 1)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun t : Fin n ↦ t.1 < s)]; congr 1
  · congr 1; ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · refine (Finset.sum_nbij (winIdx hsk) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ winIdx_injective hsk h)
      (fun t ht ↦ ?_) fun _ _ ↦ rfl).symm
    · rw [Finset.mem_filter] at hj ⊢; rw [Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, by dsimp [winIdx]; omega⟩, by dsimp [winIdx]; omega⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
      exact ⟨⟨t.1 - s, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩), Fin.ext (by dsimp [winIdx]; omega)⟩

private lemma sum_filter_lt_of_ge {A : Type*} [AddCommMonoid A] {n s k m : ℕ} (hsk : s + k ≤ n)
    (hm : s + k ≤ m) (f : Fin n → A) :
    ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < m), f t =
      (∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < s), f t) +
      (∑ i : Fin k, f (winIdx hsk i)) +
      (∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ s + k ≤ t.1 ∧ t.1 < m), f t) := by
  set S := (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < m)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun t : Fin n ↦ t.1 < s + k),
    show S.filter (fun t : Fin n ↦ t.1 < s + k) = Finset.univ.filter (fun t : Fin n ↦ t.1 < s + k)
      by ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    show S.filter (fun t : Fin n ↦ ¬ t.1 < s + k) =
      Finset.univ.filter (fun t : Fin n ↦ s + k ≤ t.1 ∧ t.1 < m)
      by ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega]; congr 1
  set T := (Finset.univ : Finset (Fin n)).filter (fun t ↦ t.1 < s + k)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t : Fin n ↦ t.1 < s)]; congr 1
  · congr 1; ext t; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · refine (Finset.sum_nbij (winIdx hsk) (fun i _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [winIdx]; omega⟩,
        by dsimp [winIdx]; omega⟩)
      (fun _ _ _ _ h ↦ winIdx_injective hsk h) (fun t ht ↦ ?_) fun _ _ ↦ rfl).symm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
    exact ⟨⟨t.1 - s, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.ext (by dsimp [winIdx]; omega)⟩

@[to_additive]
private lemma prod_finCongr {A : Type*} [CommMonoid A] {m n : ℕ} (hmn : m = n) (p : ℕ → Prop)
    [DecidablePred p] (f : Fin m → A) (g : Fin n → A)
    (hfg : ∀ t : Fin n, p t.1 → f ⟨t.1, hmn.symm ▸ t.2⟩ = g t) :
    ∏ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t ↦ p t.1), f t =
      ∏ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t ↦ p t.1), g t := by
  subst hmn; exact Finset.prod_congr rfl fun t ht ↦ hfg t (Finset.mem_filter.mp ht).2

private lemma ite_prop_congr {α : Type*} {p q : Prop} {d₁ : Decidable p} {d₂ : Decidable q}
    (hpq : p ↔ q) {a b c d : α} (h1 : a = c) (h2 : b = d) :
    (@ite _ p d₁ a b) = (@ite _ q d₂ c d) := by
  by_cases hp : p <;> [rw [ite_eq_left hp, ite_eq_left (hpq.mp hp), h1];
    rw [ite_eq_right hp, ite_eq_right (mt hpq.mpr hp), h2]]

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
  [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Per-step contribution to `walkSign`. -/
noncomputable def stepSignFactor (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  (@ite _ (t ∈ stepSet P Γ ws ∧ b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
    (Classical.propDecidable _) (-1 : ℤ) 1) *
  (@ite _ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _) (-1 : ℤ) 1)

omit [Nonempty ι] in
private lemma walkSign_eq_prod_stepSignFactor {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) :
    walkSign P b Γ ws bb = ∏ t : Fin Γ.length, stepSignFactor P b Γ ws bb t := by
  classical
  rw [walkSign_eq_step_pos P b hws bb]
  simp only [stepSignFactor, Finset.prod_mul_distrib]
  have hprod_ite : ∀ (Q : Fin Γ.length → Prop),
      ∏ t : Fin Γ.length, (@ite _ (Q t) (Classical.propDecidable _) (-1 : ℤ) 1) =
        ∏ _t ∈ Finset.univ.filter Q, (-1 : ℤ) := fun Q ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ Q,
      Finset.prod_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_filter.mp ht).2,
      Finset.prod_congr rfl fun t ht ↦ ite_eq_right (Finset.mem_filter.mp ht).2,
      Finset.prod_const_one, mul_one]
  rw [hprod_ite, hprod_ite]; congr 1
  · exact Finset.prod_congr (by ext t; simp) fun _ _ ↦ rfl
  · rw [← Finset.prod_filter_mul_prod_filter_not (staySimpleSet P b Γ ws) (fun t ↦ bb t = true),
      Finset.prod_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_filter.mp ht).2,
      Finset.prod_congr rfl fun t ht ↦ ite_eq_right (Finset.mem_filter.mp ht).2,
      Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext t; simp) fun _ _ ↦ rfl

/-- Product of `stepSignFactor` across the length-`k` window starting at `s`. -/
noncomputable def windowSign (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s k : ℕ} (hsk : s + k ≤ Γ.length) : ℤ :=
  ∏ i : Fin k, stepSignFactor P b Γ ws bb (winIdx hsk i)

/-- Sum of `qwtStep` across the length-`k` window starting at `s`. -/
noncomputable def windowQwt (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s k : ℕ} (hsk : s + k ≤ Γ.length) : M :=
  ∑ i : Fin k, qwtStep P b Γ ws bb (winIdx hsk i)

/-- Sum of `qwtCorootStep` across the length-`k` window starting at `s`. -/
noncomputable def windowQwtCoroot (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s k : ℕ} (hsk : s + k ≤ Γ.length) : N :=
  ∑ i : Fin k, qwtCorootStep P b Γ ws bb (winIdx hsk i)

/-- Sum of `wtStep` across the length-`k` window starting at `s`. -/
noncomputable def windowWt (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    {s k : ℕ} (hsk : s + k ≤ Γ.length) : M :=
  ∑ i : Fin k, wtStep P b lam Γ ws (winIdx hsk i)

/-- Local degree contribution `X` across the length-`k` window starting at `s`. -/
noncomputable def windowDeg' (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) {s k : ℕ} (hsk : s + k ≤ Γ.length) : ℤ :=
  (∑ i : Fin k, intPairing P (wtStep P b lam Γ ws (winIdx hsk i))
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i.1),
        qwtCorootStep P b Γ ws bb (winIdx hsk j))) -
  (∑ i : Fin k, @ite _ (winIdx hsk i ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
      (rootSign P b Γ[winIdx hsk i] *
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[s + i.1]'(by simp; omega)) 0) -
  (∑ i : Fin k, @ite _ (winIdx hsk i ∈ staySimpleSet P b Γ ws ∧ bb (winIdx hsk i) = true)
      (Classical.propDecidable _)
      ((AlcovePath.alcoveStepCoLevels P b lam Γ)[s + i.1]'(by simp; omega)) 0)

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma intPairing_sum_left' {α : Type*} (S : Finset α) (f : α → M)
    (hf : ∀ a ∈ S, f a ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (∑ a ∈ S, f a) y = ∑ a ∈ S, intPairing P (f a) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      intPairing_add_left P (hf a (Finset.mem_insert_self a S))
        (Submodule.sum_mem _ fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)) hy,
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

/-- Local-to-global invariance: matching walk data outside `[s, s+k)` and matching the five
local window quantities implies matching all six global walk invariants (`walkSign`, `walkEnd`,
`qwt`, `qwtCoroot`, `walkWt`, `walkDeg`). -/
lemma window_invariants {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} (hlen : Ξ.length = Γ.length) {s k : ℕ} (hsk : s + k ≤ Γ.length)
    {w : P.weylGroup} {ws : Fin (Γ.length + 1) → P.weylGroup} {bb : Fin Γ.length → Bool}
    {vs : Fin (Ξ.length + 1) → P.weylGroup} {bc : Fin Ξ.length → Bool}
    (hws : IsQuantumWalk P b Γ w ws) (hvs : IsQuantumWalk P b Ξ w vs)
    (hroot : ∀ t (ht : t < Γ.length), (t < s ∨ s + k ≤ t) → Ξ[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    (hcol : ∀ t (ht : t < Γ.length), (t < s ∨ s + k ≤ t) →
      (AlcovePath.alcoveStepCoLevels P b lam Ξ)[t]'(by simp [hlen, ht]) =
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[t]'(by simp [ht]))
    (hwalk : ∀ i (hi : i < Γ.length + 1), (i ≤ s ∨ s + k ≤ i) →
      vs ⟨i, by omega⟩ = ws ⟨i, hi⟩)
    (hdec : ∀ t (ht : t < Γ.length), (t < s ∨ s + k ≤ t) → bc ⟨t, by omega⟩ = bb ⟨t, ht⟩)
    (eps : ℤ)
    (hWsign : windowSign P b Ξ vs bc (hlen.symm ▸ hsk) = eps * windowSign P b Γ ws bb hsk)
    (hWqwt : windowQwt P b Ξ vs bc (hlen.symm ▸ hsk) = windowQwt P b Γ ws bb hsk)
    (hWqwtC : windowQwtCoroot P b Ξ vs bc (hlen.symm ▸ hsk) = windowQwtCoroot P b Γ ws bb hsk)
    (hWwt : windowWt P b lam Ξ vs (hlen.symm ▸ hsk) = windowWt P b lam Γ ws hsk)
    (hWdeg : windowDeg' P b lam Ξ vs bc (hlen.symm ▸ hsk) = windowDeg' P b lam Γ ws bb hsk) :
    walkSign P b Ξ vs bc = eps * walkSign P b Γ ws bb ∧ walkEnd P vs = walkEnd P ws ∧
    qwt P b Ξ vs bc = qwt P b Γ ws bb ∧ qwtCoroot P b Ξ vs bc = qwtCoroot P b Γ ws bb ∧
    walkWt P b lam Ξ vs = walkWt P b lam Γ ws ∧
    walkDeg P b lam Ξ vs bc = walkDeg P b lam Γ ws bb := by
  classical
  have hcast : ∀ t (ht : t < Γ.length), (t < s ∨ s + k ≤ t) →
      vs (⟨t, by omega⟩ : Fin Ξ.length).castSucc = ws (⟨t, ht⟩ : Fin Γ.length).castSucc ∧
      vs (⟨t, by omega⟩ : Fin Ξ.length).succ = ws (⟨t, ht⟩ : Fin Γ.length).succ :=
    fun t ht hout ↦ ⟨hwalk t (by omega) (by omega), hwalk (t + 1) (by omega) (by omega)⟩
  have hstep_out : ∀ t (ht : t < Γ.length) (hout : t < s ∨ s + k ≤ t),
      ((⟨t, by omega⟩ : Fin Ξ.length) ∈ stepSet P Ξ vs ↔
        (⟨t, ht⟩ : Fin Γ.length) ∈ stepSet P Γ ws) ∧
      ((⟨t, by omega⟩ : Fin Ξ.length) ∈ downStepSet P b Ξ vs ↔
        (⟨t, ht⟩ : Fin Γ.length) ∈ downStepSet P b Γ ws) ∧
      ((⟨t, by omega⟩ : Fin Ξ.length) ∈ staySimpleSet P b Ξ vs ↔
        (⟨t, ht⟩ : Fin Γ.length) ∈ staySimpleSet P b Γ ws) := fun t ht hout ↦ by
    obtain ⟨hc, hs⟩ := hcast t ht hout; have hr := hroot t ht hout
    exact ⟨by simp only [mem_stepSet, hc, hs], by simp only [mem_downStepSet, hc, hs],
      by simp only [mem_staySimpleSet, hc, hs, Fin.getElem_fin, hr]⟩
  have hsign_out : ∀ t (ht : t < Γ.length) (hout : t < s ∨ s + k ≤ t),
      stepSignFactor P b Ξ vs bc ⟨t, by omega⟩ = stepSignFactor P b Γ ws bb ⟨t, ht⟩ :=
    fun t ht hout ↦ by
      obtain ⟨hc, _⟩ := hcast t ht hout; obtain ⟨hst, _, hss⟩ := hstep_out t ht hout
      exact congrArg₂ (· * ·) (ite_prop_congr (by rw [hst, hc, Fin.getElem_fin, Fin.getElem_fin,
        hroot t ht hout]) rfl rfl) (ite_prop_congr (by rw [hss, hdec t ht hout]) rfl rfl)
  have hqwt_out : ∀ t (ht : t < Γ.length) (hout : t < s ∨ s + k ≤ t),
      qwtStep P b Ξ vs bc ⟨t, by omega⟩ = qwtStep P b Γ ws bb ⟨t, ht⟩ := fun t ht hout ↦ by
    obtain ⟨_, hs⟩ := hcast t ht hout; obtain ⟨_, hd, hss⟩ := hstep_out t ht hout
    rw [qwtStep_def, qwtStep_def]
    refine ite_prop_congr hd (by rw [hs, Fin.getElem_fin, Fin.getElem_fin, hroot t ht hout]) ?_
    exact ite_prop_congr (by rw [hss, hdec t ht hout])
      (by rw [hs, Fin.getElem_fin, Fin.getElem_fin, hroot t ht hout]) rfl
  have hqwtC_out : ∀ t (ht : t < Γ.length) (hout : t < s ∨ s + k ≤ t),
      qwtCorootStep P b Ξ vs bc ⟨t, by omega⟩ = qwtCorootStep P b Γ ws bb ⟨t, ht⟩ :=
    fun t ht hout ↦ by
      obtain ⟨_, hs⟩ := hcast t ht hout; obtain ⟨_, hd, hss⟩ := hstep_out t ht hout
      rw [qwtCorootStep_def, qwtCorootStep_def]
      refine ite_prop_congr hd (by rw [hs, Fin.getElem_fin, Fin.getElem_fin, hroot t ht hout]) ?_
      exact ite_prop_congr (by rw [hss, hdec t ht hout])
        (by rw [hs, Fin.getElem_fin, Fin.getElem_fin, hroot t ht hout]) rfl
  have hwt_out : ∀ t (ht : t < Γ.length) (hout : t < s ∨ s + k ≤ t),
      wtStep P b lam Ξ vs ⟨t, by omega⟩ = wtStep P b lam Γ ws ⟨t, ht⟩ := fun t ht hout ↦ by
    obtain ⟨hc, _⟩ := hcast t ht hout; obtain ⟨hst, _, _⟩ := hstep_out t ht hout
    rw [wtStep_eq P b hvs hlam, wtStep_eq P b hws hlam]
    refine ite_prop_congr hst ?_ rfl
    rw [Fin.getElem_fin, Fin.getElem_fin, hc, hroot t ht hout, hcol t ht hout]
  have hsign : walkSign P b Ξ vs bc = eps * walkSign P b Γ ws bb := by
    rw [walkSign_eq_prod_stepSignFactor P b hvs bc, walkSign_eq_prod_stepSignFactor P b hws bb,
      prod_split_window (hlen.symm ▸ hsk), prod_split_window hsk]
    change _ * windowSign P b Ξ vs bc (hlen.symm ▸ hsk) = eps * (_ * windowSign P b Γ ws bb hsk)
    rw [hWsign, prod_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦ hsign_out t.1 t.2 ht]
    ring
  have hend : walkEnd P vs = walkEnd P ws := by
    rw [walkEnd_def, walkEnd_def]
    convert hwalk Γ.length (by omega) (Or.inr hsk) using 2 <;> exact Fin.ext (by simp [hlen])
  have hqwt : qwt P b Ξ vs bc = qwt P b Γ ws bb := by
    rw [qwt_eq_sum, qwt_eq_sum, sum_split_window (hlen.symm ▸ hsk), sum_split_window hsk]
    change _ + windowQwt P b Ξ vs bc (hlen.symm ▸ hsk) = _ + windowQwt P b Γ ws bb hsk
    rw [hWqwt, sum_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦ hqwt_out t.1 t.2 ht]
  have hqwtC : qwtCoroot P b Ξ vs bc = qwtCoroot P b Γ ws bb := by
    rw [qwtCoroot_eq_sum, qwtCoroot_eq_sum,
      sum_split_window (hlen.symm ▸ hsk), sum_split_window hsk]
    change _ + windowQwtCoroot P b Ξ vs bc (hlen.symm ▸ hsk) = _ + windowQwtCoroot P b Γ ws bb hsk
    rw [hWqwtC, sum_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦ hqwtC_out t.1 t.2 ht]
  have hwt : walkWt P b lam Ξ vs = walkWt P b lam Γ ws := by
    rw [walkWt_eq_sum, walkWt_eq_sum,
      ((isQuantumWalk_iff P b _ _ _).mp hvs).1, ((isQuantumWalk_iff P b _ _ _).mp hws).1,
      sum_split_window (hlen.symm ▸ hsk), sum_split_window hsk]
    change _ + (_ + windowWt P b lam Ξ vs (hlen.symm ▸ hsk)) =
      _ + (_ + windowWt P b lam Γ ws hsk)
    rw [hWwt, sum_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦ hwt_out t.1 t.2 ht]
  have hpref_lt : ∀ m ≤ s, qwtCorootPrefix P b Ξ vs bc m = qwtCorootPrefix P b Γ ws bb m :=
    fun m hm ↦ by
      rw [qwtCorootPrefix_def, qwtCorootPrefix_def]
      exact sum_finCongr hlen (fun n ↦ n < m) _ _ fun t ht ↦ hqwtC_out t.1 t.2 (Or.inl (by omega))
  have hpref_ge : ∀ m, s + k ≤ m → qwtCorootPrefix P b Ξ vs bc m = qwtCorootPrefix P b Γ ws bb m :=
    fun m hm ↦ by
      rw [qwtCorootPrefix_def, qwtCorootPrefix_def, sum_filter_lt_of_ge (hlen.symm ▸ hsk) hm,
        sum_filter_lt_of_ge hsk hm, ← qwtCorootPrefix_def, ← qwtCorootPrefix_def, hpref_lt s le_rfl]
      change _ + windowQwtCoroot P b Ξ vs bc (hlen.symm ▸ hsk) + _ =
        _ + windowQwtCoroot P b Γ ws bb hsk + _
      rw [hWqwtC, sum_finCongr hlen (fun n ↦ s + k ≤ n ∧ n < m) _ _
        fun t ht ↦ hqwtC_out t.1 t.2 (Or.inr ht.1)]
  have hdeg' : walkDeg' P b lam Ξ vs bc = walkDeg' P b lam Γ ws bb := by
    have hsum_ite : ∀ {n : ℕ} (Q : Fin n → Prop) (f : Fin n → ℤ),
        ∑ t : Fin n, (@ite _ (Q t) (Classical.propDecidable _) (f t) 0) =
          ∑ t ∈ Finset.univ.filter Q, f t := fun Q f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q,
        Finset.sum_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_filter.mp ht).2,
        Finset.sum_congr rfl fun t ht ↦ ite_eq_right (Finset.mem_filter.mp ht).2,
        Finset.sum_const_zero, add_zero]
    have hrewrite : ∀ (L : List ι) (us : Fin (L.length + 1) → P.weylGroup)
        (dd : Fin L.length → Bool) (_ : IsQuantumWalk P b L w us) (hl : s + k ≤ L.length),
        walkDeg' P b lam L us dd =
          ((∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 < s ∨ s + k ≤ t.1),
              intPairing P (wtStep P b lam L us t) (qwtCorootPrefix P b L us dd (t.1 + 1))) -
            (∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 < s ∨ s + k ≤ t.1),
              @ite _ (t ∈ downStepSet P b L us) (Classical.propDecidable _)
                (rootSign P b L[t] * (AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp)) 0) -
            (∑ t ∈ Finset.univ.filter (fun t : Fin L.length ↦ t.1 < s ∨ s + k ≤ t.1),
              @ite _ (t ∈ staySimpleSet P b L us ∧ dd t = true) (Classical.propDecidable _)
                ((AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp)) 0)) +
          intPairing P (windowWt P b lam L us hl) (qwtCorootPrefix P b L us dd s) +
          windowDeg' P b lam L us dd hl := fun L us dd hus hl ↦ by
      rw [walkDeg'_def]
      have hd_eq : ∑ t ∈ downStepSet P b L us,
            rootSign P b L[t] * (AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp) =
          ∑ t : Fin L.length, @ite _ (t ∈ downStepSet P b L us) (Classical.propDecidable _)
            (rootSign P b L[t] * (AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp)) 0 := by
        rw [hsum_ite]; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      have hs_eq : ∑ t ∈ staySimpleSet P b L us,
            (if dd t then (AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp) else 0) =
          ∑ t : Fin L.length, @ite _ (t ∈ staySimpleSet P b L us ∧ dd t = true)
            (Classical.propDecidable _)
            ((AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp)) 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsum_ite]
        exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      rw [hd_eq, hs_eq, sum_split_window hl, sum_split_window hl, sum_split_window hl]
      have hwin_pair : ∑ i : Fin k, intPairing P (wtStep P b lam L us (winIdx hl i))
            (qwtCorootPrefix P b L us dd ((winIdx hl i).1 + 1)) =
          intPairing P (windowWt P b lam L us hl) (qwtCorootPrefix P b L us dd s) +
          ∑ i : Fin k, intPairing P (wtStep P b lam L us (winIdx hl i))
            (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i.1),
              qwtCorootStep P b L us dd (winIdx hl j)) := by
        rw [windowWt, intPairing_sum_left' P _ _
          (fun i _ ↦ P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hus hlam _))
          (qwtCorootPrefix_mem_corootSpan P b L us dd s), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [qwtCorootPrefix_def, show (winIdx hl i).1 + 1 = s + i.1 + 1 from rfl,
          sum_filter_lt_winIdx hl _ i, ← qwtCorootPrefix_def, intPairing_add_right P
            (P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hus hlam _))
            (qwtCorootPrefix_mem_corootSpan P b L us dd s)
            (Submodule.sum_mem _ fun j _ ↦ qwtCorootStep_mem_corootSpan P b L us dd _)]
      rw [hwin_pair, windowDeg']; simp only [winIdx]; ring
    rw [hrewrite Ξ vs bc hvs (hlen.symm ▸ hsk), hrewrite Γ ws bb hws hsk,
      hWwt, hpref_lt s le_rfl, hWdeg]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) rfl) rfl
    · refine sum_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦ ?_
      rw [hwt_out t.1 t.2 ht]; rcases ht with hlt | hge
      · rw [hpref_lt (t.1 + 1) (by omega)]
      · rw [hpref_ge (t.1 + 1) (by omega)]
    · exact sum_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦
        ite_prop_congr (hstep_out t.1 t.2 ht).2.1
          (by rw [Fin.getElem_fin, Fin.getElem_fin, hroot t.1 t.2 ht, hcol t.1 t.2 ht]) rfl
    · exact sum_finCongr hlen (fun n ↦ n < s ∨ s + k ≤ n) _ _ fun t ht ↦
        ite_prop_congr (by rw [(hstep_out t.1 t.2 ht).2.2, hdec t.1 t.2 ht]) (hcol t.1 t.2 ht) rfl
  exact ⟨hsign, hend, hqwt, hqwtC, hwt, by rw [walkDeg_def, walkDeg_def, hqwt, hqwtC, hdeg']⟩

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma stepSignFactor_of_step {Γ : List ι} {ws : Fin (Γ.length + 1) → P.weylGroup}
    {bb : Fin Γ.length → Bool} {t : Fin Γ.length} (ht : t ∈ stepSet P Γ ws) :
    stepSignFactor P b Γ ws bb t = -rootSign P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) := by
  have hns := Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b Γ ws) ht
  have h2 : (@ite _ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _)
      (-1 : ℤ) 1) = 1 := ite_eq_right fun h ↦ hns h.1
  rw [stepSignFactor, h2, mul_one]
  by_cases hp : b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])
  · rw [ite_eq_left ⟨ht, hp⟩, rootSign_of_isPos P b hp]
  · rw [ite_eq_right (fun h ↦ hp h.2), rootSign_of_isNeg P b hp]; norm_num

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma stepSignFactor_of_stay {Γ : List ι} {ws : Fin (Γ.length + 1) → P.weylGroup}
    {bb : Fin Γ.length → Bool} {t : Fin Γ.length} (ht : t ∉ stepSet P Γ ws) :
    stepSignFactor P b Γ ws bb t =
      @ite _ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _) (-1 : ℤ) 1 := by
  rw [stepSignFactor, ite_eq_right (fun h ↦ ht h.1), one_mul]

omit [Nonempty ι] in
private lemma rootSign_of_isQuantumEdge {w : P.weylGroup} {γ : ι}
    (hq : IsQuantumEdge P b w (posRootAbs P b (P.weylGroupToPerm w⁻¹ γ))) :
    rootSign P b γ = -rootSign P b (P.weylGroupToPerm w⁻¹ γ) := by
  have h := hq.isPos_weylGroupToPerm_iff_not P b
  have hcancel : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ γ) = γ := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hcancel] at h; by_cases hp : b.IsPos (P.weylGroupToPerm w⁻¹ γ)
  · rw [rootSign_of_isPos P b hp, rootSign_of_isNeg P b (fun hg ↦ (h.mp hg) hp)]
  · rw [rootSign_of_isNeg P b hp, rootSign_of_isPos P b (h.mpr hp)]; norm_num

end WindowInvariance

/-! ### Three-step patching and rank-2 ($A_2$) window evaluation -/

section A2WindowEval

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Six walk invariants relating a decorated walk `d₁` on `Γ` to `d₂` on `Ξ`, with sign factor
`eps ∈ {1, -1}` (`1` for a sign-preserving bijection, `-1` for a sign-reversing involution). -/
def YBPairInvariants (lam : M) {Γ Ξ : List ι} {w : P.weylGroup}
    (eps : ℤ) (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ w) : Prop :=
  walkSign P b Ξ d₂.1.1 d₂.1.2 = eps * walkSign P b Γ d₁.1.1 d₁.1.2 ∧
  walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧
  qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
  qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
  walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
  walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2

lemma ybPairInvariants_def (lam : M) {Γ Ξ : List ι} {w : P.weylGroup}
    (eps : ℤ) (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ w) :
    YBPairInvariants P b lam eps d₁ d₂ =
      (walkSign P b Ξ d₂.1.1 d₂.1.2 = eps * walkSign P b Γ d₁.1.1 d₁.1.2 ∧
        walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
        qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
        walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
        walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2) := (rfl)

@[simp, grind =] theorem ybPairInvariants_iff (lam : M) {Γ Ξ : List ι} {w : P.weylGroup}
    (eps : ℤ) (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ w) :
    YBPairInvariants P b lam eps d₁ d₂ ↔
      walkSign P b Ξ d₂.1.1 d₂.1.2 = eps * walkSign P b Γ d₁.1.1 d₁.1.2 ∧
      walkEnd P d₂.1.1 = walkEnd P d₁.1.1 ∧ qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2 ∧
      qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2 ∧
      walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1 ∧
      walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2 := Iff.rfl

/-- Cancellation lemma for filtered sums of `walkTerm` under a bijection on `S₁ ≃ S₂` and
sign-reversing involutions on `S₁ᶜ` and `S₂ᶜ`. -/
lemma sum_filter_eq_of_bij_and_involutions [P.IsRootSystem] {lam : M}
    (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι} {w : P.weylGroup}
    {P₁ : DecoratedWalk P b Γ w → Prop} {P₂ : DecoratedWalk P b Ξ w → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (S₁ : Set {d // P₁ d}) (S₂ : Set {d // P₂ d}) (e : S₁ ≃ S₂)
    (f₁ : ↑S₁ᶜ → ↑S₁ᶜ) (f₂ : ↑S₂ᶜ → ↑S₂ᶜ)
    (he : ∀ x : S₁, YBPairInvariants P b lam 1 x.1.1 (e x).1.1)
    (hf₁ : ∀ x : ↑S₁ᶜ, f₁ (f₁ x) = x ∧ f₁ x ≠ x ∧ YBPairInvariants P b lam (-1) x.1.1 (f₁ x).1.1)
    (hf₂ : ∀ y : ↑S₂ᶜ, f₂ (f₂ y) = y ∧ f₂ y ≠ y ∧ YBPairInvariants P b lam (-1) y.1.1 (f₂ y).1.1) :
    (∑ d ∈ Finset.univ.filter P₁, walkTerm P b lam hlam Γ w d) =
    (∑ d ∈ Finset.univ.filter P₂, walkTerm P b lam hlam Ξ w d) := by
  classical
  have hwt_eq : ∀ {L₁ L₂ : List ι} {d₁ : DecoratedWalk P b L₁ w} {d₂ : DecoratedWalk P b L₂ w}
      {eps : ℤ}, YBPairInvariants P b lam eps d₁ d₂ →
      walkTerm P b lam hlam L₂ w d₂ = eps • walkTerm P b lam hlam L₁ w d₁ := by
    intro L₁ L₂ d₁ d₂ eps ⟨hsign, hend, hqwt, hqwtC, hwt, hdeg⟩
    rw [walkTerm_def, walkTerm_def, hsign, hdeg, hend, map_mul, mul_assoc, mul_smul]
    have hC : LaurentPolynomial.C eps = (eps : LaurentPolynomial ℤ) := map_intCast _ eps
    rw [hC, Int.cast_smul_eq_zsmul]
    exact congrArg (eps • ·) <| congrArg _ <| congrArg₂ (schubertLineBundle P (walkEnd P d₁.1.1))
      (Subtype.ext hqwtC) (Subtype.ext (by dsimp only; rw [hwt, hqwt]))
  have hzero : ∀ {L : List ι} {Q : DecoratedWalk P b L w → Prop} (S : Set {d // Q d})
      (f : ↑Sᶜ → ↑Sᶜ), Function.Involutive f →
      (∀ x : ↑Sᶜ, walkTerm P b lam hlam L w (f x).1.1 = -walkTerm P b lam hlam L w x.1.1) →
      ∑ x : ↑Sᶜ, walkTerm P b lam hlam L w x.1.1 = 0 := fun S f hf hneg ↦ by
    have hxeq : (∑ x : ↑Sᶜ, walkTerm P b lam hlam _ w x.1.1) =
        -∑ x : ↑Sᶜ, walkTerm P b lam hlam _ w x.1.1 :=
      calc _ = ∑ x : ↑Sᶜ, walkTerm P b lam hlam _ w (f x).1.1 :=
            (Fintype.sum_equiv hf.toPerm _ _ fun _ ↦ rfl).symm
        _ = ∑ x : ↑Sᶜ, -walkTerm P b lam hlam _ w x.1.1 := Finset.sum_congr rfl fun x _ ↦ hneg x
        _ = -∑ x : ↑Sᶜ, walkTerm P b lam hlam _ w x.1.1 := Finset.sum_neg_distrib _
    refine Finsupp.ext fun p ↦ LaurentPolynomial.ext fun n ↦ ?_
    have h1 := congrArg (fun x : SemiInfKGroup P ↦ (x p).coeff n) hxeq
    simp only [Finsupp.coe_neg, Pi.neg_apply, AddMonoidAlgebra.coeff_neg, Finsupp.coe_zero,
      Pi.zero_apply, AddMonoidAlgebra.coeff_zero] at h1 ⊢; omega
  have hsplit : ∀ {L : List ι} {Q : DecoratedWalk P b L w → Prop} [DecidablePred Q]
      (S : Set {d // Q d}),
      ∑ d ∈ Finset.univ.filter Q, walkTerm P b lam hlam L w d =
        (∑ d : S, walkTerm P b lam hlam L w d.1.1) +
        ∑ d : ↑Sᶜ, walkTerm P b lam hlam L w d.1.1 := by
    intro L Q _ S
    have hsub : ∑ d ∈ Finset.univ.filter Q, walkTerm P b lam hlam L w d =
        ∑ d : {d // Q d}, walkTerm P b lam hlam L w d.1 :=
      Finset.sum_subtype (Finset.univ.filter Q) (p := Q) (fun _ ↦ by simp)
        (fun d ↦ walkTerm P b lam hlam L w d)
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : {d // Q d} ↦ d ∈ S)]
    exact congrArg₂ (· + ·)
      (Finset.sum_subtype (Finset.univ.filter (fun d : {d // Q d} ↦ d ∈ S))
        (p := (· ∈ S)) (fun _ ↦ by simp) (fun d ↦ walkTerm P b lam hlam L w d.1))
      (Finset.sum_subtype (Finset.univ.filter (fun d : {d // Q d} ↦ ¬ d ∈ S))
        (p := (· ∈ Sᶜ)) (fun _ ↦ by simp [Set.mem_compl_iff])
        (fun d ↦ walkTerm P b lam hlam L w d.1))
  rw [hsplit S₁, hsplit S₂]
  have hz₁ : ∑ x : ↑S₁ᶜ, walkTerm P b lam hlam Γ w x.1.1 = 0 := by
    convert hzero S₁ f₁ (fun x ↦ (hf₁ x).1) fun x ↦ by simpa using hwt_eq (hf₁ x).2.2
  have hz₂ : ∑ y : ↑S₂ᶜ, walkTerm P b lam hlam Ξ w y.1.1 = 0 := by
    convert hzero S₂ f₂ (fun y ↦ (hf₂ y).1) fun y ↦ by simpa using hwt_eq (hf₂ y).2.2
  rw [hz₁, hz₂, add_zero, add_zero]
  convert Fintype.sum_equiv e (fun x : S₁ ↦ walkTerm P b lam hlam Γ w x.1.1)
    (fun y : S₂ ↦ walkTerm P b lam hlam Ξ w y.1.1) fun x ↦ by simpa using (hwt_eq (he x)).symm

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Left multiplication by a reflection `s_γ` has no fixed points. -/
lemma ne_ofIdx_mul {γ : ι} (u : P.weylGroup) : ofIdx P γ * u ≠ u := fun h ↦
  RootPairing.weylGroup.ofIdx_ne_one P γ (mul_right_cancel (b := u) (by rw [h, one_mul]))

/-- Replace entries `s + 1` and `s + 2` of a walk sequence `ws`. -/
def patchWs3 {m n : ℕ} (s : ℕ) (hmn : m = n) (ws : Fin (n + 1) → P.weylGroup)
    (u₁ u₂ : P.weylGroup) : Fin (m + 1) → P.weylGroup := fun i ↦
  if i.1 = s + 1 then u₁ else if i.1 = s + 2 then u₂ else ws ⟨i.1, by omega⟩

/-- Replace entries `s`, `s + 1`, and `s + 2` of a decoration map `bb`. -/
def patchBb3 {m n : ℕ} (s : ℕ) (hmn : m = n) (bb : Fin n → Bool)
    (d₀ d₁ d₂ : Bool) : Fin m → Bool := fun t ↦
  if t.1 = s then d₀ else if t.1 = s + 1 then d₁ else if t.1 = s + 2 then d₂ else bb ⟨t.1, by omega⟩

omit [Nonempty ι] in
/-- Validity criterion for patching a decorated walk inside the 3-step window `{s, s+1, s+2}`. -/
lemma patch_isDecoratedWalk {Γ Ξ : List ι} {s : ℕ} (hlen : Ξ.length = Γ.length)
    (hs3 : s + 3 ≤ Γ.length) {w : P.weylGroup} (d : DecoratedWalk P b Γ w)
    (hroot : ∀ t (ht : t < Γ.length), (t < s ∨ s + 3 ≤ t) → Ξ[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    {u₁ u₂ : P.weylGroup} {d₀ d₁ d₂ : Bool}
    (hs0 : u₁ = d.1.1 ⟨s, by omega⟩ ∨ (u₁ = ofIdx P (Ξ[s]'(by omega)) * d.1.1 ⟨s, by omega⟩ ∧
      QBGEdge P b (d.1.1 ⟨s, by omega⟩)
        (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Ξ[s]'(by omega))))))
    (hs1 : u₂ = u₁ ∨ (u₂ = ofIdx P (Ξ[s + 1]'(by omega)) * u₁ ∧
      QBGEdge P b u₁ (posRootAbs P b (P.weylGroupToPerm u₁⁻¹ (Ξ[s + 1]'(by omega))))))
    (hs2 : d.1.1 ⟨s + 3, by omega⟩ = u₂ ∨
      (d.1.1 ⟨s + 3, by omega⟩ = ofIdx P (Ξ[s + 2]'(by omega)) * u₂ ∧
        QBGEdge P b u₂ (posRootAbs P b (P.weylGroupToPerm u₂⁻¹ (Ξ[s + 2]'(by omega))))))
    (hb0 : ¬ (u₁ = d.1.1 ⟨s, by omega⟩ ∧
      negRoot P (P.weylGroupToPerm u₁⁻¹ (Ξ[s]'(by omega))) ∈ b.support) → d₀ = false)
    (hb1 : ¬ (u₂ = u₁ ∧
      negRoot P (P.weylGroupToPerm u₂⁻¹ (Ξ[s + 1]'(by omega))) ∈ b.support) → d₁ = false)
    (hb2 : ¬ (d.1.1 ⟨s + 3, by omega⟩ = u₂ ∧
      negRoot P (P.weylGroupToPerm (d.1.1 ⟨s + 3, by omega⟩)⁻¹ (Ξ[s + 2]'(by omega))) ∈
        b.support) → d₂ = false) :
    IsDecoratedWalk P b Ξ w (patchWs3 P s hlen d.1.1 u₁ u₂) (patchBb3 s hlen d.1.2 d₀ d₁ d₂) := by
  have hd := (isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2
  have hws := (isQuantumWalk_iff P b Γ w d.1.1).mp hd.1
  set vs := patchWs3 P s hlen d.1.1 u₁ u₂; set bc := patchBb3 s hlen d.1.2 d₀ d₁ d₂
  have hvs0 : vs ⟨s, by omega⟩ = d.1.1 ⟨s, by omega⟩ := by
    simp only [vs, patchWs3, show s ≠ s + 1 by omega, show s ≠ s + 2 by omega, ↓reduceIte]
  have hvs1 : vs ⟨s + 1, by omega⟩ = u₁ := by simp only [vs, patchWs3, ↓reduceIte]
  have hvs2 : vs ⟨s + 2, by omega⟩ = u₂ := by
    simp only [vs, patchWs3, show s + 2 ≠ s + 1 by omega, ↓reduceIte]
  have hvs3 : vs ⟨s + 3, by omega⟩ = d.1.1 ⟨s + 3, by omega⟩ := by
    simp only [vs, patchWs3, show s + 3 ≠ s + 1 by omega, show s + 3 ≠ s + 2 by omega, ↓reduceIte]
  have hout_eq : ∀ t : Fin Ξ.length, t.1 ≠ s → t.1 ≠ s + 1 → t.1 ≠ s + 2 →
      vs t.castSucc = d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).castSucc ∧
      vs t.succ = d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).succ ∧
      Ξ[t] = Γ[(⟨t.1, by omega⟩ : Fin Γ.length)] := fun t h0 h1 h2 ↦
    ⟨by simp only [vs, patchWs3, Fin.val_castSucc, h1, h2, ↓reduceIte]; rfl,
     by simp only [vs, patchWs3, Fin.val_succ, show t.1 + 1 ≠ s + 1 by omega,
       show t.1 + 1 ≠ s + 2 by omega, ↓reduceIte]; rfl, hroot t.1 (by omega) (by omega)⟩
  refine (isDecoratedWalk_iff P b Ξ w vs bc).mpr ⟨(isQuantumWalk_iff P b Ξ w vs).mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [vs, patchWs3, Fin.val_zero, show (0 : ℕ) ≠ s + 1 by omega,
      show (0 : ℕ) ≠ s + 2 by omega, ↓reduceIte]; exact hws.1
  · intro t; by_cases ht0 : t.1 = s
    · rw [show t = ⟨s, by omega⟩ from Fin.ext ht0]
      simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs0, hvs1] using hs0
    · by_cases ht1 : t.1 = s + 1
      · rw [show t = ⟨s + 1, by omega⟩ from Fin.ext ht1]
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs1, hvs2] using hs1
      · by_cases ht2 : t.1 = s + 2
        · rw [show t = ⟨s + 2, by omega⟩ from Fin.ext ht2]
          simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs2, hvs3] using hs2
        · obtain ⟨hvc, hvs', hrt⟩ := hout_eq t ht0 ht1 ht2
          simpa only [hvc, hvs', hrt] using hws.2 ⟨t.1, by omega⟩
  · intro t ht; by_cases ht0 : t.1 = s
    · rw [show t = ⟨s, by omega⟩ from Fin.ext ht0] at ht ⊢; simp only [bc, patchBb3, ↓reduceIte]
      exact hb0 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs0, hvs1] using hm))
    · by_cases ht1 : t.1 = s + 1
      · rw [show t = ⟨s + 1, by omega⟩ from Fin.ext ht1] at ht ⊢
        simp only [bc, patchBb3, show s + 1 ≠ s by omega, ↓reduceIte]
        exact hb1 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
          simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs1, hvs2] using hm))
      · by_cases ht2 : t.1 = s + 2
        · rw [show t = ⟨s + 2, by omega⟩ from Fin.ext ht2] at ht ⊢
          simp only [bc, patchBb3, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte]
          exact hb2 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
            simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs2, hvs3] using hm))
        · obtain ⟨hvc, hvs', hrt⟩ := hout_eq t ht0 ht1 ht2
          simp only [bc, patchBb3, ht0, ht1, ht2, ↓reduceIte]
          refine hd.2 ⟨t.1, by omega⟩ fun hmem ↦ ht ((mem_staySimpleSet P b).mpr ?_)
          rw [mem_staySimpleSet] at hmem; simpa only [hvc, hvs', hrt] using hmem

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] in
lemma patchWs3_patchWs3 {m n : ℕ} (s : ℕ) (hs3 : s + 3 ≤ n) (hmn : m = n)
    (ws : Fin (n + 1) → P.weylGroup) (u₁ u₂ v₁ v₂ : P.weylGroup)
    (h1 : v₁ = ws ⟨s + 1, by omega⟩) (h2 : v₂ = ws ⟨s + 2, by omega⟩) :
    patchWs3 P s hmn.symm (patchWs3 P s hmn ws u₁ u₂) v₁ v₂ = ws := by
  funext i; dsimp only [patchWs3]
  split_ifs with h1' h2' <;> [exact h1.trans (congrArg ws (Fin.ext h1'.symm));
    exact h2.trans (congrArg ws (Fin.ext h2'.symm)); rfl]

lemma patchBb3_patchBb3 {m n : ℕ} (s : ℕ) (hs3 : s + 3 ≤ n) (hmn : m = n)
    (bb : Fin n → Bool) (d₀ d₁ d₂ e₀ e₁ e₂ : Bool) (h0 : e₀ = bb ⟨s, by omega⟩)
    (h1 : e₁ = bb ⟨s + 1, by omega⟩) (h2 : e₂ = bb ⟨s + 2, by omega⟩) :
    patchBb3 s hmn.symm (patchBb3 s hmn bb d₀ d₁ d₂) e₀ e₁ e₂ = bb := by
  funext t; dsimp only [patchBb3]
  split_ifs with h0' h1' h2' <;> [exact h0.trans (congrArg bb (Fin.ext h0'.symm));
    exact h1.trans (congrArg bb (Fin.ext h1'.symm));
    exact h2.trans (congrArg bb (Fin.ext h2'.symm)); rfl]

/-- Integer indicator of a proposition. -/
noncomputable def ybInd (p : Prop) : ℤ := @ite _ p (Classical.propDecidable _) 1 0

lemma ybInd_pos {p : Prop} (h : p) : ybInd p = 1 := ite_eq_left h

lemma ybInd_neg {p : Prop} (h : ¬ p) : ybInd p = 0 := ite_eq_right h

omit [Finite ι] [Nonempty ι] [P.IsReduced] in
/-- Local root, coroot, and Weyl-element identities in an $A_2$ window `(α, γ, β)`. -/
lemma a2_local_roots (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w₀ : P.weylGroup) :
    let γ := P.reflectionPerm α β
    let a := P.weylGroupToPerm w₀⁻¹ α; let b' := P.weylGroupToPerm w₀⁻¹ β
    let c := P.weylGroupToPerm w₀⁻¹ γ
    P.pairingIn ℤ a b' = -1 ∧ c = P.reflectionPerm a b' ∧
    P.root c = P.root a + P.root b' ∧ P.coroot c = P.coroot a + P.coroot b' ∧
    P.weylGroupToPerm (ofIdx P α * w₀)⁻¹ γ = b' ∧
    P.weylGroupToPerm (ofIdx P α * w₀)⁻¹ β = c ∧
    P.weylGroupToPerm (ofIdx P γ * w₀)⁻¹ β = negRoot P a ∧
    P.weylGroupToPerm (ofIdx P γ * (ofIdx P α * w₀))⁻¹ β = a ∧
    ofIdx P γ * (ofIdx P α * w₀) = w₀ * ofIdx P a * ofIdx P b' ∧
    ofIdx P β * (ofIdx P γ * w₀) = w₀ * ofIdx P a * ofIdx P b' ∧
    ofIdx P β * (ofIdx P α * w₀) = w₀ * ofIdx P b' * ofIdx P a ∧
    ofIdx P β * (ofIdx P γ * (ofIdx P α * w₀)) = ofIdx P γ * w₀ := by
  dsimp only
  have hab : P.pairingIn ℤ (P.weylGroupToPerm w₀⁻¹ α) (P.weylGroupToPerm w₀⁻¹ β) = -1 := by
    rw [pairingIn_weylGroupToPerm, hαβ]
  have hrc : P.root (P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)) =
      P.root (P.weylGroupToPerm w₀⁻¹ α) + P.root (P.weylGroupToPerm w₀⁻¹ β) :=
    P.root_weylGroupToPerm_eq_add w₀⁻¹
      (TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  have hc : P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β) =
      P.reflectionPerm (P.weylGroupToPerm w₀⁻¹ α) (P.weylGroupToPerm w₀⁻¹ β) :=
    P.root.injective <| by rw [hrc, TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hab]
  have hcor : P.coroot (P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)) =
      P.coroot (P.weylGroupToPerm w₀⁻¹ α) + P.coroot (P.weylGroupToPerm w₀⁻¹ β) := by
    rw [hc, coroot_reflectionPerm_of_pairingIn_neg_one P hab]
  have h1 : P.weylGroupToPerm (ofIdx P α * w₀)⁻¹ (P.reflectionPerm α β) =
      P.weylGroupToPerm w₀⁻¹ β := by
    rw [← mul_ofIdx_inv_weylGroupToPerm, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
      RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_apply, hc,
      RootPairing.reflectionPerm_self]
  have h2 : P.weylGroupToPerm (ofIdx P α * w₀)⁻¹ β =
      P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β) := by
    rw [← mul_ofIdx_inv_weylGroupToPerm, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
      RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_apply, hc]
  have h3 : P.weylGroupToPerm (ofIdx P (P.reflectionPerm α β) * w₀)⁻¹ β =
      negRoot P (P.weylGroupToPerm w₀⁻¹ α) := P.root.injective <| by
    rw [← mul_ofIdx_inv_weylGroupToPerm, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
      RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_apply,
      RootPairing.root_reflectionPerm, root_negRoot, hc,
      TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab,
      reflection_apply_of_pairingIn_neg_one P hcomm ((hcomm _ _).trans hab)]
  have hm1 : ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀) =
      w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ α) * ofIdx P (P.weylGroupToPerm w₀⁻¹ β) := by
    rw [← mul_ofIdx_inv_weylGroupToPerm P w₀ α, ← mul_assoc,
      ← mul_ofIdx_inv_weylGroupToPerm P w₀ (P.reflectionPerm α β), mul_assoc, hc,
      ← TauCeti.ofIdx_mul_ofIdx_eq_left P, ← mul_assoc]
  have h4 : P.weylGroupToPerm (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀))⁻¹ β =
      P.weylGroupToPerm w₀⁻¹ α := by
    rw [hm1, mul_inv_rev, mul_inv_rev, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroup.ofIdx_inv_eq,
      RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab, RootPairing.reflectionPerm_self]
  have hm2 : ofIdx P β * (ofIdx P (P.reflectionPerm α β) * w₀) =
      w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ α) * ofIdx P (P.weylGroupToPerm w₀⁻¹ β) := by
    rw [← mul_ofIdx_inv_weylGroupToPerm P (ofIdx P (P.reflectionPerm α β) * w₀) β, h3,
      ofIdx_negRoot, ← mul_ofIdx_inv_weylGroupToPerm P w₀ (P.reflectionPerm α β), mul_assoc, hc,
      ← TauCeti.ofIdx_mul_ofIdx_eq_left P, ← mul_assoc]
  have hm3 : ofIdx P β * (ofIdx P α * w₀) =
      w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β) * ofIdx P (P.weylGroupToPerm w₀⁻¹ α) := by
    rw [← mul_ofIdx_inv_weylGroupToPerm P (ofIdx P α * w₀) β, h2,
      ← mul_ofIdx_inv_weylGroupToPerm P w₀ α, mul_assoc, hc,
      TauCeti.ofIdx_reflectionPerm_eq_mul_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_assoc w₀, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
  have hm4 : ofIdx P β * (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀)) =
      ofIdx P (P.reflectionPerm α β) * w₀ := by
    rw [← mul_ofIdx_inv_weylGroupToPerm P (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀)) β, h4,
      hm1, ← mul_ofIdx_inv_weylGroupToPerm P w₀ (P.reflectionPerm α β), hc,
      TauCeti.ofIdx_reflectionPerm_eq_mul_mul]; group
  exact ⟨hab, hc, hrc, hcor, h1, h2, h3, h4, hm1, hm2, hm3, hm4⟩

omit [Finite ι] [Nonempty ι] [P.IsReduced] in
private lemma intPairing_a2_lin {a b' : ι} (hab : P.pairingIn ℤ a b' = -1)
    (hba : P.pairingIn ℤ b' a = -1) (x₁ x₂ y₁ y₂ : ℤ) :
    intPairing P (x₁ • P.root a + x₂ • P.root b') (y₁ • P.coroot a + y₂ • P.coroot b') =
      2 * x₁ * y₁ - x₁ * y₂ - x₂ * y₁ + 2 * x₂ * y₂ := by
  have hca := Submodule.subset_span (R := ℤ) (s := Set.range P.coroot) ⟨a, rfl⟩
  have hcb := Submodule.subset_span (R := ℤ) (s := Set.range P.coroot) ⟨b', rfl⟩
  have hxa := zsmul_mem (P.root_mem_weightLattice a) x₁
  have hxb := zsmul_mem (P.root_mem_weightLattice b') x₂
  have hya := zsmul_mem hca y₁; have hyb := zsmul_mem hcb y₂
  simp only [intPairing_add_left P hxa hxb (add_mem hya hyb), intPairing_add_right P hxa hya hyb,
    intPairing_add_right P hxb hya hyb,
    intPairing_zsmul_left P _ (P.root_mem_weightLattice _) hya,
    intPairing_zsmul_left P _ (P.root_mem_weightLattice _) hyb,
    intPairing_zsmul_right P _ (P.root_mem_weightLattice _) hca,
    intPairing_zsmul_right P _ (P.root_mem_weightLattice _) hcb,
    intPairing_root_coroot, P.pairingIn_same, hab, hba]; ring

private def StepCoeffs {lam : M} {L : List ι} (ws : Fin (L.length + 1) → P.weylGroup)
    (bb : Fin L.length → Bool) (a b' : ι) (t : Fin L.length) (col : ℤ)
    (sf qA qB wA wB dg : ℤ) : Prop :=
  stepSignFactor P b L ws bb t = sf ∧ qwtStep P b L ws bb t = qA • P.root a + qB • P.root b' ∧
  qwtCorootStep P b L ws bb t = qA • P.coroot a + qB • P.coroot b' ∧
  wtStep P b lam L ws t = wA • P.root a + wB • P.root b' ∧
  (@ite _ (t ∈ downStepSet P b L ws) (Classical.propDecidable _) (rootSign P b L[t] * col) 0) +
    (@ite _ (t ∈ staySimpleSet P b L ws ∧ bb t = true) (Classical.propDecidable _) col 0) = dg

private lemma stepCoeffs_move {lam : M} (hlam : lam ∈ P.weightLattice) {L : List ι}
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b L w ws)
    (bb : Fin L.length → Bool) (a b' : ι) {r : ι} (t : Fin L.length) (cA cB : ℤ) {col : ℤ}
    {Q : Prop} (ht : t ∈ stepSet P L ws) (hr : P.weylGroupToPerm (ws t.castSucc)⁻¹ L[t] = r)
    (hcol : (AlcovePath.alcoveStepCoLevels P b lam L)[t.1]'(by simp) = col)
    (hrr : P.root r = cA • P.root a + cB • P.root b')
    (hcr : P.coroot r = cA • P.coroot a + cB • P.coroot b') (hq : t ∈ downStepSet P b L ws ↔ Q) :
    let m := ybInd Q * rootSign P b r
    StepCoeffs P b (lam := lam) ws bb a b' t col (-rootSign P b r) (m * cA) (m * cB)
      ((-col) * cA) ((-col) * cB) (-m * col) := by
  classical
  dsimp only
  have hns := Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b L ws) ht
  have hsucc : P.weylGroupToPerm (ws t.succ)⁻¹ L[t] = negRoot P r := by
    rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht, weylGroupToPerm_inv_ofIdx_mul, hr]
  have hq_eq : ybInd (t ∈ downStepSet P b L ws) = ybInd Q := ite_prop_congr hq rfl rfl
  have hqwt : qwtStep P b L ws bb t = (ybInd Q * rootSign P b r) • P.root r ∧
      qwtCorootStep P b L ws bb t = (ybInd Q * rootSign P b r) • P.coroot r := by
    rw [qwtStep_def, qwtCorootStep_def]
    by_cases hd : t ∈ downStepSet P b L ws
    · rw [ite_eq_left hd, ite_eq_left hd, ← hq_eq, ybInd_pos hd, one_mul, hsucc,
        posRootAbs_negRoot, rootSign_smul_root, rootSign_smul_coroot]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right (fun h ↦ hns h.1),
        ite_eq_right (fun h ↦ hns h.1), ← hq_eq, ybInd_neg hd, zero_mul, zero_zsmul, zero_zsmul]
      exact ⟨rfl, rfl⟩
  refine ⟨by rw [stepSignFactor_of_step P b ht, hr], by rw [hqwt.1, hrr]; module,
    by rw [hqwt.2, hcr]; module, ?_, ?_⟩
  · rw [wtStep_eq P b hws hlam, ite_eq_left ht, hcol]; simp only [Fin.getElem_fin] at hr ⊢
    rw [hr, hrr]; module
  · rw [ite_eq_right (c := t ∈ staySimpleSet P b L ws ∧ bb t = true) fun h ↦ hns h.1, add_zero]
    by_cases hd : t ∈ downStepSet P b L ws
    · rw [ite_eq_left hd, ← hq_eq, ybInd_pos hd, one_mul,
        rootSign_of_isQuantumEdge P b ((mem_downStepSet_iff_isQuantumEdge P b hws).mp hd).2, hr]
    · rw [ite_eq_right hd, ← hq_eq, ybInd_neg hd]; ring

private lemma stepCoeffs_stay {lam : M} (hlam : lam ∈ P.weightLattice) {L : List ι}
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b L w ws)
    (bb : Fin L.length → Bool) (a b' : ι) {r : ι} (t : Fin L.length) (cA cB col : ℤ) {D : Prop}
    (ht : t ∉ stepSet P L ws) (hr : P.weylGroupToPerm (ws t.castSucc)⁻¹ L[t] = r)
    (hrr : P.root r = cA • P.root a + cB • P.root b')
    (hcr : P.coroot r = cA • P.coroot a + cB • P.coroot b')
    (hd : (t ∈ staySimpleSet P b L ws ∧ bb t = true) ↔ D) :
    StepCoeffs P b (lam := lam) ws bb a b' t col (1 - 2 * ybInd D) (-ybInd D * cA) (-ybInd D * cB)
      0 0 (ybInd D * col) := by
  classical
  have hnd : t ∉ downStepSet P b L ws := fun h ↦ ht (downStepSet_subset_stepSet P b L ws h)
  have hsame : ws t.succ = ws t.castSucc := by by_contra hne; exact ht ((mem_stepSet P).mpr hne)
  have hqwt : qwtStep P b L ws bb t = (-ybInd D) • P.root r ∧
      qwtCorootStep P b L ws bb t = (-ybInd D) • P.coroot r := by
    rw [qwtStep_def, qwtCorootStep_def, ite_eq_right hnd, ite_eq_right hnd, hsame, hr]
    by_cases hs : t ∈ staySimpleSet P b L ws ∧ bb t = true
    · rw [ite_eq_left hs, ite_eq_left hs, ybInd_pos (hd.mp hs), root_negRoot, coroot_negRoot,
        neg_one_zsmul, neg_one_zsmul]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hs, ite_eq_right hs, ybInd_neg (mt hd.mpr hs), neg_zero, zero_zsmul,
        zero_zsmul]; exact ⟨rfl, rfl⟩
  refine ⟨?_, by rw [hqwt.1, hrr]; module, by rw [hqwt.2, hcr]; module,
    by rw [wtStep_eq P b hws hlam, ite_eq_right ht]; module, ?_⟩
  · rw [stepSignFactor_of_stay P b ht, ite_prop_congr (d₂ := Classical.propDecidable D) hd rfl rfl]
    by_cases hD : D <;>
      [rw [ite_eq_left hD, ybInd_pos hD]; rw [ite_eq_right hD, ybInd_neg hD]] <;> ring
  · rw [ite_eq_right hnd, zero_add, ite_prop_congr (d₂ := Classical.propDecidable D) hd rfl rfl]
    by_cases hD : D <;>
      [rw [ite_eq_left hD, ybInd_pos hD]; rw [ite_eq_right hD, ybInd_neg hD]] <;> ring

private lemma a2_window_combine {lam : M} {L : List ι} {ws : Fin (L.length + 1) → P.weylGroup}
    {bb : Fin L.length → Bool} {s : ℕ} (hs3 : s + 3 ≤ L.length) {a b' : ι}
    (hab : P.pairingIn ℤ a b' = -1) (hba : P.pairingIn ℤ b' a = -1)
    {sf₀ qA₀ qB₀ wA₀ wB₀ dg₀ sf₁ qA₁ qB₁ wA₁ wB₁ dg₁ sf₂ qA₂ qB₂ wA₂ wB₂ dg₂ : ℤ}
    (h0 : StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 0)
      ((AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)) sf₀ qA₀ qB₀ wA₀ wB₀ dg₀)
    (h1 : StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 1)
      ((AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega)) sf₁ qA₁ qB₁ wA₁ wB₁ dg₁)
    (h2 : StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 2)
      ((AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega)) sf₂ qA₂ qB₂ wA₂ wB₂ dg₂) :
    windowSign P b L ws bb hs3 = sf₀ * sf₁ * sf₂ ∧
    windowQwt P b L ws bb hs3 = (qA₀ + qA₁ + qA₂) • P.root a + (qB₀ + qB₁ + qB₂) • P.root b' ∧
    windowQwtCoroot P b L ws bb hs3 =
      (qA₀ + qA₁ + qA₂) • P.coroot a + (qB₀ + qB₁ + qB₂) • P.coroot b' ∧
    windowWt P b lam L ws hs3 = (wA₀ + wA₁ + wA₂) • P.root a + (wB₀ + wB₁ + wB₂) • P.root b' ∧
    windowDeg' P b lam L ws bb hs3 =
      (2 * wA₀ * qA₀ - wA₀ * qB₀ - wB₀ * qA₀ + 2 * wB₀ * qB₀) +
      (2 * wA₁ * (qA₀ + qA₁) - wA₁ * (qB₀ + qB₁) - wB₁ * (qA₀ + qA₁) + 2 * wB₁ * (qB₀ + qB₁)) +
      (2 * wA₂ * (qA₀ + qA₁ + qA₂) - wA₂ * (qB₀ + qB₁ + qB₂) -
        wB₂ * (qA₀ + qA₁ + qA₂) + 2 * wB₂ * (qB₀ + qB₁ + qB₂)) - (dg₀ + dg₁ + dg₂) := by
  refine ⟨by simp only [windowSign, Fin.prod_univ_three]; rw [h0.1, h1.1, h2.1],
    by simp only [windowQwt, Fin.sum_univ_three]; rw [h0.2.1, h1.2.1, h2.2.1]; module,
    by simp only [windowQwtCoroot, Fin.sum_univ_three]; rw [h0.2.2.1, h1.2.2.1, h2.2.2.1]; module,
    by simp only [windowWt, Fin.sum_univ_three]; rw [h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.1]; module,
    ?_⟩
  have hs0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≤ (0 : Fin 3).1),
      qwtCorootStep P b L ws bb (winIdx hs3 j) = qA₀ • P.coroot a + qB₀ • P.coroot b' := by
    rw [show Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≤ (0 : Fin 3).1) = {0} by
      ext x; fin_cases x <;> simp, Finset.sum_singleton]; exact h0.2.2.1
  have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≤ (1 : Fin 3).1),
      qwtCorootStep P b L ws bb (winIdx hs3 j) =
        (qA₀ + qA₁) • P.coroot a + (qB₀ + qB₁) • P.coroot b' := by
    rw [show Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≤ (1 : Fin 3).1) = {0, 1} by
      ext x; fin_cases x <;> simp, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      h0.2.2.1, h1.2.2.1]; module
  have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≤ (2 : Fin 3).1),
      qwtCorootStep P b L ws bb (winIdx hs3 j) =
        (qA₀ + qA₁ + qA₂) • P.coroot a + (qB₀ + qB₁ + qB₂) • P.coroot b' := by
    rw [show Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≤ (2 : Fin 3).1) = Finset.univ by
      ext x; fin_cases x <;> simp, Fin.sum_univ_three, h0.2.2.1, h1.2.2.1, h2.2.2.1]; module
  simp only [windowDeg', Fin.sum_univ_three]
  rw [hs0, hs1, hs2, h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.1,
    intPairing_a2_lin P hab hba, intPairing_a2_lin P hab hba, intPairing_a2_lin P hab hba]
  have hdg0 := h0.2.2.2.2; have hdg1 := h1.2.2.2.2; have hdg2 := h2.2.2.2.2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at hdg0 hdg1 hdg2 ⊢
  rw [← hdg0, ← hdg1, ← hdg2]
  have hsub : ∀ x a0 a1 a2 b0 b1 b2 : ℤ,
      x - (a0 + a1 + a2) - (b0 + b1 + b2) = x - ((a0 + b0) + (a1 + b1) + (a2 + b2)) :=
    fun _ _ _ _ _ _ _ ↦ by ring
  convert hsub _ _ _ _ _ _ _ using 2; simp only [add_assoc]; congr!

private lemma a2_step0_move {lam : M} (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ}
    (hs3 : s + 3 ≤ L.length) {α : ι} (hL0 : L[s]'(by omega) = α) {w : P.weylGroup}
    {ws : Fin (L.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b L w ws)
    (bb : Fin L.length → Bool) (b' : ι)
    (hw1 : ws ⟨s + 1, by omega⟩ = ofIdx P α * ws ⟨s, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩; let a := P.weylGroupToPerm w₀⁻¹ α
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let m := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b a)) * rootSign P b a
    StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 0) p
      (-rootSign P b a) (m * 1) (m * 0) ((-p) * 1) ((-p) * 0) (-m * p) :=
  stepCoeffs_move P b hlam hws bb _ b' (winIdx hs3 0) 1 0
    (Q := IsQuantumEdge P b (ws ⟨s, by omega⟩)
      (posRootAbs P b (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ α)))
    ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr (by simpa [winIdx, hL0] using hw1))
    (by simp only [winIdx, Fin.val_zero, add_zero, Fin.castSucc_mk, Fin.getElem_fin, hL0])
    (by simp [winIdx]) (by module) (by module)
    (by rw [mem_downStepSet_iff_isQuantumEdge P b hws]; simp only [winIdx, Fin.val_zero, add_zero,
          Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL0, hw1, true_and])

private lemma a2_step0_stay {lam : M} (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ}
    (hs3 : s + 3 ≤ L.length) {α : ι} (hL0 : L[s]'(by omega) = α) {w : P.weylGroup}
    {ws : Fin (L.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b L w ws)
    (bb : Fin L.length → Bool) (b' : ι) (hw1 : ws ⟨s + 1, by omega⟩ = ws ⟨s, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩; let a := P.weylGroupToPerm w₀⁻¹ α
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let D := negRoot P a ∈ b.support ∧ bb ⟨s, by omega⟩ = true
    StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 0) p
      (1 - 2 * ybInd D) (-ybInd D * 1) (-ybInd D * 0) 0 0 (ybInd D * p) :=
  stepCoeffs_stay P b hlam hws bb _ b' (r := P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ α)
    (winIdx hs3 0) 1 0 _ (D := negRoot P (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ α) ∈
      b.support ∧ bb ⟨s, by omega⟩ = true)
    (by rw [mem_stepSet, not_not]; simpa [winIdx] using hw1)
    (by simp only [winIdx, Fin.val_zero, add_zero, Fin.castSucc_mk, Fin.getElem_fin, hL0])
    (by module) (by module) (by rw [mem_staySimpleSet]; simp only [winIdx, Fin.val_zero, add_zero,
      Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hw1, hL0, true_and])

private lemma a2_step1_move_after_move {lam : M} (hlam : lam ∈ P.weightLattice) {L : List ι}
    {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β : ι} (hL1 : L[s + 1]'(by omega) = P.reflectionPerm α β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b L w ws)
    (bb : Fin L.length → Bool) (hw1 : ws ⟨s + 1, by omega⟩ = ofIdx P α * ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ofIdx P (P.reflectionPerm α β) * ws ⟨s + 1, by omega⟩)
    (hr1 : P.weylGroupToPerm (ofIdx P α * ws ⟨s, by omega⟩)⁻¹ (P.reflectionPerm α β) =
      P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ β) :
    let w₀ := ws ⟨s, by omega⟩; let a := P.weylGroupToPerm w₀⁻¹ α
    let b' := P.weylGroupToPerm w₀⁻¹ β
    let p₁ := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega)
    let m := ybInd (IsQuantumEdge P b (w₀ * ofIdx P a) (posRootAbs P b b')) * rootSign P b b'
    StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 1) p₁
      (-rootSign P b b') (m * 0) (m * 1) ((-p₁) * 0) ((-p₁) * 1) (-m * p₁) :=
  stepCoeffs_move P b hlam hws bb _ _ (winIdx hs3 1) 0 1
    (Q := IsQuantumEdge P b (ws ⟨s, by omega⟩ * ofIdx P (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ α))
      (posRootAbs P b (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ β)))
    ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr (by simpa [winIdx, hL1] using hw2))
    (by simp only [winIdx, Fin.val_one, Fin.castSucc_mk, Fin.getElem_fin, hL1, hw1]; exact hr1)
    rfl (by module) (by module)
    (by rw [mem_downStepSet_iff_isQuantumEdge P b hws]
        simp only [winIdx, Fin.val_one, Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL1, hw2,
          true_and, hw1]; rw [hr1, ← mul_ofIdx_inv_weylGroupToPerm])

private lemma a2_step1_move_after_stay {lam : M} (hlam : lam ∈ P.weightLattice) {L : List ι}
    {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β : ι} (hL1 : L[s + 1]'(by omega) = P.reflectionPerm α β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b L w ws)
    (bb : Fin L.length → Bool) (hw1 : ws ⟨s + 1, by omega⟩ = ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ofIdx P (P.reflectionPerm α β) * ws ⟨s + 1, by omega⟩)
    (hrc : P.root (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ (P.reflectionPerm α β)) =
      P.root (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ α) +
        P.root (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ β))
    (hcor : P.coroot (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ (P.reflectionPerm α β)) =
      P.coroot (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ α) +
        P.coroot (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ β)) :
    let w₀ := ws ⟨s, by omega⟩; let a := P.weylGroupToPerm w₀⁻¹ α
    let b' := P.weylGroupToPerm w₀⁻¹ β; let c := P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)
    let p₁ := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega)
    let m := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b c)) * rootSign P b c
    StepCoeffs P b (lam := lam) ws bb a b' (winIdx hs3 1) p₁
      (-rootSign P b c) (m * 1) (m * 1) ((-p₁) * 1) ((-p₁) * 1) (-m * p₁) :=
  stepCoeffs_move P b hlam hws bb _ _ (winIdx hs3 1) 1 1
    (Q := IsQuantumEdge P b (ws ⟨s, by omega⟩)
      (posRootAbs P b (P.weylGroupToPerm (ws ⟨s, by omega⟩)⁻¹ (P.reflectionPerm α β))))
    ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr (by simpa [winIdx, hL1] using hw2))
    (by simp only [winIdx, Fin.val_one, Fin.castSucc_mk, Fin.getElem_fin, hL1, hw1])
    rfl (by rw [hrc]; module) (by rw [hcor]; module) (by
      rw [mem_downStepSet_iff_isQuantumEdge P b hws]; simp only [winIdx, Fin.val_one,
        Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL1, hw2, true_and, hw1])

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] in
private lemma a2_step2_root {L : List ι} {s : ℕ} (hs3 : s + 3 ≤ L.length)
    {ws : Fin (L.length + 1) → P.weylGroup} {β : ι} (hL2 : L[s + 2]'(by omega) = β)
    {u : P.weylGroup} (hu : ws ⟨s + 2, by omega⟩ = u) {r : ι}
    (hr : P.weylGroupToPerm u⁻¹ β = r) :
    P.weylGroupToPerm (ws (winIdx hs3 2).castSucc)⁻¹ L[winIdx hs3 2] = r := by
  simp only [winIdx, Fin.val_two, Fin.castSucc_mk, Fin.getElem_fin, hL2, hu]; exact hr

/-- Window invariant evaluation for Case 5a (`w₁ = s_α w₀`, `w₂ = s_γ w₁`, `w₃ = w₂`). -/
lemma a2_eval_win5a (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL0 : L[s]'(by omega) = α) (hL1 : L[s + 1]'(by omega) = γ) (hL2 : L[s + 2]'(by omega) = β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} {bb : Fin L.length → Bool}
    (hws : IsQuantumWalk P b L w ws)
    (hcolM : (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega) +
      (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega))
    (hw1 : ws ⟨s + 1, by omega⟩ = ofIdx P α * ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ofIdx P γ * ws ⟨s + 1, by omega⟩)
    (hw3 : ws ⟨s + 3, by omega⟩ = ws ⟨s + 2, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩; let a := P.weylGroupToPerm w₀⁻¹ α
    let b' := P.weylGroupToPerm w₀⁻¹ β
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let q := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega)
    let d₂ := ybInd (negRoot P a ∈ b.support ∧ bb ⟨s + 2, by omega⟩ = true)
    let A := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b a)) * rootSign P b a - d₂
    let B := ybInd (IsQuantumEdge P b (w₀ * ofIdx P a) (posRootAbs P b b')) * rootSign P b b'
    windowSign P b L ws bb hs3 = rootSign P b a * rootSign P b b' * (1 - 2 * d₂) ∧
    windowQwt P b L ws bb hs3 = A • P.root a + B • P.root b' ∧
    windowQwtCoroot P b L ws bb hs3 = A • P.coroot a + B • P.coroot b' ∧
    windowWt P b lam L ws hs3 = (-p) • P.root a + (-(p + q)) • P.root b' ∧
    windowDeg' P b lam L ws bb hs3 = A * q - B * (p + q) := by
  subst hγ; dsimp only
  set w₀ := ws ⟨s, by omega⟩; set a := P.weylGroupToPerm w₀⁻¹ α; set b' := P.weylGroupToPerm w₀⁻¹ β
  obtain ⟨hab, _, _, _, hr1, _, _, hr2, _, _, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  obtain ⟨hs, hq, hqc, hw, hd⟩ := a2_window_combine P b hs3 hab ((hcomm b' a).trans hab)
    (a2_step0_move P b hlam hs3 hL0 hws bb b' hw1)
    (a2_step1_move_after_move P b hlam hs3 hL1 hws bb hw1 hw2 hr1)
    (stepCoeffs_stay P b hlam hws bb a b' (winIdx hs3 2) 1 0 _
      (D := negRoot P a ∈ b.support ∧ bb ⟨s + 2, by omega⟩ = true)
      (by rw [mem_stepSet, not_not]; simpa [winIdx] using hw3)
      (a2_step2_root P hs3 hL2 (hw2.trans (congrArg _ hw1)) hr2) (by module) (by module)
      (by rw [mem_staySimpleSet]; simp only [winIdx, Fin.val_two, Fin.castSucc_mk, Fin.succ_mk,
            Fin.getElem_fin, hw3, true_and, hL2, hw2, hw1, hr2]; rfl))
  exact ⟨by rw [hs]; ring, by rw [hq]; module, by rw [hqc]; module,
    by rw [hw, hcolM]; module, by rw [hd, hcolM]; ring⟩

/-- Window invariant evaluation for Case 5b (`w₁ = w₀`, `w₂ = s_γ w₁`, `w₃ = s_β w₂`). -/
lemma a2_eval_win5b (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL0 : L[s]'(by omega) = α) (hL1 : L[s + 1]'(by omega) = γ) (hL2 : L[s + 2]'(by omega) = β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} {bb : Fin L.length → Bool}
    (hws : IsQuantumWalk P b L w ws)
    (hcolM : (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega) +
      (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega))
    (hw1 : ws ⟨s + 1, by omega⟩ = ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ofIdx P γ * ws ⟨s + 1, by omega⟩)
    (hw3 : ws ⟨s + 3, by omega⟩ = ofIdx P β * ws ⟨s + 2, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩; let a := P.weylGroupToPerm w₀⁻¹ α
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let b' := P.weylGroupToPerm w₀⁻¹ β; let c := P.weylGroupToPerm w₀⁻¹ γ
    let q := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega)
    let d₀ := ybInd (negRoot P a ∈ b.support ∧ bb ⟨s, by omega⟩ = true)
    let q₁ := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b c))
    let q₂ := ybInd (IsQuantumEdge P b (w₀ * ofIdx P c) (posRootAbs P b a))
    let A := q₁ * rootSign P b c + q₂ * rootSign P b a - d₀; let B := q₁ * rootSign P b c
    windowSign P b L ws bb hs3 = -(rootSign P b c * rootSign P b a) * (1 - 2 * d₀) ∧
    windowQwt P b L ws bb hs3 = A • P.root a + B • P.root b' ∧
    windowQwtCoroot P b L ws bb hs3 = A • P.coroot a + B • P.coroot b' ∧
    windowWt P b lam L ws hs3 = (-p) • P.root a + (-(p + q)) • P.root b' ∧
    windowDeg' P b lam L ws bb hs3 = A * q - B * (p + q) := by
  subst hγ; dsimp only
  set w₀ := ws ⟨s, by omega⟩; set a := P.weylGroupToPerm w₀⁻¹ α; set b' := P.weylGroupToPerm w₀⁻¹ β
  set c := P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)
  obtain ⟨hab, _, hrc, hcor, _, _, hr2, _, _, _, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  obtain ⟨hs, hq, hqc, hw, hd⟩ := a2_window_combine P b hs3 hab ((hcomm b' a).trans hab)
    (a2_step0_stay P b hlam hs3 hL0 hws bb b' hw1)
    (a2_step1_move_after_stay P b hlam hs3 hL1 hws bb hw1 hw2 hrc hcor)
    (stepCoeffs_move P b hlam hws bb a b' (winIdx hs3 2) (-1) 0
      (Q := IsQuantumEdge P b (w₀ * ofIdx P c) (posRootAbs P b a))
      ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr (by simpa [winIdx, hL2] using hw3))
      (a2_step2_root P hs3 hL2 (hw2.trans (congrArg _ hw1)) hr2)
      rfl (by rw [root_negRoot]; module) (by rw [coroot_negRoot]; module)
      (by rw [mem_downStepSet_iff_isQuantumEdge P b hws]
          simp only [winIdx, Fin.val_two, Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL2, hw3,
            true_and, hw2, hw1]; rw [hr2, posRootAbs_negRoot, ← mul_ofIdx_inv_weylGroupToPerm]))
  rw [rootSign_negRoot] at hs hq hqc hd
  exact ⟨by rw [hs]; ring, by rw [hq]; module, by rw [hqc]; module,
    by rw [hw, hcolM]; module, by rw [hd, hcolM]; ring⟩

/-- Window invariant evaluation for Case 5c (`w₁ = s_α w₀`, `w₂ = w₁`, `w₃ = s_β w₂`). -/
lemma a2_eval_win5c (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL0 : L[s]'(by omega) = α) (hL1 : L[s + 1]'(by omega) = γ) (hL2 : L[s + 2]'(by omega) = β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} {bb : Fin L.length → Bool}
    (hws : IsQuantumWalk P b L w ws)
    (hcolM : (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega) +
      (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega))
    (hw1 : ws ⟨s + 1, by omega⟩ = ofIdx P α * ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ws ⟨s + 1, by omega⟩)
    (hw3 : ws ⟨s + 3, by omega⟩ = ofIdx P β * ws ⟨s + 2, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩; let b' := P.weylGroupToPerm w₀⁻¹ β
    let a := P.weylGroupToPerm w₀⁻¹ α; let c := P.weylGroupToPerm w₀⁻¹ γ
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let q := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega)
    let q₀ := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b a))
    let d₁ := ybInd (negRoot P b' ∈ b.support ∧ bb ⟨s + 1, by omega⟩ = true)
    let q₂ := ybInd (IsQuantumEdge P b (w₀ * ofIdx P a) (posRootAbs P b c))
    let A := q₀ * rootSign P b a + q₂ * rootSign P b c; let B := q₂ * rootSign P b c - d₁
    windowSign P b L ws bb hs3 = rootSign P b a * rootSign P b c * (1 - 2 * d₁) ∧
    windowQwt P b L ws bb hs3 = A • P.root a + B • P.root b' ∧
    windowQwtCoroot P b L ws bb hs3 = A • P.coroot a + B • P.coroot b' ∧
    windowWt P b lam L ws hs3 = (-(p + q)) • P.root a + (-q) • P.root b' ∧
    windowDeg' P b lam L ws bb hs3 = B * p - A * (p + q) := by
  subst hγ; dsimp only
  set w₀ := ws ⟨s, by omega⟩; set a := P.weylGroupToPerm w₀⁻¹ α; set b' := P.weylGroupToPerm w₀⁻¹ β
  set c := P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)
  obtain ⟨hab, _, hrc, hcor, hr1, hr2, _, _, _, _, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  obtain ⟨hs, hq, hqc, hw, hd⟩ := a2_window_combine P b hs3 hab ((hcomm b' a).trans hab)
    (a2_step0_move P b hlam hs3 hL0 hws bb b' hw1)
    (stepCoeffs_stay P b hlam hws bb a b' (winIdx hs3 1) 0 1 _
      (D := negRoot P b' ∈ b.support ∧ bb ⟨s + 1, by omega⟩ = true)
      (by rw [mem_stepSet, not_not]; simpa [winIdx] using hw2)
      (by simp only [winIdx, Fin.val_one, Fin.castSucc_mk, Fin.getElem_fin, hL1, hw1]; exact hr1)
      (by module) (by module) (by
        rw [mem_staySimpleSet]; simp only [winIdx, Fin.val_one, Fin.castSucc_mk, Fin.succ_mk,
          Fin.getElem_fin, hw2, true_and, hL1, hw1, hr1]; rfl))
    (stepCoeffs_move P b hlam hws bb a b' (winIdx hs3 2) 1 1
      (Q := IsQuantumEdge P b (w₀ * ofIdx P a) (posRootAbs P b c))
      ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr (by simpa [winIdx, hL2] using hw3))
      (a2_step2_root P hs3 hL2 (hw2.trans hw1) hr2)
      rfl (by rw [hrc]; module) (by rw [hcor]; module)
      (by rw [mem_downStepSet_iff_isQuantumEdge P b hws]
          simp only [winIdx, Fin.val_two, Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL2, hw3,
            true_and, hw2, hw1]; rw [hr2, ← mul_ofIdx_inv_weylGroupToPerm]))
  exact ⟨by rw [hs]; ring, by rw [hq]; module, by rw [hqc]; module,
    by rw [hw]; module, by rw [hd, hcolM]; ring⟩

/-- Window invariant evaluation for Case 4 (`w₁ = w₀`, `w₂ = s_γ w₁`, `w₃ = w₂`). -/
lemma a2_eval_win4 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL0 : L[s]'(by omega) = α) (hL1 : L[s + 1]'(by omega) = γ) (hL2 : L[s + 2]'(by omega) = β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} {bb : Fin L.length → Bool}
    (hws : IsQuantumWalk P b L w ws)
    (hcolM : (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega) +
      (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega))
    (hw1 : ws ⟨s + 1, by omega⟩ = ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ofIdx P γ * ws ⟨s + 1, by omega⟩)
    (hw3 : ws ⟨s + 3, by omega⟩ = ws ⟨s + 2, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩; let c := P.weylGroupToPerm w₀⁻¹ γ
    let a := P.weylGroupToPerm w₀⁻¹ α; let b' := P.weylGroupToPerm w₀⁻¹ β
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let q := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega)
    let d₀ := ybInd (negRoot P a ∈ b.support ∧ bb ⟨s, by omega⟩ = true)
    let q₁ := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b c))
    let d₂ := ybInd (a ∈ b.support ∧ bb ⟨s + 2, by omega⟩ = true)
    let A := q₁ * rootSign P b c + d₂ - d₀; let B := q₁ * rootSign P b c
    windowSign P b L ws bb hs3 = -rootSign P b c * (1 - 2 * d₀) * (1 - 2 * d₂) ∧
    windowQwt P b L ws bb hs3 = A • P.root a + B • P.root b' ∧
    windowQwtCoroot P b L ws bb hs3 = A • P.coroot a + B • P.coroot b' ∧
    windowWt P b lam L ws hs3 = (-(p + q)) • P.root a + (-(p + q)) • P.root b' ∧
    windowDeg' P b lam L ws bb hs3 = -A * q - B * p := by
  subst hγ; dsimp only
  set w₀ := ws ⟨s, by omega⟩; set a := P.weylGroupToPerm w₀⁻¹ α; set b' := P.weylGroupToPerm w₀⁻¹ β
  obtain ⟨hab, _, hrc, hcor, _, _, hr2, _, _, _, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  obtain ⟨hs, hq, hqc, hw, hd⟩ := a2_window_combine P b hs3 hab ((hcomm b' a).trans hab)
    (a2_step0_stay P b hlam hs3 hL0 hws bb b' hw1)
    (a2_step1_move_after_stay P b hlam hs3 hL1 hws bb hw1 hw2 hrc hcor)
    (stepCoeffs_stay P b hlam hws bb a b' (winIdx hs3 2) (-1) 0 _
      (D := a ∈ b.support ∧ bb ⟨s + 2, by omega⟩ = true)
      (by rw [mem_stepSet, not_not]; simpa [winIdx] using hw3)
      (a2_step2_root P hs3 hL2 (hw2.trans (congrArg _ hw1)) hr2)
      (by rw [root_negRoot]; module) (by rw [coroot_negRoot]; module)
      (by rw [mem_staySimpleSet]; simp only [winIdx, Fin.val_two, Fin.castSucc_mk, Fin.succ_mk,
            Fin.getElem_fin, hw3, true_and, hL2, hw2, hw1, hr2, negRoot_negRoot]; rfl))
  exact ⟨by rw [hs]; ring, by rw [hq]; module, by rw [hqc]; module,
    by rw [hw, hcolM]; module, by rw [hd, hcolM]; ring⟩

/-- Window invariant evaluation for Case 6 (`w₁ = s_α w₀`, `w₂ = s_γ w₁`, `w₃ = s_β w₂`). -/
lemma a2_eval_win6 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {L : List ι} {s : ℕ} (hs3 : s + 3 ≤ L.length) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL0 : L[s]'(by omega) = α) (hL1 : L[s + 1]'(by omega) = γ) (hL2 : L[s + 2]'(by omega) = β)
    {w : P.weylGroup} {ws : Fin (L.length + 1) → P.weylGroup} {bb : Fin L.length → Bool}
    (hws : IsQuantumWalk P b L w ws)
    (hcolM : (AlcovePath.alcoveStepCoLevels P b lam L)[s + 1]'(by simp; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega) +
      (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega))
    (hw1 : ws ⟨s + 1, by omega⟩ = ofIdx P α * ws ⟨s, by omega⟩)
    (hw2 : ws ⟨s + 2, by omega⟩ = ofIdx P γ * ws ⟨s + 1, by omega⟩)
    (hw3 : ws ⟨s + 3, by omega⟩ = ofIdx P β * ws ⟨s + 2, by omega⟩) :
    let w₀ := ws ⟨s, by omega⟩
    let a := P.weylGroupToPerm w₀⁻¹ α; let b' := P.weylGroupToPerm w₀⁻¹ β
    let p := (AlcovePath.alcoveStepCoLevels P b lam L)[s]'(by simp; omega)
    let q := (AlcovePath.alcoveStepCoLevels P b lam L)[s + 2]'(by simp; omega)
    let q₀ := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b a))
    let q₁ := ybInd (IsQuantumEdge P b (w₀ * ofIdx P a) (posRootAbs P b b'))
    let q₂ := ybInd (IsQuantumEdge P b (w₀ * ofIdx P a * ofIdx P b') (posRootAbs P b a))
    let A := (q₀ + q₂) * rootSign P b a; let B := q₁ * rootSign P b b'
    windowSign P b L ws bb hs3 = -rootSign P b b' ∧
    windowQwt P b L ws bb hs3 = A • P.root a + B • P.root b' ∧
    windowQwtCoroot P b L ws bb hs3 = A • P.coroot a + B • P.coroot b' ∧
    windowWt P b lam L ws hs3 = (-(p + q)) • P.root a + (-(p + q)) • P.root b' ∧
    windowDeg' P b lam L ws bb hs3 = -A * q - B * p := by
  subst hγ; dsimp only
  set w₀ := ws ⟨s, by omega⟩; set a := P.weylGroupToPerm w₀⁻¹ α; set b' := P.weylGroupToPerm w₀⁻¹ β
  obtain ⟨hab, _, _, _, hr1, _, _, hr2, hm1, _, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  obtain ⟨hs, hq, hqc, hw, hd⟩ := a2_window_combine P b hs3 hab ((hcomm b' a).trans hab)
    (a2_step0_move P b hlam hs3 hL0 hws bb b' hw1)
    (a2_step1_move_after_move P b hlam hs3 hL1 hws bb hw1 hw2 hr1)
    (stepCoeffs_move P b hlam hws bb a b' (winIdx hs3 2) 1 0
      (Q := IsQuantumEdge P b (w₀ * ofIdx P a * ofIdx P b') (posRootAbs P b a))
      ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr (by simpa [winIdx, hL2] using hw3))
      (a2_step2_root P hs3 hL2 (hw2.trans (congrArg _ hw1)) hr2)
      rfl (by module) (by module)
      (by rw [mem_downStepSet_iff_isQuantumEdge P b hws]
          simp only [winIdx, Fin.val_two, Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL2, hw3,
            true_and, hw2, hw1]; rw [hr2, hm1]))
  have hsq : rootSign P b a * rootSign P b a = 1 := rootSign_mul_self P b a
  exact ⟨by rw [hs]; linear_combination -rootSign P b b' * hsq, by rw [hq]; module,
    by rw [hqc]; module, by rw [hw, hcolM]; module, by rw [hd, hcolM]; ring⟩

end A2WindowEval

end RootPairing.SemiInfiniteFlag
