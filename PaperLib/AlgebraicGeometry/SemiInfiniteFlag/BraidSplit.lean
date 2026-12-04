module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidSplitAux

/-!
# Type $A_2$ Yang–Baxter Invariance: Two-Step Window Case (Case 5)

Proves the type $A_2$ two-step window (Case 5) Yang–Baxter identity
: for a simply-laced crystallographic
reduced root pairing `P`, the sum of `walkTerm` over Case 5 decorated walks along
`pre ++ [α, s_α(β), β] ++ suf` equals the sum over Case 5 decorated walks along
`pre ++ [β, s_α(β), α] ++ suf`, via a sign-preserving bijection on `S₁ ≃ S₂` and fixed-point-free
sign-reversing involutions on `S₁ᶜ` and `S₂ᶜ`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.IsYBCase5`
* `RootPairing.SemiInfiniteFlag.ybCase5_exists_bij_and_involutions`
* `RootPairing.SemiInfiniteFlag.sum_walkTerm_ybCase5_eq`
-/

public section

namespace RootPairing.SemiInfiniteFlag

open RootPairing.weylGroup (ofIdx)
open TauCeti (posRootAbs isPos_posRootAbs ofIdx_posRootAbs posRootAbs_of_isPos posRootAbs_of_isNeg
  posRootAbs_reflectionPerm_self IsBruhatEdge IsQuantumEdge QBGEdge isBruhatEdge_iff
  isQuantumEdge_iff qbgEdge_iff not_isQuantumEdge_of_isBruhatEdge)

/-! ### Type-$A_2$ Case 5 two-step window bijection and cancellation -/

section Case5

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Two-step local window predicate (`IsYBCase5`): a walk `ws` makes exactly two moves in the
3-step window `{s, s + 1, s + 2}` (`#{t ∈ {s+1, s+2, s+3} | w_{t-1} ≠ w_t} = 2`). -/
def IsYBCase5 {n : ℕ} (s : ℕ) (hs : s + 3 ≤ n) (ws : Fin (n + 1) → P.weylGroup) : Prop :=
  let w₀ := ws ⟨s, by omega⟩; let w₁ := ws ⟨s + 1, by omega⟩
  let w₂ := ws ⟨s + 2, by omega⟩; let w₃ := ws ⟨s + 3, by omega⟩
  (w₁ ≠ w₀ ∧ w₂ ≠ w₁ ∧ w₃ = w₂) ∨
  (w₁ = w₀ ∧ w₂ ≠ w₁ ∧ w₃ ≠ w₂) ∨
  (w₁ ≠ w₀ ∧ w₂ = w₁ ∧ w₃ ≠ w₂)

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] in
lemma isYBCase5_def {n : ℕ} (s : ℕ) (hs : s + 3 ≤ n) (ws : Fin (n + 1) → P.weylGroup) :
    IsYBCase5 P s hs ws =
      let w₀ := ws ⟨s, by omega⟩; let w₁ := ws ⟨s + 1, by omega⟩
      let w₂ := ws ⟨s + 2, by omega⟩; let w₃ := ws ⟨s + 3, by omega⟩
      ((w₁ ≠ w₀ ∧ w₂ ≠ w₁ ∧ w₃ = w₂) ∨
       (w₁ = w₀ ∧ w₂ ≠ w₁ ∧ w₃ ≠ w₂) ∨
       (w₁ ≠ w₀ ∧ w₂ = w₁ ∧ w₃ ≠ w₂)) := (rfl)

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] in
@[simp, grind =] theorem isYBCase5_iff {n : ℕ} (s : ℕ) (hs : s + 3 ≤ n)
    (ws : Fin (n + 1) → P.weylGroup) :
    IsYBCase5 P s hs ws ↔
      (ws ⟨s + 1, by omega⟩ ≠ ws ⟨s, by omega⟩ ∧
        ws ⟨s + 2, by omega⟩ ≠ ws ⟨s + 1, by omega⟩ ∧
        ws ⟨s + 3, by omega⟩ = ws ⟨s + 2, by omega⟩) ∨
      (ws ⟨s + 1, by omega⟩ = ws ⟨s, by omega⟩ ∧
        ws ⟨s + 2, by omega⟩ ≠ ws ⟨s + 1, by omega⟩ ∧
        ws ⟨s + 3, by omega⟩ ≠ ws ⟨s + 2, by omega⟩) ∨
      (ws ⟨s + 1, by omega⟩ ≠ ws ⟨s, by omega⟩ ∧
        ws ⟨s + 2, by omega⟩ = ws ⟨s + 1, by omega⟩ ∧
        ws ⟨s + 3, by omega⟩ ≠ ws ⟨s + 2, by omega⟩) := Iff.rfl

omit [Nonempty ι] in
private lemma a2_twoStep_triple (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {a b' : ι} (hab : P.pairingIn ℤ a b' = -1) (w₀ : P.weylGroup) :
    let c := P.reflectionPerm a b'
    let P5a := QBGEdge P b w₀ (posRootAbs P b a) ∧
      QBGEdge P b (w₀ * ofIdx P a) (posRootAbs P b b')
    let P5b := QBGEdge P b w₀ (posRootAbs P b c) ∧
      QBGEdge P b (w₀ * ofIdx P c) (posRootAbs P b a)
    let P5c := QBGEdge P b w₀ (posRootAbs P b b') ∧
      QBGEdge P b (w₀ * ofIdx P b') (posRootAbs P b c)
    let Aa := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b a)) * rootSign P b a
    let Ba := ybInd (IsQuantumEdge P b (w₀ * ofIdx P a) (posRootAbs P b b')) * rootSign P b b'
    let Ab := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b c)) * rootSign P b c +
      ybInd (IsQuantumEdge P b (w₀ * ofIdx P c) (posRootAbs P b a)) * rootSign P b a
    let Bb := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b c)) * rootSign P b c
    let Ac := ybInd (IsQuantumEdge P b (w₀ * ofIdx P b') (posRootAbs P b c)) * rootSign P b c
    let Bc := ybInd (IsQuantumEdge P b w₀ (posRootAbs P b b')) * rootSign P b b' +
      ybInd (IsQuantumEdge P b (w₀ * ofIdx P b') (posRootAbs P b c)) * rootSign P b c
    ¬ (P5a ∧ P5b ∧ P5c) ∧
    (P5a → P5b ∨ P5c) ∧ (P5b → P5a ∨ P5c) ∧ (P5c → P5a ∨ P5b) ∧
    (P5a ∧ P5b → Aa = Ab ∧ Ba = Bb ∧ -(rootSign P b c * rootSign P b a) =
      -(rootSign P b a * rootSign P b b')) ∧
    (P5a ∧ P5c → Aa = Ac ∧ Ba = Bc ∧ rootSign P b b' * rootSign P b c =
      rootSign P b a * rootSign P b b') ∧
    (P5b ∧ P5c → Ab = Ac ∧ Bb = Bc ∧ rootSign P b b' * rootSign P b c =
      -(rootSign P b c * rootSign P b a)) := by
  dsimp only
  set c := P.reflectionPerm a b'
  have hba : P.pairingIn ℤ b' a = -1 := (hcomm b' a).trans hab
  have hca : P.pairingIn ℤ c a = 1 := by
    rw [hcomm c a, P.pairingIn_reflectionPerm, P.pairingIn_reflectionPerm_self_left, hab]; ring
  have hcb : P.pairingIn ℤ c b' = 1 := by
    rw [hcomm c b']
    change P.pairingIn ℤ b' (P.reflectionPerm a b') = 1
    rw [TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hab,
      P.pairingIn_reflectionPerm, P.pairingIn_reflectionPerm_self_left, hba]; ring
  have hrc : P.root c = P.root a + P.root b' :=
    TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hab
  have hnb : ∀ (u : P.weylGroup) (r : ι), IsBruhatEdge P b u (posRootAbs P b r) →
      ybInd (IsQuantumEdge P b u (posRootAbs P b r)) = 0 := fun u r h ↦
    ybInd_neg (not_isQuantumEdge_of_isBruhatEdge P b h)
  have hprof : ∀ {x y z : ι}, P.pairingIn ℤ (posRootAbs P b x) (posRootAbs P b y) = -1 →
      P.reflectionPerm (posRootAbs P b x) (posRootAbs P b y) = posRootAbs P b z →
      ((QBGEdge P b w₀ (posRootAbs P b x) ∧ QBGEdge P b (w₀ * ofIdx P x) (posRootAbs P b y)) ↔
        (QBGEdge P b w₀ (posRootAbs P b y) ∧ QBGEdge P b (w₀ * ofIdx P y) (posRootAbs P b z)) ∨
        (QBGEdge P b w₀ (posRootAbs P b z) ∧ QBGEdge P b (w₀ * ofIdx P z) (posRootAbs P b x))) ∧
      ¬ ((QBGEdge P b w₀ (posRootAbs P b y) ∧ QBGEdge P b (w₀ * ofIdx P y) (posRootAbs P b z)) ∧
        (QBGEdge P b w₀ (posRootAbs P b z) ∧ QBGEdge P b (w₀ * ofIdx P z) (posRootAbs P b x))) ∧
      (QBGEdge P b w₀ (posRootAbs P b y) ∧ QBGEdge P b (w₀ * ofIdx P y) (posRootAbs P b z) →
        ybInd (IsQuantumEdge P b w₀ (posRootAbs P b x)) =
          ybInd (IsQuantumEdge P b (w₀ * ofIdx P y) (posRootAbs P b z)) ∧
        ybInd (IsQuantumEdge P b (w₀ * ofIdx P x) (posRootAbs P b y)) =
          ybInd (IsQuantumEdge P b w₀ (posRootAbs P b y)) +
            ybInd (IsQuantumEdge P b (w₀ * ofIdx P y) (posRootAbs P b z))) ∧
      (QBGEdge P b w₀ (posRootAbs P b z) ∧ QBGEdge P b (w₀ * ofIdx P z) (posRootAbs P b x) →
        ybInd (IsQuantumEdge P b w₀ (posRootAbs P b x)) =
          ybInd (IsQuantumEdge P b w₀ (posRootAbs P b z)) +
            ybInd (IsQuantumEdge P b (w₀ * ofIdx P z) (posRootAbs P b x)) ∧
        ybInd (IsQuantumEdge P b (w₀ * ofIdx P x) (posRootAbs P b y)) =
          ybInd (IsQuantumEdge P b w₀ (posRootAbs P b z))) := by
    intro x y z hxy hxyz
    have hiff := TauCeti.qbg_twoStep_iff P b hcomm hxy (isPos_posRootAbs P b x)
      (isPos_posRootAbs P b y) w₀
    have hnot := TauCeti.not_qbg_twoStep_mid_and_sum P b hcomm hxy (isPos_posRootAbs P b x)
      (isPos_posRootAbs P b y) w₀
    rw [hxyz, ofIdx_posRootAbs, ofIdx_posRootAbs] at hnot
    rw [hxyz, ofIdx_posRootAbs, ofIdx_posRootAbs, ofIdx_posRootAbs] at hiff
    refine ⟨hiff, hnot, fun hm ↦ ?_, fun hs ↦ ?_⟩
    · have hmc := TauCeti.qbg_twoStep_mid_cases P b hcomm hxy (isPos_posRootAbs P b x)
        (isPos_posRootAbs P b y) (by simpa only [hxyz, ofIdx_posRootAbs] using hm)
      rw [hxyz, ofIdx_posRootAbs, ofIdx_posRootAbs] at hmc
      rcases hmc with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · rw [hnb _ _ h3, hnb _ _ h4, hnb _ _ h1, hnb _ _ h2]; norm_num
      · rw [ybInd_pos h3, hnb _ _ h4, hnb _ _ h1, ybInd_pos h2]; norm_num
      · rw [hnb _ _ h3, ybInd_pos h4, ybInd_pos h1, ybInd_pos h2]; norm_num
    · have hsc := TauCeti.qbg_twoStep_sum_cases P b hcomm hxy (isPos_posRootAbs P b x)
        (isPos_posRootAbs P b y) (by simpa only [hxyz, ofIdx_posRootAbs] using hs)
      rw [hxyz, ofIdx_posRootAbs, ofIdx_posRootAbs] at hsc
      rcases hsc with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · rw [hnb _ _ h3, hnb _ _ h4, hnb _ _ h1, hnb _ _ h2]; norm_num
      · rw [hnb _ _ h3, ybInd_pos h4, ybInd_pos h1, hnb _ _ h2]; norm_num
      · rw [ybInd_pos h3, hnb _ _ h4, ybInd_pos h1, ybInd_pos h2]; norm_num
  by_cases hsab : b.IsPos a ↔ b.IsPos b'
  · have hsac : b.IsPos a ↔ b.IsPos c := by
      by_cases hpa : b.IsPos a
      · exact iff_of_true hpa (hpa.add (hsab.mp hpa) hrc)
      · have hnb' : ¬ b.IsPos b' := mt hsab.mpr hpa
        refine iff_of_false hpa fun hpc ↦ ?_
        have ha' : b.IsPos (negRoot P a) := (isPos_negRoot_iff P b a).mpr hpa
        have hb' : b.IsPos (negRoot P b') := (isPos_negRoot_iff P b b').mpr hnb'
        have hnc : b.IsPos (negRoot P c) := ha'.add hb' (by
          rw [root_negRoot, root_negRoot, root_negRoot, hrc]; abel)
        exact (isPos_negRoot_iff P b c).mp hnc hpc
    have heb : rootSign P b b' = rootSign P b a := by
      by_cases h : b.IsPos a <;> simp [h, hsab.mp, mt hsab.mpr]
    have hec : rootSign P b c = rootSign P b a := by
      by_cases h : b.IsPos a <;> simp [h, hsac.mp, mt hsac.mpr]
    have hpair : P.pairingIn ℤ (posRootAbs P b a) (posRootAbs P b b') = -1 := by
      by_cases h : b.IsPos a
      · rw [posRootAbs_of_isPos P b h, posRootAbs_of_isPos P b (hsab.mp h), hab]
      · rw [posRootAbs_of_isNeg P b h, posRootAbs_of_isNeg P b (mt hsab.mpr h),
          P.pairingIn_reflectionPerm_self_left, P.pairingIn_reflectionPerm_self_right, neg_neg, hab]
    have hsum : P.reflectionPerm (posRootAbs P b a) (posRootAbs P b b') = posRootAbs P b c :=
      P.root.injective <| by
        rw [TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hpair]
        by_cases h : b.IsPos a
        · rw [posRootAbs_of_isPos P b h, posRootAbs_of_isPos P b (hsab.mp h),
            posRootAbs_of_isPos P b (hsac.mp h), hrc]
        · rw [posRootAbs_of_isNeg P b h, posRootAbs_of_isNeg P b (mt hsab.mpr h),
            posRootAbs_of_isNeg P b (mt hsac.mpr h), root_negRoot, root_negRoot, root_negRoot, hrc]
          abel
    obtain ⟨hiff, hnot, hmid, hsum'⟩ := hprof hpair hsum
    refine ⟨fun ⟨_, h5b, h5c⟩ ↦ hnot ⟨h5c, h5b⟩, fun h5a ↦ (hiff.mp h5a).symm,
      fun h5b ↦ Or.inl (hiff.mpr (Or.inr h5b)), fun h5c ↦ Or.inl (hiff.mpr (Or.inl h5c)),
      fun ⟨_, h5b⟩ ↦ ?_, fun ⟨_, h5c⟩ ↦ ?_, fun ⟨h5b, h5c⟩ ↦ absurd ⟨h5c, h5b⟩ hnot⟩
    · obtain ⟨e1, e2⟩ := hsum' h5b; rw [heb, hec, e1, e2]; exact ⟨by ring, by ring, by ring⟩
    · obtain ⟨e1, e2⟩ := hmid h5c; rw [heb, hec, e1, e2]; exact ⟨by ring, by ring, by ring⟩
  · have hneb : b.IsPos b' ↔ ¬ b.IsPos a := by tauto
    have heb : rootSign P b b' = -rootSign P b a := by
      by_cases h : b.IsPos a
      · rw [rootSign_of_isPos P b h, rootSign_of_isNeg P b (fun hb' ↦ (hneb.mp hb') h)]
      · rw [rootSign_of_isNeg P b h, rootSign_of_isPos P b (hneb.mpr h), neg_neg]
    by_cases hsac : b.IsPos c ↔ b.IsPos a
    · have hec : rootSign P b c = rootSign P b a := by
        by_cases h : b.IsPos a <;> simp [h, hsac.mpr, mt hsac.mp]
      have hpair : P.pairingIn ℤ (posRootAbs P b b') (posRootAbs P b c) = -1 := by
        by_cases h : b.IsPos a
        · rw [posRootAbs_of_isNeg P b (fun hb' ↦ (hneb.mp hb') h),
            posRootAbs_of_isPos P b (hsac.mpr h), P.pairingIn_reflectionPerm_self_left,
            hcomm b' c, hcb]
        · rw [posRootAbs_of_isPos P b (hneb.mpr h), posRootAbs_of_isNeg P b (mt hsac.mp h),
            P.pairingIn_reflectionPerm_self_right, hcomm b' c, hcb]
      have hsum : P.reflectionPerm (posRootAbs P b b') (posRootAbs P b c) = posRootAbs P b a :=
        P.root.injective <| by
          rw [TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hpair]
          by_cases h : b.IsPos a
          · rw [posRootAbs_of_isNeg P b (fun hb' ↦ (hneb.mp hb') h),
              posRootAbs_of_isPos P b (hsac.mpr h), posRootAbs_of_isPos P b h, root_negRoot, hrc]
            abel
          · rw [posRootAbs_of_isPos P b (hneb.mpr h), posRootAbs_of_isNeg P b (mt hsac.mp h),
              posRootAbs_of_isNeg P b h, root_negRoot, root_negRoot, hrc]; abel
      obtain ⟨hiff, hnot, hmid, hsum'⟩ := hprof hpair hsum
      refine ⟨fun ⟨h5a, h5b, _⟩ ↦ hnot ⟨h5b, h5a⟩, fun h5a ↦ Or.inr (hiff.mpr (Or.inr h5a)),
        fun h5b ↦ Or.inr (hiff.mpr (Or.inl h5b)), fun h5c ↦ (hiff.mp h5c).symm,
        fun ⟨h5a, h5b⟩ ↦ absurd ⟨h5b, h5a⟩ hnot, fun ⟨h5a, _⟩ ↦ ?_, fun ⟨h5b, _⟩ ↦ ?_⟩
      · obtain ⟨e1, e2⟩ := hsum' h5a; rw [heb, hec, e1, e2]; exact ⟨by ring, by ring, by ring⟩
      · obtain ⟨e1, e2⟩ := hmid h5b; rw [heb, hec, e1, e2]; exact ⟨by ring, by ring, by ring⟩
    · have hnec : b.IsPos c ↔ ¬ b.IsPos a := by tauto
      have hec : rootSign P b c = -rootSign P b a := by
        by_cases h : b.IsPos a
        · rw [rootSign_of_isPos P b h, rootSign_of_isNeg P b (fun hc' ↦ (hnec.mp hc') h)]
        · rw [rootSign_of_isNeg P b h, rootSign_of_isPos P b (hnec.mpr h), neg_neg]
      have hpair : P.pairingIn ℤ (posRootAbs P b c) (posRootAbs P b a) = -1 := by
        by_cases h : b.IsPos a
        · rw [posRootAbs_of_isNeg P b (fun hc' ↦ (hnec.mp hc') h), posRootAbs_of_isPos P b h,
            P.pairingIn_reflectionPerm_self_left, hca]
        · rw [posRootAbs_of_isPos P b (hnec.mpr h), posRootAbs_of_isNeg P b h,
            P.pairingIn_reflectionPerm_self_right, hca]
      have hsum : P.reflectionPerm (posRootAbs P b c) (posRootAbs P b a) = posRootAbs P b b' :=
        P.root.injective <| by
          rw [TauCeti.root_reflectionPerm_of_pairingIn_neg_one P hcomm hpair]
          by_cases h : b.IsPos a
          · rw [posRootAbs_of_isNeg P b (fun hc' ↦ (hnec.mp hc') h), posRootAbs_of_isPos P b h,
              posRootAbs_of_isNeg P b (fun hb' ↦ (hneb.mp hb') h), root_negRoot, root_negRoot, hrc]
            abel
          · rw [posRootAbs_of_isPos P b (hnec.mpr h), posRootAbs_of_isNeg P b h,
              posRootAbs_of_isPos P b (hneb.mpr h), root_negRoot, hrc]; abel
      obtain ⟨hiff, hnot, hmid, hsum'⟩ := hprof hpair hsum
      refine ⟨fun ⟨h5a, _, h5c⟩ ↦ hnot ⟨h5a, h5c⟩, fun h5a ↦ Or.inl (hiff.mpr (Or.inl h5a)),
        fun h5b ↦ hiff.mp h5b, fun h5c ↦ Or.inr (hiff.mpr (Or.inr h5c)),
        fun ⟨h5a, _⟩ ↦ ?_, fun ⟨h5a, h5c⟩ ↦ absurd ⟨h5a, h5c⟩ hnot, fun ⟨_, h5c⟩ ↦ ?_⟩
      · obtain ⟨e1, e2⟩ := hmid h5a; rw [heb, hec, e1, e2]; exact ⟨by ring, by ring, by ring⟩
      · obtain ⟨e1, e2⟩ := hsum' h5c; rw [heb, hec, e1, e2]; exact ⟨by ring, by ring, by ring⟩

private def patchWs3L {m n : ℕ} (s : ℕ) (hmn : m = n) (ws : Fin (n + 1) → P.weylGroup)
    (u₁ u₂ : P.weylGroup) : Fin (m + 1) → P.weylGroup := fun i ↦
  if i.1 = s + 1 then u₁ else if i.1 = s + 2 then u₂ else ws ⟨i.1, by omega⟩

private def patchBb3L {m n : ℕ} (s : ℕ) (hmn : m = n) (bb : Fin n → Bool)
    (d₀ d₁ d₂ : Bool) : Fin m → Bool := fun t ↦
  if t.1 = s then d₀ else if t.1 = s + 1 then d₁ else if t.1 = s + 2 then d₂ else bb ⟨t.1, by omega⟩

omit [Nonempty ι] in
private lemma patch_isDecoratedWalkL {Γ Ξ : List ι} {s : ℕ} (hlen : Ξ.length = Γ.length)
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
    IsDecoratedWalk P b Ξ w (patchWs3L P s hlen d.1.1 u₁ u₂)
      (patchBb3L s hlen d.1.2 d₀ d₁ d₂) := by
  have hd := (isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2
  have hws := (isQuantumWalk_iff P b Γ w d.1.1).mp hd.1
  let vs := patchWs3L P s hlen d.1.1 u₁ u₂; let bc := patchBb3L s hlen d.1.2 d₀ d₁ d₂
  have hvs0 : vs ⟨s, by omega⟩ = d.1.1 ⟨s, by omega⟩ := by
    simp only [vs, patchWs3L, show s ≠ s + 1 by omega, show s ≠ s + 2 by omega, ↓reduceIte]
  have hvs1 : vs ⟨s + 1, by omega⟩ = u₁ := by simp only [vs, patchWs3L, ↓reduceIte]
  have hvs2 : vs ⟨s + 2, by omega⟩ = u₂ := by
    simp only [vs, patchWs3L, show s + 2 ≠ s + 1 by omega, ↓reduceIte]
  have hvs3 : vs ⟨s + 3, by omega⟩ = d.1.1 ⟨s + 3, by omega⟩ := by
    simp only [vs, patchWs3L, show s + 3 ≠ s + 1 by omega, show s + 3 ≠ s + 2 by omega, ↓reduceIte]
  have hout_eq : ∀ t : Fin Ξ.length, t.1 ≠ s → t.1 ≠ s + 1 → t.1 ≠ s + 2 →
      vs t.castSucc = d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).castSucc ∧
      vs t.succ = d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).succ ∧
      Ξ[t] = Γ[(⟨t.1, by omega⟩ : Fin Γ.length)] := fun t h0 h1 h2 ↦
    ⟨by simp only [vs, patchWs3L, Fin.val_castSucc, h1, h2, ↓reduceIte]; rfl,
     by simp only [vs, patchWs3L, Fin.val_succ, show t.1 + 1 ≠ s + 1 by omega,
       show t.1 + 1 ≠ s + 2 by omega, ↓reduceIte]; rfl, hroot t.1 (by omega) (by omega)⟩
  refine (isDecoratedWalk_iff P b Ξ w vs bc).mpr ⟨(isQuantumWalk_iff P b Ξ w vs).mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [vs, patchWs3L, Fin.val_zero, show (0 : ℕ) ≠ s + 1 by omega,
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
    · rw [show t = ⟨s, by omega⟩ from Fin.ext ht0] at ht ⊢; simp only [bc, patchBb3L, ↓reduceIte]
      exact hb0 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs0, hvs1] using hm))
    · by_cases ht1 : t.1 = s + 1
      · rw [show t = ⟨s + 1, by omega⟩ from Fin.ext ht1] at ht ⊢
        simp only [bc, patchBb3L, show s + 1 ≠ s by omega, ↓reduceIte]
        exact hb1 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
          simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs1, hvs2] using hm))
      · by_cases ht2 : t.1 = s + 2
        · rw [show t = ⟨s + 2, by omega⟩ from Fin.ext ht2] at ht ⊢
          simp only [bc, patchBb3L, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
            ↓reduceIte]
          exact hb2 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
            simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs2, hvs3] using hm))
        · obtain ⟨hvc, hvs', hrt⟩ := hout_eq t ht0 ht1 ht2
          simp only [bc, patchBb3L, ht0, ht1, ht2, ↓reduceIte]
          refine hd.2 ⟨t.1, by omega⟩ fun hmem ↦ ht ((mem_staySimpleSet P b).mpr ?_)
          rw [mem_staySimpleSet] at hmem; simpa only [hvc, hvs', hrt] using hmem

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] in
private lemma patchWs3L_patchWs3L {m n : ℕ} (s : ℕ) (hs3 : s + 3 ≤ n) (hmn : m = n)
    (ws : Fin (n + 1) → P.weylGroup) (u₁ u₂ v₁ v₂ : P.weylGroup)
    (h1 : v₁ = ws ⟨s + 1, by omega⟩) (h2 : v₂ = ws ⟨s + 2, by omega⟩) :
    patchWs3L P s hmn.symm (patchWs3L P s hmn ws u₁ u₂) v₁ v₂ = ws := by
  funext i; dsimp only [patchWs3L]
  split_ifs with h1' h2' <;> [exact h1.trans (congrArg ws (Fin.ext h1'.symm));
    exact h2.trans (congrArg ws (Fin.ext h2'.symm)); rfl]

private lemma patchBb3L_patchBb3L {m n : ℕ} (s : ℕ) (hs3 : s + 3 ≤ n) (hmn : m = n)
    (bb : Fin n → Bool) (d₀ d₁ d₂ e₀ e₁ e₂ : Bool) (h0 : e₀ = bb ⟨s, by omega⟩)
    (h1 : e₁ = bb ⟨s + 1, by omega⟩) (h2 : e₂ = bb ⟨s + 2, by omega⟩) :
    patchBb3L s hmn.symm (patchBb3L s hmn bb d₀ d₁ d₂) e₀ e₁ e₂ = bb := by
  funext t; dsimp only [patchBb3L]
  split_ifs with h0' h1' h2' <;> [exact h0.trans (congrArg bb (Fin.ext h0'.symm));
    exact h1.trans (congrArg bb (Fin.ext h1'.symm));
    exact h2.trans (congrArg bb (Fin.ext h2'.symm)); rfl]

private def case5InS {pre suf : List ι} (α β γ : ι) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) : Prop :=
  let s := pre.length; let w₀ := d.1.1 ⟨s, by simp [s]⟩
  (d.1.1 ⟨s + 1, by simp [s]⟩ ≠ w₀ ∧ d.1.1 ⟨s + 2, by simp [s]⟩ = d.1.1 ⟨s + 1, by simp [s]⟩ ∧
    d.1.1 ⟨s + 3, by simp [s]⟩ ≠ d.1.1 ⟨s + 2, by simp [s]⟩) ∨
  (QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β)) ∧
    QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β))
      (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ γ)))

private noncomputable def case5MapWs {pre suf : List ι} (α β γ : ι) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    Fin ((pre ++ [β, γ, α] ++ suf).length + 1) → P.weylGroup :=
  let s := pre.length; let w₀ := d.1.1 ⟨s, by simp [s]⟩
  let hl : (pre ++ [β, γ, α] ++ suf).length = (pre ++ [α, γ, β] ++ suf).length := by simp
  @ite _ (d.1.1 ⟨s + 1, by simp [s]⟩ ≠ w₀ ∧
      d.1.1 ⟨s + 2, by simp [s]⟩ = d.1.1 ⟨s + 1, by simp [s]⟩ ∧
      d.1.1 ⟨s + 3, by simp [s]⟩ ≠ d.1.1 ⟨s + 2, by simp [s]⟩) (Classical.propDecidable _)
    (@ite _ (QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β)) ∧
        QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β))
          (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α))) (Classical.propDecidable _)
      (patchWs3L P s hl d.1.1 (ofIdx P β * w₀) (ofIdx P γ * (ofIdx P β * w₀)))
      (patchWs3L P s hl d.1.1 w₀ (ofIdx P γ * w₀)))
    (patchWs3L P s hl d.1.1 (ofIdx P β * w₀) (ofIdx P β * w₀))

private noncomputable def case5MapBb {pre suf : List ι} (α β γ : ι) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    Fin (pre ++ [β, γ, α] ++ suf).length → Bool :=
  let s := pre.length; let w₀ := d.1.1 ⟨s, by simp [s]⟩
  let hl : (pre ++ [β, γ, α] ++ suf).length = (pre ++ [α, γ, β] ++ suf).length := by simp
  @ite _ (d.1.1 ⟨s + 1, by simp [s]⟩ ≠ w₀ ∧
      d.1.1 ⟨s + 2, by simp [s]⟩ = d.1.1 ⟨s + 1, by simp [s]⟩ ∧
      d.1.1 ⟨s + 3, by simp [s]⟩ ≠ d.1.1 ⟨s + 2, by simp [s]⟩) (Classical.propDecidable _)
    (@ite _ (QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β)) ∧
        QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β))
          (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α))) (Classical.propDecidable _)
      (patchBb3L s hl d.1.2 false false (d.1.2 ⟨s + 1, by simp [s]⟩))
      (patchBb3L s hl d.1.2 (d.1.2 ⟨s + 1, by simp [s]⟩) false false))
    (patchBb3L s hl d.1.2 false
      (@ite _ (d.1.1 ⟨s + 1, by simp [s]⟩ = w₀) (Classical.propDecidable _)
        (d.1.2 ⟨s, by simp [s]⟩) (d.1.2 ⟨s + 2, by simp [s]⟩)) false)

private noncomputable def case5InvWs {pre suf : List ι} (α β γ : ι) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    Fin ((pre ++ [α, γ, β] ++ suf).length + 1) → P.weylGroup :=
  let s := pre.length; let w₀ := d.1.1 ⟨s, by simp [s]⟩
  @ite _ (d.1.1 ⟨s + 1, by simp [s]⟩ = w₀) (Classical.propDecidable _)
    (patchWs3L P s rfl d.1.1 (ofIdx P α * w₀) (ofIdx P γ * (ofIdx P α * w₀)))
    (patchWs3L P s rfl d.1.1 w₀ (ofIdx P γ * w₀))

private noncomputable def case5InvBb {pre suf : List ι} (α β γ : ι) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    Fin (pre ++ [α, γ, β] ++ suf).length → Bool :=
  let s := pre.length; let w₀ := d.1.1 ⟨s, by simp [s]⟩
  @ite _ (d.1.1 ⟨s + 1, by simp [s]⟩ = w₀) (Classical.propDecidable _)
    (patchBb3L s rfl d.1.2 false false (d.1.2 ⟨s, by simp [s]⟩))
    (patchBb3L s rfl d.1.2 (d.1.2 ⟨s + 2, by simp [s]⟩) false false)

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] in
private lemma patchWs3L_eq_of_eq {m n : ℕ} (s : ℕ) (hmn : m = n) (ws : Fin (n + 1) → P.weylGroup)
    (u₁ u₂ : P.weylGroup) :
    (∀ (hi : s < m + 1), patchWs3L P s hmn ws u₁ u₂ ⟨s, hi⟩ = ws ⟨s, hmn ▸ hi⟩) ∧
    (∀ (hi : s + 1 < m + 1), patchWs3L P s hmn ws u₁ u₂ ⟨s + 1, hi⟩ = u₁) ∧
    (∀ (hi : s + 2 < m + 1), patchWs3L P s hmn ws u₁ u₂ ⟨s + 2, hi⟩ = u₂) ∧
    (∀ (hi : s + 3 < m + 1), patchWs3L P s hmn ws u₁ u₂ ⟨s + 3, hi⟩ = ws ⟨s + 3, hmn ▸ hi⟩) := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩ <;>
    simp only [patchWs3L, show s ≠ s + 1 by omega, show s ≠ s + 2 by omega,
      show s + 2 ≠ s + 1 by omega, show s + 3 ≠ s + 1 by omega, show s + 3 ≠ s + 2 by omega,
      ↓reduceIte]

private lemma patchBb3L_eq_of_eq {m n : ℕ} (s : ℕ) (hmn : m = n) (bb : Fin n → Bool)
    (d₀ d₁ d₂ : Bool) :
    (∀ (ht : s < m), patchBb3L s hmn bb d₀ d₁ d₂ ⟨s, ht⟩ = d₀) ∧
    (∀ (ht : s + 1 < m), patchBb3L s hmn bb d₀ d₁ d₂ ⟨s + 1, ht⟩ = d₁) ∧
    (∀ (ht : s + 2 < m), patchBb3L s hmn bb d₀ d₁ d₂ ⟨s + 2, ht⟩ = d₂) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩ <;>
    simp only [patchBb3L, show s + 1 ≠ s by omega, show s + 2 ≠ s by omega,
      show s + 2 ≠ s + 1 by omega, ↓reduceIte]

omit [Nonempty ι] in
private lemma case5Map_of_not5c {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : ¬ (d.1.1 ⟨pre.length + 1, by simp⟩ ≠ d.1.1 ⟨pre.length, by simp⟩ ∧
      d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length + 1, by simp⟩ ∧
      d.1.1 ⟨pre.length + 3, by simp⟩ ≠ d.1.1 ⟨pre.length + 2, by simp⟩)) :
    case5MapWs P b α β γ d = patchWs3L P pre.length (by simp) d.1.1
      (ofIdx P β * d.1.1 ⟨pre.length, by simp⟩) (ofIdx P β * d.1.1 ⟨pre.length, by simp⟩) ∧
    case5MapBb P b α β γ d = patchBb3L pre.length (by simp) d.1.2 false
      (@ite _ (d.1.1 ⟨pre.length + 1, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩)
        (Classical.propDecidable _)
        (d.1.2 ⟨pre.length, by simp⟩) (d.1.2 ⟨pre.length + 2, by simp⟩)) false := by
  exact ⟨by dsimp only [case5MapWs]; simp only [h, ↓reduceIte],
    by dsimp only [case5MapBb]; simp only [h, ↓reduceIte]⟩

omit [Nonempty ι] in
private lemma case5Map_of_5c_5a {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (hc : d.1.1 ⟨pre.length + 1, by simp⟩ ≠ d.1.1 ⟨pre.length, by simp⟩ ∧
      d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length + 1, by simp⟩ ∧
      d.1.1 ⟨pre.length + 3, by simp⟩ ≠ d.1.1 ⟨pre.length + 2, by simp⟩)
    (ha : QBGEdge P b (d.1.1 ⟨pre.length, by simp⟩)
        (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β)) ∧
      QBGEdge P b (d.1.1 ⟨pre.length, by simp⟩ *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
        (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) :
    case5MapWs P b α β γ d = patchWs3L P pre.length (by simp) d.1.1
      (ofIdx P β * d.1.1 ⟨pre.length, by simp⟩)
      (ofIdx P γ * (ofIdx P β * d.1.1 ⟨pre.length, by simp⟩)) ∧
    case5MapBb P b α β γ d =
      patchBb3L pre.length (by simp) d.1.2 false false (d.1.2 ⟨pre.length + 1, by simp⟩) := by
  exact ⟨by dsimp only [case5MapWs]; rw [ite_eq_left hc, ite_eq_left ha],
    by dsimp only [case5MapBb]; rw [ite_eq_left hc, ite_eq_left ha]⟩

omit [Nonempty ι] in
private lemma case5Map_of_5c_5b {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (hc : d.1.1 ⟨pre.length + 1, by simp⟩ ≠ d.1.1 ⟨pre.length, by simp⟩ ∧
      d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length + 1, by simp⟩ ∧
      d.1.1 ⟨pre.length + 3, by simp⟩ ≠ d.1.1 ⟨pre.length + 2, by simp⟩)
    (hna : ¬ (QBGEdge P b (d.1.1 ⟨pre.length, by simp⟩)
        (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β)) ∧
      QBGEdge P b (d.1.1 ⟨pre.length, by simp⟩ *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
        (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)))) :
    case5MapWs P b α β γ d = patchWs3L P pre.length (by simp) d.1.1
      (d.1.1 ⟨pre.length, by simp⟩) (ofIdx P γ * d.1.1 ⟨pre.length, by simp⟩) ∧
    case5MapBb P b α β γ d =
      patchBb3L pre.length (by simp) d.1.2 (d.1.2 ⟨pre.length + 1, by simp⟩) false false := by
  exact ⟨by dsimp only [case5MapWs]; rw [ite_eq_left hc, ite_eq_right hna],
    by dsimp only [case5MapBb]; rw [ite_eq_left hc, ite_eq_right hna]⟩

omit [Nonempty ι] in
private lemma case5Inv_of_eq {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : d.1.1 ⟨pre.length + 1, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩) :
    case5InvWs P b α β γ d = patchWs3L P pre.length rfl d.1.1
      (ofIdx P α * d.1.1 ⟨pre.length, by simp⟩)
      (ofIdx P γ * (ofIdx P α * d.1.1 ⟨pre.length, by simp⟩)) ∧
    case5InvBb P b α β γ d =
      patchBb3L pre.length rfl d.1.2 false false (d.1.2 ⟨pre.length, by simp⟩) := by
  exact ⟨by dsimp only [case5InvWs]; simp only [h, ↓reduceIte],
    by dsimp only [case5InvBb]; simp only [h, ↓reduceIte]⟩

omit [Nonempty ι] in
private lemma case5Inv_of_ne {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : d.1.1 ⟨pre.length + 1, by simp⟩ ≠ d.1.1 ⟨pre.length, by simp⟩) :
    case5InvWs P b α β γ d = patchWs3L P pre.length rfl d.1.1
      (d.1.1 ⟨pre.length, by simp⟩) (ofIdx P γ * d.1.1 ⟨pre.length, by simp⟩) ∧
    case5InvBb P b α β γ d =
      patchBb3L pre.length rfl d.1.2 (d.1.2 ⟨pre.length + 2, by simp⟩) false false := by
  exact ⟨by dsimp only [case5InvWs]; simp only [h, ↓reduceIte],
    by dsimp only [case5InvBb]; simp only [h, ↓reduceIte]⟩

omit [Finite ι] [Nonempty ι] in
private lemma pre_triple_getElem {pre suf : List ι} (a b' c : ι) :
    (pre ++ [a, b', c] ++ suf)[pre.length]'(by simp) = a ∧
    (pre ++ [a, b', c] ++ suf)[pre.length + 1]'(by simp) = b' ∧
    (pre ++ [a, b', c] ++ suf)[pre.length + 2]'(by simp) = c :=
  ⟨by simp,
   getElem_pre_mid_suf_mid' (k := 1) pre [a, b', c] suf rfl (by simp) (by simp),
   getElem_pre_mid_suf_mid' (k := 2) pre [a, b', c] suf rfl (by simp) (by simp)⟩

omit [Nonempty ι] in
private lemma case5b_edges (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h10 : d.1.1 ⟨pre.length + 1, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩)
    (h21 : d.1.1 ⟨pre.length + 2, by simp⟩ ≠ d.1.1 ⟨pre.length + 1, by simp⟩)
    (h32 : d.1.1 ⟨pre.length + 3, by simp⟩ ≠ d.1.1 ⟨pre.length + 2, by simp⟩) :
    let w₀ := d.1.1 ⟨pre.length, by simp⟩
    d.1.1 ⟨pre.length + 2, by simp⟩ = ofIdx P (P.reflectionPerm α β) * d.1.1 ⟨pre.length + 1, by
      simp⟩ ∧
    d.1.1 ⟨pre.length + 3, by simp⟩ = ofIdx P β * d.1.1 ⟨pre.length + 2, by simp⟩ ∧
    QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β))) ∧
    QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)))
      (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α)) := by
  dsimp only
  have hws' := (isQuantumWalk_iff P b _ w d.1.1).mp
    ((isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2).1
  obtain ⟨_, hL1_1, hL1_2⟩ := pre_triple_getElem (pre := pre) (suf := suf) α
    (P.reflectionPerm α β) β
  have hst1 := hws'.2 ⟨pre.length + 1, by simp⟩
  have hst2 := hws'.2 ⟨pre.length + 2, by simp⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL1_1, hL1_2] at hst1 hst2
  obtain ⟨hw2, hq1⟩ := hst1.resolve_left h21
  obtain ⟨hw3, hq2⟩ := hst2.resolve_left h32
  have hr3 := (a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)).2.2.2.2.2.2.1
  rw [h10] at hq1
  rw [hw2, h10, hr3, posRootAbs_negRoot, ← mul_ofIdx_inv_weylGroupToPerm P
    (d.1.1 ⟨pre.length, by simp⟩) (P.reflectionPerm α β)] at hq2
  exact ⟨hw2, hw3, hq1, hq2⟩

/-- Generic Case 5 cross-path map on `case5InS`. -/
private lemma ybCase5_map (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hcolM1 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length + 1]'(by
        simp) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length]'(by simp) +
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length + 2]'(by simp))
    (hcolM2 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, γ, α] ++ suf))[pre.length + 1]'(by
        simp) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, γ, α] ++ suf))[pre.length]'(by simp) +
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, γ, α] ++ suf))[pre.length + 2]'(by simp))
    (hcolS : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, γ, α] ++ suf))[pre.length]'(by
        simp) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length + 2]'(by simp))
    (hcolS2 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, γ, α] ++ suf))[pre.length + 2]'(by
        simp) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length]'(by simp))
    (hcolO : ∀ t (ht : t < (pre ++ [α, γ, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [β, γ, α] ++ suf))[t]'(by
        simp at ht ⊢; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[t]'(by
        rw [AlcovePath.length_alcoveStepCoLevels]; exact ht))
    (w : P.weylGroup) :
    ∀ d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w,
      IsYBCase5 P pre.length (by simp) d.1.1 → case5InS P b α β γ d →
      ∃ d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w,
        d'.1.1 = case5MapWs P b α β γ d ∧ d'.1.2 = case5MapBb P b α β γ d ∧
        IsYBCase5 P pre.length (by simp) d'.1.1 ∧ case5InS P b β α γ d' ∧
        YBPairInvariants P b lam 1 d d' := by
  classical
  subst hγ
  have hl : (pre ++ [β, P.reflectionPerm α β, α] ++ suf).length =
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  have hs1 : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγs : P.reflectionPerm β α = P.reflectionPerm α β :=
    (TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ).symm
  obtain ⟨hL1_0, hL1_1, hL1_2⟩ := pre_triple_getElem (pre := pre) (suf := suf) α
    (P.reflectionPerm α β) β
  obtain ⟨hL2_0, hL2_1, hL2_2⟩ := pre_triple_getElem (pre := pre) (suf := suf) β
    (P.reflectionPerm α β) α
  have hroot : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      (pre ++ [β, P.reflectionPerm α β, α] ++ suf)[t]'(hl.symm ▸ ht) =
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf)[t]'ht := fun t ht hout ↦
    getElem_pre_mid_suf pre [α, P.reflectionPerm α β, β] [β, P.reflectionPerm α β, α] suf rfl ht
      hout
  have hpat_out : ∀ {n : ℕ} (hmn : n = (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length)
      (ws : Fin ((pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1) → P.weylGroup)
      (u₁ u₂ : P.weylGroup) (i : ℕ)
      (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) →
      patchWs3L P pre.length hmn ws u₁ u₂ ⟨i, by omega⟩ = ws ⟨i, hi⟩ :=
    fun hmn ws u₁ u₂ i hi ho ↦ by
      simp only [patchWs3L, show i ≠ pre.length + 1 by omega, show i ≠ pre.length + 2 by omega,
        ↓reduceIte]
  have hdec_out : ∀ {n : ℕ} (hmn : n = (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length)
      (bb : Fin (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length → Bool) (d₀ d₁ d₂ : Bool)
      (t : ℕ) (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      patchBb3L pre.length hmn bb d₀ d₁ d₂ ⟨t, by omega⟩ = bb ⟨t, ht⟩ :=
    fun hmn bb d₀ d₁ d₂ t ht ho ↦ by
      simp only [patchBb3L, show t ≠ pre.length by omega, show t ≠ pre.length + 1 by omega,
        show t ≠ pre.length + 2 by omega, ↓reduceIte]
  intro d hc5 hin
  have hd := (isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2
  have hws := hd.1; have hws' := (isQuantumWalk_iff P b _ w d.1.1).mp hws
  set w₀ := d.1.1 ⟨pre.length, by omega⟩
  obtain ⟨hab, hc_eq, _, _, hr1, hr2, _, hr4, hm1, hm2, hm3, _⟩ :=
    a2_local_roots P hcomm hαβ w₀
  obtain ⟨hba, hc_eq', _, _, hr1', hr2', hr3', hr4', hm1', hm2', hm3', _⟩ :=
    a2_local_roots P hcomm hβα w₀
  rw [hγs] at hr1' hr3' hr4' hm1' hm2' hc_eq'
  have hst0 := hws'.2 ⟨pre.length, by omega⟩; have hst1 := hws'.2 ⟨pre.length + 1, by omega⟩
  have hst2 := hws'.2 ⟨pre.length + 2, by omega⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL1_0, hL1_1, hL1_2] at hst0 hst1 hst2
  obtain ⟨_, _, _, _, _, h5ac, h5bc⟩ := a2_twoStep_triple P b hcomm hab w₀
  obtain ⟨_, _, _, h5c_imp', _, h5ac', h5bc'⟩ := a2_twoStep_triple P b hcomm hba w₀
  rw [← hc_eq] at h5ac h5bc; rw [← hc_eq'] at h5c_imp' h5ac' h5bc'
  rcases hc5 with ⟨h10, h21, h32⟩ | ⟨h10, h21, h32⟩ | ⟨h10, h21, h32⟩
  · -- Shape 5a on L₁ → Shape 5c on L₂
    have hnot5c : ¬ (d.1.1 ⟨pre.length + 1, by omega⟩ ≠ w₀ ∧
        d.1.1 ⟨pre.length + 2, by omega⟩ = d.1.1 ⟨pre.length + 1, by omega⟩ ∧
        d.1.1 ⟨pre.length + 3, by omega⟩ ≠ d.1.1 ⟨pre.length + 2, by omega⟩) := fun h ↦ h21 h.2.1
    have h5c := hin.resolve_left hnot5c
    obtain ⟨hw1, hq0⟩ := hst0.resolve_left h10
    obtain ⟨hw2, hq1⟩ := hst1.resolve_left h21
    rw [hw1, hr1, ← mul_ofIdx_inv_weylGroupToPerm P w₀ α] at hq1
    obtain ⟨hAeq, hBeq, hSeq⟩ := h5ac ⟨⟨hq0, hq1⟩, h5c⟩
    set vs := patchWs3L P pre.length hl d.1.1 (ofIdx P β * w₀) (ofIdx P β * w₀)
    set bc := patchBb3L pre.length hl d.1.2 false (d.1.2 ⟨pre.length + 2, by omega⟩) false
    have hdec : IsDecoratedWalk P b _ w vs bc := by
      refine patch_isDecoratedWalkL P b hl hs1 d hroot ?_ (Or.inl rfl) ?_
        (fun _ ↦ rfl) ?_ (fun _ ↦ rfl)
      · rw [hL2_0]; exact Or.inr ⟨rfl, h5c.1⟩
      · rw [hL2_2, hr2', hγs, h32, hw2, hw1, hm1, hm3', ← mul_ofIdx_inv_weylGroupToPerm P w₀ β]
        exact Or.inr ⟨rfl, h5c.2⟩
      · intro hns; rw [hL2_1, hr1'] at hns
        refine hd.2 ⟨pre.length + 2, by omega⟩ fun hmem ↦ hns ⟨rfl, ?_⟩
        rw [mem_staySimpleSet] at hmem
        have hm2' := hmem.2
        simp only [Fin.succ_mk, Fin.getElem_fin, hL1_2] at hm2'
        rw [show d.1.1 ⟨pre.length + 2 + 1, by omega⟩ = d.1.1 ⟨pre.length + 3, by omega⟩ from rfl,
          h32, show d.1.1 ⟨pre.length + 2, by omega⟩ =
            d.1.1 ⟨pre.length + 1 + 1, by omega⟩ from rfl, hw2, hw1, hr4] at hm2'
        exact hm2'
    have hvs := ((isDecoratedWalk_iff P b _ w vs bc).mp hdec).1
    have ⟨hvs0, hvs1', hvs2', hvs3'⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1
      (ofIdx P β * w₀) (ofIdx P β * w₀)
    have hvs0' : vs ⟨pre.length, by omega⟩ = w₀ := hvs0 (by omega)
    have hvs1 : vs ⟨pre.length + 1, by omega⟩ = ofIdx P β * vs ⟨pre.length, by omega⟩ := by
      rw [hvs0']; exact hvs1' (by omega)
    have hvs2 : vs ⟨pre.length + 2, by omega⟩ = vs ⟨pre.length + 1, by omega⟩ := by
      rw [hvs1, hvs0']; exact hvs2' (by omega)
    have hvs3 : vs ⟨pre.length + 3, by omega⟩ = ofIdx P α * vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs2, hvs1, hvs0']; exact (hvs3' (by omega)).trans (h32.trans (by
        rw [hw2, hw1, hm1, ← hm3']))
    have hbc1 : bc ⟨pre.length + 1, by omega⟩ = d.1.2 ⟨pre.length + 2, by omega⟩ :=
      (patchBb3L_eq_of_eq pre.length hl d.1.2 false _ false).2.1 (by omega)
    obtain ⟨hs1e, hq1e, hqc1e, hw1e, hd1e⟩ :=
      a2_eval_win5a P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hws hcolM1 hw1 hw2 h32
    obtain ⟨hs2e, hq2e, hqc2e, hw2e, hd2e⟩ :=
      a2_eval_win5c P b hcomm hlam (hl.symm ▸ hs1) hβα hγs.symm hL2_0 hL2_1 hL2_2 hvs hcolM2
        (bb := bc) hvs1 hvs2 hvs3
    simp only [hvs0', hbc1, hcolS, hcolS2] at hs2e hq2e hqc2e hw2e hd2e
    have hv10 : vs ⟨pre.length + 1, by omega⟩ ≠ vs ⟨pre.length, by omega⟩ := by
      rw [hvs1]; exact ne_ofIdx_mul P _
    have hv32 : vs ⟨pre.length + 3, by omega⟩ ≠ vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs3]; exact ne_ofIdx_mul P _
    have ⟨hmw, hmb⟩ := case5Map_of_not5c P b d hnot5c
    refine ⟨⟨(vs, bc), hdec⟩, hmw.symm, by rw [hmb]; simp only [h10, ↓reduceIte, bc],
      Or.inr (Or.inr ⟨hv10, hvs2, hv32⟩), Or.inl ⟨hv10, hvs2, hv32⟩, ?_⟩
    have hwin := window_invariants P b hlam hl hs1 hws hvs hroot hcolO
      (hpat_out hl d.1.1 _ _) (hdec_out hl d.1.2 _ _ _) 1
      (by rw [hs1e, hs2e, hSeq]; ring)
      (by rw [hq1e, hq2e, hAeq, hBeq]; module)
      (by rw [hqc1e, hqc2e, hAeq, hBeq]; module)
      (by rw [hw1e, hw2e]; module)
      (by rw [hd1e, hd2e, hAeq, hBeq]; ring)
    exact (ybPairInvariants_iff P b lam 1 _ _).mpr hwin
  · -- Shape 5b on L₁ → Shape 5c on L₂
    have hnot5c : ¬ (d.1.1 ⟨pre.length + 1, by omega⟩ ≠ w₀ ∧
        d.1.1 ⟨pre.length + 2, by omega⟩ = d.1.1 ⟨pre.length + 1, by omega⟩ ∧
        d.1.1 ⟨pre.length + 3, by omega⟩ ≠ d.1.1 ⟨pre.length + 2, by omega⟩) := fun h ↦ h.1 h10
    have h5c := hin.resolve_left hnot5c
    obtain ⟨hw2, hw3, hq1, hq2⟩ := case5b_edges P b hcomm hαβ d h10 h21 h32
    obtain ⟨hAeq, hBeq, hSeq⟩ := h5bc ⟨⟨hq1, hq2⟩, h5c⟩
    set vs := patchWs3L P pre.length hl d.1.1 (ofIdx P β * w₀) (ofIdx P β * w₀)
    set bc := patchBb3L pre.length hl d.1.2 false (d.1.2 ⟨pre.length, by omega⟩) false
    have hdec : IsDecoratedWalk P b _ w vs bc := by
      refine patch_isDecoratedWalkL P b hl hs1 d hroot ?_ (Or.inl rfl) ?_
        (fun _ ↦ rfl) ?_ (fun _ ↦ rfl)
      · rw [hL2_0]; exact Or.inr ⟨rfl, h5c.1⟩
      · rw [hL2_2, hr2', hγs, hw3, hw2, h10, hm2, hm3', ← mul_ofIdx_inv_weylGroupToPerm P w₀ β]
        exact Or.inr ⟨rfl, h5c.2⟩
      · intro hns; rw [hL2_1, hr1'] at hns
        refine hd.2 ⟨pre.length, by omega⟩ fun hmem ↦ hns ⟨rfl, ?_⟩
        rw [mem_staySimpleSet] at hmem
        have hm2' := hmem.2
        simp only [Fin.succ_mk, Fin.getElem_fin, hL1_0] at hm2'
        rw [h10] at hm2'
        exact hm2'
    have hvs := ((isDecoratedWalk_iff P b _ w vs bc).mp hdec).1
    have ⟨hvs0, hvs1', hvs2', hvs3'⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1
      (ofIdx P β * w₀) (ofIdx P β * w₀)
    have hvs0' : vs ⟨pre.length, by omega⟩ = w₀ := hvs0 (by omega)
    have hvs1 : vs ⟨pre.length + 1, by omega⟩ = ofIdx P β * vs ⟨pre.length, by omega⟩ := by
      rw [hvs0']; exact hvs1' (by omega)
    have hvs2 : vs ⟨pre.length + 2, by omega⟩ = vs ⟨pre.length + 1, by omega⟩ := by
      rw [hvs1, hvs0']; exact hvs2' (by omega)
    have hvs3 : vs ⟨pre.length + 3, by omega⟩ = ofIdx P α * vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs2, hvs1, hvs0']; exact (hvs3' (by omega)).trans (hw3.trans (by
        rw [hw2, h10, hm2, ← hm3']))
    have hbc1 : bc ⟨pre.length + 1, by omega⟩ = d.1.2 ⟨pre.length, by omega⟩ :=
      (patchBb3L_eq_of_eq pre.length hl d.1.2 false _ false).2.1 (by omega)
    obtain ⟨hs1e, hq1e, hqc1e, hw1e, hd1e⟩ :=
      a2_eval_win5b P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hws hcolM1 h10 hw2 hw3
    obtain ⟨hs2e, hq2e, hqc2e, hw2e, hd2e⟩ :=
      a2_eval_win5c P b hcomm hlam (hl.symm ▸ hs1) hβα hγs.symm hL2_0 hL2_1 hL2_2 hvs hcolM2
        (bb := bc) hvs1 hvs2 hvs3
    simp only [hvs0', hbc1, hcolS, hcolS2] at hs2e hq2e hqc2e hw2e hd2e
    have hv10 : vs ⟨pre.length + 1, by omega⟩ ≠ vs ⟨pre.length, by omega⟩ := by
      rw [hvs1]; exact ne_ofIdx_mul P _
    have hv32 : vs ⟨pre.length + 3, by omega⟩ ≠ vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs3]; exact ne_ofIdx_mul P _
    have ⟨hmw, hmb⟩ := case5Map_of_not5c P b d hnot5c
    refine ⟨⟨(vs, bc), hdec⟩, hmw.symm, by rw [hmb]; simp only [h10, ↓reduceIte, bc],
      Or.inr (Or.inr ⟨hv10, hvs2, hv32⟩), Or.inl ⟨hv10, hvs2, hv32⟩, ?_⟩
    have hwin := window_invariants P b hlam hl hs1 hws hvs hroot hcolO
      (hpat_out hl d.1.1 _ _) (hdec_out hl d.1.2 _ _ _) 1
      (by rw [hs1e, hs2e, hSeq]; ring)
      (by rw [hq1e, hq2e, hAeq, hBeq]; module)
      (by rw [hqc1e, hqc2e, hAeq, hBeq]; module)
      (by rw [hw1e, hw2e]; module)
      (by rw [hd1e, hd2e, hAeq, hBeq]; ring)
    exact (ybPairInvariants_iff P b lam 1 _ _).mpr hwin
  · -- Shape 5c on L₁ → Shape 5a or 5b on L₂
    have his5c : d.1.1 ⟨pre.length + 1, by omega⟩ ≠ w₀ ∧
        d.1.1 ⟨pre.length + 2, by omega⟩ = d.1.1 ⟨pre.length + 1, by omega⟩ ∧
        d.1.1 ⟨pre.length + 3, by omega⟩ ≠ d.1.1 ⟨pre.length + 2, by omega⟩ := ⟨h10, h21, h32⟩
    obtain ⟨hw1, hq0⟩ := hst0.resolve_left h10
    obtain ⟨hw3, hq2⟩ := hst2.resolve_left h32
    rw [h21, hw1, hr2, ← mul_ofIdx_inv_weylGroupToPerm P w₀ α] at hq2
    have h5c' : QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α)) ∧
        QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ α))
          (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β))) := ⟨hq0, hq2⟩
    obtain ⟨hs1e, hq1e, hqc1e, hw1e, hd1e⟩ :=
      a2_eval_win5c P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hws hcolM1 hw1 h21 hw3
    by_cases h5a' : QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β)) ∧
        QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β))
          (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α))
    · obtain ⟨hAeq, hBeq, hSeq⟩ := h5ac' ⟨h5a', h5c'⟩
      set vs := patchWs3L P pre.length hl d.1.1 (ofIdx P β * w₀)
        (ofIdx P (P.reflectionPerm α β) * (ofIdx P β * w₀))
      set bc := patchBb3L pre.length hl d.1.2 false false (d.1.2 ⟨pre.length + 1, by omega⟩)
      have hdec : IsDecoratedWalk P b _ w vs bc := by
        refine patch_isDecoratedWalkL P b hl hs1 d hroot ?_ ?_ ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
        · rw [hL2_0]; exact Or.inr ⟨rfl, h5a'.1⟩
        · rw [hL2_1, hr1', ← mul_ofIdx_inv_weylGroupToPerm P w₀ β]; exact Or.inr ⟨rfl, h5a'.2⟩
        · exact Or.inl (by rw [hw3, h21, hw1, hm3, ← hm1'])
        · intro hns; rw [hL2_2] at hns
          have hns' : ¬ (d.1.1 ⟨pre.length + 3, by omega⟩ =
              ofIdx P (P.reflectionPerm α β) * (ofIdx P β * w₀) ∧
              negRoot P (P.weylGroupToPerm w₀⁻¹ β) ∈ b.support) :=
            fun h ↦ hns ⟨h.1, by rw [h.1, hr4']; exact h.2⟩
          refine hd.2 ⟨pre.length + 1, by omega⟩ fun hmem ↦
            hns' ⟨by rw [hw3, h21, hw1, hm3, ← hm1'], ?_⟩
          rw [mem_staySimpleSet] at hmem
          have hm2' := hmem.2
          simp only [Fin.succ_mk, Fin.getElem_fin, hL1_1] at hm2'
          rw [show d.1.1 ⟨pre.length + 1 + 1, by omega⟩ =
            d.1.1 ⟨pre.length + 2, by omega⟩ from rfl, h21, hw1, hr1] at hm2'
          exact hm2'
      have hvs := ((isDecoratedWalk_iff P b _ w vs bc).mp hdec).1
      have ⟨hvs0, hvs1', hvs2', hvs3'⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1
        (ofIdx P β * w₀) (ofIdx P (P.reflectionPerm α β) * (ofIdx P β * w₀))
      have hvs0' : vs ⟨pre.length, by omega⟩ = w₀ := hvs0 (by omega)
      have hvs1 : vs ⟨pre.length + 1, by omega⟩ = ofIdx P β * vs ⟨pre.length, by omega⟩ := by
        rw [hvs0']; exact hvs1' (by omega)
      have hvs2 : vs ⟨pre.length + 2, by omega⟩ =
          ofIdx P (P.reflectionPerm α β) * vs ⟨pre.length + 1, by omega⟩ := by
        rw [hvs1, hvs0']; exact hvs2' (by omega)
      have hvs3 : vs ⟨pre.length + 3, by omega⟩ = vs ⟨pre.length + 2, by omega⟩ := by
        rw [hvs2, hvs1, hvs0']
        exact (hvs3' (by simp)).trans (hw3.trans (by rw [h21, hw1, hm3, ← hm1']))
      have hbc2 : bc ⟨pre.length + 2, by omega⟩ = d.1.2 ⟨pre.length + 1, by omega⟩ :=
        (patchBb3L_eq_of_eq pre.length hl d.1.2 false false _).2.2 (by omega)
      obtain ⟨hs2e, hq2e, hqc2e, hw2e, hd2e⟩ :=
        a2_eval_win5a P b hcomm hlam (hl.symm ▸ hs1) hβα hγs.symm hL2_0 hL2_1 hL2_2 hvs hcolM2
          (bb := bc) hvs1 hvs2 hvs3
      simp only [hvs0', hbc2, hcolS, hcolS2] at hs2e hq2e hqc2e hw2e hd2e
      have hv10 : vs ⟨pre.length + 1, by omega⟩ ≠ vs ⟨pre.length, by omega⟩ := by
        rw [hvs1]; exact ne_ofIdx_mul P _
      have hv21 : vs ⟨pre.length + 2, by omega⟩ ≠ vs ⟨pre.length + 1, by omega⟩ := by
        rw [hvs2]; exact ne_ofIdx_mul P _
      have ⟨hmw, hmb⟩ := case5Map_of_5c_5a P b d his5c h5a'
      refine ⟨⟨(vs, bc), hdec⟩, hmw.symm, hmb.symm,
        Or.inl ⟨hv10, hv21, hvs3⟩,
        Or.inr (by dsimp only; rw [hvs0']; exact h5c'), ?_⟩
      have hwin := window_invariants P b hlam hl hs1 hws hvs hroot hcolO
        (hpat_out hl d.1.1 _ _) (hdec_out hl d.1.2 _ _ _) 1
        (by rw [hs1e, hs2e, hSeq]; ring)
        (by rw [hq1e, hq2e, hAeq, hBeq]; module)
        (by rw [hqc1e, hqc2e, hAeq, hBeq]; module)
        (by rw [hw1e, hw2e]; module)
        (by rw [hd1e, hd2e, hAeq, hBeq]; ring)
      exact (ybPairInvariants_iff P b lam 1 _ _).mpr hwin
    · have h5b' := (h5c_imp' h5c').resolve_left h5a'
      obtain ⟨hAeq, hBeq, hSeq⟩ := h5bc' ⟨h5b', h5c'⟩
      set vs := patchWs3L P pre.length hl d.1.1 w₀ (ofIdx P (P.reflectionPerm α β) * w₀)
      set bc := patchBb3L pre.length hl d.1.2 (d.1.2 ⟨pre.length + 1, by omega⟩) false false
      have hdec : IsDecoratedWalk P b _ w vs bc := by
        refine patch_isDecoratedWalkL P b hl hs1 d hroot (Or.inl rfl) ?_ ?_ ?_
          (fun _ ↦ rfl) (fun _ ↦ rfl)
        · rw [hL2_1]; exact Or.inr ⟨rfl, h5b'.1⟩
        · rw [hL2_2, hr3', posRootAbs_negRoot, hw3, h21, hw1, hm3, hm2',
            ← mul_ofIdx_inv_weylGroupToPerm P w₀ (P.reflectionPerm α β)]
          exact Or.inr ⟨rfl, h5b'.2⟩
        · intro hns; rw [hL2_0] at hns
          refine hd.2 ⟨pre.length + 1, by omega⟩ fun hmem ↦ hns ⟨rfl, ?_⟩
          rw [mem_staySimpleSet] at hmem
          have hm2' := hmem.2
          simp only [Fin.succ_mk, Fin.getElem_fin, hL1_1] at hm2'
          rw [show d.1.1 ⟨pre.length + 1 + 1, by omega⟩ =
            d.1.1 ⟨pre.length + 2, by omega⟩ from rfl, h21, hw1, hr1] at hm2'
          exact hm2'
      have hvs := ((isDecoratedWalk_iff P b _ w vs bc).mp hdec).1
      have ⟨hvs0, hvs1', hvs2', hvs3'⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1 w₀
        (ofIdx P (P.reflectionPerm α β) * w₀)
      have hvs0' : vs ⟨pre.length, by omega⟩ = w₀ := hvs0 (by omega)
      have hvs1 : vs ⟨pre.length + 1, by omega⟩ = vs ⟨pre.length, by omega⟩ := by
        rw [hvs0']; exact hvs1' (by omega)
      have hvs2 : vs ⟨pre.length + 2, by omega⟩ =
          ofIdx P (P.reflectionPerm α β) * vs ⟨pre.length + 1, by omega⟩ := by
        rw [hvs1, hvs0']; exact hvs2' (by omega)
      have hvs3 : vs ⟨pre.length + 3, by omega⟩ = ofIdx P α * vs ⟨pre.length + 2, by omega⟩ := by
        rw [hvs2, hvs1, hvs0']; exact (hvs3' (by omega)).trans (hw3.trans (by
          rw [h21, hw1, hm3, ← hm2']))
      have hbc0 : bc ⟨pre.length, by omega⟩ = d.1.2 ⟨pre.length + 1, by omega⟩ :=
        (patchBb3L_eq_of_eq pre.length hl d.1.2 _ false false).1 (by omega)
      obtain ⟨hs2e, hq2e, hqc2e, hw2e, hd2e⟩ :=
        a2_eval_win5b P b hcomm hlam (hl.symm ▸ hs1) hβα hγs.symm hL2_0 hL2_1 hL2_2 hvs hcolM2
          (bb := bc) hvs1 hvs2 hvs3
      simp only [hvs0', hbc0, hcolS, hcolS2] at hs2e hq2e hqc2e hw2e hd2e
      have hv21 : vs ⟨pre.length + 2, by omega⟩ ≠ vs ⟨pre.length + 1, by omega⟩ := by
        rw [hvs2]; exact ne_ofIdx_mul P _
      have hv32 : vs ⟨pre.length + 3, by omega⟩ ≠ vs ⟨pre.length + 2, by omega⟩ := by
        rw [hvs3]; exact ne_ofIdx_mul P _
      have ⟨hmw, hmb⟩ := case5Map_of_5c_5b P b d his5c h5a'
      refine ⟨⟨(vs, bc), hdec⟩, hmw.symm, hmb.symm,
        Or.inr (Or.inl ⟨hvs1, hv21, hv32⟩),
        Or.inr (by dsimp only; rw [hvs0']; exact h5c'), ?_⟩
      have hwin := window_invariants P b hlam hl hs1 hws hvs hroot hcolO
        (hpat_out hl d.1.1 _ _) (hdec_out hl d.1.2 _ _ _) 1
        (by rw [hs1e, hs2e, hSeq]; ring)
        (by rw [hq1e, hq2e, hAeq, hBeq]; module)
        (by rw [hqc1e, hqc2e, hAeq, hBeq]; module)
        (by rw [hw1e, hw2e]; module)
        (by rw [hd1e, hd2e, hAeq, hBeq]; ring)
      exact (ybPairInvariants_iff P b lam 1 _ _).mpr hwin

/-- Generic Case 5 same-path sign-reversing involution on `¬ case5InS`. -/
private lemma ybCase5_inv (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hcolM1 : (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length + 1]'(by
        simp) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length]'(by simp) +
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, γ, β] ++ suf))[pre.length + 2]'(by simp))
    (w : P.weylGroup) :
    ∀ d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w,
      IsYBCase5 P pre.length (by simp) d.1.1 → ¬ case5InS P b α β γ d →
      ∃ d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w,
        d'.1.1 = case5InvWs P b α β γ d ∧ d'.1.2 = case5InvBb P b α β γ d ∧
        IsYBCase5 P pre.length (by simp) d'.1.1 ∧ ¬ case5InS P b α β γ d' ∧
        YBPairInvariants P b lam (-1) d d' ∧
        case5InvWs P b α β γ d' = d.1.1 ∧ case5InvBb P b α β γ d' = d.1.2 := by
  classical
  subst hγ
  have hs1 : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  obtain ⟨hL1_0, hL1_1, hL1_2⟩ := pre_triple_getElem (pre := pre) (suf := suf) α
    (P.reflectionPerm α β) β
  have hpat_out : ∀ (ws : Fin ((pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1) →
      P.weylGroup) (u₁ u₂ : P.weylGroup) (i : ℕ)
      (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) →
      patchWs3L P pre.length rfl ws u₁ u₂ ⟨i, hi⟩ = ws ⟨i, hi⟩ := fun ws u₁ u₂ i hi ho ↦ by
    simp only [patchWs3L, show i ≠ pre.length + 1 by omega, show i ≠ pre.length + 2 by omega,
      ↓reduceIte]
  have hdec_out : ∀ (bb : Fin (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length → Bool)
      (d₀ d₁ d₂ : Bool) (t : ℕ) (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      patchBb3L pre.length rfl bb d₀ d₁ d₂ ⟨t, ht⟩ = bb ⟨t, ht⟩ := fun bb d₀ d₁ d₂ t ht ho ↦ by
    simp only [patchBb3L, show t ≠ pre.length by omega, show t ≠ pre.length + 1 by omega,
      show t ≠ pre.length + 2 by omega, ↓reduceIte]
  have hbb_step : ∀ (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
      (t : Fin (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      d.1.1 t.succ ≠ d.1.1 t.castSucc → d.1.2 t = false := fun d t hne ↦
    ((isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2).2 t fun hmem ↦
      hne ((mem_staySimpleSet P b).mp hmem).1
  intro d hc5 hnot
  have hd := (isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2
  have hws := hd.1; have hws' := (isQuantumWalk_iff P b _ w d.1.1).mp hws
  set w₀ := d.1.1 ⟨pre.length, by omega⟩
  obtain ⟨hab, hc_eq, _, _, hr1, _, hr3, hr4, hm1, hm2, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  have hst0 := hws'.2 ⟨pre.length, by omega⟩; have hst1 := hws'.2 ⟨pre.length + 1, by omega⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL1_0, hL1_1] at hst0 hst1
  obtain ⟨_, h5a_imp, h5b_imp, _, h5ab, _, _⟩ := a2_twoStep_triple P b hcomm hab w₀
  rw [← hc_eq] at h5a_imp h5b_imp h5ab
  have hnot5c_q : ¬ (QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β)) ∧
      QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β))
        (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ (P.reflectionPerm α β)))) :=
    fun h ↦ hnot (Or.inr h)
  have hroot1 : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf)[t]'ht =
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf)[t]'ht := fun _ _ _ ↦ rfl
  have hcolO1 : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))[t]'(by
        rw [AlcovePath.length_alcoveStepCoLevels]; exact ht) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))[t]'(by
        rw [AlcovePath.length_alcoveStepCoLevels]; exact ht) := fun _ _ _ ↦ rfl
  rcases hc5 with ⟨h10, h21, h32⟩ | ⟨h10, h21, h32⟩ | ⟨h10, h21, h32⟩
  · -- Shape 5a → Shape 5b on L₁
    obtain ⟨hw1, hq0⟩ := hst0.resolve_left h10
    obtain ⟨hw2, hq1⟩ := hst1.resolve_left h21
    rw [hw1, hr1, ← mul_ofIdx_inv_weylGroupToPerm P w₀ α] at hq1
    have h5b := (h5a_imp ⟨hq0, hq1⟩).resolve_right hnot5c_q
    obtain ⟨hAeq, hBeq, hSeq⟩ := h5ab ⟨⟨hq0, hq1⟩, h5b⟩
    set vs := patchWs3L P pre.length rfl d.1.1 w₀ (ofIdx P (P.reflectionPerm α β) * w₀)
    set bc := patchBb3L pre.length rfl d.1.2 (d.1.2 ⟨pre.length + 2, by omega⟩) false false
    have hdec : IsDecoratedWalk P b _ w vs bc := by
      refine patch_isDecoratedWalkL P b rfl hs1 d hroot1 (Or.inl rfl) ?_ ?_ ?_
        (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [hL1_1]; exact Or.inr ⟨rfl, h5b.1⟩
      · rw [hL1_2, hr3, posRootAbs_negRoot, h32, hw2, hw1, hm1, hm2,
          ← mul_ofIdx_inv_weylGroupToPerm P w₀ (P.reflectionPerm α β)]
        exact Or.inr ⟨rfl, h5b.2⟩
      · intro hns; rw [hL1_0] at hns
        refine hd.2 ⟨pre.length + 2, by omega⟩ fun hmem ↦ hns ⟨rfl, ?_⟩
        rw [mem_staySimpleSet] at hmem
        have hm2' := hmem.2
        simp only [Fin.succ_mk, Fin.getElem_fin, hL1_2] at hm2'
        rw [show d.1.1 ⟨pre.length + 2 + 1, by omega⟩ = d.1.1 ⟨pre.length + 3, by omega⟩ from rfl,
          h32, show d.1.1 ⟨pre.length + 2, by omega⟩ =
            d.1.1 ⟨pre.length + 1 + 1, by omega⟩ from rfl, hw2, hw1, hr4] at hm2'
        exact hm2'
    have hvs := ((isDecoratedWalk_iff P b _ w vs bc).mp hdec).1
    have ⟨hvs0, hvs1', hvs2', hvs3'⟩ := patchWs3L_eq_of_eq P pre.length rfl d.1.1 w₀
      (ofIdx P (P.reflectionPerm α β) * w₀)
    have hvs0' : vs ⟨pre.length, by omega⟩ = w₀ := hvs0 (by omega)
    have hvs1 : vs ⟨pre.length + 1, by omega⟩ = vs ⟨pre.length, by omega⟩ := by
      rw [hvs0']; exact hvs1' (by omega)
    have hvs2 : vs ⟨pre.length + 2, by omega⟩ =
        ofIdx P (P.reflectionPerm α β) * vs ⟨pre.length + 1, by omega⟩ := by
      rw [hvs1, hvs0']; exact hvs2' (by omega)
    have hvs3 : vs ⟨pre.length + 3, by omega⟩ = ofIdx P β * vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs2, hvs1, hvs0']; exact (hvs3' (by omega)).trans (h32.trans (by
        rw [hw2, hw1, hm1, ← hm2]))
    have hbc0 : bc ⟨pre.length, by omega⟩ = d.1.2 ⟨pre.length + 2, by omega⟩ :=
      (patchBb3L_eq_of_eq pre.length rfl d.1.2 _ false false).1 (by omega)
    obtain ⟨hs1e, hq1e, hqc1e, hw1e, hd1e⟩ :=
      a2_eval_win5a P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hws hcolM1 hw1 hw2 h32
    obtain ⟨hs2e, hq2e, hqc2e, hw2e, hd2e⟩ :=
      a2_eval_win5b P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hvs hcolM1 (bb := bc)
        hvs1 hvs2 hvs3
    simp only [hvs0', hbc0] at hs2e hq2e hqc2e hw2e hd2e
    have hwin := window_invariants P b hlam rfl hs1 hws hvs hroot1 hcolO1
      (hpat_out d.1.1 _ _) (hdec_out d.1.2 _ _ _) (-1)
      (by rw [hs1e, hs2e, hSeq]; ring)
      (by rw [hq1e, hq2e, hAeq, hBeq])
      (by rw [hqc1e, hqc2e, hAeq, hBeq])
      (by rw [hw1e, hw2e])
      (by rw [hd1e, hd2e, hAeq, hBeq])
    have hb0 : d.1.2 ⟨pre.length, by omega⟩ = false := hbb_step d ⟨pre.length, by omega⟩ h10
    have hb1 : d.1.2 ⟨pre.length + 1, by omega⟩ = false :=
      hbb_step d ⟨pre.length + 1, by omega⟩ h21
    have hv21 : vs ⟨pre.length + 2, by omega⟩ ≠ vs ⟨pre.length + 1, by omega⟩ := by
      rw [hvs2]; exact ne_ofIdx_mul P _
    have hv32 : vs ⟨pre.length + 3, by omega⟩ ≠ vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs3]; exact ne_ofIdx_mul P _
    have ⟨hiw, hib⟩ := case5Inv_of_ne P b d h10
    let d' : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w := ⟨(vs, bc), hdec⟩
    have ⟨hiw', hib'⟩ := case5Inv_of_eq P b d' hvs1
    refine ⟨d', hiw.symm, hib.symm, Or.inr (Or.inl ⟨hvs1, hv21, hv32⟩),
      fun h ↦ h.elim (fun h' ↦ h'.1 hvs1)
        (fun h' ↦ hnot5c_q (by dsimp only [d'] at h'; rw [hvs0'] at h'; exact h')),
      (ybPairInvariants_iff P b lam (-1) _ _).mpr hwin, ?_, ?_⟩
    · rw [hiw']; dsimp only [d']; rw [hvs0']
      exact patchWs3L_patchWs3L P pre.length hs1 rfl d.1.1 _ _ _ _ hw1.symm (by rw [hw2, hw1])
    · rw [hib']; dsimp only [d']; rw [hbc0]
      exact patchBb3L_patchBb3L pre.length hs1 rfl d.1.2 _ _ _ _ _ _ hb0.symm hb1.symm rfl
  · -- Shape 5b → Shape 5a on L₁
    obtain ⟨hw2, hw3, hq1, hq2⟩ := case5b_edges P b hcomm hαβ d h10 h21 h32
    have h5a := (h5b_imp ⟨hq1, hq2⟩).resolve_right hnot5c_q
    obtain ⟨hAeq, hBeq, hSeq⟩ := h5ab ⟨h5a, ⟨hq1, hq2⟩⟩
    set vs := patchWs3L P pre.length rfl d.1.1 (ofIdx P α * w₀)
      (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀))
    set bc := patchBb3L pre.length rfl d.1.2 false false (d.1.2 ⟨pre.length, by omega⟩)
    have hdec : IsDecoratedWalk P b _ w vs bc := by
      refine patch_isDecoratedWalkL P b rfl hs1 d hroot1 ?_ ?_ ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
      · rw [hL1_0]; exact Or.inr ⟨rfl, h5a.1⟩
      · rw [hL1_1, hr1, ← mul_ofIdx_inv_weylGroupToPerm P w₀ α]; exact Or.inr ⟨rfl, h5a.2⟩
      · exact Or.inl (by rw [hw3, hw2, h10, hm2, ← hm1])
      · intro hns; rw [hL1_2] at hns
        have hns' : ¬ (d.1.1 ⟨pre.length + 3, by omega⟩ =
            ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀) ∧
            negRoot P (P.weylGroupToPerm w₀⁻¹ α) ∈ b.support) := by
          intro ⟨heq, ha⟩; exact hns ⟨heq, by rw [heq, hr4]; exact ha⟩
        refine hd.2 ⟨pre.length, by omega⟩ fun hmem ↦
          hns' ⟨by rw [hw3, hw2, h10, hm2, ← hm1], ?_⟩
        rw [mem_staySimpleSet] at hmem
        have hm2' := hmem.2
        simp only [Fin.succ_mk, Fin.getElem_fin, hL1_0] at hm2'
        rw [h10] at hm2'
        exact hm2'
    have hvs := ((isDecoratedWalk_iff P b _ w vs bc).mp hdec).1
    have ⟨hvs0, hvs1', hvs2', hvs3'⟩ := patchWs3L_eq_of_eq P pre.length rfl d.1.1
      (ofIdx P α * w₀) (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * w₀))
    have hvs0' : vs ⟨pre.length, by omega⟩ = w₀ := hvs0 (by omega)
    have hvs1 : vs ⟨pre.length + 1, by omega⟩ = ofIdx P α * vs ⟨pre.length, by omega⟩ := by
      rw [hvs0']; exact hvs1' (by omega)
    have hvs2 : vs ⟨pre.length + 2, by omega⟩ =
        ofIdx P (P.reflectionPerm α β) * vs ⟨pre.length + 1, by omega⟩ := by
      rw [hvs1, hvs0']; exact hvs2' (by omega)
    have hvs3 : vs ⟨pre.length + 3, by omega⟩ = vs ⟨pre.length + 2, by omega⟩ := by
      rw [hvs2, hvs1, hvs0']; exact (hvs3' (by omega)).trans (hw3.trans (by
        rw [hw2, h10, hm2, ← hm1]))
    have hbc2 : bc ⟨pre.length + 2, by omega⟩ = d.1.2 ⟨pre.length, by omega⟩ :=
      (patchBb3L_eq_of_eq pre.length rfl d.1.2 false false _).2.2 (by omega)
    obtain ⟨hs1e, hq1e, hqc1e, hw1e, hd1e⟩ :=
      a2_eval_win5b P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hws hcolM1 h10 hw2 hw3
    obtain ⟨hs2e, hq2e, hqc2e, hw2e, hd2e⟩ :=
      a2_eval_win5a P b hcomm hlam hs1 hαβ rfl hL1_0 hL1_1 hL1_2 hvs hcolM1 (bb := bc)
        hvs1 hvs2 hvs3
    simp only [hvs0', hbc2] at hs2e hq2e hqc2e hw2e hd2e
    have hwin := window_invariants P b hlam rfl hs1 hws hvs hroot1 hcolO1
      (hpat_out d.1.1 _ _) (hdec_out d.1.2 _ _ _) (-1)
      (by rw [hs1e, hs2e, hSeq]; ring)
      (by rw [hq1e, hq2e, hAeq, hBeq])
      (by rw [hqc1e, hqc2e, hAeq, hBeq])
      (by rw [hw1e, hw2e])
      (by rw [hd1e, hd2e, hAeq, hBeq])
    have hb1 : d.1.2 ⟨pre.length + 1, by omega⟩ = false :=
      hbb_step d ⟨pre.length + 1, by omega⟩ h21
    have hb2 : d.1.2 ⟨pre.length + 2, by omega⟩ = false :=
      hbb_step d ⟨pre.length + 2, by omega⟩ h32
    have hv10 : vs ⟨pre.length + 1, by omega⟩ ≠ vs ⟨pre.length, by omega⟩ := by
      rw [hvs1]; exact ne_ofIdx_mul P _
    have hv21 : vs ⟨pre.length + 2, by omega⟩ ≠ vs ⟨pre.length + 1, by omega⟩ := by
      rw [hvs2]; exact ne_ofIdx_mul P _
    have ⟨hiw, hib⟩ := case5Inv_of_eq P b d h10
    let d' : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w := ⟨(vs, bc), hdec⟩
    have ⟨hiw', hib'⟩ := case5Inv_of_ne P b d' hv10
    refine ⟨d', hiw.symm, hib.symm, Or.inl ⟨hv10, hv21, hvs3⟩,
      fun h ↦ h.elim (fun h' ↦ hv21 h'.2.1)
        (fun h' ↦ hnot5c_q (by dsimp only [d'] at h'; rw [hvs0'] at h'; exact h')),
      (ybPairInvariants_iff P b lam (-1) _ _).mpr hwin, ?_, ?_⟩
    · rw [hiw']; dsimp only [d']; rw [hvs0']
      exact patchWs3L_patchWs3L P pre.length hs1 rfl d.1.1 _ _ _ _ h10.symm (by rw [hw2, h10])
    · rw [hib']; dsimp only [d']; rw [hbc2]
      exact patchBb3L_patchBb3L pre.length hs1 rfl d.1.2 _ _ _ _ _ _ rfl hb1.symm hb2.symm
  · exact absurd (Or.inl ⟨h10, h21, h32⟩) hnot

omit [Nonempty ι] in
private lemma ybCase5_roundtrip (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (hc5 : IsYBCase5 P pre.length (by simp) d.1.1) (hin : case5InS P b α β γ d)
    (d' : DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w)
    (hws' : d'.1.1 = case5MapWs P b α β γ d) (hbb' : d'.1.2 = case5MapBb P b α β γ d)
    (d'' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (hws'' : d''.1.1 = case5MapWs P b β α γ d') (hbb'' : d''.1.2 = case5MapBb P b β α γ d') :
    d'' = d := by
  classical
  subst hγ
  have hl : (pre ++ [β, P.reflectionPerm α β, α] ++ suf).length =
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  have hs1 : pre.length + 3 ≤ (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  have hd := (isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2
  have hws := (isQuantumWalk_iff P b _ w d.1.1).mp hd.1
  set w₀ := d.1.1 ⟨pre.length, by omega⟩
  obtain ⟨hab, hc_eq, _, _, hr1, _, _, _, hm1, hm2, _, _⟩ := a2_local_roots P hcomm hαβ w₀
  obtain ⟨hL1_0, hL1_1, _⟩ := pre_triple_getElem (pre := pre) (suf := suf) α
    (P.reflectionPerm α β) β
  have hst0 := hws.2 ⟨pre.length, by omega⟩; have hst1 := hws.2 ⟨pre.length + 1, by omega⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hL1_0, hL1_1] at hst0 hst1
  have hbb_step : ∀ (t : Fin (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      d.1.1 t.succ ≠ d.1.1 t.castSucc → d.1.2 t = false :=
    fun t hne ↦ hd.2 t fun hm ↦ hne ((mem_staySimpleSet P b).mp hm).1
  have hnot3 := (a2_twoStep_triple P b hcomm hab w₀).1
  rw [← hc_eq] at hnot3
  have hm3' := (a2_local_roots P hcomm ((hcomm β α).trans hαβ) w₀).2.2.2.2.2.2.2.2.2.2.1
  rcases hc5 with ⟨h10, h21, h32⟩ | ⟨h10, h21, h32⟩ | ⟨h10, h21, h32⟩
  · have hnot5c : ¬ (d.1.1 ⟨pre.length + 1, by omega⟩ ≠ w₀ ∧
        d.1.1 ⟨pre.length + 2, by omega⟩ = d.1.1 ⟨pre.length + 1, by omega⟩ ∧
        d.1.1 ⟨pre.length + 3, by omega⟩ ≠ d.1.1 ⟨pre.length + 2, by omega⟩) := fun h ↦ h21 h.2.1
    obtain ⟨hw1, hq0⟩ := hst0.resolve_left h10
    obtain ⟨hw2, hq1⟩ := hst1.resolve_left h21
    rw [hw1, hr1, ← mul_ofIdx_inv_weylGroupToPerm P w₀ α] at hq1
    have ⟨hmw, hmb⟩ := case5Map_of_not5c P b d hnot5c
    have hws'_eq : d'.1.1 = patchWs3L P pre.length hl d.1.1 (ofIdx P β * w₀) (ofIdx P β * w₀) :=
      hws'.trans hmw
    have hbb'_eq : d'.1.2 =
        patchBb3L pre.length hl d.1.2 false (d.1.2 ⟨pre.length + 2, by omega⟩) false := by
      rw [hbb', hmb]; simp only [h10, ↓reduceIte]
    have ⟨hd0, hd1, hd2, hd3⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1
      (ofIdx P β * w₀) (ofIdx P β * w₀)
    have hd'0 : d'.1.1 ⟨pre.length, by simp⟩ = w₀ := by rw [hws'_eq]; exact hd0 (by simp)
    have hcond : d'.1.1 ⟨pre.length + 1, by simp⟩ ≠ d'.1.1 ⟨pre.length, by simp⟩ ∧
        d'.1.1 ⟨pre.length + 2, by simp⟩ = d'.1.1 ⟨pre.length + 1, by simp⟩ ∧
        d'.1.1 ⟨pre.length + 3, by simp⟩ ≠ d'.1.1 ⟨pre.length + 2, by simp⟩ := by
      rw [hws'_eq, hd0 (by simp), hd1 (by simp), hd2 (by simp), hd3 (by simp)]
      exact ⟨ne_ofIdx_mul P w₀, rfl, by rw [h32, hw2, hw1, hm1, ← hm3']; exact ne_ofIdx_mul P _⟩
    have h5a'' : QBGEdge P b (d'.1.1 ⟨pre.length, by simp⟩)
        (posRootAbs P b (P.weylGroupToPerm (d'.1.1 ⟨pre.length, by simp⟩)⁻¹ α)) ∧
        QBGEdge P b (d'.1.1 ⟨pre.length, by simp⟩ *
            ofIdx P (P.weylGroupToPerm (d'.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
          (posRootAbs P b (P.weylGroupToPerm (d'.1.1 ⟨pre.length, by simp⟩)⁻¹ β)) := by
      rw [hd'0]; exact ⟨hq0, hq1⟩
    have ⟨hmw'', hmb''⟩ := case5Map_of_5c_5a P b d' hcond h5a''
    have hbd'1 : d'.1.2 ⟨pre.length + 1, by simp⟩ = d.1.2 ⟨pre.length + 2, by omega⟩ := by
      rw [hbb'_eq]; exact (patchBb3L_eq_of_eq pre.length hl d.1.2 false _ false).2.1 (by simp)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hws'', hmw'', hd'0, hws'_eq]
      exact patchWs3L_patchWs3L P pre.length hs1 hl d.1.1 _ _ _ _ hw1.symm (by rw [hw2, hw1])
    · rw [hbb'', hmb'', hbd'1, hbb'_eq]
      exact patchBb3L_patchBb3L pre.length hs1 hl d.1.2 _ _ _ _ _ _
        (hbb_step ⟨pre.length, by omega⟩ h10).symm
        (hbb_step ⟨pre.length + 1, by omega⟩ h21).symm rfl
  · have hnot5c : ¬ (d.1.1 ⟨pre.length + 1, by omega⟩ ≠ w₀ ∧
        d.1.1 ⟨pre.length + 2, by omega⟩ = d.1.1 ⟨pre.length + 1, by omega⟩ ∧
        d.1.1 ⟨pre.length + 3, by omega⟩ ≠ d.1.1 ⟨pre.length + 2, by omega⟩) := fun h ↦ h.1 h10
    have h5c := hin.resolve_left hnot5c
    obtain ⟨hw2, hw3, hq1, hq2⟩ := case5b_edges P b hcomm hαβ d h10 h21 h32
    have hnot5a : ¬ (QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α)) ∧
        QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ α))
          (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β))) := fun h ↦ hnot3 ⟨h, ⟨hq1, hq2⟩, h5c⟩
    have ⟨hmw, hmb⟩ := case5Map_of_not5c P b d hnot5c
    have hws'_eq : d'.1.1 = patchWs3L P pre.length hl d.1.1 (ofIdx P β * w₀) (ofIdx P β * w₀) :=
      hws'.trans hmw
    have hbb'_eq : d'.1.2 =
        patchBb3L pre.length hl d.1.2 false (d.1.2 ⟨pre.length, by omega⟩) false := by
      rw [hbb', hmb]; simp only [h10, ↓reduceIte]
    have ⟨hd0, hd1, hd2, hd3⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1
      (ofIdx P β * w₀) (ofIdx P β * w₀)
    have hd'0 : d'.1.1 ⟨pre.length, by simp⟩ = w₀ := by rw [hws'_eq]; exact hd0 (by simp)
    have hcond : d'.1.1 ⟨pre.length + 1, by simp⟩ ≠ d'.1.1 ⟨pre.length, by simp⟩ ∧
        d'.1.1 ⟨pre.length + 2, by simp⟩ = d'.1.1 ⟨pre.length + 1, by simp⟩ ∧
        d'.1.1 ⟨pre.length + 3, by simp⟩ ≠ d'.1.1 ⟨pre.length + 2, by simp⟩ := by
      rw [hws'_eq, hd0 (by simp), hd1 (by simp), hd2 (by simp), hd3 (by simp)]
      exact ⟨ne_ofIdx_mul P w₀, rfl, by rw [hw3, hw2, h10, hm2, ← hm3']; exact ne_ofIdx_mul P _⟩
    have hnot5a'' : ¬ (QBGEdge P b (d'.1.1 ⟨pre.length, by simp⟩)
        (posRootAbs P b (P.weylGroupToPerm (d'.1.1 ⟨pre.length, by simp⟩)⁻¹ α)) ∧
        QBGEdge P b (d'.1.1 ⟨pre.length, by simp⟩ *
            ofIdx P (P.weylGroupToPerm (d'.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
          (posRootAbs P b (P.weylGroupToPerm (d'.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) := by
      rw [hd'0]; exact hnot5a
    have ⟨hmw'', hmb''⟩ := case5Map_of_5c_5b P b d' hcond hnot5a''
    have hbd'1 : d'.1.2 ⟨pre.length + 1, by simp⟩ = d.1.2 ⟨pre.length, by omega⟩ := by
      rw [hbb'_eq]; exact (patchBb3L_eq_of_eq pre.length hl d.1.2 false _ false).2.1 (by simp)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hws'', hmw'', hd'0, hws'_eq]
      exact patchWs3L_patchWs3L P pre.length hs1 hl d.1.1 _ _ _ _ h10.symm (by rw [hw2, h10])
    · rw [hbb'', hmb'', hbd'1, hbb'_eq]
      exact patchBb3L_patchBb3L pre.length hs1 hl d.1.2 _ _ _ _ _ _ rfl
        (hbb_step ⟨pre.length + 1, by omega⟩ h21).symm
        (hbb_step ⟨pre.length + 2, by omega⟩ h32).symm
  · have his5c : d.1.1 ⟨pre.length + 1, by omega⟩ ≠ w₀ ∧
        d.1.1 ⟨pre.length + 2, by omega⟩ = d.1.1 ⟨pre.length + 1, by omega⟩ ∧
        d.1.1 ⟨pre.length + 3, by omega⟩ ≠ d.1.1 ⟨pre.length + 2, by omega⟩ := ⟨h10, h21, h32⟩
    obtain ⟨hw1, _⟩ := hst0.resolve_left h10
    by_cases h5a' : QBGEdge P b w₀ (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ β)) ∧
        QBGEdge P b (w₀ * ofIdx P (P.weylGroupToPerm w₀⁻¹ β))
          (posRootAbs P b (P.weylGroupToPerm w₀⁻¹ α))
    · have ⟨hmw, hmb⟩ := case5Map_of_5c_5a P b d his5c h5a'
      have hws'_eq : d'.1.1 = patchWs3L P pre.length hl d.1.1 (ofIdx P β * w₀)
          (ofIdx P (P.reflectionPerm α β) * (ofIdx P β * w₀)) := hws'.trans hmw
      have hbb'_eq : d'.1.2 = patchBb3L pre.length hl d.1.2 false false
          (d.1.2 ⟨pre.length + 1, by omega⟩) := hbb'.trans hmb
      have ⟨hd0, hd1, hd2, _⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1
        (ofIdx P β * w₀) (ofIdx P (P.reflectionPerm α β) * (ofIdx P β * w₀))
      have hd'0 : d'.1.1 ⟨pre.length, by simp⟩ = w₀ := by rw [hws'_eq]; exact hd0 (by simp)
      have hnot5c' : ¬ (d'.1.1 ⟨pre.length + 1, by simp⟩ ≠ d'.1.1 ⟨pre.length, by simp⟩ ∧
          d'.1.1 ⟨pre.length + 2, by simp⟩ = d'.1.1 ⟨pre.length + 1, by simp⟩ ∧
          d'.1.1 ⟨pre.length + 3, by simp⟩ ≠ d'.1.1 ⟨pre.length + 2, by simp⟩) := fun h ↦ by
        have h2 := h.2.1; rw [hws'_eq, hd1 (by simp), hd2 (by simp)] at h2
        exact ne_ofIdx_mul P (ofIdx P β * w₀) h2
      have hne10' : d'.1.1 ⟨pre.length + 1, by simp⟩ ≠ d'.1.1 ⟨pre.length, by simp⟩ := by
        rw [hws'_eq, hd0 (by simp), hd1 (by simp)]; exact ne_ofIdx_mul P w₀
      have hbd'2 : d'.1.2 ⟨pre.length + 2, by simp⟩ = d.1.2 ⟨pre.length + 1, by omega⟩ := by
        rw [hbb'_eq]; exact (patchBb3L_eq_of_eq pre.length hl d.1.2 false false _).2.2 (by simp)
      have ⟨hmw'', hmb''⟩ := case5Map_of_not5c P b d' hnot5c'
      refine Subtype.ext (Prod.ext ?_ ?_)
      · rw [hws'', hmw'', hd'0, hws'_eq]
        exact patchWs3L_patchWs3L P pre.length hs1 hl d.1.1 _ _ _ _ hw1.symm (by rw [h21, hw1])
      · rw [hbb'', hmb'']; simp only [hne10', ↓reduceIte, hbd'2, hbb'_eq]
        exact patchBb3L_patchBb3L pre.length hs1 hl d.1.2 _ _ _ _ _ _
          (hbb_step ⟨pre.length, by omega⟩ h10).symm rfl
          (hbb_step ⟨pre.length + 2, by omega⟩ h32).symm
    · have ⟨hmw, hmb⟩ := case5Map_of_5c_5b P b d his5c h5a'
      have hws'_eq : d'.1.1 =
          patchWs3L P pre.length hl d.1.1 w₀ (ofIdx P (P.reflectionPerm α β) * w₀) := hws'.trans hmw
      have hbb'_eq : d'.1.2 = patchBb3L pre.length hl d.1.2
          (d.1.2 ⟨pre.length + 1, by omega⟩) false false := hbb'.trans hmb
      have ⟨hd0, hd1, _, _⟩ := patchWs3L_eq_of_eq P pre.length hl d.1.1 w₀
        (ofIdx P (P.reflectionPerm α β) * w₀)
      have hd'0 : d'.1.1 ⟨pre.length, by simp⟩ = w₀ := by rw [hws'_eq]; exact hd0 (by simp)
      have hnot5c' : ¬ (d'.1.1 ⟨pre.length + 1, by simp⟩ ≠ d'.1.1 ⟨pre.length, by simp⟩ ∧
          d'.1.1 ⟨pre.length + 2, by simp⟩ = d'.1.1 ⟨pre.length + 1, by simp⟩ ∧
          d'.1.1 ⟨pre.length + 3, by simp⟩ ≠ d'.1.1 ⟨pre.length + 2, by simp⟩) := fun h ↦ by
        have h1 := h.1; rw [hws'_eq, hd0 (by simp), hd1 (by simp)] at h1; exact h1 rfl
      have heq10' : d'.1.1 ⟨pre.length + 1, by simp⟩ = d'.1.1 ⟨pre.length, by simp⟩ := by
        rw [hws'_eq, hd0 (by simp), hd1 (by simp)]
      have hbd'0 : d'.1.2 ⟨pre.length, by simp⟩ = d.1.2 ⟨pre.length + 1, by omega⟩ := by
        rw [hbb'_eq]; exact (patchBb3L_eq_of_eq pre.length hl d.1.2 _ false false).1 (by simp)
      have ⟨hmw'', hmb''⟩ := case5Map_of_not5c P b d' hnot5c'
      refine Subtype.ext (Prod.ext ?_ ?_)
      · rw [hws'', hmw'', hd'0, hws'_eq]
        exact patchWs3L_patchWs3L P pre.length hs1 hl d.1.1 _ _ _ _ hw1.symm (by rw [h21, hw1])
      · rw [hbb'', hmb'']; simp only [heq10', ↓reduceIte, hbd'0, hbb'_eq]
        exact patchBb3L_patchBb3L pre.length hs1 hl d.1.2 _ _ _ _ _ _
          (hbb_step ⟨pre.length, by omega⟩ h10).symm rfl
          (hbb_step ⟨pre.length + 2, by omega⟩ h32).symm

/-- **Type-$A_2$ Case 5 bijection and sign-reversing involutions**: on a simply-laced root system,
the Case 5 decorated walks along `Γ = pre ++ [α, s_α(β), β] ++ suf` and
`Ξ = pre ++ [β, s_α(β), α] ++ suf` decompose into a sign-preserving bijection on `S₁ ≃ S₂` and
fixed-point-free sign-reversing involutions on `S₁ᶜ` and `S₂ᶜ`, preserving all walk invariants
(`walkEnd`, `qwt`, `qwtCoroot`, `walkWt`, `walkDeg`). -/
theorem ybCase5_exists_bij_and_involutions [P.IsIrreducible] [Archimedean R]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup) :
    let γ := P.reflectionPerm α β
    let L₁ := pre ++ [α, γ, β] ++ suf; let L₂ := pre ++ [β, γ, α] ++ suf
    let C₁ := {d : DecoratedWalk P b L₁ w // IsYBCase5 P pre.length (by simp [L₁]) d.1.1}
    let C₂ := {d : DecoratedWalk P b L₂ w // IsYBCase5 P pre.length (by simp [L₂]) d.1.1}
    ∃ (S₁ : Set C₁) (S₂ : Set C₂) (e : S₁ ≃ S₂) (f₁ : ↑S₁ᶜ → ↑S₁ᶜ) (f₂ : ↑S₂ᶜ → ↑S₂ᶜ),
      (∀ x : S₁, YBPairInvariants P b lam 1 x.1.1 (e x).1.1) ∧
      (∀ x : ↑S₁ᶜ, f₁ (f₁ x) = x ∧ f₁ x ≠ x ∧ YBPairInvariants P b lam (-1) x.1.1 (f₁ x).1.1) ∧
      (∀ y : ↑S₂ᶜ, f₂ (f₂ y) = y ∧ f₂ y ≠ y ∧ YBPairInvariants P b lam (-1) y.1.1 (f₂ y).1.1) := by
  classical
  dsimp only
  let γ := P.reflectionPerm α β
  let L₁ := pre ++ [α, γ, β] ++ suf; let L₂ := pre ++ [β, γ, α] ++ suf; let s := pre.length
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγs : P.reflectionPerm β α = γ :=
    (TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ).symm
  obtain ⟨hcolO, hcolS, hcolS2, hcolM1, hcolMidEq⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  have hcolM2 : (AlcovePath.alcoveStepCoLevels P b lam L₂)[s + 1]'(by simp [L₂, s]) =
      (AlcovePath.alcoveStepCoLevels P b lam L₂)[s]'(by simp [L₂, s]) +
      (AlcovePath.alcoveStepCoLevels P b lam L₂)[s + 2]'(by simp [L₂, s]) := by
    rw [hcolMidEq, hcolM1, hcolS, hcolS2, add_comm]
  have hcolO' : ∀ t (ht : t < L₂.length), (t < s ∨ s + 3 ≤ t) →
      (AlcovePath.alcoveStepCoLevels P b lam L₁)[t]'(by simp [L₁, L₂] at ht ⊢; omega) =
      (AlcovePath.alcoveStepCoLevels P b lam L₂)[t]'(by simp [ht]) := fun t ht ho ↦
    (hcolO t (by simp [L₂] at ht ⊢; omega) ho).symm
  have hH1_bij := ybCase5_map P b hcomm hlam hαβ rfl hcolM1 hcolM2 hcolS hcolS2 hcolO w
  have hH1_inv := ybCase5_inv P b hcomm hlam hαβ rfl hcolM1 w
  have hH2_bij :=
    ybCase5_map P b hcomm hlam hβα hγs.symm hcolM2 hcolM1 hcolS2.symm hcolS.symm hcolO' w
  have hH2_inv := ybCase5_inv P b hcomm hlam hβα hγs.symm hcolM2 w
  let C₁ := {d : DecoratedWalk P b L₁ w // IsYBCase5 P s (by simp [L₁, s]) d.1.1}
  let C₂ := {d : DecoratedWalk P b L₂ w // IsYBCase5 P s (by simp [L₂, s]) d.1.1}
  let S₁ : Set C₁ := {x | case5InS P b α β γ x.1}
  let S₂ : Set C₂ := {y | case5InS P b β α γ y.1}
  let toF : S₁ → S₂ := fun x ↦
    let h := Classical.choose_spec (hH1_bij x.1.1 x.1.2 x.2)
    ⟨⟨Classical.choose (hH1_bij x.1.1 x.1.2 x.2), h.2.2.1⟩, h.2.2.2.1⟩
  let invF : S₂ → S₁ := fun y ↦
    let h := Classical.choose_spec (hH2_bij y.1.1 y.1.2 y.2)
    ⟨⟨Classical.choose (hH2_bij y.1.1 y.1.2 y.2), h.2.2.1⟩, h.2.2.2.1⟩
  let f₁ : ↑S₁ᶜ → ↑S₁ᶜ := fun x ↦
    let h := Classical.choose_spec (hH1_inv x.1.1 x.1.2 x.2)
    ⟨⟨Classical.choose (hH1_inv x.1.1 x.1.2 x.2), h.2.2.1⟩, h.2.2.2.1⟩
  let f₂ : ↑S₂ᶜ → ↑S₂ᶜ := fun y ↦
    let h := Classical.choose_spec (hH2_inv y.1.1 y.1.2 y.2)
    ⟨⟨Classical.choose (hH2_inv y.1.1 y.1.2 y.2), h.2.2.1⟩, h.2.2.2.1⟩
  have hne_sign : ∀ {L : List ι} {d₁ d₂ : DecoratedWalk P b L w},
      YBPairInvariants P b lam (-1) d₁ d₂ → d₂ ≠ d₁ := by
    intro L d₁ d₂ hinv heq
    have hs := ((ybPairInvariants_iff P b lam (-1) _ _).mp hinv).1; rw [heq] at hs
    have h1 := walkSign_eq_one_or_neg_one P b _ d₁.1.1 d₁.1.2
    omega
  refine ⟨S₁, S₂, ⟨toF, invF, fun x ↦ ?_, fun y ↦ ?_⟩, f₁, f₂,
    fun x ↦ (Classical.choose_spec (hH1_bij x.1.1 x.1.2 x.2)).2.2.2.2,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx1 := Classical.choose_spec (hH1_bij x.1.1 x.1.2 x.2)
    have hx2 := Classical.choose_spec (hH2_bij (toF x).1.1 (toF x).1.2 (toF x).2)
    exact Subtype.ext (Subtype.ext (ybCase5_roundtrip P b hcomm hαβ rfl x.1.1 x.1.2 x.2
      (toF x).1 hx1.1 hx1.2.1 (invF (toF x)).1 hx2.1 hx2.2.1))
  · have hy1 := Classical.choose_spec (hH2_bij y.1.1 y.1.2 y.2)
    have hy2 := Classical.choose_spec (hH1_bij (invF y).1.1 (invF y).1.2 (invF y).2)
    exact Subtype.ext (Subtype.ext (ybCase5_roundtrip P b hcomm hβα hγs.symm y.1.1 y.1.2 y.2
      (invF y).1 hy1.1 hy1.2.1 (toF (invF y)).1 hy2.1 hy2.2.1))
  · have hx1 := Classical.choose_spec (hH1_inv x.1.1 x.1.2 x.2)
    have hx2 := Classical.choose_spec (hH1_inv (f₁ x).1.1 (f₁ x).1.2 (f₁ x).2)
    refine ⟨Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (hx2.1.trans hx1.2.2.2.2.2.1)
      (hx2.2.1.trans hx1.2.2.2.2.2.2)))),
      fun h ↦ hne_sign hx1.2.2.2.2.1 (congrArg (fun z : ↑S₁ᶜ ↦ z.1.1) h), hx1.2.2.2.2.1⟩
  · have hy1 := Classical.choose_spec (hH2_inv y.1.1 y.1.2 y.2)
    have hy2 := Classical.choose_spec (hH2_inv (f₂ y).1.1 (f₂ y).1.2 (f₂ y).2)
    refine ⟨Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (hy2.1.trans hy1.2.2.2.2.2.1)
      (hy2.2.1.trans hy1.2.2.2.2.2.2)))),
      fun h ↦ hne_sign hy1.2.2.2.2.1 (congrArg (fun z : ↑S₂ᶜ ↦ z.1.1) h), hy1.2.2.2.2.1⟩

/-- **Type-$A_2$ Case 5 sum equality**: the sums of `walkTerm` over Case 5 decorated walks along
`pre ++ [α, s_α(β), β] ++ suf` and `pre ++ [β, s_α(β), α] ++ suf` are equal. -/
theorem sum_walkTerm_ybCase5_eq [P.IsRootSystem] [P.IsIrreducible] [Archimedean R]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup) :
    let γ := P.reflectionPerm α β
    let L₁ := pre ++ [α, γ, β] ++ suf; let L₂ := pre ++ [β, γ, α] ++ suf
    (∑ d ∈ @Finset.filter (DecoratedWalk P b L₁ w)
        (fun d ↦ IsYBCase5 P pre.length (by simp [L₁]) d.1.1) (Classical.decPred _) Finset.univ,
      walkTerm P b lam hlam L₁ w d) =
    (∑ d ∈ @Finset.filter (DecoratedWalk P b L₂ w)
        (fun d ↦ IsYBCase5 P pre.length (by simp [L₂]) d.1.1) (Classical.decPred _) Finset.univ,
      walkTerm P b lam hlam L₂ w d) := by
  obtain ⟨S₁, S₂, e, f₁, f₂, he, hf₁, hf₂⟩ :=
    ybCase5_exists_bij_and_involutions P b hcomm hlam hαβ hΓ w
  exact @sum_filter_eq_of_bij_and_involutions _ _ _ _ _ _ _ _ _ _ _ P _ _ _ _ b _ _ hlam _ _ w
    _ _ (Classical.decPred _) (Classical.decPred _) S₁ S₂ e f₁ f₂ he hf₁ hf₂

end Case5

end RootPairing.SemiInfiniteFlag
