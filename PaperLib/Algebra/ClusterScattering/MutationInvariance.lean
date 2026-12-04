module

public import PaperLib.Algebra.ClusterScattering.MutationPullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutation Invariance of the Canonical Cluster Scattering Diagram

We show that `mutatedEval` defines a consistent scattering diagram for
`B' = squareMatrixMutation B₀ k` at degree `L'`, hence equals `canonicalDiagram hB' hU' L'` by
uniqueness.

## Main declarations

- `TauCeti.canonicalDiagram_mut_pos`: evaluation of `canonicalDiagram hB' hU' L'` on chambers in
  `H_{e_k}^+(B')` via `mutGroupNeg` and `mutDualNegQ`.
- `TauCeti.canonicalDiagram_mut_neg`: evaluation of `canonicalDiagram hB' hU' L'` on chambers in
  `H_{e_k}^-(B')` via `mutGroupPos` and `mutDualPosQ`.
-/

namespace TauCeti

section MutationInvarianceSection

private theorem inCone_empty_of_chamber {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} (σ : Chamber A d) : InCone A d ∅ σ := by
  obtain ⟨q, hq⟩ := exists_inChamber_of_chamber σ
  exact ⟨q, hq, fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩

/-! ### 4. Verification of `eval_pos` and `wall_mem` -/

private theorem mutatedEval_posChamber {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L') :
    mutatedEval hB₀ hU k L' hL'
        (posChamber (primVecs I L') d hB₀.pos primVecs_ne_zero) = 1 := by
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let q₀ : I → ℚ := fun i ↦ if i = k then 0 else 1
  have hq₀_pos : ∀ a ∈ (primVecs I L).erase (Pi.single k 1), 0 < dotQ d a q₀ := by
    intro a ha
    obtain ⟨hne, haA⟩ := Finset.mem_erase.mp ha
    obtain ⟨j, hjk, haj⟩ := exists_ne_coord_pos_of_isPrimVec_ne_single
      (primVecs_isPrimVec a haA) hne
    rw [dotQ_def]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · have hdi : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast hB₀.pos i
      have hqi : (0 : ℚ) ≤ q₀ i := by simp only [q₀]; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg hdi.le (Nat.cast_nonneg _)) hqi
    · have hdj : (0 : ℚ) < (d j : ℚ) := by exact_mod_cast hB₀.pos j
      have hajQ : (0 : ℚ) < (a j : ℚ) := by exact_mod_cast haj
      simp only [q₀, hjk, ↓reduceIte, mul_one]; exact mul_pos hdj hajQ
  obtain ⟨t₁, ht₁, hbd₁⟩ := exists_small_pos_for_bounds ((primVecs I L).erase (Pi.single k 1))
    (fun a ↦ dotQ d a q₀) (fun a ↦ (d k : ℚ) * (a k : ℚ)) hq₀_pos
  obtain ⟨t₂, ht₂, hbd₂⟩ := exists_small_pos_for_bounds (Finset.univ : Finset I)
    (fun _ ↦ (1 : ℚ)) (fun j ↦ (((-B₀ j k)⁺ : ℤ) : ℚ)) (fun _ _ ↦ zero_lt_one)
  let t : ℚ := min t₁ t₂
  have ht : 0 < t := lt_min ht₁ ht₂
  let q : I → ℚ := fun i ↦ if i = k then -t else 1
  let q' : I → ℚ := mutDualNegQ B₀ k q
  have hq'_pos : ∀ j : I, 0 < q' j := fun j ↦ by
    by_cases hj : j = k
    · rw [hj]; simp [q', q, ht]
    · simp only [q', mutDualNegQ_apply, hj, ↓reduceIte, q]
      have h2 := hbd₂ j (Finset.mem_univ j)
      have hnn : (0 : ℚ) ≤ (((-B₀ j k)⁺ : ℤ) : ℚ) := by exact_mod_cast posPart_nonneg (-B₀ j k)
      rw [abs_of_nonneg hnn] at h2
      have hle : t ≤ t₂ := min_le_right _ _
      nlinarith
  have hq'_in : InChamber (primVecs I L') d
      (posChamber (primVecs I L') d hB₀.pos primVecs_ne_zero) q' := fun a' ha' ↦ by
    rw [posChamber_sign hB₀.pos primVecs_ne_zero ha']; simp only [↓reduceIte]
    exact dotQ_pos_of_pos_coords hB₀.pos (primVecs_ne_zero a' ha') hq'_pos
  have hq_eq : mutDualNegQ B₀ k q' = q := mutDualNegQ_involutive B₀ k q
  have hq_ek : dotQ d (Pi.single k 1) q < 0 := by
    rw [dotQ_single]; simp only [q, ↓reduceIte]
    have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
    nlinarith
  have hq_other : ∀ a ∈ (primVecs I L).erase (Pi.single k 1), 0 < dotQ d a q := fun a ha ↦ by
    have h1 := hbd₁ a ha
    have hle : t ≤ t₁ := min_le_left _ _
    have hnn : (0 : ℚ) ≤ (d k : ℚ) * (a k : ℚ) :=
      mul_nonneg (by exact_mod_cast (hB₀.pos k).le) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hnn] at h1
    have hsplit : dotQ d a q = dotQ d a q₀ - t * ((d k : ℚ) * (a k : ℚ)) := by
      rw [dotQ_def, dotQ_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ i ∈ Finset.univ.erase k, (d i : ℚ) * (a i : ℚ) * q i =
          ∑ i ∈ Finset.univ.erase k, (d i : ℚ) * (a i : ℚ) * q₀ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [q, q₀, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp only [q, q₀, ↓reduceIte]; ring
    rw [hsplit]; nlinarith
  have hq_ne : ∀ a ∈ primVecs I L, dotQ d a (mutDualNegQ B₀ k q') ≠ 0 := fun a ha ↦ by
    rw [hq_eq]
    by_cases hek : a = Pi.single k 1
    · rw [hek]; exact hq_ek.ne
    · exact (hq_other a (Finset.mem_erase.mpr ⟨hek, ha⟩)).ne'
  have hpos_ek : (posChamber (primVecs I L') d hB₀.pos primVecs_ne_zero).sign (Pi.single k 1) =
      true := posChamber_sign hB₀.pos primVecs_ne_zero (single_mem_primVecs hL' k)
  rw [mutatedEval_eq_neg hB₀ hU k hL' hpos_ek hq'_in hq_ne]
  have hadj : Adjacent (primVecs I L) d (Pi.single k 1)
      (posChamber (primVecs I L) d hB₀.pos primVecs_ne_zero)
      (chamberOfPoint (primVecs I L) d hq_ne) := by
    refine ⟨single_mem_primVecs hL k,
      posChamber_sign hB₀.pos primVecs_ne_zero (single_mem_primVecs hL k),
      pullback_neg_sign_ek hL' hpos_ek hq'_in hq_ne, fun a ha hne ↦ ?_⟩
    rw [posChamber_sign hB₀.pos primVecs_ne_zero ha, chamberOfPoint_sign hq_ne ha, hq_eq]
    simp [hq_other a (Finset.mem_erase.mpr ⟨hne, ha⟩)]
  have heval := diagram_initWall_eq (canonicalDiagram hB₀ hU L) hL k hadj
  rw [(canonicalDiagram hB₀ hU L).eval_pos, inv_one, one_mul] at heval
  have hsub : (⟨(initWallElem hB₀ hU L k)⁻¹ *
        (canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq_ne),
      canonicalDiagram_mem_boundedNeg hB₀ hU k hL
        (pullback_neg_sign_ek hL' hpos_ek hq'_in hq_ne)⟩ :
      boundedNegSubgroup (L := L) hB₀ hU k) = 1 := by
    apply Subtype.ext; dsimp only; rw [heval, inv_mul_cancel]; rfl
  rw [hsub, map_one]

private theorem mutatedEval_crossing_ek {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d (Pi.single k 1) σ'₁ σ'₂) :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ =
      initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' k := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let D := canonicalDiagram hB₀ hU L
  obtain ⟨q'₀, _, hq'₀_ek, hq'₀_other⟩ := exists_wall_point_of_adjacent hadj
    (inCone_empty_of_chamber σ'₁) (inCone_empty_of_chamber σ'₂)
  let P := ((primVecs I L').erase (Pi.single k 1)).image toRatVec
  let T := ((primVecs I L).erase (Pi.single k 1)).image toRatVec
  obtain ⟨p₀, hp₀_ek, hp₀_P, hp₀_T⟩ := exists_wall_point_avoiding hB₀.pos
    (primVecs_ne_zero _ (single_mem_primVecs hL' k)) hq'₀_ek P T
    (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨b', hb', rfl⟩
      obtain ⟨hne, hb'A⟩ := Finset.mem_erase.mp hb'
      have h := hq'₀_other b' hb'A hne
      rw [weightedDotQ_toRatVec]
      cases hs : σ'₁.sign b' <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      · exact h.ne
      · exact h.ne')
    (fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
      obtain ⟨hne, hbA⟩ := Finset.mem_erase.mp hb
      exact toRatVec_ne_smul_of_prim (primVecs_isPrimVec _ (single_mem_primVecs hL k))
        (primVecs_isPrimVec b hbA) hne)
  have hp₀_k : p₀ k = 0 := by
    rw [dotQ_single] at hp₀_ek
    exact (mul_eq_zero.mp hp₀_ek).resolve_left (by exact_mod_cast (hB₀.pos k).ne')
  have hp₀_other' : ∀ b' ∈ (primVecs I L').erase (Pi.single k 1),
      if σ'₁.sign b' then 0 < dotQ d b' p₀ else dotQ d b' p₀ < 0 := fun b' hb' ↦ by
    obtain ⟨hne, hb'A⟩ := Finset.mem_erase.mp hb'
    have h := hq'₀_other b' hb'A hne
    have hp := hp₀_P (toRatVec b') (Finset.mem_image.mpr ⟨b', hb', rfl⟩)
    rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hp
    cases hs : σ'₁.sign b' <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact hp.2 h
    · exact hp.1 h
  have hp₀_neL : ∀ b ∈ (primVecs I L).erase (Pi.single k 1), dotQ d b p₀ ≠ 0 := fun b hb ↦ by
    rw [← weightedDotQ_toRatVec]; exact hp₀_T (toRatVec b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  let Q := P ∪ ((primVecs I L).erase (Pi.single k 1)).image
      (fun b ↦ fun i ↦ (mutPrimalNeg B₀ k (toIntVec b) i : ℚ)) ∪
    ((primVecs I L).erase (Pi.single k 1)).image
      (fun b ↦ fun i ↦ (mutPrimalPos B₀ k (toIntVec b) i : ℚ))
  have hQ : ∀ t ∈ Q, weightedDotQ d t p₀ ≠ 0 := fun t ht ↦ by
    rcases Finset.mem_union.mp ht with ht1 | ht3
    · rcases Finset.mem_union.mp ht1 with htP | ht2
      · rcases Finset.mem_image.mp htP with ⟨b', hb', rfl⟩
        have h := hp₀_other' b' hb'; rw [weightedDotQ_toRatVec]
        cases hs : σ'₁.sign b' <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        · exact h.ne
        · exact h.ne'
      · rcases Finset.mem_image.mp ht2 with ⟨b, hb, rfl⟩
        rw [weightedDotQ_mutPrimalNeg_nat hB₀ k, mutDualNegQ_eq_self_of_zero B₀ k hp₀_k]
        exact hp₀_neL b hb
    · rcases Finset.mem_image.mp ht3 with ⟨b, hb, rfl⟩
      rw [weightedDotQ_mutPrimalPos_nat hB₀ k, mutDualPosQ_eq_self_of_zero B₀ k hp₀_k]
      exact hp₀_neL b hb
  obtain ⟨q'₁, q'₂, hq'₁_ek, hq'₂_ek, hstr⟩ := exists_wall_straddle hB₀.pos
    (primVecs_ne_zero _ (single_mem_primVecs hL' k)) hp₀_ek Q hQ
  have hq'₁_in : InChamber (primVecs I L') d σ'₁ q'₁ := fun b' hb' ↦ by
    by_cases hek : b' = Pi.single k 1
    · rw [hek]; simp only [hadj.2.1, ↓reduceIte]; exact hq'₁_ek
    · have h := hp₀_other' b' (Finset.mem_erase.mpr ⟨hek, hb'⟩)
      have hs := hstr (toRatVec b') (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b', Finset.mem_erase.mpr ⟨hek, hb'⟩, rfl⟩)))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      cases hsign : σ'₁.sign b' <;> simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact (hs.2 h).1
      · exact (hs.1 h).1
  have hq'₂_in : InChamber (primVecs I L') d σ'₂ q'₂ := fun b' hb' ↦ by
    by_cases hek : b' = Pi.single k 1
    · rw [hek]; simp only [hadj.2.2.1, Bool.false_eq_true, ↓reduceIte]; exact hq'₂_ek
    · rw [← hadj.2.2.2 b' hb' hek]
      have h := hp₀_other' b' (Finset.mem_erase.mpr ⟨hek, hb'⟩)
      have hs := hstr (toRatVec b') (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b', Finset.mem_erase.mpr ⟨hek, hb'⟩, rfl⟩)))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      cases hsign : σ'₁.sign b' <;> simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact (hs.2 h).2
      · exact (hs.1 h).2
  have hq₁_other : ∀ b ∈ (primVecs I L).erase (Pi.single k 1),
      (0 < dotQ d b p₀ → 0 < dotQ d b (mutDualNegQ B₀ k q'₁)) ∧
      (dotQ d b p₀ < 0 → dotQ d b (mutDualNegQ B₀ k q'₁) < 0) := fun b hb ↦ by
    have hs := hstr _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)))
    rw [weightedDotQ_mutPrimalNeg_nat hB₀ k, weightedDotQ_mutPrimalNeg_nat hB₀ k,
      weightedDotQ_mutPrimalNeg_nat hB₀ k, mutDualNegQ_eq_self_of_zero B₀ k hp₀_k] at hs
    exact ⟨fun h ↦ (hs.1 h).1, fun h ↦ (hs.2 h).1⟩
  have hq₂_other : ∀ b ∈ (primVecs I L).erase (Pi.single k 1),
      (0 < dotQ d b p₀ → 0 < dotQ d b (mutDualPosQ B₀ k q'₂)) ∧
      (dotQ d b p₀ < 0 → dotQ d b (mutDualPosQ B₀ k q'₂) < 0) := fun b hb ↦ by
    have hs := hstr _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
    rw [weightedDotQ_mutPrimalPos_nat hB₀ k, weightedDotQ_mutPrimalPos_nat hB₀ k,
      weightedDotQ_mutPrimalPos_nat hB₀ k, mutDualPosQ_eq_self_of_zero B₀ k hp₀_k] at hs
    exact ⟨fun h ↦ (hs.1 h).2, fun h ↦ (hs.2 h).2⟩
  have hq₁_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualNegQ B₀ k q'₁) ≠ 0 := fun b hb ↦ by
    by_cases hek : b = Pi.single k 1
    · rw [hek, dotQ_single_mutDualNegQ]; linarith
    · have hb' := Finset.mem_erase.mpr ⟨hek, hb⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq₁_other b hb').2 h).ne
      · exact ((hq₁_other b hb').1 h).ne'
  have hq₂_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualPosQ B₀ k q'₂) ≠ 0 := fun b hb ↦ by
    by_cases hek : b = Pi.single k 1
    · rw [hek, dotQ_single_mutDualPosQ]; linarith
    · have hb' := Finset.mem_erase.mpr ⟨hek, hb⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq₂_other b hb').2 h).ne
      · exact ((hq₂_other b hb').1 h).ne'
  let σ₁ := chamberOfPoint (primVecs I L) d hq₁_ne
  let σ₂ := chamberOfPoint (primVecs I L) d hq₂_ne
  have hadjL : Adjacent (primVecs I L) d (Pi.single k 1) σ₂ σ₁ := by
    refine ⟨single_mem_primVecs hL k,
      pullback_pos_sign_ek hL' hadj.2.2.1 hq'₂_in hq₂_ne,
      pullback_neg_sign_ek hL' hadj.2.1 hq'₁_in hq₁_ne, fun b hb hne ↦ ?_⟩
    rw [chamberOfPoint_sign hq₂_ne hb, chamberOfPoint_sign hq₁_ne hb]
    have hb' := Finset.mem_erase.mpr ⟨hne, hb⟩
    rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
    · simp [not_lt.mpr ((hq₂_other b hb').2 h).le, not_lt.mpr ((hq₁_other b hb').2 h).le]
    · simp [(hq₂_other b hb').1 h, (hq₁_other b hb').1 h]
  have hD₁ : D.eval σ₁ = D.eval σ₂ * initWallElem hB₀ hU L k := by
    rw [← diagram_initWall_eq D hL k hadjL]; group
  have hhPos : D.eval σ₂ ∈ boundedPosSubgroup hB₀ hU k :=
    canonicalDiagram_mem_boundedPos hB₀ hU k hL hadjL.2.1
  have hhNeg : (initWallElem hB₀ hU L k)⁻¹ * D.eval σ₂ * initWallElem hB₀ hU L k ∈
      boundedNegSubgroup hB₀ hU k := by
    have heq : (initWallElem hB₀ hU L k)⁻¹ * D.eval σ₂ * initWallElem hB₀ hU L k =
        (initWallElem hB₀ hU L k)⁻¹ * D.eval σ₁ := by rw [hD₁, mul_assoc]
    rw [heq]; exact canonicalDiagram_mem_boundedNeg hB₀ hU k hL hadjL.2.2.1
  have hconj := mutGroup_conj_eq hB₀ hU k L' hhPos hhNeg
  have hsub_eq : (⟨(initWallElem hB₀ hU L k)⁻¹ * D.eval σ₁,
        canonicalDiagram_mem_boundedNeg hB₀ hU k hL hadjL.2.2.1⟩ :
      boundedNegSubgroup (L := L) hB₀ hU k) =
      ⟨(initWallElem hB₀ hU L k)⁻¹ * D.eval σ₂ * initWallElem hB₀ hU L k, hhNeg⟩ := by
    apply Subtype.ext; dsimp only; rw [hD₁, mul_assoc]
  rw [mutatedEval_eq_neg hB₀ hU k hL' hadj.2.1 hq'₁_in hq₁_ne,
    mutatedEval_eq_pos hB₀ hU k hL' hadj.2.2.1 hq'₂_in hq₂_ne, hsub_eq, hconj]
  dsimp only [D, σ₂, L]; group

private theorem exists_straddle_avoiding
    {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℤ} (hd : ∀ i, 0 < d i)
    {L' : ℕ} {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d a' σ'₁ σ'₂)
    (T : Finset (I → ℚ))
    (hT : ∀ t ∈ T, ∀ c : ℚ, t ≠ c • toRatVec a') :
    ∃ p₀ q'₁ q'₂ : I → ℚ,
      dotQ d a' p₀ = 0 ∧
      0 < dotQ d a' q'₁ ∧
      dotQ d a' q'₂ < 0 ∧
      (∀ t ∈ T, weightedDotQ d t p₀ ≠ 0) ∧
      InChamber (primVecs I L') d σ'₁ q'₁ ∧
      InChamber (primVecs I L') d σ'₂ q'₂ ∧
      (∀ t ∈ T,
        (0 < weightedDotQ d t p₀ → 0 < weightedDotQ d t q'₁ ∧ 0 < weightedDotQ d t q'₂) ∧
        (weightedDotQ d t p₀ < 0 → weightedDotQ d t q'₁ < 0 ∧ weightedDotQ d t q'₂ < 0)) := by
  classical
  obtain ⟨q'₀, _, hq'₀_a', hq'₀_other⟩ := exists_wall_point_of_adjacent hadj
    (inCone_empty_of_chamber σ'₁) (inCone_empty_of_chamber σ'₂)
  let P := ((primVecs I L').erase a').image toRatVec
  obtain ⟨p₀, hp₀_a', hp₀_P, hp₀_T⟩ := exists_wall_point_avoiding hd
    (primVecs_ne_zero a' hadj.1) hq'₀_a' P T
    (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨b', hb', rfl⟩
      obtain ⟨hbne, hb'A⟩ := Finset.mem_erase.mp hb'
      have h := hq'₀_other b' hb'A hbne; rw [weightedDotQ_toRatVec]
      cases hs : σ'₁.sign b' <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      · exact h.ne
      · exact h.ne')
    hT
  have hp₀_other' : ∀ b' ∈ (primVecs I L').erase a',
      if σ'₁.sign b' then 0 < dotQ d b' p₀ else dotQ d b' p₀ < 0 := fun b' hb' ↦ by
    obtain ⟨hbne, hb'A⟩ := Finset.mem_erase.mp hb'
    have h := hq'₀_other b' hb'A hbne
    have hp := hp₀_P (toRatVec b') (Finset.mem_image.mpr ⟨b', hb', rfl⟩)
    rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hp
    cases hs : σ'₁.sign b' <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact hp.2 h
    · exact hp.1 h
  obtain ⟨q'₁, q'₂, hq'₁_a', hq'₂_a', hstr⟩ := exists_wall_straddle hd
    (primVecs_ne_zero a' hadj.1) hp₀_a' (P ∪ T) fun t ht ↦ by
      rcases Finset.mem_union.mp ht with htP | htT
      · rcases Finset.mem_image.mp htP with ⟨b', hb', rfl⟩
        have h := hp₀_other' b' hb'; rw [weightedDotQ_toRatVec]
        cases hs : σ'₁.sign b' <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        · exact h.ne
        · exact h.ne'
      · exact hp₀_T t htT
  have hq'₁_in : InChamber (primVecs I L') d σ'₁ q'₁ := fun b' hb' ↦ by
    by_cases hba : b' = a'
    · rw [hba]; simp only [hadj.2.1, ↓reduceIte]; exact hq'₁_a'
    · have h := hp₀_other' b' (Finset.mem_erase.mpr ⟨hba, hb'⟩)
      have hs := hstr (toRatVec b') (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b', Finset.mem_erase.mpr ⟨hba, hb'⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      cases hsign : σ'₁.sign b' <;> simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact (hs.2 h).1
      · exact (hs.1 h).1
  have hq'₂_in : InChamber (primVecs I L') d σ'₂ q'₂ := fun b' hb' ↦ by
    by_cases hba : b' = a'
    · rw [hba]; simp only [hadj.2.2.1, Bool.false_eq_true, ↓reduceIte]; exact hq'₂_a'
    · rw [← hadj.2.2.2 b' hb' hba]
      have h := hp₀_other' b' (Finset.mem_erase.mpr ⟨hba, hb'⟩)
      have hs := hstr (toRatVec b') (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b', Finset.mem_erase.mpr ⟨hba, hb'⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      cases hsign : σ'₁.sign b' <;> simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact (hs.2 h).2
      · exact (hs.1 h).2
  exact ⟨p₀, q'₁, q'₂, hp₀_a', hq'₁_a', hq'₂_a', hp₀_T, hq'₁_in, hq'₂_in,
    fun t ht ↦ hstr t (Finset.mem_union_right _ ht)⟩

private theorem mutatedEval_crossing_ne_ek_neg_not_bounded
    {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d a' σ'₁ σ'₂) (hne : a' ≠ Pi.single k 1)
    (hσ'₁ : σ'₁.sign (Pi.single k 1) = true) (hnb : ¬ boundedNegPred B₀ k a') :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ = 1 := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  have hσ'₂ : σ'₂.sign (Pi.single k 1) = true := by
    rw [← hadj.2.2.2 (Pi.single k 1) (single_mem_primVecs hL' k) hne.symm]; exact hσ'₁
  let T := (primVecs I L).image (fun a ↦ fun i ↦ (mutPrimalNeg B₀ k (toIntVec a) i : ℚ))
  obtain ⟨p₀, q'₁, q'₂, _, _, _, hp₀_T, hq'₁_in, hq'₂_in, hstr⟩ :=
    exists_straddle_avoiding hB₀.pos hadj T fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
      exact mutPrimalNeg_rat_ne_smul (hB₀.apply_self k) (primVecs_isPrimVec a' hadj.1) hne
        (primVecs_isPrimVec a ha) (fun hb ↦ absurd hb hnb)
  have hq_same : ∀ a ∈ primVecs I L,
      (0 < dotQ d a (mutDualNegQ B₀ k p₀) →
        0 < dotQ d a (mutDualNegQ B₀ k q'₁) ∧ 0 < dotQ d a (mutDualNegQ B₀ k q'₂)) ∧
      (dotQ d a (mutDualNegQ B₀ k p₀) < 0 →
        dotQ d a (mutDualNegQ B₀ k q'₁) < 0 ∧ dotQ d a (mutDualNegQ B₀ k q'₂) < 0) := fun a ha ↦ by
    have hs := hstr _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    rwa [weightedDotQ_mutPrimalNeg_nat hB₀ k, weightedDotQ_mutPrimalNeg_nat hB₀ k,
      weightedDotQ_mutPrimalNeg_nat hB₀ k] at hs
  have hp₀_neL : ∀ a ∈ primVecs I L, dotQ d a (mutDualNegQ B₀ k p₀) ≠ 0 := fun a ha ↦ by
    rw [← weightedDotQ_mutPrimalNeg_nat hB₀ k]; exact hp₀_T _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hq₁_ne : ∀ a ∈ primVecs I L, dotQ d a (mutDualNegQ B₀ k q'₁) ≠ 0 := fun a ha ↦ by
    rcases lt_or_gt_of_ne (hp₀_neL a ha) with h | h
    · exact ((hq_same a ha).2 h).1.ne
    · exact ((hq_same a ha).1 h).1.ne'
  have hq₂_ne : ∀ a ∈ primVecs I L, dotQ d a (mutDualNegQ B₀ k q'₂) ≠ 0 := fun a ha ↦ by
    rcases lt_or_gt_of_ne (hp₀_neL a ha) with h | h
    · exact ((hq_same a ha).2 h).2.ne
    · exact ((hq_same a ha).1 h).2.ne'
  have hch_eq : chamberOfPoint (primVecs I L) d hq₁_ne =
      chamberOfPoint (primVecs I L) d hq₂_ne := by
    apply Chamber.ext; intro a ha
    rw [chamberOfPoint_sign hq₁_ne ha, chamberOfPoint_sign hq₂_ne ha]
    rcases lt_or_gt_of_ne (hp₀_neL a ha) with h | h
    · simp [not_lt.mpr ((hq_same a ha).2 h).1.le, not_lt.mpr ((hq_same a ha).2 h).2.le]
    · simp [(hq_same a ha).1 h]
  rw [mutatedEval_eq_neg hB₀ hU k hL' hσ'₁ hq'₁_in hq₁_ne,
    mutatedEval_eq_neg hB₀ hU k hL' hσ'₂ hq'₂_in hq₂_ne]
  have hsub : (⟨(initWallElem hB₀ hU L k)⁻¹ *
        (canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq₁_ne),
      canonicalDiagram_mem_boundedNeg hB₀ hU k hL
        (pullback_neg_sign_ek hL' hσ'₁ hq'₁_in hq₁_ne)⟩ :
      boundedNegSubgroup (L := L) hB₀ hU k) =
      ⟨(initWallElem hB₀ hU L k)⁻¹ *
        (canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq₂_ne),
      canonicalDiagram_mem_boundedNeg hB₀ hU k hL
        (pullback_neg_sign_ek hL' hσ'₂ hq'₂_in hq₂_ne)⟩ := by
    apply Subtype.ext; dsimp only; rw [hch_eq]
  rw [hsub, inv_mul_cancel]

private theorem mutatedEval_crossing_ne_ek_neg_bounded
    {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d a' σ'₁ σ'₂) (hne : a' ≠ Pi.single k 1)
    (hσ'₁ : σ'₁.sign (Pi.single k 1) = true) (hb : boundedNegPred B₀ k a') :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ ∈
      raySubgroup (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) a' := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let a := natMutNeg B₀ k a'
  have ha_mem : a ∈ primVecs I L := mem_primVecs.mpr
    ⟨le_trans (expDeg_natMutNeg_le hb)
        (Nat.mul_le_mul_left _ (mem_primVecs.mp hadj.1).1),
      natMutNeg_isPrimVec (hB₀.apply_self k) hb (primVecs_isPrimVec a' hadj.1)⟩
  have hσ'₂ : σ'₂.sign (Pi.single k 1) = true := by
    rw [← hadj.2.2.2 (Pi.single k 1) (single_mem_primVecs hL' k) hne.symm]; exact hσ'₁
  let T := ((primVecs I L).erase a).image (fun b ↦ fun i ↦ (mutPrimalNeg B₀ k (toIntVec b) i : ℚ))
  obtain ⟨p₀, q'₁, q'₂, _, hq'₁_a', hq'₂_a', hp₀_T, hq'₁_in, hq'₂_in, hstr⟩ :=
    exists_straddle_avoiding hB₀.pos hadj T fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨b, hb', rfl⟩
      obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb'
      exact mutPrimalNeg_rat_ne_smul (hB₀.apply_self k) (primVecs_isPrimVec a' hadj.1) hne
        (primVecs_isPrimVec b hbA) (fun _ ↦ hbne)
  have hq_same : ∀ b ∈ (primVecs I L).erase a,
      (0 < dotQ d b (mutDualNegQ B₀ k p₀) →
        0 < dotQ d b (mutDualNegQ B₀ k q'₁) ∧ 0 < dotQ d b (mutDualNegQ B₀ k q'₂)) ∧
      (dotQ d b (mutDualNegQ B₀ k p₀) < 0 →
        dotQ d b (mutDualNegQ B₀ k q'₁) < 0 ∧ dotQ d b (mutDualNegQ B₀ k q'₂) < 0) := fun b hb' ↦ by
    have hs := hstr _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩)
    rwa [weightedDotQ_mutPrimalNeg_nat hB₀ k, weightedDotQ_mutPrimalNeg_nat hB₀ k,
      weightedDotQ_mutPrimalNeg_nat hB₀ k] at hs
  have hp₀_neL : ∀ b ∈ (primVecs I L).erase a, dotQ d b (mutDualNegQ B₀ k p₀) ≠ 0 := fun b hb' ↦ by
    rw [← weightedDotQ_mutPrimalNeg_nat hB₀ k]; exact hp₀_T _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩)
  have hq₁_a : 0 < dotQ d a (mutDualNegQ B₀ k q'₁) := by rw [dotQ_natMutNeg hB₀ k hb]; exact hq'₁_a'
  have hq₂_a : dotQ d a (mutDualNegQ B₀ k q'₂) < 0 := by rw [dotQ_natMutNeg hB₀ k hb]; exact hq'₂_a'
  have hq₁_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualNegQ B₀ k q'₁) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₁_a.ne'
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).1.ne
      · exact ((hq_same b hb').1 h).1.ne'
  have hq₂_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualNegQ B₀ k q'₂) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₂_a.ne
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).2.ne
      · exact ((hq_same b hb').1 h).2.ne'
  let σ₁ := chamberOfPoint (primVecs I L) d hq₁_ne
  let σ₂ := chamberOfPoint (primVecs I L) d hq₂_ne
  have hadjL : Adjacent (primVecs I L) d a σ₁ σ₂ := by
    refine ⟨ha_mem, by rw [chamberOfPoint_sign hq₁_ne ha_mem]; simp [hq₁_a],
      by rw [chamberOfPoint_sign hq₂_ne ha_mem]; simp [not_lt.mpr hq₂_a.le], fun b hbA hba ↦ ?_⟩
    rw [chamberOfPoint_sign hq₁_ne hbA, chamberOfPoint_sign hq₂_ne hbA]
    have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
    rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
    · simp [not_lt.mpr ((hq_same b hb').2 h).1.le, not_lt.mpr ((hq_same b hb').2 h).2.le]
    · simp [(hq_same b hb').1 h]
  rw [mutatedEval_eq_neg hB₀ hU k hL' hσ'₁ hq'₁_in hq₁_ne,
    mutatedEval_eq_neg hB₀ hU k hL' hσ'₂ hq'₂_in hq₂_ne, ← map_inv, ← map_mul]
  have hmem_ray := (canonicalDiagram hB₀ hU L).wall_mem hadjL
  have hval : (⟨(initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₁,
        canonicalDiagram_mem_boundedNeg hB₀ hU k hL
          (pullback_neg_sign_ek hL' hσ'₁ hq'₁_in hq₁_ne)⟩ :
      boundedNegSubgroup (L := L) hB₀ hU k)⁻¹ *
      ⟨(initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂,
        canonicalDiagram_mem_boundedNeg hB₀ hU k hL
          (pullback_neg_sign_ek hL' hσ'₂ hq'₂_in hq₂_ne)⟩ =
      ⟨((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂,
        raySubgroup_le_boundedNegSubgroup hB₀ hU k
          (natMutNeg_boundedNegPred (hB₀.apply_self k) hb) hmem_ray⟩ := by
    apply Subtype.ext
    change ((initWallElem hB₀ hU L k)⁻¹ * _)⁻¹ * _ = _; dsimp only [L, σ₁, σ₂]; group
  rw [hval]
  exact mutGroupNeg_mem_raySubgroup hB₀ hU k L' hb hmem_ray

private theorem mutatedEval_crossing_ne_ek_pos_not_bounded
    {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d a' σ'₁ σ'₂) (hne : a' ≠ Pi.single k 1)
    (hσ'₁ : σ'₁.sign (Pi.single k 1) = false) (hnb : ¬ boundedPosPred B₀ k a') :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ = 1 := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  have hσ'₂ : σ'₂.sign (Pi.single k 1) = false := by
    rw [← hadj.2.2.2 (Pi.single k 1) (single_mem_primVecs hL' k) hne.symm]; exact hσ'₁
  let T := (primVecs I L).image (fun a ↦ fun i ↦ (mutPrimalPos B₀ k (toIntVec a) i : ℚ))
  obtain ⟨p₀, q'₁, q'₂, _, _, _, hp₀_T, hq'₁_in, hq'₂_in, hstr⟩ :=
    exists_straddle_avoiding hB₀.pos hadj T fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
      exact mutPrimalPos_rat_ne_smul (hB₀.apply_self k) (primVecs_isPrimVec a' hadj.1) hne
        (primVecs_isPrimVec a ha) (fun hb ↦ absurd hb hnb)
  have hq_same : ∀ a ∈ primVecs I L,
      (0 < dotQ d a (mutDualPosQ B₀ k p₀) →
        0 < dotQ d a (mutDualPosQ B₀ k q'₁) ∧ 0 < dotQ d a (mutDualPosQ B₀ k q'₂)) ∧
      (dotQ d a (mutDualPosQ B₀ k p₀) < 0 →
        dotQ d a (mutDualPosQ B₀ k q'₁) < 0 ∧ dotQ d a (mutDualPosQ B₀ k q'₂) < 0) := fun a ha ↦ by
    have hs := hstr _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    rwa [weightedDotQ_mutPrimalPos_nat hB₀ k, weightedDotQ_mutPrimalPos_nat hB₀ k,
      weightedDotQ_mutPrimalPos_nat hB₀ k] at hs
  have hp₀_neL : ∀ a ∈ primVecs I L, dotQ d a (mutDualPosQ B₀ k p₀) ≠ 0 := fun a ha ↦ by
    rw [← weightedDotQ_mutPrimalPos_nat hB₀ k]; exact hp₀_T _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hq₁_ne : ∀ a ∈ primVecs I L, dotQ d a (mutDualPosQ B₀ k q'₁) ≠ 0 := fun a ha ↦ by
    rcases lt_or_gt_of_ne (hp₀_neL a ha) with h | h
    · exact ((hq_same a ha).2 h).1.ne
    · exact ((hq_same a ha).1 h).1.ne'
  have hq₂_ne : ∀ a ∈ primVecs I L, dotQ d a (mutDualPosQ B₀ k q'₂) ≠ 0 := fun a ha ↦ by
    rcases lt_or_gt_of_ne (hp₀_neL a ha) with h | h
    · exact ((hq_same a ha).2 h).2.ne
    · exact ((hq_same a ha).1 h).2.ne'
  have hch_eq : chamberOfPoint (primVecs I L) d hq₁_ne =
      chamberOfPoint (primVecs I L) d hq₂_ne := by
    apply Chamber.ext; intro a ha
    rw [chamberOfPoint_sign hq₁_ne ha, chamberOfPoint_sign hq₂_ne ha]
    rcases lt_or_gt_of_ne (hp₀_neL a ha) with h | h
    · simp [not_lt.mpr ((hq_same a ha).2 h).1.le, not_lt.mpr ((hq_same a ha).2 h).2.le]
    · simp [(hq_same a ha).1 h]
  rw [mutatedEval_eq_pos hB₀ hU k hL' hσ'₁ hq'₁_in hq₁_ne,
    mutatedEval_eq_pos hB₀ hU k hL' hσ'₂ hq'₂_in hq₂_ne]
  have hsub : (⟨(canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq₁_ne),
      canonicalDiagram_mem_boundedPos hB₀ hU k hL
        (pullback_pos_sign_ek hL' hσ'₁ hq'₁_in hq₁_ne)⟩ :
      boundedPosSubgroup (L := L) hB₀ hU k) =
      ⟨(canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq₂_ne),
      canonicalDiagram_mem_boundedPos hB₀ hU k hL
        (pullback_pos_sign_ek hL' hσ'₂ hq'₂_in hq₂_ne)⟩ := by
    apply Subtype.ext; dsimp only; rw [hch_eq]
  dsimp only [L] at hsub ⊢
  rw [hsub]; group

private theorem mutatedEval_crossing_ne_ek_pos_bounded
    {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d a' σ'₁ σ'₂) (hne : a' ≠ Pi.single k 1)
    (hσ'₁ : σ'₁.sign (Pi.single k 1) = false) (hb : boundedPosPred B₀ k a') :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ ∈
      raySubgroup (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) a' := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let a := natMutPos B₀ k a'
  have ha_mem : a ∈ primVecs I L := mem_primVecs.mpr
    ⟨le_trans (expDeg_natMutPos_le hb)
        (Nat.mul_le_mul_left _ (mem_primVecs.mp hadj.1).1),
      natMutPos_isPrimVec (hB₀.apply_self k) hb (primVecs_isPrimVec a' hadj.1)⟩
  have hσ'₂ : σ'₂.sign (Pi.single k 1) = false := by
    rw [← hadj.2.2.2 (Pi.single k 1) (single_mem_primVecs hL' k) hne.symm]; exact hσ'₁
  let T := ((primVecs I L).erase a).image (fun b ↦ fun i ↦ (mutPrimalPos B₀ k (toIntVec b) i : ℚ))
  obtain ⟨p₀, q'₁, q'₂, _, hq'₁_a', hq'₂_a', hp₀_T, hq'₁_in, hq'₂_in, hstr⟩ :=
    exists_straddle_avoiding hB₀.pos hadj T fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨b, hb', rfl⟩
      obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb'
      exact mutPrimalPos_rat_ne_smul (hB₀.apply_self k) (primVecs_isPrimVec a' hadj.1) hne
        (primVecs_isPrimVec b hbA) (fun _ ↦ hbne)
  have hq_same : ∀ b ∈ (primVecs I L).erase a,
      (0 < dotQ d b (mutDualPosQ B₀ k p₀) →
        0 < dotQ d b (mutDualPosQ B₀ k q'₁) ∧ 0 < dotQ d b (mutDualPosQ B₀ k q'₂)) ∧
      (dotQ d b (mutDualPosQ B₀ k p₀) < 0 →
        dotQ d b (mutDualPosQ B₀ k q'₁) < 0 ∧ dotQ d b (mutDualPosQ B₀ k q'₂) < 0) := fun b hb' ↦ by
    have hs := hstr _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩)
    rwa [weightedDotQ_mutPrimalPos_nat hB₀ k, weightedDotQ_mutPrimalPos_nat hB₀ k,
      weightedDotQ_mutPrimalPos_nat hB₀ k] at hs
  have hp₀_neL : ∀ b ∈ (primVecs I L).erase a, dotQ d b (mutDualPosQ B₀ k p₀) ≠ 0 := fun b hb' ↦ by
    rw [← weightedDotQ_mutPrimalPos_nat hB₀ k]; exact hp₀_T _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩)
  have hq₁_a : 0 < dotQ d a (mutDualPosQ B₀ k q'₁) := by rw [dotQ_natMutPos hB₀ k hb]; exact hq'₁_a'
  have hq₂_a : dotQ d a (mutDualPosQ B₀ k q'₂) < 0 := by rw [dotQ_natMutPos hB₀ k hb]; exact hq'₂_a'
  have hq₁_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualPosQ B₀ k q'₁) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₁_a.ne'
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).1.ne
      · exact ((hq_same b hb').1 h).1.ne'
  have hq₂_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualPosQ B₀ k q'₂) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₂_a.ne
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).2.ne
      · exact ((hq_same b hb').1 h).2.ne'
  let σ₁ := chamberOfPoint (primVecs I L) d hq₁_ne
  let σ₂ := chamberOfPoint (primVecs I L) d hq₂_ne
  have hadjL : Adjacent (primVecs I L) d a σ₁ σ₂ := by
    refine ⟨ha_mem, by rw [chamberOfPoint_sign hq₁_ne ha_mem]; simp [hq₁_a],
      by rw [chamberOfPoint_sign hq₂_ne ha_mem]; simp [not_lt.mpr hq₂_a.le], fun b hbA hba ↦ ?_⟩
    rw [chamberOfPoint_sign hq₁_ne hbA, chamberOfPoint_sign hq₂_ne hbA]
    have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
    rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
    · simp [not_lt.mpr ((hq_same b hb').2 h).1.le, not_lt.mpr ((hq_same b hb').2 h).2.le]
    · simp [(hq_same b hb').1 h]
  rw [mutatedEval_eq_pos hB₀ hU k hL' hσ'₁ hq'₁_in hq₁_ne,
    mutatedEval_eq_pos hB₀ hU k hL' hσ'₂ hq'₂_in hq₂_ne]
  have hcancel : (initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
      mutGroupPos hB₀ hU k L' ⟨(canonicalDiagram hB₀ hU L).eval σ₁,
        canonicalDiagram_mem_boundedPos hB₀ hU k hL
          (pullback_pos_sign_ek hL' hσ'₁ hq'₁_in hq₁_ne)⟩)⁻¹ *
      (initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
      mutGroupPos hB₀ hU k L' ⟨(canonicalDiagram hB₀ hU L).eval σ₂,
        canonicalDiagram_mem_boundedPos hB₀ hU k hL
          (pullback_pos_sign_ek hL' hσ'₂ hq'₂_in hq₂_ne)⟩) =
      mutGroupPos hB₀ hU k L'
        ((⟨(canonicalDiagram hB₀ hU L).eval σ₁,
            canonicalDiagram_mem_boundedPos hB₀ hU k hL
              (pullback_pos_sign_ek hL' hσ'₁ hq'₁_in hq₁_ne)⟩ :
          boundedPosSubgroup (L := L) hB₀ hU k)⁻¹ *
          ⟨(canonicalDiagram hB₀ hU L).eval σ₂,
            canonicalDiagram_mem_boundedPos hB₀ hU k hL
              (pullback_pos_sign_ek hL' hσ'₂ hq'₂_in hq₂_ne)⟩) := by
    rw [map_mul, map_inv]; group
  rw [hcancel]
  have hmem_ray := (canonicalDiagram hB₀ hU L).wall_mem hadjL
  have hval : (⟨(canonicalDiagram hB₀ hU L).eval σ₁,
        canonicalDiagram_mem_boundedPos hB₀ hU k hL
          (pullback_pos_sign_ek hL' hσ'₁ hq'₁_in hq₁_ne)⟩ :
      boundedPosSubgroup (L := L) hB₀ hU k)⁻¹ *
      ⟨(canonicalDiagram hB₀ hU L).eval σ₂,
        canonicalDiagram_mem_boundedPos hB₀ hU k hL
          (pullback_pos_sign_ek hL' hσ'₂ hq'₂_in hq₂_ne)⟩ =
      ⟨((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂,
        raySubgroup_le_boundedPosSubgroup hB₀ hU k
          (natMutPos_boundedPosPred (hB₀.apply_self k) hb) hmem_ray⟩ := by
    apply Subtype.ext; rfl
  rw [hval]
  exact mutGroupPos_mem_raySubgroup hB₀ hU k L' hb hmem_ray

private theorem mutatedEval_wall_mem {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hadj : Adjacent (primVecs I L') d a' σ'₁ σ'₂) :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ ∈
      raySubgroup (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) a' := by
  by_cases hek : a' = Pi.single k 1
  · subst hek
    rw [mutatedEval_crossing_ek hB₀ hU k hL' hadj]
    exact initWallElem_mem_raySubgroup _ _ _ _
  · cases hs : σ'₁.sign (Pi.single k 1)
    · by_cases hb : boundedPosPred B₀ k a'
      · exact mutatedEval_crossing_ne_ek_pos_bounded hB₀ hU k hL' hadj hek hs hb
      · rw [mutatedEval_crossing_ne_ek_pos_not_bounded hB₀ hU k hL' hadj hek hs hb]
        exact (raySubgroup _ _ _).one_mem
    · by_cases hb : boundedNegPred B₀ k a'
      · exact mutatedEval_crossing_ne_ek_neg_bounded hB₀ hU k hL' hadj hek hs hb
      · rw [mutatedEval_crossing_ne_ek_neg_not_bounded hB₀ hU k hL' hadj hek hs hb]
        exact (raySubgroup _ _ _).one_mem

/-! ### 5. Incoming Wall Lifts (`NearNeg`) and Uniqueness -/

private theorem exists_nearNeg_lift_neg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} (ha' : a' ∈ primVecs I L') (hne : a' ≠ Pi.single k 1)
    (hb : boundedNegPred B₀ k a')
    (hp : 0 ≤ -pStar (squareMatrixMutation B₀ k) (toIntVec a') k) :
    ∃ (τ'₁ τ'₂ : Chamber (primVecs I L') d)
      (σ₁ σ₂ : Chamber (primVecs I (mutScale B₀ k * L')) d)
      (_ : NearNeg (primVecs I L') d (squareMatrixMutation B₀ k) a' τ'₁ τ'₂)
      (hnn : NearNeg (primVecs I (mutScale B₀ k * L')) d B₀ (natMutNeg B₀ k a') σ₁ σ₂),
      (mutatedEval hB₀ hU k L' hL' τ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' τ'₂ =
        mutGroupNeg hB₀ hU k L'
          ⟨((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₁)⁻¹ *
              (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₂,
            raySubgroup_le_boundedNegSubgroup hB₀ hU k
              (natMutNeg_boundedNegPred (hB₀.apply_self k) hb)
              ((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).wall_mem hnn.1)⟩ := by
  classical
  let B' := squareMatrixMutation B₀ k
  let hB' := hB₀.squareMatrixMutation k
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let a := natMutNeg B₀ k a'
  have ha_mem : a ∈ primVecs I L := mem_primVecs.mpr
    ⟨le_trans (expDeg_natMutNeg_le hb) (Nat.mul_le_mul_left _ (mem_primVecs.mp ha').1),
      natMutNeg_isPrimVec (hB₀.apply_self k) hb (primVecs_isPrimVec a' ha')⟩
  let q'star : I → ℚ := -pStarQ B' (toRatVec a')
  let qstar : I → ℚ := -pStarQ B₀ (toRatVec a)
  have hqstar_eq : mutDualNegQ B₀ k q'star = qstar := mutDualNegQ_neg_pStarQ hB₀ k hb
  have hq'star_a' : dotQ d a' q'star = 0 := dotQ_neg_pStarQ_self hB' a'
  let P := ((primVecs I L').filter (fun b' ↦ dotQ d b' q'star ≠ 0)).image toRatVec ∪
    ((primVecs I L).filter (fun b ↦ dotQ d b qstar ≠ 0)).image
      (fun b ↦ fun i ↦ (mutPrimalNeg B₀ k (toIntVec b) i : ℚ))
  let T := ((primVecs I L').erase a').image toRatVec ∪
    ((primVecs I L).erase a).image (fun b ↦ fun i ↦ (mutPrimalNeg B₀ k (toIntVec b) i : ℚ))
  have hw0 : 0 ≤ weightedDotQ d (toRatVec (Pi.single k 1)) q'star := by
    rw [weightedDotQ_toRatVec, dotQ_single]
    have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
    have hrat : toRatVec a' = fun i ↦ (toIntVec a' i : ℚ) := by
      ext i; simp [toRatVec_apply, toIntVec_apply]
    have hq'k : q'star k = ((-pStar B' (toIntVec a') k : ℤ) : ℚ) := by
      simp only [q'star, Pi.neg_apply, hrat, pStarQ_intCast, Int.cast_neg]
    rw [hq'k]; exact mul_nonneg hdk.le (by exact_mod_cast hp)
  obtain ⟨p₀, hp₀_a', hp₀_P, hp₀_T, hp₀_ek⟩ := exists_wall_point_avoiding_pos hB₀.pos
    (primVecs_ne_zero a' ha') hq'star_a' P T
    (fun p hp' ↦ by
      rcases Finset.mem_union.mp hp' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨b', hb', rfl⟩
        rw [weightedDotQ_toRatVec]; exact (Finset.mem_filter.mp hb').2
      · rcases Finset.mem_image.mp h2 with ⟨b, hb', rfl⟩
        rw [weightedDotQ_mutPrimalNeg_nat hB₀ k, hqstar_eq]; exact (Finset.mem_filter.mp hb').2)
    (fun t ht ↦ by
      rcases Finset.mem_union.mp ht with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨b', hb', rfl⟩
        obtain ⟨hbne, hb'A⟩ := Finset.mem_erase.mp hb'
        exact toRatVec_ne_smul_of_prim (primVecs_isPrimVec a' ha') (primVecs_isPrimVec b' hb'A) hbne
      · rcases Finset.mem_image.mp h2 with ⟨b, hb', rfl⟩
        obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb'
        exact mutPrimalNeg_rat_ne_smul (hB₀.apply_self k) (primVecs_isPrimVec a' ha') hne
          (primVecs_isPrimVec b hbA) (fun _ ↦ hbne))
    (toRatVec (Pi.single k 1))
    (toRatVec_ne_smul_of_prim (primVecs_isPrimVec a' ha')
      (primVecs_isPrimVec _ (single_mem_primVecs hL' k)) hne.symm)
    hw0
  obtain ⟨q'₁, q'₂, hq'₁_a', hq'₂_a', hstr⟩ := exists_wall_straddle hB₀.pos
    (primVecs_ne_zero a' ha') hp₀_a' T hp₀_T
  have hp₀_ne' : ∀ b' ∈ (primVecs I L').erase a', dotQ d b' p₀ ≠ 0 := fun b' hb' ↦ by
    rw [← weightedDotQ_toRatVec]; exact hp₀_T (toRatVec b') (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨b', hb', rfl⟩))
  have hp₀_neL : ∀ b ∈ (primVecs I L).erase a, dotQ d b (mutDualNegQ B₀ k p₀) ≠ 0 := fun b hb' ↦ by
    rw [← weightedDotQ_mutPrimalNeg_nat hB₀ k]
    exact hp₀_T _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩))
  have hq'_same : ∀ b' ∈ (primVecs I L').erase a',
      (0 < dotQ d b' p₀ → 0 < dotQ d b' q'₁ ∧ 0 < dotQ d b' q'₂) ∧
      (dotQ d b' p₀ < 0 → dotQ d b' q'₁ < 0 ∧ dotQ d b' q'₂ < 0) := fun b' hb' ↦ by
    have hs := hstr (toRatVec b') (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b', hb', rfl⟩))
    rwa [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
  have hq_same : ∀ b ∈ (primVecs I L).erase a,
      (0 < dotQ d b (mutDualNegQ B₀ k p₀) →
        0 < dotQ d b (mutDualNegQ B₀ k q'₁) ∧ 0 < dotQ d b (mutDualNegQ B₀ k q'₂)) ∧
      (dotQ d b (mutDualNegQ B₀ k p₀) < 0 →
        dotQ d b (mutDualNegQ B₀ k q'₁) < 0 ∧ dotQ d b (mutDualNegQ B₀ k q'₂) < 0) := fun b hb' ↦ by
    have hs := hstr _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩))
    rwa [weightedDotQ_mutPrimalNeg_nat hB₀ k, weightedDotQ_mutPrimalNeg_nat hB₀ k,
      weightedDotQ_mutPrimalNeg_nat hB₀ k] at hs
  have hq'₁_ne : ∀ b' ∈ primVecs I L', dotQ d b' q'₁ ≠ 0 := fun b' hb'A ↦ by
    by_cases hba : b' = a'
    · rw [hba]; exact hq'₁_a'.ne'
    · have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne (hp₀_ne' b' hb') with h | h
      · exact ((hq'_same b' hb').2 h).1.ne
      · exact ((hq'_same b' hb').1 h).1.ne'
  have hq'₂_ne : ∀ b' ∈ primVecs I L', dotQ d b' q'₂ ≠ 0 := fun b' hb'A ↦ by
    by_cases hba : b' = a'
    · rw [hba]; exact hq'₂_a'.ne
    · have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne (hp₀_ne' b' hb') with h | h
      · exact ((hq'_same b' hb').2 h).2.ne
      · exact ((hq'_same b' hb').1 h).2.ne'
  have hq₁_a : 0 < dotQ d a (mutDualNegQ B₀ k q'₁) := by rw [dotQ_natMutNeg hB₀ k hb]; exact hq'₁_a'
  have hq₂_a : dotQ d a (mutDualNegQ B₀ k q'₂) < 0 := by rw [dotQ_natMutNeg hB₀ k hb]; exact hq'₂_a'
  have hq₁_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualNegQ B₀ k q'₁) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₁_a.ne'
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).1.ne
      · exact ((hq_same b hb').1 h).1.ne'
  have hq₂_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualNegQ B₀ k q'₂) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₂_a.ne
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).2.ne
      · exact ((hq_same b hb').1 h).2.ne'
  let τ'₁ := chamberOfPoint (primVecs I L') d hq'₁_ne
  let τ'₂ := chamberOfPoint (primVecs I L') d hq'₂_ne
  let σ₁ := chamberOfPoint (primVecs I L) d hq₁_ne
  let σ₂ := chamberOfPoint (primVecs I L) d hq₂_ne
  have hnn' : NearNeg (primVecs I L') d B' a' τ'₁ τ'₂ := by
    refine ⟨⟨ha', by rw [chamberOfPoint_sign hq'₁_ne ha']; simp [hq'₁_a'],
      by rw [chamberOfPoint_sign hq'₂_ne ha']; simp [not_lt.mpr hq'₂_a'.le],
      fun b' hb'A hba ↦ ?_⟩, fun b' hb'A hb'ne ↦ ?_⟩
    · rw [chamberOfPoint_sign hq'₁_ne hb'A, chamberOfPoint_sign hq'₂_ne hb'A]
      have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne (hp₀_ne' b' hb') with h | h
      · simp [not_lt.mpr ((hq'_same b' hb').2 h).1.le, not_lt.mpr ((hq'_same b' hb').2 h).2.le]
      · simp [(hq'_same b' hb').1 h]
    · have hba : b' ≠ a' := fun heq ↦ hb'ne (by rw [heq]; exact hq'star_a')
      rw [chamberOfPoint_sign hq'₁_ne hb'A]
      have hp' := hp₀_P (toRatVec b') (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr ⟨hb'A, hb'ne⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hp'
      have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne hb'ne with h | h
      · simp [not_lt.mpr h.le, not_lt.mpr ((hq'_same b' hb').2 (hp'.2 h)).1.le]
      · simp [h, ((hq'_same b' hb').1 (hp'.1 h)).1]
  have hnn : NearNeg (primVecs I L) d B₀ a σ₁ σ₂ := by
    refine ⟨⟨ha_mem, by rw [chamberOfPoint_sign hq₁_ne ha_mem]; simp [hq₁_a],
      by rw [chamberOfPoint_sign hq₂_ne ha_mem]; simp [not_lt.mpr hq₂_a.le],
      fun b hbA hba ↦ ?_⟩, fun b hbA hbne ↦ ?_⟩
    · rw [chamberOfPoint_sign hq₁_ne hbA, chamberOfPoint_sign hq₂_ne hbA]
      have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · simp [not_lt.mpr ((hq_same b hb').2 h).1.le, not_lt.mpr ((hq_same b hb').2 h).2.le]
      · simp [(hq_same b hb').1 h]
    · have hba : b ≠ a := fun heq ↦ hbne (heq ▸ dotQ_neg_pStarQ_self hB₀ a)
      rw [chamberOfPoint_sign hq₁_ne hbA]
      have hp' := hp₀_P _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbA, hbne⟩, rfl⟩))
      rw [weightedDotQ_mutPrimalNeg_nat hB₀ k, weightedDotQ_mutPrimalNeg_nat hB₀ k,
        hqstar_eq] at hp'
      have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne hbne with h | h
      · simp [not_lt.mpr h.le, not_lt.mpr ((hq_same b hb').2 (hp'.2 h)).1.le]
      · simp [h, ((hq_same b hb').1 (hp'.1 h)).1]
  have hek_mem' : (Pi.single k 1 : I → ℕ) ∈ (primVecs I L').erase a' :=
    Finset.mem_erase.mpr ⟨hne.symm, single_mem_primVecs hL' k⟩
  have hτ'₁_ek : τ'₁.sign (Pi.single k 1) = true := by
    rw [chamberOfPoint_sign hq'₁_ne (single_mem_primVecs hL' k)]
    rw [weightedDotQ_toRatVec] at hp₀_ek
    simp [((hq'_same _ hek_mem').1 hp₀_ek).1]
  have hτ'₂_ek : τ'₂.sign (Pi.single k 1) = true := by
    rw [chamberOfPoint_sign hq'₂_ne (single_mem_primVecs hL' k)]
    rw [weightedDotQ_toRatVec] at hp₀_ek
    simp [((hq'_same _ hek_mem').1 hp₀_ek).2]
  refine ⟨τ'₁, τ'₂, σ₁, σ₂, hnn', hnn, ?_⟩
  rw [mutatedEval_eq_neg hB₀ hU k hL' hτ'₁_ek (inChamber_chamberOfPoint hq'₁_ne) hq₁_ne,
    mutatedEval_eq_neg hB₀ hU k hL' hτ'₂_ek (inChamber_chamberOfPoint hq'₂_ne) hq₂_ne,
    ← map_inv, ← map_mul]
  congr 1; apply Subtype.ext
  change ((initWallElem hB₀ hU L k)⁻¹ * _)⁻¹ * _ = _; dsimp only [L, σ₁, σ₂]; group

private theorem exists_nearNeg_lift_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} (ha' : a' ∈ primVecs I L') (hne : a' ≠ Pi.single k 1)
    (hb : boundedPosPred B₀ k a')
    (hp : -pStar (squareMatrixMutation B₀ k) (toIntVec a') k ≤ 0) :
    ∃ (τ'₁ τ'₂ : Chamber (primVecs I L') d)
      (σ₁ σ₂ : Chamber (primVecs I (mutScale B₀ k * L')) d)
      (_ : NearNeg (primVecs I L') d (squareMatrixMutation B₀ k) a' τ'₁ τ'₂)
      (hnn : NearNeg (primVecs I (mutScale B₀ k * L')) d B₀ (natMutPos B₀ k a') σ₁ σ₂),
      (mutatedEval hB₀ hU k L' hL' τ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' τ'₂ =
        mutGroupPos hB₀ hU k L'
          ⟨((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₁)⁻¹ *
              (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₂,
            raySubgroup_le_boundedPosSubgroup hB₀ hU k
              (natMutPos_boundedPosPred (hB₀.apply_self k) hb)
              ((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).wall_mem hnn.1)⟩ := by
  classical
  let B' := squareMatrixMutation B₀ k
  let hB' := hB₀.squareMatrixMutation k
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let a := natMutPos B₀ k a'
  have ha_mem : a ∈ primVecs I L := mem_primVecs.mpr
    ⟨le_trans (expDeg_natMutPos_le hb) (Nat.mul_le_mul_left _ (mem_primVecs.mp ha').1),
      natMutPos_isPrimVec (hB₀.apply_self k) hb (primVecs_isPrimVec a' ha')⟩
  let q'star : I → ℚ := -pStarQ B' (toRatVec a')
  let qstar : I → ℚ := -pStarQ B₀ (toRatVec a)
  have hqstar_eq : mutDualPosQ B₀ k q'star = qstar := mutDualPosQ_neg_pStarQ hB₀ k hb
  have hq'star_a' : dotQ d a' q'star = 0 := dotQ_neg_pStarQ_self hB' a'
  let P := ((primVecs I L').filter (fun b' ↦ dotQ d b' q'star ≠ 0)).image toRatVec ∪
    ((primVecs I L).filter (fun b ↦ dotQ d b qstar ≠ 0)).image
      (fun b ↦ fun i ↦ (mutPrimalPos B₀ k (toIntVec b) i : ℚ))
  let T := ((primVecs I L').erase a').image toRatVec ∪
    ((primVecs I L).erase a).image (fun b ↦ fun i ↦ (mutPrimalPos B₀ k (toIntVec b) i : ℚ))
  have hw0 : 0 ≤ weightedDotQ d (-toRatVec (Pi.single k 1)) q'star := by
    rw [weightedDotQ_neg_left, weightedDotQ_toRatVec, dotQ_single]
    have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
    have hrat : toRatVec a' = fun i ↦ (toIntVec a' i : ℚ) := by
      ext i; simp [toRatVec_apply, toIntVec_apply]
    have hq'k : q'star k = ((-pStar B' (toIntVec a') k : ℤ) : ℚ) := by
      simp only [q'star, Pi.neg_apply, hrat, pStarQ_intCast, Int.cast_neg]
    rw [hq'k]
    have hpQ : ((-pStar B' (toIntVec a') k : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hp
    nlinarith
  have hw_ne : ∀ c : ℚ, -toRatVec (Pi.single k 1) ≠ c • toRatVec a' := fun c hc ↦
    toRatVec_ne_smul_of_prim (primVecs_isPrimVec a' ha')
      (primVecs_isPrimVec _ (single_mem_primVecs hL' k)) hne.symm (-c)
      (by rw [neg_smul, ← hc, neg_neg])
  obtain ⟨p₀, hp₀_a', hp₀_P, hp₀_T, hp₀_ek⟩ := exists_wall_point_avoiding_pos hB₀.pos
    (primVecs_ne_zero a' ha') hq'star_a' P T
    (fun p hp' ↦ by
      rcases Finset.mem_union.mp hp' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨b', hb', rfl⟩
        rw [weightedDotQ_toRatVec]; exact (Finset.mem_filter.mp hb').2
      · rcases Finset.mem_image.mp h2 with ⟨b, hb', rfl⟩
        rw [weightedDotQ_mutPrimalPos_nat hB₀ k, hqstar_eq]; exact (Finset.mem_filter.mp hb').2)
    (fun t ht ↦ by
      rcases Finset.mem_union.mp ht with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨b', hb', rfl⟩
        obtain ⟨hbne, hb'A⟩ := Finset.mem_erase.mp hb'
        exact toRatVec_ne_smul_of_prim (primVecs_isPrimVec a' ha') (primVecs_isPrimVec b' hb'A) hbne
      · rcases Finset.mem_image.mp h2 with ⟨b, hb', rfl⟩
        obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb'
        exact mutPrimalPos_rat_ne_smul (hB₀.apply_self k) (primVecs_isPrimVec a' ha') hne
          (primVecs_isPrimVec b hbA) (fun _ ↦ hbne))
    (-toRatVec (Pi.single k 1)) hw_ne hw0
  obtain ⟨q'₁, q'₂, hq'₁_a', hq'₂_a', hstr⟩ := exists_wall_straddle hB₀.pos
    (primVecs_ne_zero a' ha') hp₀_a' T hp₀_T
  have hp₀_ne' : ∀ b' ∈ (primVecs I L').erase a', dotQ d b' p₀ ≠ 0 := fun b' hb' ↦ by
    rw [← weightedDotQ_toRatVec]; exact hp₀_T (toRatVec b') (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨b', hb', rfl⟩))
  have hp₀_neL : ∀ b ∈ (primVecs I L).erase a, dotQ d b (mutDualPosQ B₀ k p₀) ≠ 0 := fun b hb' ↦ by
    rw [← weightedDotQ_mutPrimalPos_nat hB₀ k]
    exact hp₀_T _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩))
  have hq'_same : ∀ b' ∈ (primVecs I L').erase a',
      (0 < dotQ d b' p₀ → 0 < dotQ d b' q'₁ ∧ 0 < dotQ d b' q'₂) ∧
      (dotQ d b' p₀ < 0 → dotQ d b' q'₁ < 0 ∧ dotQ d b' q'₂ < 0) := fun b' hb' ↦ by
    have hs := hstr (toRatVec b') (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b', hb', rfl⟩))
    rwa [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
  have hq_same : ∀ b ∈ (primVecs I L).erase a,
      (0 < dotQ d b (mutDualPosQ B₀ k p₀) →
        0 < dotQ d b (mutDualPosQ B₀ k q'₁) ∧ 0 < dotQ d b (mutDualPosQ B₀ k q'₂)) ∧
      (dotQ d b (mutDualPosQ B₀ k p₀) < 0 →
        dotQ d b (mutDualPosQ B₀ k q'₁) < 0 ∧ dotQ d b (mutDualPosQ B₀ k q'₂) < 0) := fun b hb' ↦ by
    have hs := hstr _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb', rfl⟩))
    rwa [weightedDotQ_mutPrimalPos_nat hB₀ k, weightedDotQ_mutPrimalPos_nat hB₀ k,
      weightedDotQ_mutPrimalPos_nat hB₀ k] at hs
  have hq'₁_ne : ∀ b' ∈ primVecs I L', dotQ d b' q'₁ ≠ 0 := fun b' hb'A ↦ by
    by_cases hba : b' = a'
    · rw [hba]; exact hq'₁_a'.ne'
    · have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne (hp₀_ne' b' hb') with h | h
      · exact ((hq'_same b' hb').2 h).1.ne
      · exact ((hq'_same b' hb').1 h).1.ne'
  have hq'₂_ne : ∀ b' ∈ primVecs I L', dotQ d b' q'₂ ≠ 0 := fun b' hb'A ↦ by
    by_cases hba : b' = a'
    · rw [hba]; exact hq'₂_a'.ne
    · have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne (hp₀_ne' b' hb') with h | h
      · exact ((hq'_same b' hb').2 h).2.ne
      · exact ((hq'_same b' hb').1 h).2.ne'
  have hq₁_a : 0 < dotQ d a (mutDualPosQ B₀ k q'₁) := by rw [dotQ_natMutPos hB₀ k hb]; exact hq'₁_a'
  have hq₂_a : dotQ d a (mutDualPosQ B₀ k q'₂) < 0 := by rw [dotQ_natMutPos hB₀ k hb]; exact hq'₂_a'
  have hq₁_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualPosQ B₀ k q'₁) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₁_a.ne'
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).1.ne
      · exact ((hq_same b hb').1 h).1.ne'
  have hq₂_ne : ∀ b ∈ primVecs I L, dotQ d b (mutDualPosQ B₀ k q'₂) ≠ 0 := fun b hbA ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hq₂_a.ne
    · have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · exact ((hq_same b hb').2 h).2.ne
      · exact ((hq_same b hb').1 h).2.ne'
  let τ'₁ := chamberOfPoint (primVecs I L') d hq'₁_ne
  let τ'₂ := chamberOfPoint (primVecs I L') d hq'₂_ne
  let σ₁ := chamberOfPoint (primVecs I L) d hq₁_ne
  let σ₂ := chamberOfPoint (primVecs I L) d hq₂_ne
  have hnn' : NearNeg (primVecs I L') d B' a' τ'₁ τ'₂ := by
    refine ⟨⟨ha', by rw [chamberOfPoint_sign hq'₁_ne ha']; simp [hq'₁_a'],
      by rw [chamberOfPoint_sign hq'₂_ne ha']; simp [not_lt.mpr hq'₂_a'.le],
      fun b' hb'A hba ↦ ?_⟩, fun b' hb'A hb'ne ↦ ?_⟩
    · rw [chamberOfPoint_sign hq'₁_ne hb'A, chamberOfPoint_sign hq'₂_ne hb'A]
      have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne (hp₀_ne' b' hb') with h | h
      · simp [not_lt.mpr ((hq'_same b' hb').2 h).1.le, not_lt.mpr ((hq'_same b' hb').2 h).2.le]
      · simp [(hq'_same b' hb').1 h]
    · have hba : b' ≠ a' := fun heq ↦ hb'ne (by rw [heq]; exact hq'star_a')
      rw [chamberOfPoint_sign hq'₁_ne hb'A]
      have hp' := hp₀_P (toRatVec b') (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr ⟨hb'A, hb'ne⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hp'
      have hb' := Finset.mem_erase.mpr ⟨hba, hb'A⟩
      rcases lt_or_gt_of_ne hb'ne with h | h
      · simp [not_lt.mpr h.le, not_lt.mpr ((hq'_same b' hb').2 (hp'.2 h)).1.le]
      · simp [h, ((hq'_same b' hb').1 (hp'.1 h)).1]
  have hnn : NearNeg (primVecs I L) d B₀ a σ₁ σ₂ := by
    refine ⟨⟨ha_mem, by rw [chamberOfPoint_sign hq₁_ne ha_mem]; simp [hq₁_a],
      by rw [chamberOfPoint_sign hq₂_ne ha_mem]; simp [not_lt.mpr hq₂_a.le],
      fun b hbA hba ↦ ?_⟩, fun b hbA hbne ↦ ?_⟩
    · rw [chamberOfPoint_sign hq₁_ne hbA, chamberOfPoint_sign hq₂_ne hbA]
      have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne (hp₀_neL b hb') with h | h
      · simp [not_lt.mpr ((hq_same b hb').2 h).1.le, not_lt.mpr ((hq_same b hb').2 h).2.le]
      · simp [(hq_same b hb').1 h]
    · have hba : b ≠ a := fun heq ↦ hbne (heq ▸ dotQ_neg_pStarQ_self hB₀ a)
      rw [chamberOfPoint_sign hq₁_ne hbA]
      have hp' := hp₀_P _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbA, hbne⟩, rfl⟩))
      rw [weightedDotQ_mutPrimalPos_nat hB₀ k, weightedDotQ_mutPrimalPos_nat hB₀ k,
        hqstar_eq] at hp'
      have hb' := Finset.mem_erase.mpr ⟨hba, hbA⟩
      rcases lt_or_gt_of_ne hbne with h | h
      · simp [not_lt.mpr h.le, not_lt.mpr ((hq_same b hb').2 (hp'.2 h)).1.le]
      · simp [h, ((hq_same b hb').1 (hp'.1 h)).1]
  have hek_mem' : (Pi.single k 1 : I → ℕ) ∈ (primVecs I L').erase a' :=
    Finset.mem_erase.mpr ⟨hne.symm, single_mem_primVecs hL' k⟩
  have hp₀_ek_neg : dotQ d (Pi.single k 1) p₀ < 0 := by
    rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hp₀_ek; linarith
  have hτ'₁_ek : τ'₁.sign (Pi.single k 1) = false := by
    rw [chamberOfPoint_sign hq'₁_ne (single_mem_primVecs hL' k)]
    simp [not_lt.mpr ((hq'_same _ hek_mem').2 hp₀_ek_neg).1.le]
  have hτ'₂_ek : τ'₂.sign (Pi.single k 1) = false := by
    rw [chamberOfPoint_sign hq'₂_ne (single_mem_primVecs hL' k)]
    simp [not_lt.mpr ((hq'_same _ hek_mem').2 hp₀_ek_neg).2.le]
  refine ⟨τ'₁, τ'₂, σ₁, σ₂, hnn', hnn, ?_⟩
  rw [mutatedEval_eq_pos hB₀ hU k hL' hτ'₁_ek (inChamber_chamberOfPoint hq'₁_ne) hq₁_ne,
    mutatedEval_eq_pos hB₀ hU k hL' hτ'₂_ek (inChamber_chamberOfPoint hq'₂_ne) hq₂_ne]
  have hcancel : (initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
      mutGroupPos hB₀ hU k L' ⟨(canonicalDiagram hB₀ hU L).eval σ₁,
        canonicalDiagram_mem_boundedPos hB₀ hU k hL
          (pullback_pos_sign_ek hL' hτ'₁_ek (inChamber_chamberOfPoint hq'₁_ne) hq₁_ne)⟩)⁻¹ *
      (initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
      mutGroupPos hB₀ hU k L' ⟨(canonicalDiagram hB₀ hU L).eval σ₂,
        canonicalDiagram_mem_boundedPos hB₀ hU k hL
          (pullback_pos_sign_ek hL' hτ'₂_ek (inChamber_chamberOfPoint hq'₂_ne) hq₂_ne)⟩) =
      mutGroupPos hB₀ hU k L'
        ((⟨(canonicalDiagram hB₀ hU L).eval σ₁,
            canonicalDiagram_mem_boundedPos hB₀ hU k hL
              (pullback_pos_sign_ek hL' hτ'₁_ek (inChamber_chamberOfPoint hq'₁_ne) hq₁_ne)⟩ :
          boundedPosSubgroup (L := L) hB₀ hU k)⁻¹ *
          ⟨(canonicalDiagram hB₀ hU L).eval σ₂,
            canonicalDiagram_mem_boundedPos hB₀ hU k hL
              (pullback_pos_sign_ek hL' hτ'₂_ek (inChamber_chamberOfPoint hq'₂_ne) hq₂_ne)⟩) := by
    rw [map_mul, map_inv]; group
  rw [hcancel]; congr 1

private theorem mutatedEval_incoming_init {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {j : I} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hnn' : NearNeg (primVecs I L') d (squareMatrixMutation B₀ k) (Pi.single j 1) σ'₁ σ'₂) :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ =
      initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' j := by
  let B' := squareMatrixMutation B₀ k
  let hB' := hB₀.squareMatrixMutation k
  let hU' := isUnit_det_squareMatrixMutation hB₀ hU k
  by_cases hjk : j = k
  · subst hjk; exact mutatedEval_crossing_ek hB₀ hU j hL' hnn'.1
  · have hne : (Pi.single j 1 : I → ℕ) ≠ Pi.single k 1 := fun heq ↦ by
      have := congr_fun heq j; simp [hjk] at this
    have hp_eq : -pStar B' (toIntVec (Pi.single j 1)) k = -B₀ k j := by
      simp [B', toIntVec_single, pStar_single]
    by_cases hB : B₀ k j ≤ 0
    · have ⟨hbj, hnatj⟩ := boundedNegPred_single_of_nonpos hjk hB
      have hp : 0 ≤ -pStar B' (toIntVec (Pi.single j 1)) k := by rw [hp_eq]; omega
      obtain ⟨τ'₁, τ'₂, σ₁, σ₂, hτ', hσ, hcross⟩ :=
        exists_nearNeg_lift_neg hB₀ hU k hL' hnn'.1.1 hne hbj hp
      rw [nearNeg_crossing_eq hB' hU' (mutatedEval hB₀ hU k L' hL')
        (fun hadj ↦ mutatedEval_wall_mem hB₀ hU k hL' hadj) hnn' hτ', hcross]
      rw [hnatj] at hσ
      have hD := (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).incoming_init hσ
      have hsub : (⟨((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₁)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₂,
          raySubgroup_le_boundedNegSubgroup hB₀ hU k
            (natMutNeg_boundedNegPred (hB₀.apply_self k) hbj)
            ((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).wall_mem
              (hnatj.symm ▸ hσ.1))⟩ :
          boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k) =
          ⟨initWallElem hB₀ hU (mutScale B₀ k * L') j,
            raySubgroup_le_boundedNegSubgroup hB₀ hU k hbj
              (initWallElem_mem_raySubgroup hB₀ hU _ j)⟩ := by
        apply Subtype.ext; exact hD
      rw [hsub]; exact mutGroupNeg_initWallElem hB₀ hU k j hjk hB L'
    · have hBpos : 0 ≤ B₀ k j := by omega
      have ⟨hbj, hnatj⟩ := boundedPosPred_single_of_nonneg hjk hBpos
      have hp : -pStar B' (toIntVec (Pi.single j 1)) k ≤ 0 := by rw [hp_eq]; omega
      obtain ⟨τ'₁, τ'₂, σ₁, σ₂, hτ', hσ, hcross⟩ :=
        exists_nearNeg_lift_pos hB₀ hU k hL' hnn'.1.1 hne hbj hp
      rw [nearNeg_crossing_eq hB' hU' (mutatedEval hB₀ hU k L' hL')
        (fun hadj ↦ mutatedEval_wall_mem hB₀ hU k hL' hadj) hnn' hτ', hcross]
      rw [hnatj] at hσ
      have hD := (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).incoming_init hσ
      have hsub : (⟨((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₁)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₂,
          raySubgroup_le_boundedPosSubgroup hB₀ hU k
            (natMutPos_boundedPosPred (hB₀.apply_self k) hbj)
            ((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).wall_mem
              (hnatj.symm ▸ hσ.1))⟩ :
          boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k) =
          ⟨initWallElem hB₀ hU (mutScale B₀ k * L') j,
            raySubgroup_le_boundedPosSubgroup hB₀ hU k hbj
              (initWallElem_mem_raySubgroup hB₀ hU _ j)⟩ := by
        apply Subtype.ext; exact hD
      rw [hsub]; exact mutGroupPos_initWallElem hB₀ hU k j hjk hBpos L'

private theorem mutatedEval_incoming_other {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {a' : I → ℕ} {σ'₁ σ'₂ : Chamber (primVecs I L') d}
    (hnot : ∀ j : I, a' ≠ Pi.single j 1)
    (hnn' : NearNeg (primVecs I L') d (squareMatrixMutation B₀ k) a' σ'₁ σ'₂) :
    (mutatedEval hB₀ hU k L' hL' σ'₁)⁻¹ * mutatedEval hB₀ hU k L' hL' σ'₂ = 1 := by
  let B' := squareMatrixMutation B₀ k
  let hB' := hB₀.squareMatrixMutation k
  let hU' := isUnit_det_squareMatrixMutation hB₀ hU k
  have hne : a' ≠ Pi.single k 1 := hnot k
  have hdot_ek : dotQ d (Pi.single k 1) (-pStarQ B' (toRatVec a')) =
      (d k : ℚ) * ((-pStar B' (toIntVec a') k : ℤ) : ℚ) := by
    rw [dotQ_single]
    have hrat : toRatVec a' = fun i ↦ (toIntVec a' i : ℚ) := by
      ext i; simp [toRatVec_apply, toIntVec_apply]
    rw [hrat, pStarQ_intCast]; simp
  by_cases hp : 0 ≤ -pStar B' (toIntVec a') k
  · by_cases hb : boundedNegPred B₀ k a'
    · obtain ⟨τ'₁, τ'₂, σ₁, σ₂, hτ', hσ, hcross⟩ :=
        exists_nearNeg_lift_neg hB₀ hU k hL' hnn'.1.1 hne hb hp
      rw [nearNeg_crossing_eq hB' hU' (mutatedEval hB₀ hU k L' hL')
        (fun hadj ↦ mutatedEval_wall_mem hB₀ hU k hL' hadj) hnn' hτ', hcross]
      have ha_not : ∀ j : I, natMutNeg B₀ k a' ≠ Pi.single j 1 := by
        intro j hj
        by_cases hjk : j = k
        · rw [hjk] at hj
          exact not_boundedNegPred_single (hB₀.apply_self k)
            (hj ▸ natMutNeg_boundedNegPred (hB₀.apply_self k) hb)
        · have ha'_eq : a' = natMutNeg B₀ k (Pi.single j 1) := by
            rw [← hj, natMutNeg_involutive (hB₀.apply_self k) hb]
          have hBpos : 0 < B₀ k j := by
            by_contra hle; push Not at hle
            rw [(boundedNegPred_single_of_nonpos hjk hle).2] at ha'_eq
            exact hnot j ha'_eq
          have hmp : mutPrimalNeg B₀ k (toIntVec (Pi.single j 1)) =
              toIntVec (Pi.single j 1) + (B₀ k j) • (Pi.single k 1 : I → ℤ) := by
            ext i
            by_cases hi : i = k
            · rw [hi, mutPrimalNeg_apply]
              have hpos : (B₀ k j)⁺ = B₀ k j := by simp [hBpos.le]
              simp [toIntVec_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Ne.symm hjk, hpos]
            · simp [mutPrimalNeg_apply, hi]
          have hbj : boundedNegPred B₀ k (Pi.single j 1) := by
            rw [boundedNegPred_iff_mutPrimalNeg_nonneg, hmp]
            simp [toIntVec_single, Ne.symm hjk, hBpos.le]
          have htoint : toIntVec a' =
              toIntVec (Pi.single j 1) + (B₀ k j) • (Pi.single k 1 : I → ℤ) := by
            rw [ha'_eq, toIntVec_natMutNeg hbj, hmp]
          have hp_neg : -pStar B' (toIntVec a') k = -B₀ k j := by
            rw [htoint, pStar_add, pStar_smul, toIntVec_single]
            simp [B', pStar_single, hB₀.apply_self k]
          omega
      have hD1 := (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).incoming_other ha_not hσ
      have hsub : (⟨((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₁)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₂,
          raySubgroup_le_boundedNegSubgroup hB₀ hU k
            (natMutNeg_boundedNegPred (hB₀.apply_self k) hb)
            ((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).wall_mem hσ.1)⟩ :
          boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k) = 1 := Subtype.ext hD1
      rw [hsub, map_one]
    · by_cases hp0 : pStar B' (toIntVec a') k = 0
      · obtain ⟨τ'₁, τ'₂, hτ', hτ'_ek⟩ := exists_nearNeg_with_ek_sign hB' primVecs_isPrimVec
          hnn'.1.1 k (single_mem_primVecs hL' k) hne hp0 true
        rw [nearNeg_crossing_eq hB' hU' (mutatedEval hB₀ hU k L' hL')
          (fun hadj ↦ mutatedEval_wall_mem hB₀ hU k hL' hadj) hnn' hτ']
        exact mutatedEval_crossing_ne_ek_neg_not_bounded hB₀ hU k hL' hτ'.1 hne hτ'_ek hb
      · have hp_pos : 0 < -pStar B' (toIntVec a') k := by omega
        have hdot_pos : 0 < dotQ d (Pi.single k 1)
            (-pStarQ (squareMatrixMutation B₀ k) (toRatVec a')) := by
          change 0 < dotQ d (Pi.single k 1) (-pStarQ B' (toRatVec a'))
          rw [hdot_ek]; exact mul_pos (by exact_mod_cast hB₀.pos k) (by exact_mod_cast hp_pos)
        have hσ'₁_ek : σ'₁.sign (Pi.single k 1) = true := by
          rw [hnn'.2 (Pi.single k 1) (single_mem_primVecs hL' k) hdot_pos.ne']
          simp [hdot_pos]
        exact mutatedEval_crossing_ne_ek_neg_not_bounded hB₀ hU k hL' hnn'.1 hne hσ'₁_ek hb
  · have hp_neg : -pStar B' (toIntVec a') k < 0 := by omega
    by_cases hb : boundedPosPred B₀ k a'
    · obtain ⟨τ'₁, τ'₂, σ₁, σ₂, hτ', hσ, hcross⟩ :=
        exists_nearNeg_lift_pos hB₀ hU k hL' hnn'.1.1 hne hb hp_neg.le
      rw [nearNeg_crossing_eq hB' hU' (mutatedEval hB₀ hU k L' hL')
        (fun hadj ↦ mutatedEval_wall_mem hB₀ hU k hL' hadj) hnn' hτ', hcross]
      have ha_not : ∀ j : I, natMutPos B₀ k a' ≠ Pi.single j 1 := by
        intro j hj
        by_cases hjk : j = k
        · rw [hjk] at hj
          exact not_boundedPosPred_single (hB₀.apply_self k)
            (hj ▸ natMutPos_boundedPosPred (hB₀.apply_self k) hb)
        · have ha'_eq : a' = natMutPos B₀ k (Pi.single j 1) := by
            rw [← hj, natMutPos_involutive (hB₀.apply_self k) hb]
          have hBneg : B₀ k j < 0 := by
            by_contra hge; push Not at hge
            rw [(boundedPosPred_single_of_nonneg hjk hge).2] at ha'_eq
            exact hnot j ha'_eq
          have hmp : mutPrimalPos B₀ k (toIntVec (Pi.single j 1)) =
              toIntVec (Pi.single j 1) + (-B₀ k j) • (Pi.single k 1 : I → ℤ) := by
            ext i
            by_cases hi : i = k
            · rw [hi, mutPrimalPos_apply]
              have hnegp : (B₀ k j)⁻ = -B₀ k j := by simp [hBneg.le]
              simp [toIntVec_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Ne.symm hjk, hnegp]
            · simp [mutPrimalPos_apply, hi]
          have hbj : boundedPosPred B₀ k (Pi.single j 1) := by
            rw [boundedPosPred_iff_mutPrimalPos_nonneg, hmp]
            simp only [Pi.add_apply, toIntVec_single, Pi.single_apply, Ne.symm hjk, ↓reduceIte,
              zero_add, Pi.smul_apply, smul_eq_mul, mul_one]; omega
          have htoint : toIntVec a' =
              toIntVec (Pi.single j 1) + (-B₀ k j) • (Pi.single k 1 : I → ℤ) := by
            rw [ha'_eq, toIntVec_natMutPos hbj, hmp]
          have hp_pos' : -pStar B' (toIntVec a') k = -B₀ k j := by
            rw [htoint, pStar_add, pStar_smul, toIntVec_single]
            simp [B', pStar_single, hB₀.apply_self k]
          omega
      have hD1 := (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).incoming_other ha_not hσ
      have hsub : (⟨((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₁)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval σ₂,
          raySubgroup_le_boundedPosSubgroup hB₀ hU k
            (natMutPos_boundedPosPred (hB₀.apply_self k) hb)
            ((canonicalDiagram hB₀ hU (mutScale B₀ k * L')).wall_mem hσ.1)⟩ :
          boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k) = 1 := Subtype.ext hD1
      rw [hsub, map_one]
    · have hdot_neg : dotQ d (Pi.single k 1)
          (-pStarQ (squareMatrixMutation B₀ k) (toRatVec a')) < 0 := by
        change dotQ d (Pi.single k 1) (-pStarQ B' (toRatVec a')) < 0
        rw [hdot_ek]
        have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
        have hpQ : ((-pStar B' (toIntVec a') k : ℤ) : ℚ) < 0 := by exact_mod_cast hp_neg
        nlinarith
      have hσ'₁_ek : σ'₁.sign (Pi.single k 1) = false := by
        rw [hnn'.2 (Pi.single k 1) (single_mem_primVecs hL' k) hdot_neg.ne]
        simp [not_lt.mpr hdot_neg.le]
      exact mutatedEval_crossing_ne_ek_pos_not_bounded hB₀ hU k hL' hnn'.1 hne hσ'₁_ek hb

private noncomputable def mutatedDiagram {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ) (hL' : 1 ≤ L') :
    ScatteringDiagram (hB₀.squareMatrixMutation k)
      (isUnit_det_squareMatrixMutation hB₀ hU k) L' where
  eval := mutatedEval hB₀ hU k L' hL'
  eval_pos := mutatedEval_posChamber hB₀ hU k hL'
  wall_mem hadj := mutatedEval_wall_mem hB₀ hU k hL' hadj
  incoming_init hnn := mutatedEval_incoming_init hB₀ hU k hL' hnn
  incoming_other hnot hnn := mutatedEval_incoming_other hB₀ hU k hL' hnot hnn

public section

/-- Mutation invariance of `canonicalDiagram` on the positive `e_k`-half-space `H_{e_k}^+(B')`. -/
theorem canonicalDiagram_mut_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = true)
    {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
    (hq : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualNegQ B₀ k q') ≠ 0) :
    (canonicalDiagram (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L').eval σ' =
      mutGroupNeg hB₀ hU k L'
        ⟨(initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
              (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq),
          canonicalDiagram_mem_boundedNeg hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_neg_sign_ek hL' hσ' hq' hq)⟩ := by
  rw [← eq_canonicalDiagram (mutatedDiagram hB₀ hU k L' hL')]
  exact mutatedEval_eq_neg hB₀ hU k hL' hσ' hq' hq

/-- Mutation invariance of `canonicalDiagram` on the negative `e_k`-half-space `H_{e_k}^-(B')`. -/
theorem canonicalDiagram_mut_neg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = false)
    {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
    (hq : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualPosQ B₀ k q') ≠ 0) :
    (canonicalDiagram (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L').eval σ' =
      initWallElem (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
        mutGroupPos hB₀ hU k L'
          ⟨(canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
              (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq),
            canonicalDiagram_mem_boundedPos hB₀ hU k
              (le_trans hL' (le_mutScale_mul B₀ k L'))
              (pullback_pos_sign_ek hL' hσ' hq' hq)⟩ := by
  rw [← eq_canonicalDiagram (mutatedDiagram hB₀ hU k L' hL')]
  exact mutatedEval_eq_pos hB₀ hU k hL' hσ' hq' hq

end

end MutationInvarianceSection

end TauCeti
