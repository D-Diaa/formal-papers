module

public import PaperLib.Analysis.InnerFunctionRegularity.FinePolarColoring

import PaperLib.Analysis.InnerFunctionRegularity.DyadicWindowPacking
import PaperLib.Analysis.InnerFunctionRegularity.FineContourSeparation
import PaperLib.Analysis.InnerFunctionRegularity.FinePolarFrontier
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Carleson Window Estimate and Garnett–Cohn Contour Existence

Proves that the boundary edges of the adaptive fine polar contour form a Carleson sequence in
`Metric.ball (0 : ℂ) 1` (`Complex.garnettFineContour_carlesonSequence`) and establishes the full
Garnett–Cohn Carleson contour theorem (`Complex.garnett_exists_carlesonContour_of_bounded`) for any
bounded holomorphic function on the unit disc under standard Lean axioms.

## Main declarations

- `Complex.garnettFineContour_carlesonSequence`
- `Complex.garnett_exists_carlesonContour_of_bounded`
-/

public section

namespace Complex

open Function Metric Real Set
open PaperLib.Analysis.InnerFunctionRegularity
open scoped ENNReal

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private def edgeIsInner {M N S : ℕ} : GarnettFineEdge M N S → Bool
  | .coreCirc _ | .innerCirc _ _ | .annCirc _ | .innerRad _ _ => true
  | .outerCirc _ _ _ | .outerTransCirc _ _ _ | .outerRad _ _ _ => false

private def outerBox {M N S : ℕ} : GarnettFineEdge M N S → GarnettDyadicBox
  | .outerCirc b _ _ | .outerTransCirc b _ _ | .outerRad b _ _ => b
  | _ => ⟨0, 0, by norm_num⟩

private def boxLeft (b : GarnettDyadicBox) : GarnettDyadicBox where
  depth := b.depth
  idx := if b.idx = 0 then 32 * 2 ^ b.depth - 1 else b.idx - 1
  idx_lt := by
    have := b.idx_lt
    have hpow : 0 < 32 * 2 ^ b.depth := by positivity
    split_ifs <;> omega

private lemma boxLeft_depth (b : GarnettDyadicBox) : (boxLeft b).depth = b.depth := rfl

private lemma boxLeft_angleRight {b : GarnettDyadicBox} (hb : 0 < b.idx) :
    (boxLeft b).angleRight = b.angleLeft := by
  have hw : (boxLeft b).width = b.width := by
    rw [GarnettDyadicBox.width_def, GarnettDyadicBox.width_def, boxLeft_depth]
  rw [GarnettDyadicBox.angleRight_def, GarnettDyadicBox.angleLeft_def, hw]
  have hidx : (boxLeft b).idx = b.idx - 1 := by
    dsimp only [boxLeft]; exact ite_eq_right hb.ne'
  rw [hidx, Nat.cast_sub (Nat.succ_le_of_lt hb), Nat.cast_one, sub_add_cancel]

private lemma boxLeft_parent {b : GarnettDyadicBox} (hb : 0 < b.depth) (hi : 0 < b.idx)
    (heven : b.idx % 2 = 0) :
    (boxLeft b).parent hb = boxLeft (b.parent hb) := by
  refine GarnettDyadicBox.ext rfl ?_
  have h1 : (boxLeft b).idx = b.idx - 1 := by
    dsimp only [boxLeft]; exact ite_eq_right hi.ne'
  have hp_pos : 0 < b.idx / 2 := by omega
  have h2 : (boxLeft (b.parent hb)).idx = b.idx / 2 - 1 := by
    dsimp only [boxLeft]; rw [GarnettDyadicBox.parent_idx]; exact ite_eq_right hp_pos.ne'
  change (boxLeft b).idx / 2 = (boxLeft (b.parent hb)).idx
  rw [h1, h2]
  omega

private lemma parent_angleLeft_of_even {b : GarnettDyadicBox} (hb : 0 < b.depth)
    (heven : b.idx % 2 = 0) :
    (b.parent hb).angleLeft = b.angleLeft := by
  have hw : (b.parent hb).width = 2 * b.width := by
    have h := GarnettDyadicBox.width_eq_pow_mul (b.parent hb) b (Nat.sub_le _ _)
    have hd : b.depth - (b.parent hb).depth = 1 := by
      rw [GarnettDyadicBox.parent_depth]; omega
    rwa [hd, pow_one] at h
  rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.angleLeft_def, hw,
    GarnettDyadicBox.parent_idx]
  have heq : ((b.idx / 2 : ℕ) : ℝ) * 2 = (b.idx : ℝ) := by
    exact_mod_cast (show (b.idx / 2) * 2 = b.idx by omega)
  calc ((b.idx / 2 : ℕ) : ℝ) * (2 * b.width)
      = (((b.idx / 2 : ℕ) : ℝ) * 2) * b.width := by ring
    _ = (b.idx : ℝ) * b.width := by rw [heq]

private lemma leftCell_outerCirc_eq {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : GarnettDyadicBox) (i : Fin (N - 1)) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M N S).leftCell hM hN hS =
      .outer b ⟨i.1, by omega⟩ j := rfl

private lemma rightCell_outerCirc_eq {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : GarnettDyadicBox) (i : Fin (N - 1)) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M N S).rightCell hM hN hS =
      .outer b ⟨i.1 + 1, by have := i.isLt; omega⟩ j := rfl

private lemma leftCell_outerTransCirc_eq {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerTransCirc b hb j : GarnettFineEdge M N S).leftCell hM hN hS =
      .outer (b.parent hb) ⟨N - 1, by omega⟩ ⟨(b.idx % 2) * S + j.1 / 2, by
        have hj := j.isLt
        have hm : b.idx % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt b.idx two_pos)
        have hdiv : j.1 / 2 < S := Nat.div_lt_of_lt_mul (by omega)
        nlinarith⟩ := rfl

private lemma rightCell_outerTransCirc_eq {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerTransCirc b hb j : GarnettFineEdge M N S).rightCell hM hN hS =
      .outer b ⟨0, by omega⟩ j := rfl

private lemma leftCell_outerRad_eq {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : GarnettDyadicBox) (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M N S).leftCell hM hN hS =
      if j.1 = 0 then .outer (boxLeft b) i ⟨2 * S - 1, by omega⟩
      else .outer b i ⟨j.1 - 1, by have := j.isLt; omega⟩ := rfl

private lemma rightCell_outerRad_eq {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : GarnettDyadicBox) (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M N S).rightCell hM hN hS =
      .outer b i j := rfl

private lemma toSubarc_outerCirc_eq {M N S : ℕ} (r₀ : ℝ)
    (b : GarnettDyadicBox) (i : Fin (N - 1)) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M N S).toSubarc r₀ =
      .circular (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S) := rfl

private lemma toSubarc_outerTransCirc_eq {M N S : ℕ} (r₀ : ℝ)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerTransCirc b hb j : GarnettFineEdge M N S).toSubarc r₀ =
      .circular b.radLo
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S) := rfl

private lemma toSubarc_outerRad_eq {M N S : ℕ} (r₀ : ℝ)
    (b : GarnettDyadicBox) (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M N S).toSubarc r₀ =
      .radial (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S) := rfl

private lemma toSubarc_coreCirc_eq {M N S : ℕ} (r₀ : ℝ) (j : Fin (64 * S)) :
    (GarnettFineEdge.coreCirc j : GarnettFineEdge M N S).toSubarc r₀ =
      .circular r₀ ((j.1 : ℝ) * fineInnerAngStep S)
        (((j.1 : ℝ) + 1) * fineInnerAngStep S) := rfl

private lemma toSubarc_innerCirc_eq {M N S : ℕ} (r₀ : ℝ)
    (k : Fin (M - 1)) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerCirc k j : GarnettFineEdge M N S).toSubarc r₀ =
      .circular (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M)
        ((j.1 : ℝ) * fineInnerAngStep S) (((j.1 : ℝ) + 1) * fineInnerAngStep S) := rfl

private lemma toSubarc_annCirc_eq {M N S : ℕ} (r₀ : ℝ) (j : Fin (64 * S)) :
    (GarnettFineEdge.annCirc j : GarnettFineEdge M N S).toSubarc r₀ =
      .circular annulusRadLo ((j.1 : ℝ) * fineInnerAngStep S)
        (((j.1 : ℝ) + 1) * fineInnerAngStep S) := rfl

private lemma toSubarc_innerRad_eq {M N S : ℕ} (r₀ : ℝ)
    (k : Fin M) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerRad k j : GarnettFineEdge M N S).toSubarc r₀ =
      .radial (r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M)
        (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M)
        ((j.1 : ℝ) * fineInnerAngStep S) := rfl

private lemma box_eq_of_depth_eq_angleLeft_eq {b₁ b₂ : GarnettDyadicBox}
    (hd : b₁.depth = b₂.depth) (ha : b₁.angleLeft = b₂.angleLeft) : b₁ = b₂ := by
  have hw : b₁.width = b₂.width := by
    rw [GarnettDyadicBox.width_def, GarnettDyadicBox.width_def, hd]
  rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.angleLeft_def, hw] at ha
  have hidx : (b₁.idx : ℝ) = (b₂.idx : ℝ) := mul_right_cancel₀ b₂.width_pos.ne' ha
  exact GarnettDyadicBox.ext hd (by exact_mod_cast hidx)

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ ↦ hg x
      linarith

private lemma sum_range_half_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have heq : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-! ### 1. Boundary Edge Classification and Ancestor Charging -/

section BoundaryClassification

private lemma outerEdge_midpoint_weight_and_angle {ε : ℝ}
    {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (he : edgeIsInner e = false) :
    let b := outerBox e
    let m := (e.toSubarc (fineCoreRadius ε)).midpoint
    b.width / 2 ≤ 1 - ‖m‖ ∧ 1 - ‖m‖ ≤ b.width ∧ 0 < ‖m‖ ∧
      ∃ θ ∈ Icc b.angleLeft b.angleRight, m = pcirc ‖m‖ θ := by
  let S := fineNSub ε
  let N := fineNSub ε
  have hS : 0 < S := fineNSub_pos ε
  have hN : 0 < N := fineNSub_pos ε
  cases e with
  | coreCirc _ => simp [edgeIsInner] at he
  | innerCirc _ _ => simp [edgeIsInner] at he
  | annCirc _ => simp [edgeIsInner] at he
  | innerRad _ _ => simp [edgeIsInner] at he
  | outerCirc b i j =>
      dsimp only [outerBox]
      let r := b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N
      let θ := ((b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S) +
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S)) / 2
      have hm_eq : ((GarnettFineEdge.outerCirc b i j :
          GarnettFineEdge (fineInnerNRad ε) N S).toSubarc (fineCoreRadius ε)).midpoint =
            pcirc r θ := by
        rw [toSubarc_outerCirc_eq, DiskCarlesonSubarc.midpoint_circular]
      have hr_lo : 1 - b.width ≤ r := by
        dsimp [r]; rw [← GarnettDyadicBox.radLo_def]
        have := fineOuterRadStep_nonneg b N; nlinarith
      have hr_hi : r ≤ 1 - b.width / 2 := by
        dsimp [r]; rw [← GarnettDyadicBox.radHi_def]
        have := fineOuter_rad_hi_le b (by have := i.isLt; omega : i.1 + 1 ≤ N) hN
        push_cast at this; exact this
      have hr_pos : 0 < r := by linarith [b.width_lt_quarter]
      have hnorm : ‖pcirc r θ‖ = r := norm_pcirc hr_pos.le θ
      have hj1 : (j.1 : ℝ) + 1 ≤ (2 * S : ℝ) := by exact_mod_cast j.isLt
      have hθ_step := fineOuterAngStep_nonneg b S
      have hmul : ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b S ≤ b.width := by
        calc ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b S
            ≤ ((j.1 : ℝ) + 1) * fineOuterAngStep b S :=
              mul_le_mul_of_nonneg_right (by linarith) hθ_step
          _ ≤ (2 * (S : ℝ)) * (b.width / (2 * (S : ℝ))) := by
              rw [fineOuterAngStep_def]
              exact mul_le_mul_of_nonneg_right hj1
                (div_nonneg b.width_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
          _ = b.width := by field_simp [Nat.cast_ne_zero.mpr hS.ne']
      have hθ_mem : θ ∈ Icc b.angleLeft b.angleRight := by
        rw [GarnettDyadicBox.angleRight_eq_angleLeft_add_width]
        have hθ_eq : θ = b.angleLeft + ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b S := by
          dsimp [θ]; ring
        rw [hθ_eq]
        exact ⟨by nlinarith, by linarith⟩
      rw [hm_eq, hnorm]
      exact ⟨by linarith, by linarith, hr_pos, θ, hθ_mem, rfl⟩
  | outerTransCirc b hb j =>
      dsimp only [outerBox]
      let r := b.radLo
      let θ := ((b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S) +
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S)) / 2
      have hm_eq : ((GarnettFineEdge.outerTransCirc b hb j :
          GarnettFineEdge (fineInnerNRad ε) N S).toSubarc (fineCoreRadius ε)).midpoint =
            pcirc r θ := by
        rw [toSubarc_outerTransCirc_eq, DiskCarlesonSubarc.midpoint_circular]
      have hr_lo : 1 - b.width ≤ r := b.radLo_def.le
      have hr_hi : r ≤ 1 - b.width / 2 := b.radLo_lt_radHi.le.trans b.radHi_def.le
      have hr_pos : 0 < r := b.radLo_pos
      have hnorm : ‖pcirc r θ‖ = r := norm_pcirc hr_pos.le θ
      have hj1 : (j.1 : ℝ) + 1 ≤ (2 * S : ℝ) := by exact_mod_cast j.isLt
      have hθ_step := fineOuterAngStep_nonneg b S
      have hmul : ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b S ≤ b.width := by
        calc ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b S
            ≤ ((j.1 : ℝ) + 1) * fineOuterAngStep b S :=
              mul_le_mul_of_nonneg_right (by linarith) hθ_step
          _ ≤ (2 * (S : ℝ)) * (b.width / (2 * (S : ℝ))) := by
              rw [fineOuterAngStep_def]
              exact mul_le_mul_of_nonneg_right hj1
                (div_nonneg b.width_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
          _ = b.width := by field_simp [Nat.cast_ne_zero.mpr hS.ne']
      have hθ_mem : θ ∈ Icc b.angleLeft b.angleRight := by
        rw [GarnettDyadicBox.angleRight_eq_angleLeft_add_width]
        have hθ_eq : θ = b.angleLeft + ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b S := by
          dsimp [θ]; ring
        rw [hθ_eq]
        exact ⟨by nlinarith, by linarith⟩
      rw [hm_eq, hnorm]
      exact ⟨by linarith, by linarith, hr_pos, θ, hθ_mem, rfl⟩
  | outerRad b i j =>
      dsimp only [outerBox]
      let r := ((b.radLo + (i.1 : ℝ) * fineOuterRadStep b N) +
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)) / 2
      let θ := b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S
      have hm_eq : ((GarnettFineEdge.outerRad b i j :
          GarnettFineEdge (fineInnerNRad ε) N S).toSubarc (fineCoreRadius ε)).midpoint =
            pcirc r θ := by
        rw [toSubarc_outerRad_eq, DiskCarlesonSubarc.midpoint_radial]
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      have hr_lo : 1 - b.width ≤ r := by
        dsimp [r]; rw [← GarnettDyadicBox.radLo_def]
        have := fineOuterRadStep_nonneg b N; nlinarith
      have hr_hi : r ≤ 1 - b.width / 2 := by
        dsimp [r]; rw [← GarnettDyadicBox.radHi_def]
        have h1 := fineOuter_rad_hi_le b i.isLt hN; push_cast at h1
        have := fineOuterRadStep_nonneg b N
        nlinarith
      have hr_pos : 0 < r := by linarith [b.width_lt_quarter]
      have hnorm : ‖pcirc r θ‖ = r := norm_pcirc hr_pos.le θ
      have hj1 : (j.1 : ℝ) ≤ (2 * S : ℝ) := by exact_mod_cast j.isLt.le
      have hθ_step := fineOuterAngStep_nonneg b S
      have hmul : (j.1 : ℝ) * fineOuterAngStep b S ≤ b.width := by
        calc (j.1 : ℝ) * fineOuterAngStep b S
            ≤ (2 * (S : ℝ)) * (b.width / (2 * (S : ℝ))) := by
              rw [fineOuterAngStep_def]
              exact mul_le_mul_of_nonneg_right hj1
                (div_nonneg b.width_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
          _ = b.width := by field_simp [Nat.cast_ne_zero.mpr hS.ne']
      have hθ_mem : θ ∈ Icc b.angleLeft b.angleRight := by
        rw [GarnettDyadicBox.angleRight_eq_angleLeft_add_width]
        exact ⟨by dsimp [θ]; nlinarith, by dsimp [θ]; linarith⟩
      rw [hm_eq, hnorm]
      exact ⟨by linarith, by linarith, hr_pos, θ, hθ_mem, rfl⟩

private lemma outerRad_zero_ancestor_aux (f : ℂ → ℂ) (ε : ℝ) :
    ∀ (d : ℕ) (b : GarnettDyadicBox), b.depth = d → 0 < b.idx →
      ¬ garnettDyadicOsc f ε b → ¬ garnettDyadicOsc f ε (boxLeft b) →
      garnettDyadicIn f ε (boxLeft b) ≠ garnettDyadicIn f ε b →
      (∃ k : Fin 32, b.angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)) ∨
        ∃ q : GarnettDyadicBox, q.depth ≤ b.depth ∧
          (garnettDyadicOsc f ε q ∨ isGarnettTransBox f ε q) ∧
          (b.angleLeft = q.angleLeft ∨ b.angleLeft = q.angleRight) := by
  intro d
  induction d with
  | zero =>
      intro b hd _ _ _ _
      left
      have hidx : b.idx < 32 := by
        have hlt := b.idx_lt
        rw [hd, pow_zero, mul_one] at hlt
        exact hlt
      refine ⟨⟨b.idx, hidx⟩, ?_⟩
      rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def, hd, pow_zero, mul_one]
  | succ d' ih =>
      intro b hd hi hnosc hnosc_l hin_ne
      have hb_pos : 0 < b.depth := by omega
      have hbl_pos : 0 < (boxLeft b).depth := by rw [boxLeft_depth]; exact hb_pos
      rcases Nat.mod_two_eq_zero_or_one b.idx with heven | hodd
      · let p := b.parent hb_pos
        let pl := boxLeft p
        have hpl_eq : (boxLeft b).parent hbl_pos = pl := boxLeft_parent hb_pos hi heven
        have hpa : p.angleLeft = b.angleLeft := parent_angleLeft_of_even hb_pos heven
        by_cases hposc : garnettDyadicOsc f ε p
        · right; exact ⟨b, le_rfl, Or.inr ⟨hb_pos, hnosc, Or.inl hposc⟩, Or.inl rfl⟩
        · by_cases hplosc : garnettDyadicOsc f ε pl
          · right
            refine ⟨boxLeft b, (boxLeft_depth b).le, Or.inr ⟨hbl_pos, hnosc_l, Or.inl ?_⟩,
              Or.inr (boxLeft_angleRight hi).symm⟩
            rwa [hpl_eq]
          · by_cases hflip : garnettDyadicIn f ε b ≠ garnettDyadicIn f ε p
            · right; exact ⟨b, le_rfl, Or.inr ⟨hb_pos, hnosc, Or.inr hflip⟩, Or.inl rfl⟩
            · by_cases hflipl : garnettDyadicIn f ε (boxLeft b) ≠ garnettDyadicIn f ε pl
              · right
                refine ⟨boxLeft b, (boxLeft_depth b).le,
                  Or.inr ⟨hbl_pos, hnosc_l, Or.inr ?_⟩, Or.inr (boxLeft_angleRight hi).symm⟩
                rwa [hpl_eq]
              · push Not at hflip hflipl
                have hp_ne : garnettDyadicIn f ε pl ≠ garnettDyadicIn f ε p := by
                  rwa [← hflipl, ← hflip]
                have hp_d : p.depth = d' := by rw [GarnettDyadicBox.parent_depth]; omega
                have hp_i : 0 < p.idx := by rw [GarnettDyadicBox.parent_idx]; omega
                rcases ih p hp_d hp_i hposc hplosc hp_ne with ⟨k, hk⟩ | ⟨q, hqd, hqo, hqa⟩
                · left; exact ⟨k, hpa ▸ hk⟩
                · right
                  refine ⟨q, hqd.trans (by rw [hp_d, hd]; omega), hqo, hpa ▸ hqa⟩
      · have hpar_eq : (boxLeft b).parent hbl_pos = b.parent hb_pos := by
          refine GarnettDyadicBox.ext rfl ?_
          have h1 : (boxLeft b).idx = b.idx - 1 := by
            dsimp only [boxLeft]; exact ite_eq_right hi.ne'
          change (boxLeft b).idx / 2 = (b.parent hb_pos).idx
          rw [h1, GarnettDyadicBox.parent_idx]
          omega
        by_cases hflip : garnettDyadicIn f ε b ≠ garnettDyadicIn f ε (b.parent hb_pos)
        · right; exact ⟨b, le_rfl, Or.inr ⟨hb_pos, hnosc, Or.inr hflip⟩, Or.inl rfl⟩
        · push Not at hflip
          have hflipl :
              garnettDyadicIn f ε (boxLeft b) ≠
                garnettDyadicIn f ε ((boxLeft b).parent hbl_pos) := by
            rw [hpar_eq, ← hflip]; exact hin_ne
          right
          exact ⟨boxLeft b, (boxLeft_depth b).le, Or.inr ⟨hbl_pos, hnosc_l, Or.inr hflipl⟩,
            Or.inr (boxLeft_angleRight hi).symm⟩

private lemma outerRad_zero_ancestor_charge {f : ℂ → ℂ} {ε : ℝ}
    (hM : 2 ≤ fineInnerNRad ε) (hN : 2 ≤ fineNSub ε) (hS : 1 ≤ fineNSub ε)
    {b : GarnettDyadicBox} {i : Fin (fineNSub ε)} {j : Fin (2 * fineNSub ε)} (hj : j.1 = 0)
    (hcol : garnettFineColor f ε
        ((GarnettFineEdge.outerRad b i j :
          GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)).leftCell hM hN hS) ≠
      garnettFineColor f ε
        ((GarnettFineEdge.outerRad b i j :
          GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)).rightCell hM hN hS)) :
    (∃ k : Fin 32, b.angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)) ∨
      ∃ q : GarnettDyadicBox, q.depth ≤ b.depth ∧
        (garnettDyadicOsc f ε q ∨ isGarnettTransBox f ε q) ∧
        (b.angleLeft = q.angleLeft ∨ b.angleLeft = q.angleRight) := by
  by_cases hi : b.idx = 0
  · left
    refine ⟨⟨0, by decide⟩, ?_⟩
    rw [GarnettDyadicBox.angleLeft_def, hi]
    simp
  · have hi_pos : 0 < b.idx := Nat.pos_of_ne_zero hi
    by_cases hosc : garnettDyadicOsc f ε b
    · right; exact ⟨b, le_rfl, Or.inl hosc, Or.inl rfl⟩
    · by_cases hosc_l : garnettDyadicOsc f ε (boxLeft b)
      · right; exact ⟨boxLeft b, (boxLeft_depth b).le, Or.inl hosc_l,
          Or.inr (boxLeft_angleRight hi_pos).symm⟩
      · rw [leftCell_outerRad_eq, ite_eq_left hj, rightCell_outerRad_eq,
          garnettFineColor_outer_not_osc hosc_l, garnettFineColor_outer_not_osc hosc] at hcol
        exact outerRad_zero_ancestor_aux f ε b.depth b rfl hi_pos hosc hosc_l hcol

private noncomputable def lowEdgeFinset (ε : ℝ) :
    Finset (GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)) :=
  let M := fineInnerNRad ε
  let N := fineNSub ε
  let S := fineNSub ε
  (Finset.univ.image .coreCirc) ∪
  (Finset.univ.image fun p : Fin (M - 1) × Fin (64 * S) ↦ .innerCirc p.1 p.2) ∪
  (Finset.univ.image .annCirc) ∪
  (Finset.univ.image fun p : Fin M × Fin (64 * S) ↦ .innerRad p.1 p.2) ∪
  (Finset.univ.image fun p : Fin 32 × Fin (N - 1) × Fin (2 * S) ↦
    .outerCirc ⟨0, p.1.1, by rw [pow_zero, mul_one]; exact p.1.2⟩ p.2.1 p.2.2) ∪
  (Finset.univ.image fun p : Fin 32 × Fin N × Fin (2 * S) ↦
    .outerRad ⟨0, p.1.1, by rw [pow_zero, mul_one]; exact p.1.2⟩ p.2.1 p.2.2)

private lemma mem_lowEdgeFinset_of_inner {ε : ℝ}
    {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (he : edgeIsInner e = true) : e ∈ lowEdgeFinset ε := by
  dsimp only [lowEdgeFinset]
  cases e with
  | coreCirc j =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
  | innerCirc k j =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j)))))))
  | annCirc j =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
  | innerRad k j =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j)))))
  | outerCirc _ _ _ => simp [edgeIsInner] at he
  | outerTransCirc _ _ _ => simp [edgeIsInner] at he
  | outerRad _ _ _ => simp [edgeIsInner] at he

private lemma depth_zero_of_mem_lowEdgeFinset {ε : ℝ}
    {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (he : e ∈ lowEdgeFinset ε) (ho : edgeIsInner e = false) :
    (outerBox e).depth = 0 := by
  dsimp only [lowEdgeFinset] at he
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩
  · simp [edgeIsInner] at ho
  · simp [edgeIsInner] at ho
  · simp [edgeIsInner] at ho
  · simp [edgeIsInner] at ho
  · rfl
  · rfl

private lemma mem_lowEdgeFinset_norm_le {ε : ℝ} (hε₀ : 0 < ε)
    {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (he : e ∈ lowEdgeFinset ε) :
    ‖(e.toSubarc (fineCoreRadius ε)).midpoint‖ ≤ 1 - Real.pi / 32 := by
  let M := fineInnerNRad ε
  let r₀ := fineCoreRadius ε
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  have hM0 : 0 < M := fineInnerNRad_pos ε
  have hrstep := fineInnerRadStep_nonneg hr₁ M
  have hann : annulusRadLo ≤ 1 - Real.pi / 32 := by
    rw [annulusRadLo_def]; linarith [Real.pi_pos]
  cases e with
  | coreCirc j =>
      rw [toSubarc_coreCirc_eq, DiskCarlesonSubarc.midpoint_circular, norm_pcirc hr₀.le]
      exact hr₁.le.trans hann
  | innerCirc k j =>
      rw [toSubarc_innerCirc_eq, DiskCarlesonSubarc.midpoint_circular]
      have hnn : 0 ≤ r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M := by positivity
      rw [norm_pcirc hnn]
      have hk1 : k.1 + 1 ≤ M := by have := k.isLt; omega
      have := fineInner_rad_hi_le hr₁ hk1 hM0
      push_cast at this; exact this.trans hann
  | annCirc j =>
      rw [toSubarc_annCirc_eq, DiskCarlesonSubarc.midpoint_circular, norm_pcirc annulusRadLo_pos.le]
      exact hann
  | innerRad k j =>
      rw [toSubarc_innerRad_eq, DiskCarlesonSubarc.midpoint_radial]
      have hnn : 0 ≤ ((r₀ + (k.1 : ℝ) * fineInnerRadStep r₀ M) +
          (r₀ + ((k.1 : ℝ) + 1) * fineInnerRadStep r₀ M)) / 2 := by positivity
      rw [norm_pcirc hnn]
      have hk1 : k.1 + 1 ≤ M := by have := k.isLt; omega
      have h0 := fineInner_rad_hi_le hr₁ k.isLt.le hM0
      have h1 := fineInner_rad_hi_le hr₁ hk1 hM0
      push_cast at h0 h1; linarith [hann]
  | outerCirc b i j =>
      have hd0 : b.depth = 0 := depth_zero_of_mem_lowEdgeFinset he rfl
      obtain ⟨h1, _, _, _⟩ := outerEdge_midpoint_weight_and_angle (e := .outerCirc b i j) rfl
      have hw : b.width = 2 * Real.pi / 32 := by
        rw [GarnettDyadicBox.width_def, hd0, pow_zero, mul_one]
      dsimp only [outerBox] at h1; linarith
  | outerTransCirc b hb j =>
      exact absurd (depth_zero_of_mem_lowEdgeFinset he rfl) hb.ne'
  | outerRad b i j =>
      have hd0 : b.depth = 0 := depth_zero_of_mem_lowEdgeFinset he rfl
      obtain ⟨h1, _, _, _⟩ := outerEdge_midpoint_weight_and_angle (e := .outerRad b i j) rfl
      have hw : b.width = 2 * Real.pi / 32 := by
        rw [GarnettDyadicBox.width_def, hd0, pow_zero, mul_one]
      dsimp only [outerBox] at h1; linarith

private def hasRayAnchor (f : ℂ → ℂ) (ε : ℝ) {M N S : ℕ}
    (e : GarnettFineEdge M N S) : Prop :=
  ∃ b i j, e = .outerRad b i j ∧ j.1 = 0 ∧
    ∃ q : GarnettDyadicBox, q.depth ≤ b.depth ∧
      (garnettDyadicOsc f ε q ∨ isGarnettTransBox f ε q) ∧
      (b.angleLeft = q.angleLeft ∨ b.angleLeft = q.angleRight)

private lemma rayAnchor_exists {f : ℂ → ℂ} {ε : ℝ} {M N S : ℕ}
    {e : GarnettFineEdge M N S} (he : hasRayAnchor f ε e) :
    ∃ q : GarnettDyadicBox, q.depth ≤ (outerBox e).depth ∧
      (garnettDyadicOsc f ε q ∨ isGarnettTransBox f ε q) ∧
      ((outerBox e).angleLeft = q.angleLeft ∨ (outerBox e).angleLeft = q.angleRight) := by
  obtain ⟨b, i, j, rfl, _, q, h1, h2, h3⟩ := he
  exact ⟨q, h1, h2, h3⟩

private noncomputable def rayAnchorOf (f : ℂ → ℂ) (ε : ℝ) {M N S : ℕ}
    (e : GarnettFineEdge M N S) : GarnettDyadicBox :=
  let _ := Classical.propDecidable
  if he : hasRayAnchor f ε e then Classical.choose (rayAnchor_exists he) else ⟨0, 0, by norm_num⟩

private lemma rayAnchorOf_spec {f : ℂ → ℂ} {ε : ℝ} {M N S : ℕ}
    {e : GarnettFineEdge M N S} (he : hasRayAnchor f ε e) :
    (rayAnchorOf f ε e).depth ≤ (outerBox e).depth ∧
      (garnettDyadicOsc f ε (rayAnchorOf f ε e) ∨ isGarnettTransBox f ε (rayAnchorOf f ε e)) ∧
      ((outerBox e).angleLeft = (rayAnchorOf f ε e).angleLeft ∨
        (outerBox e).angleLeft = (rayAnchorOf f ε e).angleRight) := by
  have h1 : rayAnchorOf f ε e = Classical.choose (rayAnchor_exists he) := dite_eq_left he
  rw [h1]
  exact Classical.choose_spec (rayAnchor_exists he)

private lemma boundaryEdge_trichotomy {f : ℂ → ℂ} {ε : ℝ}
    (hM : 2 ≤ fineInnerNRad ε) (hN : 2 ≤ fineNSub ε) (hS : 1 ≤ fineNSub ε)
    {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (hcol : garnettFineColor f ε (e.leftCell hM hN hS) ≠
      garnettFineColor f ε (e.rightCell hM hN hS)) :
    e ∈ lowEdgeFinset ε ∨
      (edgeIsInner e = false ∧
        (garnettDyadicOsc f ε (outerBox e) ∨ isGarnettTransBox f ε (outerBox e))) ∨
      (∃ b i j, e = .outerRad b i j ∧ j.1 = 0 ∧
        ∃ k : Fin 32, b.angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)) ∨
      hasRayAnchor f ε e := by
  cases e with
  | coreCirc j => exact Or.inl (mem_lowEdgeFinset_of_inner rfl)
  | innerCirc k j => exact Or.inl (mem_lowEdgeFinset_of_inner rfl)
  | annCirc j => exact Or.inl (mem_lowEdgeFinset_of_inner rfl)
  | innerRad k j => exact Or.inl (mem_lowEdgeFinset_of_inner rfl)
  | outerCirc b i j =>
      refine Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)
      dsimp only [outerBox]
      by_contra hnosc
      rw [leftCell_outerCirc_eq, rightCell_outerCirc_eq,
        garnettFineColor_outer_not_osc hnosc, garnettFineColor_outer_not_osc hnosc] at hcol
      exact hcol rfl
  | outerTransCirc b hb j =>
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      dsimp only [outerBox]
      by_cases hosc : garnettDyadicOsc f ε b
      · exact Or.inl hosc
      · refine Or.inr ⟨hb, hosc, ?_⟩
        by_cases hposc : garnettDyadicOsc f ε (b.parent hb)
        · exact Or.inl hposc
        · refine Or.inr fun heq ↦ hcol ?_
          rw [leftCell_outerTransCirc_eq, rightCell_outerTransCirc_eq,
            garnettFineColor_outer_not_osc hposc, garnettFineColor_outer_not_osc hosc, heq]
  | outerRad b i j =>
      by_cases hj : j.1 = 0
      · rcases outerRad_zero_ancestor_charge hM hN hS hj hcol with ⟨k, hk⟩ | ⟨q, hqd, hqo, hqa⟩
        · exact Or.inr (Or.inr (Or.inl ⟨b, i, j, rfl, hj, k, hk⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨b, i, j, rfl, hj, q, hqd, hqo, hqa⟩))
      · refine Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)
        dsimp only [outerBox]
        by_contra hnosc
        rw [leftCell_outerRad_eq, ite_eq_right hj, rightCell_outerRad_eq,
          garnettFineColor_outer_not_osc hnosc, garnettFineColor_outer_not_osc hnosc] at hcol
        exact hcol rfl

end BoundaryClassification

/-! ### 2. Bucket Carleson Sum Bounds -/

section BucketSums

private lemma ray_angle_sum_le {ε θ B : ℝ} (hB : 0 ≤ B)
    (F : Finset (GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)))
    (hF : ∀ e ∈ F, ∃ b i j, e = .outerRad b i j ∧ j.1 = 0 ∧ b.angleLeft = θ ∧ b.width ≤ B) :
    ∑ e ∈ F, (1 - ‖(e.toSubarc (fineCoreRadius ε)).midpoint‖) ≤ 2 * (fineNSub ε : ℝ) * B := by
  let M := fineInnerNRad ε
  let N := fineNSub ε
  let S := fineNSub ε
  have hN_eq : (N : ℝ) = (S : ℝ) := rfl
  by_cases hEmpty : F = ∅
  · subst hEmpty; simp only [Finset.sum_empty]; positivity
  · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let D : Finset ℕ := F.image fun e ↦ (outerBox e).depth
    have hDne : D.Nonempty := hFne.image _
    let d₀ : ℕ := D.min' hDne
    let d₁ : ℕ := D.max' hDne
    let radIdx : GarnettFineEdge M N S → Fin N
      | .outerRad _ i _ => i
      | _ => ⟨0, fineNSub_pos ε⟩
    let φ : GarnettFineEdge M N S → ℕ × Fin N := fun e ↦ ((outerBox e).depth, radIdx e)
    have hφ_inj : Set.InjOn φ F := by
      intro e₁ he₁ e₂ he₂ heq
      obtain ⟨b₁, i₁, j₁, rfl, hj₁, ha₁, _⟩ := hF e₁ he₁
      obtain ⟨b₂, i₂, j₂, rfl, hj₂, ha₂, _⟩ := hF e₂ he₂
      have hd : b₁.depth = b₂.depth := congrArg Prod.fst heq
      have hi : i₁ = i₂ := congrArg Prod.snd heq
      have hb : b₁ = b₂ := box_eq_of_depth_eq_angleLeft_eq hd (ha₁.trans ha₂.symm)
      have hj : j₁ = j₂ := Fin.ext (hj₁.trans hj₂.symm)
      subst hb hi hj; rfl
    have hD_sub : D ⊆ (Finset.range (d₁ - d₀ + 1)).image (fun k ↦ d₀ + k) := by
      intro d hd
      have hlo : d₀ ≤ d := Finset.min'_le D d hd
      have hhi : d ≤ d₁ := Finset.le_max' D d hd
      exact Finset.mem_image.mpr ⟨d - d₀, Finset.mem_range.mpr (by omega), Nat.add_sub_cancel' hlo⟩
    have hD_sum : ∑ d ∈ D, 2 * Real.pi / (32 * (2 : ℝ) ^ d) ≤ 2 * B := by
      let w0 : ℝ := 2 * Real.pi / (32 * (2 : ℝ) ^ d₀)
      have hw0_le : w0 ≤ B := by
        obtain ⟨e₀, he₀, hd₀⟩ := Finset.mem_image.mp (D.min'_mem hDne)
        obtain ⟨b₀, _, _, rfl, _, _, hbw⟩ := hF e₀ he₀
        dsimp only [outerBox] at hd₀
        change b₀.depth = d₀ at hd₀
        dsimp only [w0]; rw [← hd₀, ← GarnettDyadicBox.width_def]; exact hbw
      calc ∑ d ∈ D, 2 * Real.pi / (32 * (2 : ℝ) ^ d)
          ≤ ∑ d ∈ (Finset.range (d₁ - d₀ + 1)).image (fun k ↦ d₀ + k),
              2 * Real.pi / (32 * (2 : ℝ) ^ d) :=
            Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ ↦ by positivity
        _ ≤ ∑ k ∈ Finset.range (d₁ - d₀ + 1),
              2 * Real.pi / (32 * (2 : ℝ) ^ (d₀ + k)) := Finset.sum_image_le_of_nonneg fun _ _ ↦
              by positivity
        _ = w0 * ∑ k ∈ Finset.range (d₁ - d₀ + 1), (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [w0]; rw [pow_add, one_div, inv_pow]; ring
        _ ≤ w0 * 2 :=
            mul_le_mul_of_nonneg_left (sum_range_half_pow_le _) (by dsimp [w0]; positivity)
        _ ≤ B * 2 := mul_le_mul_of_nonneg_right hw0_le (by norm_num)
        _ = 2 * B := by ring
    have hw_eq : ∀ e ∈ F, 1 - ‖(e.toSubarc (fineCoreRadius ε)).midpoint‖ ≤
        2 * Real.pi / (32 * (2 : ℝ) ^ (φ e).1) := fun e he ↦ by
      obtain ⟨b, i, j, rfl, _, _, _⟩ := hF e he
      have h1 := (outerEdge_midpoint_weight_and_angle (e := .outerRad b i j) rfl).2.1
      rwa [GarnettDyadicBox.width_def] at h1
    have hmap_sub : F.image φ ⊆ D ×ˢ (Finset.univ : Finset (Fin N)) := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
    calc ∑ e ∈ F, (1 - ‖(e.toSubarc (fineCoreRadius ε)).midpoint‖)
        ≤ ∑ e ∈ F, 2 * Real.pi / (32 * (2 : ℝ) ^ (φ e).1) := Finset.sum_le_sum hw_eq
      _ = ∑ p ∈ F.image φ, 2 * Real.pi / (32 * (2 : ℝ) ^ p.1) :=
          (Finset.sum_image (f := fun p : ℕ × Fin N ↦ 2 * Real.pi / (32 * (2 : ℝ) ^ p.1))
            fun x hx y hy heq ↦ hφ_inj hx hy heq).symm
      _ ≤ ∑ p ∈ D ×ˢ (Finset.univ : Finset (Fin N)),
            2 * Real.pi / (32 * (2 : ℝ) ^ p.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ by positivity
      _ = (N : ℝ) * ∑ d ∈ D, 2 * Real.pi / (32 * (2 : ℝ) ^ d) := by
          rw [Finset.sum_product]
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
      _ ≤ (S : ℝ) * (2 * B) := by rw [hN_eq]; exact mul_le_mul_of_nonneg_left hD_sum (by positivity)
      _ = 2 * (S : ℝ) * B := by ring

private lemma box_direct_edges_sum_le {ε : ℝ}
    (F : Finset (GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)))
    (q : GarnettDyadicBox)
    (hF : ∀ e ∈ F, edgeIsInner e = false ∧ outerBox e = q) :
    ∑ e ∈ F, (1 - ‖(e.toSubarc (fineCoreRadius ε)).midpoint‖) ≤
      6 * (fineNSub ε : ℝ) ^ 2 * q.width := by
  let M := fineInnerNRad ε
  let N := fineNSub ε
  let S := fineNSub ε
  have hN_eq : N = S := rfl
  have hS1 : 1 ≤ S := fineNSub_pos ε
  let dirSet : Finset (GarnettFineEdge M N S) :=
    (Finset.univ.image fun p : Fin (N - 1) × Fin (2 * S) ↦ .outerCirc q p.1 p.2) ∪
    (if hq : 0 < q.depth then Finset.univ.image fun j : Fin (2 * S) ↦ .outerTransCirc q hq j
      else ∅) ∪
    (Finset.univ.image fun p : Fin N × Fin (2 * S) ↦ .outerRad q p.1 p.2)
  have hsub : F ⊆ dirSet := fun e he ↦ by
    obtain ⟨hin, hbox⟩ := hF e he
    cases e with
    | coreCirc _ => simp [edgeIsInner] at hin
    | innerCirc _ _ => simp [edgeIsInner] at hin
    | annCirc _ => simp [edgeIsInner] at hin
    | innerRad _ _ => simp [edgeIsInner] at hin
    | outerCirc b i j =>
        dsimp only [outerBox] at hbox; subst hbox
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
    | outerTransCirc b hb j =>
        dsimp only [outerBox] at hbox; subst hbox
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [dite_eq_left hb]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    | outerRad b i j =>
        dsimp only [outerBox] at hbox; subst hbox
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have hcard : dirSet.card ≤ 6 * S ^ 2 := by
    have h1 : (Finset.univ.image fun p : Fin (N - 1) × Fin (2 * S) ↦
        (GarnettFineEdge.outerCirc q p.1 p.2 : GarnettFineEdge M N S)).card ≤ (N - 1) * (2 * S) :=
      Finset.card_image_le.trans (by simp)
    have h2 : (if hq : 0 < q.depth then
        Finset.univ.image fun j : Fin (2 * S) ↦
          (GarnettFineEdge.outerTransCirc q hq j : GarnettFineEdge M N S) else ∅).card ≤ 2 * S := by
      split_ifs
      · exact Finset.card_image_le.trans (by simp)
      · simp
    have h3 : (Finset.univ.image fun p : Fin N × Fin (2 * S) ↦
        (GarnettFineEdge.outerRad q p.1 p.2 : GarnettFineEdge M N S)).card ≤ N * (2 * S) :=
      Finset.card_image_le.trans (by simp)
    have hu := (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
    have hsub1 : S - 1 ≤ S := Nat.sub_le S 1
    have hmul : (S - 1) * (2 * S) ≤ S * (2 * S) := Nat.mul_le_mul_right (2 * S) hsub1
    have hsq : S * (2 * S) = 2 * S ^ 2 := by ring
    rw [hN_eq] at hu
    change dirSet.card ≤ (S - 1) * (2 * S) + 2 * S + S * (2 * S) at hu
    linarith
  calc ∑ e ∈ F, (1 - ‖(e.toSubarc (fineCoreRadius ε)).midpoint‖)
      ≤ ∑ _e ∈ F, q.width := Finset.sum_le_sum fun e he ↦ by
          obtain ⟨hin, hbox⟩ := hF e he
          have h1 := (outerEdge_midpoint_weight_and_angle hin).2.1
          rwa [hbox] at h1
    _ = (F.card : ℝ) * q.width := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (dirSet.card : ℝ) * q.width := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card hsub) q.width_pos.le
    _ ≤ ((6 * S ^ 2 : ℕ) : ℝ) * q.width :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) q.width_pos.le
    _ = 6 * (S : ℝ) ^ 2 * q.width := by push_cast; ring

private lemma outerRad_zero_midpoint_eq {M N S : ℕ} (r₀ : ℝ)
    (b : GarnettDyadicBox) (i : Fin N) (j : Fin (2 * S)) (hj : j.1 = 0) :
    ((GarnettFineEdge.outerRad b i j : GarnettFineEdge M N S).toSubarc r₀).midpoint =
      pcirc ‖((GarnettFineEdge.outerRad b i j :
        GarnettFineEdge M N S).toSubarc r₀).midpoint‖ b.angleLeft := by
  have h1 : ((GarnettFineEdge.outerRad b i j : GarnettFineEdge M N S).toSubarc r₀).midpoint =
      pcirc (((b.radLo + (i.1 : ℝ) * fineOuterRadStep b N) +
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)) / 2) b.angleLeft := by
    rw [toSubarc_outerRad_eq, DiskCarlesonSubarc.midpoint_radial, hj, Nat.cast_zero, zero_mul,
      add_zero]
  have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hnn : 0 ≤ ((b.radLo + (i.1 : ℝ) * fineOuterRadStep b N) +
      (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)) / 2 := by
    have := fineOuterRadStep_nonneg b N
    nlinarith [b.radLo_pos]
  rw [h1, norm_pcirc hnn]

end BucketSums

/-! ### 3. Main Carleson Sequence and Garnett–Cohn Contour Existence -/

section MainTheorems

private lemma fineInnerNRad_ge_two {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    2 ≤ fineInnerNRad ε := by
  have := fineInnerNRad_ge hε₀ hε₁; omega

private lemma fineNSub_ge_two {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    2 ≤ fineNSub ε := by
  have := fineNSub_ge hε₀ hε₁; omega

private noncomputable def fineCarlesonGlobalConst (ε C_pack : ℝ) : ℝ :=
  (lowEdgeFinset ε).card / (2 * Real.pi) + 2 * (fineNSub ε : ℝ) +
    6 * (fineNSub ε : ℝ) ^ 2 * C_pack + 4 * (fineNSub ε : ℝ) * C_pack

private noncomputable def fineCarlesonWindowConst (ε C_pack : ℝ) : ℝ :=
  max (64 * fineCarlesonGlobalConst ε C_pack)
    (128 * (fineNSub ε : ℝ) + 144 * (fineNSub ε : ℝ) ^ 2 * C_pack +
      96 * (fineNSub ε : ℝ) * C_pack + 12 * (fineNSub ε : ℝ))

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (g : α → ℝ) (hnn : ∀ x, 0 ≤ g x)
    (A B : Finset α) : ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
  have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  have hi : 0 ≤ ∑ x ∈ A ∩ B, g x := Finset.sum_nonneg fun x _ ↦ hnn x
  linarith

private lemma finset_global_sum_le {f : ℂ → ℂ} {ε C_pack : ℝ}
    (hε₀ : 0 < ε)
    (hM : 2 ≤ fineInnerNRad ε) (hN : 2 ≤ fineNSub ε) (hS : 1 ≤ fineNSub ε)
    (hpack : ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
      (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
      ∑ b ∈ F, b.width ≤ C_pack * a.width)
    (F : Finset {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε) //
      garnettFineColor f ε (e.leftCell hM hN hS) ≠
        garnettFineColor f ε (e.rightCell hM hN hS)}) :
    ∑ e ∈ F, (1 - ‖(e.1.toSubarc (fineCoreRadius ε)).midpoint‖) ≤
      fineCarlesonGlobalConst ε C_pack * (2 * Real.pi) := by
  let M := fineInnerNRad ε
  let N := fineNSub ε
  let S := fineNSub ε
  let r₀ := fineCoreRadius ε
  let C_glob := fineCarlesonGlobalConst ε C_pack
  classical
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  let F_val : Finset (GarnettFineEdge M N S) := F.image Subtype.val
  let F_low := F_val.filter fun e ↦ e ∈ lowEdgeFinset ε
  let F_dir := F_val.filter fun e ↦
    edgeIsInner e = false ∧ (garnettDyadicOsc f ε (outerBox e) ∨ isGarnettTransBox f ε (outerBox e))
  let F_base := F_val.filter fun e ↦
    ∃ b i j, e = .outerRad b i j ∧ j.1 = 0 ∧
      ∃ k : Fin 32, b.angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)
  let F_ray := F_val.filter (hasRayAnchor f ε)
  have hF_sub : F_val ⊆ F_low ∪ F_dir ∪ F_base ∪ F_ray := fun e he ↦ by
    obtain ⟨⟨e', he'⟩, _, rfl⟩ := Finset.mem_image.mp he
    rcases boundaryEdge_trichotomy hM hN hS he' with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h3⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h4⟩)
  have hnn : ∀ e : GarnettFineEdge M N S, 0 ≤ 1 - ‖(e.toSubarc r₀).midpoint‖ := fun e ↦
    sub_nonneg.mpr (mem_ball_zero_iff.mp (fineEdge_inUnitDisc hr₀ hr₁ e).midpoint_mem_ball).le
  have hlow_le : ∑ e ∈ F_low, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤ (lowEdgeFinset ε).card := by
    have hsub : F_low ⊆ lowEdgeFinset ε := fun e he ↦ (Finset.mem_filter.mp he).2
    calc ∑ e ∈ F_low, (1 - ‖(e.toSubarc r₀).midpoint‖)
        ≤ ∑ _e ∈ F_low, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
            linarith [norm_nonneg (e.toSubarc r₀).midpoint]
      _ = (F_low.card : ℝ) := by simp
      _ ≤ ((lowEdgeFinset ε).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  let Q_dir : Finset GarnettDyadicBox := F_dir.image outerBox
  have hF_dir_sub : F_dir ⊆ Q_dir.biUnion fun q ↦ F_dir.filter fun e ↦ outerBox e = q :=
    fun e he ↦ Finset.mem_biUnion.mpr ⟨outerBox e, Finset.mem_image_of_mem _ he,
      Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hQ_dir_pack : ∑ q ∈ Q_dir, q.width ≤ C_pack * (2 * Real.pi) :=
    garnettPacking_global_width_sum_le hpack Q_dir fun q hq ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp he).2.2
  have hdir_le : ∑ e ∈ F_dir, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤
      6 * (S : ℝ) ^ 2 * C_pack * (2 * Real.pi) := by
    calc ∑ e ∈ F_dir, (1 - ‖(e.toSubarc r₀).midpoint‖)
        ≤ ∑ e ∈ Q_dir.biUnion (fun q ↦ F_dir.filter fun e ↦ outerBox e = q),
            (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_dir_sub fun e _ _ ↦ hnn e
      _ ≤ ∑ q ∈ Q_dir, ∑ e ∈ F_dir.filter (fun e ↦ outerBox e = q),
            (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          finset_sum_biUnion_le _ _ _ hnn
      _ ≤ ∑ q ∈ Q_dir, 6 * (S : ℝ) ^ 2 * q.width := Finset.sum_le_sum fun q _ ↦
          box_direct_edges_sum_le _ q fun e he ↦
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1,
              (Finset.mem_filter.mp he).2⟩
      _ = 6 * (S : ℝ) ^ 2 * ∑ q ∈ Q_dir, q.width := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * (S : ℝ) ^ 2 * (C_pack * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hQ_dir_pack (by positivity)
      _ = 6 * (S : ℝ) ^ 2 * C_pack * (2 * Real.pi) := by ring
  have hbase_le : ∑ e ∈ F_base, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤
      2 * (S : ℝ) * (2 * Real.pi) := by
    let part := fun k : Fin 32 ↦
      F_base.filter fun e ↦ (outerBox e).angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)
    have hsub : F_base ⊆ Finset.univ.biUnion part := fun e he ↦ by
      obtain ⟨b, i, j, rfl, _, k, hk⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨he, hk⟩⟩
    calc ∑ e ∈ F_base, (1 - ‖(e.toSubarc r₀).midpoint‖)
        ≤ ∑ e ∈ Finset.univ.biUnion part, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hnn e
      _ ≤ ∑ k : Fin 32, ∑ e ∈ part k, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          finset_sum_biUnion_le _ _ _ hnn
      _ ≤ ∑ _k : Fin 32, 2 * (S : ℝ) * (2 * Real.pi / 32) := Finset.sum_le_sum fun k _ ↦
          ray_angle_sum_le (by positivity) (part k) fun e he ↦ by
            obtain ⟨b, i, j, rfl, hj, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
            have hbw : b.width ≤ 2 * Real.pi / 32 := by
              rw [GarnettDyadicBox.width_def]
              have hp : (1 : ℝ) ≤ (2 : ℝ) ^ b.depth := one_le_pow₀ one_le_two
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            exact ⟨b, i, j, rfl, hj, (Finset.mem_filter.mp he).2, hbw⟩
      _ = 32 * (2 * (S : ℝ) * (2 * Real.pi / 32)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = 2 * (S : ℝ) * (2 * Real.pi) := by ring
  let Q_ray : Finset GarnettDyadicBox := F_ray.image (rayAnchorOf f ε)
  have hQ_ray_pack : ∑ q ∈ Q_ray, q.width ≤ C_pack * (2 * Real.pi) :=
    garnettPacking_global_width_sum_le hpack Q_ray fun q hq ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      exact (rayAnchorOf_spec (Finset.mem_filter.mp he).2).2.1
  let sidePair : GarnettDyadicBox × Bool → Finset (GarnettFineEdge M N S) := fun p ↦
    F_ray.filter fun e ↦
      rayAnchorOf f ε e = p.1 ∧
        (outerBox e).angleLeft = if p.2 then p.1.angleRight else p.1.angleLeft
  have hF_ray_sub : F_ray ⊆ (Q_ray ×ˢ ({false, true} : Finset Bool)).biUnion sidePair :=
    fun e he ↦ by
      have hspec := rayAnchorOf_spec (Finset.mem_filter.mp he).2
      rcases hspec.2.2 with hl | hr
      · exact Finset.mem_biUnion.mpr ⟨(rayAnchorOf f ε e, false),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, by simp⟩,
          Finset.mem_filter.mpr ⟨he, rfl, by simp [hl]⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(rayAnchorOf f ε e, true),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, by simp⟩,
          Finset.mem_filter.mpr ⟨he, rfl, by simp [hr]⟩⟩
  have hray_le : ∑ e ∈ F_ray, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤
      4 * (S : ℝ) * C_pack * (2 * Real.pi) := by
    calc ∑ e ∈ F_ray, (1 - ‖(e.toSubarc r₀).midpoint‖)
        ≤ ∑ e ∈ (Q_ray ×ˢ ({false, true} : Finset Bool)).biUnion sidePair,
            (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_ray_sub fun e _ _ ↦ hnn e
      _ ≤ ∑ p ∈ Q_ray ×ˢ ({false, true} : Finset Bool),
            ∑ e ∈ sidePair p, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          finset_sum_biUnion_le _ _ _ hnn
      _ ≤ ∑ p ∈ Q_ray ×ˢ ({false, true} : Finset Bool), 2 * (S : ℝ) * p.1.width :=
          Finset.sum_le_sum fun p _ ↦
            ray_angle_sum_le p.1.width_pos.le (sidePair p) fun e he ↦ by
              have he_ray := (Finset.mem_filter.mp he).1
              obtain ⟨hq_eq, hθ_eq⟩ := (Finset.mem_filter.mp he).2
              have hspec := rayAnchorOf_spec (Finset.mem_filter.mp he_ray).2
              obtain ⟨b, i, j, rfl, hj, _⟩ := (Finset.mem_filter.mp he_ray).2
              have hbw : b.width ≤ p.1.width := by
                have hd : p.1.depth ≤ b.depth := by rw [← hq_eq]; exact hspec.1
                rw [GarnettDyadicBox.width_def, GarnettDyadicBox.width_def]
                exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left
                    (by exact_mod_cast Nat.pow_le_pow_right two_pos hd) (by norm_num))
              exact ⟨b, i, j, rfl, hj, hθ_eq, hbw⟩
      _ = 4 * (S : ℝ) * ∑ q ∈ Q_ray, q.width := by
          rw [Finset.sum_product]
          have hpair : ∀ q : GarnettDyadicBox,
              ∑ _b ∈ ({false, true} : Finset Bool), 2 * (S : ℝ) * q.width =
                4 * (S : ℝ) * q.width := fun q ↦ by
            rw [Finset.sum_pair (by decide)]; ring
          simp_rw [hpair, ← Finset.mul_sum]
      _ ≤ 4 * (S : ℝ) * (C_pack * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hQ_ray_pack (by positivity)
      _ = 4 * (S : ℝ) * C_pack * (2 * Real.pi) := by ring
  have hsum_union :=
    finset_sum_union_le (fun e : GarnettFineEdge M N S ↦ 1 - ‖(e.toSubarc r₀).midpoint‖) hnn
  calc ∑ e ∈ F, (1 - ‖(e.1.toSubarc r₀).midpoint‖)
      = ∑ e ∈ F_val, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
        (Finset.sum_image (f := fun e : GarnettFineEdge M N S ↦ 1 - ‖(e.toSubarc r₀).midpoint‖)
          fun x _ y _ hxy ↦ Subtype.ext hxy).symm
    _ ≤ ∑ e ∈ F_low ∪ F_dir ∪ F_base ∪ F_ray, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun e _ _ ↦ hnn e
    _ ≤ (∑ e ∈ F_low, (1 - ‖(e.toSubarc r₀).midpoint‖)) +
          (∑ e ∈ F_dir, (1 - ‖(e.toSubarc r₀).midpoint‖)) +
          (∑ e ∈ F_base, (1 - ‖(e.toSubarc r₀).midpoint‖)) +
          (∑ e ∈ F_ray, (1 - ‖(e.toSubarc r₀).midpoint‖)) := by
        linarith [hsum_union (F_low ∪ F_dir ∪ F_base) F_ray,
          hsum_union (F_low ∪ F_dir) F_base, hsum_union F_low F_dir]
    _ ≤ (lowEdgeFinset ε).card + 6 * (S : ℝ) ^ 2 * C_pack * (2 * Real.pi) +
          2 * (S : ℝ) * (2 * Real.pi) + 4 * (S : ℝ) * C_pack * (2 * Real.pi) := by
        linarith
    _ = C_glob * (2 * Real.pi) := by
        dsimp [C_glob, fineCarlesonGlobalConst, S]
        field_simp [Real.two_pi_pos.ne']; ring

private lemma finset_window_sum_le {f : ℂ → ℂ} {ε C_pack : ℝ}
    (hε₀ : 0 < ε)
    (hM : 2 ≤ fineInnerNRad ε) (hN : 2 ≤ fineNSub ε) (hS : 1 ≤ fineNSub ε)
    (hpack : ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
      (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
      ∑ b ∈ F, b.width ≤ C_pack * a.width)
    (hC_nn : 0 ≤ C_pack) {θ₀ h : ℝ} (hh0 : 0 < h) (hh2π : h < 2 * Real.pi)
    (F : Finset {e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε) //
      garnettFineColor f ε (e.leftCell hM hN hS) ≠
        garnettFineColor f ε (e.rightCell hM hN hS)})
    (hF_win : ∀ e ∈ F, (e.1.toSubarc (fineCoreRadius ε)).midpoint ∈ diskCarlesonWindow θ₀ h) :
    ∑ e ∈ F, (1 - ‖(e.1.toSubarc (fineCoreRadius ε)).midpoint‖) ≤
      fineCarlesonWindowConst ε C_pack * h := by
  let M := fineInnerNRad ε
  let N := fineNSub ε
  let S := fineNSub ε
  let r₀ := fineCoreRadius ε
  let C_glob := fineCarlesonGlobalConst ε C_pack
  let C_win := fineCarlesonWindowConst ε C_pack
  classical
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  have hC_glob_nn : 0 ≤ C_glob := by dsimp [C_glob, fineCarlesonGlobalConst]; positivity
  by_cases hbig : Real.pi / 32 ≤ h
  · calc ∑ e ∈ F, (1 - ‖(e.1.toSubarc r₀).midpoint‖)
        ≤ C_glob * (2 * Real.pi) := finset_global_sum_le hε₀ hM hN hS hpack F
      _ = (64 * C_glob) * (Real.pi / 32) := by ring
      _ ≤ (64 * C_glob) * h := mul_le_mul_of_nonneg_left hbig (by positivity)
      _ ≤ C_win * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le
  · push Not at hbig
    let F_val : Finset (GarnettFineEdge M N S) := F.image Subtype.val
    have hF_val_win : ∀ e ∈ F_val, (e.toSubarc r₀).midpoint ∈ diskCarlesonWindow θ₀ h := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      exact hF_win e' he'
    have hnot_low : ∀ e ∈ F_val, e ∉ lowEdgeFinset ε := by
      intro e he hlow
      have hw := (mem_diskCarlesonWindow_iff.mp (hF_val_win e he)).1
      have hle := mem_lowEdgeFinset_norm_le hε₀ hlow
      linarith
    have houter_props : ∀ e ∈ F_val, edgeIsInner e = false ∧ (outerBox e).width ≤ 2 * h := by
      intro e he
      have hin : edgeIsInner e = false := by
        cases hcase : edgeIsInner e
        · rfl
        · exact absurd (mem_lowEdgeFinset_of_inner hcase) (hnot_low e he)
      refine ⟨hin, ?_⟩
      have hw1 := (mem_diskCarlesonWindow_iff.mp (hF_val_win e he)).1
      have hw2 := (outerEdge_midpoint_weight_and_angle hin).1
      linarith
    let θ₀' : ℝ := θ₀ - (Int.floor (θ₀ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    let ik : ℤ → Set ℝ := fun k ↦
      Icc (θ₀' - (k : ℝ) * (2 * Real.pi)) (θ₀' - (k : ℝ) * (2 * Real.pi) + h)
    have houter_ik : ∀ e ∈ F_val, ∃ k ∈ ({-1, 0, 1} : Finset ℤ),
        (Icc (outerBox e).angleLeft (outerBox e).angleRight ∩ ik k).Nonempty := by
      intro e he
      obtain ⟨hin, _⟩ := houter_props e he
      obtain ⟨_, _, hm_pos, θ, hθ_box, hm_eq⟩ := outerEdge_midpoint_weight_and_angle hin
      have hm_win := hF_val_win e he
      rw [hm_eq] at hm_win
      have hθ_2π : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨(outerBox e).angleLeft_nonneg.trans hθ_box.1,
          hθ_box.2.trans (outerBox e).angleRight_le_two_pi⟩
      obtain ⟨k, hk, hθ_ik⟩ := mem_diskCarlesonWindow_angle_cases hm_pos hθ_2π hh2π hm_win
      exact ⟨k, hk, θ, hθ_box, hθ_ik⟩
    let F_dir := F_val.filter fun e ↦
      edgeIsInner e = false ∧
        (garnettDyadicOsc f ε (outerBox e) ∨ isGarnettTransBox f ε (outerBox e))
    let F_base := F_val.filter fun e ↦
      ∃ b i j, e = .outerRad b i j ∧ j.1 = 0 ∧
        ∃ k : Fin 32, b.angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)
    let F_ray_small := F_val.filter fun e ↦
      hasRayAnchor f ε e ∧ (rayAnchorOf f ε e).width ≤ 2 * h
    let F_ray_large := F_val.filter fun e ↦
      hasRayAnchor f ε e ∧ 2 * h < (rayAnchorOf f ε e).width
    have hF_sub : F_val ⊆ F_dir ∪ F_base ∪ F_ray_small ∪ F_ray_large := fun e he ↦ by
      obtain ⟨⟨e', he'⟩, _, rfl⟩ := Finset.mem_image.mp he
      rcases boundaryEdge_trichotomy hM hN hS he' with h1 | h2 | h3 | h4
      · exact absurd h1 (hnot_low e' he)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h2⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h3⟩)))
      · by_cases hle : (rayAnchorOf f ε e').width ≤ 2 * h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, h4, hle⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h4, not_le.mp hle⟩)
    have hnn : ∀ e : GarnettFineEdge M N S, 0 ≤ 1 - ‖(e.toSubarc r₀).midpoint‖ := fun e ↦
      sub_nonneg.mpr (mem_ball_zero_iff.mp (fineEdge_inUnitDisc hr₀ hr₁ e).midpoint_mem_ball).le
    have hdir_le : ∑ e ∈ F_dir, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤
        144 * (S : ℝ) ^ 2 * C_pack * h := by
      let Q_dir : Finset GarnettDyadicBox := F_dir.image outerBox
      have hF_dir_sub : F_dir ⊆ Q_dir.biUnion fun q ↦ F_dir.filter fun e ↦ outerBox e = q :=
        fun e he ↦ Finset.mem_biUnion.mpr ⟨outerBox e, Finset.mem_image_of_mem _ he,
          Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      let Q_dir_k : ℤ → Finset GarnettDyadicBox := fun k ↦
        Q_dir.filter fun q ↦ (Icc q.angleLeft q.angleRight ∩ ik k).Nonempty
      have hQ_sub : Q_dir ⊆ ({-1, 0, 1} : Finset ℤ).biUnion Q_dir_k := fun q hq ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨k, hk, hne⟩ := houter_ik e (Finset.mem_filter.mp he).1
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hq, hne⟩⟩
      have hQ_dir_pack : ∑ q ∈ Q_dir, q.width ≤ 24 * C_pack * h := by
        calc ∑ q ∈ Q_dir, q.width
            ≤ ∑ q ∈ ({-1, 0, 1} : Finset ℤ).biUnion Q_dir_k, q.width :=
              Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦
                GarnettDyadicBox.width_pos _ |>.le
          _ ≤ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), ∑ q ∈ Q_dir_k k, q.width :=
              finset_sum_biUnion_le _ _ _ fun _ ↦ GarnettDyadicBox.width_pos _ |>.le
          _ ≤ ∑ _k ∈ ({-1, 0, 1} : Finset ℤ), 8 * C_pack * h :=
              Finset.sum_le_sum fun k _ ↦
                garnettPacking_interval_width_sum_le hh0 hbig hpack (Q_dir_k k) fun q hq ↦ by
                  have hq1 := (Finset.mem_filter.mp hq).1
                  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq1
                  exact ⟨(Finset.mem_filter.mp he).2.2,
                    (houter_props e (Finset.mem_filter.mp he).1).2,
                    (Finset.mem_filter.mp hq).2⟩
          _ = 24 * C_pack * h := by norm_num; ring
      calc ∑ e ∈ F_dir, (1 - ‖(e.toSubarc r₀).midpoint‖)
          ≤ ∑ e ∈ Q_dir.biUnion (fun q ↦ F_dir.filter fun e ↦ outerBox e = q),
              (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_dir_sub fun e _ _ ↦ hnn e
        _ ≤ ∑ q ∈ Q_dir, ∑ e ∈ F_dir.filter (fun e ↦ outerBox e = q),
              (1 - ‖(e.toSubarc r₀).midpoint‖) := finset_sum_biUnion_le _ _ _ hnn
        _ ≤ ∑ q ∈ Q_dir, 6 * (S : ℝ) ^ 2 * q.width := Finset.sum_le_sum fun q _ ↦
            box_direct_edges_sum_le _ q fun e he ↦
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1,
                (Finset.mem_filter.mp he).2⟩
        _ = 6 * (S : ℝ) ^ 2 * ∑ q ∈ Q_dir, q.width := (Finset.mul_sum _ _ _).symm
        _ ≤ 6 * (S : ℝ) ^ 2 * (24 * C_pack * h) :=
            mul_le_mul_of_nonneg_left hQ_dir_pack (by positivity)
        _ = 144 * (S : ℝ) ^ 2 * C_pack * h := by ring
    have hbase_le : ∑ e ∈ F_base, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤ 128 * (S : ℝ) * h := by
      let part := fun k : Fin 32 ↦
        F_base.filter fun e ↦ (outerBox e).angleLeft = (k.1 : ℝ) * (2 * Real.pi / 32)
      have hsub : F_base ⊆ Finset.univ.biUnion part := fun e he ↦ by
        obtain ⟨b, i, j, rfl, _, k, hk⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨he, hk⟩⟩
      calc ∑ e ∈ F_base, (1 - ‖(e.toSubarc r₀).midpoint‖)
          ≤ ∑ e ∈ Finset.univ.biUnion part, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hnn e
        _ ≤ ∑ k : Fin 32, ∑ e ∈ part k, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            finset_sum_biUnion_le _ _ _ hnn
        _ ≤ ∑ _k : Fin 32, 2 * (S : ℝ) * (2 * h) := Finset.sum_le_sum fun k _ ↦
            ray_angle_sum_le (by positivity) (part k) fun e he ↦ by
              have he_base := (Finset.mem_filter.mp he).1
              have hbw := (houter_props e (Finset.mem_filter.mp he_base).1).2
              obtain ⟨b, i, j, rfl, hj, _⟩ := (Finset.mem_filter.mp he_base).2
              exact ⟨b, i, j, rfl, hj, (Finset.mem_filter.mp he).2, hbw⟩
        _ = 32 * (2 * (S : ℝ) * (2 * h)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        _ = 128 * (S : ℝ) * h := by ring
    have hray_small_le :
        ∑ e ∈ F_ray_small, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤ 96 * (S : ℝ) * C_pack * h := by
      let Q_rs : Finset GarnettDyadicBox := F_ray_small.image (rayAnchorOf f ε)
      let Q_rs_k : ℤ → Finset GarnettDyadicBox := fun k ↦
        Q_rs.filter fun q ↦ (Icc q.angleLeft q.angleRight ∩ ik k).Nonempty
      have hQ_sub : Q_rs ⊆ ({-1, 0, 1} : Finset ℤ).biUnion Q_rs_k := fun q hq ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        have he_val := (Finset.mem_filter.mp he).1
        obtain ⟨hray, _⟩ := (Finset.mem_filter.mp he).2
        have hspec := rayAnchorOf_spec hray
        dsimp only [outerBox] at hspec
        obtain ⟨b, i, j, rfl, hj, _⟩ := hray
        have hm_pos : 0 < ‖((GarnettFineEdge.outerRad b i j :
            GarnettFineEdge M N S).toSubarc r₀).midpoint‖ :=
          (outerEdge_midpoint_weight_and_angle (e := .outerRad b i j) rfl).2.2.1
        have hm_eq := outerRad_zero_midpoint_eq (M := M) (N := N) (S := S) r₀ b i j hj
        have hm_win := hF_val_win _ he_val
        rw [hm_eq] at hm_win
        have hb_2π : b.angleLeft ∈ Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨b.angleLeft_nonneg, by
            linarith [b.width_pos, b.angleRight_eq_angleLeft_add_width, b.angleRight_le_two_pi]⟩
        obtain ⟨k, hk, hb_ik⟩ := mem_diskCarlesonWindow_angle_cases hm_pos hb_2π hh2π hm_win
        dsimp only [outerBox] at hspec
        let q := rayAnchorOf f ε (.outerRad b i j : GarnettFineEdge M N S)
        have hb_in_q : b.angleLeft ∈ Icc q.angleLeft q.angleRight := by
          have hq_le : q.angleLeft ≤ q.angleRight := by
            rw [GarnettDyadicBox.angleRight_eq_angleLeft_add_width]
            linarith [q.width_pos]
          rcases hspec.2.2 with hl | hr
          · exact ⟨hl.symm.le, hl.le.trans hq_le⟩
          · exact ⟨hq_le.trans_eq hr.symm, hr.le⟩
        exact Finset.mem_biUnion.mpr
          ⟨k, hk, Finset.mem_filter.mpr ⟨hq, b.angleLeft, hb_in_q, hb_ik⟩⟩
      have hQ_rs_pack : ∑ q ∈ Q_rs, q.width ≤ 24 * C_pack * h := by
        calc ∑ q ∈ Q_rs, q.width
            ≤ ∑ q ∈ ({-1, 0, 1} : Finset ℤ).biUnion Q_rs_k, q.width :=
              Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦
                GarnettDyadicBox.width_pos _ |>.le
          _ ≤ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), ∑ q ∈ Q_rs_k k, q.width :=
              finset_sum_biUnion_le _ _ _ fun _ ↦ GarnettDyadicBox.width_pos _ |>.le
          _ ≤ ∑ _k ∈ ({-1, 0, 1} : Finset ℤ), 8 * C_pack * h :=
              Finset.sum_le_sum fun k _ ↦
                garnettPacking_interval_width_sum_le hh0 hbig hpack (Q_rs_k k) fun q hq ↦ by
                  have hq1 := (Finset.mem_filter.mp hq).1
                  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq1
                  obtain ⟨hray, hqw⟩ := (Finset.mem_filter.mp he).2
                  exact ⟨(rayAnchorOf_spec hray).2.1, hqw, (Finset.mem_filter.mp hq).2⟩
          _ = 24 * C_pack * h := by norm_num; ring
      let sidePair : GarnettDyadicBox × Bool → Finset (GarnettFineEdge M N S) := fun p ↦
        F_ray_small.filter fun e ↦
          rayAnchorOf f ε e = p.1 ∧
            (outerBox e).angleLeft = if p.2 then p.1.angleRight else p.1.angleLeft
      have hF_rs_sub :
          F_ray_small ⊆ (Q_rs ×ˢ ({false, true} : Finset Bool)).biUnion sidePair := fun e he ↦ by
        obtain ⟨hray, _⟩ := (Finset.mem_filter.mp he).2
        have hspec := rayAnchorOf_spec hray
        rcases hspec.2.2 with hl | hr
        · exact Finset.mem_biUnion.mpr ⟨(rayAnchorOf f ε e, false),
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, by simp⟩,
            Finset.mem_filter.mpr ⟨he, rfl, by simp [hl]⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨(rayAnchorOf f ε e, true),
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, by simp⟩,
            Finset.mem_filter.mpr ⟨he, rfl, by simp [hr]⟩⟩
      calc ∑ e ∈ F_ray_small, (1 - ‖(e.toSubarc r₀).midpoint‖)
          ≤ ∑ e ∈ (Q_rs ×ˢ ({false, true} : Finset Bool)).biUnion sidePair,
              (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_rs_sub fun e _ _ ↦ hnn e
        _ ≤ ∑ p ∈ Q_rs ×ˢ ({false, true} : Finset Bool),
              ∑ e ∈ sidePair p, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            finset_sum_biUnion_le _ _ _ hnn
        _ ≤ ∑ p ∈ Q_rs ×ˢ ({false, true} : Finset Bool), 2 * (S : ℝ) * p.1.width :=
            Finset.sum_le_sum fun p _ ↦
              ray_angle_sum_le p.1.width_pos.le (sidePair p) fun e he ↦ by
                have he_rs := (Finset.mem_filter.mp he).1
                obtain ⟨hq_eq, hθ_eq⟩ := (Finset.mem_filter.mp he).2
                obtain ⟨hray, _⟩ := (Finset.mem_filter.mp he_rs).2
                have hspec := rayAnchorOf_spec hray
                obtain ⟨b, i, j, rfl, hj, _⟩ := hray
                have hbw : b.width ≤ p.1.width := by
                  have hd : p.1.depth ≤ b.depth := by rw [← hq_eq]; exact hspec.1
                  rw [GarnettDyadicBox.width_def, GarnettDyadicBox.width_def]
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left
                      (by exact_mod_cast Nat.pow_le_pow_right two_pos hd) (by norm_num))
                exact ⟨b, i, j, rfl, hj, hθ_eq, hbw⟩
        _ = 4 * (S : ℝ) * ∑ q ∈ Q_rs, q.width := by
            rw [Finset.sum_product]
            have hpair : ∀ q : GarnettDyadicBox,
                ∑ _b ∈ ({false, true} : Finset Bool), 2 * (S : ℝ) * q.width =
                  4 * (S : ℝ) * q.width := fun q ↦ by
              rw [Finset.sum_pair (by decide)]; ring
            simp_rw [hpair, ← Finset.mul_sum]
        _ ≤ 4 * (S : ℝ) * (24 * C_pack * h) := mul_le_mul_of_nonneg_left hQ_rs_pack (by positivity)
        _ = 96 * (S : ℝ) * C_pack * h := by ring
    have hray_large_le :
        ∑ e ∈ F_ray_large, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤ 12 * (S : ℝ) * h := by
      let part : ℤ → Finset (GarnettFineEdge M N S) := fun k ↦
        F_ray_large.filter fun e ↦ (outerBox e).angleLeft ∈ ik k
      have hsub : F_ray_large ⊆ ({-1, 0, 1} : Finset ℤ).biUnion part := fun e he ↦ by
        obtain ⟨hray, _⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨b, i, j, rfl, hj, _⟩ := hray
        have hm_pos : 0 < ‖((GarnettFineEdge.outerRad b i j :
            GarnettFineEdge M N S).toSubarc r₀).midpoint‖ :=
          (outerEdge_midpoint_weight_and_angle (e := .outerRad b i j) rfl).2.2.1
        have hm_eq := outerRad_zero_midpoint_eq (M := M) (N := N) (S := S) r₀ b i j hj
        have hm_win := hF_val_win _ (Finset.mem_filter.mp he).1
        rw [hm_eq] at hm_win
        have hb_2π : b.angleLeft ∈ Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨b.angleLeft_nonneg, by
            linarith [b.width_pos, b.angleRight_eq_angleLeft_add_width, b.angleRight_le_two_pi]⟩
        obtain ⟨k, hk, hb_ik⟩ := mem_diskCarlesonWindow_angle_cases hm_pos hb_2π hh2π hm_win
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨he, hb_ik⟩⟩
      have hgrid : ∀ e ∈ F_ray_large, ∃ d m : ℕ,
          (outerBox e).angleLeft = (m : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d)) ∧
            h < 2 * Real.pi / (32 * (2 : ℝ) ^ d) := fun e he ↦ by
        obtain ⟨hray, hqw⟩ := (Finset.mem_filter.mp he).2
        have hspec := rayAnchorOf_spec hray
        let q := rayAnchorOf f ε e
        have hqw' : h < 2 * Real.pi / (32 * (2 : ℝ) ^ q.depth) := by
          rw [← GarnettDyadicBox.width_def]; exact lt_trans (by linarith) hqw
        rcases hspec.2.2 with hl | hr
        · refine ⟨q.depth, q.idx, ?_, hqw'⟩
          rw [hl, GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def]
        · refine ⟨q.depth, q.idx + 1, ?_, hqw'⟩
          rw [hr, GarnettDyadicBox.angleRight_def, GarnettDyadicBox.width_def]
          push_cast; rfl
      have hpart_le : ∀ k : ℤ,
          ∑ e ∈ part k, (1 - ‖(e.toSubarc r₀).midpoint‖) ≤ 4 * (S : ℝ) * h := fun k ↦ by
        by_cases hne : (part k).Nonempty
        · obtain ⟨e₀, he₀⟩ := hne
          let θ₀_ray := (outerBox e₀).angleLeft
          have he₀_rl := (Finset.mem_filter.mp he₀).1
          have hθ₀_ik : θ₀_ray ∈ ik k := (Finset.mem_filter.mp he₀).2
          obtain ⟨d₀, m₀, hm₀, hw₀⟩ := hgrid e₀ he₀_rl
          have hle_ray :=
            ray_angle_sum_le (θ := θ₀_ray) (by positivity : 0 ≤ 2 * h) (part k) fun e he ↦ by
              have he_rl := (Finset.mem_filter.mp he).1
              have he_ik := (Finset.mem_filter.mp he).2
              have he_val := (Finset.mem_filter.mp he_rl).1
              have hbw := (houter_props e he_val).2
              obtain ⟨hray, _⟩ := (Finset.mem_filter.mp he_rl).2
              obtain ⟨b, i, j, rfl, hj, _⟩ := hray
              obtain ⟨d, m, hm, hw⟩ := hgrid (.outerRad b i j) he_rl
              have huniq := dyadicGridPoint_unique_in_interval
                (a := θ₀' - (k : ℝ) * (2 * Real.pi)) (b := θ₀' - (k : ℝ) * (2 * Real.pi) + h)
                (by ring_nf; exact le_rfl) hh0 (by rwa [← hm]) (by rwa [← hm₀]) hw hw₀
              have hθ_eq : b.angleLeft = θ₀_ray := hm.trans (huniq.trans hm₀.symm)
              exact ⟨b, i, j, rfl, hj, hθ_eq, hbw⟩
          exact hle_ray.trans_eq (by ring)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          positivity
      calc ∑ e ∈ F_ray_large, (1 - ‖(e.toSubarc r₀).midpoint‖)
          ≤ ∑ e ∈ ({-1, 0, 1} : Finset ℤ).biUnion part, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hnn e
        _ ≤ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), ∑ e ∈ part k, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
            finset_sum_biUnion_le _ _ _ hnn
        _ ≤ ∑ _k ∈ ({-1, 0, 1} : Finset ℤ), 4 * (S : ℝ) * h :=
            Finset.sum_le_sum fun k _ ↦ hpart_le k
        _ = 12 * (S : ℝ) * h := by norm_num; ring
    have hsum_union :=
      finset_sum_union_le (fun e : GarnettFineEdge M N S ↦ 1 - ‖(e.toSubarc r₀).midpoint‖) hnn
    calc ∑ e ∈ F, (1 - ‖(e.1.toSubarc r₀).midpoint‖)
        = ∑ e ∈ F_val, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          (Finset.sum_image (f := fun e : GarnettFineEdge M N S ↦ 1 - ‖(e.toSubarc r₀).midpoint‖)
            fun x _ y _ hxy ↦ Subtype.ext hxy).symm
      _ ≤ ∑ e ∈ F_dir ∪ F_base ∪ F_ray_small ∪ F_ray_large, (1 - ‖(e.toSubarc r₀).midpoint‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun e _ _ ↦ hnn e
      _ ≤ (∑ e ∈ F_dir, (1 - ‖(e.toSubarc r₀).midpoint‖)) +
            (∑ e ∈ F_base, (1 - ‖(e.toSubarc r₀).midpoint‖)) +
            (∑ e ∈ F_ray_small, (1 - ‖(e.toSubarc r₀).midpoint‖)) +
            (∑ e ∈ F_ray_large, (1 - ‖(e.toSubarc r₀).midpoint‖)) := by
          linarith [hsum_union (F_dir ∪ F_base ∪ F_ray_small) F_ray_large,
            hsum_union (F_dir ∪ F_base) F_ray_small, hsum_union F_dir F_base]
      _ ≤ 144 * (S : ℝ) ^ 2 * C_pack * h + 128 * (S : ℝ) * h +
            96 * (S : ℝ) * C_pack * h + 12 * (S : ℝ) * h := by linarith
      _ = (128 * (S : ℝ) + 144 * (S : ℝ) ^ 2 * C_pack +
            96 * (S : ℝ) * C_pack + 12 * (S : ℝ)) * h := by ring
      _ ≤ C_win * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh0.le

/-- **Carleson sequence bound for fine polar contour edges**: for any `ε ∈ (0, 1)`, there exists
`C > 0` depending only on `ε` such that for every bounded holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` with `‖f‖ ≤ 1`, the midpoints `(e.toSubarc (fineCoreRadius ε)).midpoint`
indexed by boundary edges of `garnettFineColor f ε` form an `IsDiskCarlesonSequence` with
constant `C`. -/
theorem garnettFineContour_carlesonSequence {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → (∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1) →
      let M := fineInnerNRad ε
      let N := fineNSub ε
      let S := fineNSub ε
      let r₀ := fineCoreRadius ε
      let col := garnettFineColor f ε
      let hM : 2 ≤ M := by have := fineInnerNRad_ge hε₀ hε₁; dsimp [M]; omega
      let hN : 2 ≤ N := by have := fineNSub_ge hε₀ hε₁; dsimp [N]; omega
      let hS : 1 ≤ S := fineNSub_pos ε
      IsDiskCarlesonSequence
        (fun e : {e : GarnettFineEdge M N S //
            col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)} ↦
          (e.1.toSubarc r₀).midpoint) C := by
  obtain ⟨C_pack, hC_pack_pos, hpack⟩ := garnettPacking_width_sum_le hε₀ hε₁
  let S₀ := fineNSub ε
  let C_glob := fineCarlesonGlobalConst ε C_pack
  let C_win := fineCarlesonWindowConst ε C_pack
  have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast fineNSub_pos ε
  have hC_glob_nn : 0 ≤ C_glob := by dsimp [C_glob, fineCarlesonGlobalConst]; positivity
  have hC_win_pos : 0 < C_win := by
    have hpos : 0 < 128 * (S₀ : ℝ) + 144 * (S₀ : ℝ) ^ 2 * C_pack +
        96 * (S₀ : ℝ) * C_pack + 12 * (S₀ : ℝ) := by positivity
    exact lt_of_lt_of_le hpos (le_max_right _ _)
  refine ⟨C_win, hC_win_pos, ?_⟩
  intro f hf hb M N S r₀ col hM hN hS
  classical
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  have hpack_f : ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
      (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
      ∑ b ∈ F, b.width ≤ C_pack * a.width := hpack hf hb
  let z : {e : GarnettFineEdge M N S //
      col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)} → ℂ :=
    fun e ↦ (e.1.toSubarc r₀).midpoint
  have hz_ball : ∀ k, z k ∈ ball (0 : ℂ) 1 := fun k ↦
    (fineEdge_inUnitDisc hr₀ hr₁ k.1).midpoint_mem_ball
  have hnn : ∀ k, 0 ≤ 1 - ‖z k‖ := fun k ↦
    sub_nonneg.mpr (mem_ball_zero_iff.mp (hz_ball k)).le
  refine ⟨hz_ball, ?_, ?_⟩
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
    refine ENNReal.ofReal_le_ofReal ?_
    have hglob := finset_global_sum_le hε₀ hM hN hS hpack_f F
    have hle : C_glob ≤ C_win := le_trans (by linarith) (le_max_left _ _)
    exact hglob.trans (mul_le_mul_of_nonneg_right hle Real.two_pi_pos.le)
  · intro θ₀ h ⟨hh0, hh2π⟩
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    let F_win := F.filter fun k ↦ z k ∈ diskCarlesonWindow θ₀ h
    calc ∑ k ∈ F, (z ⁻¹' diskCarlesonWindow θ₀ h).indicator
            (fun j ↦ ENNReal.ofReal (1 - ‖z j‖)) k
        = ∑ k ∈ F, if z k ∈ diskCarlesonWindow θ₀ h then ENNReal.ofReal (1 - ‖z k‖) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [Set.indicator_apply, Set.mem_preimage]
      _ = ∑ k ∈ F_win, ENNReal.ofReal (1 - ‖z k‖) := (Finset.sum_filter _ _).symm
      _ = ENNReal.ofReal (∑ k ∈ F_win, (1 - ‖z k‖)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k).symm
      _ ≤ ENNReal.ofReal (C_win * h) := ENNReal.ofReal_le_ofReal
          (finset_window_sum_le hε₀ hM hN hS hpack_f hC_pack_pos.le hh0 hh2π F_win
            fun k hk ↦ (Finset.mem_filter.mp hk).2)

/-- **Garnett–Cohn Carleson contour existence for bounded holomorphic functions**: for every
`ε ∈ (0, 1)` and every complex differentiable `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with
`‖f w‖ ≤ 1`, there exist a countable index type `ι`, subarcs `I : ι → DiskCarlesonSubarc`, and an
open sublevel set `Ω ⊆ Metric.ball (0 : ℂ) 1` forming an `IsGarnettCarlesonContour f ε I Ω`. -/
theorem garnett_exists_carlesonContour_of_bounded {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (ι : Type) (I : ι → DiskCarlesonSubarc) (Ω : Set ℂ), IsGarnettCarlesonContour f ε I Ω := by
  let M := fineInnerNRad ε
  let N := fineNSub ε
  let S := fineNSub ε
  let r₀ := fineCoreRadius ε
  let col := garnettFineColor f ε
  have hM : 2 ≤ M := fineInnerNRad_ge_two hε₀ hε₁
  have hN : 2 ≤ N := fineNSub_ge_two hε₀ hε₁
  have hS : 1 ≤ S := fineNSub_pos ε
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  let ι := {e : GarnettFineEdge M N S // col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)}
  let I : ι → DiskCarlesonSubarc := fun e ↦ e.1.toSubarc r₀
  let Ω : Set ℂ := fineContourOpen r₀ col
  obtain ⟨hΩ_open, hΩ_sub, hε₀_mem, hΩ_lt, hcomp_gt, hband, hfront⟩ :=
    garnettFineContour_modulus_band hf hb hε₀ hε₁
  obtain ⟨δ₁, δ₂, hδ₁, hδ₁₂, hδ₂, hlen⟩ :=
    garnettFineEdge_endpoint_pseudoDist_bounds hε₀ hε₁
  obtain ⟨hm_ball, δ_sep, hδ_sep, hsep⟩ :=
    garnettFineEdge_midpoint_separated (M_rad := M) (N_rad := N) (N_sub := S) hr₀ hr₁
  obtain ⟨C, hC_pos, hcarl⟩ := garnettFineContour_carlesonSequence hε₀ hε₁
  refine ⟨ι, I, Ω, inferInstance, hε₀, hε₁, hΩ_open, hΩ_sub,
    fun e ↦ fineEdge_inUnitDisc hr₀ hr₁ e.1,
    fun e₁ e₂ hne ↦ fineEdge_openArc_pairwise_disjoint hr₀ hr₁ (Subtype.coe_ne_coe.mpr hne),
    ⟨ε / 8, hε₀_mem, hΩ_lt, hcomp_gt, fun e z hz ↦ hband e.1 e.2 z hz⟩,
    ?_, ⟨δ₁, δ₂, hδ₁, hδ₁₂, hδ₂, fun e ↦ hlen e.1⟩,
    ⟨fun e ↦ hm_ball e.1, δ_sep, hδ_sep,
      fun e₁ e₂ hne ↦ hsep (Subtype.coe_ne_coe.mpr hne)⟩,
    ⟨C, hC_pos, hcarl hf hb⟩⟩
  intro z hzx
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp (hfront hzx)
  exact Set.mem_iUnion.mpr ⟨⟨e, he⟩, hze⟩

end MainTheorems

end Complex
