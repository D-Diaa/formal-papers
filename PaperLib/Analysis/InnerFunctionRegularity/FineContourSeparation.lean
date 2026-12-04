module

public import PaperLib.Analysis.InnerFunctionRegularity.FinePolarGrid

import PaperLib.Analysis.InnerFunctionRegularity.FinePolarColoring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pseudohyperbolic Separation of Fine Polar Contour Midpoints

Proves that for any radial and angular grid resolutions `M_rad N_rad N_sub : ℕ` and core radius
`r_core ∈ (0, annulusRadLo)`, the family of subarc midpoints
`(e.toSubarc r_core).midpoint` across all edges `e : GarnettFineEdge M_rad N_rad N_sub` is
uniformly pseudohyperbolically separated in the open unit disc `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `PaperLib.Analysis.InnerFunctionRegularity.garnettFineEdge_midpoint_separated`
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Function Metric Real Set

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma toSubarc_coreCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.coreCirc j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular r_core ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_innerCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (k : Fin (M_rad - 1)) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerCirc k j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub) (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_annCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.annCirc j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular annulusRadLo ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_innerRad_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerRad k j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .radial (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
        (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub) := rfl

private lemma abs_sin_sub_int_mul_pi (x : ℝ) (n : ℤ) :
    |Real.sin (x - (n : ℝ) * Real.pi)| = |Real.sin x| := by
  rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
  refine Int.induction_on (-n) (by simp) ?_ ?_
  · intro k ih
    have hadd :
        x + (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi =
          (x + ((k : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [hadd, Real.sin_add_pi, abs_neg]
    exact ih
  · intro k ih
    have hsub :
        x + (((-1 - (k : ℤ) : ℤ)) : ℝ) * Real.pi =
          (x + ((-k : ℤ) : ℝ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) = ((-1 - (k : ℤ) : ℤ) : ℝ) by congr 1; omega,
      hsub, Real.sin_sub_pi, abs_neg]
    exact ih

private def edgeIsInner {M N S : ℕ} : GarnettFineEdge M N S → Bool
  | .coreCirc _ | .innerCirc _ _ | .annCirc _ | .innerRad _ _ => true
  | .outerCirc _ _ _ | .outerTransCirc _ _ _ | .outerRad _ _ _ => false

private def outerBox {M N S : ℕ} : GarnettFineEdge M N S → GarnettDyadicBox
  | .outerCirc b _ _ | .outerTransCirc b _ _ | .outerRad b _ _ => b
  | _ => ⟨0, 0, by decide⟩

private lemma inner_midpoint_norm_le {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr₀ : 0 < r_core) (hr₁ : r_core < annulusRadLo)
    {e : GarnettFineEdge M_rad N_rad N_sub} (he : edgeIsInner e = true) :
    ‖(e.toSubarc r_core).midpoint‖ ≤ annulusRadLo := by
  have hrstep := fineInnerRadStep_nonneg hr₁ M_rad
  cases e with
  | coreCirc j =>
      rw [toSubarc_coreCirc_eq]
      simp only [DiskCarlesonSubarc.midpoint_circular]
      rw [norm_pcirc hr₀.le]
      exact hr₁.le
  | innerCirc k j =>
      rw [toSubarc_innerCirc_eq]
      simp only [DiskCarlesonSubarc.midpoint_circular]
      have hnn : 0 ≤ r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad := by positivity
      rw [norm_pcirc hnn]
      have hM : 0 < M_rad := by have := k.isLt; omega
      have hk1 : k.1 + 1 ≤ M_rad := by have := k.isLt; omega
      have := fineInner_rad_hi_le hr₁ hk1 hM
      push_cast at this; exact this
  | annCirc j =>
      rw [toSubarc_annCirc_eq]
      simp only [DiskCarlesonSubarc.midpoint_circular]
      rw [norm_pcirc annulusRadLo_pos.le]
  | innerRad k j =>
      rw [toSubarc_innerRad_eq]
      simp only [DiskCarlesonSubarc.midpoint_radial]
      have hnn : 0 ≤ ((r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad) +
          (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)) / 2 := by positivity
      rw [norm_pcirc hnn]
      have hM : 0 < M_rad := by have := k.isLt; omega
      have hle := fineInner_rad_hi_le hr₁ k.isLt hM
      push_cast at hle
      linarith
  | outerCirc _ _ _ => simp [edgeIsInner] at he
  | outerTransCirc _ _ _ => simp [edgeIsInner] at he
  | outerRad _ _ _ => simp [edgeIsInner] at he

private lemma outerEdge_midpoint_props {M_rad N_rad N_sub : ℕ} (hS : 0 < N_sub) {r_core : ℝ}
    {e : GarnettFineEdge M_rad N_rad N_sub} (he : edgeIsInner e = false) :
    let b := outerBox e
    let N' := max N_rad 1
    let u_r := b.width / (4 * (N' : ℝ))
    let u_θ := b.width / (4 * (N_sub : ℝ))
    let m := (e.toSubarc r_core).midpoint
    1 - b.width ≤ ‖m‖ ∧ ‖m‖ ≤ 1 - b.width / 2 ∧ 3 / 4 < ‖m‖ ∧
      ∃ R A : ℕ, ‖m‖ = 1 - (R : ℝ) * u_r ∧ m = pcirc (1 - (R : ℝ) * u_r) ((A : ℝ) * u_θ) := by
  let N' := max N_rad 1
  have hN' : 0 < N' := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  cases e with
  | coreCirc _ => simp [edgeIsInner] at he
  | innerCirc _ _ => simp [edgeIsInner] at he
  | annCirc _ => simp [edgeIsInner] at he
  | innerRad _ _ => simp [edgeIsInner] at he
  | outerCirc b i j =>
      dsimp only [outerBox]
      have hN : 0 < N_rad := by have := i.isLt; omega
      have hN'_eq : N' = N_rad := max_eq_left hN
      set u_r := b.width / (4 * (N' : ℝ))
      set u_θ := b.width / (4 * (N_sub : ℝ))
      have hstep_r : fineOuterRadStep b N_rad = 2 * u_r := by
        rw [fineOuterRadStep_def]
        dsimp [u_r]; rw [hN'_eq]; ring
      have hstep_θ : fineOuterAngStep b N_sub = 2 * u_θ := by
        rw [fineOuterAngStep_def]; dsimp [u_θ]; ring
      have hbw_r : b.width = 4 * (N' : ℝ) * u_r := by
        dsimp [u_r]; field_simp [Nat.cast_ne_zero.mpr hN'.ne']
      have hbw_θ : b.width = 4 * (N_sub : ℝ) * u_θ := by
        dsimp [u_θ]; field_simp [Nat.cast_ne_zero.mpr hS.ne']
      have hbl : b.angleLeft = 4 * (N_sub : ℝ) * (b.idx : ℝ) * u_θ := by
        rw [GarnettDyadicBox.angleLeft_def, hbw_θ]; ring
      let r := b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad
      let θ := ((b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub) +
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub)) / 2
      have hm_eq : ((GarnettFineEdge.outerCirc b i j :
          GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core).midpoint = pcirc r θ := rfl
      have hile : 2 * i.1 + 2 ≤ 4 * N' := by have := i.isLt; omega
      let R := 4 * N' - 2 * i.1 - 2
      let A := 4 * N_sub * b.idx + 2 * j.1 + 1
      have hR : (R : ℝ) = 4 * (N' : ℝ) - 2 * (i.1 : ℝ) - 2 := by
        have : (R : ℤ) = (4 * N' : ℤ) - 2 * i.1 - 2 := by dsimp [R]; omega
        exact_mod_cast this
      have hA : (A : ℝ) = 4 * (N_sub : ℝ) * (b.idx : ℝ) + 2 * (j.1 : ℝ) + 1 := by
        dsimp [A]; push_cast; ring
      have hr_eq : r = 1 - (R : ℝ) * u_r := by
        dsimp [r]; rw [GarnettDyadicBox.radLo_def, hbw_r, hstep_r, hR]; ring
      have hθ_eq : θ = (A : ℝ) * u_θ := by
        dsimp [θ]; rw [hbl, hstep_θ, hA]; ring
      have hr_lo : 1 - b.width ≤ r := by
        dsimp [r]; rw [← GarnettDyadicBox.radLo_def]
        have := fineOuterRadStep_nonneg b N_rad; nlinarith
      have hr_hi : r ≤ 1 - b.width / 2 := by
        dsimp [r]; rw [← GarnettDyadicBox.radHi_def]
        have := fineOuter_rad_hi_le b (by have := i.isLt; omega : i.1 + 1 ≤ N_rad) hN
        push_cast at this; exact this
      have hr_gt34 : 3 / 4 < r := by linarith [b.width_lt_quarter]
      have hn : ‖pcirc r θ‖ = r := norm_pcirc (by linarith) θ
      rw [hm_eq, hn]
      exact ⟨hr_lo, hr_hi, hr_gt34, R, A, hr_eq, by rw [hr_eq, hθ_eq]⟩
  | outerTransCirc b hb j =>
      dsimp only [outerBox]
      set u_r := b.width / (4 * (N' : ℝ))
      set u_θ := b.width / (4 * (N_sub : ℝ))
      have hstep_θ : fineOuterAngStep b N_sub = 2 * u_θ := by
        rw [fineOuterAngStep_def]; dsimp [u_θ]; ring
      have hbw_r : b.width = 4 * (N' : ℝ) * u_r := by
        dsimp [u_r]; field_simp [Nat.cast_ne_zero.mpr hN'.ne']
      have hbw_θ : b.width = 4 * (N_sub : ℝ) * u_θ := by
        dsimp [u_θ]; field_simp [Nat.cast_ne_zero.mpr hS.ne']
      have hbl : b.angleLeft = 4 * (N_sub : ℝ) * (b.idx : ℝ) * u_θ := by
        rw [GarnettDyadicBox.angleLeft_def, hbw_θ]; ring
      let r := b.radLo
      let θ := ((b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub) +
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub)) / 2
      have hm_eq : ((GarnettFineEdge.outerTransCirc b hb j :
          GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core).midpoint = pcirc r θ := rfl
      let R := 4 * N'
      let A := 4 * N_sub * b.idx + 2 * j.1 + 1
      have hR : (R : ℝ) = 4 * (N' : ℝ) := by dsimp [R]; push_cast; ring
      have hA : (A : ℝ) = 4 * (N_sub : ℝ) * (b.idx : ℝ) + 2 * (j.1 : ℝ) + 1 := by
        dsimp [A]; push_cast; ring
      have hr_eq : r = 1 - (R : ℝ) * u_r := by
        dsimp [r]; rw [GarnettDyadicBox.radLo_def, hbw_r, hR]
      have hθ_eq : θ = (A : ℝ) * u_θ := by
        dsimp [θ]; rw [hbl, hstep_θ, hA]; ring
      have hr_lo : 1 - b.width ≤ r := b.radLo_def.le
      have hr_hi : r ≤ 1 - b.width / 2 := b.radLo_lt_radHi.le.trans b.radHi_def.le
      have hr_gt34 : 3 / 4 < r := b.radLo_gt_three_quarters
      have hn : ‖pcirc r θ‖ = r := norm_pcirc b.radLo_pos.le θ
      rw [hm_eq, hn]
      exact ⟨hr_lo, hr_hi, hr_gt34, R, A, hr_eq, by rw [hr_eq, hθ_eq]⟩
  | outerRad b i j =>
      dsimp only [outerBox]
      have hN : 0 < N_rad := by have := i.isLt; omega
      have hN'_eq : N' = N_rad := max_eq_left hN
      set u_r := b.width / (4 * (N' : ℝ))
      set u_θ := b.width / (4 * (N_sub : ℝ))
      have hstep_r : fineOuterRadStep b N_rad = 2 * u_r := by
        rw [fineOuterRadStep_def]
        dsimp [u_r]; rw [hN'_eq]; ring
      have hstep_θ : fineOuterAngStep b N_sub = 2 * u_θ := by
        rw [fineOuterAngStep_def]; dsimp [u_θ]; ring
      have hbw_r : b.width = 4 * (N' : ℝ) * u_r := by
        dsimp [u_r]; field_simp [Nat.cast_ne_zero.mpr hN'.ne']
      have hbw_θ : b.width = 4 * (N_sub : ℝ) * u_θ := by
        dsimp [u_θ]; field_simp [Nat.cast_ne_zero.mpr hS.ne']
      have hbl : b.angleLeft = 4 * (N_sub : ℝ) * (b.idx : ℝ) * u_θ := by
        rw [GarnettDyadicBox.angleLeft_def, hbw_θ]; ring
      let r := ((b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad) +
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)) / 2
      let θ := b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub
      have hm_eq : ((GarnettFineEdge.outerRad b i j :
          GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core).midpoint = pcirc r θ := rfl
      have hile : 2 * i.1 + 1 ≤ 4 * N' := by have := i.isLt; omega
      let R := 4 * N' - 2 * i.1 - 1
      let A := 4 * N_sub * b.idx + 2 * j.1
      have hR : (R : ℝ) = 4 * (N' : ℝ) - 2 * (i.1 : ℝ) - 1 := by
        have : (R : ℤ) = (4 * N' : ℤ) - 2 * i.1 - 1 := by dsimp [R]; omega
        exact_mod_cast this
      have hA : (A : ℝ) = 4 * (N_sub : ℝ) * (b.idx : ℝ) + 2 * (j.1 : ℝ) := by
        dsimp [A]; push_cast; ring
      have hr_eq : r = 1 - (R : ℝ) * u_r := by
        dsimp [r]; rw [GarnettDyadicBox.radLo_def, hbw_r, hstep_r, hR]; ring
      have hθ_eq : θ = (A : ℝ) * u_θ := by
        dsimp [θ]; rw [hbl, hstep_θ, hA]; ring
      have hr_lo : 1 - b.width ≤ r := by
        dsimp [r]; rw [← GarnettDyadicBox.radLo_def]
        have := fineOuterRadStep_nonneg b N_rad; nlinarith
      have hr_hi : r ≤ 1 - b.width / 2 := by
        dsimp [r]; rw [← GarnettDyadicBox.radHi_def]
        have h1 := fineOuter_rad_hi_le b i.isLt hN; push_cast at h1
        have := fineOuterRadStep_nonneg b N_rad
        nlinarith
      have hr_gt34 : 3 / 4 < r := by linarith [b.width_lt_quarter]
      have hn : ‖pcirc r θ‖ = r := norm_pcirc (by linarith) θ
      rw [hm_eq, hn]
      exact ⟨hr_lo, hr_hi, hr_gt34, R, A, hr_eq, by rw [hr_eq, hθ_eq]⟩

private lemma outer_depth_sep {M_rad N_rad N_sub : ℕ} (hS : 0 < N_sub) {r_core : ℝ}
    (hr₀ : 0 < r_core) (hr₁ : r_core < annulusRadLo)
    {e₁ e₂ : GarnettFineEdge M_rad N_rad N_sub}
    (ho₁ : edgeIsInner e₁ = false) (ho₂ : edgeIsInner e₂ = false)
    (hle_d : (outerBox e₁).depth ≤ (outerBox e₂).depth)
    (hne_m : (e₁.toSubarc r_core).midpoint ≠ (e₂.toSubarc r_core).midpoint) :
    3 / (16 * Real.pi * ((max N_rad N_sub : ℕ) : ℝ) + 3) ≤
      diskPseudoDist (e₁.toSubarc r_core).midpoint (e₂.toSubarc r_core).midpoint := by
  let N' := max N_rad 1
  let L := max N_rad N_sub
  have hN' : 0 < N' := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hL : 0 < L := lt_of_lt_of_le hS (le_max_right _ _)
  have hN'_le_L : N' ≤ L := by dsimp [N', L]; omega
  have hS_le_L : N_sub ≤ L := le_max_right _ _
  let b₁ := outerBox e₁
  let b₂ := outerBox e₂
  let m₁ := (e₁.toSubarc r_core).midpoint
  let m₂ := (e₂.toSubarc r_core).midpoint
  obtain ⟨_, _, hr₁_gt34, R₁, A₁, hr₁_eq, hm₁_eq⟩ := outerEdge_midpoint_props hS ho₁
  obtain ⟨hb₂_lo, _, _, R₂, A₂, hr₂_eq, hm₂_eq⟩ := outerEdge_midpoint_props hS ho₂
  set δ_r : ℝ := b₂.width / (4 * (N' : ℝ))
  set δ_θ : ℝ := b₂.width / (4 * (N_sub : ℝ))
  set δ : ℝ := b₂.width / (4 * (L : ℝ))
  have hδ_r : 0 < δ_r := div_pos b₂.width_pos (by positivity)
  have hδ_θ : 0 < δ_θ := div_pos b₂.width_pos (by positivity)
  have hδ_le_r : δ ≤ δ_r := by
    dsimp [δ, δ_r]
    exact div_le_div_of_nonneg_left b₂.width_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN'_le_L) (by norm_num))
  have hδ_le_θ : δ ≤ δ_θ := by
    dsimp [δ, δ_θ]
    exact div_le_div_of_nonneg_left b₂.width_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_le_L) (by norm_num))
  let k : ℕ := b₂.depth - b₁.depth
  have hb₁_eq : b₁.width = (2 : ℝ) ^ k * b₂.width :=
    GarnettDyadicBox.width_eq_pow_mul b₁ b₂ hle_d
  have hu₁_r : b₁.width / (4 * (N' : ℝ)) = ((2 ^ k : ℕ) : ℝ) * δ_r := by
    rw [hb₁_eq]; dsimp [δ_r]; push_cast; ring
  have hu₁_θ : b₁.width / (4 * (N_sub : ℝ)) = ((2 ^ k : ℕ) : ℝ) * δ_θ := by
    rw [hb₁_eq]; dsimp [δ_θ]; push_cast; ring
  let R₁' : ℕ := R₁ * 2 ^ k
  let A₁' : ℕ := A₁ * 2 ^ k
  have hm₁_δ : m₁ = pcirc (1 - (R₁' : ℝ) * δ_r) ((A₁' : ℝ) * δ_θ) := by
    have h1 : m₁ = pcirc (1 - (R₁ : ℝ) * (b₁.width / (4 * (N' : ℝ))))
        ((A₁ : ℝ) * (b₁.width / (4 * (N_sub : ℝ)))) := hm₁_eq
    rw [h1, hu₁_r, hu₁_θ]; dsimp [R₁', A₁']; push_cast; ring_nf
  have hr₁_δ : ‖m₁‖ = 1 - (R₁' : ℝ) * δ_r := by
    rw [hr₁_eq, hu₁_r]; dsimp [R₁']; push_cast; ring
  have hm₂_δ : m₂ = pcirc (1 - (R₂ : ℝ) * δ_r) ((A₂ : ℝ) * δ_θ) := hm₂_eq
  have hr₂_δ : ‖m₂‖ = 1 - (R₂ : ℝ) * δ_r := hr₂_eq
  have hsub_ge : (3 / (2 * Real.pi)) * δ ≤ ‖m₁ - m₂‖ := by
    by_cases hReq : R₁' = R₂
    · have hr12 : ‖m₁‖ = ‖m₂‖ := by rw [hr₁_δ, hr₂_δ, hReq]
      have hr₁_nn : 0 ≤ ‖m₁‖ := norm_nonneg _
      have hchord : ‖m₁ - m₂‖ =
          2 * ‖m₁‖ * |Real.sin (((A₁' : ℝ) * δ_θ - (A₂ : ℝ) * δ_θ) / 2)| := by
        conv_lhs => rw [hm₁_δ, hm₂_δ, ← hr₁_δ, ← hr₂_δ, ← hr12]
        exact norm_pcirc_sub_pcirc_same_rad hr₁_nn _ _
      let M_ang : ℕ := 32 * 2 ^ b₂.depth * (4 * N_sub)
      have hM_δ : (M_ang : ℝ) * δ_θ = 2 * Real.pi := by
        dsimp [M_ang, δ_θ]; rw [GarnettDyadicBox.width_def]; push_cast
        field_simp [pow_ne_zero, Nat.cast_ne_zero.mpr hS.ne']
      let x : ℝ := ((A₁' : ℝ) * δ_θ - (A₂ : ℝ) * δ_θ) / 2
      let n : ℤ := Int.floor (x / Real.pi + 1 / 2)
      have hn_lo : (n : ℝ) ≤ x / Real.pi + 1 / 2 := Int.floor_le _
      have hn_hi : x / Real.pi + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiff_le : |x - (n : ℝ) * Real.pi| ≤ Real.pi / 2 := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have : -1 / 2 ≤ x / Real.pi - (n : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_right this Real.pi_pos.le
          rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at hmul; linarith
        · have : x / Real.pi - (n : ℝ) ≤ 1 / 2 := by linarith
          have hmul := mul_le_mul_of_nonneg_right this Real.pi_pos.le
          rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at hmul; linarith
      have hmul_sin := Real.mul_abs_le_abs_sin hdiff_le
      rw [abs_sin_sub_int_mul_pi] at hmul_sin
      let q : ℤ := (A₁' : ℤ) - (A₂ : ℤ) - n * (M_ang : ℤ)
      have hdiff_x : x - (n : ℝ) * Real.pi = (q : ℝ) * (δ_θ / 2) := by
        have hπ : Real.pi = (M_ang : ℝ) * (δ_θ / 2) := by linarith
        dsimp [x, q]; push_cast; rw [hπ]; ring
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hqR : (q : ℝ) = 0 := by exact_mod_cast hq0
        have hx_eq : x - (n : ℝ) * Real.pi = 0 := by rw [hdiff_x, hqR, zero_mul]
        have hang_eq : (A₁' : ℝ) * δ_θ = (A₂ : ℝ) * δ_θ + (n : ℝ) * (2 * Real.pi) := by
          dsimp [x] at hx_eq; linarith
        have hexp : Complex.exp ((((A₁' : ℝ) * δ_θ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((((A₂ : ℝ) * δ_θ : ℝ) : ℂ) * Complex.I) := by
          have harg : ((((A₁' : ℝ) * δ_θ : ℝ) : ℂ) * Complex.I) =
              ((((A₂ : ℝ) * δ_θ : ℝ) : ℂ) * Complex.I) +
                (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [hang_eq]; push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        apply hne_m
        change m₁ = m₂
        rw [hm₁_δ, hm₂_δ, pcirc, pcirc, ← hr₁_δ, ← hr₂_δ, hr12, hexp]
      have hq_abs : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
      have hsin_ge : δ_θ / Real.pi ≤ |Real.sin x| := by
        have hx_abs : δ_θ / 2 ≤ |x - (n : ℝ) * Real.pi| := by
          rw [hdiff_x, abs_mul, abs_of_pos (by positivity : 0 < δ_θ / 2)]
          calc δ_θ / 2 = 1 * (δ_θ / 2) := (one_mul _).symm
            _ ≤ |(q : ℝ)| * (δ_θ / 2) := mul_le_mul_of_nonneg_right hq_abs (by positivity)
        have h1 : (2 / Real.pi) * (δ_θ / 2) ≤ (2 / Real.pi) * |x - (n : ℝ) * Real.pi| :=
          mul_le_mul_of_nonneg_left hx_abs (by positivity)
        have h2 : (2 / Real.pi) * (δ_θ / 2) = δ_θ / Real.pi := by
          field_simp [Real.pi_ne_zero]
        linarith
      rw [hchord]
      calc (3 / (2 * Real.pi)) * δ
          ≤ (3 / (2 * Real.pi)) * δ_θ := mul_le_mul_of_nonneg_left hδ_le_θ (by positivity)
        _ = 2 * (3 / 4) * (δ_θ / Real.pi) := by
            field_simp [Real.pi_ne_zero]; ring
        _ ≤ 2 * ‖m₁‖ * |Real.sin x| := by gcongr
    · have hR_abs : (1 : ℝ) ≤ |(R₁' : ℝ) - (R₂ : ℝ)| := by
        have hneZ : (R₁' : ℤ) - (R₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hReq)
        exact_mod_cast Int.one_le_abs hneZ
      have hr_diff : δ_r ≤ |‖m₁‖ - ‖m₂‖| := by
        rw [hr₁_δ, hr₂_δ,
          show (1 - (R₁' : ℝ) * δ_r) - (1 - (R₂ : ℝ) * δ_r) =
            -(((R₁' : ℝ) - (R₂ : ℝ)) * δ_r) by ring,
          abs_neg, abs_mul, abs_of_pos hδ_r]
        calc δ_r = 1 * δ_r := (one_mul _).symm
          _ ≤ |(R₁' : ℝ) - (R₂ : ℝ)| * δ_r := mul_le_mul_of_nonneg_right hR_abs hδ_r.le
      have hpi3 : 3 / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
      calc (3 / (2 * Real.pi)) * δ
          ≤ (3 / (2 * Real.pi)) * δ_r := mul_le_mul_of_nonneg_left hδ_le_r (by positivity)
        _ ≤ 1 * δ_r := mul_le_mul_of_nonneg_right hpi3 hδ_r.le
        _ = δ_r := one_mul δ_r
        _ ≤ |‖m₁‖ - ‖m₂‖| := hr_diff
        _ ≤ ‖m₁ - m₂‖ := abs_norm_sub_norm_le m₁ m₂
  have hden_le : ‖1 - star m₂ * m₁‖ ≤ 2 * b₂.width + ‖m₁ - m₂‖ := by
    have hid : 1 - star m₂ * m₁ = ((1 - ‖m₂‖ ^ 2 : ℝ) : ℂ) - star m₂ * (m₁ - m₂) := by
      have hmul : star m₂ * m₂ = ((‖m₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hmul]; ring
    have hm₂_lt1 : ‖m₂‖ < 1 :=
      mem_ball_zero_iff.mp (fineEdge_inUnitDisc hr₀ hr₁ e₂).midpoint_mem_ball
    have h1 : ‖((1 - ‖m₂‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖m₂‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg m₂])]
    have h2 : ‖star m₂ * (m₁ - m₂)‖ = ‖m₂‖ * ‖m₁ - m₂‖ := by rw [norm_mul, norm_star]
    have htri := (hid ▸ norm_sub_le ((1 - ‖m₂‖ ^ 2 : ℝ) : ℂ) (star m₂ * (m₁ - m₂))).trans_eq
      (by rw [h1, h2])
    have h1m : 1 - ‖m₂‖ ≤ b₂.width := by linarith
    have hsq2 : 1 - ‖m₂‖ ^ 2 ≤ 2 * b₂.width := by nlinarith [norm_nonneg m₂]
    nlinarith [norm_nonneg m₂, norm_nonneg (m₁ - m₂)]
  have hden_pos : 0 < ‖1 - star m₂ * m₁‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star m₂ * m₁)
    simp only [norm_one, norm_mul, norm_star] at h1
    have hm₁_lt1 : ‖m₁‖ < 1 :=
      mem_ball_zero_iff.mp (fineEdge_inUnitDisc hr₀ hr₁ e₁).midpoint_mem_ball
    have hm₂_lt1 : ‖m₂‖ < 1 :=
      mem_ball_zero_iff.mp (fineEdge_inUnitDisc hr₀ hr₁ e₂).midpoint_mem_ball
    nlinarith [norm_nonneg m₁, norm_nonneg m₂]
  set c : ℝ := (3 / (2 * Real.pi)) * δ
  have hc_pos : 0 < c := by
    have : 0 < δ := div_pos b₂.width_pos (by positivity)
    positivity
  have hden2 : 0 < 2 * b₂.width + ‖m₁ - m₂‖ := by
    have := b₂.width_pos; positivity
  have hmono : c / (2 * b₂.width + c) ≤ ‖m₁ - m₂‖ / (2 * b₂.width + ‖m₁ - m₂‖) := by
    rw [div_le_div_iff₀ (by have := b₂.width_pos; positivity) hden2]
    nlinarith [b₂.width_pos]
  have hceq : c / (2 * b₂.width + c) = 3 / (16 * Real.pi * (L : ℝ) + 3) := by
    have hbw_ne := b₂.width_pos.ne'
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    dsimp [c, δ]
    field_simp [hbw_ne, Real.pi_ne_zero, hL_ne]; ring
  rw [diskPseudoDist_def, diskMobiusSub_def, norm_div]
  calc 3 / (16 * Real.pi * (L : ℝ) + 3)
      = c / (2 * b₂.width + c) := hceq.symm
    _ ≤ ‖m₁ - m₂‖ / (2 * b₂.width + ‖m₁ - m₂‖) := hmono
    _ ≤ ‖m₁ - m₂‖ / ‖1 - star m₂ * m₁‖ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le

/-- **Pseudohyperbolic separation of fine-grid contour midpoints**: for any grid resolutions
`M_rad N_rad N_sub : ℕ` and core radius `r_core ∈ (0, annulusRadLo)`, the subarc midpoints
`(e.toSubarc r_core).midpoint` over all `e : GarnettFineEdge M_rad N_rad N_sub` form a
`Complex.IsDiskSeparatedSequence` in `Metric.ball (0 : ℂ) 1`. -/
theorem garnettFineEdge_midpoint_separated {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr₀ : 0 < r_core) (hr₁ : r_core < annulusRadLo) :
    Complex.IsDiskSeparatedSequence
      (fun e : GarnettFineEdge M_rad N_rad N_sub ↦ (e.toSubarc r_core).midpoint) := by
  by_cases hS0 : N_sub = 0
  · subst hS0
    have hempty : ∀ e : GarnettFineEdge M_rad N_rad 0, False := by
      intro e
      cases e with
      | coreCirc j | innerCirc _ j | annCirc j | innerRad _ j
      | outerCirc _ _ j | outerTransCirc _ _ j | outerRad _ _ j =>
        exact absurd j.isLt (by simp)
    exact ⟨fun e ↦ (hempty e).elim, 1 / 2, by norm_num, fun e₁ _ _ ↦ (hempty e₁).elim⟩
  have hS : 0 < N_sub := Nat.pos_of_ne_zero hS0
  let m : GarnettFineEdge M_rad N_rad N_sub → ℂ := fun e ↦ (e.toSubarc r_core).midpoint
  have hm_ball : ∀ e, m e ∈ ball (0 : ℂ) 1 := fun e ↦
    (fineEdge_inUnitDisc hr₀ hr₁ e).midpoint_mem_ball
  have hm_inj : Function.Injective m := fun e₁ e₂ heq ↦ by
    by_contra hne
    have hdisj := fineEdge_openArc_pairwise_disjoint hr₀ hr₁ hne
    have h1 : m e₁ ∈ (e₁.toSubarc r_core).openArc :=
      (fineEdge_inUnitDisc hr₀ hr₁ e₁).midpoint_mem_openArc
    have h2 : m e₂ ∈ (e₂.toSubarc r_core).openArc :=
      (fineEdge_inUnitDisc hr₀ hr₁ e₂).midpoint_mem_openArc
    exact Set.disjoint_left.mp hdisj h1 (heq ▸ h2)
  let innerSet : Finset (GarnettFineEdge M_rad N_rad N_sub) :=
    (Finset.univ.image .coreCirc) ∪
    (Finset.univ.image fun p : Fin (M_rad - 1) × Fin (64 * N_sub) ↦ .innerCirc p.1 p.2) ∪
    (Finset.univ.image .annCirc) ∪
    (Finset.univ.image fun p : Fin M_rad × Fin (64 * N_sub) ↦ .innerRad p.1 p.2)
  have hmem_inner : ∀ e : GarnettFineEdge M_rad N_rad N_sub,
      edgeIsInner e = true → e ∈ innerSet := by
    intro e he
    cases e with
    | coreCirc j =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    | innerCirc k j =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j)))))
    | annCirc j =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    | innerRad k j =>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j)))
    | outerCirc _ _ _ => simp [edgeIsInner] at he
    | outerTransCirc _ _ _ => simp [edgeIsInner] at he
    | outerRad _ _ _ => simp [edgeIsInner] at he
  let outerZeroSet : Finset (GarnettFineEdge M_rad N_rad N_sub) :=
    (Finset.univ.image fun p : Fin 32 × Fin (N_rad - 1) × Fin (2 * N_sub) ↦
      .outerCirc ⟨0, p.1.1, by rw [pow_zero, mul_one]; exact p.1.2⟩ p.2.1 p.2.2) ∪
    (Finset.univ.image fun p : Fin 32 × Fin N_rad × Fin (2 * N_sub) ↦
      .outerRad ⟨0, p.1.1, by rw [pow_zero, mul_one]; exact p.1.2⟩ p.2.1 p.2.2)
  let lowSet : Finset (GarnettFineEdge M_rad N_rad N_sub) := innerSet ∪ outerZeroSet
  have hmem_low_of_inner : ∀ e, edgeIsInner e = true → e ∈ lowSet := fun e he ↦
    Finset.mem_union_left _ (hmem_inner e he)
  have hmem_low_of_depth0 : ∀ e, edgeIsInner e = false → (outerBox e).depth = 0 → e ∈ lowSet := by
    intro e he hd0
    refine Finset.mem_union_right _ ?_
    cases e with
    | coreCirc _ => simp [edgeIsInner] at he
    | innerCirc _ _ => simp [edgeIsInner] at he
    | annCirc _ => simp [edgeIsInner] at he
    | innerRad _ _ => simp [edgeIsInner] at he
    | outerCirc b i j =>
        dsimp only [outerBox] at hd0
        rcases b with ⟨d, idx, hidx⟩
        dsimp only at hd0
        subst hd0
        have hk : idx < 32 := by rw [pow_zero, mul_one] at hidx; exact hidx
        let k : Fin 32 := ⟨idx, hk⟩
        have hbox : (⟨0, idx, hidx⟩ : GarnettDyadicBox) =
            ⟨0, k.1, by rw [pow_zero, mul_one]; exact k.2⟩ := rfl
        rw [hbox]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, i, j)))
    | outerTransCirc b hb j =>
        dsimp only [outerBox] at hd0
        exact absurd hd0 hb.ne'
    | outerRad b i j =>
        dsimp only [outerBox] at hd0
        rcases b with ⟨d, idx, hidx⟩
        dsimp only at hd0
        subst hd0
        have hk : idx < 32 := by rw [pow_zero, mul_one] at hidx; exact hidx
        let k : Fin 32 := ⟨idx, hk⟩
        have hbox : (⟨0, idx, hidx⟩ : GarnettDyadicBox) =
            ⟨0, k.1, by rw [pow_zero, mul_one]; exact k.2⟩ := rfl
        rw [hbox]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, i, j)))
  let D_low : Finset ℝ :=
    lowSet.offDiag.image fun p ↦ diskPseudoDist (m p.1) (m p.2)
  have hD_low : D_low.Nonempty := by
    let e₀ : GarnettFineEdge M_rad N_rad N_sub := .coreCirc ⟨0, by omega⟩
    let e₁ : GarnettFineEdge M_rad N_rad N_sub := .coreCirc ⟨1, by omega⟩
    have he₀ : e₀ ∈ lowSet := hmem_low_of_inner e₀ rfl
    have he₁ : e₁ ∈ lowSet := hmem_low_of_inner e₁ rfl
    have hne : e₀ ≠ e₁ := by simp [e₀, e₁]
    exact ⟨_, Finset.mem_image.mpr
      ⟨(e₀, e₁), Finset.mem_offDiag.mpr ⟨he₀, he₁, hne⟩, rfl⟩⟩
  have hD_low_pos : 0 < D_low.min' hD_low := by
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (D_low.min'_mem hD_low)
    rw [← heq]
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact diskPseudoDist_pos_of_ne (hm_ball p.1) (hm_ball p.2) (hm_inj.ne hne)
  let δ_out : ℝ := 3 / (16 * Real.pi * ((max N_rad N_sub : ℕ) : ℝ) + 3)
  have hδ_out : 0 < δ_out := by positivity
  let δ : ℝ := min (D_low.min' hD_low / 2) (min (1 / 32) (δ_out / 2))
  have hδ : 0 < δ := lt_min (half_pos hD_low_pos) (lt_min (by norm_num) (half_pos hδ_out))
  refine ⟨hm_ball, δ, hδ, fun e₁ e₂ hne ↦ ?_⟩
  change δ < diskPseudoDist (m e₁) (m e₂)
  have inner_vs_pos_depth : ∀ (a b : GarnettFineEdge M_rad N_rad N_sub),
      edgeIsInner a = true → edgeIsInner b = false → 0 < (outerBox b).depth →
      δ < diskPseudoDist (m a) (m b) := by
    intro a b ha hb hbd
    have ha_le : ‖m a‖ ≤ annulusRadLo := inner_midpoint_norm_le hr₀ hr₁ ha
    obtain ⟨hb_lo, _, _, _, _, _, _⟩ := outerEdge_midpoint_props hS hb
    have hbw_le : (outerBox b).width ≤ 2 * Real.pi / 64 := by
      rw [GarnettDyadicBox.width_def]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (outerBox b).depth := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (outerBox b).depth := pow_le_pow_right₀ one_le_two hbd
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hpow])
    have hnorm_diff : Real.pi / 32 ≤ ‖m b‖ - ‖m a‖ := by
      rw [annulusRadLo_def] at ha_le; linarith only [ha_le, hb_lo, hbw_le]
    have hsub_ge : 3 / 32 ≤ ‖m a - m b‖ := by
      have h1 : Real.pi / 32 ≤ ‖m a - m b‖ :=
        hnorm_diff.trans ((le_abs_self _).trans (by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le (m a) (m b)))
      linarith only [h1, Real.pi_gt_three]
    have hden_le : ‖1 - star (m b) * m a‖ ≤ 2 := by
      have htri := norm_sub_le (1 : ℂ) (star (m b) * m a)
      simp only [norm_one, norm_mul, norm_star] at htri
      have ha1 : ‖m a‖ < 1 := mem_ball_zero_iff.mp (hm_ball a)
      have hb1 : ‖m b‖ < 1 := mem_ball_zero_iff.mp (hm_ball b)
      nlinarith only [htri, ha1, hb1, norm_nonneg (m a), norm_nonneg (m b)]
    have hden_pos : 0 < ‖1 - star (m b) * m a‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star (m b) * m a)
      simp only [norm_one, norm_mul, norm_star] at htri
      have ha1 : ‖m a‖ < 1 := mem_ball_zero_iff.mp (hm_ball a)
      have hb1 : ‖m b‖ < 1 := mem_ball_zero_iff.mp (hm_ball b)
      nlinarith only [htri, ha1, hb1, norm_nonneg (m a), norm_nonneg (m b)]
    have hle_132 : δ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
    have hrho : 3 / 64 ≤ diskPseudoDist (m a) (m b) := by
      rw [diskPseudoDist_def, diskMobiusSub_def, norm_div, le_div_iff₀ hden_pos]
      linarith only [hsub_ge, hden_le]
    exact lt_of_le_of_lt hle_132 (lt_of_lt_of_le (by norm_num) hrho)
  have outer_vs_outer : ∀ (a b : GarnettFineEdge M_rad N_rad N_sub), a ≠ b →
      edgeIsInner a = false → edgeIsInner b = false →
      (outerBox a).depth ≤ (outerBox b).depth → δ < diskPseudoDist (m a) (m b) := by
    intro a b hab ha hb hle_d
    have hsep := outer_depth_sep hS hr₀ hr₁ ha hb hle_d (hm_inj.ne hab)
    have hle_out : δ ≤ δ_out / 2 := (min_le_right _ _).trans (min_le_right _ _)
    change δ_out ≤ diskPseudoDist (m a) (m b) at hsep
    exact lt_of_le_of_lt hle_out (lt_of_lt_of_le (half_lt_self hδ_out) hsep)
  cases hi₁ : edgeIsInner e₁ <;> cases hi₂ : edgeIsInner e₂
  · by_cases hle_d : (outerBox e₁).depth ≤ (outerBox e₂).depth
    · exact outer_vs_outer e₁ e₂ hne hi₁ hi₂ hle_d
    · rw [diskPseudoDist_comm]
      exact outer_vs_outer e₂ e₁ hne.symm hi₂ hi₁ (le_of_not_ge hle_d)
  · by_cases hd1 : (outerBox e₁).depth = 0
    · have hp : (e₁, e₂) ∈ lowSet.offDiag := Finset.mem_offDiag.mpr
        ⟨hmem_low_of_depth0 e₁ hi₁ hd1, hmem_low_of_inner e₂ hi₂, hne⟩
      have hge := Finset.min'_le D_low _ (Finset.mem_image_of_mem _ hp)
      have hle_low : δ ≤ D_low.min' hD_low / 2 := min_le_left _ _
      exact lt_of_le_of_lt hle_low (lt_of_lt_of_le (half_lt_self hD_low_pos) hge)
    · rw [diskPseudoDist_comm]
      exact inner_vs_pos_depth e₂ e₁ hi₂ hi₁ (Nat.pos_of_ne_zero hd1)
  · by_cases hd2 : (outerBox e₂).depth = 0
    · have hp : (e₁, e₂) ∈ lowSet.offDiag := Finset.mem_offDiag.mpr
        ⟨hmem_low_of_inner e₁ hi₁, hmem_low_of_depth0 e₂ hi₂ hd2, hne⟩
      have hge := Finset.min'_le D_low _ (Finset.mem_image_of_mem _ hp)
      have hle_low : δ ≤ D_low.min' hD_low / 2 := min_le_left _ _
      exact lt_of_le_of_lt hle_low (lt_of_lt_of_le (half_lt_self hD_low_pos) hge)
    · exact inner_vs_pos_depth e₁ e₂ hi₁ hi₂ (Nat.pos_of_ne_zero hd2)
  · have hp : (e₁, e₂) ∈ lowSet.offDiag := Finset.mem_offDiag.mpr
      ⟨hmem_low_of_inner e₁ hi₁, hmem_low_of_inner e₂ hi₂, hne⟩
    have hge := Finset.min'_le D_low _ (Finset.mem_image_of_mem _ hp)
    have hle_low : δ ≤ D_low.min' hD_low / 2 := min_le_left _ _
    exact lt_of_le_of_lt hle_low (lt_of_lt_of_le (half_lt_self hD_low_pos) hge)

end PaperLib.Analysis.InnerFunctionRegularity
