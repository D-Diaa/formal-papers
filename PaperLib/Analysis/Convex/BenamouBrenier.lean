/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition

/-!
# The Benamou–Brenier Quadratic-Over-Linear Perspective

This module formalizes the two-parameter *Benamou–Brenier quadratic-over-linear perspective*
functional `Θ_{θ, θTilde} : ℝ × ℝ → EReal`, defined by `θ * p.2 + θTilde * p.2 ^ 2 / p.1` on
`0 < p.1 ∧ 0 ≤ p.2`, `0` at `(0, 0)`, and `⊤` elsewhere. Whereas subadditivity and epigraphical
convexity hold across the closed half-line `0 ≤ θTilde`, epigraphical closedness and lower
semicontinuity hold if and only if `0 < θTilde`, characterized via an explicit four-polynomial
semi-algebraic representation of the real epigraph.

## Main declarations

* `TauCeti.benamouBrenierPerspective`: the perspective functional `ℝ × ℝ → EReal`, with
  `benamouBrenierPerspective_def` and `@[simp]` branch API.
* `TauCeti.isProper_benamouBrenierPerspective`, `TauCeti.benamouBrenierPerspective_nonneg`,
  `TauCeti.benamouBrenierPerspective_smul`, `TauCeti.benamouBrenierPerspective_mono_params`,
  `TauCeti.benamouBrenierPerspective_antitone_fst`, and
  `TauCeti.benamouBrenierPerspective_monotoneOn_snd`: properness, nonnegativity, positive
  1-homogeneity, and parameter/coordinate monotonicity.
* `TauCeti.benamouBrenierPerspective_add_le`, `TauCeti.benamouBrenierPerspective_add_lt`,
  `TauCeti.convex_epigraph_benamouBrenierPerspective`,
  `TauCeti.not_convex_epigraph_benamouBrenierPerspective_of_neg`, and
  `TauCeti.convex_epigraph_benamouBrenierPerspective_iff`: subadditivity, strict subadditivity
  for non-collinear positive pairs, and sharp `0 ≤ θTilde` epigraphical convexity.
* `TauCeti.mem_epigraph_benamouBrenierPerspective_iff`,
  `TauCeti.isClosed_epigraph_benamouBrenierPerspective`,
  `TauCeti.lowerSemicontinuous_benamouBrenierPerspective`,
  `TauCeti.not_lowerSemicontinuous_benamouBrenierPerspective_of_nonpos`,
  `TauCeti.not_lowerSemicontinuous_benamouBrenierPerspective_zero`, and
  `TauCeti.lowerSemicontinuous_benamouBrenierPerspective_iff`: polynomial epigraph description,
  closedness, and sharp `0 < θTilde` lower semicontinuity.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

/-! ### Definition and branch evaluation API -/

section DefAndEval

/-- The two-parameter *Benamou–Brenier quadratic-over-linear perspective* on `ℝ × ℝ`, given by
`θ * p.2 + θTilde * p.2 ^ 2 / p.1` on `0 < p.1 ∧ 0 ≤ p.2`, `0` at `(0, 0)`, and `⊤` elsewhere. -/
def benamouBrenierPerspective (θ θTilde : ℝ) (p : ℝ × ℝ) : EReal :=
  if 0 < p.1 ∧ 0 ≤ p.2 then ((θ * p.2 + θTilde * p.2 ^ 2 / p.1 : ℝ) : EReal)
  else if p.1 = 0 ∧ p.2 = 0 then (0 : EReal)
  else ⊤

/-- Defining `if`-expression formula for `benamouBrenierPerspective`. -/
theorem benamouBrenierPerspective_def (θ θTilde : ℝ) (p : ℝ × ℝ) :
    benamouBrenierPerspective θ θTilde p =
      if 0 < p.1 ∧ 0 ≤ p.2 then ((θ * p.2 + θTilde * p.2 ^ 2 / p.1 : ℝ) : EReal)
      else if p.1 = 0 ∧ p.2 = 0 then (0 : EReal)
      else ⊤ := (rfl)

/-- On the open-closed quadrant `0 < p.1 ∧ 0 ≤ p.2`, `benamouBrenierPerspective` evaluates to
`(θ * p.2 + θTilde * p.2 ^ 2 / p.1 : ℝ)`. -/
@[simp, grind =]
theorem benamouBrenierPerspective_of_pos_of_nonneg (θ θTilde : ℝ) {p : ℝ × ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) :
    benamouBrenierPerspective θ θTilde p = ((θ * p.2 + θTilde * p.2 ^ 2 / p.1 : ℝ) : EReal) := by
  rw [benamouBrenierPerspective_def, ite_eq_left ⟨hp₁, hp₂⟩]

/-- At the origin `0 : ℝ × ℝ`, `benamouBrenierPerspective` vanishes. -/
@[simp, grind =]
theorem benamouBrenierPerspective_zero (θ θTilde : ℝ) :
    benamouBrenierPerspective θ θTilde 0 = 0 := by
  rw [benamouBrenierPerspective_def, ite_eq_right (fun h ↦ lt_irrefl (0 : ℝ) h.1),
    ite_eq_left ⟨rfl, rfl⟩]

/-- At `(0, 0) : ℝ × ℝ`, `benamouBrenierPerspective` vanishes. -/
theorem benamouBrenierPerspective_zero_zero (θ θTilde : ℝ) :
    benamouBrenierPerspective θ θTilde (0, 0) = 0 :=
  benamouBrenierPerspective_zero θ θTilde

/-- For negative first coordinate `p.1 < 0`, `benamouBrenierPerspective` evaluates to `⊤`. -/
@[simp, grind =]
theorem benamouBrenierPerspective_of_neg_fst (θ θTilde : ℝ) {p : ℝ × ℝ} (hp₁ : p.1 < 0) :
    benamouBrenierPerspective θ θTilde p = ⊤ := by
  rw [benamouBrenierPerspective_def, ite_eq_right (fun h ↦ not_lt.2 h.1.le hp₁),
    ite_eq_right (fun h ↦ hp₁.ne h.1)]

/-- For negative second coordinate `p.2 < 0`, `benamouBrenierPerspective` evaluates to `⊤`. -/
@[simp, grind =]
theorem benamouBrenierPerspective_of_neg_snd (θ θTilde : ℝ) {p : ℝ × ℝ} (hp₂ : p.2 < 0) :
    benamouBrenierPerspective θ θTilde p = ⊤ := by
  rw [benamouBrenierPerspective_def, ite_eq_right (fun h ↦ not_le.2 hp₂ h.2),
    ite_eq_right (fun h ↦ hp₂.ne h.2)]

/-- On the positive boundary ray `p.1 = 0 ∧ 0 < p.2`, `benamouBrenierPerspective` evaluates to
`⊤`. -/
@[simp, grind =]
theorem benamouBrenierPerspective_of_zero_pos (θ θTilde : ℝ) {p : ℝ × ℝ}
    (hp₁ : p.1 = 0) (hp₂ : 0 < p.2) :
    benamouBrenierPerspective θ θTilde p = ⊤ := by
  rw [benamouBrenierPerspective_def, ite_eq_right (fun h ↦ h.1.ne' hp₁),
    ite_eq_right (fun h ↦ hp₂.ne' h.2)]

/-- `benamouBrenierPerspective` never takes the value `⊥`. -/
@[simp]
theorem benamouBrenierPerspective_ne_bot (θ θTilde : ℝ) (p : ℝ × ℝ) :
    benamouBrenierPerspective θ θTilde p ≠ ⊥ := by
  rw [benamouBrenierPerspective_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact EReal.zero_ne_bot
  · exact top_ne_bot

/-- `benamouBrenierPerspective` is finite (not `⊤`) iff `(0 < p.1 ∧ 0 ≤ p.2) ∨ p = 0`. -/
@[simp]
theorem benamouBrenierPerspective_ne_top_iff (θ θTilde : ℝ) (p : ℝ × ℝ) :
    benamouBrenierPerspective θ θTilde p ≠ ⊤ ↔ (0 < p.1 ∧ 0 ≤ p.2) ∨ (p.1 = 0 ∧ p.2 = 0) := by
  rw [benamouBrenierPerspective_def]
  split_ifs with h₁ h₂
  · exact iff_of_true (EReal.coe_ne_top _) (.inl h₁)
  · exact iff_of_true EReal.zero_ne_top (.inr h₂)
  · simp [h₁, h₂]

/-- `benamouBrenierPerspective θ θTilde p = ⊤` iff `p.1 < 0`, `p.2 < 0`, or
`p.1 = 0 ∧ 0 < p.2`. -/
theorem benamouBrenierPerspective_eq_top_iff (θ θTilde : ℝ) (p : ℝ × ℝ) :
    benamouBrenierPerspective θ θTilde p = ⊤ ↔ p.1 < 0 ∨ p.2 < 0 ∨ (p.1 = 0 ∧ 0 < p.2) := by
  rw [← not_iff_not, ← ne_eq, benamouBrenierPerspective_ne_top_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (h | h | ⟨h₀, hpos⟩) <;> linarith
  · intro h
    push Not at h
    rcases eq_or_lt_of_le h.1 with h₁ | h₁
    · exact .inr ⟨h₁.symm, le_antisymm (h.2.2 h₁.symm) h.2.1⟩
    · exact .inl ⟨h₁, h.2.1⟩

/-- Real-valued formula for `benamouBrenierPerspective` on `0 < p.1 ∧ 0 ≤ p.2`. -/
theorem benamouBrenierPerspective_toReal_of_pos_of_nonneg (θ θTilde : ℝ) {p : ℝ × ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) :
    (benamouBrenierPerspective θ θTilde p).toReal = θ * p.2 + θTilde * p.2 ^ 2 / p.1 := by
  rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hp₁ hp₂, EReal.toReal_coe]

/-- Along the horizontal nonnegative ray `(x, 0)` with `0 ≤ x`, `benamouBrenierPerspective`
vanishes. -/
@[simp, grind =]
theorem benamouBrenierPerspective_mk_zero (θ θTilde : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    benamouBrenierPerspective θ θTilde (x, 0) = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact benamouBrenierPerspective_zero_zero θ θTilde
  · rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (x, 0)) hx_pos le_rfl]
    simp

/-- At unit mass `p.1 = 1` and `0 ≤ y`, `benamouBrenierPerspective θ θTilde (1, y)` reduces to
`θ * y + θTilde * y ^ 2`. -/
theorem benamouBrenierPerspective_one_fst (θ θTilde : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    benamouBrenierPerspective θ θTilde (1, y) = ((θ * y + θTilde * y ^ 2 : ℝ) : EReal) := by
  rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (1, y)) zero_lt_one hy]
  simp [div_one]

end DefAndEval

/-! ### Properness, nonnegativity, positive homogeneity, and monotonicity -/

section BasicProperties

/-- For every `θ θTilde : ℝ`, `benamouBrenierPerspective θ θTilde` is proper on `ℝ × ℝ`. -/
theorem isProper_benamouBrenierPerspective (θ θTilde : ℝ) :
    IsProper (benamouBrenierPerspective θ θTilde) :=
  isProper_iff.2 ⟨benamouBrenierPerspective_ne_bot θ θTilde,
    0, by rw [benamouBrenierPerspective_zero]; exact EReal.zero_ne_top⟩

/-- Whenever `0 ≤ θ` and `0 ≤ θTilde`, `benamouBrenierPerspective θ θTilde` is everywhere
nonnegative on `ℝ × ℝ`. -/
theorem benamouBrenierPerspective_nonneg {θ θTilde : ℝ} (hθ : 0 ≤ θ) (hθTilde : 0 ≤ θTilde)
    (p : ℝ × ℝ) : 0 ≤ benamouBrenierPerspective θ θTilde p := by
  rw [benamouBrenierPerspective_def]
  split_ifs with h₁
  · exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg hθ h₁.2)
      (div_nonneg (mul_nonneg hθTilde (sq_nonneg p.2)) h₁.1.le))
  · exact le_rfl
  · exact le_top

/-- Positive `1`-homogeneity of `benamouBrenierPerspective`: for `0 < c` and all `p : ℝ × ℝ`,
`benamouBrenierPerspective θ θTilde (c • p) = (c : EReal) * benamouBrenierPerspective θ θTilde p`.
-/
theorem benamouBrenierPerspective_smul (θ θTilde : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ × ℝ) :
    benamouBrenierPerspective θ θTilde (c • p) =
      (c : EReal) * benamouBrenierPerspective θ θTilde p := by
  rcases lt_trichotomy p.1 0 with h₁ | h₁ | h₁
  · have hsmul : (c • p).1 < 0 := mul_neg_of_pos_of_neg hc h₁
    rw [benamouBrenierPerspective_of_neg_fst θ θTilde hsmul,
      benamouBrenierPerspective_of_neg_fst θ θTilde h₁, EReal.coe_mul_top_of_pos hc]
  · rcases lt_trichotomy p.2 0 with h₂ | h₂ | h₂
    · have hsmul : (c • p).2 < 0 := mul_neg_of_pos_of_neg hc h₂
      rw [benamouBrenierPerspective_of_neg_snd θ θTilde hsmul,
        benamouBrenierPerspective_of_neg_snd θ θTilde h₂, EReal.coe_mul_top_of_pos hc]
    · have hp0 : p = 0 := Prod.ext h₁ h₂
      rw [hp0, smul_zero, benamouBrenierPerspective_zero, mul_zero]
    · have hsmul₁ : (c • p).1 = 0 := by simp [h₁]
      have hsmul₂ : 0 < (c • p).2 := mul_pos hc h₂
      rw [benamouBrenierPerspective_of_zero_pos θ θTilde hsmul₁ hsmul₂,
        benamouBrenierPerspective_of_zero_pos θ θTilde h₁ h₂, EReal.coe_mul_top_of_pos hc]
  · rcases le_or_gt 0 p.2 with h₂ | h₂
    · have hsmul₁ : 0 < (c • p).1 := mul_pos hc h₁
      have hsmul₂ : 0 ≤ (c • p).2 := mul_nonneg hc.le h₂
      rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hsmul₁ hsmul₂,
        benamouBrenierPerspective_of_pos_of_nonneg θ θTilde h₁ h₂, ← EReal.coe_mul]
      congr 1
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hc.ne', h₁.ne']
    · have hsmul : (c • p).2 < 0 := mul_neg_of_pos_of_neg hc h₂
      rw [benamouBrenierPerspective_of_neg_snd θ θTilde hsmul,
        benamouBrenierPerspective_of_neg_snd θ θTilde h₂, EReal.coe_mul_top_of_pos hc]

/-- Pointwise monotonicity of `benamouBrenierPerspective` in both parameters `(θ, θTilde)`. -/
theorem benamouBrenierPerspective_mono_params {θ₁ θ₂ θTilde₁ θTilde₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (hθTilde : θTilde₁ ≤ θTilde₂) (p : ℝ × ℝ) :
    benamouBrenierPerspective θ₁ θTilde₁ p ≤ benamouBrenierPerspective θ₂ θTilde₂ p := by
  rw [benamouBrenierPerspective_def, benamouBrenierPerspective_def]
  split_ifs with h₁
  · rw [EReal.coe_le_coe_iff]
    exact add_le_add (mul_le_mul_of_nonneg_right hθ h₁.2)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθTilde (sq_nonneg p.2)) h₁.1.le)
  · exact le_rfl
  · exact le_rfl

/-- For `0 ≤ θTilde` and fixed `y : ℝ`, `x ↦ benamouBrenierPerspective θ θTilde (x, y)` is
antitone on `ℝ`. -/
theorem benamouBrenierPerspective_antitone_fst {θ θTilde : ℝ} (hθTilde : 0 ≤ θTilde) (y : ℝ) :
    Antitone (fun x : ℝ ↦ benamouBrenierPerspective θ θTilde (x, y)) := by
  intro x₁ x₂ hx
  dsimp only
  rcases lt_trichotomy x₁ 0 with hx₁ | rfl | hx₁
  · rw [benamouBrenierPerspective_of_neg_fst θ θTilde (p := (x₁, y)) hx₁]; exact le_top
  · rcases eq_or_ne y 0 with rfl | hy
    · rw [benamouBrenierPerspective_zero_zero, benamouBrenierPerspective_mk_zero θ θTilde hx]
    · rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
      · rw [benamouBrenierPerspective_of_neg_snd θ θTilde (p := (0, y)) hy_neg]; exact le_top
      · rw [benamouBrenierPerspective_of_zero_pos θ θTilde (p := (0, y)) rfl hy_pos]; exact le_top
  · have hx₂ : 0 < x₂ := hx₁.trans_le hx
    rcases lt_or_ge y 0 with hy | hy
    · rw [benamouBrenierPerspective_of_neg_snd θ θTilde (p := (x₂, y)) hy,
        benamouBrenierPerspective_of_neg_snd θ θTilde (p := (x₁, y)) hy]
    · rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (x₂, y)) hx₂ hy,
        benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (x₁, y)) hx₁ hy,
        EReal.coe_le_coe_iff]
      gcongr

/-- For `0 ≤ θ`, `0 ≤ θTilde`, and fixed `x : ℝ`, `y ↦ benamouBrenierPerspective θ θTilde (x, y)`
is monotone on `Set.Ici 0`. -/
theorem benamouBrenierPerspective_monotoneOn_snd {θ θTilde : ℝ} (hθ : 0 ≤ θ)
    (hθTilde : 0 ≤ θTilde) (x : ℝ) :
    MonotoneOn (fun y : ℝ ↦ benamouBrenierPerspective θ θTilde (x, y)) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  dsimp only
  have hy₁' : 0 ≤ y₁ := hy₁
  have hy₂' : 0 ≤ y₂ := hy₂
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [benamouBrenierPerspective_of_neg_fst θ θTilde (p := (x, y₁)) hx,
      benamouBrenierPerspective_of_neg_fst θ θTilde (p := (x, y₂)) hx]
  · rcases eq_or_lt_of_le hy₁' with rfl | hy₁_pos
    · rw [benamouBrenierPerspective_zero_zero]
      exact benamouBrenierPerspective_nonneg hθ hθTilde (0, y₂)
    · rw [benamouBrenierPerspective_of_zero_pos θ θTilde (p := (0, y₁)) rfl hy₁_pos,
        benamouBrenierPerspective_of_zero_pos θ θTilde (p := (0, y₂)) rfl (hy₁_pos.trans_le hy)]
  · rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (x, y₁)) hx hy₁',
      benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (x, y₂)) hx hy₂',
      EReal.coe_le_coe_iff]
    have hsq : y₁ ^ 2 ≤ y₂ ^ 2 := by nlinarith
    gcongr

end BasicProperties

/-! ### Subadditivity and sharp epigraphical convexity -/

section SubadditivityAndConvexity

/-- **Subadditivity of the Benamou–Brenier perspective.** Whenever `0 ≤ θTilde`,
`benamouBrenierPerspective θ θTilde (p + q) ≤
  benamouBrenierPerspective θ θTilde p + benamouBrenierPerspective θ θTilde q`
for all `p q : ℝ × ℝ`. -/
theorem benamouBrenierPerspective_add_le (θ : ℝ) {θTilde : ℝ} (hθTilde : 0 ≤ θTilde)
    (p q : ℝ × ℝ) :
    benamouBrenierPerspective θ θTilde (p + q) ≤
      benamouBrenierPerspective θ θTilde p + benamouBrenierPerspective θ θTilde q := by
  by_cases hp_top : benamouBrenierPerspective θ θTilde p = ⊤
  · rw [hp_top, EReal.top_add_of_ne_bot (benamouBrenierPerspective_ne_bot θ θTilde q)]
    exact le_top
  by_cases hq_top : benamouBrenierPerspective θ θTilde q = ⊤
  · rw [hq_top, EReal.add_top_of_ne_bot (benamouBrenierPerspective_ne_bot θ θTilde p)]
    exact le_top
  rcases (benamouBrenierPerspective_ne_top_iff θ θTilde p).1 hp_top with
      ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
  · rcases (benamouBrenierPerspective_ne_top_iff θ θTilde q).1 hq_top with
        ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩
    · have hpq₁ : 0 < (p + q).1 := add_pos hp₁ hq₁
      have hpq₂ : 0 ≤ (p + q).2 := add_nonneg hp₂ hq₂
      rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hpq₁ hpq₂,
        benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hp₁ hp₂,
        benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hq₁ hq₂,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hquad : θTilde * (p.2 + q.2) ^ 2 / (p.1 + q.1) ≤
          θTilde * p.2 ^ 2 / p.1 + θTilde * q.2 ^ 2 / q.1 := by
        rw [← sub_nonneg]
        have hsub : θTilde * p.2 ^ 2 / p.1 + θTilde * q.2 ^ 2 / q.1 -
            θTilde * (p.2 + q.2) ^ 2 / (p.1 + q.1) =
            θTilde * ((p.2 * q.1 - q.2 * p.1) ^ 2 / (p.1 * q.1 * (p.1 + q.1))) := by
          field_simp [hp₁.ne', hq₁.ne', hpq₁.ne']
          ring
        rw [hsub]
        exact mul_nonneg hθTilde (by positivity)
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
    · have hq0 : q = 0 := Prod.ext hq₁ hq₂
      rw [hq0, add_zero, benamouBrenierPerspective_zero, add_zero]
  · have hp0 : p = 0 := Prod.ext hp₁ hp₂
    rw [hp0, zero_add, benamouBrenierPerspective_zero, zero_add]

/-- **Strict subadditivity for non-collinear positive pairs.** Whenever `0 < θTilde`,
`0 < p.1`, `0 ≤ p.2`, `0 < q.1`, `0 ≤ q.2`, and `p.2 * q.1 ≠ q.2 * p.1`, subadditivity is
strict. -/
theorem benamouBrenierPerspective_add_lt (θ : ℝ) {θTilde : ℝ} (hθTilde : 0 < θTilde)
    {p q : ℝ × ℝ} (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) (hq₁ : 0 < q.1) (hq₂ : 0 ≤ q.2)
    (hnc : p.2 * q.1 ≠ q.2 * p.1) :
    benamouBrenierPerspective θ θTilde (p + q) <
      benamouBrenierPerspective θ θTilde p + benamouBrenierPerspective θ θTilde q := by
  have hpq₁ : 0 < (p + q).1 := add_pos hp₁ hq₁
  have hpq₂ : 0 ≤ (p + q).2 := add_nonneg hp₂ hq₂
  rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hpq₁ hpq₂,
    benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hp₁ hp₂,
    benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hq₁ hq₂,
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hquad : θTilde * (p.2 + q.2) ^ 2 / (p.1 + q.1) <
      θTilde * p.2 ^ 2 / p.1 + θTilde * q.2 ^ 2 / q.1 := by
    rw [← sub_pos]
    have hsub : θTilde * p.2 ^ 2 / p.1 + θTilde * q.2 ^ 2 / q.1 -
        θTilde * (p.2 + q.2) ^ 2 / (p.1 + q.1) =
        θTilde * ((p.2 * q.1 - q.2 * p.1) ^ 2 / (p.1 * q.1 * (p.1 + q.1))) := by
      field_simp [hp₁.ne', hq₁.ne', hpq₁.ne']
      ring
    rw [hsub]
    have hsq_pos : 0 < (p.2 * q.1 - q.2 * p.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hnc)
    exact mul_pos hθTilde (div_pos hsq_pos (mul_pos (mul_pos hp₁ hq₁) (add_pos hp₁ hq₁)))
  simp only [Prod.fst_add, Prod.snd_add]
  linarith

/-- **Epigraph convexity for `0 ≤ θTilde`.** Whenever `0 ≤ θTilde`, the real epigraph
`{q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2}` is convex in
`(ℝ × ℝ) × ℝ`. -/
theorem convex_epigraph_benamouBrenierPerspective (θ : ℝ) {θTilde : ℝ} (hθTilde : 0 ≤ θTilde) :
    Convex ℝ {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hq₁ hq₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    simpa [hab] using hq₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab
    simpa [hab] using hq₁
  calc
    benamouBrenierPerspective θ θTilde (a • q₁ + b • q₂).1
        = benamouBrenierPerspective θ θTilde (a • q₁.1 + b • q₂.1) := rfl
    _ ≤ benamouBrenierPerspective θ θTilde (a • q₁.1) +
          benamouBrenierPerspective θ θTilde (b • q₂.1) :=
        benamouBrenierPerspective_add_le θ hθTilde _ _
    _ = (a : EReal) * benamouBrenierPerspective θ θTilde q₁.1 +
          (b : EReal) * benamouBrenierPerspective θ θTilde q₂.1 := by
        rw [benamouBrenierPerspective_smul θ θTilde ha_pos,
          benamouBrenierPerspective_smul θ θTilde hb_pos]
    _ ≤ (a : EReal) * (q₁.2 : EReal) + (b : EReal) * (q₂.2 : EReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁ (EReal.coe_nonneg.2 ha))
          (mul_le_mul_of_nonneg_left hq₂ (EReal.coe_nonneg.2 hb))
    _ = ((a • q₁ + b • q₂).2 : EReal) := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- **Sharp failure of epigraph convexity for `θTilde < 0`.** When `θTilde < 0`, the real
epigraph `{q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2}` is not convex. -/
theorem not_convex_epigraph_benamouBrenierPerspective_of_neg (θ : ℝ) {θTilde : ℝ}
    (hθTilde : θTilde < 0) :
    ¬ Convex ℝ {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
  intro hconv
  let u₁ : (ℝ × ℝ) × ℝ := ((1, 1), θ + θTilde)
  let u₂ : (ℝ × ℝ) × ℝ := ((3, 1), θ + θTilde / 3)
  have hu₁ : u₁ ∈ {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
    simp only [mem_ofPred_eq, u₁]
    rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (1, 1)) zero_lt_one zero_le_one]
    norm_num
  have hu₂ : u₂ ∈ {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
    simp only [mem_ofPred_eq, u₂]
    rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (3, 1)) (by norm_num) zero_le_one]
    norm_num
  have hmid := hconv hu₁ hu₂ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
  have hmid_fst : ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂).1 = (2, 1) := by
    ext <;> simp [u₁, u₂] <;> norm_num
  have hmid_snd : ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂).2 = θ + 2 / 3 * θTilde := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, u₁, u₂]
    ring
  simp only [mem_ofPred_eq, hmid_fst, hmid_snd] at hmid
  rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (2, 1)) (by norm_num) zero_le_one,
    EReal.coe_le_coe_iff] at hmid
  linarith

/-- **Sharp convexity equivalence.** The real epigraph of `benamouBrenierPerspective θ θTilde`
is convex in `(ℝ × ℝ) × ℝ` if and only if `0 ≤ θTilde`. -/
theorem convex_epigraph_benamouBrenierPerspective_iff (θ θTilde : ℝ) :
    Convex ℝ {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} ↔ 0 ≤ θTilde := by
  refine ⟨fun hconv ↦ not_lt.1 fun hneg ↦ ?_, convex_epigraph_benamouBrenierPerspective θ⟩
  exact not_convex_epigraph_benamouBrenierPerspective_of_neg θ hneg hconv

end SubadditivityAndConvexity

/-! ### Polynomial epigraph characterization, closedness, and lower semicontinuity -/

section EpigraphAndLSC

/-- **Polynomial epigraph characterization for `0 < θTilde`.** A point `(p, t) : (ℝ × ℝ) × ℝ`
lies in the real epigraph of `benamouBrenierPerspective θ θTilde` iff
`0 ≤ p.1 ∧ 0 ≤ p.2 ∧ θ * p.2 ≤ t ∧ θTilde * p.2 ^ 2 ≤ p.1 * (t - θ * p.2)`. -/
theorem mem_epigraph_benamouBrenierPerspective_iff (θ : ℝ) {θTilde : ℝ} (hθTilde : 0 < θTilde)
    {p : ℝ × ℝ} {t : ℝ} :
    (p, t) ∈ {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ θ * p.2 ≤ t ∧ θTilde * p.2 ^ 2 ≤ p.1 * (t - θ * p.2) := by
  simp only [mem_ofPred_eq]
  constructor
  · intro hle
    have hp_ne_top : benamouBrenierPerspective θ θTilde p ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top t) hle
    rcases (benamouBrenierPerspective_ne_top_iff θ θTilde p).1 hp_ne_top with
        ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
    · rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hp₁ hp₂, EReal.coe_le_coe_iff] at hle
      have hquad_nn : 0 ≤ θTilde * p.2 ^ 2 / p.1 := by positivity
      have hθp : θ * p.2 ≤ t := by linarith
      have hdiv : θTilde * p.2 ^ 2 / p.1 ≤ t - θ * p.2 := by linarith
      exact ⟨hp₁.le, hp₂, hθp, ((div_le_iff₀ hp₁).1 hdiv).trans_eq (mul_comm _ _)⟩
    · rw [show p = 0 from Prod.ext hp₁ hp₂, benamouBrenierPerspective_zero,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
      simp [hp₁, hp₂, hle]
  · rintro ⟨hp₁, hp₂, hθt, hpoly⟩
    rcases eq_or_lt_of_le hp₁ with hp₁_zero | hp₁_pos
    · have hp₂_zero : p.2 = 0 := by
        have h1 : θTilde * p.2 ^ 2 ≤ 0 := by simpa [← hp₁_zero] using hpoly
        exact sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 hθTilde) (sq_nonneg p.2))
      rw [show p = 0 from Prod.ext hp₁_zero.symm hp₂_zero, benamouBrenierPerspective_zero,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      simpa [hp₂_zero] using hθt
    · rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde hp₁_pos hp₂, EReal.coe_le_coe_iff]
      have hdiv : θTilde * p.2 ^ 2 / p.1 ≤ t - θ * p.2 :=
        (div_le_iff₀ hp₁_pos).2 (hpoly.trans_eq (mul_comm _ _))
      linarith

/-- **Closedness of the real epigraph for `0 < θTilde`.** -/
theorem isClosed_epigraph_benamouBrenierPerspective (θ : ℝ) {θTilde : ℝ} (hθTilde : 0 < θTilde) :
    IsClosed {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
  have heq : {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} =
      {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1} ∩ {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.2} ∩
        {q : (ℝ × ℝ) × ℝ | θ * q.1.2 ≤ q.2} ∩
        {q : (ℝ × ℝ) × ℝ | θTilde * q.1.2 ^ 2 ≤ q.1.1 * (q.2 - θ * q.1.2)} := by
    ext ⟨p, t⟩
    simp only [mem_inter_iff, mem_ofPred_eq]
    simpa [and_assoc] using mem_epigraph_benamouBrenierPerspective_iff θ hθTilde (p := p) (t := t)
  rw [heq]
  exact (((isClosed_le continuous_const (continuous_fst.comp continuous_fst)).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_fst))).inter
    (isClosed_le (continuous_const.mul (continuous_snd.comp continuous_fst))
      continuous_snd)).inter
    (isClosed_le (continuous_const.mul ((continuous_snd.comp continuous_fst).pow 2))
      ((continuous_fst.comp continuous_fst).mul
        (continuous_snd.sub (continuous_const.mul (continuous_snd.comp continuous_fst)))))

/-- **Lower semicontinuity of `benamouBrenierPerspective` for `0 < θTilde`.** -/
theorem lowerSemicontinuous_benamouBrenierPerspective (θ : ℝ) {θTilde : ℝ}
    (hθTilde : 0 < θTilde) : LowerSemicontinuous (benamouBrenierPerspective θ θTilde) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | top =>
    have huniv : benamouBrenierPerspective θ θTilde ⁻¹' Iic ⊤ = univ := by ext p; simp
    rw [huniv]; exact isClosed_univ
  | bot =>
    have hemp : benamouBrenierPerspective θ θTilde ⁻¹' Iic ⊥ = ∅ := by
      ext p; simp [benamouBrenierPerspective_ne_bot]
    rw [hemp]; exact isClosed_empty
  | coe r =>
    have hpre : benamouBrenierPerspective θ θTilde ⁻¹' Iic (r : EReal) =
        (fun p : ℝ × ℝ ↦ (p, r)) ⁻¹'
          {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
      ext p; simp
    rw [hpre]
    exact (isClosed_epigraph_benamouBrenierPerspective θ hθTilde).preimage
      (continuous_id.prodMk continuous_const)

private lemma not_isClosed_sublevel_of_nonpos (θ : ℝ) {θTilde : ℝ} (hθTilde : θTilde ≤ 0) :
    ¬ IsClosed (benamouBrenierPerspective θ θTilde ⁻¹' Iic (θ : EReal)) := by
  intro hclosed
  let seq : ℕ → ℝ × ℝ := fun n ↦ (((n : ℝ) + 1)⁻¹, 1)
  have hmem : ∀ n : ℕ, seq n ∈ benamouBrenierPerspective θ θTilde ⁻¹' Iic (θ : EReal) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [mem_preimage, mem_Iic, seq]
    rw [benamouBrenierPerspective_of_pos_of_nonneg θ θTilde (p := (((n : ℝ) + 1)⁻¹, 1))
        hn_pos zero_le_one, EReal.coe_le_coe_iff]
    have hneg : θTilde * 1 ^ 2 / ((n : ℝ) + 1)⁻¹ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθTilde (by norm_num))
        hn_pos.le
    linarith
  have hlim : Tendsto seq atTop (𝓝 ((0 : ℝ), (1 : ℝ))) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).prodMk_nhds
      tendsto_const_nhds
  have h01 := hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  simp only [mem_preimage, mem_Iic] at h01
  rw [benamouBrenierPerspective_of_zero_pos θ θTilde (p := (0, 1)) rfl zero_lt_one,
    top_le_iff] at h01
  exact EReal.coe_ne_top θ h01

/-- **Failure of epigraph closedness for `θTilde ≤ 0`.** -/
theorem not_isClosed_epigraph_benamouBrenierPerspective_of_nonpos (θ : ℝ) {θTilde : ℝ}
    (hθTilde : θTilde ≤ 0) :
    ¬ IsClosed {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
  intro hclosed
  apply not_isClosed_sublevel_of_nonpos θ hθTilde
  have hpre : benamouBrenierPerspective θ θTilde ⁻¹' Iic (θ : EReal) =
      (fun p : ℝ × ℝ ↦ (p, θ)) ⁻¹'
        {q : (ℝ × ℝ) × ℝ | benamouBrenierPerspective θ θTilde q.1 ≤ q.2} := by
    ext p; simp
  rw [hpre]
  exact hclosed.preimage (continuous_id.prodMk continuous_const)

/-- **Failure of lower semicontinuity for `θTilde ≤ 0`.** -/
theorem not_lowerSemicontinuous_benamouBrenierPerspective_of_nonpos (θ : ℝ) {θTilde : ℝ}
    (hθTilde : θTilde ≤ 0) : ¬ LowerSemicontinuous (benamouBrenierPerspective θ θTilde) :=
  fun hlsc ↦ not_isClosed_sublevel_of_nonpos θ hθTilde (hlsc.isClosed_preimage (θ : EReal))

/-- **Failure of lower semicontinuity at `θTilde = 0`.** For every `θ : ℝ`,
`benamouBrenierPerspective θ 0` is not lower semicontinuous. -/
theorem not_lowerSemicontinuous_benamouBrenierPerspective_zero (θ : ℝ) :
    ¬ LowerSemicontinuous (benamouBrenierPerspective θ 0) :=
  not_lowerSemicontinuous_benamouBrenierPerspective_of_nonpos θ le_rfl

/-- **Sharp lower semicontinuity equivalence.** `benamouBrenierPerspective θ θTilde` is lower
semicontinuous on `ℝ × ℝ` if and only if `0 < θTilde`. -/
theorem lowerSemicontinuous_benamouBrenierPerspective_iff (θ θTilde : ℝ) :
    LowerSemicontinuous (benamouBrenierPerspective θ θTilde) ↔ 0 < θTilde :=
  ⟨fun hlsc ↦ not_le.1 fun hle ↦
    not_lowerSemicontinuous_benamouBrenierPerspective_of_nonpos θ hle hlsc,
    lowerSemicontinuous_benamouBrenierPerspective θ⟩

end EpigraphAndLSC

end TauCeti

end

end
