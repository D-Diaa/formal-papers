module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Hilbert-Space Variational Projections onto Half-Spaces and Intersections

Explicit closed-form variational projections and sharp squared-norm lower bounds in real inner
product spaces under one or two linear inequality (or equality) constraints:

1. **Single half-space**: `RealInnerProductSpace.variational_proj_one_constraint` constructs the
   orthogonal projection `fStar = (min c 0 / ‖v‖ ^ 2) • v` onto `{f : E | ⟪v, f⟫ ≤ c}`, yielding
   the sharp norm-squared bounds `sq_norm_ge_of_inner_le`, `sq_norm_ge_of_le_inner`, and
   `sq_norm_sub_ge_of_inner_le`.
2. **Intersection of two half-spaces**: `RealInnerProductSpace.variational_proj_two_constraints`
   constructs the exact minimizer inside `Submodule.span ℝ {u, v}` for
   `{f : E | ⟪u, f⟫ ≤ a ∧ ⟪v, f⟫ ≤ b}` when `u, v` are linearly independent
   (`0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`), together with the two-constraint lower bounds
   `sq_norm_ge_of_two_inner_eq` and `sq_norm_ge_of_two_inner_le`.

## Main declarations

* `RealInnerProductSpace.sq_norm_ge_of_inner_le`, `RealInnerProductSpace.sq_norm_ge_of_le_inner`,
  `RealInnerProductSpace.sq_norm_sub_ge_of_inner_le`.
* `RealInnerProductSpace.variational_proj_one_constraint`.
* `RealInnerProductSpace.sq_norm_ge_of_two_inner_eq`,
  `RealInnerProductSpace.sq_norm_ge_of_two_inner_le`,
  `RealInnerProductSpace.variational_proj_two_constraints`.
-/

public section

open scoped RealInnerProductSpace

namespace RealInnerProductSpace

section VariationalHalfSpaceProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_eq_add_sub (x y : E) :
    ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫ + ‖x - y‖ ^ 2 := by
  conv_lhs => rw [show x = y + (x - y) by abel]
  rw [norm_add_sq_real]

/-- **Single-constraint half-space squared-norm lower bound**: if `⟪v, f⟫ ≤ c` with `c ≤ 0`,
then `c ^ 2 / ‖v‖ ^ 2 ≤ ‖f‖ ^ 2`. -/
theorem sq_norm_ge_of_inner_le {v f : E} {c : ℝ} (hinner : ⟪v, f⟫ ≤ c) (hc : c ≤ 0) :
    c ^ 2 / ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
    calc c ^ 2 = (-c) ^ 2 := by ring
      _ ≤ |⟪v, f⟫| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg ⟪v, f⟫]) ((neg_le_neg hinner).trans (neg_le_abs _))
      _ ≤ (‖v‖ * ‖f‖) ^ 2 := sq_le_sq'
          (by linarith [mul_nonneg (norm_nonneg v) (norm_nonneg f), abs_nonneg ⟪v, f⟫])
          (abs_real_inner_le_norm v f)
      _ = ‖f‖ ^ 2 * ‖v‖ ^ 2 := by ring

/-- Dual single-constraint half-space squared-norm lower bound: if `c ≤ ⟪v, f⟫` with `0 ≤ c`,
then `c ^ 2 / ‖v‖ ^ 2 ≤ ‖f‖ ^ 2`. -/
theorem sq_norm_ge_of_le_inner {v f : E} {c : ℝ} (hinner : c ≤ ⟪v, f⟫) (hc : 0 ≤ c) :
    c ^ 2 / ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  simpa using sq_norm_ge_of_inner_le (v := -v) (f := f) (c := -c)
    (by rw [inner_neg_left]; linarith) (by linarith)

/-- Shifted single-constraint half-space squared-norm lower bound: if `⟪v, f⟫ ≤ c ≤ ⟪v, g⟫`,
then `(c - ⟪v, g⟫) ^ 2 / ‖v‖ ^ 2 ≤ ‖f - g‖ ^ 2`. -/
theorem sq_norm_sub_ge_of_inner_le {v f g : E} {c : ℝ} (hinner : ⟪v, f⟫ ≤ c)
    (hc : c ≤ ⟪v, g⟫) : (c - ⟪v, g⟫) ^ 2 / ‖v‖ ^ 2 ≤ ‖f - g‖ ^ 2 :=
  sq_norm_ge_of_inner_le (v := v) (f := f - g) (c := c - ⟪v, g⟫)
    (by rw [inner_sub_right]; linarith) (by linarith)

/-- **Single-constraint variational projection onto `{f : E | ⟪v, f⟫ ≤ c}`**: for `v ≠ 0`,
`fStar = (min c 0 / ‖v‖ ^ 2) • v` achieves the minimum squared norm `min c 0 ^ 2 / ‖v‖ ^ 2` and
satisfies the Pythagorean variational inequality `‖fStar‖ ^ 2 + ‖f - fStar‖ ^ 2 ≤ ‖f‖ ^ 2` for
every `f` with `⟪v, f⟫ ≤ c`. -/
theorem variational_proj_one_constraint {v : E} (hv : v ≠ 0) (c : ℝ) :
    let fStar : E := (min c 0 / ‖v‖ ^ 2) • v
    ⟪v, fStar⟫ ≤ c ∧ ‖fStar‖ ^ 2 = min c 0 ^ 2 / ‖v‖ ^ 2 ∧
      ∀ f : E, ⟪v, f⟫ ≤ c → ‖fStar‖ ^ 2 + ‖f - fStar‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  intro fStar
  have hv2 : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  have hinner_star : ⟪v, fStar⟫ = min c 0 := by
    simp only [fStar, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hv2]
  have hnorm_star : ‖fStar‖ ^ 2 = min c 0 ^ 2 / ‖v‖ ^ 2 := by
    simp only [fStar, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hv2]
  refine ⟨hinner_star ▸ min_le_left c 0, hnorm_star, fun f hf ↦ ?_⟩
  have hcross : 0 ≤ ⟪fStar, f - fStar⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm_star]
    simp only [fStar, inner_smul_left, conj_trivial]
    rw [div_mul_eq_mul_div, ← sub_div,
      (by rcases le_total c 0 with hc | hc <;> simp [hc, sq] : min c 0 ^ 2 = min c 0 * c),
      ← mul_sub]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (min_le_right c 0) (sub_nonpos.mpr hf))
      (sq_nonneg _)
  linarith [norm_sq_eq_add_sub f fStar]

private lemma two_constraint_gram_identities (u v : E) (a b : ℝ)
    (hΔ : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 ≠ 0) :
    let Δ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
    let α := (a * ‖v‖ ^ 2 - b * ⟪u, v⟫) / Δ
    let β := (b * ‖u‖ ^ 2 - a * ⟪u, v⟫) / Δ
    let fStar : E := α • u + β • v
    ⟪u, fStar⟫ = a ∧ ⟪v, fStar⟫ = b ∧
      ‖fStar‖ ^ 2 = (a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖u‖ ^ 2) / Δ ∧
      ‖fStar‖ ^ 2 = α * a + β * b := by
  intro Δ α β fStar
  have hΔ' : ‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, v⟫ ^ 2 ≠ 0 := by rw [mul_comm]; exact hΔ
  have hΔ2' : -(‖v‖ ^ 2 * ⟪u, v⟫ ^ 2 * ‖u‖ ^ 2 * 2) + ‖v‖ ^ 4 * ‖u‖ ^ 4 + ⟪u, v⟫ ^ 4 ≠ 0 := by
    rw [show -(‖v‖ ^ 2 * ⟪u, v⟫ ^ 2 * ‖u‖ ^ 2 * 2) + ‖v‖ ^ 4 * ‖u‖ ^ 4 + ⟪u, v⟫ ^ 4 =
      (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) ^ 2 by ring]; exact pow_ne_zero 2 hΔ
  have h3 : ‖fStar‖ ^ 2 = (a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖u‖ ^ 2) / Δ := by
    simp only [fStar, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_left,
      inner_smul_right, mul_pow, sq_abs, conj_trivial, α, β, Δ]; field_simp [hΔ, hΔ', hΔ2']; ring
  refine ⟨?_, ?_, h3, h3.trans (by dsimp only [α, β, Δ]; field_simp [hΔ]; ring)⟩
  · simp only [fStar, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, α, β, Δ]
    field_simp [hΔ, hΔ']; ring
  · simp only [fStar, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      (real_inner_comm v u).symm, α, β, Δ]; field_simp [hΔ, hΔ']; ring

private lemma two_constraint_active_norm_bound {u v f : E} {a b : ℝ}
    (hu : ⟪u, f⟫ ≤ a) (hv : ⟪v, f⟫ ≤ b)
    (h1 : a * ‖v‖ ^ 2 ≤ b * ⟪u, v⟫) (h2 : b * ‖u‖ ^ 2 ≤ a * ⟪u, v⟫)
    (hdet : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) :
    let Δ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
    let fStar : E := ((a * ‖v‖ ^ 2 - b * ⟪u, v⟫) / Δ) • u + ((b * ‖u‖ ^ 2 - a * ⟪u, v⟫) / Δ) • v
    ‖fStar‖ ^ 2 + ‖f - fStar‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  intro Δ fStar
  have hα : (a * ‖v‖ ^ 2 - b * ⟪u, v⟫) / Δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hdet.le
  have hβ : (b * ‖u‖ ^ 2 - a * ⟪u, v⟫) / Δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) hdet.le
  obtain ⟨_, _, _, hinner_s⟩ := two_constraint_gram_identities u v a b hdet.ne'
  have hcross : 0 ≤ ⟪fStar, f - fStar⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hinner_s]
    simp only [fStar, inner_add_left, inner_smul_left, conj_trivial]
    nlinarith [mul_le_mul_of_nonpos_left hu hα, mul_le_mul_of_nonpos_left hv hβ]
  linarith [norm_sq_eq_add_sub f fStar]

private lemma two_constraint_active_coeff {a b u2 v2 uv : ℝ} (hu2 : 0 ≤ u2) (hv2 : 0 ≤ v2)
    (hdet : uv ^ 2 < u2 * v2) (h1 : ¬ (a ≤ 0 ∧ a * uv ≤ b * u2))
    (h2 : ¬ (b ≤ 0 ∧ b * uv ≤ a * v2)) (hab0 : ¬ (0 ≤ a ∧ 0 ≤ b)) : a * v2 ≤ b * uv := by
  by_contra! hlt; by_cases hb : b ≤ 0
  · exact h2 ⟨hb, hlt.le⟩
  · have hb_pos : 0 < b := lt_of_not_ge hb
    have ha_neg : a < 0 := by by_contra! ha0; exact hab0 ⟨ha0, hb_pos.le⟩
    have hlt_u : b * u2 < a * uv := by by_contra! hle; exact h1 ⟨ha_neg.le, hle⟩
    have hmul := mul_lt_mul' hlt_u.le (neg_lt_neg hlt)
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ha_neg.le hv2))
      (lt_of_le_of_lt (mul_nonneg hb_pos.le hu2) hlt_u)
    have hdet_mul := mul_lt_mul_of_pos_left hdet (mul_pos (neg_pos.mpr ha_neg) hb_pos)
    ring_nf at hmul hdet_mul; linarith

private lemma variational_proj_single_active {u v : E} (hu2 : 0 < ‖u‖ ^ 2) {a b : ℝ}
    (ha : a ≤ 0) (hab : a * ⟪u, v⟫ ≤ b * ‖u‖ ^ 2) :
    let fStar : E := (a / ‖u‖ ^ 2) • u
    ⟪u, fStar⟫ ≤ a ∧ ⟪v, fStar⟫ ≤ b ∧
      ∀ f : E, ⟪u, f⟫ ≤ a → ‖fStar‖ ^ 2 + ‖f - fStar‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  refine ⟨by
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2.ne']; rfl,
    by simp only [inner_smul_right, div_mul_eq_mul_div, div_le_iff₀ hu2]
       rw [real_inner_comm u v]; exact hab,
    fun f hf ↦ by
      obtain ⟨_, _, hopt⟩ :=
        variational_proj_one_constraint (norm_ne_zero_iff.mp (sq_pos_iff.mp hu2)) a
      rw [min_eq_left ha] at hopt; exact hopt f hf⟩

/-- **Two-constraint equality variational projection lower bound**: if `⟪u, f⟫ = a`,
`⟪v, f⟫ = b`, and `0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`, then
`(a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖u‖ ^ 2) / (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)
  ≤ ‖f‖ ^ 2`. -/
theorem sq_norm_ge_of_two_inner_eq {u v f : E} {a b : ℝ}
    (hu : ⟪u, f⟫ = a) (hv : ⟪v, f⟫ = b) (hdet : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) :
    (a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖u‖ ^ 2) /
      (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) ≤ ‖f‖ ^ 2 := by
  set Δ : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
  let fStar : E := ((a * ‖v‖ ^ 2 - b * ⟪u, v⟫) / Δ) • u + ((b * ‖u‖ ^ 2 - a * ⟪u, v⟫) / Δ) • v
  obtain ⟨hu_s, hv_s, _, _⟩ := two_constraint_gram_identities u v a b hdet.ne'
  have horth : ⟪fStar, f - fStar⟫ = 0 := by
    rw [inner_sub_right, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hu, hv, hu_s, hv_s]; ring
  linarith [norm_sq_eq_add_sub f fStar, sq_nonneg ‖f - fStar‖]

/-- **Two-constraint half-space squared-norm lower bound (both constraints active)**: if
`⟪u, f⟫ ≤ a`, `⟪v, f⟫ ≤ b`, `a * ‖v‖ ^ 2 ≤ b * ⟪u, v⟫`, `b * ‖u‖ ^ 2 ≤ a * ⟪u, v⟫`, and
`0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`, then the active Gram projection norm squared bounds
`‖f‖ ^ 2` from below. -/
theorem sq_norm_ge_of_two_inner_le {u v f : E} {a b : ℝ}
    (hu : ⟪u, f⟫ ≤ a) (hv : ⟪v, f⟫ ≤ b)
    (hactive₁ : a * ‖v‖ ^ 2 ≤ b * ⟪u, v⟫) (hactive₂ : b * ‖u‖ ^ 2 ≤ a * ⟪u, v⟫)
    (hdet : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) :
    (a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖u‖ ^ 2) /
      (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) ≤ ‖f‖ ^ 2 := by
  set Δ : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
  let fStar : E := ((a * ‖v‖ ^ 2 - b * ⟪u, v⟫) / Δ) • u + ((b * ‖u‖ ^ 2 - a * ⟪u, v⟫) / Δ) • v
  obtain ⟨_, _, hnorm_s, _⟩ := two_constraint_gram_identities u v a b hdet.ne'
  rw [← hnorm_s]
  linarith [two_constraint_active_norm_bound hu hv hactive₁ hactive₂ hdet, sq_nonneg ‖f - fStar‖]

/-- **Two-constraint variational projection theorem** onto `{f : E | ⟪u, f⟫ ≤ a ∧ ⟪v, f⟫ ≤ b}`
when `0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`. -/
theorem variational_proj_two_constraints {u v : E}
    (hdet : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) (a b : ℝ) :
    ∃ fStar ∈ Submodule.span ℝ ({u, v} : Set E),
      ⟪u, fStar⟫ ≤ a ∧ ⟪v, fStar⟫ ≤ b ∧
        ∀ f : E, ⟪u, f⟫ ≤ a → ⟪v, f⟫ ≤ b →
          ‖fStar‖ ^ 2 + ‖f - fStar‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hu2 : 0 < ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg ⟪u, v⟫]
  have hv2 : 0 < ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ⟪u, v⟫]
  have hu_mem : u ∈ Submodule.span ℝ ({u, v} : Set E) := Submodule.subset_span (Set.mem_insert u _)
  have hv_mem : v ∈ Submodule.span ℝ ({u, v} : Set E) :=
    Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  by_cases hab0 : 0 ≤ a ∧ 0 ≤ b
  · exact ⟨0, Submodule.zero_mem _, by simpa using hab0.1, by simpa using hab0.2,
      fun _ _ _ ↦ by simp⟩
  · by_cases h1 : a ≤ 0 ∧ a * ⟪u, v⟫ ≤ b * ‖u‖ ^ 2
    · obtain ⟨h1a, h1b, h1opt⟩ := variational_proj_single_active hu2 h1.1 h1.2
      exact ⟨_, Submodule.smul_mem _ _ hu_mem, h1a, h1b, fun f hf _ ↦ h1opt f hf⟩
    · by_cases h2 : b ≤ 0 ∧ b * ⟪u, v⟫ ≤ a * ‖v‖ ^ 2
      · obtain ⟨h2b, h2a, h2opt⟩ :=
          variational_proj_single_active hv2 h2.1 (real_inner_comm u v ▸ h2.2)
        exact ⟨_, Submodule.smul_mem _ _ hv_mem, h2a, h2b, fun f _ hf ↦ h2opt f hf⟩
      · have ha_act := two_constraint_active_coeff hu2.le hv2.le (by linarith) h1 h2 hab0
        have hb_act :=
          two_constraint_active_coeff hv2.le hu2.le (by linarith) h2 h1 (fun h ↦ hab0 ⟨h.2, h.1⟩)
        obtain ⟨hu_s, hv_s, _, _⟩ := two_constraint_gram_identities u v a b hdet.ne'
        exact ⟨_, Submodule.add_mem _ (Submodule.smul_mem _ _ hu_mem)
          (Submodule.smul_mem _ _ hv_mem), hu_s.le, hv_s.le,
          fun f hf1 hf2 ↦ two_constraint_active_norm_bound hf1 hf2 ha_act hb_act hdet⟩

end VariationalHalfSpaceProjections

end RealInnerProductSpace
