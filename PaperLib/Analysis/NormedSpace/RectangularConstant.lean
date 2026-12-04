module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Joly's Rectangular Constant and Serb's Rectangular Moduli

Convexity, ray-monotonicity, and unit-sphere segment lemmas for `NormedSpace.IsBirkhoffOrthogonal`,
orthogonal domains with `ProperSpace` compactness and `dim ≥ 2` existence, Joly's rectangular
constant `NormedSpace.rectangularConstant`, Serb's moduli `NormedSpace.starRectangularModulus` and
`NormedSpace.rectangularModulus`, duality, sharp bounds, and inner-product / $\ell^\infty_2$ values.

## Main declarations

* `NormedSpace.convexOn_univ_norm_add_smul`,
  `NormedSpace.IsBirkhoffOrthogonal.norm_add_smul_mono_nonneg`,
  `NormedSpace.norm_combo_eq_one_Icc_of_exists_Ioo`, `NormedSpace.isClosed_birkhoffOrthogonal`,
  `NormedSpace.birkhoffOrthogonalSpherePairs`,
  `NormedSpace.isCompact_birkhoffOrthogonalSpherePairs`,
  `NormedSpace.exists_mem_sphere_isBirkhoffOrthogonal_right`.
* `NormedSpace.rectangularRatio`, `NormedSpace.rectangularConstant`,
  `NormedSpace.starRectangularModulus`, `NormedSpace.rectangularModulus`,
  `NormedSpace.rectangularModulus_eq_max_starRectangularModulus`,
  `NormedSpace.rectangularConstant_le_three`, `NormedSpace.sqrt_two_le_rectangularConstant`,
  `InnerProductSpace.rectangularConstant_eq_sqrt_two`,
  `NormedSpace.rectangularConstant_pi_fin_two`.
-/

public section

open Metric Set

namespace NormedSpace

/-! ### Convexity, ray monotonicity, and unit-sphere segment lemmas -/

section RealSeminormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm along any real line `t ↦ ‖x + t • y‖` is convex on `ℝ`. -/
theorem convexOn_univ_norm_add_smul (x y : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖x + t • y‖) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hcomb : x + (a • s + b • t) • y = a • (x + s • y) + b • (x + t • y) := by
    nth_rw 1 [← one_smul ℝ x, ← hab, add_smul]; simp only [smul_eq_mul]; module
  simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul] using
    (congrArg norm hcomb).trans_le (norm_add_le _ _)

/-- Local minimality `‖x‖ ≤ ‖x + t • y‖` for `|t| < 1` implies `x ⊥_B y`. -/
theorem isBirkhoffOrthogonal_of_norm_le_of_abs_lt_one {x y : E}
    (h : ∀ t : ℝ, |t| < 1 → ‖x‖ ≤ ‖x + t • y‖) :
    IsBirkhoffOrthogonal ℝ x y := by
  rw [isBirkhoffOrthogonal_def]; intro c; rcases lt_or_ge |c| 1 with hc | hc
  · exact h c hc
  · set θ : ℝ := (2 * |c|)⁻¹; have hθ₀ : 0 < θ := by positivity
    have hθ₁ : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hmid := h (θ * c) (by
      rw [abs_mul, abs_of_pos hθ₀,
        show θ * |c| = 1 / 2 by dsimp [θ]; field_simp [(zero_lt_one.trans_le hc).ne']]; norm_num)
    have htri : ‖x + (θ * c) • y‖ ≤ (1 - θ) * ‖x‖ + θ * ‖x + c • y‖ := by
      rw [show x + (θ * c) • y = (1 - θ) • x + θ • (x + c • y) by module]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hθ₁.le), Real.norm_of_nonneg hθ₀.le])
    exact le_of_mul_le_mul_left (by linarith) hθ₀

/-- `‖z‖` is a minimum of `t ↦ ‖z + t • y‖` either on `[0, ∞)` or on `(-∞, 0]`. -/
theorem norm_add_smul_le_of_nonneg_or_nonpos (z y : E) :
    (∀ t : ℝ, 0 ≤ t → ‖z‖ ≤ ‖z + t • y‖) ∨
      (∀ t : ℝ, t ≤ 0 → ‖z‖ ≤ ‖z + t • y‖) := by
  by_contra! h; rcases h with ⟨⟨t₁, ht₁, hlt₁⟩, ⟨t₂, ht₂, hlt₂⟩⟩
  have ht₁p : 0 < t₁ := lt_of_le_of_ne ht₁ (fun h0 ↦ by simp [← h0] at hlt₁)
  have ht₂n : t₂ < 0 := lt_of_le_of_ne ht₂ (fun h0 ↦ by simp [h0] at hlt₂)
  have hden : 0 < t₁ - t₂ := sub_pos.mpr (ht₂n.trans ht₁p)
  set a : ℝ := -t₂ / (t₁ - t₂); set b : ℝ := t₁ / (t₁ - t₂)
  have ha : 0 < a := div_pos (neg_pos.mpr ht₂n) hden; have hb : 0 < b := div_pos ht₁p hden
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
  have hconv :=
    (convexOn_univ_norm_add_smul z y).2 (Set.mem_univ t₁) (Set.mem_univ t₂) ha.le hb.le hab
  rw [show a • t₁ + b • t₂ = 0 by
    simp only [smul_eq_mul]; dsimp [a, b]; field_simp [hden.ne']; ring] at hconv
  simp only [zero_smul, add_zero, smul_eq_mul] at hconv
  linarith [add_lt_add (mul_lt_mul_of_pos_left hlt₁ ha) (mul_lt_mul_of_pos_left hlt₂ hb),
    show a * ‖z‖ + b * ‖z‖ = ‖z‖ by rw [← add_mul, hab, one_mul]]

/-- Along `t ≥ 0`, `t ↦ ‖x + t • y‖` is monotone nondecreasing when `x ⊥_B y`. -/
theorem IsBirkhoffOrthogonal.norm_add_smul_mono_nonneg {x y : E}
    (h : IsBirkhoffOrthogonal ℝ x y) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) : ‖x + t₁ • y‖ ≤ ‖x + t₂ • y‖ := by
  rcases eq_or_lt_of_le (ht₁.trans h12) with h0 | ht₂
  · simp [le_antisymm (h0 ▸ h12) ht₁, ← h0]
  · set θ : ℝ := t₁ / t₂
    have hθ0 : 0 ≤ θ := div_nonneg ht₁ ht₂.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one ht₂).mpr h12)
    have htri : ‖x + t₁ • y‖ ≤ (1 - θ) * ‖x‖ + θ * ‖x + t₂ • y‖ := by
      rw [show x + t₁ • y = (1 - θ) • x + θ • (x + t₂ • y) by
        dsimp [θ]; rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht₂.ne']; abel]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ1, Real.norm_of_nonneg hθ0])
    have hx_le := (isBirkhoffOrthogonal_def.mp h) t₂; nlinarith

/-- Along `t ≤ 0`, `t ↦ ‖x + t • y‖` is antitone when `x ⊥_B y`. -/
theorem IsBirkhoffOrthogonal.norm_add_smul_anti_nonpos {x y : E}
    (h : IsBirkhoffOrthogonal ℝ x y) {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ 0) : ‖x + t₂ • y‖ ≤ ‖x + t₁ • y‖ := by
  simpa [smul_neg, ← neg_smul] using
    (isBirkhoffOrthogonal_neg_right.mpr h).norm_add_smul_mono_nonneg
      (neg_nonneg.mpr ht₂) (neg_le_neg h12)

/-- Quantitative coordinate lower bound `|a| * ‖x‖ ≤ ‖a • x + b • y‖`. -/
theorem IsBirkhoffOrthogonal.abs_mul_norm_le_norm_smul_add_smul {x y : E}
    (h : IsBirkhoffOrthogonal ℝ x y) (a b : ℝ) : |a| * ‖x‖ ≤ ‖a • x + b • y‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [show a • x + b • y = a • (x + (b / a) • y) by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ha], norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((isBirkhoffOrthogonal_def.mp h) (b / a)) (abs_nonneg a)

/-- When `x ∈ S_E` and `x ⊥_B y`, every scalar satisfies `|t| ≤ ‖y + t • x‖`. -/
theorem IsBirkhoffOrthogonal.abs_le_norm_add_smul {x y : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ x y) (t : ℝ) : |t| ≤ ‖y + t • x‖ := by
  simpa [mem_sphere_zero_iff_norm.mp hx, add_comm] using h.abs_mul_norm_le_norm_smul_add_smul t 1

/-- When `x ∈ S_E` and `x ⊥_B y`, every vector `x + c • y` has norm at least `1`. -/
theorem IsBirkhoffOrthogonal.one_le_norm_add_smul {x y : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ x y) (c : ℝ) : 1 ≤ ‖x + c • y‖ :=
  (mem_sphere_zero_iff_norm.mp hx).symm.trans_le ((isBirkhoffOrthogonal_def.mp h) c)

private lemma apply_le_one_of_norm_eq_one {f : StrongDual ℝ E} {x : E}
    (hf : ‖f‖ = 1) (hx : ‖x‖ = 1) : f x ≤ 1 :=
  (le_abs_self (f x)).trans <| by simpa [Real.norm_eq_abs, hf, hx] using f.le_opNorm x

private lemma dualitySet_combo_mem_endpoints {x₁ x₂ : E} {t : ℝ}
    (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hnorm : ‖t • x₁ + (1 - t) • x₂‖ = 1) {f : StrongDual ℝ E}
    (hf : f ∈ TauCeti.dualitySet ℝ (t • x₁ + (1 - t) • x₂)) :
    f ∈ TauCeti.dualitySet ℝ x₁ ∧ f ∈ TauCeti.dualitySet ℝ x₂ ∧
      f x₁ = 1 ∧ f x₂ = 1 ∧ ‖f‖ = 1 := by
  obtain ⟨hfv, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf; rw [hnorm] at hfv hfn
  have hfn' : ‖f‖ = 1 := by simpa using hfn
  have h1 := mul_nonneg ht.1.le (sub_nonneg.mpr (apply_le_one_of_norm_eq_one hfn' hx₁))
  have h2 :=
    mul_nonneg (sub_pos.mpr ht.2).le (sub_nonneg.mpr (apply_le_one_of_norm_eq_one hfn' hx₂))
  have hsum : t * f x₁ + (1 - t) * f x₂ = 1 := by simpa [map_add, map_smul] using hfv
  have hf₁ : f x₁ = 1 := by
    linarith [(mul_eq_zero.mp (by linarith : t * (1 - f x₁) = 0)).resolve_left ht.1.ne']
  have hf₂ : f x₂ = 1 := by
    linarith [(mul_eq_zero.mp (by linarith : (1 - t) * (1 - f x₂) = 0)).resolve_left
      (sub_pos.mpr ht.2).ne']
  have md : ∀ z, ‖z‖ = 1 → f z = 1 → f ∈ TauCeti.dualitySet ℝ z := fun z hz hfz ↦
    TauCeti.mem_dualitySet_iff.mpr ⟨by simp [hfz, hz], by simp [hfn', hz]⟩
  exact ⟨md x₁ hx₁ hf₁, md x₂ hx₂ hf₂, hf₁, hf₂, hfn'⟩

/-- If an open-interval convex combination of unit vectors lies on `S_E`, then `[x, y] ⊆ S_E`. -/
theorem norm_combo_eq_one_Icc_of_exists_Ioo {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (h : ∃ s ∈ Set.Ioo (0 : ℝ) 1, ‖s • x + (1 - s) • y‖ = 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • x + (1 - t) • y‖ = 1 := by
  obtain ⟨s, hs, hsn⟩ := h
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ (s • x + (1 - s) • y)
  obtain ⟨_, _, hfx1, hfy1, hfn⟩ := dualitySet_combo_mem_endpoints
    (mem_sphere_zero_iff_norm.mp hx) (mem_sphere_zero_iff_norm.mp hy) hs hsn hf
  intro t ht; refine le_antisymm ((norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy]; ring)) ?_
  have hf_eval : f (t • x + (1 - t) • y) = 1 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx1, hfy1]; ring
  simpa [hf_eval, hfn] using f.le_opNorm (t • x + (1 - t) • y)

/-- For unit-sphere `u, v`, the closed segment lies on `S_E` iff the open segment does. -/
theorem norm_combo_eq_one_Icc_iff_Ioo {u v : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • u + (1 - t) • v‖ = 1) ↔
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖t • u + (1 - t) • v‖ = 1) :=
  ⟨fun h t ht ↦ h t (Set.Ioo_subset_Icc_self ht), fun h ↦
    norm_combo_eq_one_Icc_of_exists_Ioo hu hv ⟨1 / 2, by norm_num, h (1 / 2) (by norm_num)⟩⟩

/-- If the open segment between unit-sphere `x` and `y` lies on `S_E`, then `x ⊥_B y - x`. -/
theorem isBirkhoffOrthogonal_sub_of_combo_mem_sphere {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖t • x + (1 - t) • y‖ = 1) :
    IsBirkhoffOrthogonal ℝ x (y - x) := by
  obtain ⟨f, hf⟩ :=
    TauCeti.dualitySet_nonempty ℝ ((1 / 2 : ℝ) • x + (1 - (1 / 2 : ℝ)) • y)
  obtain ⟨hfx, _, hfx1, hfy1, _⟩ := dualitySet_combo_mem_endpoints
    (mem_sphere_zero_iff_norm.mp hx) (mem_sphere_zero_iff_norm.mp hy)
    (by norm_num) (h (1 / 2) (by norm_num)) hf
  exact isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hfx, by simp [hfx1, hfy1]⟩

/-- Left endpoint orthogonality from an open-segment sphere combination. -/
theorem isBirkhoffOrthogonal_left_of_combo_mem_sphere {x₁ x₂ y : E} {t : ℝ}
    (hx₁ : x₁ ∈ Metric.sphere (0 : E) 1) (hx₂ : x₂ ∈ Metric.sphere (0 : E) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hnorm : ‖t • x₁ + (1 - t) • x₂‖ = 1)
    (h : IsBirkhoffOrthogonal ℝ (t • x₁ + (1 - t) • x₂) y) :
    IsBirkhoffOrthogonal ℝ x₁ y := by
  obtain ⟨f, hf, hfy⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp h
  exact isBirkhoffOrthogonal_iff_exists_dualitySet.mpr
    ⟨f, (dualitySet_combo_mem_endpoints (mem_sphere_zero_iff_norm.mp hx₁)
      (mem_sphere_zero_iff_norm.mp hx₂) ht hnorm hf).1, hfy⟩

/-- Right endpoint orthogonality from an open-segment sphere combination. -/
theorem isBirkhoffOrthogonal_right_of_combo_mem_sphere {x₁ x₂ y : E} {t : ℝ}
    (hx₁ : x₁ ∈ Metric.sphere (0 : E) 1) (hx₂ : x₂ ∈ Metric.sphere (0 : E) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hnorm : ‖t • x₁ + (1 - t) • x₂‖ = 1)
    (h : IsBirkhoffOrthogonal ℝ (t • x₁ + (1 - t) • x₂) y) :
    IsBirkhoffOrthogonal ℝ x₂ y := by
  have hswap :
      (1 - t) • x₂ + (1 - (1 - t)) • x₁ = t • x₁ + (1 - t) • x₂ := by module
  exact isBirkhoffOrthogonal_left_of_combo_mem_sphere hx₂ hx₁
    ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩ (hswap.symm ▸ hnorm) (hswap.symm ▸ h)

/-- The Birkhoff--James orthogonality relation is closed in `E × E`. -/
theorem isClosed_birkhoffOrthogonal : IsClosed {p : E × E | IsBirkhoffOrthogonal ℝ p.1 p.2} := by
  rw [show {p : E × E | IsBirkhoffOrthogonal ℝ p.1 p.2} =
      ⋂ c : ℝ, {p | ‖p.1‖ ≤ ‖p.1 + c • p.2‖} by
    ext p; simp [isBirkhoffOrthogonal_def]]
  exact isClosed_iInter fun c ↦ isClosed_le (by fun_prop) (by fun_prop)
end RealSeminormed

/-! ### Orthogonal pair and triple domains, compactness, and existence -/

section OrthogonalDomains
variable (E : Type*) [SeminormedAddCommGroup E] [Module ℝ E]

/-- Pairs of unit-sphere vectors `(x, y)` satisfying `IsBirkhoffOrthogonal ℝ x y`. -/
def birkhoffOrthogonalSpherePairs : Set (E × E) :=
  {p | p.1 ∈ sphere (0 : E) 1 ∧ p.2 ∈ sphere (0 : E) 1 ∧ IsBirkhoffOrthogonal ℝ p.1 p.2}

/-- Pairs of nonzero vectors `(x, y)` satisfying `IsBirkhoffOrthogonal ℝ x y`. -/
def birkhoffOrthogonalNonzeroPairs : Set (E × E) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsBirkhoffOrthogonal ℝ p.1 p.2}

/-- Triples `(x, y, t)` with `(x, y) ∈ birkhoffOrthogonalSpherePairs E` and `0 < t`. -/
def birkhoffOrthogonalSpherePosTriples : Set (E × E × ℝ) :=
  {q | (q.1, q.2.1) ∈ birkhoffOrthogonalSpherePairs E ∧ 0 < q.2.2}

variable {E}

/-- Membership characterization for `birkhoffOrthogonalSpherePairs E`. -/
@[simp] theorem mem_birkhoffOrthogonalSpherePairs_iff {p : E × E} :
    p ∈ birkhoffOrthogonalSpherePairs E ↔
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ IsBirkhoffOrthogonal ℝ p.1 p.2 := by
  simp [birkhoffOrthogonalSpherePairs]

/-- Membership characterization for `birkhoffOrthogonalNonzeroPairs E`. -/
@[simp] theorem mem_birkhoffOrthogonalNonzeroPairs_iff {p : E × E} :
    p ∈ birkhoffOrthogonalNonzeroPairs E ↔
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsBirkhoffOrthogonal ℝ p.1 p.2 := by rfl

/-- Membership characterization for `birkhoffOrthogonalSpherePosTriples E`. -/
@[simp] theorem mem_birkhoffOrthogonalSpherePosTriples_iff {q : E × E × ℝ} :
    q ∈ birkhoffOrthogonalSpherePosTriples E ↔
      ‖q.1‖ = 1 ∧ ‖q.2.1‖ = 1 ∧ IsBirkhoffOrthogonal ℝ q.1 q.2.1 ∧ 0 < q.2.2 := by
  simp [birkhoffOrthogonalSpherePosTriples, and_assoc]

/-- Nonemptiness of `birkhoffOrthogonalNonzeroPairs` from `birkhoffOrthogonalSpherePairs`. -/
theorem nonempty_birkhoffOrthogonalNonzeroPairs (hne : (birkhoffOrthogonalSpherePairs E).Nonempty) :
    (birkhoffOrthogonalNonzeroPairs E).Nonempty :=
  let ⟨⟨u, v⟩, hu, hv, horth⟩ := hne
  ⟨(u, v), ne_of_mem_sphere hu one_ne_zero, ne_of_mem_sphere hv one_ne_zero, horth⟩

/-- Nonemptiness of `birkhoffOrthogonalSpherePosTriples` from `birkhoffOrthogonalSpherePairs`. -/
theorem nonempty_birkhoffOrthogonalSpherePosTriples
    (hne : (birkhoffOrthogonalSpherePairs E).Nonempty) :
    (birkhoffOrthogonalSpherePosTriples E).Nonempty :=
  let ⟨⟨u, v⟩, huv⟩ := hne; ⟨(u, v, 1), huv, zero_lt_one⟩
end OrthogonalDomains

section OrthogonalTopology
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma birkhoffOrthogonalSpherePairs_eq_inter : birkhoffOrthogonalSpherePairs E =
    (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1) ∩ {p | IsBirkhoffOrthogonal ℝ p.1 p.2} := by
  ext p; simp [birkhoffOrthogonalSpherePairs, and_assoc]

/-- The set `birkhoffOrthogonalSpherePairs E` is closed in `E × E`. -/
theorem isClosed_birkhoffOrthogonalSpherePairs : IsClosed (birkhoffOrthogonalSpherePairs E) := by
  rw [birkhoffOrthogonalSpherePairs_eq_inter]
  exact (isClosed_sphere.prod isClosed_sphere).inter isClosed_birkhoffOrthogonal

/-- In a proper real seminormed space, `birkhoffOrthogonalSpherePairs E` is compact. -/
theorem isCompact_birkhoffOrthogonalSpherePairs [ProperSpace E] :
    IsCompact (birkhoffOrthogonalSpherePairs E) := by
  rw [birkhoffOrthogonalSpherePairs_eq_inter]
  exact ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).inter_right
    isClosed_birkhoffOrthogonal

private lemma norm_inv_smul_mem_sphere {x : E} (hx : 0 < ‖x‖) :
    ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne']
end OrthogonalTopology

section ExistenceDimTwo
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In dimension at least `2`, every unit vector `x` admits a unit vector `y` with `x ⊥_B y`. -/
theorem exists_mem_sphere_isBirkhoffOrthogonal_right (hdim : 1 < Module.finrank ℝ E)
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ y ∈ Metric.sphere (0 : E) 1, IsBirkhoffOrthogonal ℝ x y := by
  have hfin : Module.finrank ℝ (ℝ ∙ x) = 1 :=
    finrank_span_singleton (ne_of_mem_sphere hx one_ne_zero)
  have htop : (ℝ ∙ x) ≠ ⊤ := fun h ↦ by rw [h, finrank_top] at hfin; omega
  obtain ⟨v, hv⟩ := not_forall.mp (mt Submodule.eq_top_iff'.mpr htop)
  obtain ⟨a, ha⟩ := exists_isBirkhoffOrthogonal_add_smul (𝕜 := ℝ) x v
  have hne0 : a • x + v ≠ 0 := fun h0 ↦ hv ((show v = (-a) • x by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0) ▸
      Submodule.smul_mem _ (-a) (Submodule.mem_span_singleton_self x))
  exact ⟨‖a • x + v‖⁻¹ • (a • x + v),
    norm_inv_smul_mem_sphere (norm_pos_iff.mpr hne0), ha.smul_right _⟩

/-- In dimension at least `2`, `birkhoffOrthogonalSpherePairs E` is nonempty. -/
theorem nonempty_birkhoffOrthogonalSpherePairs (hdim : 1 < Module.finrank ℝ E) :
    (birkhoffOrthogonalSpherePairs E).Nonempty := by
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E); omega
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hx := norm_inv_smul_mem_sphere (norm_pos_iff.mpr hx₀)
  obtain ⟨y, hy, hxy⟩ := exists_mem_sphere_isBirkhoffOrthogonal_right hdim hx
  exact ⟨(‖x₀‖⁻¹ • x₀, y), hx, hy, hxy⟩
end ExistenceDimTwo

/-! ### Joly's rectangular constant and Serb's rectangular moduli -/

section RectangularDefs
/-- The rectangular ratio `(‖x‖ + ‖y‖) / ‖x + y‖` of two vectors `x, y : E`. -/
noncomputable def rectangularRatio {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ :=
  (‖x‖ + ‖y‖) / ‖x + y‖

/-- Definitional unfolding of `rectangularRatio x y`. -/
theorem rectangularRatio_def {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    rectangularRatio x y = (‖x‖ + ‖y‖) / ‖x + y‖ := by rfl

/-- Symmetry of `rectangularRatio`: `rectangularRatio x y = rectangularRatio y x`. -/
theorem rectangularRatio_comm {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    rectangularRatio x y = rectangularRatio y x := by simp only [rectangularRatio_def, add_comm]

/-- Evaluation of `rectangularRatio` on a unit vector `x` and `t • y` with `y ∈ S_E`. -/
theorem rectangularRatio_sphere_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1) (t : ℝ) :
    rectangularRatio x (t • y) = (1 + |t|) / ‖x + t • y‖ := by
  rw [rectangularRatio_def, mem_sphere_zero_iff_norm.mp hx, norm_smul,
    mem_sphere_zero_iff_norm.mp hy, Real.norm_eq_abs, mul_one]

/-- Normalization of `rectangularRatio x y` to unit-sphere representatives for nonzero `x, y`. -/
theorem rectangularRatio_eq_sphere_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    rectangularRatio x y = (1 + ‖y‖ / ‖x‖) /
      ‖‖x‖⁻¹ • x + (‖y‖ / ‖x‖) • (‖y‖⁻¹ • y)‖ := by
  have hx_pos := norm_pos_iff.mpr hx; have hy_pos := norm_pos_iff.mpr hy
  have hvec : ‖x‖⁻¹ • x + (‖y‖ / ‖x‖) • (‖y‖⁻¹ • y) =
      ‖x‖⁻¹ • (x + y) := by
    rw [smul_add, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hy_pos.ne', one_div]
  rw [rectangularRatio_def, hvec, norm_smul_of_nonneg (inv_nonneg.mpr hx_pos.le)]
  field_simp [hx_pos.ne']

variable (E : Type*) [SeminormedAddCommGroup E] [Module ℝ E]

/-- **Joly's rectangular constant** $\mu(E)$ of `E`. -/
noncomputable def rectangularConstant : ℝ :=
  sSup ((fun p : E × E ↦ rectangularRatio p.1 p.2) '' birkhoffOrthogonalNonzeroPairs E)

/-- **Serb's auxiliary rectangular modulus** $\mu^*_E(\lambda)$. -/
noncomputable def starRectangularModulus (lam : ℝ) : ℝ :=
  sSup ((fun q : E × E × ℝ ↦ (lam ^ 2 + q.2.2) / ‖lam • q.1 + q.2.2 • q.2.1‖) ''
    birkhoffOrthogonalSpherePosTriples E)

/-- **Serb's rectangular modulus** $\mu_E(\lambda)$. -/
noncomputable def rectangularModulus (lam : ℝ) : ℝ :=
  sSup ((fun q : E × E × ℝ ↦
      max ((lam ^ 2 + q.2.2) / ‖lam • q.1 + q.2.2 • q.2.1‖)
        ((1 + lam ^ 2 * q.2.2) / ‖q.1 + (lam * q.2.2) • q.2.1‖)) ''
    birkhoffOrthogonalSpherePosTriples E)

variable {E}

/-- Definitional unfolding of `rectangularConstant E`. -/
theorem rectangularConstant_def : rectangularConstant E =
    sSup ((fun p : E × E ↦ rectangularRatio p.1 p.2) '' birkhoffOrthogonalNonzeroPairs E) := by
  rfl

/-- Definitional unfolding of `starRectangularModulus E lam`. -/
theorem starRectangularModulus_def (lam : ℝ) : starRectangularModulus E lam =
    sSup ((fun q : E × E × ℝ ↦ (lam ^ 2 + q.2.2) / ‖lam • q.1 + q.2.2 • q.2.1‖) ''
      birkhoffOrthogonalSpherePosTriples E) := by rfl

/-- Definitional unfolding of `rectangularModulus E lam`. -/
theorem rectangularModulus_def (lam : ℝ) : rectangularModulus E lam =
    sSup ((fun q : E × E × ℝ ↦
        max ((lam ^ 2 + q.2.2) / ‖lam • q.1 + q.2.2 • q.2.1‖)
          ((1 + lam ^ 2 * q.2.2) / ‖q.1 + (lam * q.2.2) • q.2.1‖)) ''
      birkhoffOrthogonalSpherePosTriples E) := by rfl
end RectangularDefs

/-! ### Representations, duality, and universal bounds -/

section RectangularConstantBounds
variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

private lemma norm_le_norm_add_and_two_mul {x y : E} (h : IsBirkhoffOrthogonal ℝ x y) :
    ‖x‖ ≤ ‖x + y‖ ∧ ‖y‖ ≤ 2 * ‖x + y‖ := by
  have h1 : ‖x‖ ≤ ‖x + y‖ := by simpa using (isBirkhoffOrthogonal_def.mp h) 1
  have h2 : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by simpa using norm_sub_le (x + y) x
  exact ⟨h1, by linarith⟩

private lemma rectangularRatio_le_three_of_isBirkhoffOrthogonal {x y : E}
    (h : IsBirkhoffOrthogonal ℝ x y) : rectangularRatio x y ≤ 3 := by
  obtain ⟨h1, h2⟩ := norm_le_norm_add_and_two_mul h; rw [rectangularRatio_def]
  rcases eq_or_lt_of_le (norm_nonneg (x + y)) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_iff₀ hpos).mpr (by linarith)

/-- Boundedness above of the rectangular ratio image over `birkhoffOrthogonalNonzeroPairs E`. -/
theorem bddAbove_rectangularRatio_image :
    BddAbove ((fun p : E × E ↦ rectangularRatio p.1 p.2) '' birkhoffOrthogonalNonzeroPairs E) :=
  ⟨3, fun _ ⟨_, hp, h⟩ ↦ h ▸ rectangularRatio_le_three_of_isBirkhoffOrthogonal
    (mem_birkhoffOrthogonalNonzeroPairs_iff.mp hp).2.2⟩

/-- Every orthogonal nonzero pair has rectangular ratio at most `rectangularConstant E`. -/
theorem rectangularRatio_le_rectangularConstant {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : IsBirkhoffOrthogonal ℝ x y) :
    rectangularRatio x y ≤ rectangularConstant E :=
  le_csSup bddAbove_rectangularRatio_image ⟨(x, y), ⟨hx, hy, h⟩, rfl⟩

/-- Orthogonal bound `‖x‖ + ‖y‖ ≤ μ(E) * ‖x + y‖` for nonzero vectors. -/
theorem norm_add_norm_le_rectangularConstant_mul_norm_add_of_ne_zero {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : IsBirkhoffOrthogonal ℝ x y) :
    ‖x‖ + ‖y‖ ≤ rectangularConstant E * ‖x + y‖ := by
  obtain ⟨h1, h2⟩ := norm_le_norm_add_and_two_mul h
  rcases eq_or_lt_of_le (norm_nonneg (x + y)) with h0 | hpos
  · simp [← h0,
      (by linarith [norm_nonneg x] : ‖x‖ = 0), (by linarith [norm_nonneg y] : ‖y‖ = 0)]
  · exact (div_le_iff₀ hpos).mp <| by
      simpa [rectangularRatio_def] using rectangularRatio_le_rectangularConstant hx hy h

/-- Joly's universal upper bound `rectangularConstant E ≤ 3`. -/
theorem rectangularConstant_le_three : rectangularConstant E ≤ 3 := by
  rw [rectangularConstant_def]; refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨⟨x, y⟩, hmem, rfl⟩
  exact rectangularRatio_le_three_of_isBirkhoffOrthogonal
    (mem_birkhoffOrthogonalNonzeroPairs_iff.mp hmem).2.2
end RectangularConstantBounds

section RealSeminormedBounds
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma one_le_rectangularConstant_of_pair {x y : E} (hx : x ∈ sphere (0 : E) 1)
    (hy : y ∈ sphere (0 : E) 1) (h : IsBirkhoffOrthogonal ℝ x y) :
    (1 : ℝ) ≤ rectangularConstant E := by
  have hx_n := mem_sphere_zero_iff_norm.mp hx; have hy_n := mem_sphere_zero_iff_norm.mp hy
  have hpos : 0 < ‖x + y‖ := by simpa using zero_lt_one.trans_le (h.one_le_norm_add_smul hx 1)
  refine ((one_le_div hpos).mpr ((norm_add_le x y).trans (by rw [hx_n, hy_n]))).trans ?_
  simpa [rectangularRatio_def, hx_n, hy_n] using rectangularRatio_le_rectangularConstant
    (ne_of_mem_sphere hx one_ne_zero) (ne_of_mem_sphere hy one_ne_zero) h

private lemma smul_ne_zero_of_mem_sphere {z : E} (hz : z ∈ sphere (0 : E) 1)
    {t : ℝ} (ht : t ≠ 0) : t • z ≠ 0 := fun h0 ↦ ht <| by
  simpa [norm_smul, mem_sphere_zero_iff_norm.mp hz] using congrArg norm h0

/-- Every orthogonal unit pair satisfies `(1 + |t|) / ‖x + t • y‖ ≤ μ(E)`. -/
theorem one_add_abs_div_norm_add_smul_le_rectangularConstant {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ x y) (t : ℝ) :
    (1 + |t|) / ‖x + t • y‖ ≤ rectangularConstant E := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [mem_sphere_zero_iff_norm.mp hx] using one_le_rectangularConstant_of_pair hx hy h
  · rw [← rectangularRatio_sphere_smul hx hy t]
    exact rectangularRatio_le_rectangularConstant (ne_of_mem_sphere hx one_ne_zero)
      (smul_ne_zero_of_mem_sphere hy ht) (h.smul_right t)

/-- Symmetric ray bound `(1 + |t|) / ‖y + t • x‖ ≤ μ(E)`. -/
theorem one_add_abs_div_norm_smul_add_le_rectangularConstant {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ x y) (t : ℝ) :
    (1 + |t|) / ‖y + t • x‖ ≤ rectangularConstant E := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [mem_sphere_zero_iff_norm.mp hy] using one_le_rectangularConstant_of_pair hx hy h
  · rw [show (1 + |t|) / ‖y + t • x‖ = rectangularRatio (t • x) y by
      rw [rectangularRatio_comm, rectangularRatio_sphere_smul hy hx t]]
    exact rectangularRatio_le_rectangularConstant (smul_ne_zero_of_mem_sphere hx ht)
      (ne_of_mem_sphere hy one_ne_zero) (h.smul_left t)

/-- Universal three-bound for unit-sphere orthogonal rays: `(1 + |t|) / ‖y + t • x‖ ≤ 3`. -/
theorem div_norm_add_smul_le_three_of_isBirkhoffOrthogonal {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ x y) (t : ℝ) : (1 + |t|) / ‖y + t • x‖ ≤ 3 :=
  (one_add_abs_div_norm_smul_add_le_rectangularConstant hx hy h t).trans
    rectangularConstant_le_three

private lemma star_term_le_abs_add_two (lam : ℝ) {u v : E} {t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : IsBirkhoffOrthogonal ℝ u v) (ht : 0 < t) :
    (lam ^ 2 + t) / ‖lam • u + t • v‖ ≤ |lam| + 2 := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, ht.ne']
  · have h1 : |lam| ≤ ‖lam • u + t • v‖ := by
      simpa [hu] using h.abs_mul_norm_le_norm_smul_add_smul lam t
    have htri : ‖t • v‖ ≤ ‖lam • u + t • v‖ + ‖-(lam • u)‖ := by
      simpa using norm_add_le (lam • u + t • v) (-(lam • u))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
      hu, hv, mul_one, mul_one] at htri
    rw [div_le_iff₀ ((abs_pos.mpr hlam).trans_le h1)]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |lam| + 1)
    linarith [show lam ^ 2 = |lam| * |lam| by rw [← sq_abs, sq]]

private lemma second_term_le_one_add_two_abs (lam : ℝ) {u v : E} {t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : IsBirkhoffOrthogonal ℝ u v) (ht : 0 < t) :
    (1 + lam ^ 2 * t) / ‖u + (lam * t) • v‖ ≤ 1 + 2 * |lam| := by
  have h1 := h.one_le_norm_add_smul (mem_sphere_zero_iff_norm.mpr hu) (lam * t)
  have htri : ‖(lam * t) • v‖ ≤ ‖u + (lam * t) • v‖ + ‖-u‖ := by
    simpa using norm_add_le (u + (lam * t) • v) (-u)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht, hu, hv, mul_one] at htri
  rw [div_le_iff₀ (zero_lt_one.trans_le h1)]
  have hmul₁ := mul_le_mul_of_nonneg_left
    (by linarith : |lam| * t - 1 ≤ ‖u + (lam * t) • v‖) (abs_nonneg lam)
  have hmul₂ := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + |lam|)
  linarith [show |lam| * (|lam| * t - 1) = lam ^ 2 * t - |lam| by
    rw [mul_sub, mul_one, ← mul_assoc, ← sq, sq_abs]]

/-- Rescaling identity for `starRectangularModulus` at `lam > 0`. -/
theorem starRectangularModulus_eq_sSup_rescaled {lam : ℝ} (hlam : 0 < lam) :
    starRectangularModulus E lam =
      sSup ((fun q : E × E × ℝ ↦ (lam + q.2.2) / ‖q.1 + q.2.2 • q.2.1‖) ''
        birkhoffOrthogonalSpherePosTriples E) := by
  have hid : ∀ (u v : E) (s : ℝ), (lam ^ 2 + lam * s) / ‖lam • u + (lam * s) • v‖ =
      (lam + s) / ‖u + s • v‖ := fun u v s ↦ by
    rw [show lam • u + (lam * s) • v = lam • (u + s • v) by rw [smul_add, smul_smul],
      norm_smul_of_nonneg hlam.le]
    by_cases h0 : ‖u + s • v‖ = 0 <;> [simp [h0]; field_simp [hlam.ne', h0]]
  rw [starRectangularModulus_def]; congr 1; ext r; constructor <;>
    rintro ⟨⟨u, v, t⟩, hm, rfl⟩ <;>
    obtain ⟨h1, h2, h3, ht⟩ := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hm
  · exact ⟨(u, v, t / lam), mem_birkhoffOrthogonalSpherePosTriples_iff.mpr
      ⟨h1, h2, h3, div_pos ht hlam⟩, by
      dsimp; rw [← hid u v (t / lam), mul_div_cancel₀ _ hlam.ne']⟩
  · exact ⟨(u, v, lam * t), mem_birkhoffOrthogonalSpherePosTriples_iff.mpr
      ⟨h1, h2, h3, mul_pos hlam ht⟩, hid u v t⟩

/-- Boundedness above of the `starRectangularModulus` image set for any `lam : ℝ`. -/
theorem bddAbove_starRectangularModulus_image (lam : ℝ) :
    BddAbove ((fun q : E × E × ℝ ↦ (lam ^ 2 + q.2.2) / ‖lam • q.1 + q.2.2 • q.2.1‖) ''
      birkhoffOrthogonalSpherePosTriples E) :=
  ⟨|lam| + 2, fun _ ⟨_, hmem, h⟩ ↦ by
    have hq := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
    exact h ▸ star_term_le_abs_add_two lam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2⟩

/-- Every positive orthogonal sphere triple bounds `starRectangularModulus E lam` from below. -/
theorem le_starRectangularModulus {u v : E} {t : ℝ}
    (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ u v) (ht : 0 < t) (lam : ℝ) :
    (lam ^ 2 + t) / ‖lam • u + t • v‖ ≤ starRectangularModulus E lam :=
  le_csSup (bddAbove_starRectangularModulus_image lam) ⟨(u, v, t),
    mem_birkhoffOrthogonalSpherePosTriples_iff.mpr
      ⟨mem_sphere_zero_iff_norm.mp hu, mem_sphere_zero_iff_norm.mp hv, h, ht⟩, rfl⟩

/-- Upper bound `μ*_E(λ) ≤ λ + 2` for `λ > 0`. -/
theorem starRectangularModulus_le_add_two {lam : ℝ} (hlam : 0 < lam) :
    starRectangularModulus E lam ≤ lam + 2 := by
  rw [starRectangularModulus_def]; refine Real.sSup_le ?_ (by linarith)
  rintro _ ⟨_, hmem, rfl⟩; have hq := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
  simpa [abs_of_pos hlam] using star_term_le_abs_add_two lam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

/-- Boundedness above of the `rectangularModulus` image set for any `lam : ℝ`. -/
theorem bddAbove_rectangularModulus_image (lam : ℝ) :
    BddAbove ((fun q : E × E × ℝ ↦
        max ((lam ^ 2 + q.2.2) / ‖lam • q.1 + q.2.2 • q.2.1‖)
          ((1 + lam ^ 2 * q.2.2) / ‖q.1 + (lam * q.2.2) • q.2.1‖)) ''
      birkhoffOrthogonalSpherePosTriples E) :=
  ⟨max (|lam| + 2) (1 + 2 * |lam|), fun _ ⟨_, hmem, h⟩ ↦ by
    have hq := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
    exact h ▸ max_le_max (star_term_le_abs_add_two lam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
      (second_term_le_one_add_two_abs lam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)⟩

private lemma rectangularModulus_nonneg (lam : ℝ) : 0 ≤ rectangularModulus E lam :=
  Real.sSup_nonneg fun _ ⟨_, hmem, h⟩ ↦ h ▸ le_max_of_le_left (div_nonneg
    (add_nonneg (sq_nonneg lam) (mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem).2.2.2.le)
    (norm_nonneg _))

private lemma le_rectangularModulus {u v : E} {t : ℝ} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) (h : IsBirkhoffOrthogonal ℝ u v) (ht : 0 < t) (lam : ℝ) :
    max ((lam ^ 2 + t) / ‖lam • u + t • v‖)
        ((1 + lam ^ 2 * t) / ‖u + (lam * t) • v‖) ≤
      rectangularModulus E lam :=
  le_csSup (bddAbove_rectangularModulus_image lam) ⟨(u, v, t),
    mem_birkhoffOrthogonalSpherePosTriples_iff.mpr
      ⟨mem_sphere_zero_iff_norm.mp hu, mem_sphere_zero_iff_norm.mp hv, h, ht⟩, rfl⟩

/-- Duality identity `μ_E(λ) = max (μ*_E(λ)) (λ * μ*_E(λ⁻¹))` for `λ > 0`. -/
theorem rectangularModulus_eq_max_starRectangularModulus
    (hne : (birkhoffOrthogonalSpherePairs E).Nonempty) {lam : ℝ} (hlam : 0 < lam) :
    rectangularModulus E lam =
      max (starRectangularModulus E lam) (lam * starRectangularModulus E lam⁻¹) := by
  have hT := nonempty_birkhoffOrthogonalSpherePosTriples hne
  have hg : ∀ q : E × E × ℝ, (1 + lam ^ 2 * q.2.2) / ‖q.1 + (lam * q.2.2) • q.2.1‖ =
      lam * ((lam⁻¹ ^ 2 + q.2.2) / ‖lam⁻¹ • q.1 + q.2.2 • q.2.1‖) := fun q ↦ by
    rw [show q.1 + (lam * q.2.2) • q.2.1 = lam • (lam⁻¹ • q.1 + q.2.2 • q.2.1) by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul],
      norm_smul_of_nonneg hlam.le]
    by_cases h0 : ‖lam⁻¹ • q.1 + q.2.2 • q.2.1‖ = 0 <;>
      [simp [h0]; field_simp [hlam.ne', h0]]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [rectangularModulus_def]
    refine csSup_le (hT.image _) (Set.forall_mem_image.mpr fun q hq ↦ max_le_max
      (le_csSup (bddAbove_starRectangularModulus_image lam) ⟨q, hq, rfl⟩) ?_)
    rw [hg q, starRectangularModulus_def]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_starRectangularModulus_image lam⁻¹) ⟨q, hq, rfl⟩) hlam.le
  · rw [starRectangularModulus_def]
    exact csSup_le (hT.image _) (Set.forall_mem_image.mpr fun q hq ↦
      (le_max_left _ _).trans (le_csSup (bddAbove_rectangularModulus_image lam) ⟨q, hq, rfl⟩))
  · rw [← le_div_iff₀' hlam, starRectangularModulus_def]
    exact csSup_le (hT.image _) (Set.forall_mem_image.mpr fun q hq ↦ (le_div_iff₀' hlam).mpr (by
      rw [← hg q]; exact (le_max_right _ _).trans
        (le_csSup (bddAbove_rectangularModulus_image lam) ⟨q, hq, rfl⟩)))

/-- Upper bound `μ_E(λ) ≤ max (λ + 2) (1 + 2 * λ)` for `λ > 0`. -/
theorem rectangularModulus_le_max {lam : ℝ} (hlam : 0 < lam) :
    rectangularModulus E lam ≤ max (lam + 2) (1 + 2 * lam) := by
  rw [rectangularModulus_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨_, hmem, rfl⟩; have hq := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
  simpa [abs_of_pos hlam] using max_le_max
    (star_term_le_abs_add_two lam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
    (second_term_le_one_add_two_abs lam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)

private lemma sqrt_one_add_sq_le_of_pos_duality {lam : ℝ} (hlam : 0 < lam)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1)
    (horth : IsBirkhoffOrthogonal ℝ u v) {gu gv : ℝ} (hgu : 0 < gu) (hgv : 0 < gv)
    (hgp_split : gu + lam * gv = ‖u + lam • v‖)
    (hpq : IsBirkhoffOrthogonal ℝ (u + lam • v) (gu • v - gv • u))
    (hMp : 1 + lam ^ 2 ≤ rectangularModulus E lam * ‖u + lam • v‖) :
    √(1 + lam ^ 2) ≤ rectangularModulus E lam := by
  let p : E := u + lam • v; let q : E := gu • v - gv • u; set M := rectangularModulus E lam
  have hM := rectangularModulus_nonneg (E := E) lam
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans_le (horth.one_le_norm_add_smul hu lam)
  have hu_n := mem_sphere_zero_iff_norm.mp hu; have hv_n := mem_sphere_zero_iff_norm.mp hv
  have hq_pos : 0 < ‖q‖ := hgv.trans_le (by
    have hmul := horth.abs_mul_norm_le_norm_smul_add_smul (-gv) gu
    rwa [show (-gv) • u + gu • v = q by dsimp [q]; module,
      abs_neg, abs_of_pos hgv, hu_n, mul_one] at hmul)
  have h_pu : ‖p‖ ≤ M * ‖q‖ := by
    have hB := (le_max_left _ _).trans <|
      le_rectangularModulus hu (by simp [hv_n] : -v ∈ sphere 0 1)
        (isBirkhoffOrthogonal_neg_right.mpr horth) (div_pos (mul_pos hlam hgu) hgv) lam
    have hvec : lam • u + (lam * gu / gv) • (-v) = (-(lam / gv)) • q := by
      dsimp [q]; rw [show lam * gu / gv = (lam / gv) * gu by ring]
      nth_rw 1 [← div_mul_cancel₀ lam hgv.ne']; module
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hlam hgv),
      show lam ^ 2 + lam * gu / gv = (lam / gv) * ‖p‖ by
        rw [← hgp_split]; field_simp [hgv.ne']; ring,
      mul_div_mul_left _ _ (div_pos hlam hgv).ne'] at hB
    exact (div_le_iff₀ hq_pos).mp hB
  let pu : E := ‖p‖⁻¹ • p; let qu : E := ‖q‖⁻¹ • q
  have hpu := norm_inv_smul_mem_sphere hp_pos; have hqu := norm_inv_smul_mem_sphere hq_pos
  have hpuqu : IsBirkhoffOrthogonal ℝ pu qu := hpq.smul _ _
  have htest2 : lam * gv + ‖q‖ / ‖p‖ ≤ M := by
    let t₂ := lam * ‖q‖ / (gv * ‖p‖)
    have hB := (le_max_left _ _).trans <|
      le_rectangularModulus hpu hqu hpuqu (by positivity : 0 < t₂) lam
    have hvec : lam • pu + t₂ • qu = (lam / (gv * ‖p‖)) • (‖p‖ • v) := by
      rw [← show gv • p + q = ‖p‖ • v by dsimp [p, q]; rw [← hgp_split]; module]
      dsimp [pu, qu, t₂]; simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hgv.ne', hp_pos.ne', hq_pos.ne']
    rwa [hvec, norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg hp_pos.le, hv_n, mul_one,
      show lam / (gv * ‖p‖) * ‖p‖ = lam / gv by field_simp [hgv.ne', hp_pos.ne'],
      show lam ^ 2 + t₂ = (lam / gv) * (lam * gv + ‖q‖ / ‖p‖) by
        dsimp [t₂]; field_simp [hgv.ne', hp_pos.ne'],
      mul_div_cancel_left₀ _ (div_pos hlam hgv).ne'] at hB
  have htest3 : gu + lam ^ 2 * (‖q‖ / ‖p‖) ≤ M := by
    let t₃ := ‖q‖ / (gu * ‖p‖)
    have hB := (le_max_right _ _).trans <| le_rectangularModulus hpu
      (by rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]; exact hqu)
      (isBirkhoffOrthogonal_neg_right.mpr hpuqu) (by positivity : 0 < t₃) lam
    have hvec : pu + (lam * t₃) • (-qu) = (1 / (gu * ‖p‖)) • (‖p‖ • u) := by
      rw [← show gu • p - lam • q = ‖p‖ • u by dsimp [p, q]; rw [← hgp_split]; module]
      dsimp [pu, qu, t₃]; simp only [smul_neg, ← sub_eq_add_neg, smul_sub, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hgu.ne', hp_pos.ne', hq_pos.ne']
    rwa [hvec, norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg hp_pos.le, hu_n, mul_one,
      show 1 / (gu * ‖p‖) * ‖p‖ = 1 / gu by field_simp [hgu.ne', hp_pos.ne'],
      show 1 + lam ^ 2 * t₃ = (1 / gu) * (gu + lam ^ 2 * (‖q‖ / ‖p‖)) by
        dsimp [t₃]; field_simp [hgu.ne', hp_pos.ne'],
      mul_div_cancel_left₀ _ (div_pos one_pos hgu).ne'] at hB
  have hadd : ‖p‖ + (1 + lam ^ 2) * (‖q‖ / ‖p‖) ≤ 2 * M := by
    nth_rw 1 [← hgp_split]; linarith
  have hmul_M := mul_le_mul_of_nonneg_left hadd hM
  rw [show M * (‖p‖ + (1 + lam ^ 2) * (‖q‖ / ‖p‖)) =
    M * ‖p‖ + (1 + lam ^ 2) * (M * ‖q‖ / ‖p‖) by ring] at hmul_M
  have h_term2 :=
    le_mul_of_one_le_right (by positivity : 0 ≤ 1 + lam ^ 2) ((one_le_div hp_pos).mpr h_pu)
  exact Real.sqrt_le_iff.mpr ⟨hM, by linarith⟩

/-- **Serb's lower bound**: `√(1 + λ^2) ≤ μ_E(λ)` for `λ > 0`. -/
theorem sqrt_one_add_sq_le_rectangularModulus
    (hne : (birkhoffOrthogonalSpherePairs E).Nonempty) {lam : ℝ} (hlam : 0 < lam) :
    √(1 + lam ^ 2) ≤ rectangularModulus E lam := by
  obtain ⟨⟨u, v⟩, huv⟩ := hne
  obtain ⟨hu_n, hv_n, horth⟩ := mem_birkhoffOrthogonalSpherePairs_iff.mp huv
  have hu := mem_sphere_zero_iff_norm.mpr hu_n; have hv := mem_sphere_zero_iff_norm.mpr hv_n
  set M := rectangularModulus E lam; have hM := rectangularModulus_nonneg (E := E) lam
  let p : E := u + lam • v; have hp_ge_one := horth.one_le_norm_add_smul hu lam
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans_le hp_ge_one
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ p
  obtain ⟨hfp, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  have hfp_split : f u + lam * f v = ‖p‖ ^ 2 := by
    simpa [p, map_add, map_smul, smul_eq_mul] using hfp
  have hfu_le : f u ≤ ‖p‖ :=
    (le_abs_self _).trans <| by simpa [Real.norm_eq_abs, hfn, hu_n] using f.le_opNorm u
  have hfv_le : f v ≤ ‖p‖ :=
    (le_abs_self _).trans <| by simpa [Real.norm_eq_abs, hfn, hv_n] using f.le_opNorm v
  have hMp : 1 + lam ^ 2 ≤ M * ‖p‖ := (div_le_iff₀ hp_pos).mp <|
    (le_max_right _ _).trans <| by
      simpa [p, mul_one] using le_rectangularModulus hu hv horth one_pos lam
  by_cases hfv0 : f v ≤ 0
  · have hp1 : ‖p‖ = 1 := le_antisymm (le_of_mul_le_mul_right (by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hfv0]) hp_pos) hp_ge_one
    exact Real.sqrt_le_iff.mpr ⟨hM, by
      have hM_ge : 1 + lam ^ 2 ≤ M := by simpa [hp1] using hMp
      nlinarith [sq_nonneg lam]⟩
  · push Not at hfv0; by_cases hfu0 : f u ≤ 0
    · have hp_lam : ‖p‖ ≤ lam := le_of_mul_le_mul_right
        (by nlinarith [mul_le_mul_of_nonneg_left hfv_le hlam.le]) hp_pos
      exact Real.sqrt_le_iff.mpr ⟨hM, le_of_mul_le_mul_left
        (by nlinarith [hMp.trans (mul_le_mul_of_nonneg_left hp_lam hM)]) (sq_pos_of_pos hlam)⟩
    · push Not at hfu0
      exact sqrt_one_add_sq_le_of_pos_duality hlam hu hv horth (div_pos hfu0 hp_pos)
        (div_pos hfv0 hp_pos) (by field_simp [hp_pos.ne']; linarith)
        (isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hf, by
          simp only [map_sub, map_smul, smul_eq_mul]; ring⟩) hMp

/-- **Joly's lower bound**: `√2 ≤ rectangularConstant E`. -/
theorem sqrt_two_le_rectangularConstant (hne : (birkhoffOrthogonalSpherePairs E).Nonempty) :
    √2 ≤ rectangularConstant E := by
  refine (show √2 = √(1 + (1 : ℝ) ^ 2) by norm_num) ▸
    (sqrt_one_add_sq_le_rectangularModulus hne one_pos).trans ?_
  rw [rectangularModulus_def]
  refine csSup_le ((nonempty_birkhoffOrthogonalSpherePosTriples hne).image _) ?_
  rintro _ ⟨⟨u, v, t⟩, hmem, rfl⟩
  obtain ⟨hu_n, hv_n, horth, ht⟩ := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
  simpa [abs_of_pos ht] using one_add_abs_div_norm_add_smul_le_rectangularConstant
    (mem_sphere_zero_iff_norm.mpr hu_n) (mem_sphere_zero_iff_norm.mpr hv_n) horth t
end RealSeminormedBounds

section RealNormedRepresentations
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sphere-triple representation of `rectangularConstant E`. -/
theorem rectangularConstant_eq_sSup_spherePosTriples :
    rectangularConstant E =
      sSup ((fun q : E × E × ℝ ↦ (1 + q.2.2) / ‖q.1 + q.2.2 • q.2.1‖) ''
        birkhoffOrthogonalSpherePosTriples E) := by
  rw [rectangularConstant_def]; congr 1; ext r; constructor
  · rintro ⟨⟨x, y⟩, hmem, rfl⟩
    obtain ⟨hx, hy, horth⟩ := mem_birkhoffOrthogonalNonzeroPairs_iff.mp hmem
    have hxp := norm_pos_iff.mpr hx; have hyp := norm_pos_iff.mpr hy
    exact ⟨(‖x‖⁻¹ • x, ‖y‖⁻¹ • y, ‖y‖ / ‖x‖), mem_birkhoffOrthogonalSpherePosTriples_iff.mpr
      ⟨mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_sphere hxp),
       mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_sphere hyp),
       horth.smul _ _, div_pos hyp hxp⟩, (rectangularRatio_eq_sphere_smul hx hy).symm⟩
  · rintro ⟨⟨u, v, t⟩, hmem, rfl⟩
    obtain ⟨hu_n, hv_n, horth, ht⟩ := mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
    have hu := mem_sphere_zero_iff_norm.mpr hu_n; have hv := mem_sphere_zero_iff_norm.mpr hv_n
    exact ⟨(u, t • v), mem_birkhoffOrthogonalNonzeroPairs_iff.mpr ⟨ne_of_mem_sphere hu one_ne_zero,
      smul_ne_zero ht.ne' (ne_of_mem_sphere hv one_ne_zero), horth.smul_right t⟩,
      by dsimp; rw [rectangularRatio_sphere_smul hu hv t, abs_of_pos ht]⟩

/-- At `λ = 1`, Serb's auxiliary rectangular modulus equals Joly's rectangular constant. -/
@[simp] theorem starRectangularModulus_one :
    starRectangularModulus E 1 = rectangularConstant E := by
  rw [starRectangularModulus_def, rectangularConstant_eq_sSup_spherePosTriples]; simp

/-- At `λ = 1`, Serb's rectangular modulus equals Joly's rectangular constant. -/
@[simp] theorem rectangularModulus_one : rectangularModulus E 1 = rectangularConstant E := by
  rw [rectangularModulus_def, rectangularConstant_eq_sSup_spherePosTriples]; simp

/-- Real-triple representation of `rectangularConstant E`. -/
theorem rectangularConstant_eq_sSup_sphereRealTriples
    (hne : (birkhoffOrthogonalSpherePairs E).Nonempty) :
    rectangularConstant E =
      sSup ((fun q : E × E × ℝ ↦ (1 + |q.2.2|) / ‖q.2.1 + q.2.2 • q.1‖) ''
        {q | (q.1, q.2.1) ∈ birkhoffOrthogonalSpherePairs E}) := by
  have hBdd : BddAbove ((fun q : E × E × ℝ ↦ (1 + |q.2.2|) / ‖q.2.1 + q.2.2 • q.1‖) ''
      {q | (q.1, q.2.1) ∈ birkhoffOrthogonalSpherePairs E}) :=
    ⟨3, fun _ ⟨⟨u, v, t⟩, huv, h⟩ ↦ let ⟨hu, hv, horth⟩ :=
      mem_birkhoffOrthogonalSpherePairs_iff.mp huv; h ▸
      div_norm_add_smul_le_three_of_isBirkhoffOrthogonal
        (mem_sphere_zero_iff_norm.mpr hu) (mem_sphere_zero_iff_norm.mpr hv) horth t⟩
  refine le_antisymm ?_
    (csSup_le (let ⟨⟨u, v⟩, huv⟩ := hne; ⟨_, ⟨(u, v, 0), huv, rfl⟩⟩) ?_)
  · rw [rectangularConstant_def]
    refine csSup_le ((nonempty_birkhoffOrthogonalNonzeroPairs hne).image _) ?_
    rintro _ ⟨⟨x, y⟩, hmem, rfl⟩
    obtain ⟨hx, hy, horth⟩ := mem_birkhoffOrthogonalNonzeroPairs_iff.mp hmem
    have hxp := norm_pos_iff.mpr hx; have hyp := norm_pos_iff.mpr hy
    refine le_csSup hBdd ⟨(‖x‖⁻¹ • x, ‖y‖⁻¹ • y, ‖x‖ / ‖y‖), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, mem_birkhoffOrthogonalSpherePairs_iff]
      exact ⟨mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_sphere hxp),
        mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_sphere hyp), horth.smul _ _⟩
    · dsimp; rw [abs_of_pos (div_pos hxp hyp), ← rectangularRatio_eq_sphere_smul hy hx,
        rectangularRatio_comm]
  · rintro _ ⟨⟨u, v, t⟩, huv, rfl⟩
    obtain ⟨hu, hv, horth⟩ := mem_birkhoffOrthogonalSpherePairs_iff.mp huv
    exact one_add_abs_div_norm_smul_add_le_rectangularConstant
      (mem_sphere_zero_iff_norm.mpr hu) (mem_sphere_zero_iff_norm.mpr hv) horth t
end RealNormedRepresentations

end NormedSpace

/-! ### Sharpness witnesses on inner product spaces and `ℓ^∞₂` -/

namespace InnerProductSpace

private lemma star_term_le_sqrt_one_add_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) {u v : H} {t : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : NormedSpace.IsBirkhoffOrthogonal ℝ u v) :
    (lam ^ 2 + t) / ‖lam • u + t • v‖ ≤ √(1 + lam ^ 2) := by
  have huv := NormedSpace.isBirkhoffOrthogonal_iff_inner_eq_zero.mp horth
  have hinner : ⟪lam • u, t • v⟫_ℝ = 0 := by simp [inner_smul_left, inner_smul_right, huv]
  have hsq : ‖lam • u + t • v‖ ^ 2 = lam ^ 2 + t ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
    simp [norm_smul, hu, hv, ← sq]
  rcases eq_or_lt_of_le (norm_nonneg (lam • u + t • v)) with h0 | hpos
  · simp [← h0, Real.sqrt_nonneg]
  · refine (div_le_iff₀ hpos).mpr ?_
    have hsq_le : (lam ^ 2 + t) ^ 2 ≤ (√(1 + lam ^ 2) * ‖lam • u + t • v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hsq]; nlinarith [sq_nonneg (lam * (t - 1))]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + lam ^ 2)) hpos.le]

/-- In any real inner product space `H`, `μ*_H(λ) ≤ √(1 + λ^2)` for every `λ : ℝ`. -/
theorem starRectangularModulus_le_sqrt_one_add_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) :
    NormedSpace.starRectangularModulus H lam ≤ √(1 + lam ^ 2) := by
  rw [NormedSpace.starRectangularModulus_def]; refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
  rintro _ ⟨_, hmem, rfl⟩
  have hq := NormedSpace.mem_birkhoffOrthogonalSpherePosTriples_iff.mp hmem
  exact star_term_le_sqrt_one_add_sq lam hq.1 hq.2.1 hq.2.2.1

/-- In any real inner product space `H` with a unit orthogonal pair, `μ_H(λ) = √(1 + λ^2)` for
every `λ > 0`. -/
theorem rectangularModulus_eq_sqrt_one_add_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hne : (NormedSpace.birkhoffOrthogonalSpherePairs H).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) : NormedSpace.rectangularModulus H lam = √(1 + lam ^ 2) := by
  refine le_antisymm ?_ (NormedSpace.sqrt_one_add_sq_le_rectangularModulus hne hlam)
  rw [NormedSpace.rectangularModulus_eq_max_starRectangularModulus hne hlam]
  refine max_le (starRectangularModulus_le_sqrt_one_add_sq lam) ?_
  have hmul :=
    mul_le_mul_of_nonneg_left (starRectangularModulus_le_sqrt_one_add_sq (H := H) lam⁻¹) hlam.le
  have hsq : (lam * √(1 + lam⁻¹ ^ 2)) ^ 2 = (√(1 + lam ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hlam.ne']; ring
  nlinarith [Real.sqrt_nonneg (1 + lam ^ 2), show 0 ≤ lam * √(1 + lam⁻¹ ^ 2) by positivity]

/-- In any real normed inner product space `H` with a unit orthogonal pair, `μ(H) = √2`. -/
theorem rectangularConstant_eq_sqrt_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hne : (NormedSpace.birkhoffOrthogonalSpherePairs H).Nonempty) :
    NormedSpace.rectangularConstant H = √2 := by
  have h1 := rectangularModulus_eq_sqrt_one_add_sq hne one_pos
  rwa [NormedSpace.rectangularModulus_one, show (1 + (1 : ℝ) ^ 2) = 2 by norm_num] at h1

end InnerProductSpace

namespace NormedSpace

private lemma piFinTwo_unit_ortho_witness :
    let u : Fin 2 → ℝ := ![1, 1]; let v : Fin 2 → ℝ := ![-1, 0]
    u ∈ sphere (0 : Fin 2 → ℝ) 1 ∧ v ∈ sphere (0 : Fin 2 → ℝ) 1 ∧
      IsBirkhoffOrthogonal ℝ u v := by
  let u : Fin 2 → ℝ := ![1, 1]; let v : Fin 2 → ℝ := ![-1, 0]
  have hn : ∀ w : Fin 2 → ℝ,
      (∀ i, ‖w i‖ ≤ 1) → ‖w 0‖ = 1 → ‖w‖ = 1 := fun w hw h0 ↦
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hw) (h0 ▸ norm_le_pi_norm w 0)
  have hu : ‖u‖ = 1 := hn u (fun i ↦ by fin_cases i <;> simp [u]) (by simp [u])
  have hv : ‖v‖ = 1 := hn v (fun i ↦ by fin_cases i <;> simp [v]) (by simp [v])
  refine ⟨mem_sphere_zero_iff_norm.mpr hu, mem_sphere_zero_iff_norm.mpr hv,
    isBirkhoffOrthogonal_def.mpr fun c ↦ ?_⟩
  calc ‖u‖ = 1 := hu
    _ = ‖(u + c • v) 1‖ := by simp [u, v]
    _ ≤ ‖u + c • v‖ := norm_le_pi_norm (u + c • v) 1

/-- Explicit nonemptiness witness for `birkhoffOrthogonalSpherePairs (Fin 2 → ℝ)`. -/
theorem nonempty_birkhoffOrthogonalSpherePairs_pi_fin_two :
    (birkhoffOrthogonalSpherePairs (Fin 2 → ℝ)).Nonempty :=
  ⟨(![1, 1], ![-1, 0]), piFinTwo_unit_ortho_witness⟩

/-- On the supremum plane `Fin 2 → ℝ`, `μ*(λ) = λ + 2` for every `λ > 0`. -/
theorem starRectangularModulus_pi_fin_two {lam : ℝ} (hlam : 0 < lam) :
    starRectangularModulus (Fin 2 → ℝ) lam = lam + 2 := by
  refine le_antisymm (starRectangularModulus_le_add_two hlam) ?_
  obtain ⟨hu, hv, horth⟩ := piFinTwo_unit_ortho_witness
  have hle := le_starRectangularModulus hu hv horth (by linarith : 0 < 2 * lam) lam
  have hnorm :
      ‖lam • (![1, 1] : Fin 2 → ℝ) + (2 * lam) • (![-1, 0] : Fin 2 → ℝ)‖ = lam := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hlam.le).mpr fun i ↦ ?_) (by
      simpa [Real.norm_eq_abs, abs_of_pos hlam] using norm_le_pi_norm
        (lam • (![1, 1] : Fin 2 → ℝ) + (2 * lam) • (![-1, 0] : Fin 2 → ℝ)) 1)
    fin_cases i <;>
      simp [Real.norm_eq_abs, abs_of_pos hlam, show lam + -(2 * lam) = -lam by ring]
  rwa [hnorm, show (lam ^ 2 + 2 * lam) / lam = lam + 2 by field_simp [hlam.ne']] at hle

/-- On `Fin 2 → ℝ`, `μ(λ) = max (λ + 2) (1 + 2 * λ)` for every `λ > 0`. -/
theorem rectangularModulus_pi_fin_two {lam : ℝ} (hlam : 0 < lam) :
    rectangularModulus (Fin 2 → ℝ) lam = max (lam + 2) (1 + 2 * lam) := by
  rw [rectangularModulus_eq_max_starRectangularModulus
      nonempty_birkhoffOrthogonalSpherePairs_pi_fin_two hlam,
    starRectangularModulus_pi_fin_two hlam, starRectangularModulus_pi_fin_two (inv_pos.mpr hlam),
    show lam * (lam⁻¹ + 2) = 1 + 2 * lam by field_simp [hlam.ne']]

/-- On `Fin 2 → ℝ`, Joly's rectangular constant attains its universal upper bound `3`. -/
@[simp] theorem rectangularConstant_pi_fin_two : rectangularConstant (Fin 2 → ℝ) = 3 := by
  rw [← rectangularModulus_one, rectangularModulus_pi_fin_two one_pos]; norm_num

end NormedSpace
