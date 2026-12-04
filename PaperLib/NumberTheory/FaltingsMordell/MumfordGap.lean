/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mumford's Gap Principle and Logarithmic Counting in Euclidean Space

This file develops Mumford's 1965 Euclidean spherical-cap and norm-gap method for subsets of a real
inner product space `(E, ⟨·, ·⟩)` satisfying a bilinear curvature inequality
`⟨x, y⟩ ≤ θ (‖x‖² + ‖y‖²) + c` on distinct pairs (`Height.IsMumfordSet`). When `0 ≤ θ` and
`2 θ < α`, distinct `α`-aligned vectors above an explicit threshold `Height.mumfordGapThreshold`
exhibit a uniform multiplicative norm gap `Height.mumfordGapFactor θ α > 1` (notably independent of
`c`), forcing exponential norm growth inside narrow cones. Combining this exponential gap with a
compactness cover of `E \ {0}` by finitely many narrow radial cones in finite dimension yields
Mumford's `O(log B)` bound on squared-norm sublevel sets for `0 ≤ θ < 1 / 2`, together with
geometric-progression sharpness at `θ = 1 / 4` and polynomial-growth breakdown at the critical
elliptic threshold `θ = 1 / 2`.

## Main declarations

* `Height.IsMumfordSet`, `Height.isMumfordSet_def`, `Height.isMumfordSet_iff`,
  `Height.IsMumfordSet.mono`, `Height.IsMumfordSet.mono_params`,
  `LinearIsometry.isMumfordSet_image_iff`: `(θ, c)`-Mumford subsets and permanence properties.
* `Height.mumfordGapFactor`, `Height.mumfordGapThreshold`, `Height.one_lt_mumfordGapFactor`,
  `Height.mumfordGapThreshold_pos`, `Height.IsMumfordSet.mul_div_norm_le`,
  `Height.IsMumfordSet.mumfordGapFactor_mul_norm_le`, `Height.IsMumfordSet.norm_ne_norm`,
  `Height.exists_norm_gap_of_lt`, `Height.IsMumfordSet.exists_norm_gap`: explicit gap factor `ρ > 1`
  (independent of `c`), threshold `R₀ > 0`, and narrow-cone norm-gap theorems.
* `Height.pow_card_sub_one_mul_le_of_norm_gap`,
  `Height.IsMumfordSet.mumfordGapFactor_pow_card_sub_one_mul_le`: exponential norm growth on finite
  narrow-cone subsets.
* `Height.exists_finite_cone_cover`: finite narrow-cone cover of `E \ {0}` in finite dimension.
* `Height.IsMumfordSet.exists_natCard_norm_sq_le_log`,
  `Height.IsMumfordSet.exists_card_toFinset_norm_sq_le_log`: Mumford's `O(log B)` counting theorem.
* `Height.mumford_counting_sharp_quarter`, `Height.mumford_counting_breakdown_half`,
  `Height.exists_isMumfordSet_euclideanSpace_fin_two`,
  `Height.exists_not_isMumfordSet_euclideanSpace_fin_two`: critical-exponent sharpness at
  `θ = 1 / 4`, breakdown at `θ = 1 / 2`, and `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Height

/-! ### Mumford subsets of a real inner product space (`\label{def:fm-mumford-set}`) -/

section MumfordSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `S` of a real inner product space `E` is a `(θ, c)`-Mumford subset if every pair of
distinct vectors `x, y ∈ S` satisfies `inner ℝ x y ≤ θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c`. -/
def IsMumfordSet (θ c : ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℝ x y ≤ θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c

/-- Unfolding equation for `IsMumfordSet`. -/
theorem isMumfordSet_def (θ c : ℝ) (S : Set E) :
    IsMumfordSet θ c S =
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℝ x y ≤ θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c) := by rfl

/-- Characterization of `IsMumfordSet θ c S`. -/
@[grind =]
theorem isMumfordSet_iff {θ c : ℝ} {S : Set E} :
    IsMumfordSet θ c S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℝ x y ≤ θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c := Iff.rfl

/-- Extract the bilinear upper bound on distinct elements `x, y ∈ S` from `IsMumfordSet θ c S`. -/
theorem IsMumfordSet.inner_le {θ c : ℝ} {S : Set E} (hS : IsMumfordSet θ c S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    inner ℝ x y ≤ θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c :=
  hS x hx y hy hxy

/-- The empty subset of `E` is vacuously a `(θ, c)`-Mumford subset. -/
@[simp, grind .]
theorem isMumfordSet_empty (θ c : ℝ) : IsMumfordSet θ c (∅ : Set E) :=
  fun _ hx ↦ False.elim hx

/-- Every subsingleton subset of `E` is vacuously a `(θ, c)`-Mumford subset. -/
theorem isMumfordSet_of_subsingleton {S : Set E} (hS : S.Subsingleton) (θ c : ℝ) :
    IsMumfordSet θ c S :=
  fun _ hx _ hy hxy ↦ False.elim (hxy (hS hx hy))

/-- Every singleton subset `{a}` of `E` is vacuously a `(θ, c)`-Mumford subset. -/
@[simp, grind .]
theorem isMumfordSet_singleton (θ c : ℝ) (a : E) : IsMumfordSet θ c ({a} : Set E) :=
  isMumfordSet_of_subsingleton Set.subsingleton_singleton θ c

/-- `(θ, c)`-Mumford subsets are closed under taking subsets. -/
theorem IsMumfordSet.mono {θ c : ℝ} {S T : Set E} (hT : IsMumfordSet θ c T) (hST : S ⊆ T) :
    IsMumfordSet θ c S :=
  fun _ hx _ hy hxy ↦ hT.inner_le (hST hx) (hST hy) hxy

/-- Monotonicity of `IsMumfordSet θ c S` in both the curvature parameter `θ` and constant `c`. -/
theorem IsMumfordSet.mono_params {θ₁ θ₂ c₁ c₂ : ℝ} {S : Set E} (hS : IsMumfordSet θ₁ c₁ S)
    (hθ : θ₁ ≤ θ₂) (hc : c₁ ≤ c₂) : IsMumfordSet θ₂ c₂ S :=
  fun x hx y hy hxy ↦ (hS.inner_le hx hy hxy).trans
    (add_le_add (mul_le_mul_of_nonneg_right hθ (by positivity)) hc)

/-- Monotonicity of `IsMumfordSet θ c S` in the curvature parameter `θ`. -/
theorem IsMumfordSet.mono_theta {θ₁ θ₂ c : ℝ} {S : Set E} (hS : IsMumfordSet θ₁ c S)
    (hθ : θ₁ ≤ θ₂) : IsMumfordSet θ₂ c S :=
  hS.mono_params hθ le_rfl

/-- Monotonicity of `IsMumfordSet θ c S` in the additive constant `c`. -/
theorem IsMumfordSet.mono_const {θ c₁ c₂ : ℝ} {S : Set E} (hS : IsMumfordSet θ c₁ S)
    (hc : c₁ ≤ c₂) : IsMumfordSet θ c₂ S :=
  hS.mono_params le_rfl hc

/-- A linear isometry `f : E →ₗᵢ[ℝ] F` preserves `(θ, c)`-Mumford subsets in both directions. -/
@[simp, grind =]
theorem _root_.LinearIsometry.isMumfordSet_image_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) {θ c : ℝ} {S : Set E} :
    IsMumfordSet θ c (f '' S) ↔ IsMumfordSet θ c S := by
  constructor
  · intro hf x hx y hy hxy
    have hle := hf.inner_le (Set.mem_image_of_mem f hx)
      (Set.mem_image_of_mem f hy) (f.injective.ne hxy)
    rwa [f.inner_map_map, f.norm_map, f.norm_map] at hle
  · rintro hS _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hfxy
    rw [f.inner_map_map, f.norm_map, f.norm_map]
    exact hS.inner_le hx hy fun h ↦ hfxy (congrArg f h)

/-- Forward transport of `IsMumfordSet` along a linear isometry `f : E →ₗᵢ[ℝ] F`. -/
theorem IsMumfordSet.image_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ c : ℝ} {S : Set E} (hS : IsMumfordSet θ c S) (f : E →ₗᵢ[ℝ] F) :
    IsMumfordSet θ c (f '' S) :=
  (f.isMumfordSet_image_iff).mpr hS

/-- Pullback of `IsMumfordSet` along a linear isometry `f : E →ₗᵢ[ℝ] F`. -/
theorem IsMumfordSet.preimage_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ c : ℝ} {T : Set F} (hT : IsMumfordSet θ c T) (f : E →ₗᵢ[ℝ] F) :
    IsMumfordSet θ c (f ⁻¹' T) := by
  rw [← f.isMumfordSet_image_iff]
  exact hT.mono (Set.image_preimage_subset f T)

end MumfordSet

/-! ### Exponential norm gap in narrow cones (`\label{prop:fm-cone-gap}`) -/

section ConeGapConstants

/-- Explicit multiplicative norm-gap factor `ρ > 1` in Mumford's narrow-cone gap principle:
`2` when `θ = 0`, and `1 + (α - 2 * θ) / (2 * θ)` when `θ ≠ 0`. Crucially,
`mumfordGapFactor θ α` depends only on `θ` and `α` and is independent of the additive Mumford
constant `c`. -/
noncomputable def mumfordGapFactor (θ α : ℝ) : ℝ :=
  if θ = 0 then 2 else 1 + (α - 2 * θ) / (2 * θ)

/-- Unfolding equation for `mumfordGapFactor`. -/
theorem mumfordGapFactor_def (θ α : ℝ) :
    mumfordGapFactor θ α = if θ = 0 then 2 else 1 + (α - 2 * θ) / (2 * θ) := by rfl

/-- At curvature parameter `θ = 0`, the Mumford gap factor equals `2`. -/
@[simp, grind =]
theorem mumfordGapFactor_zero_left (α : ℝ) : mumfordGapFactor 0 α = 2 := by
  simp [mumfordGapFactor]

/-- For nonzero curvature parameter `θ ≠ 0`, `mumfordGapFactor θ α = 1 + (α - 2 * θ) / (2 * θ)`. -/
@[simp, grind =]
theorem mumfordGapFactor_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (α : ℝ) :
    mumfordGapFactor θ α = 1 + (α - 2 * θ) / (2 * θ) := by
  simp [mumfordGapFactor, hθ]

/-- Whenever `0 ≤ θ` and `2 * θ < α`, the Mumford gap factor satisfies
`1 < mumfordGapFactor θ α`. -/
theorem one_lt_mumfordGapFactor {θ α : ℝ} (hθ : 0 ≤ θ) (hα : 2 * θ < α) :
    1 < mumfordGapFactor θ α := by
  by_cases h0 : θ = 0
  · subst h0; norm_num [mumfordGapFactor]
  · rw [mumfordGapFactor_of_ne_zero h0]
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    have hsub : 0 < α - 2 * θ := sub_pos.mpr hα
    have hdiv : 0 < (α - 2 * θ) / (2 * θ) := by positivity
    linarith

/-- Whenever `0 ≤ θ` and `2 * θ < α`, `0 < mumfordGapFactor θ α`. -/
theorem mumfordGapFactor_pos {θ α : ℝ} (hθ : 0 ≤ θ) (hα : 2 * θ < α) :
    0 < mumfordGapFactor θ α :=
  zero_lt_one.trans (one_lt_mumfordGapFactor hθ hα)

/-- Explicit norm threshold `R₀ > 0` in Mumford's narrow-cone gap principle above which `c / ‖x‖²`
is absorbed by `(α - 2 * θ) / 2`. -/
noncomputable def mumfordGapThreshold (θ c α : ℝ) : ℝ :=
  Real.sqrt (max 0 c / ((α - 2 * θ) / 2)) + 1

/-- Unfolding equation for `mumfordGapThreshold`. -/
theorem mumfordGapThreshold_def (θ c α : ℝ) :
    mumfordGapThreshold θ c α = Real.sqrt (max 0 c / ((α - 2 * θ) / 2)) + 1 := by rfl

/-- `mumfordGapThreshold θ c α` is always at least `1`. -/
theorem one_le_mumfordGapThreshold (θ c α : ℝ) : 1 ≤ mumfordGapThreshold θ c α := by
  linarith [mumfordGapThreshold_def θ c α, Real.sqrt_nonneg (max 0 c / ((α - 2 * θ) / 2))]

/-- `mumfordGapThreshold θ c α` is strictly positive for all real parameters `θ, c, α`. -/
theorem mumfordGapThreshold_pos (θ c α : ℝ) : 0 < mumfordGapThreshold θ c α :=
  zero_lt_one.trans_le (one_le_mumfordGapThreshold θ c α)

private lemma c_le_half_gap_mul_threshold_sq {θ c α : ℝ} (hα : 2 * θ < α) :
    c ≤ (α - 2 * θ) / 2 * mumfordGapThreshold θ c α ^ 2 := by
  let δ : ℝ := (α - 2 * θ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hα)
  let s : ℝ := Real.sqrt (max 0 c / δ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = max 0 c / δ := Real.sq_sqrt (div_nonneg (le_max_left 0 c) hδ.le)
  have hdef : mumfordGapThreshold θ c α = s + 1 := rfl
  have hsq : max 0 c / δ ≤ mumfordGapThreshold θ c α ^ 2 := by rw [hdef, ← hs_sq]; nlinarith
  have hmul : max 0 c ≤ δ * mumfordGapThreshold θ c α ^ 2 := by
    simpa [mul_div_cancel₀ _ hδ.ne'] using mul_le_mul_of_nonneg_left hsq hδ.le
  exact (le_max_right 0 c).trans hmul

end ConeGapConstants

section NormGapGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- **Exponential Norm Growth from a Pairwise Gap**. Let `F : Finset E` be nonempty with `0 ≤ ρ`
and `R₀ ≤ r`. If every `x ∈ F` satisfies `r ≤ ‖x‖ ∧ ‖x‖ ≤ B`, and every distinct pair `x, y ∈ F`
with `R₀ ≤ ‖x‖ ≤ ‖y‖` satisfies `ρ * ‖x‖ ≤ ‖y‖`, then `ρ ^ (F.card - 1) * r ≤ B`. -/
theorem pow_card_sub_one_mul_le_of_norm_gap {F : Finset E} {R₀ ρ r B : ℝ}
    (hF : F.Nonempty) (hρ : 0 ≤ ρ) (hrR : R₀ ≤ r)
    (hFB : ∀ x ∈ F, r ≤ ‖x‖ ∧ ‖x‖ ≤ B)
    (hgap : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → R₀ ≤ ‖x‖ → ‖x‖ ≤ ‖y‖ → ρ * ‖x‖ ≤ ‖y‖) :
    ρ ^ (F.card - 1) * r ≤ B := by
  classical
  suffices ∀ (n : ℕ) (G : Finset E) (M : ℝ), G.card = n → G.Nonempty →
      (∀ x ∈ G, r ≤ ‖x‖ ∧ ‖x‖ ≤ M) →
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → R₀ ≤ ‖x‖ → ‖x‖ ≤ ‖y‖ → ρ * ‖x‖ ≤ ‖y‖) →
      ρ ^ (n - 1) * r ≤ M from
    this F.card F B rfl hF hFB hgap
  intro n
  induction n with
  | zero =>
    intro G _ hcard hne
    exact False.elim ((Finset.card_pos.mpr hne).ne' hcard)
  | succ k ih =>
    intro G M hcard hne hGM hGgap
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨x, hx⟩ := hne
      simpa using (hGM x hx).1.trans (hGM x hx).2
    · obtain ⟨y, hy, hy_max⟩ := Finset.exists_max_image G (fun x ↦ ‖x‖) hne
      let G' : Finset E := G.erase y
      have hcard' : G'.card = k := by rw [Finset.card_erase_of_mem hy, hcard]; omega
      have hne' : G'.Nonempty := Finset.card_pos.mp (hcard' ▸ hk)
      obtain ⟨z, hz, hz_max⟩ := Finset.exists_max_image G' (fun x ↦ ‖x‖) hne'
      have hzG : z ∈ G := Finset.mem_of_mem_erase hz
      have hstep : ρ * ‖z‖ ≤ ‖y‖ :=
        hGgap z hzG y hy (Finset.ne_of_mem_erase hz) (hrR.trans (hGM z hzG).1) (hy_max z hzG)
      have hih : ρ ^ (k - 1) * r ≤ ‖z‖ :=
        ih G' ‖z‖ hcard' hne'
          (fun x hx ↦ ⟨(hGM x (Finset.mem_of_mem_erase hx)).1, hz_max x hx⟩)
          (fun x hx w hw ↦
            hGgap x (Finset.mem_of_mem_erase hx) w (Finset.mem_of_mem_erase hw))
      have hpow : ρ ^ k * r = ρ * (ρ ^ (k - 1) * r) := by
        have hk1 : k = k - 1 + 1 := by omega
        conv_lhs => rw [hk1, pow_succ']
        ring
      calc
        ρ ^ (k + 1 - 1) * r = ρ ^ k * r := by simp
        _ = ρ * (ρ ^ (k - 1) * r) := hpow
        _ ≤ ρ * ‖z‖ := mul_le_mul_of_nonneg_left hih hρ
        _ ≤ ‖y‖ := hstep
        _ ≤ M := (hGM y hy).2

private lemma finite_norm_sq_le_of_finite_norm_le {S : Set E}
    (hfin : ∀ R : ℝ, {x ∈ S | ‖x‖ ≤ R}.Finite) (B : ℝ) :
    {x ∈ S | ‖x‖ ^ 2 ≤ B}.Finite :=
  (hfin (Real.sqrt B)).subset fun x hx ↦
    ⟨hx.1, by rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hx.2⟩

end NormGapGrowth

section ConeGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic Norm-Ratio Bound in Narrow Cones**. For any distinct `x, y ∈ S` in a
`(θ, c)`-Mumford subset `S` with `0 < ‖x‖` and `α * (‖x‖ * ‖y‖) ≤ inner ℝ x y`, the ratio
`t = ‖y‖ / ‖x‖` satisfies `α * t ≤ θ * (t ^ 2 + 1) + c / ‖x‖ ^ 2`. -/
theorem IsMumfordSet.mul_div_norm_le {θ c α : ℝ} {S : Set E} (hS : IsMumfordSet θ c S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hx_pos : 0 < ‖x‖)
    (hinner : α * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    α * (‖y‖ / ‖x‖) ≤ θ * ((‖y‖ / ‖x‖) ^ 2 + 1) + c / ‖x‖ ^ 2 := by
  have hdiv := div_le_div_of_nonneg_right (hinner.trans (hS.inner_le hx hy hxy))
    (sq_pos_of_pos hx_pos).le
  have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'
  have hlhs : α * (‖x‖ * ‖y‖) / ‖x‖ ^ 2 = α * (‖y‖ / ‖x‖) := by field_simp
  have hrhs : (θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c) / ‖x‖ ^ 2 =
      θ * ((‖y‖ / ‖x‖) ^ 2 + 1) + c / ‖x‖ ^ 2 := by field_simp; ring
  rwa [hlhs, hrhs] at hdiv

/-- Ordered-norm form of the quadratic norm-ratio bound: when `0 < ‖x‖` and `‖x‖ ≤ ‖y‖`, the ratio
`t = ‖y‖ / ‖x‖` satisfies both `1 ≤ t` and `α * t ≤ θ * (t ^ 2 + 1) + c / ‖x‖ ^ 2`. -/
theorem IsMumfordSet.one_le_and_mul_div_norm_le {θ c α : ℝ} {S : Set E} (hS : IsMumfordSet θ c S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hx_pos : 0 < ‖x‖)
    (hxy_norm : ‖x‖ ≤ ‖y‖) (hinner : α * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    1 ≤ ‖y‖ / ‖x‖ ∧ α * (‖y‖ / ‖x‖) ≤ θ * ((‖y‖ / ‖x‖) ^ 2 + 1) + c / ‖x‖ ^ 2 :=
  ⟨(one_le_div hx_pos).mpr hxy_norm, hS.mul_div_norm_le hx hy hxy hx_pos hinner⟩

/-- **Mumford's Narrow-Cone Gap Principle (explicit constants)**. Let `S` be a `(θ, c)`-Mumford
subset with `0 ≤ θ` and `2 * θ < α`. For any distinct `x, y ∈ S` satisfying
`mumfordGapThreshold θ c α ≤ ‖x‖`, `‖x‖ ≤ ‖y‖`, and `α * (‖x‖ * ‖y‖) ≤ inner ℝ x y`, one has
`mumfordGapFactor θ α * ‖x‖ ≤ ‖y‖`. -/
theorem IsMumfordSet.mumfordGapFactor_mul_norm_le {θ c α : ℝ} {S : Set E}
    (hS : IsMumfordSet θ c S) (hθ : 0 ≤ θ) (hα : 2 * θ < α)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxR : mumfordGapThreshold θ c α ≤ ‖x‖) (hxy_norm : ‖x‖ ≤ ‖y‖)
    (hinner : α * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    mumfordGapFactor θ α * ‖x‖ ≤ ‖y‖ := by
  have hR₀ : 0 < mumfordGapThreshold θ c α := mumfordGapThreshold_pos θ c α
  have hx_pos : 0 < ‖x‖ := hR₀.trans_le hxR
  have hy_pos : 0 < ‖y‖ := hx_pos.trans_le hxy_norm
  have hle : α * (‖x‖ * ‖y‖) ≤ θ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + c :=
    hinner.trans (hS.inner_le hx hy hxy)
  have hRsq : mumfordGapThreshold θ c α ^ 2 ≤ ‖x‖ * ‖y‖ := by
    simpa [sq] using mul_le_mul hxR (hxR.trans hxy_norm) hR₀.le hx_pos.le
  have hc : c ≤ (α - 2 * θ) / 2 * (‖x‖ * ‖y‖) :=
    (c_le_half_gap_mul_threshold_sq hα).trans (mul_le_mul_of_nonneg_left hRsq (by linarith))
  have hxsq_le : ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    simpa [sq] using mul_le_mul_of_nonneg_left hxy_norm hx_pos.le
  have hquad : (θ + (α - 2 * θ) / 2) * (‖x‖ * ‖y‖) ≤ θ * ‖y‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hxsq_le (‖y‖ ^ 2)) hθ]
  have hlin : (θ + (α - 2 * θ) / 2) * ‖x‖ ≤ θ * ‖y‖ := by nlinarith
  by_cases h0 : θ = 0
  · subst h0; exfalso; nlinarith
  · rw [mumfordGapFactor_of_ne_zero h0]
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    have hrew : (1 + (α - 2 * θ) / (2 * θ)) * θ = θ + (α - 2 * θ) / 2 := by field_simp
    nlinarith

/-- Equal-norm exclusion in narrow cones: if `S` is a `(θ, c)`-Mumford subset with `0 ≤ θ` and
`2 * θ < α`, no two distinct `α`-aligned points `x, y ∈ S` with `mumfordGapThreshold θ c α ≤ ‖x‖`
can have equal norm. -/
theorem IsMumfordSet.norm_ne_norm {θ c α : ℝ} {S : Set E}
    (hS : IsMumfordSet θ c S) (hθ : 0 ≤ θ) (hα : 2 * θ < α)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxR : mumfordGapThreshold θ c α ≤ ‖x‖)
    (hinner : α * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    ‖x‖ ≠ ‖y‖ := by
  intro heq
  have hgap := hS.mumfordGapFactor_mul_norm_le hθ hα hx hy hxy hxR heq.le hinner
  nlinarith [(mumfordGapThreshold_pos θ c α).trans_le hxR, one_lt_mumfordGapFactor hθ hα]

/-- **Mumford's Narrow-Cone Gap Principle (uniform existential form)**. For `0 ≤ θ`, `2 * θ < α`,
and `c : ℝ`, there exist constants `R₀ > 0` and `ρ > 1` (depending only on `θ`, `c`, `α`) such that
every `(θ, c)`-Mumford subset `S ⊆ E` satisfies `ρ * ‖x‖ ≤ ‖y‖` for all distinct `x, y ∈ S` with
`R₀ ≤ ‖x‖ ≤ ‖y‖` and `α * (‖x‖ * ‖y‖) ≤ inner ℝ x y`. -/
theorem exists_norm_gap_of_lt {θ α : ℝ} (hθ : 0 ≤ θ) (hα : 2 * θ < α) (c : ℝ) :
    ∃ R₀ > 0, ∃ ρ > 1, ∀ (S : Set E), IsMumfordSet θ c S →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R₀ ≤ ‖x‖ → ‖x‖ ≤ ‖y‖ →
        α * (‖x‖ * ‖y‖) ≤ inner ℝ x y → ρ * ‖x‖ ≤ ‖y‖ :=
  ⟨mumfordGapThreshold θ c α, mumfordGapThreshold_pos θ c α,
    mumfordGapFactor θ α, one_lt_mumfordGapFactor hθ hα,
    fun _ hS _ hx _ hy hxy hxR hxy_norm hinner ↦
      hS.mumfordGapFactor_mul_norm_le hθ hα hx hy hxy hxR hxy_norm hinner⟩

/-- Existential narrow-cone norm-gap and equal-norm exclusion theorem for a `(θ, c)`-Mumford
subset `S` when `0 ≤ θ` and `2 * θ < α`. -/
theorem IsMumfordSet.exists_norm_gap {θ c α : ℝ} {S : Set E}
    (hS : IsMumfordSet θ c S) (hθ : 0 ≤ θ) (hα : 2 * θ < α) :
    ∃ R₀ > 0, ∃ ρ > 1,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R₀ ≤ ‖x‖ → ‖x‖ ≤ ‖y‖ →
        α * (‖x‖ * ‖y‖) ≤ inner ℝ x y → ρ * ‖x‖ ≤ ‖y‖) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R₀ ≤ ‖x‖ →
        α * (‖x‖ * ‖y‖) ≤ inner ℝ x y → ‖x‖ ≠ ‖y‖) :=
  ⟨mumfordGapThreshold θ c α, mumfordGapThreshold_pos θ c α,
    mumfordGapFactor θ α, one_lt_mumfordGapFactor hθ hα,
    fun _ hx _ hy hxy hxR hxy_norm hinner ↦
      hS.mumfordGapFactor_mul_norm_le hθ hα hx hy hxy hxR hxy_norm hinner,
    fun _ hx _ hy hxy hxR hinner ↦
      hS.norm_ne_norm hθ hα hx hy hxy hxR hinner⟩

/-- **Exponential Norm Growth in Narrow Cones**. Let `S` be a `(θ, c)`-Mumford subset with
`0 ≤ θ` and `2 * θ < α`, and let `F : Finset E` be nonempty with `↑F ⊆ S`. If
`mumfordGapThreshold θ c α ≤ r`, every `x ∈ F` satisfies `r ≤ ‖x‖ ∧ ‖x‖ ≤ B`, and every distinct
pair `x, y ∈ F` satisfies `α * (‖x‖ * ‖y‖) ≤ inner ℝ x y`, then
`mumfordGapFactor θ α ^ (F.card - 1) * r ≤ B`. -/
theorem IsMumfordSet.mumfordGapFactor_pow_card_sub_one_mul_le {θ c α r B : ℝ} {S : Set E}
    (hS : IsMumfordSet θ c S) (hθ : 0 ≤ θ) (hα : 2 * θ < α) {F : Finset E}
    (hF : F.Nonempty) (hFS : (F : Set E) ⊆ S) (hr : mumfordGapThreshold θ c α ≤ r)
    (hFB : ∀ x ∈ F, r ≤ ‖x‖ ∧ ‖x‖ ≤ B)
    (hcone : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → α * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    mumfordGapFactor θ α ^ (F.card - 1) * r ≤ B :=
  pow_card_sub_one_mul_le_of_norm_gap hF (mumfordGapFactor_pos hθ hα).le hr hFB
    fun x hx y hy hxy hxR hxy_norm ↦
      hS.mumfordGapFactor_mul_norm_le hθ hα (hFS hx) (hFS hy) hxy hxR hxy_norm (hcone x hx y hy hxy)

end ConeGap

/-! ### Finite narrow-cone cover in finite dimension (`\label{lem:fm-finite-cone-cover}`) -/

section FiniteConeCover

/-- **Finite Narrow-Cone Cover of a Finite-Dimensional Euclidean Space**. For any
finite-dimensional real inner product space `E` and any aperture `α < 1`, there exist `N : ℕ` and a
family of subsets `C : Fin N → Set E` covering `{x : E | x ≠ 0}` such that every `i : Fin N` and
all `x, y ∈ C i` satisfy `α * (‖x‖ * ‖y‖) ≤ inner ℝ x y`. -/
theorem exists_finite_cone_cover (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ} (hα : α < 1) :
    ∃ (N : ℕ) (C : Fin N → Set E),
      {x : E | x ≠ 0} ⊆ ⋃ i : Fin N, C i ∧
        ∀ i : Fin N, ∀ x ∈ C i, ∀ y ∈ C i, α * (‖x‖ * ‖y‖) ≤ inner ℝ x y := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let r : ℝ := Real.sqrt (2 * (1 - α))
  have hr_arg : 0 < 2 * (1 - α) := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg
  have hr_sq : r ^ 2 = 2 * (1 - α) := Real.sq_sqrt hr_arg.le
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun u : E ↦ Metric.ball u (r / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos hr_pos)⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, fun i ↦ {x : E | x ≠ 0 ∧ ‖(‖x‖⁻¹ • x) - (e i : E)‖ < r / 2}, ?_, ?_⟩
  · intro x hx
    have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hcov := ht (by simp [hunit] : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1)
    rw [Set.mem_iUnion₂] at hcov
    obtain ⟨u, hu_mem, hu_ball⟩ := hcov
    rw [Metric.mem_ball, dist_eq_norm] at hu_ball
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨u, hu_mem⟩, hx, by simpa using hu_ball⟩
  · rintro i x ⟨hx0, hxC⟩ y ⟨hy0, hyC⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let xhat : E := ‖x‖⁻¹ • x
    let yhat : E := ‖y‖⁻¹ • y
    have hxhat : ‖xhat‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
    have hyhat : ‖yhat‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hy_pos.ne']
    have hdiff : ‖xhat - yhat‖ < r :=
      calc
        ‖xhat - yhat‖ = ‖(xhat - (e i : E)) - (yhat - (e i : E))‖ := by abel_nf
        _ ≤ ‖xhat - (e i : E)‖ + ‖yhat - (e i : E)‖ := norm_sub_le _ _
        _ < r / 2 + r / 2 := add_lt_add hxC hyC
        _ = r := add_halves r
    have hdiff_sq : ‖xhat - yhat‖ ^ 2 < 2 * (1 - α) := by nlinarith [norm_nonneg (xhat - yhat)]
    have hsub_sq : ‖xhat - yhat‖ ^ 2 = 2 - 2 * inner ℝ xhat yhat := by
      rw [norm_sub_sq_real, hxhat, hyhat]; ring
    have hinner_unit : α ≤ ‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y) := by
      rw [← real_inner_smul_right, ← real_inner_smul_left]; linarith
    have hmul := mul_le_mul_of_nonneg_right hinner_unit (mul_pos hx_pos hy_pos).le
    have hrhs : ‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y) * (‖x‖ * ‖y‖) = inner ℝ x y := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rwa [hrhs] at hmul

end FiniteConeCover

/-! ### Mumford's logarithmic counting theorem (`\label{thm:fm-mumford-counting}`(1)) -/

section MumfordCounting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mumford's Logarithmic Counting Theorem (`Finset.card` form)**. In a finite-dimensional real
inner product space `E`, if `0 ≤ θ`, `θ < 1 / 2`, and `S ⊆ E` is a `(θ, c)`-Mumford subset such
that `hfin B : {x ∈ S | ‖x‖ ^ 2 ≤ B}.Finite` for every `B : ℝ`, there exist constants `A ≥ 0` and
`D ≥ 0` such that `((hfin B).toFinset.card : ℝ) ≤ A * Real.log B + D` for all `B ≥ 1`. -/
theorem IsMumfordSet.exists_card_toFinset_norm_sq_le_log [FiniteDimensional ℝ E]
    {θ c : ℝ} {S : Set E} (hS : IsMumfordSet θ c S) (hθ₀ : 0 ≤ θ) (hθ : θ < 1 / 2)
    (hfin : ∀ B : ℝ, {x ∈ S | ‖x‖ ^ 2 ≤ B}.Finite) :
    ∃ A ≥ 0, ∃ D ≥ 0, ∀ B : ℝ, 1 ≤ B →
      ((hfin B).toFinset.card : ℝ) ≤ A * Real.log B + D := by
  classical
  let α : ℝ := (2 * θ + 1) / 2
  have hα_def : α = (2 * θ + 1) / 2 := rfl
  have hα_gt : 2 * θ < α := by linarith
  have hα_lt : α < 1 := by linarith
  let R₀ : ℝ := mumfordGapThreshold θ c α
  let ρ : ℝ := mumfordGapFactor θ α
  have hR₀ : 0 < R₀ := mumfordGapThreshold_pos θ c α
  have hρ : 1 < ρ := one_lt_mumfordGapFactor hθ₀ hα_gt
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  obtain ⟨N, C, hcover, hcone⟩ := exists_finite_cone_cover E hα_lt
  have hsmall_fin : {x ∈ S | ‖x‖ < R₀}.Finite :=
    (hfin (R₀ ^ 2)).subset fun x ⟨hxS, hxR⟩ ↦ ⟨hxS, by nlinarith [norm_nonneg x]⟩
  let M₀ : ℕ := hsmall_fin.toFinset.card
  let A : ℝ := (N : ℝ) / (2 * Real.log ρ)
  let D : ℝ := (M₀ : ℝ) + (N : ℝ) * (1 + |Real.log R₀| / Real.log ρ)
  refine ⟨A, by positivity, D, by positivity, fun B hB ↦ ?_⟩
  let Fall : Finset E := (hfin B).toFinset
  let F : Fin N → Finset E := fun i ↦ Fall.filter fun x ↦ R₀ ≤ ‖x‖ ∧ x ∈ C i
  have hsub : Fall ⊆ hsmall_fin.toFinset ∪ Finset.univ.biUnion F := by
    intro x hx
    have hx_mem : x ∈ S ∧ ‖x‖ ^ 2 ≤ B := (hfin B).mem_toFinset.mp hx
    by_cases hxlt : ‖x‖ < R₀
    · exact Finset.mem_union_left _ (hsmall_fin.mem_toFinset.mpr ⟨hx_mem.1, hxlt⟩)
    · push Not at hxlt
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxlt; linarith
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx0)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hxlt, hi⟩⟩)
  have hcard_real : (Fall.card : ℝ) ≤ (M₀ : ℝ) + ∑ i : Fin N, ((F i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le M₀))
  have hcone_bound : ∀ i : Fin N,
      ((F i).card : ℝ) ≤ Real.log B / (2 * Real.log ρ) + (1 + |Real.log R₀| / Real.log ρ) := by
    intro i
    by_cases hFi : (F i).Nonempty
    · have hFS : (F i : Set E) ⊆ S := fun x hx ↦
        ((hfin B).mem_toFinset.mp (Finset.mem_of_mem_filter x hx)).1
      have hFB : ∀ x ∈ F i, R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt B := by
        intro x hx
        obtain ⟨hxAll, hxR, -⟩ := Finset.mem_filter.mp hx
        refine ⟨hxR, ?_⟩
        rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt ((hfin B).mem_toFinset.mp hxAll).2
      have hFcone : ∀ x ∈ F i, ∀ y ∈ F i, x ≠ y → α * (‖x‖ * ‖y‖) ≤ inner ℝ x y :=
        fun x hx y hy _ ↦ hcone i x (Finset.mem_filter.mp hx).2.2 y (Finset.mem_filter.mp hy).2.2
      have hpow : ρ ^ ((F i).card - 1) * R₀ ≤ Real.sqrt B :=
        hS.mumfordGapFactor_pow_card_sub_one_mul_le hθ₀ hα_gt hFi hFS le_rfl hFB hFcone
      have hlog := Real.log_le_log (mul_pos (pow_pos hρ_pos _) hR₀) hpow
      rw [Real.log_mul (pow_pos hρ_pos _).ne' hR₀.ne', Real.log_pow,
        Real.log_sqrt (zero_le_one.trans hB), Nat.cast_sub (Finset.card_pos.mpr hFi),
        Nat.cast_one] at hlog
      have hdiv : ((F i).card : ℝ) - 1 ≤ (Real.log B / 2 - Real.log R₀) / Real.log ρ :=
        (le_div_iff₀ hlogρ).mpr (by linarith)
      have habs : -Real.log R₀ / Real.log ρ ≤ |Real.log R₀| / Real.log ρ :=
        div_le_div_of_nonneg_right (neg_le_abs _) hlogρ.le
      have hrew : (Real.log B / 2 - Real.log R₀) / Real.log ρ =
          Real.log B / (2 * Real.log ρ) + (-Real.log R₀ / Real.log ρ) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hFi
      rw [hFi, Finset.card_empty, Nat.cast_zero]
      have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
      positivity
  have hsum : ∑ i : Fin N, ((F i).card : ℝ) ≤
      (N : ℝ) * (Real.log B / (2 * Real.log ρ) + (1 + |Real.log R₀| / Real.log ρ)) := by
    calc
      ∑ i : Fin N, ((F i).card : ℝ)
        ≤ ∑ _i : Fin N, (Real.log B / (2 * Real.log ρ) + (1 + |Real.log R₀| / Real.log ρ)) :=
          Finset.sum_le_sum fun i _ ↦ hcone_bound i
      _ = (N : ℝ) * (Real.log B / (2 * Real.log ρ) + (1 + |Real.log R₀| / Real.log ρ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0_eq : (M₀ : ℝ) +
      (N : ℝ) * (Real.log B / (2 * Real.log ρ) + (1 + |Real.log R₀| / Real.log ρ)) =
      (N : ℝ) / (2 * Real.log ρ) * Real.log B +
        ((M₀ : ℝ) + (N : ℝ) * (1 + |Real.log R₀| / Real.log ρ)) := by ring
  change ((Fall.card : ℝ) ≤ (N : ℝ) / (2 * Real.log ρ) * Real.log B +
    ((M₀ : ℝ) + (N : ℝ) * (1 + |Real.log R₀| / Real.log ρ)))
  linarith

/-- **Mumford's Logarithmic Counting Theorem (`Nat.card` form)**. In a finite-dimensional real
inner product space `E`, if `0 ≤ θ`, `θ < 1 / 2`, and `S ⊆ E` is a `(θ, c)`-Mumford subset whose
norm sublevel sets `{x ∈ S | ‖x‖ ≤ R}` are finite for every `R : ℝ`, there exist constants `A ≥ 0`
and `D ≥ 0` such that for every `B ≥ 1`, `{x ∈ S | ‖x‖ ^ 2 ≤ B}` is finite and
`(Nat.card {x : E // x ∈ S ∧ ‖x‖ ^ 2 ≤ B} : ℝ) ≤ A * Real.log B + D`. -/
theorem IsMumfordSet.exists_natCard_norm_sq_le_log [FiniteDimensional ℝ E]
    {θ c : ℝ} {S : Set E} (hS : IsMumfordSet θ c S) (hθ₀ : 0 ≤ θ) (hθ : θ < 1 / 2)
    (hfin : ∀ R : ℝ, {x ∈ S | ‖x‖ ≤ R}.Finite) :
    ∃ A ≥ 0, ∃ D ≥ 0, ∀ B : ℝ, 1 ≤ B →
      {x ∈ S | ‖x‖ ^ 2 ≤ B}.Finite ∧
        (Nat.card {x : E // x ∈ S ∧ ‖x‖ ^ 2 ≤ B} : ℝ) ≤ A * Real.log B + D := by
  have hfin_sq : ∀ B : ℝ, {x ∈ S | ‖x‖ ^ 2 ≤ B}.Finite :=
    finite_norm_sq_le_of_finite_norm_le hfin
  obtain ⟨A, hA, D, hD, hbound⟩ := hS.exists_card_toFinset_norm_sq_le_log hθ₀ hθ hfin_sq
  refine ⟨A, hA, D, hD, fun B hB ↦ ⟨hfin_sq B, ?_⟩⟩
  have hcard : Nat.card {x : E // x ∈ S ∧ ‖x‖ ^ 2 ≤ B} = (hfin_sq B).toFinset.card :=
    Nat.card_eq_card_finite_toFinset (hfin_sq B)
  rw [hcard]
  exact hbound B hB

end MumfordCounting

/-! ### Critical-exponent sharpness and witnesses (`\label{thm:fm-mumford-counting}`(2)–(3)) -/

section EuclideanSharpness

private lemma four_pow_smul_injective :
    Function.Injective
      (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  fun _ _ hmn ↦
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)).injective
      (smul_left_injective ℝ (by simp) hmn)

/-- In `EuclideanSpace ℝ (Fin 2)`, the geometric progression
`S₁ = Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single 0 1)` is a `(1 / 4, 0)`-Mumford
subset. -/
theorem isMumfordSet_range_four_pow_smul :
    IsMumfordSet (1 / 4) 0
      (Set.range fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hxy
  dsimp only at hxy ⊢
  have hmn : m ≠ n := by rintro rfl; exact hxy rfl
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs, one_pow, mul_one, sq_abs]
  have key : ∀ a b : ℕ, a < b →
      4 * ((4 : ℝ) ^ a * (4 : ℝ) ^ b) ≤ ((4 : ℝ) ^ a) ^ 2 + ((4 : ℝ) ^ b) ^ 2 := by
    intro a b hab
    have hpow : (4 : ℝ) ^ (a + b + 1) ≤ (4 : ℝ) ^ (2 * b) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
    have hlhs : (4 : ℝ) ^ (a + b + 1) = 4 * ((4 : ℝ) ^ a * (4 : ℝ) ^ b) := by ring
    have hrhs : (4 : ℝ) ^ (2 * b) = ((4 : ℝ) ^ b) ^ 2 := by ring
    linarith [sq_nonneg ((4 : ℝ) ^ a)]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · linarith [key m n hlt]
  · linarith [key n m hgt]

/-- The geometric progression `Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single 0 1)` in
`EuclideanSpace ℝ (Fin 2)` is infinite. -/
theorem infinite_range_four_pow_smul :
    (Set.range fun n : ℕ ↦
      (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).Infinite :=
  Set.infinite_range_of_injective four_pow_smul_injective

/-- Every norm sublevel set of `Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single 0 1)` in
`EuclideanSpace ℝ (Fin 2)` is finite. -/
theorem finite_norm_le_range_four_pow_smul (R : ℝ) :
    {x ∈ Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) |
      ‖x‖ ≤ R}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
  refine ((Set.finite_Iic M).image
    (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hle⟩
  refine ⟨n, ?_, rfl⟩
  dsimp only at hle
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hle
  have hn_lt_pow : (n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  exact (Nat.cast_lt.mp ((hn_lt_pow.trans hle).trans_lt ((le_max_left R 0).trans_lt hM))).le

/-- Exact logarithmic sublevel count for the `(1 / 4, 0)`-Mumford geometric progression
`S₁ = Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single 0 1)`: at `B = 16 ^ m`, the
squared-norm sublevel set has cardinality `m + 1`. -/
theorem natCard_range_four_pow_smul_norm_sq_le (m : ℕ) :
    Nat.card {x : EuclideanSpace ℝ (Fin 2) //
      x ∈ Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
        ‖x‖ ^ 2 ≤ (16 : ℝ) ^ m} = m + 1 := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hf_sq : ∀ n : ℕ, ‖f n‖ ^ 2 = (16 : ℝ) ^ n := fun n ↦ by
    dsimp only [f]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
      pow_right_comm (4 : ℝ) n 2]
    norm_num
  let φ : Fin (m + 1) →
      {x : EuclideanSpace ℝ (Fin 2) // x ∈ Set.range f ∧ ‖x‖ ^ 2 ≤ (16 : ℝ) ^ m} :=
    fun i ↦ ⟨f i.1, ⟨i.1, rfl⟩, by
      rw [hf_sq]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.lt_succ_iff.mp i.2)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ Fin.ext (four_pow_smul_injective (congrArg Subtype.val hij)), ?_⟩
    rintro ⟨_, ⟨n, rfl⟩, hle⟩
    rw [hf_sq] at hle
    exact ⟨⟨n, Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 16)).mp hle)⟩,
      rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin]

/-- **Sharpness of Logarithmic Growth at `θ = 1 / 4`**. In `EuclideanSpace ℝ (Fin 2)`, the subset
`S₁ = Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single 0 1)` is an infinite
`(1 / 4, 0)`-Mumford subset with finite norm sublevel sets and exact count
`Nat.card {x // x ∈ S₁ ∧ ‖x‖ ^ 2 ≤ 16 ^ m} = m + 1` for every `m : ℕ`. -/
theorem mumford_counting_sharp_quarter :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := Set.range fun n : ℕ ↦ (4 : ℝ) ^ n • e₀
    IsMumfordSet (1 / 4) 0 S₁ ∧
      S₁.Infinite ∧
      (∀ R : ℝ, {x ∈ S₁ | ‖x‖ ≤ R}.Finite) ∧
      ∀ m : ℕ,
        Nat.card {x : EuclideanSpace ℝ (Fin 2) // x ∈ S₁ ∧ ‖x‖ ^ 2 ≤ (16 : ℝ) ^ m} = m + 1 :=
  ⟨isMumfordSet_range_four_pow_smul, infinite_range_four_pow_smul,
    finite_norm_le_range_four_pow_smul, natCard_range_four_pow_smul_norm_sq_le⟩

/-- In `EuclideanSpace ℝ (Fin 2)`, the arithmetic progression
`S₂ = Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single 0 1)` is a `(1 / 2, 0)`-Mumford
subset. -/
theorem isMumfordSet_range_natCast_smul :
    IsMumfordSet (1 / 2) 0
      (Set.range fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
  dsimp only
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs, one_pow, mul_one, sq_abs]
  nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]

/-- Every norm sublevel set of `Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single 0 1)` in
`EuclideanSpace ℝ (Fin 2)` is finite. -/
theorem finite_norm_le_range_natCast_smul (R : ℝ) :
    {x ∈ Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) |
      ‖x‖ ≤ R}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
  refine ((Set.finite_Iic M).image
    (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hle⟩
  refine ⟨n, ?_, rfl⟩
  dsimp only at hle
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)] at hle
  exact (Nat.cast_lt.mp (hle.trans_lt ((le_max_left R 0).trans_lt hM))).le

private lemma natCard_range_natCast_smul_norm_sq_le (k : ℕ) :
    Nat.card {x : EuclideanSpace ℝ (Fin 2) //
      x ∈ Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
        ‖x‖ ^ 2 ≤ (k : ℝ) ^ 2} = k + 1 := by
  let g : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hg_sq : ∀ n : ℕ, ‖g n‖ ^ 2 = (n : ℝ) ^ 2 := fun n ↦ by
    dsimp only [g]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  let φ : Fin (k + 1) →
      {x : EuclideanSpace ℝ (Fin 2) // x ∈ Set.range g ∧ ‖x‖ ^ 2 ≤ (k : ℝ) ^ 2} :=
    fun i ↦ ⟨g i.1, ⟨i.1, rfl⟩, by
      rw [hg_sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)) 2⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ Fin.ext
      (Nat.cast_injective (smul_left_injective ℝ (by simp) (congrArg Subtype.val hij))), ?_⟩
    rintro ⟨_, ⟨n, rfl⟩, hle⟩
    rw [hg_sq] at hle
    have hnk_real : (n : ℝ) ≤ (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    exact ⟨⟨n, Nat.lt_succ_of_le (Nat.cast_le.mp hnk_real)⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin]

/-- Failure of `O(log B)` counting at the critical elliptic threshold `θ = 1 / 2`: for
`S₂ = Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single 0 1)`, no real constants `A, D`
satisfy `Nat.card {x // x ∈ S₂ ∧ ‖x‖ ^ 2 ≤ B} ≤ A * Real.log B + D` for all `B ≥ 1`. -/
theorem not_exists_natCard_range_natCast_smul_le_log :
    ¬ ∃ A D : ℝ, ∀ B : ℝ, 1 ≤ B →
      (Nat.card {x : EuclideanSpace ℝ (Fin 2) //
        x ∈ Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
          ‖x‖ ^ 2 ≤ B} : ℝ) ≤ A * Real.log B + D := by
  rintro ⟨A, D, hAD⟩
  let A' : ℝ := max A 0
  let D' : ℝ := max D 0
  have hA'_nonneg : 0 ≤ A' := le_max_right A 0
  have hD'_nonneg : 0 ≤ D' := le_max_right D 0
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 * A' + D' + 1) 1)
  have hm1_real : (1 : ℝ) < (m : ℝ) := (le_max_right _ 1).trans_lt hm
  have hm_big : 4 * A' + D' + 1 < (m : ℝ) := (le_max_left _ 1).trans_lt hm
  let k : ℕ := m ^ 2
  have hk_cast_val : (k : ℝ) = (m : ℝ) ^ 2 := Nat.cast_pow m 2
  have hB1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by rw [hk_cast_val]; nlinarith
    nlinarith
  have hspec := hAD ((k : ℝ) ^ 2) hB1
  rw [natCard_range_natCast_smul_norm_sq_le k] at hspec
  have hlogB : Real.log ((k : ℝ) ^ 2) = 4 * Real.log (m : ℝ) := by
    have hk_eq : ((k : ℝ) ^ 2) = (m : ℝ) ^ 4 := by rw [hk_cast_val]; ring
    rw [hk_eq, Real.log_pow]; norm_num
  have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (zero_lt_one.trans hm1_real)
  have hA_le : A * Real.log ((k : ℝ) ^ 2) + D ≤ 4 * A' * (m : ℝ) + D' := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.log_nonneg hB1)
    have h2 : A' * Real.log ((k : ℝ) ^ 2) ≤ A' * (4 * (m : ℝ)) := by
      rw [hlogB]; exact mul_le_mul_of_nonneg_left (by linarith) hA'_nonneg
    linarith [le_max_left D 0]
  have hk_succ_cast : ((k + 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_one, hk_cast_val]
  rw [hk_succ_cast] at hspec
  nlinarith

/-- **Breakdown at the Critical Elliptic Threshold `θ = 1 / 2`**. In `EuclideanSpace ℝ (Fin 2)`,
`S₂ = Set.range (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single 0 1)` is a `(1 / 2, 0)`-Mumford subset
with finite norm sublevel sets whose sublevel counts cannot be bounded by `A * Real.log B + D`. -/
theorem mumford_counting_breakdown_half :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := Set.range fun n : ℕ ↦ (n : ℝ) • e₀
    IsMumfordSet (1 / 2) 0 S₂ ∧
      (∀ R : ℝ, {x ∈ S₂ | ‖x‖ ≤ R}.Finite) ∧
      ¬ ∃ A D : ℝ, ∀ B : ℝ, 1 ≤ B →
        (Nat.card {x : EuclideanSpace ℝ (Fin 2) // x ∈ S₂ ∧ ‖x‖ ^ 2 ≤ B} : ℝ) ≤
          A * Real.log B + D :=
  ⟨isMumfordSet_range_natCast_smul, finite_norm_le_range_natCast_smul,
    not_exists_natCard_range_natCast_smul_le_log⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `IsMumfordSet (1 / 4) 0` on
`EuclideanSpace ℝ (Fin 2)` (realized by an infinite subset). -/
theorem exists_isMumfordSet_euclideanSpace_fin_two :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsMumfordSet (1 / 4) 0 S :=
  ⟨_, isMumfordSet_range_four_pow_smul⟩

/-- Explicit negative witness on `EuclideanSpace ℝ (Fin 2)`: the two-point colinear pair
`{e₀, 2 • e₀}` is not a `(1 / 4, 0)`-Mumford subset since `⟨e₀, 2 • e₀⟩ = 2 > 5 / 4`. -/
theorem not_isMumfordSet_quarter_pair_euclideanSpace :
    ¬ IsMumfordSet (1 / 4) 0
      ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hS
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hne : e₀ ≠ (2 : ℝ) • e₀ := fun heq ↦ by
    have h12 : (1 : ℝ) = 2 :=
      smul_left_injective ℝ (m := e₀) (by simp [e₀]) (by simpa using heq)
    norm_num at h12
  have hle := hS.inner_le (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hne
  have hnorm1 : ‖e₀‖ = 1 := by simp [e₀]
  have hinner : inner ℝ e₀ ((2 : ℝ) • e₀) = 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm1]; norm_num
  have hnorm2 : ‖(2 : ℝ) • e₀‖ = 2 := by rw [norm_smul, hnorm1]; norm_num
  rw [hinner, hnorm1, hnorm2] at hle
  norm_num at hle

/-- Negative `[Nontrivial]` non-tautology witness for `IsMumfordSet (1 / 4) 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isMumfordSet_euclideanSpace_fin_two :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsMumfordSet (1 / 4) 0 S :=
  ⟨_, not_isMumfordSet_quarter_pair_euclideanSpace⟩

end EuclideanSharpness

end Height
