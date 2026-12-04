module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parabolic Spacetime Geometry, Spines, Covering, and Density Drop

Reusable parabolic spacetime geometry, spacetime spines, quantitative parabolic tube covering,
and upper-semicontinuous density-drop infrastructure on `E × ℝ` (`namespace MeasureTheory`).

For a real normed space `E`, spacetime points `X = (x, t) : E × ℝ` carry the parabolic cylinder
`parabolicBall X r = B(x, r) × (t - r², t + r²)`, parabolic distance
`parabolicDist X Y = max ‖x - y‖ √|t - s|`, parabolic dilation
`parabolicDil c (x, t) = (c • x, c² t)`, and parabolic `r`-tube `parabolicTube r S`.
For a finite-dimensional real inner product space `E`, spacetime spines are subsets of the form
`W × {0}` (purely spatial, parabolic dimension `dim W`) or `W × ℝ` (static, parabolic dimension
`dim W + 2`). The Cheeger–Haslhofer–Naber parabolic covering theorem covers any nonempty subset
of `parabolicTube γ P ∩ parabolicBall (0, 0) 1` (`0 < γ < 1`) by `K ≤ C γ^{-parabolicSpineDim P}`
parabolic `γ`-balls centered in the set, with `C ≥ 1` depending only on `dim E`. Finally, a
general topological lemma shows that an upper-semicontinuous `WithBot ℝ`-valued density function
with a `[1, ∞)` gap and uniform local liminf drop `η₀ > 0` attains `⊥` on an open dense set.

## Main declarations
- `MeasureTheory.parabolicBall`, `MeasureTheory.parabolicBall_def`,
  `MeasureTheory.mem_parabolicBall_iff`, `MeasureTheory.isOpen_parabolicBall`,
  `MeasureTheory.mem_parabolicBall_self`, `MeasureTheory.mem_parabolicBall_comm`,
  `MeasureTheory.parabolicBall_mono`, `MeasureTheory.parabolicBall_eq_empty_of_nonpos`,
  `MeasureTheory.parabolicBall_add`.
- `MeasureTheory.parabolicDist`, `MeasureTheory.parabolicDist_def`,
  `MeasureTheory.parabolicDist_nonneg`, `MeasureTheory.parabolicDist_self`,
  `MeasureTheory.parabolicDist_comm`, `MeasureTheory.parabolicDist_eq_zero`,
  `MeasureTheory.parabolicDist_triangle`, `MeasureTheory.parabolicDist_add_right`,
  `MeasureTheory.mem_parabolicBall_iff_parabolicDist_lt`.
- `MeasureTheory.parabolicDil`, `MeasureTheory.parabolicDil_def`,
  `MeasureTheory.parabolicDil_one`, `MeasureTheory.parabolicDil_mul`,
  `MeasureTheory.parabolicDil_add`, `MeasureTheory.parabolicDil_sub`,
  `MeasureTheory.parabolicDil_zero`, `MeasureTheory.zero_parabolicDil`,
  `MeasureTheory.parabolicDist_parabolicDil`, `MeasureTheory.image_parabolicDil_parabolicBall`.
- `MeasureTheory.parabolicTube`, `MeasureTheory.parabolicTube_def`,
  `MeasureTheory.mem_parabolicTube_iff`, `MeasureTheory.isOpen_parabolicTube`,
  `MeasureTheory.subset_parabolicTube`, `MeasureTheory.parabolicTube_mono`,
  `MeasureTheory.parabolicTube_union`, `MeasureTheory.iInter_parabolicTube_eq_closure`.
- `MeasureTheory.IsSpacetimeSpine`, `MeasureTheory.isSpacetimeSpine_def`,
  `MeasureTheory.isSpacetimeSpine_iff`, `MeasureTheory.isSpacetimeSpine_prod_zero`,
  `MeasureTheory.isSpacetimeSpine_prod_univ`, `MeasureTheory.IsSpacetimeSpine.zero_mem`,
  `MeasureTheory.IsSpacetimeSpine.isClosed`.
- `MeasureTheory.parabolicSpineDim`, `MeasureTheory.parabolicSpineDim_def`,
  `MeasureTheory.parabolicSpineDim_prod_zero`, `MeasureTheory.parabolicSpineDim_prod_univ`,
  `MeasureTheory.IsSpacetimeSpine.parabolicSpineDim_le`,
  `MeasureTheory.IsSpacetimeSpine.parabolicSpineDim_le_of_ne_univ`.
- `MeasureTheory.exists_parabolicBall_cover_of_subset_parabolicTube`.
- `MeasureTheory.isOpen_and_dense_eq_bot_of_usc_liminf_drop`.
-/

public section

open Filter Set Topology

namespace MeasureTheory

/-! ### Parabolic balls and tubular neighborhoods -/

section ParabolicBall

variable {E : Type*} [PseudoMetricSpace E]

/-- The open parabolic ball (cylinder) of radius `r` centered at `X = (x, t)` in `E × ℝ`:
`B(x, r) × (t - r², t + r²)`. -/
def parabolicBall (X : E × ℝ) (r : ℝ) : Set (E × ℝ) :=
  Metric.ball X.1 r ×ˢ Set.Ioo (X.2 - r ^ 2) (X.2 + r ^ 2)

/-- Definitional unfolding of `parabolicBall`. -/
theorem parabolicBall_def (X : E × ℝ) (r : ℝ) :
    parabolicBall X r = Metric.ball X.1 r ×ˢ Set.Ioo (X.2 - r ^ 2) (X.2 + r ^ 2) := by rfl

/-- Characterization of membership in `parabolicBall X r` via distance and time bounds. -/
@[simp, grind =]
theorem mem_parabolicBall_iff (X Y : E × ℝ) (r : ℝ) :
    Y ∈ parabolicBall X r ↔ dist Y.1 X.1 < r ∧ X.2 - r ^ 2 < Y.2 ∧ Y.2 < X.2 + r ^ 2 := by
  simp [parabolicBall, Set.mem_prod, Metric.mem_ball, Set.mem_Ioo]

/-- Every parabolic ball is open in the product topology on `E × ℝ`. -/
theorem isOpen_parabolicBall (X : E × ℝ) (r : ℝ) : IsOpen (parabolicBall X r) :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- A point belongs to any parabolic ball of positive radius centered at itself. -/
theorem mem_parabolicBall_self {X : E × ℝ} {r : ℝ} (hr : 0 < r) : X ∈ parabolicBall X r := by
  rw [mem_parabolicBall_iff]
  exact ⟨by simpa using hr, by linarith [sq_pos_of_pos hr], by linarith [sq_pos_of_pos hr]⟩

/-- Membership in a parabolic ball is symmetric between center and point. -/
theorem mem_parabolicBall_comm {X Y : E × ℝ} {r : ℝ} :
    Y ∈ parabolicBall X r ↔ X ∈ parabolicBall Y r := by
  simp only [mem_parabolicBall_iff, dist_comm]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Parabolic balls are monotone in the radius. -/
theorem parabolicBall_mono {X : E × ℝ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    parabolicBall X r₁ ⊆ parabolicBall X r₂ := fun Y hY ↦ by
  rw [mem_parabolicBall_iff] at hY ⊢
  have hr₁ : 0 < r₁ := lt_of_le_of_lt dist_nonneg hY.1
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  exact ⟨lt_of_lt_of_le hY.1 h, by linarith, by linarith⟩

/-- A parabolic ball of nonpositive radius is empty. -/
theorem parabolicBall_eq_empty_of_nonpos {X : E × ℝ} {r : ℝ} (hr : r ≤ 0) :
    parabolicBall X r = ∅ := by
  ext Y; simp only [mem_parabolicBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hdist ↦ False.elim (not_lt_of_ge (le_trans hr dist_nonneg) hdist)

/-- The parabolic `r`-tubular neighborhood of a spacetime set `S ⊆ E × ℝ`. -/
def parabolicTube (r : ℝ) (S : Set (E × ℝ)) : Set (E × ℝ) := ⋃ X ∈ S, parabolicBall X r

/-- Definitional unfolding of `parabolicTube`. -/
theorem parabolicTube_def (r : ℝ) (S : Set (E × ℝ)) :
    parabolicTube r S = ⋃ X ∈ S, parabolicBall X r := by rfl

/-- A point lies in `parabolicTube r S` iff it belongs to `parabolicBall X r` for some `X ∈ S`. -/
@[simp, grind =]
theorem mem_parabolicTube_iff (r : ℝ) (S : Set (E × ℝ)) (Y : E × ℝ) :
    Y ∈ parabolicTube r S ↔ ∃ X ∈ S, Y ∈ parabolicBall X r := by
  simp only [parabolicTube, Set.mem_iUnion, exists_prop]

/-- Every parabolic tubular neighborhood is open. -/
theorem isOpen_parabolicTube (r : ℝ) (S : Set (E × ℝ)) : IsOpen (parabolicTube r S) :=
  isOpen_biUnion fun X _ ↦ isOpen_parabolicBall X r

/-- Any set is contained in its parabolic `r`-tube for `0 < r`. -/
theorem subset_parabolicTube {r : ℝ} (hr : 0 < r) (S : Set (E × ℝ)) : S ⊆ parabolicTube r S :=
  fun X hX ↦ (mem_parabolicTube_iff r S X).2 ⟨X, hX, mem_parabolicBall_self hr⟩

/-- Parabolic tubular neighborhoods are monotone in both the radius and the set. -/
theorem parabolicTube_mono {r₁ r₂ : ℝ} {S₁ S₂ : Set (E × ℝ)} (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) :
    parabolicTube r₁ S₁ ⊆ parabolicTube r₂ S₂ := fun Y hY ↦ by
  rcases (mem_parabolicTube_iff _ _ _).1 hY with ⟨X, hX, hball⟩
  exact (mem_parabolicTube_iff _ _ _).2 ⟨X, hS hX, parabolicBall_mono hr hball⟩

/-- Parabolic tubular neighborhoods distribute over finite unions. -/
theorem parabolicTube_union (r : ℝ) (S₁ S₂ : Set (E × ℝ)) :
    parabolicTube r (S₁ ∪ S₂) = parabolicTube r S₁ ∪ parabolicTube r S₂ := by
  ext Y
  simp only [mem_parabolicTube_iff, Set.mem_union]
  exact ⟨fun ⟨X, hX, hb⟩ ↦ hX.elim (fun h ↦ Or.inl ⟨X, h, hb⟩) (fun h ↦ Or.inr ⟨X, h, hb⟩),
    fun h ↦ h.elim (fun ⟨X, hx, hb⟩ ↦ ⟨X, Or.inl hx, hb⟩) (fun ⟨X, hx, hb⟩ ↦ ⟨X, Or.inr hx, hb⟩)⟩

/-- The intersection of parabolic `α i`-tubes over any sequence `α i > 0` converging to `0`
equals the topological closure of `S`. -/
theorem iInter_parabolicTube_eq_closure {α : ℕ → ℝ} (hpos : ∀ i, 0 < α i)
    (htend : Tendsto α atTop (𝓝 0)) (S : Set (E × ℝ)) :
    (⋂ i, parabolicTube (α i) S) = closure S := by
  ext Y
  simp only [Set.mem_iInter, mem_parabolicTube_iff, mem_closure_iff]
  constructor
  · intro hY U hU hYU
    rcases isOpen_prod_iff.1 hU Y.1 Y.2 hYU with ⟨U₁, U₂, hU₁, hU₂, hY₁, hY₂, hprod⟩
    rcases Metric.isOpen_iff.1 hU₁ Y.1 hY₁ with ⟨ε₁, hε₁, hball₁⟩
    rcases Metric.isOpen_iff.1 hU₂ Y.2 hY₂ with ⟨ε₂, hε₂, hball₂⟩
    let δ : ℝ := min ε₁ (Real.sqrt ε₂)
    rcases ((tendsto_order.1 htend).2 δ (lt_min hε₁ (Real.sqrt_pos.2 hε₂))).exists with ⟨i, hi⟩
    rcases hY i with ⟨X, hXS, hXball⟩
    rw [mem_parabolicBall_comm, mem_parabolicBall_iff] at hXball
    refine ⟨X, hprod ⟨hball₁ (lt_of_lt_of_le (lt_trans hXball.1 hi) (min_le_left _ _)),
      hball₂ ?_⟩, hXS⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have hsq : (α i) ^ 2 < ε₂ := by
      have h2 : (α i) ^ 2 < (Real.sqrt ε₂) ^ 2 :=
        sq_lt_sq' (by linarith [hpos i, Real.sqrt_nonneg ε₂])
          (lt_of_lt_of_le hi (min_le_right _ _))
      rwa [Real.sq_sqrt hε₂.le] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hY i
    rcases hY (parabolicBall Y (α i)) (isOpen_parabolicBall Y (α i))
      (mem_parabolicBall_self (hpos i)) with ⟨X, hXball, hXS⟩
    exact ⟨X, hXS, mem_parabolicBall_comm.1 hXball⟩

end ParabolicBall

/-! ### Parabolic distance and translation invariance -/

section ParabolicDist

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation invariance of parabolic balls under spacetime addition. -/
theorem parabolicBall_add (X Y : E × ℝ) (r : ℝ) :
    parabolicBall (X + Y) r = (fun Z ↦ Z + Y) '' parabolicBall X r := by
  ext W
  simp only [mem_parabolicBall_iff, Set.mem_image, Prod.fst_add, Prod.snd_add, dist_eq_norm]
  constructor
  · intro hW
    refine ⟨W - Y, ?_, sub_add_cancel W Y⟩
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact ⟨by rw [show W.1 - Y.1 - X.1 = W.1 - (X.1 + Y.1) by abel]; exact hW.1,
      by linarith [hW.2.1], by linarith [hW.2.2]⟩
  · rintro ⟨Z, ⟨h1, h2, h3⟩, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨by simpa [add_sub_add_right_eq_sub] using h1, by linarith, by linarith⟩

/-- The parabolic distance `max ‖X.1 - Y.1‖ √|X.2 - Y.2|` on `E × ℝ`. -/
noncomputable def parabolicDist (X Y : E × ℝ) : ℝ :=
  max ‖X.1 - Y.1‖ (Real.sqrt |X.2 - Y.2|)

/-- Definitional unfolding of `parabolicDist`. -/
theorem parabolicDist_def (X Y : E × ℝ) :
    parabolicDist X Y = max ‖X.1 - Y.1‖ (Real.sqrt |X.2 - Y.2|) := by rfl

/-- The parabolic distance is nonnegative. -/
theorem parabolicDist_nonneg (X Y : E × ℝ) : 0 ≤ parabolicDist X Y :=
  le_max_of_le_left (norm_nonneg _)

/-- The parabolic distance from a spacetime point to itself is `0`. -/
@[simp, grind =]
theorem parabolicDist_self (X : E × ℝ) : parabolicDist X X = 0 := by simp [parabolicDist]

/-- The parabolic distance is symmetric. -/
theorem parabolicDist_comm (X Y : E × ℝ) : parabolicDist X Y = parabolicDist Y X := by
  simp only [parabolicDist, norm_sub_rev, abs_sub_comm]

/-- The parabolic distance satisfies the triangle inequality. -/
theorem parabolicDist_triangle (X Y Z : E × ℝ) :
    parabolicDist X Z ≤ parabolicDist X Y + parabolicDist Y Z := by
  simp only [parabolicDist]
  refine max_le ?_ ?_
  · calc ‖X.1 - Z.1‖ ≤ ‖X.1 - Y.1‖ + ‖Y.1 - Z.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · have hsqrt : Real.sqrt (|X.2 - Y.2| + |Y.2 - Z.2|) ≤
        Real.sqrt |X.2 - Y.2| + Real.sqrt |Y.2 - Z.2| :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith [Real.sq_sqrt (abs_nonneg (X.2 - Y.2)), Real.sq_sqrt (abs_nonneg (Y.2 - Z.2)),
          Real.sqrt_nonneg |X.2 - Y.2|, Real.sqrt_nonneg |Y.2 - Z.2|]⟩
    calc Real.sqrt |X.2 - Z.2|
        ≤ Real.sqrt (|X.2 - Y.2| + |Y.2 - Z.2|) := Real.sqrt_le_sqrt (abs_sub_le _ _ _)
      _ ≤ Real.sqrt |X.2 - Y.2| + Real.sqrt |Y.2 - Z.2| := hsqrt
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- The parabolic distance is invariant under spacetime translation on the right. -/
theorem parabolicDist_add_right (X Y Z : E × ℝ) :
    parabolicDist (X + Z) (Y + Z) = parabolicDist X Y := by simp [parabolicDist]

/-- For positive radius `r`, `Y ∈ parabolicBall X r` iff `parabolicDist X Y < r`. -/
theorem mem_parabolicBall_iff_parabolicDist_lt {X Y : E × ℝ} {r : ℝ} (hr : 0 < r) :
    Y ∈ parabolicBall X r ↔ parabolicDist X Y < r := by
  simp only [mem_parabolicBall_iff, parabolicDist, max_lt_iff, dist_eq_norm, norm_sub_rev,
    Real.sqrt_lt' hr, abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

end ParabolicDist

/-- On a normed space, the parabolic distance vanishes iff the two spacetime points agree. -/
theorem parabolicDist_eq_zero {E : Type*} [NormedAddCommGroup E] {X Y : E × ℝ} :
    parabolicDist X Y = 0 ↔ X = Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ parabolicDist_self X⟩
  have hx : X.1 = Y.1 := sub_eq_zero.1 (norm_le_zero_iff.1 (h ▸ le_max_left _ _))
  have hsq : Real.sqrt |X.2 - Y.2| = 0 :=
    le_antisymm (h ▸ le_max_right _ _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero, sub_eq_zero] at hsq
  exact Prod.ext hx hsq

/-! ### Parabolic dilations -/

/-- The parabolic dilation `(x, t) ↦ (c • x, c² t)` on `E × ℝ`. -/
def parabolicDil {E : Type*} [SMul ℝ E] (c : ℝ) (X : E × ℝ) : E × ℝ := (c • X.1, c ^ 2 * X.2)

/-- Definitional unfolding of `parabolicDil`. -/
theorem parabolicDil_def {E : Type*} [SMul ℝ E] (c : ℝ) (X : E × ℝ) :
    parabolicDil c X = (c • X.1, c ^ 2 * X.2) := by rfl

/-- Parabolic dilation by scale `1` is the identity. -/
@[simp, grind =]
theorem parabolicDil_one {E : Type*} [MulAction ℝ E] (X : E × ℝ) :
    parabolicDil 1 X = X := by simp [parabolicDil]

/-- Parabolic dilations compose multiplicatively in the scale factor. -/
theorem parabolicDil_mul {E : Type*} [MulAction ℝ E] (c₁ c₂ : ℝ) (X : E × ℝ) :
    parabolicDil (c₁ * c₂) X = parabolicDil c₁ (parabolicDil c₂ X) := by
  simp [parabolicDil, mul_smul, mul_pow, mul_assoc]

section ParabolicDilModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Parabolic dilation is additive in the spacetime point. -/
theorem parabolicDil_add (c : ℝ) (X Y : E × ℝ) :
    parabolicDil c (X + Y) = parabolicDil c X + parabolicDil c Y := by
  simp [parabolicDil, smul_add, mul_add]

/-- Parabolic dilation preserves differences of spacetime points. -/
theorem parabolicDil_sub (c : ℝ) (X Y : E × ℝ) :
    parabolicDil c (X - Y) = parabolicDil c X - parabolicDil c Y := by
  simp [parabolicDil, smul_sub, mul_sub]

/-- Parabolic dilation fixes the spacetime origin `0`. -/
@[simp, grind =]
theorem parabolicDil_zero (c : ℝ) : parabolicDil c (0 : E × ℝ) = 0 := by simp [parabolicDil]

/-- Parabolic dilation by scale `0` maps every spacetime point to `0`. -/
@[simp, grind =]
theorem zero_parabolicDil (X : E × ℝ) : parabolicDil 0 X = 0 := by simp [parabolicDil]

end ParabolicDilModule

section ParabolicDilNormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parabolic distance scales homogeneously of degree `1` under nonnegative parabolic dilations. -/
theorem parabolicDist_parabolicDil {c : ℝ} (hc : 0 ≤ c) (X Y : E × ℝ) :
    parabolicDist (parabolicDil c X) (parabolicDil c Y) = c * parabolicDist X Y := by
  simp only [parabolicDist, parabolicDil]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc,
    mul_max_of_nonneg _ _ hc]

/-- Positive parabolic dilation maps `parabolicBall X r` onto
`parabolicBall (parabolicDil c X) (c * r)`. -/
theorem image_parabolicDil_parabolicBall {c : ℝ} (hc : 0 < c) (X : E × ℝ) (r : ℝ) :
    parabolicDil c '' parabolicBall X r = parabolicBall (parabolicDil c X) (c * r) := by
  by_cases hr : 0 < r
  · ext Y
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      rw [mem_parabolicBall_iff_parabolicDist_lt (mul_pos hc hr), parabolicDist_parabolicDil hc.le]
      exact mul_lt_mul_of_pos_left ((mem_parabolicBall_iff_parabolicDist_lt hr).1 hZ) hc
    · intro hY
      refine ⟨parabolicDil c⁻¹ Y, (mem_parabolicBall_iff_parabolicDist_lt hr).2 ?_, ?_⟩
      · have h1 : c * parabolicDist X (parabolicDil c⁻¹ Y) < c * r := by
          rw [← parabolicDist_parabolicDil hc.le, ← parabolicDil_mul,
            mul_inv_cancel₀ hc.ne', parabolicDil_one]
          exact (mem_parabolicBall_iff_parabolicDist_lt (mul_pos hc hr)).1 hY
        exact lt_of_mul_lt_mul_left h1 hc.le
      · rw [← parabolicDil_mul, mul_inv_cancel₀ hc.ne', parabolicDil_one]
  · have hr' : r ≤ 0 := not_lt.1 hr
    rw [parabolicBall_eq_empty_of_nonpos hr',
      parabolicBall_eq_empty_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hr'),
      Set.image_empty]

end ParabolicDilNormed

/-! ### Spacetime spines and parabolic spine dimension -/

private lemma fst_image_prod_of_nonempty {E : Type*} {S : Set E} {T : Set ℝ} (hT : T.Nonempty) :
    Prod.fst '' (S ×ˢ T) = S := by
  ext x
  exact ⟨fun ⟨⟨_, _⟩, ⟨ha, _⟩, heq⟩ ↦ heq ▸ ha, fun hx ↦ hT.elim fun t ht ↦ ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩

section SpacetimeSpine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A spacetime spine in `E × ℝ` is either a purely spatial linear subspace `W × {0}` or a
static spacetime subspace `W × ℝ` for some `ℝ`-linear subspace `W ≤ E`. -/
def IsSpacetimeSpine (P : Set (E × ℝ)) : Prop :=
  ∃ W : Submodule ℝ E, P = (W : Set E) ×ˢ {(0 : ℝ)} ∨ P = (W : Set E) ×ˢ Set.univ

/-- Definitional unfolding of `IsSpacetimeSpine`. -/
theorem isSpacetimeSpine_def (P : Set (E × ℝ)) :
    IsSpacetimeSpine P ↔
      ∃ W : Submodule ℝ E, P = (W : Set E) ×ˢ {(0 : ℝ)} ∨ P = (W : Set E) ×ˢ Set.univ := by rfl

/-- Characterization of `IsSpacetimeSpine P` as `W × {0}` or `W × Set.univ` for a subspace `W`. -/
@[simp, grind =]
theorem isSpacetimeSpine_iff (P : Set (E × ℝ)) :
    IsSpacetimeSpine P ↔
      ∃ W : Submodule ℝ E, P = (W : Set E) ×ˢ {(0 : ℝ)} ∨ P = (W : Set E) ×ˢ Set.univ := by rfl

/-- Every purely spatial subspace `W × {0}` is a spacetime spine. -/
theorem isSpacetimeSpine_prod_zero (W : Submodule ℝ E) :
    IsSpacetimeSpine ((W : Set E) ×ˢ {(0 : ℝ)}) := ⟨W, Or.inl rfl⟩

/-- Every static spacetime subspace `W × ℝ` is a spacetime spine. -/
theorem isSpacetimeSpine_prod_univ (W : Submodule ℝ E) :
    IsSpacetimeSpine ((W : Set E) ×ˢ (Set.univ : Set ℝ)) := ⟨W, Or.inr rfl⟩

/-- Every spacetime spine contains the spacetime origin `(0, 0)`. -/
theorem IsSpacetimeSpine.zero_mem {P : Set (E × ℝ)} (hP : IsSpacetimeSpine P) :
    (0 : E × ℝ) ∈ P := by
  rcases hP with ⟨W, rfl | rfl⟩
  · exact ⟨W.zero_mem, Set.mem_singleton 0⟩
  · exact ⟨W.zero_mem, Set.mem_univ 0⟩

/-- The parabolic dimension of a spacetime set `P ⊆ E × ℝ`: the real dimension of the linear span
of its spatial projection, plus `2` when `(0, 1) ∈ P` (reflecting the weight `2` of the time
direction under parabolic scaling). -/
noncomputable def parabolicSpineDim (P : Set (E × ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Prod.fst '' P)) +
    @ite ℕ (((0 : E), (1 : ℝ)) ∈ P) (Classical.propDecidable _) 2 0

/-- Definitional unfolding of `parabolicSpineDim`. -/
theorem parabolicSpineDim_def (P : Set (E × ℝ)) :
    parabolicSpineDim P =
      Module.finrank ℝ (Submodule.span ℝ (Prod.fst '' P)) +
        @ite ℕ (((0 : E), (1 : ℝ)) ∈ P) (Classical.propDecidable _) 2 0 := by rfl

/-- A purely spatial subspace `W × {0}` has parabolic dimension `Module.finrank ℝ W`. -/
@[simp, grind =]
theorem parabolicSpineDim_prod_zero (W : Submodule ℝ E) :
    parabolicSpineDim ((W : Set E) ×ˢ {(0 : ℝ)}) = Module.finrank ℝ W := by
  have hnotmem : ¬ ((0 : E), (1 : ℝ)) ∈ (W : Set E) ×ˢ {(0 : ℝ)} := by simp
  rw [parabolicSpineDim, fst_image_prod_of_nonempty (Set.singleton_nonempty (0 : ℝ)),
    Submodule.span_eq]
  simp [hnotmem]

/-- A static spacetime subspace `W × ℝ` has parabolic dimension `Module.finrank ℝ W + 2`. -/
@[simp, grind =]
theorem parabolicSpineDim_prod_univ (W : Submodule ℝ E) :
    parabolicSpineDim ((W : Set E) ×ˢ (Set.univ : Set ℝ)) = Module.finrank ℝ W + 2 := by
  have hmem : ((0 : E), (1 : ℝ)) ∈ (W : Set E) ×ˢ (Set.univ : Set ℝ) := ⟨W.zero_mem, trivial⟩
  rw [parabolicSpineDim, fst_image_prod_of_nonempty (⟨(0 : ℝ), trivial⟩ : Set.univ.Nonempty),
    Submodule.span_eq]
  simp [hmem]

end SpacetimeSpine

section SpacetimeSpineFiniteDim

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Every spacetime spine in `E × ℝ` has parabolic dimension at most `finrank ℝ E + 2`. -/
theorem IsSpacetimeSpine.parabolicSpineDim_le {P : Set (E × ℝ)} (hP : IsSpacetimeSpine P) :
    parabolicSpineDim P ≤ Module.finrank ℝ E + 2 := by
  rcases hP with ⟨W, rfl | rfl⟩
  · rw [parabolicSpineDim_prod_zero]; exact le_trans (Submodule.finrank_le W) (Nat.le_add_right _ 2)
  · rw [parabolicSpineDim_prod_univ]; exact Nat.add_le_add_right (Submodule.finrank_le W) 2

/-- Every proper spacetime spine `P ≠ Set.univ` in `E × ℝ` has parabolic dimension at most
`finrank ℝ E + 1`. -/
theorem IsSpacetimeSpine.parabolicSpineDim_le_of_ne_univ {P : Set (E × ℝ)}
    (hP : IsSpacetimeSpine P) (hne : P ≠ Set.univ) :
    parabolicSpineDim P ≤ Module.finrank ℝ E + 1 := by
  rcases hP with ⟨W, rfl | rfl⟩
  · rw [parabolicSpineDim_prod_zero]; exact le_trans (Submodule.finrank_le W) (Nat.le_add_right _ 1)
  · rw [parabolicSpineDim_prod_univ]
    have hlt : Module.finrank ℝ W < Module.finrank ℝ E :=
      Submodule.finrank_lt (fun htop ↦ hne (by rw [htop]; simp))
    omega

end SpacetimeSpineFiniteDim

/-- Every spacetime spine in a finite-dimensional real normed space is closed. -/
theorem IsSpacetimeSpine.isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set (E × ℝ)} (hP : IsSpacetimeSpine P) : IsClosed P := by
  rcases hP with ⟨W, rfl | rfl⟩
  · exact (Submodule.isClosed_of_finiteDimensional W).prod isClosed_singleton
  · exact (Submodule.isClosed_of_finiteDimensional W).prod isClosed_univ

/-! ### Cheeger–Haslhofer–Naber parabolic covering theorem -/

section ParabolicCovering

private noncomputable def clampedBin (x R δ : ℝ) : Fin (⌊2 * R / δ⌋₊ + 1) :=
  ⟨min ⌊(x + R) / δ⌋₊ ⌊2 * R / δ⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma abs_sub_lt_of_clampedBin_eq {a b R δ : ℝ} (hδ : 0 < δ)
    (ha : |a| < R) (hb : |b| < R) (heq : clampedBin a R δ = clampedBin b R δ) : |a - b| < δ := by
  have ha' := abs_lt.1 ha; have hb' := abs_lt.1 hb
  have ha_le : ⌊(a + R) / δ⌋₊ ≤ ⌊2 * R / δ⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hb_le : ⌊(b + R) / δ⌋₊ ≤ ⌊2 * R / δ⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hfl : ⌊(a + R) / δ⌋₊ = ⌊(b + R) / δ⌋₊ := by
    simpa [clampedBin, min_eq_left ha_le, min_eq_left hb_le] using congrArg Fin.val heq
  have hab : |(a + R) / δ - (b + R) / δ| < 1 := abs_sub_lt_iff.2
    ⟨by linarith [hfl ▸ Nat.floor_le (div_nonneg (show 0 ≤ b + R by linarith) hδ.le),
        Nat.lt_floor_add_one ((a + R) / δ)],
     by linarith [Nat.floor_le (div_nonneg (show 0 ≤ a + R by linarith) hδ.le),
        hfl ▸ Nat.lt_floor_add_one ((b + R) / δ)]⟩
  rw [show |a - b| = |(a + R) / δ - (b + R) / δ| * δ by
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hδ, div_mul_cancel₀ _ hδ.ne']]
  nlinarith

private lemma sq_repr_sub_le_of_clampedBin_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ F) {x y : F} {R δ : ℝ}
    (hδ : 0 < δ) (hx : ‖x‖ < R) (hy : ‖y‖ < R) (i : Fin n)
    (heq : clampedBin (b.repr x i) R δ = clampedBin (b.repr y i) R δ) :
    (b.repr (y - x) i) ^ 2 ≤ δ ^ 2 := by
  have habs := abs_sub_lt_of_clampedBin_eq hδ
    (lt_of_le_of_lt (by simpa [Real.norm_eq_abs, b.repr.norm_map] using
      PiLp.norm_apply_le (b.repr x) i) hx)
    (lt_of_le_of_lt (by simpa [Real.norm_eq_abs, b.repr.norm_map] using
      PiLp.norm_apply_le (b.repr y) i) hy) heq
  rw [show b.repr (y - x) i = b.repr y i - b.repr x i by simp [map_sub], ← sq_abs, abs_sub_comm]
  exact sq_le_sq' (by linarith [abs_nonneg (b.repr x i - b.repr y i)]) habs.le

private lemma exists_parabolicBall_cover_of_spine_decomp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) {γ T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hTpos : 0 < T)
    {Xset : Set (E × ℝ)} (hne : Xset.Nonempty)
    (hX_W : ∀ X ∈ Xset, ‖W.orthogonalProjectionOnto X.1‖ < 1)
    (hX_O : ∀ X ∈ Xset, ‖Wᗮ.orthogonalProjectionOnto X.1‖ < γ)
    (hX_t : ∀ X ∈ Xset, |X.2| < T) :
    ∃ (K : ℕ) (pts : Fin K → E × ℝ),
      (∀ k, pts k ∈ Xset) ∧ Xset ⊆ ⋃ k, parabolicBall (pts k) γ ∧
      (K : ℝ) ≤ ((2 * Real.sqrt ((Module.finrank ℝ E : ℝ) + 1) + 1) ^ Module.finrank ℝ E) *
          (γ⁻¹) ^ Module.finrank ℝ W * (2 * T / γ ^ 2 + 1) := by
  classical
  set d : ℕ := Module.finrank ℝ E; set m : ℕ := Module.finrank ℝ W; set k : ℕ := Module.finrank ℝ Wᗮ
  have hmk : m + k = d := Submodule.finrank_add_finrank_orthogonal W
  let bW : OrthonormalBasis (Fin m) ℝ W := stdOrthonormalBasis ℝ W
  let bO : OrthonormalBasis (Fin k) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  set s : ℝ := Real.sqrt ((d : ℝ) + 1); have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  set δ : ℝ := γ / s; have hδ : 0 < δ := div_pos hγ0 hs_pos
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  let Idx := (Fin m → Fin (⌊2 * (1 : ℝ) / δ⌋₊ + 1)) ×
    (Fin k → Fin (⌊2 * γ / δ⌋₊ + 1)) × Fin (⌊2 * T / γ ^ 2⌋₊ + 1)
  let cell : E × ℝ → Idx := fun X ↦
    (fun i ↦ clampedBin (bW.repr (W.orthogonalProjectionOnto X.1) i) 1 δ,
     fun j ↦ clampedBin (bO.repr (Wᗮ.orthogonalProjectionOnto X.1) j) γ δ,
     clampedBin X.2 T (γ ^ 2))
  have hcell_close : ∀ X ∈ Xset, ∀ Y ∈ Xset, cell X = cell Y → Y ∈ parabolicBall X γ := by
    intro X hX Y hY hcell
    have hnorm_sq : ‖Y.1 - X.1‖ ^ 2 < γ ^ 2 := by
      rw [W.norm_sq_eq_add_norm_sq_projection (Y.1 - X.1), ← bW.repr.norm_map, ← bO.repr.norm_map,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsumW : ∑ i : Fin m, (bW.repr (W.orthogonalProjectionOnto (Y.1 - X.1)) i) ^ 2 ≤
          (m : ℝ) * δ ^ 2 := by
        simpa [map_sub] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          sq_repr_sub_le_of_clampedBin_eq bW hδ (hX_W X hX) (hX_W Y hY) i
            (congrArg (fun c : Idx ↦ c.1 i) hcell)
      have hsumO : ∑ j : Fin k, (bO.repr (Wᗮ.orthogonalProjectionOnto (Y.1 - X.1)) j) ^ 2 ≤
          (k : ℝ) * δ ^ 2 := by
        simpa [map_sub] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
          sq_repr_sub_le_of_clampedBin_eq bO hδ (hX_O X hX) (hX_O Y hY) j
            (congrArg (fun c : Idx ↦ c.2.1 j) hcell)
      have hδsq : δ ^ 2 = γ ^ 2 / ((d : ℝ) + 1) := by rw [div_pow, Real.sq_sqrt (by positivity)]
      have hmk_real : (m : ℝ) + (k : ℝ) = (d : ℝ) := by exact_mod_cast hmk
      have hdiv : 0 < γ ^ 2 / ((d : ℝ) + 1) := div_pos hγ2 (by positivity)
      calc _ ≤ (m : ℝ) * δ ^ 2 + (k : ℝ) * δ ^ 2 := add_le_add hsumW hsumO
        _ = (d : ℝ) * (γ ^ 2 / ((d : ℝ) + 1)) := by rw [← add_mul, hmk_real, hδsq]
        _ < ((d : ℝ) + 1) * (γ ^ 2 / ((d : ℝ) + 1)) := by nlinarith
        _ = γ ^ 2 := mul_div_cancel₀ _ (by positivity)
    have ht_close := abs_sub_lt_iff.1 <| abs_sub_lt_of_clampedBin_eq hγ2 (hX_t X hX) (hX_t Y hY)
      (congrArg (fun c : Idx ↦ c.2.2) hcell)
    rw [mem_parabolicBall_iff, dist_eq_norm]
    exact ⟨by nlinarith [norm_nonneg (Y.1 - X.1)], by linarith, by linarith⟩
  rcases hne with ⟨X₀, hX₀⟩
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let pick : Idx → E × ℝ := fun idx ↦
    if h : ∃ X ∈ Xset, cell X = idx then Classical.choose h else X₀
  refine ⟨Fintype.card Idx, fun i ↦ pick (e i), fun i ↦ ?_, fun Y hY ↦ ?_, ?_⟩
  · dsimp only [pick]; split_ifs with h; exacts [(Classical.choose_spec h).1, hX₀]
  · rw [Set.mem_iUnion]
    refine ⟨e.symm (cell Y), ?_⟩
    have hex : ∃ X ∈ Xset, cell X = cell Y := ⟨Y, hY, rfl⟩
    dsimp only; rw [Equiv.apply_symm_apply]; simp only [pick, hex, ↓reduceDIte]
    exact hcell_close _ (Classical.choose_spec hex).1 Y hY (Classical.choose_spec hex).2
  · have hNW : ((⌊2 * (1 : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * s + 1) * γ⁻¹ := by
      have h2 : 2 * (1 : ℝ) / δ = 2 * s * γ⁻¹ := by simp only [δ]; field_simp [hs_pos.ne', hγ0.ne']
      push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * (1 : ℝ) / δ by positivity),
        (one_le_inv₀ hγ0).2 hγ1.le]
    have hNO : ((⌊2 * γ / δ⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * s + 1 := by
      have h2 : 2 * γ / δ = 2 * s := by simp only [δ]; field_simp [hγ0.ne', hs_pos.ne']
      push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * γ / δ by positivity)]
    have hNT : ((⌊2 * T / γ ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * T / γ ^ 2 + 1 := by
      push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * T / γ ^ 2 by positivity)]
    rw [show (Fintype.card Idx : ℝ) = ((⌊2 * (1 : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) ^ m *
        ((⌊2 * γ / δ⌋₊ + 1 : ℕ) : ℝ) ^ k * ((⌊2 * T / γ ^ 2⌋₊ + 1 : ℕ) : ℝ) by
      simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; push_cast; ring]
    calc ((⌊2 * (1 : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) ^ m * ((⌊2 * γ / δ⌋₊ + 1 : ℕ) : ℝ) ^ k *
            ((⌊2 * T / γ ^ 2⌋₊ + 1 : ℕ) : ℝ)
        ≤ ((2 * s + 1) * γ⁻¹) ^ m * (2 * s + 1) ^ k * (2 * T / γ ^ 2 + 1) := by gcongr
      _ = (2 * s + 1) ^ d * (γ⁻¹) ^ m * (2 * T / γ ^ 2 + 1) := by
          rw [← hmk, mul_pow, pow_add]; ring

/-- **Cheeger–Haslhofer–Naber Parabolic Covering Theorem**: in any finite-dimensional real inner
product space `E`, there exists a constant `C ≥ 1` (depending only on `finrank ℝ E`) such that
for every spacetime spine `P ⊆ E × ℝ`, every scale `γ ∈ (0, 1)`, and every nonempty subset
`Xset ⊆ parabolicTube γ P ∩ parabolicBall (0, 0) 1`, there exist `K` points in `Xset` whose
parabolic `γ`-balls cover `Xset` with `K ≤ C * γ ^ (-parabolicSpineDim P)`. -/
theorem exists_parabolicBall_cover_of_subset_parabolicTube
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ P : Set (E × ℝ), IsSpacetimeSpine P →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ Xset : Set (E × ℝ), Xset.Nonempty →
        Xset ⊆ parabolicTube γ P ∩ parabolicBall (0, 0) 1 →
        ∃ (K : ℕ) (pts : Fin K → E × ℝ),
          (∀ k, pts k ∈ Xset) ∧
          Xset ⊆ ⋃ k, parabolicBall (pts k) γ ∧
          (K : ℝ) ≤ C * γ ^ (-(parabolicSpineDim P : ℝ)) := by
  set d : ℕ := Module.finrank ℝ E; set s : ℝ := Real.sqrt ((d : ℝ) + 1)
  refine ⟨3 * (2 * s + 1) ^ d,
    by linarith [one_le_pow₀ (n := d) (by linarith [Real.sqrt_nonneg ((d : ℝ) + 1)] :
      1 ≤ 2 * s + 1)], ?_⟩
  intro P hP γ ⟨hγ0, hγ1⟩ Xset hne hsub
  have hX_W : ∀ W : Submodule ℝ E, ∀ X ∈ Xset, ‖W.orthogonalProjectionOnto X.1‖ < 1 := by
    intro W X hX
    have hnorm : ‖X.1‖ < 1 := by simpa [mem_parabolicBall_iff, dist_eq_norm] using ((hsub hX).2).1
    have hsq := W.norm_sq_eq_add_norm_sq_projection X.1
    nlinarith [norm_nonneg (W.orthogonalProjectionOnto X.1),
      norm_nonneg (Wᗮ.orthogonalProjectionOnto X.1), norm_nonneg X.1]
  have hX_O : ∀ W : Submodule ℝ E, ∀ S : Set ℝ,
      Xset ⊆ parabolicTube γ ((W : Set E) ×ˢ S) ∩ parabolicBall (0, 0) 1 →
      ∀ X ∈ Xset, ‖Wᗮ.orthogonalProjectionOnto X.1‖ < γ := by
    intro W S hsubS X hX
    rcases (mem_parabolicTube_iff _ _ _).1 (hsubS hX).1 with ⟨Y, ⟨hYW, _⟩, hball⟩
    have hdist : ‖X.1 - Y.1‖ < γ := by
      simpa [mem_parabolicBall_iff, dist_eq_norm] using ((mem_parabolicBall_iff _ _ _).1 hball).1
    have hzero : Wᗮ.orthogonalProjectionOnto Y.1 = 0 := Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.2 hYW, sub_self, Submodule.coe_zero]
    rw [show Wᗮ.orthogonalProjectionOnto X.1 = Wᗮ.orthogonalProjectionOnto (X.1 - Y.1) by
      rw [map_sub, hzero, sub_zero]]
    have hsq := W.norm_sq_eq_add_norm_sq_projection (X.1 - Y.1)
    nlinarith [norm_nonneg (W.orthogonalProjectionOnto (X.1 - Y.1)),
      norm_nonneg (Wᗮ.orthogonalProjectionOnto (X.1 - Y.1)), norm_nonneg (X.1 - Y.1)]
  rcases hP with ⟨W, rfl | rfl⟩
  · have hX_t : ∀ X ∈ Xset, |X.2| < γ ^ 2 := fun X hX ↦ by
      rcases (mem_parabolicTube_iff _ _ _).1 (hsub hX).1 with ⟨Y, ⟨_, hY0⟩, hball⟩
      rw [Set.mem_singleton_iff] at hY0; rw [mem_parabolicBall_iff, hY0] at hball
      exact abs_lt.2 ⟨by linarith [hball.2.1], by linarith [hball.2.2]⟩
    rcases exists_parabolicBall_cover_of_spine_decomp W hγ0 hγ1 (sq_pos_of_pos hγ0) hne
      (hX_W W) (hX_O W _ hsub) hX_t with ⟨K, pts, hpts, hcov, hK⟩
    refine ⟨K, pts, hpts, hcov, ?_⟩
    rw [parabolicSpineDim_prod_zero]
    have hcancel : 2 * γ ^ 2 / γ ^ 2 + 1 = 3 := by
      rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hγ0).ne']; norm_num
    have hrpow : (γ⁻¹) ^ Module.finrank ℝ W = γ ^ (-(Module.finrank ℝ W : ℝ)) := by
      rw [Real.rpow_neg hγ0.le, Real.rpow_natCast, inv_pow]
    rw [hcancel, hrpow] at hK; linarith
  · have hX_t : ∀ X ∈ Xset, |X.2| < 1 := fun X hX ↦ by
      have hball := (mem_parabolicBall_iff _ _ _).1 (hsub hX).2
      exact abs_lt.2 ⟨by linarith [hball.2.1], by linarith [hball.2.2]⟩
    rcases exists_parabolicBall_cover_of_spine_decomp W hγ0 hγ1 zero_lt_one hne
      (hX_W W) (hX_O W _ hsub) hX_t with ⟨K, pts, hpts, hcov, hK⟩
    refine ⟨K, pts, hpts, hcov, ?_⟩
    rw [parabolicSpineDim_prod_univ]
    have htime : 2 * 1 / γ ^ 2 + 1 ≤ 3 * (γ⁻¹) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (γ ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hγ0)).2 (by nlinarith)
      have heq : 2 * 1 / γ ^ 2 = 2 * (γ ^ 2)⁻¹ := by ring
      rw [inv_pow]
      linarith
    have hrpow : (γ⁻¹) ^ Module.finrank ℝ W * (γ⁻¹) ^ 2 =
        γ ^ (-((Module.finrank ℝ W + 2 : ℕ) : ℝ)) := by
      rw [← pow_add, Real.rpow_neg hγ0.le, Real.rpow_natCast, inv_pow]
    calc (K : ℝ) ≤ (2 * s + 1) ^ d * (γ⁻¹) ^ Module.finrank ℝ W * (2 * 1 / γ ^ 2 + 1) := hK
      _ ≤ (2 * s + 1) ^ d * (γ⁻¹) ^ Module.finrank ℝ W * (3 * (γ⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left htime (by positivity)
      _ = 3 * (2 * s + 1) ^ d * ((γ⁻¹) ^ Module.finrank ℝ W * (γ⁻¹) ^ 2) := by ring
      _ = 3 * (2 * s + 1) ^ d * γ ^ (-((Module.finrank ℝ W + 2 : ℕ) : ℝ)) := by rw [hrpow]

end ParabolicCovering

/-! ### Upper-semicontinuous density-drop open-dense lemma -/

section DensityDrop

/-- If `D : S → WithBot ℝ` is bounded above by `M`, takes values in `{⊥} ∪ [1, ∞)`, is upper
semicontinuous, and drops locally by at least `η₀ > 0` below any finite value `D s₀ = r`, then
the locus `{s : S | D s = ⊥}` is open and dense in `S`. -/
theorem isOpen_and_dense_eq_bot_of_usc_liminf_drop
    {S : Type*} [TopologicalSpace S] (D : S → WithBot ℝ) {η₀ M : ℝ}
    (hη : 0 < η₀)
    (hgap : ∀ s, D s = ⊥ ∨ ((1 : ℝ) : WithBot ℝ) ≤ D s)
    (hbdd : ∀ s, D s ≤ (M : WithBot ℝ))
    (husc : ∀ s₀ (b : ℝ), D s₀ < (b : WithBot ℝ) → ∀ᶠ s in 𝓝 s₀, D s < (b : WithBot ℝ))
    (hdrop : ∀ s₀ (r : ℝ), D s₀ = (r : WithBot ℝ) → ∀ ε > 0, ∀ U ∈ 𝓝 s₀,
      ∃ s ∈ U, D s < ((r - η₀ + ε : ℝ) : WithBot ℝ)) :
    IsOpen {s : S | D s = ⊥} ∧ Dense {s : S | D s = ⊥} := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    have hlt : D s₀ < ((1 : ℝ) : WithBot ℝ) := by
      rw [Set.mem_ofPred_eq] at hs₀; exact hs₀ ▸ WithBot.bot_lt_coe 1
    filter_upwards [husc s₀ 1 hlt] with s hs
    exact (hgap s).resolve_right (not_le_of_gt hs)
  · rw [dense_iff_inter_open]
    intro U hU ⟨s₀, hs₀⟩
    have hstep : ∀ k : ℕ, ∃ s ∈ U, D s < ((M + 1 - (k : ℝ) * (η₀ / 2) : ℝ) : WithBot ℝ) := by
      intro k
      induction k with
      | zero => exact ⟨s₀, hs₀, lt_of_le_of_lt (hbdd s₀) (WithBot.coe_lt_coe.2 (by norm_num))⟩
      | succ k ih =>
        rcases ih with ⟨s, hsU, hsD⟩
        cases hDs : D s with
        | bot => exact ⟨s, hsU, hDs ▸ WithBot.bot_lt_coe _⟩
        | coe r =>
          rw [hDs, WithBot.coe_lt_coe] at hsD
          rcases hdrop s r hDs (η₀ / 2) (by linarith) U (hU.mem_nhds hsU) with ⟨s', hs'U, hs'D⟩
          refine ⟨s', hs'U, lt_trans hs'D (WithBot.coe_lt_coe.2 ?_)⟩
          push_cast; linarith
    let k : ℕ := ⌊max M 0 / (η₀ / 2)⌋₊ + 1
    rcases hstep k with ⟨s, hsU, hsD⟩
    have hk : max M 0 < (k : ℝ) * (η₀ / 2) := (div_lt_iff₀ (by linarith)).1 <| by
      simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max M 0 / (η₀ / 2))
    have hlt1 : D s < ((1 : ℝ) : WithBot ℝ) :=
      lt_trans hsD (WithBot.coe_lt_coe.2 (by linarith [le_max_left M 0]))
    exact ⟨s, hsU, (hgap s).resolve_right (not_le_of_gt hlt1)⟩

end DensityDrop

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `IsSpacetimeSpine`: the spatial `x₀`-axis in `ℝ² × ℝ` is a spacetime
spine of parabolic dimension `1`. -/
theorem isSpacetimeSpine_and_dim_spatial_line_fin_two :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    IsSpacetimeSpine ((W : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ {(0 : ℝ)}) ∧
      parabolicSpineDim ((W : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ {(0 : ℝ)}) = 1 := by
  dsimp only
  exact ⟨isSpacetimeSpine_prod_zero _, by
    rw [parabolicSpineDim_prod_zero]
    exact finrank_span_singleton fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0⟩

/-- Sharpness witness for `IsSpacetimeSpine.parabolicSpineDim_le_of_ne_univ`: the static plane
`(ℝ · e₀) × ℝ ⊊ ℝ² × ℝ` is a proper spacetime spine achieving parabolic dimension `3`. -/
theorem isSpacetimeSpine_and_dim_static_line_fin_two :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    let P : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := (W : Set _) ×ˢ Set.univ
    IsSpacetimeSpine P ∧ P ≠ Set.univ ∧ parabolicSpineDim P = 3 := by
  dsimp only
  refine ⟨isSpacetimeSpine_prod_univ _, fun heq ↦ ?_, by
    rw [parabolicSpineDim_prod_univ, finrank_span_singleton fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0]⟩
  have hmem : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : ℝ)) ∈
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) ×ˢ (Set.univ : Set ℝ) := by rw [heq]; trivial
  rcases Submodule.mem_span_singleton.1 hmem.1 with ⟨c, hc⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc; simp at h1

/-- Sharpness witness for `IsSpacetimeSpine.parabolicSpineDim_le`: `Set.univ ⊆ ℝ² × ℝ` is a
spacetime spine of parabolic dimension `4 = finrank + 2`, showing `P ≠ Set.univ` is sharp. -/
theorem isSpacetimeSpine_and_dim_univ_fin_two :
    IsSpacetimeSpine (Set.univ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∧
      parabolicSpineDim (Set.univ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = 4 := by
  rw [show (Set.univ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set _) ×ˢ Set.univ by simp]
  exact ⟨isSpacetimeSpine_prod_univ ⊤, by
    rw [parabolicSpineDim_prod_univ, finrank_top, finrank_euclideanSpace_fin]⟩

/-- Negative witness for `IsSpacetimeSpine`: `{(0, 0), (0, 1)} ⊆ ℝ² × ℝ` contains the origin
yet is not a spacetime spine. -/
theorem not_isSpacetimeSpine_pair_fin_two :
    ¬ IsSpacetimeSpine ({((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)),
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))} : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  rintro ⟨W, hW | hW⟩
  · have h10 : (1 : ℝ) = 0 := ((show ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈
      (W : Set _) ×ˢ {(0 : ℝ)} by rw [← hW]; simp).2)
    norm_num at h10
  · have hmem : ((0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ)) ∈
        ({((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))} :
          Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := by rw [hW]; exact ⟨W.zero_mem, trivial⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h20⟩ | ⟨_, h21⟩ <;> norm_num at *

/-- Concrete parabolic distance and parabolic ball witnesses on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem parabolicDist_and_parabolicBall_witnesses_fin_two :
    parabolicDist (0 : EuclideanSpace ℝ (Fin 2) × ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (0 : ℝ)) = 1 ∧
    parabolicDist (0 : EuclideanSpace ℝ (Fin 2) × ℝ)
      ((0 : EuclideanSpace ℝ (Fin 2)), (4 : ℝ)) = 2 ∧
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)) ∈
      parabolicBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 ∧
    ((0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ)) ∉
      parabolicBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
  refine ⟨by simp [parabolicDist, PiLp.norm_single], ?_,
    by rw [mem_parabolicBall_iff]; norm_num, by rw [mem_parabolicBall_iff]; norm_num⟩
  simp only [parabolicDist, Prod.fst_zero, Prod.snd_zero, sub_zero, norm_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- Non-vacuity witness for `isOpen_and_dense_eq_bot_of_usc_liminf_drop`: the indicator equal to
`1` at `0 : ℝ` and `⊥` elsewhere satisfies all hypotheses with `η₀ = M = 1`. -/
theorem isOpen_and_dense_eq_bot_indicator_zero_real :
    let D : ℝ → WithBot ℝ := fun x ↦ @ite (WithBot ℝ) (x = 0) (Classical.propDecidable _) 1 ⊥
    IsOpen {x : ℝ | D x = ⊥} ∧ Dense {x : ℝ | D x = ⊥} := by
  classical
  let D : ℝ → WithBot ℝ := fun x ↦ @ite (WithBot ℝ) (x = 0) (Classical.propDecidable _) 1 ⊥
  refine isOpen_and_dense_eq_bot_of_usc_liminf_drop D (η₀ := 1) (M := 1) zero_lt_one
    (fun x ↦ by dsimp only [D]; split_ifs; exacts [Or.inr le_rfl, Or.inl rfl])
    (fun x ↦ by dsimp only [D]; split_ifs; exacts [le_rfl, bot_le]) ?_ ?_
  · intro x₀ b hb
    by_cases hx₀ : x₀ = 0
    · have hb1 : ((1 : ℝ) : WithBot ℝ) < (b : WithBot ℝ) := by simpa [D, hx₀] using hb
      filter_upwards with x; dsimp only [D]; split_ifs; exacts [hb1, WithBot.bot_lt_coe b]
    · filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx; simp [D, hx, WithBot.bot_lt_coe]
  · intro x₀ r hr _ _ U hU
    have hx₀ : x₀ = 0 := by by_contra hne; simp [D, hne] at hr
    rcases Metric.mem_nhds_iff.1 hU with ⟨δ, hδ, hball⟩
    refine ⟨x₀ + δ / 2, hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith), by simp [D, show x₀ + δ / 2 ≠ 0 by linarith, WithBot.bot_lt_coe]⟩

end Witnesses

end MeasureTheory
