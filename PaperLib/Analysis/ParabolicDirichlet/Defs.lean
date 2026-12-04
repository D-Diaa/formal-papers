module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parabolic Dirichlet Domains, Hölder–Lipschitz Drifts, and Fundamental Solutions

Canonical standard Lean axioms definitions and basic structural lemmas for non-autonomous
parabolic drift-diffusion operators
`∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩` on bounded open space-time domains
`Q ⊆ ℝ × EuclideanSpace ℝ ι`:

1. **Space-time domains and forward-in-time paths**:
   `TauCeti.PDE.spaceTimeSlice`, `TauCeti.PDE.IsBoundedOpenSpaceTime`, and
   `TauCeti.PDE.HasForwardPathIn`, together with the convexity-based path existence criterion
   `TauCeti.PDE.exists_forward_path_of_convex_slices` showing that a continuous spine inside `Q`
   between convex initial and terminal time slices yields a forward-in-time path connecting any pair
   of points in those slices.
2. **Parabolic drift regularity and backward Kolmogorov operator**:
   `TauCeti.PDE.IsParabolicDriftOn` (uniform boundedness, spatial Lipschitz continuity, and temporal
   `α`-Hölder continuity on `Q`) and `TauCeti.PDE.SolvesBackwardDriftHeatAt` using Mathlib's
   `HasDerivAt`, `ContDiffAt ℝ 2`, `fderiv`, and `Δ` (`InnerProductSpace.Laplacian`).
3. **Dirichlet fundamental solutions**:
   `TauCeti.PDE.IsParabolicDirichletFundamentalSolution`, characterizing the nonnegative, Borel
   measurable, sub-Markov transition density `p t x u y` supported on `{t < u} ∩ Q × Q`,
   satisfying the Chapman–Kolmogorov identity, solving the classical backward Kolmogorov PDE inside
   `Q`, converging to the Dirac delta as `(t, x) → (u⁻, x₀)`, and vanishing continuously at every
   regular parabolic boundary point admitting an exterior spatial cylinder.

## Main declarations

* `TauCeti.PDE.spaceTimeSlice`, `TauCeti.PDE.IsBoundedOpenSpaceTime`,
  `TauCeti.PDE.HasForwardPathIn`, `TauCeti.PDE.exists_forward_path_of_convex_slices`.
* `TauCeti.PDE.IsParabolicDriftOn`, `TauCeti.PDE.SolvesBackwardDriftHeatAt`.
* `TauCeti.PDE.IsParabolicDirichletFundamentalSolution`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff

namespace TauCeti.PDE

/-! ### 1. Space-Time Domains and Forward-in-Time Paths -/

section SpaceTimeDomains

/-- Spatial time slice `{x : E | (t, x) ∈ Q}` of a space-time set `Q ⊆ ℝ × E` at time `t`. -/
def spaceTimeSlice {E : Type*} (Q : Set (ℝ × E)) (t : ℝ) : Set E :=
  {x : E | (t, x) ∈ Q}

/-- Definitional unfolding of `spaceTimeSlice`. -/
theorem spaceTimeSlice_def {E : Type*} (Q : Set (ℝ × E)) (t : ℝ) :
    spaceTimeSlice Q t = {x : E | (t, x) ∈ Q} := rfl

/-- Membership characterization for `spaceTimeSlice Q t`. -/
@[simp, grind =]
theorem mem_spaceTimeSlice {E : Type*} {Q : Set (ℝ × E)} {t : ℝ} {x : E} :
    x ∈ spaceTimeSlice Q t ↔ (t, x) ∈ Q := Iff.rfl

/-- Every time slice of an open space-time set is open. -/
theorem IsOpen.spaceTimeSlice {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    (hQ : IsOpen Q) (t : ℝ) : IsOpen (TauCeti.PDE.spaceTimeSlice Q t) :=
  hQ.preimage (continuous_const.prodMk continuous_id)

/-- Every time slice of a bounded space-time set in a pseudometric space is bounded. -/
theorem isBounded_spaceTimeSlice {E : Type*} [PseudoMetricSpace E] {Q : Set (ℝ × E)}
    (hQ : Bornology.IsBounded Q) (t : ℝ) :
    Bornology.IsBounded (TauCeti.PDE.spaceTimeSlice Q t) := by
  rcases (spaceTimeSlice Q t).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · rw [hemp]; exact isBounded_empty
  · obtain ⟨r, hr⟩ := hQ.subset_closedBall (t, x₀)
    refine isBounded_iff_subset_closedBall x₀ |>.mpr ⟨r, fun x hx ↦ ?_⟩
    have hprod := hr (mem_spaceTimeSlice.mp hx)
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hprod
    exact hprod.2

/-- Monotonicity of `spaceTimeSlice` under set inclusion. -/
theorem spaceTimeSlice_mono {E : Type*} {Q₁ Q₂ : Set (ℝ × E)} (hsub : Q₁ ⊆ Q₂) (t : ℝ) :
    spaceTimeSlice Q₁ t ⊆ spaceTimeSlice Q₂ t := fun _ hx ↦ hsub hx

/-- `IsBoundedOpenSpaceTime Q` holds when `Q ⊆ ℝ × E` is open and bounded. -/
def IsBoundedOpenSpaceTime {E : Type*} [TopologicalSpace E] [Bornology E]
    (Q : Set (ℝ × E)) : Prop :=
  IsOpen Q ∧ Bornology.IsBounded Q

/-- Definitional unfolding of `IsBoundedOpenSpaceTime`. -/
theorem isBoundedOpenSpaceTime_def {E : Type*} [TopologicalSpace E] [Bornology E]
    (Q : Set (ℝ × E)) : IsBoundedOpenSpaceTime Q ↔ IsOpen Q ∧ Bornology.IsBounded Q := Iff.rfl

/-- Simp characterization of `IsBoundedOpenSpaceTime`. -/
@[simp, grind =]
theorem isBoundedOpenSpaceTime_iff {E : Type*} [TopologicalSpace E] [Bornology E]
    {Q : Set (ℝ × E)} : IsBoundedOpenSpaceTime Q ↔ IsOpen Q ∧ Bornology.IsBounded Q := Iff.rfl

/-- Openness projection from `IsBoundedOpenSpaceTime`. -/
theorem IsBoundedOpenSpaceTime.isOpen {E : Type*} [TopologicalSpace E] [Bornology E]
    {Q : Set (ℝ × E)} (hQ : IsBoundedOpenSpaceTime Q) : IsOpen Q := hQ.1

/-- Boundedness projection from `IsBoundedOpenSpaceTime`. -/
theorem IsBoundedOpenSpaceTime.isBounded {E : Type*} [TopologicalSpace E] [Bornology E]
    {Q : Set (ℝ × E)} (hQ : IsBoundedOpenSpaceTime Q) : Bornology.IsBounded Q := hQ.2

/-- Open product cylinder `Ioo a b ×ˢ ball x₀ r` is bounded and open in `ℝ × E`. -/
theorem isBoundedOpenSpaceTime_prod_Ioo_ball {E : Type*} [PseudoMetricSpace E]
    (a b : ℝ) (x₀ : E) (r : ℝ) :
    IsBoundedOpenSpaceTime (Ioo a b ×ˢ Metric.ball x₀ r) :=
  ⟨isOpen_Ioo.prod isOpen_ball, Bornology.IsBounded.prod (isBounded_Ioo a b) isBounded_ball⟩

/-- `HasForwardPathIn Q t x u y` asserts that `t ≤ u` and there exists a continuous spatial
trajectory `γ : ℝ → E` on `[t, u]` with `γ t = x`, `γ u = y`, and `(s, γ s) ∈ Q` for all
`s ∈ [t, u]`. -/
def HasForwardPathIn {E : Type*} [TopologicalSpace E] (Q : Set (ℝ × E))
    (t : ℝ) (x : E) (u : ℝ) (y : E) : Prop :=
  t ≤ u ∧ ∃ γ : ℝ → E, ContinuousOn γ (Icc t u) ∧ γ t = x ∧ γ u = y ∧
    ∀ s ∈ Icc t u, (s, γ s) ∈ Q

/-- Definitional unfolding of `HasForwardPathIn`. -/
theorem hasForwardPathIn_def {E : Type*} [TopologicalSpace E] (Q : Set (ℝ × E))
    (t : ℝ) (x : E) (u : ℝ) (y : E) :
    HasForwardPathIn Q t x u y ↔
      t ≤ u ∧ ∃ γ : ℝ → E, ContinuousOn γ (Icc t u) ∧ γ t = x ∧ γ u = y ∧
        ∀ s ∈ Icc t u, (s, γ s) ∈ Q := Iff.rfl

/-- Simp characterization of `HasForwardPathIn`. -/
@[simp, grind =]
theorem hasForwardPathIn_iff {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    {t u : ℝ} {x y : E} :
    HasForwardPathIn Q t x u y ↔
      t ≤ u ∧ ∃ γ : ℝ → E, ContinuousOn γ (Icc t u) ∧ γ t = x ∧ γ u = y ∧
        ∀ s ∈ Icc t u, (s, γ s) ∈ Q := Iff.rfl

/-- Time ordering `t ≤ u` from `HasForwardPathIn Q t x u y`. -/
theorem HasForwardPathIn.le {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    {t u : ℝ} {x y : E} (h : HasForwardPathIn Q t x u y) : t ≤ u := h.1

/-- Start point `(t, x)` belongs to `Q` whenever `HasForwardPathIn Q t x u y`. -/
theorem HasForwardPathIn.mem_left {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    {t u : ℝ} {x y : E} (h : HasForwardPathIn Q t x u y) : (t, x) ∈ Q := by
  obtain ⟨htu, γ, _, hγt, _, hγQ⟩ := h
  exact hγt ▸ hγQ t ⟨le_rfl, htu⟩

/-- Terminal point `(u, y)` belongs to `Q` whenever `HasForwardPathIn Q t x u y`. -/
theorem HasForwardPathIn.mem_right {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    {t u : ℝ} {x y : E} (h : HasForwardPathIn Q t x u y) : (u, y) ∈ Q := by
  obtain ⟨htu, γ, _, _, hγu, hγQ⟩ := h
  exact hγu ▸ hγQ u ⟨htu, le_rfl⟩

/-- Monotonicity of `HasForwardPathIn` under domain enlargement `Q₁ ⊆ Q₂`. -/
theorem HasForwardPathIn.mono {E : Type*} [TopologicalSpace E] {Q₁ Q₂ : Set (ℝ × E)}
    (hsub : Q₁ ⊆ Q₂) {t u : ℝ} {x y : E} (h : HasForwardPathIn Q₁ t x u y) :
    HasForwardPathIn Q₂ t x u y := by
  obtain ⟨htu, γ, hcont, hγt, hγu, hγQ⟩ := h
  exact ⟨htu, γ, hcont, hγt, hγu, fun s hs ↦ hsub (hγQ s hs)⟩

/-- Reflexivity of `HasForwardPathIn` at any point `(t, x) ∈ Q`. -/
theorem HasForwardPathIn.refl {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    {t : ℝ} {x : E} (hx : (t, x) ∈ Q) : HasForwardPathIn Q t x t x :=
  ⟨le_rfl, fun _ ↦ x, continuousOn_const, rfl, rfl, fun s hs ↦ by
    have hs_eq : s = t := le_antisymm hs.2 hs.1
    simpa [hs_eq] using hx⟩

/-- Concatenation transitivity of `HasForwardPathIn`. -/
theorem HasForwardPathIn.trans {E : Type*} [TopologicalSpace E] {Q : Set (ℝ × E)}
    {t s u : ℝ} {x z y : E} (h₁ : HasForwardPathIn Q t x s z)
    (h₂ : HasForwardPathIn Q s z u y) : HasForwardPathIn Q t x u y := by
  classical
  obtain ⟨hts, γ₁, hc₁, hγ₁t, hγ₁s, hQ₁⟩ := h₁
  obtain ⟨hsu, γ₂, hc₂, hγ₂s, hγ₂u, hQ₂⟩ := h₂
  refine ⟨hts.trans hsu, fun r ↦ if r ≤ s then γ₁ r else γ₂ r, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · have hagree₁ : Set.EqOn (fun r ↦ if r ≤ s then γ₁ r else γ₂ r) γ₁ (Icc t s) := fun r hr ↦ by
      dsimp only
      split_ifs with hrs
      · rfl
      · exact absurd hr.2 hrs
    have hagree₂ : Set.EqOn (fun r ↦ if r ≤ s then γ₁ r else γ₂ r) γ₂ (Icc s u) := fun r hr ↦ by
      dsimp only
      split_ifs with hrs
      · have hrs_eq : r = s := le_antisymm hrs hr.1
        rw [hrs_eq, hγ₁s, hγ₂s]
      · rfl
    rw [← Icc_union_Icc_eq_Icc hts hsu]
    exact (hc₁.congr hagree₁).union_of_isClosed (hc₂.congr hagree₂) isClosed_Icc isClosed_Icc
  · simp [hts, hγ₁t]
  · dsimp only
    split_ifs with hus
    · have hus_eq : u = s := le_antisymm hus hsu
      rw [hus_eq, hγ₁s, ← hγ₂s, ← hus_eq, hγ₂u]
    · exact hγ₂u
  · by_cases hrs : r ≤ s
    · simpa [hrs] using hQ₁ r ⟨hr.1, hrs⟩
    · simpa [hrs] using hQ₂ r ⟨(not_le.mp hrs).le, hr.2⟩

/-- **Convex-slice forward path existence**: if `Q ⊆ ℝ × E` is open, `t < u`, `(t, x), (u, y) ∈ Q`,
the initial and terminal time slices `spaceTimeSlice Q t` and `spaceTimeSlice Q u` are convex, and
a continuous spine `σ : ℝ → E` satisfies `(s, σ s) ∈ Q` for all `s ∈ [t, u]`, then
`HasForwardPathIn Q t x u y` holds. -/
theorem exists_forward_path_of_convex_slices {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set (ℝ × E)} (hQ : IsOpen Q) {t u : ℝ} (htu : t < u)
    {x y : E} (hx : (t, x) ∈ Q) (hy : (u, y) ∈ Q)
    (hconv_t : Convex ℝ (spaceTimeSlice Q t)) (hconv_u : Convex ℝ (spaceTimeSlice Q u))
    {σ : ℝ → E} (hσ_cont : ContinuousOn σ (Icc t u))
    (hσ_in : ∀ s ∈ Icc t u, (s, σ s) ∈ Q) :
    HasForwardPathIn Q t x u y := by
  let seg₀ : ℝ → E := fun r ↦ (1 - r) • x + r • σ t
  let seg₁ : ℝ → E := fun r ↦ (1 - r) • σ u + r • y
  let K₀ : Set (ℝ × E) := (fun r ↦ (t, seg₀ r)) '' Icc (0 : ℝ) 1
  let K₁ : Set (ℝ × E) := (fun r ↦ (u, seg₁ r)) '' Icc (0 : ℝ) 1
  have hseg₀_cont : Continuous seg₀ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hseg₁_cont : Continuous seg₁ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image (continuous_const.prodMk hseg₀_cont)
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image (continuous_const.prodMk hseg₁_cont)
  have hK₀_sub : K₀ ⊆ Q := by
    rintro _ ⟨r, hr, rfl⟩
    exact hconv_t hx (hσ_in t ⟨le_rfl, htu.le⟩) (sub_nonneg.mpr hr.2) hr.1 (by ring)
  have hK₁_sub : K₁ ⊆ Q := by
    rintro _ ⟨r, hr, rfl⟩
    exact hconv_u (hσ_in u ⟨htu.le, le_rfl⟩) hy (sub_nonneg.mpr hr.2) hr.1 (by ring)
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hK₀_comp.exists_thickening_subset_open hQ hK₀_sub
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := hK₁_comp.exists_thickening_subset_open hQ hK₁_sub
  have ht_mem : t ∈ Icc t u := ⟨le_rfl, htu.le⟩
  have hu_mem : u ∈ Icc t u := ⟨htu.le, le_rfl⟩
  have hσt := Metric.continuousWithinAt_iff.mp (hσ_cont t ht_mem) ε₀ hε₀_pos
  have hσu := Metric.continuousWithinAt_iff.mp (hσ_cont u hu_mem) ε₁ hε₁_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hσt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hσu
  set θ : ℝ := min (min (ε₀ / 2) (ε₁ / 2)) (min (min (δ₀ / 2) (δ₁ / 2)) ((u - t) / 3))
  have hθ_pos : 0 < θ := by
    have : 0 < u - t := sub_pos.mpr htu
    positivity
  have hθ_le_u_sub_t : t + θ ≤ u - θ := by
    have hθ3 : θ ≤ (u - t) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hθ_lt_ε₀ : θ < ε₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀_pos)
  have hθ_lt_ε₁ : θ < ε₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₁_pos)
  have hθ_lt_δ₀ : θ < δ₀ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (min_le_left _ _) |>.trans_lt (half_lt_self hδ₀_pos)
  have hθ_lt_δ₁ : θ < δ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (min_le_right _ _) |>.trans_lt (half_lt_self hδ₁_pos)
  have hleft_in : (t + θ, σ (t + θ)) ∈ Q := hσ_in (t + θ) ⟨by linarith, by linarith⟩
  have hright_in : (u - θ, σ (u - θ)) ∈ Q := hσ_in (u - θ) ⟨by linarith, by linarith⟩
  have hdist_σt : dist (σ (t + θ)) (σ t) < ε₀ := by
    refine hδ₀ (x := t + θ) ⟨by linarith, by linarith⟩ ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hθ_pos]
    exact hθ_lt_δ₀
  have hdist_σu : dist (σ (u - θ)) (σ u) < ε₁ := by
    refine hδ₁ (x := u - θ) ⟨by linarith, by linarith⟩ ?_
    rw [Real.dist_eq, show u - θ - u = -θ by ring, abs_neg, abs_of_pos hθ_pos]
    exact hθ_lt_δ₁
  let γ₁ : ℝ → E := fun s ↦ (1 - (s - t) / θ) • x + ((s - t) / θ) • σ (t + θ)
  let γ₂ : ℝ → E := fun s ↦ (1 - (s - (u - θ)) / θ) • σ (u - θ) + ((s - (u - θ)) / θ) • y
  have hp₁ : HasForwardPathIn Q t x (t + θ) (σ (t + θ)) := by
    refine ⟨by linarith, γ₁, ?_, ?_, ?_, fun s hs ↦ ?_⟩
    · have hlin : Continuous (fun s : ℝ ↦ (s - t) / θ) :=
        (continuous_id.sub continuous_const).div_const θ
      exact (((continuous_const.sub hlin).smul continuous_const).add
        (hlin.smul continuous_const)).continuousOn
    · simp [γ₁]
    · simp [γ₁, hθ_pos.ne']
    · set r : ℝ := (s - t) / θ
      have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hs.1) hθ_pos.le
      have hr1 : r ≤ 1 := (div_le_one hθ_pos).mpr (by linarith [hs.2])
      refine hε₀_sub (Metric.mem_thickening_iff.mpr ⟨(t, seg₀ r), ⟨r, ⟨hr0, hr1⟩, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
      · have hdiff : γ₁ s - seg₀ r = r • (σ (t + θ) - σ t) := by
          simp only [γ₁, seg₀, r, smul_sub]
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hr0, ← dist_eq_norm]
        exact (mul_le_of_le_one_left dist_nonneg hr1).trans_lt hdist_σt
  have hp₂ : HasForwardPathIn Q (t + θ) (σ (t + θ)) (u - θ) (σ (u - θ)) := by
    refine ⟨hθ_le_u_sub_t, σ, hσ_cont.mono (Icc_subset_Icc (by linarith) (by linarith)),
      rfl, rfl, fun s hs ↦ hσ_in s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hp₃ : HasForwardPathIn Q (u - θ) (σ (u - θ)) u y := by
    refine ⟨by linarith, γ₂, ?_, ?_, ?_, fun s hs ↦ ?_⟩
    · have hlin : Continuous (fun s : ℝ ↦ (s - (u - θ)) / θ) :=
        (continuous_id.sub continuous_const).div_const θ
      exact (((continuous_const.sub hlin).smul continuous_const).add
        (hlin.smul continuous_const)).continuousOn
    · simp [γ₂]
    · simp [γ₂, show u - (u - θ) = θ by ring, hθ_pos.ne']
    · set r : ℝ := (s - (u - θ)) / θ
      have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hs.1) hθ_pos.le
      have hr1 : r ≤ 1 := (div_le_one hθ_pos).mpr (by linarith [hs.2])
      refine hε₁_sub (Metric.mem_thickening_iff.mpr ⟨(u, seg₁ r), ⟨r, ⟨hr0, hr1⟩, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
        linarith [hs.1]
      · have hdiff : γ₂ s - seg₁ r = (1 - r) • (σ (u - θ) - σ u) := by
          simp only [γ₂, seg₁, r, smul_sub]
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1),
          ← dist_eq_norm]
        exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt hdist_σu
  exact (hp₁.trans hp₂).trans hp₃

/-- Any two points `x, y` in a ball at times `t < u` inside `Ioo a b ×ˢ ball x₀ r` are connected by
a forward-in-time path. -/
theorem hasForwardPathIn_prod_Ioo_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {x₀ x y : E} {r t u : ℝ} (hta : a < t) (htu : t < u) (hub : u < b)
    (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    HasForwardPathIn (Ioo a b ×ˢ Metric.ball x₀ r) t x u y := by
  have hzero_in : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self (Metric.pos_of_mem_ball hx)
  refine exists_forward_path_of_convex_slices (Q := Ioo a b ×ˢ Metric.ball x₀ r)
    (isOpen_Ioo.prod isOpen_ball) htu
    ⟨⟨hta, htu.trans hub⟩, hx⟩ ⟨⟨hta.trans htu, hub⟩, hy⟩ ?_ ?_
    (σ := fun _ ↦ x₀) continuousOn_const fun s hs ↦
      ⟨⟨hta.trans_le hs.1, hs.2.trans_lt hub⟩, hzero_in⟩
  · convert convex_ball x₀ r
    ext z; simp [hta, htu.trans hub]
  · convert convex_ball x₀ r
    ext z; simp [hta.trans htu, hub]

end SpaceTimeDomains

/-! ### 2. Parabolic Drift Regularity and Backward Kolmogorov PDE -/

section ParabolicDriftAndPDE

/-- `IsParabolicDriftOn Q α M L b` holds when `0 < α ≤ 1`, `0 ≤ M`, `0 ≤ L`, and the drift field
`b : ℝ → E → E` is uniformly bounded by `M`, `L`-Lipschitz in space, and `L`-Hölder of exponent
`α` in time on `Q`. -/
def IsParabolicDriftOn {E : Type*} [NormedAddCommGroup E] (Q : Set (ℝ × E))
    (α M L : ℝ) (b : ℝ → E → E) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ L ∧
    (∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → ‖b t x‖ ≤ M) ∧
    (∀ ⦃t : ℝ⦄ ⦃x y : E⦄, (t, x) ∈ Q → (t, y) ∈ Q → ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
    (∀ ⦃t s : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → (s, x) ∈ Q → ‖b t x - b s x‖ ≤ L * |t - s| ^ α)

/-- Definitional unfolding of `IsParabolicDriftOn`. -/
theorem isParabolicDriftOn_def {E : Type*} [NormedAddCommGroup E] (Q : Set (ℝ × E))
    (α M L : ℝ) (b : ℝ → E → E) :
    IsParabolicDriftOn Q α M L b ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ L ∧
        (∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → ‖b t x‖ ≤ M) ∧
        (∀ ⦃t : ℝ⦄ ⦃x y : E⦄, (t, x) ∈ Q → (t, y) ∈ Q → ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
        (∀ ⦃t s : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → (s, x) ∈ Q → ‖b t x - b s x‖ ≤ L * |t - s| ^ α) :=
  Iff.rfl

/-- Simp characterization of `IsParabolicDriftOn`. -/
@[simp, grind =]
theorem isParabolicDriftOn_iff {E : Type*} [NormedAddCommGroup E] {Q : Set (ℝ × E)}
    {α M L : ℝ} {b : ℝ → E → E} :
    IsParabolicDriftOn Q α M L b ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ L ∧
        (∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → ‖b t x‖ ≤ M) ∧
        (∀ ⦃t : ℝ⦄ ⦃x y : E⦄, (t, x) ∈ Q → (t, y) ∈ Q → ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
        (∀ ⦃t s : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → (s, x) ∈ Q → ‖b t x - b s x‖ ≤ L * |t - s| ^ α) :=
  Iff.rfl

/-- Domain restriction monotonicity of `IsParabolicDriftOn`. -/
theorem IsParabolicDriftOn.mono {E : Type*} [NormedAddCommGroup E] {Q₁ Q₂ : Set (ℝ × E)}
    (hsub : Q₁ ⊆ Q₂) {α M L : ℝ} {b : ℝ → E → E} (hb : IsParabolicDriftOn Q₂ α M L b) :
    IsParabolicDriftOn Q₁ α M L b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
    fun _ _ h ↦ hb.2.2.2.2.1 (hsub h),
    fun _ _ _ h₁ h₂ ↦ hb.2.2.2.2.2.1 (hsub h₁) (hsub h₂),
    fun _ _ _ h₁ h₂ ↦ hb.2.2.2.2.2.2 (hsub h₁) (hsub h₂)⟩

/-- Zero drift satisfies `IsParabolicDriftOn Q 1 0 0 0` on every domain `Q`. -/
theorem isParabolicDriftOn_zero {E : Type*} [NormedAddCommGroup E] (Q : Set (ℝ × E)) :
    IsParabolicDriftOn Q 1 0 0 0 := by
  refine ⟨zero_lt_one, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> simp

/-- Pointwise classical backward parabolic equation at `(t, x)`:
`∂_t v(t, x) + (1 / 2) Δ_x v(t, x) + fderiv ℝ (v t) x (b t x) = 0`. -/
def SolvesBackwardDriftHeatAt {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ v_t : ℝ,
    HasDerivAt (fun s ↦ v s x) v_t t ∧
    ContDiffAt ℝ 2 (v t) x ∧
    v_t + (1 / 2 : ℝ) * Δ (v t) x + fderiv ℝ (v t) x (b t x) = 0

/-- Definitional unfolding of `SolvesBackwardDriftHeatAt`. -/
theorem solvesBackwardDriftHeatAt_def {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    SolvesBackwardDriftHeatAt b v t x ↔
      ∃ v_t : ℝ,
        HasDerivAt (fun s ↦ v s x) v_t t ∧
        ContDiffAt ℝ 2 (v t) x ∧
        v_t + (1 / 2 : ℝ) * Δ (v t) x + fderiv ℝ (v t) x (b t x) = 0 :=
  Iff.rfl

/-- Simp characterization of `SolvesBackwardDriftHeatAt`. -/
@[simp, grind =]
theorem solvesBackwardDriftHeatAt_iff {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {x : EuclideanSpace ℝ ι} :
    SolvesBackwardDriftHeatAt b v t x ↔
      ∃ v_t : ℝ,
        HasDerivAt (fun s ↦ v s x) v_t t ∧
        ContDiffAt ℝ 2 (v t) x ∧
        v_t + (1 / 2 : ℝ) * Δ (v t) x + fderiv ℝ (v t) x (b t x) = 0 :=
  Iff.rfl

/-- Congruence of `SolvesBackwardDriftHeatAt` when two drift fields agree at `(t, x)`. -/
theorem SolvesBackwardDriftHeatAt.congr_drift {ι : Type*} [Fintype ι]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {x : EuclideanSpace ℝ ι}
    (hv : SolvesBackwardDriftHeatAt b₁ v t x) (heq : b₁ t x = b₂ t x) :
    SolvesBackwardDriftHeatAt b₂ v t x := by
  obtain ⟨v_t, hdt, hcd, hpde⟩ := hv
  exact ⟨v_t, hdt, hcd, by rwa [← heq]⟩

end ParabolicDriftAndPDE

/-! ### 3. Dirichlet Fundamental Solutions -/

section FundamentalSolutionPredicate

/-- `IsParabolicDirichletFundamentalSolution Q b p` states that `p t x u y` is a Dirichlet
fundamental solution of `∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩` on `Q`:
nonnegative, supported on `{t < u} ∩ Q × Q`, jointly Borel measurable, sub-Markov (`∫ p ≤ 1`),
satisfying Chapman–Kolmogorov, solving the backward Kolmogorov PDE inside `Q`, converging to the
Dirac delta as `(t, x) → (u⁻, x₀)`, and vanishing continuously at every boundary point admitting an
exterior spatial cylinder. -/
def IsParabolicDirichletFundamentalSolution {ι : Type*} [Fintype ι]
    (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  (∀ t x u y, 0 ≤ p t x u y) ∧
  (∀ t x u y, ¬ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q) → p t x u y = 0) ∧
  Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
    p q.1.1 q.1.2 q.2.1 q.2.2) ∧
  (∀ t x u, t < u → (t, x) ∈ Q →
    Integrable (fun y : EuclideanSpace ℝ ι ↦ p t x u y) ∧
    ∫ y : EuclideanSpace ℝ ι, p t x u y ≤ 1) ∧
  (∀ t s u x y, t < s → s < u → (t, x) ∈ Q → (u, y) ∈ Q →
    p t x u y = ∫ z : EuclideanSpace ℝ ι, p t x s z * p s z u y) ∧
  (∀ t x u y, t < u → (t, x) ∈ Q → (u, y) ∈ Q →
    SolvesBackwardDriftHeatAt b (fun s z ↦ p s z u y) t x) ∧
  (∀ (u : ℝ) (x₀ : EuclideanSpace ℝ ι), (u, x₀) ∈ Q →
    ∀ (φ : EuclideanSpace ℝ ι → ℝ), Continuous φ → (∃ C : ℝ, ∀ y, |φ y| ≤ C) →
      Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ ∫ y, p tx.1 tx.2 u y * φ y)
        (𝓝[{tx ∈ Q | tx.1 < u}] (u, x₀)) (𝓝 (φ x₀))) ∧
  (∀ (t₀ u : ℝ) (x₀ y z : EuclideanSpace ℝ ι) (δ r : ℝ),
    0 < δ → 0 < r → t₀ < u → (u, y) ∈ Q → dist x₀ z = r →
    (∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ w ∈ Metric.ball z r, (s, w) ∉ Q) →
    Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ p tx.1 tx.2 u y)
      (𝓝[{tx ∈ Q | tx.1 < u}] (t₀, x₀)) (𝓝 0))

/-- Definitional unfolding of `IsParabolicDirichletFundamentalSolution`. -/
theorem isParabolicDirichletFundamentalSolution_def {ι : Type*} [Fintype ι]
    (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsParabolicDirichletFundamentalSolution Q b p ↔
      (∀ t x u y, 0 ≤ p t x u y) ∧
      (∀ t x u y, ¬ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q) → p t x u y = 0) ∧
      Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        p q.1.1 q.1.2 q.2.1 q.2.2) ∧
      (∀ t x u, t < u → (t, x) ∈ Q →
        Integrable (fun y : EuclideanSpace ℝ ι ↦ p t x u y) ∧
        ∫ y : EuclideanSpace ℝ ι, p t x u y ≤ 1) ∧
      (∀ t s u x y, t < s → s < u → (t, x) ∈ Q → (u, y) ∈ Q →
        p t x u y = ∫ z : EuclideanSpace ℝ ι, p t x s z * p s z u y) ∧
      (∀ t x u y, t < u → (t, x) ∈ Q → (u, y) ∈ Q →
        SolvesBackwardDriftHeatAt b (fun s z ↦ p s z u y) t x) ∧
      (∀ (u : ℝ) (x₀ : EuclideanSpace ℝ ι), (u, x₀) ∈ Q →
        ∀ (φ : EuclideanSpace ℝ ι → ℝ), Continuous φ → (∃ C : ℝ, ∀ y, |φ y| ≤ C) →
          Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ ∫ y, p tx.1 tx.2 u y * φ y)
            (𝓝[{tx ∈ Q | tx.1 < u}] (u, x₀)) (𝓝 (φ x₀))) ∧
      (∀ (t₀ u : ℝ) (x₀ y z : EuclideanSpace ℝ ι) (δ r : ℝ),
        0 < δ → 0 < r → t₀ < u → (u, y) ∈ Q → dist x₀ z = r →
        (∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ w ∈ Metric.ball z r, (s, w) ∉ Q) →
        Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ p tx.1 tx.2 u y)
          (𝓝[{tx ∈ Q | tx.1 < u}] (t₀, x₀)) (𝓝 0)) :=
  Iff.rfl

section Projections

variable {ι : Type*} [Fintype ι] {Q : Set (ℝ × EuclideanSpace ℝ ι)}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ}

/-- Nonnegativity of a parabolic Dirichlet fundamental solution. -/
theorem IsParabolicDirichletFundamentalSolution.nonneg
    (hp : IsParabolicDirichletFundamentalSolution Q b p) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) : 0 ≤ p t x u y :=
  hp.1 t x u y

/-- Vanishing outside `{t < u} ∩ Q × Q`. -/
theorem IsParabolicDirichletFundamentalSolution.eq_zero_of_not_mem
    (hp : IsParabolicDirichletFundamentalSolution Q b p) {t u : ℝ}
    {x y : EuclideanSpace ℝ ι} (h : ¬ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q)) :
    p t x u y = 0 :=
  hp.2.1 t x u y h

/-- Joint Borel measurability of `p`. -/
theorem IsParabolicDirichletFundamentalSolution.measurable
    (hp : IsParabolicDirichletFundamentalSolution Q b p) :
    Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      p q.1.1 q.1.2 q.2.1 q.2.2) :=
  hp.2.2.1

/-- Spatial integrability of `y ↦ p t x u y` on `EuclideanSpace ℝ ι`. -/
theorem IsParabolicDirichletFundamentalSolution.integrable
    (hp : IsParabolicDirichletFundamentalSolution Q b p) {t u : ℝ} (htu : t < u)
    {x : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ p t x u y) :=
  (hp.2.2.2.1 t x u htu hx).1

/-- Sub-Markov mass bound `∫ y, p t x u y ≤ 1`. -/
theorem IsParabolicDirichletFundamentalSolution.integral_le_one
    (hp : IsParabolicDirichletFundamentalSolution Q b p) {t u : ℝ} (htu : t < u)
    {x : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) :
    ∫ y : EuclideanSpace ℝ ι, p t x u y ≤ 1 :=
  (hp.2.2.2.1 t x u htu hx).2

/-- Chapman–Kolmogorov semigroup identity for `p`. -/
theorem IsParabolicDirichletFundamentalSolution.chapman_kolmogorov
    (hp : IsParabolicDirichletFundamentalSolution Q b p) {t s u : ℝ}
    (hts : t < s) (hsu : s < u) {x y : EuclideanSpace ℝ ι}
    (hx : (t, x) ∈ Q) (hy : (u, y) ∈ Q) :
    p t x u y = ∫ z : EuclideanSpace ℝ ι, p t x s z * p s z u y :=
  hp.2.2.2.2.1 t s u x y hts hsu hx hy

/-- Backward Kolmogorov PDE holds pointwise inside `Q` for `t < u`. -/
theorem IsParabolicDirichletFundamentalSolution.solvesBackwardDriftHeatAt
    (hp : IsParabolicDirichletFundamentalSolution Q b p) {t u : ℝ} (htu : t < u)
    {x y : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) (hy : (u, y) ∈ Q) :
    SolvesBackwardDriftHeatAt b (fun s z ↦ p s z u y) t x :=
  hp.2.2.2.2.2.1 t x u y htu hx hy

/-- Strict positivity of the spatial transition integral `∫ y in B, p t x u y` on any
positive-measure Borel set `B` where `p t x u y > 0`. -/
theorem IsParabolicDirichletFundamentalSolution.setIntegral_pos_of_forall_pos
    (hp : IsParabolicDirichletFundamentalSolution Q b p) {t u : ℝ} (htu : t < u)
    {x : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) {B : Set (EuclideanSpace ℝ ι)}
    (hB_pos : 0 < volume B) (hpos : ∀ y ∈ B, 0 < p t x u y) :
    0 < ∫ y in B, p t x u y := by
  have hint : Integrable (fun y : EuclideanSpace ℝ ι ↦ p t x u y) (volume.restrict B) :=
    Integrable.integrableOn (hp.integrable htu hx)
  have hnonneg : ∀ᵐ y ∂(volume.restrict B), 0 ≤ p t x u y :=
    Eventually.of_forall fun y ↦ hp.nonneg t x u y
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : B ⊆ Function.support (fun y ↦ p t x u y) := fun y hy ↦ (hpos y hy).ne'
  exact hB_pos.trans_le (measure_mono (subset_inter hsub Subset.rfl))

end Projections

end FundamentalSolutionPredicate

end TauCeti.PDE
