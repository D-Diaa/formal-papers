module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelTree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Covering-Space Lifting, Free-Homotopy Monodromy, and Piecewise Tree Length Bound

Provides two general topological and metric-tree tools in `PaperLib.Geometry.StrebelDessinModuli`,
together with backwards-compatible specializations in `TauCeti.RiemannSurface`:

1. **Uniform local sections, covering maps, path lifting, and free-homotopy monodromy**: for an
   arbitrary map `π : E → X` between topological spaces satisfying `HasUniformLocalSections π`
   (which is implied by the textbook disjoint-sheet covering condition `IsEvenlyCovered π`),
   establishes unique path lifting (`HasUniformLocalSections.lift_unique_on_Icc`, for Hausdorff
   `E`), existence of path lifts (`HasUniformLocalSections.exists_path_lift_Icc`), and invariance
   of deck-transformation monodromy under free loop homotopies
   (`HasUniformLocalSections.free_homotopy_monodromy`).
2. **Piecewise tree length bound (`dist_le_integral_of_edge_bound`)**: bounds
   `dist (βLift a) (βLift b)` by `∫ u in a..b, M u` from single-open-edge integral bounds on
   `TreePt G v₀` via the `t_first / t_last` decomposition.

## Main declarations

* `PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections`,
  `PaperLib.Geometry.StrebelDessinModuli.IsEvenlyCovered`,
  `PaperLib.Geometry.StrebelDessinModuli.IsEvenlyCovered.hasUniformLocalSections`.
* `PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.lift_unique_on_Icc`,
  `PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.exists_path_lift_Icc`,
  `PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.free_homotopy_monodromy`.
* `PaperLib.Geometry.StrebelDessinModuli.dist_le_integral_of_edge_bound`.
* Legacy `TauCeti.RiemannSurface` specializations preserving downstream API compatibility.
-/

noncomputable section

open scoped Topology
open Set Filter Metric

namespace PaperLib.Geometry.StrebelDessinModuli

private def gridPt (a b : ℝ) (N k : ℕ) : ℝ :=
  a + (k : ℝ) * (b - a) / (N : ℝ)

private theorem gridPt_zero (a b : ℝ) (N : ℕ) : gridPt a b N 0 = a := by
  simp [gridPt]

private theorem gridPt_self (a b : ℝ) {N : ℕ} (hN : 0 < N) : gridPt a b N N = b := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [gridPt]
  field_simp [hN_ne]
  ring

private theorem gridPt_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    gridPt a b N j ≤ gridPt a b N k := by
  simp only [gridPt]
  have h1 : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have h2 : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  linarith [mul_div_assoc (j : ℝ) (b - a) (N : ℝ), mul_div_assoc (k : ℝ) (b - a) (N : ℝ)]

private theorem gridPt_succ_sub (a b : ℝ) (N k : ℕ) :
    gridPt a b N (k + 1) - gridPt a b N k = (b - a) / (N : ℝ) := by
  simp only [gridPt, Nat.cast_add, Nat.cast_one]
  ring

/-! ### Uniform Local Sections, Covering Maps, Path Lifting, and Monodromy -/

/-- A continuous map `π : E → X` has uniform local sections if every point of `X` has an open
neighborhood `U` over which every preimage `x ∈ π ⁻¹' U` lies in an open set `S` mapped
homeomorphically onto `U` by `π` with continuous inverse `σ`.

Unlike the textbook covering-map condition `IsEvenlyCovered`, this weaker hypothesis does not
require the open sheets `S` to be pairwise disjoint, yet it already suffices for path lifting,
uniqueness of lifts (when `E` is Hausdorff), and free-homotopy monodromy invariance. -/
@[expose] public def HasUniformLocalSections {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] (π : E → X) : Prop :=
  Continuous π ∧
    ∀ z : X, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
      ∀ x : E, π x ∈ U →
        ∃ (S : Set E) (σ : X → E),
          IsOpen S ∧ x ∈ S ∧ ContinuousOn σ U ∧ MapsTo σ U S ∧
          (∀ y ∈ U, π (σ y) = y) ∧ (∀ x' ∈ S, σ (π x') = x')

/-- A continuous map `π : E → X` is evenly covered (a covering map in the textbook sense) if
every point `z : X` has an open neighborhood `U` whose preimage `π ⁻¹' U` is partitioned into
a family `𝒮` of pairwise disjoint open sheets, each mapped homeomorphically onto `U` by `π`
with a continuous local section. -/
@[expose] public def IsEvenlyCovered {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (π : E → X) : Prop :=
  Continuous π ∧
    ∀ z : X, ∃ (U : Set X) (𝒮 : Set (Set E)),
      IsOpen U ∧ z ∈ U ∧
      (π ⁻¹' U = ⋃₀ 𝒮) ∧
      (∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
      ∀ S ∈ 𝒮, IsOpen S ∧
        ∃ σ : X → E, ContinuousOn σ U ∧ MapsTo σ U S ∧
          (∀ y ∈ U, π (σ y) = y) ∧ (∀ x' ∈ S, σ (π x') = x')

/-- Every textbook evenly covered map has uniform local sections. -/
public theorem IsEvenlyCovered.hasUniformLocalSections {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {π : E → X} (hπ : IsEvenlyCovered π) :
    HasUniformLocalSections π := by
  refine ⟨hπ.1, fun z ↦ ?_⟩
  obtain ⟨U, 𝒮, hU_open, hzU, hpart, _, hsheets⟩ := hπ.2 z
  refine ⟨U, hU_open, hzU, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ ⋃₀ 𝒮 := by
    rw [← hpart]
    exact hx
  obtain ⟨S, hS_mem, hxS⟩ := mem_sUnion.mp hx_mem
  obtain ⟨hS_open, σ, hσ_cont, hσ_maps, hπσ, hσπ⟩ := hsheets S hS_mem
  exact ⟨S, σ, hS_open, hxS, hσ_cont, hσ_maps, hπσ, hσπ⟩

/-- Uniqueness of continuous lifts on any connected interval `Icc a b` into a Hausdorff space. -/
public theorem HasUniformLocalSections.lift_unique_on_Icc {E X : Type*} [TopologicalSpace E]
    [T2Space E] [TopologicalSpace X] {π : E → X} (hπ : HasUniformLocalSections π)
    {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → E} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b))
    (hproj : ∀ t ∈ Icc a b, π (f₁ t) = π (f₂ t)) (hinit : f₁ a = f₂ a) :
    ∀ t ∈ Icc a b, f₁ t = f₂ t := by
  let g₁ : Icc a b → E := fun t ↦ f₁ t.1
  let g₂ : Icc a b → E := fun t ↦ f₂ t.1
  have hg₁ : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp hf₁
  have hg₂ : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp hf₂
  let A : Set (Icc a b) := {t | g₁ t = g₂ t}
  have hA_closed : IsClosed A := isClosed_eq hg₁ hg₂
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hU_open, hU_mem, hsheets⟩ := hπ.2 (π (g₁ t))
    obtain ⟨S, σ, hS_open, hxS, _, _, _, hσπ⟩ := hsheets (g₁ t) hU_mem
    have hmem : t ∈ g₁ ⁻¹' S ∩ g₂ ⁻¹' S := by
      refine ⟨hxS, ?_⟩
      change g₂ t ∈ S
      rw [← show g₁ t = g₂ t from ht]
      exact hxS
    refine Filter.mem_of_superset
      (((hS_open.preimage hg₁).inter (hS_open.preimage hg₂)).mem_nhds hmem) ?_
    intro s ⟨hs1, hs2⟩
    change g₁ s = g₂ s
    rw [← hσπ (g₁ s) hs1, ← hσπ (g₂ s) hs2, hproj s.1 s.2]
  have hpre : PreconnectedSpace (Icc a b) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := a) (b := b))
  have hA_ne : A.Nonempty := ⟨⟨a, left_mem_Icc.mpr hab⟩, hinit⟩
  have hA_univ : A = univ := @IsClopen.eq_univ _ _ hpre A ⟨hA_closed, hA_open⟩ hA_ne
  intro t ht
  have : (⟨t, ht⟩ : Icc a b) ∈ A := hA_univ ▸ mem_univ _
  exact this

/-- Every continuous path `γ` on `Icc a b` admits a continuous lift starting at any preimage
`x₀`. -/
public theorem HasUniformLocalSections.exists_path_lift_Icc {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {π : E → X} (hπ : HasUniformLocalSections π) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc a b)) {x₀ : E} (hx₀ : π x₀ = γ a) :
    ∃ γLift : ℝ → E, ContinuousOn γLift (Icc a b) ∧ γLift a = x₀ ∧
      ∀ t ∈ Icc a b, π (γLift t) = γ t := by
  by_cases heq : a = b
  · subst heq
    refine ⟨fun _ ↦ x₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    have : t = a := le_antisymm ht.2 ht.1
    rw [this, hx₀]
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  -- Construct a finite uniform grid on `Icc a b` where each subinterval maps into an open set `U`
  -- with uniform local sections.
  have hcov : ∀ t ∈ Icc a b, ∃ δ > 0, ∃ U : Set X, IsOpen U ∧
      ∀ s ∈ Icc a b, |s - t| < δ → γ s ∈ U ∧
        ∀ x : E, π x ∈ U →
          ∃ (S : Set E) (σ : X → E),
            IsOpen S ∧ x ∈ S ∧ ContinuousOn σ U ∧ MapsTo σ U S ∧
            (∀ y ∈ U, π (σ y) = y) ∧ (∀ x' ∈ S, σ (π x') = x') := by
    intro t ht
    obtain ⟨U, hU_open, hU_mem, hsheets⟩ := hπ.2 (γ t)
    have hnhds : γ ⁻¹' U ∈ 𝓝[Icc a b] t :=
      hγ t ht (hU_open.mem_nhds hU_mem)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    exact ⟨δ, hδ, U, hU_open, fun s hs hst ↦
      ⟨hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩, hsheets⟩⟩
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  choose δ hδ_pos U hU_open hU_prop using hcov
  -- Use Lebesgue number lemma on the open cover `t ↦ ball t (δ t ht)`.
  let ι := {t : ℝ // t ∈ Icc a b}
  let c : ι → Set ℝ := fun t ↦ Metric.ball t.1 (δ t.1 t.2)
  have hc_open : ∀ i : ι, IsOpen (c i) := fun _ ↦ Metric.isOpen_ball
  have hc_cov : Icc a b ⊆ ⋃ i : ι, c i := fun t ht ↦
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
  obtain ⟨ε, hε_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp hc_open hc_cov
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (sub_pos.mpr hab_lt) hε_pos]
  let pt : ℕ → ℝ := gridPt a b N
  have hpt0 : pt 0 = a := gridPt_zero a b N
  have hptN : pt N = b := gridPt_self a b hN_pos
  have hpt_mono : ∀ {j k : ℕ}, j ≤ k → pt j ≤ pt k := fun hjk ↦ gridPt_mono hab N hjk
  have hstep_lt : (b - a) / (N : ℝ) < ε := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_posR]
    linarith [(div_lt_iff₀ hε_pos).mp hN]
  -- Inductively lift on `Icc a (pt k)` for `0 ≤ k ≤ N`.
  have hlift_k : ∀ k ≤ N, ∃ f : ℝ → E,
      ContinuousOn f (Icc a (pt k)) ∧ f a = x₀ ∧ ∀ t ∈ Icc a (pt k), π (f t) = γ t := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ x₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
      rw [hpt0] at ht
      have : t = a := le_antisymm ht.2 ht.1
      rw [this, hx₀]
    | succ k ih =>
      obtain ⟨f, hf_cont, hfa, hf_proj⟩ := ih (Nat.le_of_succ_le hk)
      have hptk_mem : pt k ∈ Icc a b :=
        ⟨hpt0 ▸ hpt_mono (Nat.zero_le k), hptN ▸ hpt_mono (Nat.le_of_succ_le hk)⟩
      have hptk1_mem : pt (k + 1) ∈ Icc a b :=
        ⟨hpt0 ▸ hpt_mono (Nat.zero_le _), hptN ▸ hpt_mono hk⟩
      have hpt_le : pt k ≤ pt (k + 1) := hpt_mono (Nat.le_succ k)
      have hsub_ball : Icc (pt k) (pt (k + 1)) ⊆ Metric.ball (pt k) ε := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have hdiff : pt (k + 1) - pt k = (b - a) / (N : ℝ) := gridPt_succ_sub a b N k
        linarith [hs.2]
      obtain ⟨i, hi⟩ := hleb (pt k) hptk_mem
      have hstep_in : ∀ s ∈ Icc (pt k) (pt (k + 1)), γ s ∈ U i.1 i.2 := by
        intro s hs
        have hsb : s ∈ c i := hi (hsub_ball hs)
        rw [Metric.mem_ball, Real.dist_eq] at hsb
        exact (hU_prop i.1 i.2 s ⟨hptk_mem.1.trans hs.1, hs.2.trans hptk1_mem.2⟩ hsb).1
      have hfx_in : π (f (pt k)) ∈ U i.1 i.2 := by
        rw [hf_proj (pt k) ⟨hptk_mem.1, le_rfl⟩]
        exact hstep_in (pt k) ⟨le_rfl, hpt_le⟩
      have hsheets_i := (hU_prop i.1 i.2 (pt k) hptk_mem
        (by
          have h0 : pt k ∈ c i := hi (Metric.mem_ball_self hε_pos)
          rwa [Metric.mem_ball, Real.dist_eq] at h0)).2
      obtain ⟨S, σ, _, hfxS, hσ_cont, _, hπσ, hσπ⟩ := hsheets_i (f (pt k)) hfx_in
      let g : ℝ → E := fun t ↦ if t ≤ pt k then f t else σ (γ t)
      have hseam : σ (γ (pt k)) = f (pt k) := by
        rw [← hf_proj (pt k) ⟨hptk_mem.1, le_rfl⟩]
        exact hσπ (f (pt k)) hfxS
      have hg_cont : ContinuousOn g (Icc a (pt (k + 1))) := by
        have hI1 : Icc a (pt (k + 1)) = Icc a (pt k) ∪ Icc (pt k) (pt (k + 1)) :=
          (Icc_union_Icc_eq_Icc hptk_mem.1 hpt_le).symm
        rw [hI1]
        have hg1 : ContinuousOn g (Icc a (pt k)) :=
          hf_cont.congr (fun t ht ↦ by simp only [g, ht.2, ↓reduceIte])
        have hg2 : ContinuousOn g (Icc (pt k) (pt (k + 1))) := by
          have hσγ : ContinuousOn (fun t ↦ σ (γ t)) (Icc (pt k) (pt (k + 1))) :=
            hσ_cont.comp (hγ.mono (Icc_subset_Icc hptk_mem.1 hptk1_mem.2))
              (fun s hs ↦ hstep_in s hs)
          refine hσγ.congr (fun t ht ↦ ?_)
          change (if t ≤ pt k then f t else σ (γ t)) = σ (γ t)
          split_ifs with htle
          · have hteq : t = pt k := le_antisymm htle ht.1
            rw [hteq, hseam]
          · rfl
        exact ContinuousOn.union_of_isClosed hg1 hg2 isClosed_Icc isClosed_Icc
      refine ⟨g, hg_cont, ?_, fun t ht ↦ ?_⟩
      · simp only [g, hptk_mem.1, ↓reduceIte, hfa]
      · simp only [g]
        split_ifs with htle
        · exact hf_proj t ⟨ht.1, htle⟩
        · push Not at htle
          exact hπσ (γ t) (hstep_in t ⟨htle.le, ht.2⟩)
  obtain ⟨γLift, hcont, hinit, hproj⟩ := hlift_k N le_rfl
  rw [hptN] at hcont hproj
  exact ⟨γLift, hcont, hinit, hproj⟩

/-- Free-homotopy monodromy theorem: if `H` is a continuous homotopy of closed loops on `Icc a b`
in `X`, `π : E → X` has uniform local sections with `E` Hausdorff, `τ : E → E` is a continuous
deck transformation (`π ∘ τ = π`), and the lift of `H (0, ·)` starting at `x₀` has monodromy `τ`,
then the lift of `H (1, ·)` starting at the lifted basepoint track also has monodromy `τ`. -/
public theorem HasUniformLocalSections.free_homotopy_monodromy {E X : Type*}
    [TopologicalSpace E] [T2Space E] [TopologicalSpace X]
    {π : E → X} (hπ : HasUniformLocalSections π)
    {τ : E → E} (hτ_cont : Continuous τ) (hτ_eq : ∀ x : E, π (τ x) = π x)
    {a b : ℝ} (hab : a ≤ b)
    {H : ℝ × ℝ → X} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc a b))
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = H (s, b))
    {x₀ : E} (hx₀ : π x₀ = H (0, a))
    {α₀ : ℝ → E} (hα₀_cont : ContinuousOn α₀ (Icc a b))
    (hα₀_a : α₀ a = x₀) (hα₀_proj : ∀ t ∈ Icc a b, π (α₀ t) = H (0, t))
    (hα₀_b : α₀ b = τ x₀) :
    ∃ βLift : ℝ → E, ContinuousOn βLift (Icc a b) ∧
      (∀ t ∈ Icc a b, π (βLift t) = H (1, t)) ∧
      βLift b = τ (βLift a) := by
  -- Step 1: Lift the basepoint track `s ↦ H (s, a)` on `Icc 0 1` starting at `x₀`.
  have hbase_cont : ContinuousOn (fun s ↦ H (s, a)) (Icc 0 1) :=
    hH.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, left_mem_Icc.mpr hab⟩)
  obtain ⟨lam, hlam_cont, hlam_0, hlam_proj⟩ :=
    hπ.exists_path_lift_Icc zero_le_one hbase_cont hx₀
  -- Step 2: For each `s ∈ Icc 0 1`, choose the unique lift `α s` of `t ↦ H (s, t)` starting at
  -- `lam s`.
  have hslice_lift : ∀ s : Icc (0 : ℝ) 1, ∃ f : ℝ → E,
      ContinuousOn f (Icc a b) ∧ f a = lam s.1 ∧ ∀ t ∈ Icc a b, π (f t) = H (s.1, t) := by
    intro s
    have hsc : ContinuousOn (fun t ↦ H (s.1, t)) (Icc a b) :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨s.2, ht⟩)
    exact hπ.exists_path_lift_Icc hab hsc (hlam_proj s.1 s.2)
  choose α hα_cont hα_a hα_proj using hslice_lift
  -- Step 3: Prove `s ↦ α s b` is continuous on `Icc 0 1`.
  let endpt : ℝ → E := fun s ↦
    if hs : s ∈ Icc (0 : ℝ) 1 then α ⟨s, hs⟩ b else x₀
  have hendpt_cont : ContinuousOn endpt (Icc 0 1) := by
    intro s₀ hs₀
    by_cases hab_eq : a = b
    · subst hab_eq
      have heq_f : ∀ s ∈ Icc (0 : ℝ) 1, endpt s = lam s := fun s hs ↦ by
        simp only [endpt, hs, ↓reduceDIte, hα_a ⟨s, hs⟩]
      exact (hlam_cont s₀ hs₀).congr heq_f (heq_f s₀ hs₀)
    have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    -- Cover `t ↦ H (s₀, t)` on `Icc a b` by a uniform grid in `t` and a strip around `s₀`.
    have hcov : ∀ t ∈ Icc a b, ∃ δ > 0, ∃ U : Set X, IsOpen U ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc a b,
          |s - s₀| < δ → |t' - t| < δ → H (s, t') ∈ U) ∧
        ∀ x : E, π x ∈ U →
          ∃ (S : Set E) (σ : X → E),
            IsOpen S ∧ x ∈ S ∧ ContinuousOn σ U ∧ MapsTo σ U S ∧
            (∀ y ∈ U, π (σ y) = y) ∧ (∀ x' ∈ S, σ (π x') = x') := by
      intro t ht
      obtain ⟨U, hU_open, hU_mem, hsheets⟩ := hπ.2 (H (s₀, t))
      have hnhds : H ⁻¹' U ∈ 𝓝[Icc 0 1 ×ˢ Icc a b] (s₀, t) :=
        hH (s₀, t) ⟨hs₀, ht⟩ (hU_open.mem_nhds hU_mem)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hsub⟩ := hnhds
      refine ⟨δ, hδ, U, hU_open, fun s hs t' ht' hss htt ↦ ?_, hsheets⟩
      exact hsub ⟨by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rwa [Real.dist_eq], by rwa [Real.dist_eq]⟩, ⟨hs, ht'⟩⟩
    choose δ hδ_pos U hU_open hU_box hU_sheets using hcov
    let ι := {t : ℝ // t ∈ Icc a b}
    let c : ι → Set ℝ := fun i ↦ Metric.ball i.1 (δ i.1 i.2)
    obtain ⟨ε, hε_pos, hleb⟩ := lebesgue_number_lemma_of_metric (c := c) isCompact_Icc
      (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ mem_iUnion.mpr ⟨(⟨t, ht⟩ : ι), Metric.mem_ball_self (hδ_pos t ht)⟩)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero] at hN
      linarith [div_pos (sub_pos.mpr hab_lt) hε_pos]
    let pt : ℕ → ℝ := gridPt a b N
    have hpt0 : pt 0 = a := gridPt_zero a b N
    have hptN : pt N = b := gridPt_self a b hN_pos
    have hpt_mono : ∀ {j k : ℕ}, j ≤ k → pt j ≤ pt k := fun hjk ↦ gridPt_mono hab N hjk
    have hstep_lt : (b - a) / (N : ℝ) < ε := by
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_iff₀ hN_posR]
      linarith [(div_lt_iff₀ hε_pos).mp hN]
    -- Show by induction on `k ≤ N` that `s ↦ α s (pt k)` is `ContinuousWithinAt` at `s₀`.
    have hcont_k : ∀ k ≤ N, ContinuousWithinAt
        (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then α ⟨s, hs⟩ (pt k) else x₀)
        (Icc 0 1) s₀ := by
      intro k hk
      induction k with
      | zero =>
        rw [hpt0]
        refine (hlam_cont s₀ hs₀).congr (fun s hs ↦ ?_) (by simp [hs₀, hα_a])
        simp only [hs, ↓reduceDIte, hα_a]
      | succ k ih =>
        have hptk_mem : pt k ∈ Icc a b :=
          ⟨hpt0 ▸ hpt_mono (Nat.zero_le k), hptN ▸ hpt_mono (Nat.le_of_succ_le hk)⟩
        have hptk1_mem : pt (k + 1) ∈ Icc a b :=
          ⟨hpt0 ▸ hpt_mono (Nat.zero_le _), hptN ▸ hpt_mono hk⟩
        have hpt_le : pt k ≤ pt (k + 1) := hpt_mono (Nat.le_succ k)
        obtain ⟨i, hi⟩ := hleb (pt k) hptk_mem
        have hsub_ball : Icc (pt k) (pt (k + 1)) ⊆ c i := fun t ht ↦ hi (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hdiff : pt (k + 1) - pt k = (b - a) / (N : ℝ) := gridPt_succ_sub a b N k
          linarith [ht.2])
        have hbox : ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| < δ i.1 i.2 →
            ∀ t ∈ Icc (pt k) (pt (k + 1)), H (s, t) ∈ U i.1 i.2 := by
          intro s hs hss t ht
          have htc : t ∈ c i := hsub_ball ht
          rw [Metric.mem_ball, Real.dist_eq] at htc
          exact hU_box i.1 i.2 s hs t ⟨hptk_mem.1.trans ht.1, ht.2.trans hptk1_mem.2⟩ hss htc
        have hmem_s0 : π (α ⟨s₀, hs₀⟩ (pt k)) ∈ U i.1 i.2 := by
          rw [hα_proj ⟨s₀, hs₀⟩ (pt k) hptk_mem]
          exact hbox s₀ hs₀ (by simp [hδ_pos i.1 i.2]) (pt k) ⟨le_rfl, hpt_le⟩
        obtain ⟨S, σ, hS_open, hxS, hσ_cont, _, hπσ, hσπ⟩ :=
          hU_sheets i.1 i.2 (α ⟨s₀, hs₀⟩ (pt k)) hmem_s0
        -- For `s ∈ Icc 0 1` near `s₀`, `α s (pt k) ∈ S` and `|s - s₀| < δ i`.
        have hnear_S : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀,
            (if hs : s ∈ Icc (0 : ℝ) 1 then α ⟨s, hs⟩ (pt k) else x₀) ∈ S :=
          (ih (Nat.le_of_succ_le hk)) (by simpa [hs₀] using hS_open.mem_nhds hxS)
        have hnear_d : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀, |s - s₀| < δ i.1 i.2 := by
          refine Filter.mem_of_superset
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (hδ_pos i.1 i.2))) ?_
          intro s hs; rwa [Metric.mem_ball, Real.dist_eq] at hs
        have hnear_eq :
            (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then α ⟨s, hs⟩ (pt (k + 1)) else x₀)
              =ᶠ[𝓝[Icc (0 : ℝ) 1] s₀] (fun s ↦ σ (H (s, pt (k + 1)))) := by
          filter_upwards [self_mem_nhdsWithin, hnear_S, hnear_d] with s hs hS_s hds
          simp only [hs, ↓reduceDIte] at hS_s ⊢
          have hσ_lift : ContinuousOn (fun t ↦ σ (H (s, t))) (Icc (pt k) (pt (k + 1))) :=
            hσ_cont.comp
              (hH.comp (continuousOn_const.prodMk continuousOn_id)
                (fun t ht ↦ ⟨hs, hptk_mem.1.trans ht.1, ht.2.trans hptk1_mem.2⟩))
              (fun t ht ↦ hbox s hs hds t ht)
          have huniq := hπ.lift_unique_on_Icc hpt_le
            ((hα_cont ⟨s, hs⟩).mono (Icc_subset_Icc hptk_mem.1 hptk1_mem.2))
            hσ_lift
            (fun t ht ↦ by
              rw [hα_proj ⟨s, hs⟩ t ⟨hptk_mem.1.trans ht.1, ht.2.trans hptk1_mem.2⟩,
                hπσ (H (s, t)) (hbox s hs hds t ht)])
            (by
              rw [← hα_proj ⟨s, hs⟩ (pt k) hptk_mem, hσπ _ hS_s])
          exact huniq (pt (k + 1)) ⟨hpt_le, le_rfl⟩
        have hσH_cont : ContinuousWithinAt (fun s ↦ σ (H (s, pt (k + 1)))) (Icc 0 1) s₀ := by
          have hpair : ContinuousWithinAt (fun s : ℝ ↦ (s, pt (k + 1))) (Icc 0 1) s₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hH1 : ContinuousWithinAt (fun s ↦ H (s, pt (k + 1))) (Icc 0 1) s₀ :=
            ContinuousWithinAt.comp (g := H) (f := fun s : ℝ ↦ (s, pt (k + 1)))
              (hH (s₀, pt (k + 1)) ⟨hs₀, hptk1_mem⟩) hpair (fun s hs ↦ ⟨hs, hptk1_mem⟩)
          have hball : Icc (0 : ℝ) 1 ∩ Metric.ball s₀ (δ i.1 i.2) ∈
              𝓝[Icc (0 : ℝ) 1] s₀ :=
            inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (hδ_pos i.1 i.2)))
          have hmaps : MapsTo (fun s ↦ H (s, pt (k + 1)))
              (Icc 0 1 ∩ Metric.ball s₀ (δ i.1 i.2)) (U i.1 i.2) := by
            intro s ⟨hs, hsb⟩
            rw [Metric.mem_ball, Real.dist_eq] at hsb
            exact hbox s hs hsb (pt (k + 1)) ⟨hpt_le, le_rfl⟩
          exact Tendsto.comp
            (hσ_cont (H (s₀, pt (k + 1)))
              (hbox s₀ hs₀ (by simp [hδ_pos i.1 i.2]) (pt (k + 1)) ⟨hpt_le, le_rfl⟩))
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              hH1.tendsto (Filter.mem_of_superset hball hmaps))
        exact hσH_cont.congr_of_eventuallyEq hnear_eq
          (Filter.EventuallyEq.eq_of_nhdsWithin hnear_eq hs₀)
    have hfin := hcont_k N le_rfl
    rwa [hptN] at hfin
  -- Step 4: Compare `endpt` and `s ↦ τ (lam s)` via uniqueness of lifts on `Icc 0 1`.
  have hdeck_cont : ContinuousOn (fun s ↦ τ (lam s)) (Icc 0 1) :=
    hτ_cont.comp_continuousOn hlam_cont
  have hinit0 : endpt 0 = τ (lam 0) := by
    have hs0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    simp only [endpt, hs0, ↓reduceDIte, hlam_0]
    have huniq0 := hπ.lift_unique_on_Icc hab (hα_cont ⟨0, hs0⟩) hα₀_cont
      (fun t ht ↦ by rw [hα_proj ⟨0, hs0⟩ t ht, hα₀_proj t ht])
      (by rw [hα_a ⟨0, hs0⟩, hlam_0, hα₀_a])
    rw [huniq0 b (right_mem_Icc.mpr hab), hα₀_b]
  have hagree := hπ.lift_unique_on_Icc zero_le_one hendpt_cont hdeck_cont
    (fun s hs ↦ by
      simp only [endpt, hs, ↓reduceDIte]
      rw [hα_proj ⟨s, hs⟩ b (right_mem_Icc.mpr hab), hτ_eq, hlam_proj s hs, hclosed s hs])
    hinit0
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨α ⟨1, hs1⟩, hα_cont ⟨1, hs1⟩, hα_proj ⟨1, hs1⟩, ?_⟩
  have h1 := hagree 1 hs1
  simp only [endpt, hs1, ↓reduceDIte] at h1
  rw [h1, hα_a ⟨1, hs1⟩]

section
open TauCeti.RiemannSurface

/-! ### Piecewise Tree Length Bound via `t_first / t_last` Decomposition -/

/-- If a continuous path `βLift : Icc a b → TreePt G v₀` satisfies the integral length bound
`dist (βLift c) (βLift d') ≤ ∫ u in c..d', M u` on every open interval `(c, d')` in a single
open edge, then `dist (βLift a) (βLift b) ≤ ∫ u in a..b, M u`. -/
public theorem dist_le_integral_of_edge_bound {G : MetricGraph} {v₀ : G.V}
    {ℓ_min : ℝ} (hℓ_pos : 0 < ℓ_min) (hℓ_le : ∀ d : G.D, ℓ_min ≤ G.len d)
    {a b : ℝ} (hab : a ≤ b)
    {βLift : ℝ → TreePt G v₀} (hβLift : ContinuousOn βLift (Icc a b))
    {M : ℝ → ℝ} (hM_cont : ContinuousOn M (Icc a b)) (hM_nn : ∀ t ∈ Icc a b, 0 ≤ M t)
    (hedge : ∀ c d', a ≤ c → c < d' → d' ≤ b →
      ∀ (w : ReducedWalk G v₀) (e : G.D) (hsrc : G.src e = w.tgt)
        (hred : G.IsReduced (w.darts ++ [e])),
        (∀ t ∈ Ioo c d', ∃ s ht0 ht1, βLift t = TreePt.edge w e hsrc hred s ht0 ht1) →
        dist (βLift c) (βLift d') ≤ ∫ u in c..d', M u) :
    dist (βLift a) (βLift b) ≤ ∫ u in a..b, M u := by
  by_cases hab_eq : a = b
  · subst hab_eq; simp
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  -- Helper: any interval `(c, d') ⊆ Icc a b` avoiding all vertices maps into a single open edge.
  have hno_vtx_edge : ∀ c d', a ≤ c → c < d' → d' ≤ b →
      (∀ t ∈ Ioo c d', ∀ w : ReducedWalk G v₀, βLift t ≠ TreePt.vtx w) →
      ∃ (w : ReducedWalk G v₀) (e : G.D) (hsrc : G.src e = w.tgt)
        (hred : G.IsReduced (w.darts ++ [e])),
        ∀ t ∈ Ioo c d', ∃ s ht0 ht1, βLift t = TreePt.edge w e hsrc hred s ht0 ht1 := by
    intro c d' hac hcd hdb hnovtx
    let m : ℝ := (c + d') / 2
    have hm : m ∈ Ioo c d' := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    cases hβm : βLift m with
    | vtx w => exact absurd hβm (hnovtx m hm w)
    | edge w e hsrc hred s₀ hs0 hs1 =>
      refine ⟨w, e, hsrc, hred, fun t ht ↦ ?_⟩
      let E : Set (TreePt G v₀) := {x | ∃ s ht0 ht1, x = TreePt.edge w e hsrc hred s ht0 ht1}
      have hE_open : IsOpen E := TreePt.isOpen_openEdge w e hsrc hred
      let E_compl : Set (TreePt G v₀) :=
        ⋃ (w' : ReducedWalk G v₀) (e' : G.D) (hs' : G.src e' = w'.tgt)
          (hr' : G.IsReduced (w'.darts ++ [e'])) (_ : ¬ (w'.darts = w.darts ∧ e' = e)),
          {x | ∃ s h0 h1, x = TreePt.edge w' e' hs' hr' s h0 h1}
      have hEc_open : IsOpen E_compl := isOpen_iUnion fun w' ↦ isOpen_iUnion fun e' ↦
        isOpen_iUnion fun hs' ↦ isOpen_iUnion fun hr' ↦ isOpen_iUnion fun _ ↦
        TreePt.isOpen_openEdge w' e' hs' hr'
      have hdisj : Disjoint E E_compl := by
        rw [Set.disjoint_left]
        rintro x ⟨s₁, h10, h11, rfl⟩ hx2
        simp only [E_compl, mem_iUnion] at hx2
        obtain ⟨w', e', hs', hr', hne, s₂, h20, h21, heq⟩ := hx2
        injection heq with hw he
        exact hne ⟨by rw [hw], he.symm⟩
      have hsub : βLift '' Ioo c d' ⊆ E ∪ E_compl := by
        rintro _ ⟨u, hu, rfl⟩
        cases hβu : βLift u with
        | vtx w' => exact absurd hβu (hnovtx u hu w')
        | edge w' e' hs' hr' s h0 h1 =>
          by_cases hsame : w'.darts = w.darts ∧ e' = e
          · have hw' := ReducedWalk.ext hsame.1
            have he' := hsame.2
            subst hw'; subst he'
            exact Or.inl ⟨s, h0, h1, rfl⟩
          · refine Or.inr ?_
            simp only [E_compl, mem_iUnion]
            exact ⟨w', e', hs', hr', hsame, s, h0, h1, rfl⟩
      have hconn : IsPreconnected (βLift '' Ioo c d') :=
        isPreconnected_Ioo.image βLift
          (hβLift.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdb)))
      have hmem_E : βLift m ∈ E := ⟨s₀, hs0, hs1, hβm⟩
      have hsub_E : βLift '' Ioo c d' ⊆ E := hconn.subset_left_of_subset_union
        hE_open hEc_open hdisj hsub ⟨βLift m, ⟨m, hm, rfl⟩, hmem_E⟩
      exact hsub_E ⟨t, ht, rfl⟩
  -- Helper: on any small subinterval `[c, d']` of diameter `< ℓ_min / 2`, at most one vertex is
  -- hit, so `t_first / t_last` gives `dist (βLift c) (βLift d') ≤ ∫ c..d', M`.
  have hsmall : ∀ c d', a ≤ c → c ≤ d' → d' ≤ b →
      (∀ x ∈ Icc c d', ∀ y ∈ Icc c d', dist (βLift x) (βLift y) < ℓ_min / 2) →
      dist (βLift c) (βLift d') ≤ ∫ u in c..d', M u := by
    intro c d' hac hcd hdb hdiam
    by_cases hceq : c = d'
    · subst hceq; simp
    have hcd_lt : c < d' := lt_of_le_of_ne hcd hceq
    let Vset : Set ℝ := {t ∈ Icc c d' | ∃ w : ReducedWalk G v₀, βLift t = TreePt.vtx w}
    by_cases hV_empty : Vset = ∅
    · have hnovtx : ∀ t ∈ Ioo c d', ∀ w : ReducedWalk G v₀, βLift t ≠ TreePt.vtx w := by
        intro t ht w hw
        have : t ∈ Vset := ⟨Ioo_subset_Icc_self ht, w, hw⟩
        rw [hV_empty] at this
        exact this
      obtain ⟨w, e, hsrc, hred, hmem⟩ := hno_vtx_edge c d' hac hcd_lt hdb hnovtx
      exact hedge c d' hac hcd_lt hdb w e hsrc hred hmem
    · obtain ⟨t₀, ht₀_mem, w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hV_empty
      -- Every point in `Vset` maps to the same vertex `w₀`.
      have hall_w0 : ∀ t ∈ Vset, βLift t = TreePt.vtx w₀ := by
        rintro t ⟨ht_Icc, w, hw⟩
        by_contra hne
        have hw_ne : w ≠ w₀ := fun h ↦ hne (h ▸ hw)
        have hvdist_ge : ℓ_min ≤ ReducedWalk.vdist w w₀ :=
          ReducedWalk.le_vdist_of_ne hℓ_le hw_ne
        have hd_lt : dist (βLift t) (βLift t₀) < ℓ_min / 2 := hdiam t ht_Icc t₀ ht₀_mem
        rw [hw, hw₀, TreePt.dist_vtx_vtx] at hd_lt
        linarith
      have hV_eq : Vset = Icc c d' ∩ βLift ⁻¹' {TreePt.vtx w₀} := by
        ext t
        constructor
        · intro ht; exact ⟨ht.1, hall_w0 t ht⟩
        · rintro ⟨ht1, ht2⟩; exact ⟨ht1, w₀, ht2⟩
      have hV_closed : IsClosed Vset := by
        rw [hV_eq]
        exact (hβLift.mono (Icc_subset_Icc hac hdb)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hV_ne : Vset.Nonempty := ⟨t₀, ht₀_mem, w₀, hw₀⟩
      have hV_bddB : BddBelow Vset := ⟨c, fun t ht ↦ ht.1.1⟩
      have hV_bddA : BddAbove Vset := ⟨d', fun t ht ↦ ht.1.2⟩
      let t₁ : ℝ := sInf Vset
      let t₂ : ℝ := sSup Vset
      have ht₁_mem : t₁ ∈ Vset := hV_closed.csInf_mem hV_ne hV_bddB
      have ht₂_mem : t₂ ∈ Vset := hV_closed.csSup_mem hV_ne hV_bddA
      have hct₁ : c ≤ t₁ := ht₁_mem.1.1
      have ht₁t₂ : t₁ ≤ t₂ := csInf_le hV_bddB ht₂_mem
      have ht₂d : t₂ ≤ d' := ht₂_mem.1.2
      have hβt₁ : βLift t₁ = TreePt.vtx w₀ := hall_w0 t₁ ht₁_mem
      have hβt₂ : βLift t₂ = TreePt.vtx w₀ := hall_w0 t₂ ht₂_mem
      have hpart1 : dist (βLift c) (βLift t₁) ≤ ∫ u in c..t₁, M u := by
        by_cases hct : c = t₁
        · rw [hct]; simp
        have hct_lt : c < t₁ := lt_of_le_of_ne hct₁ hct
        have hnovtx : ∀ t ∈ Ioo c t₁, ∀ w : ReducedWalk G v₀, βLift t ≠ TreePt.vtx w :=
          fun t ht w hw ↦ by
            have ht_in : t ∈ Vset :=
              ⟨⟨ht.1.le, ht.2.le.trans (ht₁t₂.trans ht₂d)⟩, w, hw⟩
            have : t₁ ≤ t := csInf_le hV_bddB ht_in
            linarith [ht.2]
        obtain ⟨w, e, hsrc, hred, hmem⟩ :=
          hno_vtx_edge c t₁ hac hct_lt (ht₁t₂.trans (ht₂d.trans hdb)) hnovtx
        exact hedge c t₁ hac hct_lt (ht₁t₂.trans (ht₂d.trans hdb)) w e hsrc hred hmem
      have hpart2 : 0 ≤ ∫ u in t₁..t₂, M u :=
        intervalIntegral.integral_nonneg ht₁t₂
          (fun u hu ↦ hM_nn u ⟨hac.trans (hct₁.trans hu.1), hu.2.trans (ht₂d.trans hdb)⟩)
      have hpart3 : dist (βLift t₂) (βLift d') ≤ ∫ u in t₂..d', M u := by
        by_cases htd : t₂ = d'
        · rw [htd]; simp
        have htd_lt : t₂ < d' := lt_of_le_of_ne ht₂d htd
        have hnovtx :
            ∀ t ∈ Ioo t₂ d', ∀ w : ReducedWalk G v₀, βLift t ≠ TreePt.vtx w :=
          fun t ht w hw ↦ by
            have ht_in : t ∈ Vset :=
              ⟨⟨(hct₁.trans ht₁t₂).trans ht.1.le, ht.2.le⟩, w, hw⟩
            have : t ≤ t₂ := le_csSup hV_bddA ht_in
            linarith [ht.1]
        obtain ⟨w, e, hsrc, hred, hmem⟩ :=
          hno_vtx_edge t₂ d' (hac.trans (hct₁.trans ht₁t₂)) htd_lt hdb hnovtx
        exact hedge t₂ d' (hac.trans (hct₁.trans ht₁t₂)) htd_lt hdb w e hsrc hred hmem
      have hint1 : IntervalIntegrable M MeasureTheory.volume c t₁ :=
        (hM_cont.mono (Icc_subset_Icc hac
          (ht₁t₂.trans (ht₂d.trans hdb)))).intervalIntegrable_of_Icc hct₁
      have hint2 : IntervalIntegrable M MeasureTheory.volume t₁ t₂ :=
        (hM_cont.mono (Icc_subset_Icc (hac.trans hct₁)
          (ht₂d.trans hdb))).intervalIntegrable_of_Icc ht₁t₂
      have hint3 : IntervalIntegrable M MeasureTheory.volume t₂ d' :=
        (hM_cont.mono (Icc_subset_Icc (hac.trans (hct₁.trans ht₁t₂))
          hdb)).intervalIntegrable_of_Icc ht₂d
      have hsum : (∫ u in c..t₁, M u) + (∫ u in t₁..t₂, M u) + (∫ u in t₂..d', M u) =
          ∫ u in c..d', M u := by
        rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
          intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]
      have htri : dist (βLift c) (βLift d') ≤
          dist (βLift c) (βLift t₁) + dist (βLift t₂) (βLift d') := by
        calc dist (βLift c) (βLift d')
            ≤ dist (βLift c) (βLift t₁) + dist (βLift t₁) (βLift d') :=
              dist_triangle _ _ _
          _ = dist (βLift c) (βLift t₁) + dist (βLift t₂) (βLift d') := by
              rw [hβt₁, hβt₂]
      linarith
  -- Uniform continuity of `βLift` on compact `Icc a b` gives a uniform partition of step `< δ`.
  have huc : UniformContinuousOn βLift (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hβLift
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ℓ_min / 2) (half_pos hℓ_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (sub_pos.mpr hab_lt) hδ_pos]
  let pt : ℕ → ℝ := gridPt a b N
  have hpt0 : pt 0 = a := gridPt_zero a b N
  have hptN : pt N = b := gridPt_self a b hN_pos
  have hpt_mono : ∀ {j k : ℕ}, j ≤ k → pt j ≤ pt k := fun hjk ↦ gridPt_mono hab N hjk
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_posR]
    linarith [(div_lt_iff₀ hδ_pos).mp hN]
  have hind : ∀ k ≤ N, dist (βLift a) (βLift (pt k)) ≤ ∫ u in a..(pt k), M u := by
    intro k hk
    induction k with
    | zero => rw [hpt0]; simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hptk_ge : a ≤ pt k := hpt0 ▸ hpt_mono (Nat.zero_le k)
      have hpt_le : pt k ≤ pt (k + 1) := hpt_mono (Nat.le_succ k)
      have hptk1_le : pt (k + 1) ≤ b := hptN ▸ hpt_mono hk
      have hstep :
          dist (βLift (pt k)) (βLift (pt (k + 1))) ≤ ∫ u in (pt k)..(pt (k + 1)), M u := by
        refine hsmall (pt k) (pt (k + 1)) hptk_ge hpt_le hptk1_le (fun x hx y hy ↦ ?_)
        refine hδ x ⟨hptk_ge.trans hx.1, hx.2.trans hptk1_le⟩
          y ⟨hptk_ge.trans hy.1, hy.2.trans hptk1_le⟩ ?_
        rw [Real.dist_eq, abs_lt]
        have hdiff : pt (k + 1) - pt k = (b - a) / (N : ℝ) := gridPt_succ_sub a b N k
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hint1 : IntervalIntegrable M MeasureTheory.volume a (pt k) :=
        (hM_cont.mono (Icc_subset_Icc le_rfl (hpt_le.trans hptk1_le))).intervalIntegrable_of_Icc
          hptk_ge
      have hint2 : IntervalIntegrable M MeasureTheory.volume (pt k) (pt (k + 1)) :=
        (hM_cont.mono (Icc_subset_Icc hptk_ge hptk1_le)).intervalIntegrable_of_Icc hpt_le
      have hsum := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      calc dist (βLift a) (βLift (pt (k + 1)))
          ≤ dist (βLift a) (βLift (pt k)) + dist (βLift (pt k)) (βLift (pt (k + 1))) :=
            dist_triangle _ _ _
        _ ≤ (∫ u in a..(pt k), M u) + ∫ u in (pt k)..(pt (k + 1)), M u :=
            add_le_add (ih hk_le) hstep
        _ = ∫ u in a..(pt (k + 1)), M u := hsum
  have hfin := hind N le_rfl
  rwa [hptN] at hfin

end

end PaperLib.Geometry.StrebelDessinModuli

namespace TauCeti.RiemannSurface

/-! ### Legacy `TauCeti.RiemannSurface` Compatibility Wrappers -/

/-- Legacy specialization of `PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections` to
`TreePt G v₀`. Note that this condition only assumes uniform local continuous sections and does
not require pairwise disjointness of sheets; see
`PaperLib.Geometry.StrebelDessinModuli.IsEvenlyCovered` for the textbook covering-map condition. -/
@[expose] public def IsEvenlyCovered {G : MetricGraph} {v₀ : G.V} {X : Type*} [TopologicalSpace X]
    (π : TreePt G v₀ → X) : Prop :=
  Continuous π ∧
    ∀ z : X, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
      ∀ x : TreePt G v₀, π x ∈ U →
        ∃ (S : Set (TreePt G v₀)) (σ : X → TreePt G v₀),
          IsOpen S ∧ x ∈ S ∧ ContinuousOn σ U ∧ MapsTo σ U S ∧
          (∀ y ∈ U, π (σ y) = y) ∧ (∀ x' ∈ S, σ (π x') = x')

/-- Legacy specialization of unique path lifting on `Icc a b` to `TreePt G v₀`; see
`PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.lift_unique_on_Icc`. -/
public theorem lift_unique_on_Icc {G : MetricGraph} {v₀ : G.V} {X : Type*} [TopologicalSpace X]
    {π : TreePt G v₀ → X} (hπ : IsEvenlyCovered π) {a b : ℝ} (hab : a ≤ b)
    {f₁ f₂ : ℝ → TreePt G v₀} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b))
    (hproj : ∀ t ∈ Icc a b, π (f₁ t) = π (f₂ t)) (hinit : f₁ a = f₂ a) :
    ∀ t ∈ Icc a b, f₁ t = f₂ t :=
  PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.lift_unique_on_Icc
    hπ hab hf₁ hf₂ hproj hinit

/-- Legacy specialization of path lifting on `Icc a b` to `TreePt G v₀`; see
`PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.exists_path_lift_Icc`. -/
public theorem exists_path_lift_Icc {G : MetricGraph} {v₀ : G.V} {X : Type*} [TopologicalSpace X]
    {π : TreePt G v₀ → X} (hπ : IsEvenlyCovered π) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc a b)) {x₀ : TreePt G v₀}
    (hx₀ : π x₀ = γ a) :
    ∃ γLift : ℝ → TreePt G v₀, ContinuousOn γLift (Icc a b) ∧ γLift a = x₀ ∧
      ∀ t ∈ Icc a b, π (γLift t) = γ t :=
  PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.exists_path_lift_Icc
    hπ hab hγ hx₀

/-- Legacy specialization of free-homotopy monodromy invariance to `TreePt.deckAct`; see
`PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.free_homotopy_monodromy`. -/
public theorem free_homotopy_monodromy {G : MetricGraph} {v₀ : G.V}
    {X : Type*} [TopologicalSpace X] {π : TreePt G v₀ → X} (hπ : IsEvenlyCovered π)
    {W : List G.D} (hW_w : G.IsWalkFrom v₀ W) (hW_c : G.walkTgt v₀ W = v₀)
    (heq : ∀ x : TreePt G v₀, π (x.deckAct W hW_w hW_c) = π x)
    {a b : ℝ} (hab : a ≤ b)
    {H : ℝ × ℝ → X} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc a b))
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = H (s, b))
    {x₀ : TreePt G v₀} (hx₀ : π x₀ = H (0, a))
    {α₀ : ℝ → TreePt G v₀} (hα₀_cont : ContinuousOn α₀ (Icc a b))
    (hα₀_a : α₀ a = x₀) (hα₀_proj : ∀ t ∈ Icc a b, π (α₀ t) = H (0, t))
    (hα₀_b : α₀ b = x₀.deckAct W hW_w hW_c) :
    ∃ βLift : ℝ → TreePt G v₀, ContinuousOn βLift (Icc a b) ∧
      (∀ t ∈ Icc a b, π (βLift t) = H (1, t)) ∧
      βLift b = (βLift a).deckAct W hW_w hW_c :=
  PaperLib.Geometry.StrebelDessinModuli.HasUniformLocalSections.free_homotopy_monodromy
    hπ (TreePt.continuous_deckAct W hW_w hW_c) heq hab hH hclosed hx₀
    hα₀_cont hα₀_a hα₀_proj hα₀_b

/-- Legacy wrapper for the piecewise tree length bound; see
`PaperLib.Geometry.StrebelDessinModuli.dist_le_integral_of_edge_bound`. -/
public theorem dist_le_integral_of_edge_bound {G : MetricGraph} {v₀ : G.V}
    {ℓ_min : ℝ} (hℓ_pos : 0 < ℓ_min) (hℓ_le : ∀ d : G.D, ℓ_min ≤ G.len d)
    {a b : ℝ} (hab : a ≤ b)
    {βLift : ℝ → TreePt G v₀} (hβLift : ContinuousOn βLift (Icc a b))
    {M : ℝ → ℝ} (hM_cont : ContinuousOn M (Icc a b)) (hM_nn : ∀ t ∈ Icc a b, 0 ≤ M t)
    (hedge : ∀ c d', a ≤ c → c < d' → d' ≤ b →
      ∀ (w : ReducedWalk G v₀) (e : G.D) (hsrc : G.src e = w.tgt)
        (hred : G.IsReduced (w.darts ++ [e])),
        (∀ t ∈ Ioo c d', ∃ s ht0 ht1, βLift t = TreePt.edge w e hsrc hred s ht0 ht1) →
        dist (βLift c) (βLift d') ≤ ∫ u in c..d', M u) :
    dist (βLift a) (βLift b) ≤ ∫ u in a..b, M u :=
  PaperLib.Geometry.StrebelDessinModuli.dist_le_integral_of_edge_bound
    hℓ_pos hℓ_le hab hβLift hM_cont hM_nn hedge

end TauCeti.RiemannSurface
