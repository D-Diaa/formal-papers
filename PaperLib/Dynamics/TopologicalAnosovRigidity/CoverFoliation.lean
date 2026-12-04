module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverDynamics

import PaperLib.Dynamics.TopologicalAnosovRigidity.DeckRank
import PaperLib.Dynamics.TopologicalAnosovRigidity.MonotoneCellUnion
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Global `W^s`-Orientation and Euclidean Leaf Immersions on the Universal Cover

This module builds on `CoverDynamics`:
1. **Global `W^s`-orientation**: using triviality of the 2-sheeted `W^s`-orientation cover on
   simply connected `E`, upgrades lifted `(1, u)` local product charts to a globally positively
   oriented atlas whose horizontal `W^s`-transitions are strictly increasing on every overlap.
2. **Euclidean leaf immersions**: equips `W^s(f, x)` and `W^u(f, x)` with their intrinsic leaf
   topologies and applies Morton Brown's monotone open-cell union theorem to prove
   `(W^s(f, x), τ_s) ≃ₜ ℝ^r` and `(W^u(f, x), τ_u) ≃ₜ ℝ^u`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 3. Global `W^s`-orientation on simply connected `E` -/

section GlobalStableOrientation

/-- Canonical homeomorphism `ℝ ≃ₜ EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def realEquivEuclideanOne : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; rw [Subsingleton.elim i 0]
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

@[simp] lemma realEquivEuclideanOne_apply (t : ℝ) (i : Fin 1) :
    realEquivEuclideanOne t i = t := rfl

@[simp] lemma realEquivEuclideanOne_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    realEquivEuclideanOne.symm v = v 0 := rfl

@[simp] lemma realEquivEuclideanOne_zero : realEquivEuclideanOne 0 = 0 := by
  ext i; rfl

@[simp] lemma realEquivEuclideanOne_neg (t : ℝ) :
    realEquivEuclideanOne (-t) = -realEquivEuclideanOne t := by
  ext i; rfl

/-- Any continuous injective function on an open real interval `Ioo c d` is either strictly
increasing or strictly decreasing on `Ioo c d`. -/
private lemma strictMonoOn_or_strictAntiOn_Ioo {c d : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ioo c d)) (hinj : Set.InjOn φ (Set.Ioo c d)) :
    StrictMonoOn φ (Set.Ioo c d) ∨ StrictAntiOn φ (Set.Ioo c d) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  unfold StrictMonoOn at h1; push Not at h1
  unfold StrictAntiOn at h2; push Not at h2
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁, hle₁⟩ := h1
  obtain ⟨a₂, ha₂, b₂, hb₂, hab₂, hle₂⟩ := h2
  have hlt₁ : φ b₁ < φ a₁ := lt_of_le_of_ne hle₁ (fun heq ↦ hab₁.ne' (hinj hb₁ ha₁ heq))
  have hlt₂ : φ a₂ < φ b₂ := lt_of_le_of_ne hle₂ (fun heq ↦ hab₂.ne (hinj ha₂ hb₂ heq))
  have hcomb : ∀ {p₁ p₂ q₁ q₂ t : ℝ}, p₁ < q₁ → p₂ < q₂ → t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * p₁ + t * p₂ < (1 - t) * q₁ + t * q₂ := fun {p₁ p₂ q₁ q₂ t} hp1 hp2 ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hp1
    · have h1 : 0 ≤ (1 - t) * (q₁ - p₁) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp1.le)
      have h2 : 0 < t * (q₂ - p₂) := mul_pos ht0 (sub_pos.mpr hp2)
      linarith
  let x : ℝ → ℝ := fun t ↦ (1 - t) * a₁ + t * a₂
  let y : ℝ → ℝ := fun t ↦ (1 - t) * b₁ + t * b₂
  have hx_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Set.Ioo c d := fun t ht ↦
    ⟨by simpa [x, sub_mul, add_sub_cancel] using hcomb ha₁.1 ha₂.1 ht,
     by simpa [x, sub_mul, add_sub_cancel] using hcomb ha₁.2 ha₂.2 ht⟩
  have hy_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t ∈ Set.Ioo c d := fun t ht ↦
    ⟨by simpa [y, sub_mul, add_sub_cancel] using hcomb hb₁.1 hb₂.1 ht,
     by simpa [y, sub_mul, add_sub_cancel] using hcomb hb₁.2 hb₂.2 ht⟩
  have hψ_cont : ContinuousOn (fun t ↦ φ (x t) - φ (y t)) (Set.Icc (0 : ℝ) 1) :=
    (hcont.comp ((continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)).continuousOn hx_in).sub
      (hcont.comp ((continuous_const.sub continuous_id).mul continuous_const |>.add
        (continuous_id.mul continuous_const)).continuousOn hy_in)
  have h0 : (0 : ℝ) ∈ Set.Icc (φ (x 1) - φ (y 1)) (φ (x 0) - φ (y 0)) := by
    simp only [x, y, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hψ_cont h0
  have hxy : x t = y t := hinj (hx_in t ht) (hy_in t ht) (sub_eq_zero.mp htz)
  have hlt : x t < y t := hcomb hab₁ hab₂ ht
  linarith

/-- First (`ℝ`) coordinate of a point `z ∈ Set.range h` in a `(1, u)` local product chart `h`. -/
noncomputable def chartCoordS {E : Type*} [TopologicalSpace E] {u : ℕ}
    (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : Topology.IsOpenEmbedding h) (z : E) : ℝ :=
  ((hh.toOpenPartialHomeomorph h).symm z).1 0

/-- Second (`ℝ^u`) coordinate of a point `z ∈ Set.range h` in a `(1, u)` local product chart `h`. -/
noncomputable def chartCoordU {E : Type*} [TopologicalSpace E] {u : ℕ}
    (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : Topology.IsOpenEmbedding h) (z : E) : EuclideanSpace ℝ (Fin u) :=
  ((hh.toOpenPartialHomeomorph h).symm z).2

@[simp] lemma chartCoordS_apply {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : Topology.IsOpenEmbedding h) (a : EuclideanSpace ℝ (Fin 1))
    (b : EuclideanSpace ℝ (Fin u)) :
    chartCoordS h hh (h (a, b)) = a 0 := by
  have := (hh.toOpenPartialHomeomorph h).left_inv (Set.mem_univ (a, b))
  change ((hh.toOpenPartialHomeomorph h).symm ((hh.toOpenPartialHomeomorph h) (a, b))).1 0 = a 0
  rw [this]

@[simp] lemma chartCoordU_apply {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : Topology.IsOpenEmbedding h) (a : EuclideanSpace ℝ (Fin 1))
    (b : EuclideanSpace ℝ (Fin u)) :
    chartCoordU h hh (h (a, b)) = b := by
  have := (hh.toOpenPartialHomeomorph h).left_inv (Set.mem_univ (a, b))
  change ((hh.toOpenPartialHomeomorph h).symm ((hh.toOpenPartialHomeomorph h) (a, b))).2 = b
  rw [this]

lemma chart_apply_coords {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : Topology.IsOpenEmbedding h) {z : E} (hz : z ∈ Set.range h) :
    h (realEquivEuclideanOne (chartCoordS h hh z), chartCoordU h hh z) = z := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hz
  rw [chartCoordS_apply, chartCoordU_apply]
  have ha : realEquivEuclideanOne (a 0) = a := by ext i; rw [Subsingleton.elim i 0]; rfl
  rw [ha]

lemma continuousOn_chartCoordS {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : Topology.IsOpenEmbedding h) : ContinuousOn (chartCoordS h hh) (Set.range h) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).comp_continuousOn
    ((hh.toOpenPartialHomeomorph h).continuousOn_symm.mono (by
      rw [hh.toOpenPartialHomeomorph_target]))

lemma continuousOn_chartCoordU {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : Topology.IsOpenEmbedding h) : ContinuousOn (chartCoordU h hh) (Set.range h) :=
  continuous_snd.comp_continuousOn
    ((hh.toOpenPartialHomeomorph h).continuousOn_symm.mono (by
      rw [hh.toOpenPartialHomeomorph_target]))

/-- Flipping the first (`ℝ¹`) coordinate of a `(1, u)` local product chart yields another `(1, u)`
local product chart with the exact same center and range. -/
private lemma isLocalProductChart_flip {E : Type*} [MetricSpace E] {u : ℕ} {f : E ≃ₜ E} {ε : ℝ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsLocalProductChart 1 u f ε h) :
    IsLocalProductChart 1 u f ε (fun p ↦ h (-p.1, p.2)) := by
  let flip : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u)) ≃ₜ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u)) :=
    { toFun := fun p ↦ (-p.1, p.2)
      invFun := fun p ↦ (-p.1, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      continuous_toFun := continuous_fst.neg.prodMk continuous_snd
      continuous_invFun := continuous_fst.neg.prodMk continuous_snd }
  have hrange :
      Set.range (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) ↦ h (-p.1, p.2)) =
        Set.range h :=
    flip.surjective.range_comp h
  refine ⟨hh.1.comp flip.isOpenEmbedding, fun a b ↦ ⟨?_, ?_⟩⟩
  · have himg : (fun p ↦ h (-p.1, p.2)) '' (Set.univ ×ˢ {b}) = h '' (Set.univ ×ˢ {b}) := by
      ext z; constructor
      · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩; exact ⟨(-a', b'), ⟨Set.mem_univ _, hb'⟩, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩
        exact ⟨(-a', b'), ⟨Set.mem_univ _, hb'⟩, by simp⟩
    rw [himg, hrange]; exact (hh.2 (-a) b).1
  · have himg : (fun p ↦ h (-p.1, p.2)) '' ({a} ×ˢ Set.univ) = h '' ({-a} ×ˢ Set.univ) := by
      ext z; constructor
      · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
        simp only [Set.mem_singleton_iff] at ha'
        exact ⟨(-a, b'), ⟨rfl, Set.mem_univ _⟩, by rw [ha']⟩
      · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
        simp only [Set.mem_singleton_iff] at ha'
        exact ⟨(a, b'), ⟨rfl, Set.mem_univ _⟩, by rw [ha']⟩
    rw [himg, hrange]; exact (hh.2 (-a) b).2

/-- Two `(1, u)` local product charts agree in `W^s`-orientation at `w ∈ range h₁ ∩ range h₂` if the
horizontal transition `t ↦ chartCoordS h₂ (h₁ (e1 t, b₁))` is strictly increasing on a neighborhood
of `a₁ = chartCoordS h₁ w`. -/
private def ChartOrientAgree {E : Type*} [MetricSpace E] {u : ℕ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : Topology.IsOpenEmbedding h₁) (hh₂ : Topology.IsOpenEmbedding h₂) (w : E) : Prop :=
  ∃ δ > 0,
    (∀ t ∈ Set.Ioo (chartCoordS h₁ hh₁ w - δ) (chartCoordS h₁ hh₁ w + δ),
      h₁ (realEquivEuclideanOne t, chartCoordU h₁ hh₁ w) ∈ Set.range h₂) ∧
    StrictMonoOn (fun t ↦ chartCoordS h₂ hh₂ (h₁ (realEquivEuclideanOne t, chartCoordU h₁ hh₁ w)))
      (Set.Ioo (chartCoordS h₁ hh₁ w - δ) (chartCoordS h₁ hh₁ w + δ))

/-- On any product box `I × B` inside `range h₁ ∩ range h₂`, `chartCoordS h₂ (h₁ (e1 t, b))` is
independent of `b` and strictly monotone (increasing or decreasing) in `t`. -/
private lemma chartCoordS_transition_box {E : Type*} [MetricSpace E] {u : ℕ} {f : E ≃ₜ E}
    {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    {h₁ h₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : IsLocalProductChart 1 u f ε h₁) (hh₂ : IsLocalProductChart 1 u f ε h₂)
    {c d : ℝ} {b₀ : EuclideanSpace ℝ (Fin u)}
    (hin : ∀ t ∈ Set.Ioo c d, h₁ (realEquivEuclideanOne t, b₀) ∈ Set.range h₂) :
    (∀ b₁ : EuclideanSpace ℝ (Fin u), ∀ t ∈ Set.Ioo c d,
      h₁ (realEquivEuclideanOne t, b₁) ∈ Set.range h₂ →
      chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₁)) =
        chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₀))) ∧
    (StrictMonoOn (fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₀))) (Set.Ioo c d) ∨
      StrictAntiOn (fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₀)))
        (Set.Ioo c d)) := by
  refine ⟨fun b₁ t ht hb₁ ↦ ?_, ?_⟩
  · have hmem : h₁ (realEquivEuclideanOne t, b₁) ∈
        localUnstableSet f ε (h₁ (realEquivEuclideanOne t, b₀)) ∩ Set.range h₂ := by
      refine ⟨?_, hb₁⟩
      have h1 : h₁ (realEquivEuclideanOne t, b₁) ∈ h₁ '' ({realEquivEuclideanOne t} ×ˢ Set.univ) :=
        ⟨(realEquivEuclideanOne t, b₁), ⟨rfl, Set.mem_univ _⟩, rfl⟩
      rw [(hh₁.2 (realEquivEuclideanOne t) b₀).2] at h1
      exact h1.1
    obtain ⟨⟨a₂, b₂⟩, h2eq⟩ := hin t ht
    rw [← h2eq, ← (hh₂.2 a₂ b₂).2] at hmem
    obtain ⟨⟨a', b'⟩, ⟨ha', -⟩, h2eq'⟩ := hmem
    simp only [Set.mem_singleton_iff] at ha'
    rw [← h2eq', ← h2eq, chartCoordS_apply, chartCoordS_apply, ha']
  · have hcont : ContinuousOn (fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₀)))
        (Set.Ioo c d) :=
      (continuousOn_chartCoordS hh₂.1).comp
        (hh₁.1.continuous.comp
          (realEquivEuclideanOne.continuous.prodMk continuous_const)).continuousOn
        hin
    have hinj : Set.InjOn (fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₀)))
        (Set.Ioo c d) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      let z₁ := h₁ (realEquivEuclideanOne t₁, b₀)
      let z₂ := h₁ (realEquivEuclideanOne t₂, b₀)
      have hz₁_s : z₂ ∈ localStableSet f ε z₁ := by
        have h1 : z₂ ∈ h₁ '' (Set.univ ×ˢ {b₀}) :=
          ⟨(realEquivEuclideanOne t₂, b₀), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [(hh₁.2 (realEquivEuclideanOne t₁) b₀).1] at h1; exact h1.1
      have hz₁_u : z₂ ∈ localUnstableSet f ε z₁ := by
        have h1 : z₁ = h₂ (realEquivEuclideanOne (chartCoordS h₂ hh₂.1 z₁),
            chartCoordU h₂ hh₂.1 z₁) := (chart_apply_coords hh₂.1 (hin t₁ ht₁)).symm
        have h2 : z₂ = h₂ (realEquivEuclideanOne (chartCoordS h₂ hh₂.1 z₂),
            chartCoordU h₂ hh₂.1 z₂) := (chart_apply_coords hh₂.1 (hin t₂ ht₂)).symm
        have hmem : z₂ ∈ h₂ '' ({realEquivEuclideanOne (chartCoordS h₂ hh₂.1 z₁)} ×ˢ Set.univ) :=
          ⟨(realEquivEuclideanOne (chartCoordS h₂ hh₂.1 z₁), chartCoordU h₂ hh₂.1 z₂),
            ⟨rfl, Set.mem_univ _⟩, by dsimp only at heq; rw [heq]; exact h2.symm⟩
        rw [(hh₂.2 _ _).2, ← h1] at hmem; exact hmem.1
      have hzeq : z₂ = z₁ :=
        eq_of_mem_localStableSet_and_localUnstableSet_of_exp hlam hcon_s hcon_u hz₁_s hz₁_u
      have hpeq := hh₁.1.injective hzeq
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) ↦ p.1 0) hpeq
      exact h1.symm
    exact strictMonoOn_or_strictAntiOn_Ioo hcont hinj

private lemma not_chartOrientAgree_of_strictAntiOn {E : Type*} [MetricSpace E] {u : ℕ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : Topology.IsOpenEmbedding h₁) (hh₂ : Topology.IsOpenEmbedding h₂)
    {w : E} {δ : ℝ} (hδ : 0 < δ)
    (hanti : StrictAntiOn
      (fun t ↦ chartCoordS h₂ hh₂ (h₁ (realEquivEuclideanOne t, chartCoordU h₁ hh₁ w)))
      (Set.Ioo (chartCoordS h₁ hh₁ w - δ) (chartCoordS h₁ hh₁ w + δ))) :
    ¬ ChartOrientAgree hh₁ hh₂ w := by
  rintro ⟨δ', hδ', -, hmon⟩
  let c₀ := chartCoordS h₁ hh₁ w
  let r := min δ δ' / 2
  have hr : 0 < r := half_pos (lt_min hδ hδ')
  have hr1 : r < δ := by have h := min_le_left δ δ'; dsimp only [r]; linarith
  have hr2 : r < δ' := by have h := min_le_right δ δ'; dsimp only [r]; linarith
  have h1 := hmon (⟨by linarith, by linarith⟩ : c₀ - r ∈ Set.Ioo (c₀ - δ') (c₀ + δ'))
    (⟨by linarith, by linarith⟩ : c₀ + r ∈ Set.Ioo (c₀ - δ') (c₀ + δ')) (by linarith)
  have h2 := hanti (⟨by linarith, by linarith⟩ : c₀ - r ∈ Set.Ioo (c₀ - δ) (c₀ + δ))
    (⟨by linarith, by linarith⟩ : c₀ + r ∈ Set.Ioo (c₀ - δ) (c₀ + δ)) (by linarith)
  linarith

private lemma chartOrientAgree_locallyConstant_and_cocycle {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    {h₁ h₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : IsLocalProductChart 1 u f ε h₁) (hh₂ : IsLocalProductChart 1 u f ε h₂) :
    (∀ w ∈ Set.range h₁ ∩ Set.range h₂,
      ∃ W : Set E, IsOpen W ∧ w ∈ W ∧ W ⊆ Set.range h₁ ∩ Set.range h₂ ∧
        ∀ z ∈ W, ChartOrientAgree hh₁.1 hh₂.1 z ↔ ChartOrientAgree hh₁.1 hh₂.1 w) := by
  intro w ⟨hw₁, hw₂⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = chartCoordS h₁ hh₁.1 w := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = chartCoordU h₁ hh₁.1 w := ⟨_, rfl⟩
  have hpre_open : IsOpen ((fun p : ℝ × EuclideanSpace ℝ (Fin u) ↦
      h₁ (realEquivEuclideanOne p.1, p.2)) ⁻¹' Set.range h₂) :=
    hh₂.1.isOpen_range.preimage
      (hh₁.1.continuous.comp ((realEquivEuclideanOne.continuous.comp continuous_fst).prodMk
        continuous_snd))
  have h0_mem : (a₀, b₀) ∈ (fun p : ℝ × EuclideanSpace ℝ (Fin u) ↦
      h₁ (realEquivEuclideanOne p.1, p.2)) ⁻¹' Set.range h₂ := by
    change h₁ (realEquivEuclideanOne a₀, b₀) ∈ Set.range h₂
    rw [ha₀, hb₀, chart_apply_coords hh₁.1 hw₁]; exact hw₂
  obtain ⟨U₁, U₂, hU₁o, hU₂o, ha₀U₁, hb₀U₂, hUsub⟩ := isOpen_prod_iff.mp hpre_open a₀ b₀ h0_mem
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hU₁o a₀ ha₀U₁
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.isOpen_iff.mp hU₂o b₀ hb₀U₂
  obtain ⟨ρ, hρ_pos, hρ₁, hρ₂⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ :=
    ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, min_le_left _ _, min_le_right _ _⟩
  have hbox_in : ∀ t ∈ Set.Ioo (a₀ - ρ) (a₀ + ρ), ∀ b ∈ Metric.ball b₀ ρ,
      h₁ (realEquivEuclideanOne t, b) ∈ Set.range h₂ := fun t ht b hb ↦ by
    have ht' : t ∈ Metric.ball a₀ ρ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb' : b ∈ Metric.ball b₀ ρ₂ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hb).trans_le hρ₂)
    exact hUsub (Set.mk_mem_prod (hρ₁_sub ht') (hρ₂_sub hb'))
  have htr := chartCoordS_transition_box hlam hcon_s hcon_u hh₁ hh₂
    (fun t ht ↦ hbox_in t ht b₀ (Metric.mem_ball_self hρ_pos))
  let W : Set E :=
    h₁ '' ((realEquivEuclideanOne '' Set.Ioo (a₀ - ρ / 2) (a₀ + ρ / 2)) ×ˢ Metric.ball b₀ ρ)
  have hW_open : IsOpen W :=
    hh₁.1.isOpenMap _ ((realEquivEuclideanOne.isOpenMap _ isOpen_Ioo).prod Metric.isOpen_ball)
  have hwW : w ∈ W :=
    ⟨(realEquivEuclideanOne a₀, b₀),
      ⟨⟨a₀, ⟨by linarith, by linarith⟩, rfl⟩, Metric.mem_ball_self hρ_pos⟩,
      by rw [ha₀, hb₀, chart_apply_coords hh₁.1 hw₁]⟩
  have hW_sub : W ⊆ Set.range h₁ ∩ Set.range h₂ := by
    rintro _ ⟨⟨_, b⟩, ⟨⟨t, ht, rfl⟩, hb⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, hbox_in t ⟨by linarith [ht.1], by linarith [ht.2]⟩ b hb⟩
  refine ⟨W, hW_open, hwW, hW_sub, fun z hz ↦ ?_⟩
  obtain ⟨⟨_, bz⟩, ⟨⟨az, haz, rfl⟩, hbz⟩, rfl⟩ := hz
  have haz_eq : chartCoordS h₁ hh₁.1 (h₁ (realEquivEuclideanOne az, bz)) = az := by
    rw [chartCoordS_apply, realEquivEuclideanOne_apply]
  have hbz_eq : chartCoordU h₁ hh₁.1 (h₁ (realEquivEuclideanOne az, bz)) = bz := by
    rw [chartCoordU_apply]
  have hsub_z : Set.Ioo (az - ρ / 2) (az + ρ / 2) ⊆ Set.Ioo (a₀ - ρ) (a₀ + ρ) := fun t ht ↦
    ⟨by linarith [ht.1, haz.1], by linarith [ht.2, haz.2]⟩
  rcases htr.2 with hmono | hanti
  · have hw_yes : ChartOrientAgree hh₁.1 hh₂.1 w := by
      refine ⟨ρ, hρ_pos, ?_, ?_⟩
      · intro t ht; rw [← ha₀] at ht; rw [← hb₀]
        exact hbox_in t ht b₀ (Metric.mem_ball_self hρ_pos)
      · rw [← ha₀, ← hb₀]; exact hmono
    have hz_yes : ChartOrientAgree hh₁.1 hh₂.1 (h₁ (realEquivEuclideanOne az, bz)) := by
      refine ⟨ρ / 2, half_pos hρ_pos, ?_, ?_⟩
      · intro t ht; rw [haz_eq] at ht; rw [hbz_eq]; exact hbox_in t (hsub_z ht) bz hbz
      · intro t₁ ht₁ t₂ ht₂ hlt
        rw [haz_eq] at ht₁ ht₂; rw [hbz_eq]; dsimp only
        rw [htr.1 bz t₁ (hsub_z ht₁) (hbox_in t₁ (hsub_z ht₁) bz hbz),
          htr.1 bz t₂ (hsub_z ht₂) (hbox_in t₂ (hsub_z ht₂) bz hbz)]
        exact hmono (hsub_z ht₁) (hsub_z ht₂) hlt
    exact iff_of_true hz_yes hw_yes
  · have hw_no : ¬ ChartOrientAgree hh₁.1 hh₂.1 w :=
      not_chartOrientAgree_of_strictAntiOn hh₁.1 hh₂.1 hρ_pos (by rw [← ha₀, ← hb₀]; exact hanti)
    have hz_no : ¬ ChartOrientAgree hh₁.1 hh₂.1 (h₁ (realEquivEuclideanOne az, bz)) := by
      apply not_chartOrientAgree_of_strictAntiOn hh₁.1 hh₂.1 (half_pos hρ_pos)
      intro t₁ ht₁ t₂ ht₂ hlt
      rw [haz_eq] at ht₁ ht₂; rw [hbz_eq]; dsimp only
      rw [htr.1 bz t₁ (hsub_z ht₁) (hbox_in t₁ (hsub_z ht₁) bz hbz),
        htr.1 bz t₂ (hsub_z ht₂) (hbox_in t₂ (hsub_z ht₂) bz hbz)]
      exact hanti (hsub_z ht₁) (hsub_z ht₂) hlt
    exact iff_of_false hz_no hw_no

private lemma chartOrientAgree_cocycle {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    {h₁ h₂ h₃ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : IsLocalProductChart 1 u f ε h₁) (hh₂ : IsLocalProductChart 1 u f ε h₂)
    (hh₃ : IsLocalProductChart 1 u f ε h₃)
    {w : E} (hw₁ : w ∈ Set.range h₁) (hw₂ : w ∈ Set.range h₂) (hw₃ : w ∈ Set.range h₃) :
    ChartOrientAgree hh₁.1 hh₃.1 w ↔
      (ChartOrientAgree hh₁.1 hh₂.1 w ↔ ChartOrientAgree hh₂.1 hh₃.1 w) := by
  let a₁ := chartCoordS h₁ hh₁.1 w; let b₁ := chartCoordU h₁ hh₁.1 w
  let a₂ := chartCoordS h₂ hh₂.1 w; let b₂ := chartCoordU h₂ hh₂.1 w
  -- Choose `δ₂ > 0` for `h₂ → h₃` around `w`.
  have hpre₂₃ : IsOpen ((fun t : ℝ ↦ h₂ (realEquivEuclideanOne t, b₂)) ⁻¹' Set.range h₃) :=
    hh₃.1.isOpen_range.preimage
      (hh₂.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const))
  have ha₂_mem : a₂ ∈ (fun t : ℝ ↦ h₂ (realEquivEuclideanOne t, b₂)) ⁻¹' Set.range h₃ := by
    change h₂ (realEquivEuclideanOne a₂, b₂) ∈ Set.range h₃
    rwa [chart_apply_coords hh₂.1 hw₂]
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hpre₂₃ a₂ ha₂_mem
  have hin₂₃ : ∀ s ∈ Set.Ioo (a₂ - δ₂) (a₂ + δ₂),
      h₂ (realEquivEuclideanOne s, b₂) ∈ Set.range h₃ := fun s hs ↦
    hδ₂_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  -- Choose `δ₁ > 0` for `h₁ → h₂ ∩ h₃` and landing in `|a₂' - a₂| < δ₂`.
  have hpre₁₂ : IsOpen ((fun t : ℝ ↦ h₁ (realEquivEuclideanOne t, b₁)) ⁻¹'
      (Set.range h₂ ∩ Set.range h₃)) :=
    (hh₂.1.isOpen_range.inter hh₃.1.isOpen_range).preimage
      (hh₁.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const))
  have ha₁_mem : a₁ ∈ (fun t : ℝ ↦ h₁ (realEquivEuclideanOne t, b₁)) ⁻¹'
      (Set.range h₂ ∩ Set.range h₃) := by
    change h₁ (realEquivEuclideanOne a₁, b₁) ∈ Set.range h₂ ∩ Set.range h₃
    rw [chart_apply_coords hh₁.1 hw₁]; exact ⟨hw₂, hw₃⟩
  obtain ⟨δ₁₀, hδ₁₀_pos, hδ₁₀_sub⟩ := Metric.isOpen_iff.mp hpre₁₂ a₁ ha₁_mem
  have hcont₁₂ : ContinuousOn
      (fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₁))) (Metric.ball a₁ δ₁₀) :=
    (continuousOn_chartCoordS hh₂.1).comp
      (hh₁.1.continuous.comp
        (realEquivEuclideanOne.continuous.prodMk continuous_const)).continuousOn
      (fun t ht ↦ (hδ₁₀_sub ht).1)
  have hcontAt : ContinuousAt
      (fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₁))) a₁ :=
    hcont₁₂.continuousAt (Metric.ball_mem_nhds a₁ hδ₁₀_pos)
  obtain ⟨δ₁₁, hδ₁₁_pos, hδ₁₁_sub⟩ := Metric.continuousAt_iff.mp hcontAt δ₂ hδ₂_pos
  let δ₁ := min δ₁₀ δ₁₁
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁₀_pos hδ₁₁_pos
  have hin₁₂ : ∀ t ∈ Set.Ioo (a₁ - δ₁) (a₁ + δ₁),
      h₁ (realEquivEuclideanOne t, b₁) ∈ Set.range h₂ := fun t ht ↦
    (hδ₁₀_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_le (min_le_left _ _))).1
  have hin₁₃ : ∀ t ∈ Set.Ioo (a₁ - δ₁) (a₁ + δ₁),
      h₁ (realEquivEuclideanOne t, b₁) ∈ Set.range h₃ := fun t ht ↦
    (hδ₁₀_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_le (min_le_left _ _))).2
  let ψ₁₂ : ℝ → ℝ := fun t ↦ chartCoordS h₂ hh₂.1 (h₁ (realEquivEuclideanOne t, b₁))
  let ψ₂₃ : ℝ → ℝ := fun s ↦ chartCoordS h₃ hh₃.1 (h₂ (realEquivEuclideanOne s, b₂))
  let ψ₁₃ : ℝ → ℝ := fun t ↦ chartCoordS h₃ hh₃.1 (h₁ (realEquivEuclideanOne t, b₁))
  have hψ₁₂_in : ∀ t ∈ Set.Ioo (a₁ - δ₁) (a₁ + δ₁), ψ₁₂ t ∈ Set.Ioo (a₂ - δ₂) (a₂ + δ₂) := by
    intro t ht
    have hta : |t - a₁| < δ₁ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hδ₁₁_sub (by
      rw [Real.dist_eq]
      exact hta.trans_le (min_le_right _ _))
    have hwa : ψ₁₂ a₁ = a₂ := by dsimp [ψ₁₂]; rw [chart_apply_coords hh₁.1 hw₁]
    change dist (ψ₁₂ t) (ψ₁₂ a₁) < δ₂ at hd
    rw [hwa, Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hcomp_eq : ∀ t ∈ Set.Ioo (a₁ - δ₁) (a₁ + δ₁), ψ₁₃ t = ψ₂₃ (ψ₁₂ t) := by
    intro t ht
    let z := h₁ (realEquivEuclideanOne t, b₁)
    have hz₂ : z ∈ Set.range h₂ := hin₁₂ t ht
    have hz₃ : z ∈ Set.range h₃ := hin₁₃ t ht
    have hz_eq : z = h₂ (realEquivEuclideanOne (ψ₁₂ t), chartCoordU h₂ hh₂.1 z) :=
      (chart_apply_coords hh₂.1 hz₂).symm
    have htr23 := chartCoordS_transition_box hlam hcon_s hcon_u hh₂ hh₃ hin₂₃
    have h1 := htr23.1 (chartCoordU h₂ hh₂.1 z) (ψ₁₂ t) (hψ₁₂_in t ht) (by rw [← hz_eq]; exact hz₃)
    dsimp [ψ₁₃, ψ₂₃]
    rwa [← hz_eq] at h1
  have htr₁₂ := (chartCoordS_transition_box hlam hcon_s hcon_u hh₁ hh₂ hin₁₂).2
  have htr₂₃ := (chartCoordS_transition_box hlam hcon_s hcon_u hh₂ hh₃ hin₂₃).2
  have hmono_iff : ∀ {hA hB : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
      (hhA : Topology.IsOpenEmbedding hA) (hhB : Topology.IsOpenEmbedding hB)
      {δ : ℝ} (hδ : 0 < δ)
      (hin : ∀ t ∈ Set.Ioo (chartCoordS hA hhA w - δ) (chartCoordS hA hhA w + δ),
        hA (realEquivEuclideanOne t, chartCoordU hA hhA w) ∈ Set.range hB),
      (StrictMonoOn (fun t ↦
          chartCoordS hB hhB (hA (realEquivEuclideanOne t, chartCoordU hA hhA w)))
        (Set.Ioo (chartCoordS hA hhA w - δ) (chartCoordS hA hhA w + δ)) →
          ChartOrientAgree hhA hhB w) ∧
      (StrictAntiOn (fun t ↦
          chartCoordS hB hhB (hA (realEquivEuclideanOne t, chartCoordU hA hhA w)))
        (Set.Ioo (chartCoordS hA hhA w - δ) (chartCoordS hA hhA w + δ)) →
          ¬ ChartOrientAgree hhA hhB w) := fun {_ _} hhA hhB {δ} hδ hin ↦
    ⟨fun hm ↦ ⟨δ, hδ, hin, hm⟩, not_chartOrientAgree_of_strictAntiOn hhA hhB hδ⟩
  rcases htr₁₂ with h12m | h12a <;> rcases htr₂₃ with h23m | h23a
  · have h13m : StrictMonoOn ψ₁₃ (Set.Ioo (a₁ - δ₁) (a₁ + δ₁)) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
      rw [hcomp_eq t₁ ht₁, hcomp_eq t₂ ht₂]
      exact h23m (hψ₁₂_in t₁ ht₁) (hψ₁₂_in t₂ ht₂) (h12m ht₁ ht₂ hlt)
    exact iff_of_true ((hmono_iff hh₁.1 hh₃.1 hδ₁_pos hin₁₃).1 h13m)
      (iff_of_true ((hmono_iff hh₁.1 hh₂.1 hδ₁_pos hin₁₂).1 h12m)
        ((hmono_iff hh₂.1 hh₃.1 hδ₂_pos hin₂₃).1 h23m))
  · have h13a : StrictAntiOn ψ₁₃ (Set.Ioo (a₁ - δ₁) (a₁ + δ₁)) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
      rw [hcomp_eq t₁ ht₁, hcomp_eq t₂ ht₂]
      exact h23a (hψ₁₂_in t₁ ht₁) (hψ₁₂_in t₂ ht₂) (h12m ht₁ ht₂ hlt)
    exact iff_of_false ((hmono_iff hh₁.1 hh₃.1 hδ₁_pos hin₁₃).2 h13a)
      (fun h ↦ ((hmono_iff hh₂.1 hh₃.1 hδ₂_pos hin₂₃).2 h23a)
        (h.mp ((hmono_iff hh₁.1 hh₂.1 hδ₁_pos hin₁₂).1 h12m)))
  · have h13a : StrictAntiOn ψ₁₃ (Set.Ioo (a₁ - δ₁) (a₁ + δ₁)) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
      rw [hcomp_eq t₁ ht₁, hcomp_eq t₂ ht₂]
      exact h23m (hψ₁₂_in t₂ ht₂) (hψ₁₂_in t₁ ht₁) (h12a ht₁ ht₂ hlt)
    exact iff_of_false ((hmono_iff hh₁.1 hh₃.1 hδ₁_pos hin₁₃).2 h13a)
      (fun h ↦ ((hmono_iff hh₁.1 hh₂.1 hδ₁_pos hin₁₂).2 h12a)
        (h.mpr ((hmono_iff hh₂.1 hh₃.1 hδ₂_pos hin₂₃).1 h23m)))
  · have h13m : StrictMonoOn ψ₁₃ (Set.Ioo (a₁ - δ₁) (a₁ + δ₁)) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
      rw [hcomp_eq t₁ ht₁, hcomp_eq t₂ ht₂]
      exact h23a (hψ₁₂_in t₂ ht₂) (hψ₁₂_in t₁ ht₁) (h12a ht₁ ht₂ hlt)
    exact iff_of_true ((hmono_iff hh₁.1 hh₃.1 hδ₁_pos hin₁₃).1 h13m)
      (iff_of_false ((hmono_iff hh₁.1 hh₂.1 hδ₁_pos hin₁₂).2 h12a)
        ((hmono_iff hh₂.1 hh₃.1 hδ₂_pos hin₂₃).2 h23a))

/-- On a simply connected, locally path-connected metric space `E`, any family of `(1, u)` local
product charts with exponential contraction can be oriented consistently so that EVERY overlap
has strictly increasing `W^s`-transitions. -/
theorem exists_positively_oriented_charts {E : Type*} [MetricSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {u : ℕ} {f : E ≃ₜ E}
    {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (_hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hcharts : ∀ a : E, ∃ h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E,
      IsLocalProductChart 1 u f ε h ∧ h (0, 0) = a ∧
        Metric.ball a r₀ ⊆ Set.range h ∧ Set.range h ⊆ Metric.ball a (ε / 4)) :
    ∃ hpos : E → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E),
      (∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
        Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4)) ∧
      (∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
        (hb : IsLocalProductChart 1 u f ε (hpos b)),
        ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
          (∀ t ∈ Set.Icc t₁ t₂, hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
            chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))) := by
  classical
  choose h hh hh0 hball hsub using hcharts
  -- Build the 2-sheeted orientation covering space on `E × Bool`.
  let agree (a b w : E) : Bool := decide (ChartOrientAgree (hh a).1 (hh b).1 w)
  have hagree_self : ∀ a : E, agree a a a = true := fun a ↦ by
    simp only [agree, decide_eq_true_eq]
    refine ⟨1, zero_lt_one,
      fun t _ ↦ ⟨(realEquivEuclideanOne t, chartCoordU (h a) (hh a).1 a), rfl⟩,
      fun t₁ _ t₂ _ hlt ↦ ?_⟩
    simpa only [chartCoordS_apply, realEquivEuclideanOne_apply] using hlt
  have hagree_loc : ∀ a b w, w ∈ Set.range (h a) ∩ Set.range (h b) →
      ∃ W : Set E, IsOpen W ∧ w ∈ W ∧ W ⊆ Set.range (h a) ∩ Set.range (h b) ∧
        ∀ z ∈ W, agree a b z = agree a b w := fun a b w hw ↦ by
    obtain ⟨W, hWo, hwW, hWsub, hWeq⟩ :=
      chartOrientAgree_locallyConstant_and_cocycle hlam hcon_s hcon_u (hh a) (hh b) w hw
    exact ⟨W, hWo, hwW, hWsub, fun z hz ↦ by simp only [agree, hWeq z hz]⟩
  have hagree_coc : ∀ a b c w, w ∈ Set.range (h a) → w ∈ Set.range (h b) → w ∈ Set.range (h c) →
      agree a c w = (agree a b w == agree b c w) := fun a b c w hwa hwb hwc ↦ by
    have hc := chartOrientAgree_cocycle hlam hcon_s hcon_u (hh a) (hh b) (hh c) hwa hwb hwc
    rw [Bool.eq_iff_iff]
    simp only [agree, beq_iff_eq, decide_eq_true_eq]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact hc
  -- Chart parametrization `φ a : range (h a) × Bool → E × Bool`.
  let φ (a : E) : Set.range (h a) × Bool → E × Bool :=
    fun p ↦ (p.1.1, agree a p.1.1 p.1.1 == p.2)
  let tOr : TopologicalSpace (E × Bool) :=
    { IsOpen := fun V ↦ ∀ a : E, IsOpen (φ a ⁻¹' V)
      isOpen_univ := fun _ ↦ isOpen_univ
      isOpen_inter := fun _ _ h1 h2 a ↦ (h1 a).inter (h2 a)
      isOpen_sUnion := fun S hS a ↦ by
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun V hV ↦ hS V hV a }
  -- Show each `φ a` is a homeomorphism onto `Prod.fst ⁻¹' Set.range (h a)` under `tOr`.
  have hφ_open_img : ∀ (a : E) (W : Set (Set.range (h a) × Bool)), IsOpen W →
      @IsOpen (E × Bool) tOr (φ a '' W) := by
    intro a W hW b
    -- Show `φ b ⁻¹' (φ a '' W)` is open in `Set.range (h b) × Bool`.
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨⟨w, hwb⟩, s⟩ hmem
    obtain ⟨⟨⟨w', hwa⟩, s'⟩, hmemW, heq⟩ := hmem
    have hww : w' = w := (Prod.ext_iff.mp heq).1
    subst w'
    have hss : (agree a w w == s') = (agree b w w == s) := (Prod.ext_iff.mp heq).2
    obtain ⟨U, hUo, hwU, hUsub, hUeq⟩ := hagree_loc a b w ⟨hwa, hwb⟩
    have hW_pre : IsOpen {z : Set.range (h a) | (z, s') ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨V₁, hV₁o, hV₁_eq⟩ := isOpen_induced_iff.mp hW_pre
    have hwV₁ : w ∈ V₁ := by
      have : (⟨w, hwa⟩ : Set.range (h a)) ∈ Subtype.val ⁻¹' V₁ := hV₁_eq.symm ▸ hmemW
      exact this
    let U' : Set (Set.range (h b) × Bool) :=
      (Subtype.val ⁻¹' (U ∩ V₁)) ×ˢ {s}
    refine ⟨U', ?_, (hUo.inter hV₁o).preimage continuous_subtype_val |>.prod (isOpen_discrete _),
      ⟨⟨hwU, hwV₁⟩, rfl⟩⟩
    rintro ⟨⟨z, hzb⟩, sz⟩ ⟨⟨hzU, hzV₁⟩, hsz⟩
    simp only [Set.mem_singleton_iff] at hsz; subst sz
    have hza : z ∈ Set.range (h a) := (hUsub hzU).1
    have hzW : (⟨z, hza⟩, s') ∈ W := by
      have : (⟨z, hza⟩ : Set.range (h a)) ∈ Subtype.val ⁻¹' V₁ := hzV₁
      rwa [hV₁_eq] at this
    refine ⟨(⟨z, hza⟩, s'), hzW, Prod.ext rfl ?_⟩
    have hzz : z ∈ Set.range (h z) := ⟨(0, 0), hh0 z⟩
    have hcoc_z := hagree_coc a b z z hza hzb hzz
    have hcoc_w := hagree_coc a b w w hwa hwb ⟨(0, 0), hh0 w⟩
    have hcoc_wz : agree a z z = (agree a b z == agree b z z) := hcoc_z
    have hcoc_ww : agree a w w = (agree a b w == agree b w w) := hcoc_w
    have hab_eq : agree a b z = agree a b w := hUeq z hzU
    change (agree a z z == s') = (agree b z z == s)
    rw [hcoc_wz, hab_eq]
    rw [hcoc_ww] at hss
    revert hss
    cases agree a b w <;> cases agree b z z <;> cases agree b w w <;>
      cases s <;> cases s' <;> decide
  have hcov : @IsCoveringMap (E × Bool) E tOr _ Prod.fst := by
    intro a
    have hopen_pre : @IsOpen (E × Bool) tOr (Prod.fst ⁻¹' Set.range (h a)) := by
      have heq : Prod.fst ⁻¹' Set.range (h a) = φ a '' Set.univ := by
        ext ⟨w, b⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and, Prod.exists,
          Subtype.exists, φ]
        constructor
        · intro hw
          refine ⟨w, hw, agree a w w == b, Prod.ext rfl ?_⟩
          cases agree a w w <;> cases b <;> rfl
        · rintro ⟨w', hw', _, heq⟩
          have h1 : w' = w := (Prod.ext_iff.mp heq).1
          exact h1 ▸ hw'
      rw [heq]; exact hφ_open_img a Set.univ isOpen_univ
    let H : @Homeomorph (Prod.fst ⁻¹' Set.range (h a)) (Set.range (h a) × Bool)
        (@instTopologicalSpaceSubtype _ _ tOr) _ :=
      { toFun := fun p ↦ (⟨p.1.1, p.2⟩, agree a p.1.1 p.1.1 == p.1.2)
        invFun := fun q ↦ ⟨φ a q, q.1.2⟩
        left_inv := fun ⟨⟨w, b⟩, hw⟩ ↦ Subtype.ext (Prod.ext rfl (by
          dsimp [φ]; cases agree a w w <;> cases b <;> rfl))
        right_inv := fun ⟨⟨w, hw⟩, s⟩ ↦ Prod.ext rfl (by
          dsimp [φ]; cases agree a w w <;> cases s <;> rfl)
        continuous_toFun := by
          rw [@continuous_def _ _ (@instTopologicalSpaceSubtype _ _ tOr)]
          intro W hW
          have hpre_eq : (fun p : Prod.fst ⁻¹' Set.range (h a) ↦
              (⟨p.1.1, p.2⟩, agree a p.1.1 p.1.1 == p.1.2)) ⁻¹' W =
              Subtype.val ⁻¹' (φ a '' W) := by
            ext ⟨⟨w, b⟩, hw⟩
            simp only [Set.mem_preimage, Set.mem_image, Prod.exists, Subtype.exists, φ]
            constructor
            · intro hm
              refine ⟨w, hw, agree a w w == b, hm, Prod.ext rfl ?_⟩
              cases agree a w w <;> cases b <;> rfl
            · rintro ⟨w', hw', s, hsW, heq⟩
              have h1 : w' = w := (Prod.ext_iff.mp heq).1
              have h2 : (agree a w' w' == s) = b := (Prod.ext_iff.mp heq).2
              subst w'
              have hs_eq : (agree a w w == b) = s := by
                rw [← h2]; cases agree a w w <;> cases s <;> rfl
              rwa [hs_eq]
          rw [hpre_eq]
          exact (@isOpen_induced _ _ tOr _ _ (hφ_open_img a W hW))
        continuous_invFun := by
          have hφc : @Continuous (Set.range (h a) × Bool) (E × Bool) _ tOr (φ a) := by
            rw [@continuous_def _ _ _ tOr]; intro V hV; exact hV a
          exact @Continuous.subtype_mk (E × Bool) (Set.range (h a) × Bool) tOr _ _ (φ a) hφc _ }
    have heven : @IsEvenlyCovered (E × Bool) E tOr _ Prod.fst a Bool _ :=
      ⟨inferInstance, Set.range (h a), ⟨(0, 0), hh0 a⟩, (hh a).1.isOpen_range,
        hopen_pre, H, fun _ ↦ rfl⟩
    exact heven.to_isEvenlyCovered_preimage
  -- Lift `id : E → E` to a continuous global section `σ : E → E × Bool`!
  obtain ⟨u₀⟩ := PathConnectedSpace.nonempty (X := E)
  obtain ⟨σ, ⟨_, hσ_comp⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id E) u₀ (u₀, true) rfl
  have hσ_fst : ∀ a : E, (σ a).1 = a := fun a ↦ congrFun hσ_comp a
  -- Flip `h a` according to `(σ a).2`.
  let hpos : E → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) :=
    fun a p ↦ if (σ a).2 then h a p else h a (-p.1, p.2)
  have hrange_eq : ∀ c : E, Set.range (hpos c) = Set.range (h c) := fun c ↦ by
    by_cases hs : (σ c).2 = true
    · simp only [hpos, hs, ↓reduceIte]
    · have hsf : (σ c).2 = false := Bool.eq_false_iff.mpr hs
      simp only [hpos, hsf, Bool.false_eq_true, ↓reduceIte]
      ext z; constructor
      · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨(-x, y), rfl⟩
      · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨(-x, y), by simp⟩
  have hhpos_spec : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4) := by
    intro a
    refine ⟨?_, ?_, (hrange_eq a).symm ▸ hball a, (hrange_eq a).symm ▸ hsub a⟩
    · by_cases hs : (σ a).2 = true
      · simp only [hpos, hs, ↓reduceIte]; exact hh a
      · have hsf : (σ a).2 = false := Bool.eq_false_iff.mpr hs
        simp only [hpos, hsf, Bool.false_eq_true, ↓reduceIte]
        exact isLocalProductChart_flip (hh a)
    · by_cases hs : (σ a).2 = true
      · simp only [hpos, hs, ↓reduceIte]; exact hh0 a
      · have hsf : (σ a).2 = false := Bool.eq_false_iff.mpr hs
        simp only [hpos, hsf, Bool.false_eq_true, ↓reduceIte, neg_zero]; exact hh0 a
  -- Key property: on every `Set.range (h a)`, the local trivialization of `σ` is constant!
  have hσ_agree : ∀ a w : E, w ∈ Set.range (h a) →
      (agree a w w == (σ w).2) = (σ a).2 := by
    intro a w hw
    let g : Set.range (h a) → Bool := fun z ↦ agree a z.1 z.1 == (σ z.1).2
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro S _
      have hpre : g ⁻¹' S =
          (fun z : Set.range (h a) ↦ σ z.1) ⁻¹' (φ a '' (Set.univ ×ˢ S)) := by
        ext ⟨z, hz⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
          Prod.exists, Subtype.exists, φ, g]
        constructor
        · intro hm
          refine ⟨z, hz, agree a z z == (σ z).2, hm, Prod.ext (hσ_fst z).symm ?_⟩
          cases agree a z z <;> cases (σ z).2 <;> rfl
        · rintro ⟨z', hz', s, hsS, heq⟩
          have hz_eq : z' = z := (Prod.ext_iff.mp heq).1.trans (hσ_fst z)
          subst z'
          have hb : (agree a z z == s) = (σ z).2 := (Prod.ext_iff.mp heq).2
          have : (agree a z z == (σ z).2) = s := by
            rw [← hb]; cases agree a z z <;> cases s <;> rfl
          rwa [this]
      rw [hpre]
      exact (σ.continuous.comp continuous_subtype_val).isOpen_preimage _
        (hφ_open_img a (Set.univ ×ˢ S) (isOpen_univ.prod (isOpen_discrete _)))
    have hconn : IsPreconnected (Set.univ : Set (Set.range (h a))) := by
      have heq : (Set.univ : Set (Set.range (h a))) =
          (fun p ↦ (⟨h a p, ⟨p, rfl⟩⟩ : Set.range (h a))) '' Set.univ := by
        ext ⟨z, p, rfl⟩; simp
      rw [heq]
      exact isPreconnected_univ.image _
        ((hh a).1.continuous.subtype_mk (fun p ↦ ⟨p, rfl⟩)).continuousOn
    have hconst := ((IsLocallyConstant.iff_continuous g).mpr hg_cont).apply_eq_of_isPreconnected
      hconn (Set.mem_univ ⟨w, hw⟩) (Set.mem_univ ⟨a, ⟨(0, 0), hh0 a⟩⟩)
    dsimp [g] at hconst
    rw [hagree_self a] at hconst
    simpa only [Bool.true_beq] using hconst
  -- Deduce `ChartOrientAgree (hpos a) (hpos b) w` for all `w ∈ range (hpos a) ∩ range (hpos b)`.
  have hpos_agree : ∀ a b w : E, w ∈ Set.range (hpos a) → w ∈ Set.range (hpos b) →
      ChartOrientAgree (hhpos_spec a).1.1 (hhpos_spec b).1.1 w := by
    intro a b w hwa hwb
    have hwa' : w ∈ Set.range (h a) := hrange_eq a ▸ hwa
    have hwb' : w ∈ Set.range (h b) := hrange_eq b ▸ hwb
    have hcoc := hagree_coc a b w w hwa' hwb' ⟨(0, 0), hh0 w⟩
    have ha_eq := hσ_agree a w hwa'
    have hb_eq := hσ_agree b w hwb'
    have hsign_ab : agree a b w = ((σ a).2 == (σ b).2) := by
      revert hcoc ha_eq hb_eq
      cases agree a b w <;> cases agree a w w <;> cases agree b w w <;>
        cases (σ w).2 <;> cases (σ a).2 <;> cases (σ b).2 <;> decide
    have hflip_agree : ∀ c : E, w ∈ Set.range (h c) →
        (ChartOrientAgree (hhpos_spec c).1.1 (hh c).1 w ↔ (σ c).2 = true) := fun c _ ↦ by
      by_cases hs : (σ c).2 = true
      · refine iff_of_true ?_ hs
        refine ⟨1, zero_lt_one, fun t _ ↦ ?_, fun t₁ _ t₂ _ hlt ↦ ?_⟩
        · simp only [hpos, hs, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [hpos, hs, ↓reduceIte, chartCoordS_apply, realEquivEuclideanOne_apply]
          exact hlt
      · have hsf : (σ c).2 = false := Bool.eq_false_iff.mpr hs
        refine iff_of_false ?_ hs
        rintro ⟨δ, hδ, -, hmon⟩
        let c₀ := chartCoordS (hpos c) (hhpos_spec c).1.1 w
        have ht₁ : c₀ - δ / 2 ∈ Set.Ioo (c₀ - δ) (c₀ + δ) := ⟨by linarith, by linarith⟩
        have ht₂ : c₀ + δ / 2 ∈ Set.Ioo (c₀ - δ) (c₀ + δ) := ⟨by linarith, by linarith⟩
        have hlt := hmon ht₁ ht₂ (by linarith)
        simp only [hpos, hsf, Bool.false_eq_true, ↓reduceIte, chartCoordS_apply,
          PiLp.neg_apply, realEquivEuclideanOne_apply] at hlt
        linarith
    have hc1 := chartOrientAgree_cocycle hlam hcon_s hcon_u (hhpos_spec a).1 (hh a) (hh b)
      hwa hwa' hwb'
    have hc2 := chartOrientAgree_cocycle hlam hcon_s hcon_u (hhpos_spec a).1 (hh b) (hhpos_spec b).1
      hwa hwb' hwb
    have hc3 := chartOrientAgree_cocycle hlam hcon_s hcon_u (hhpos_spec b).1 (hh b) (hhpos_spec b).1
      hwb hwb' hwb
    have hself_b : ChartOrientAgree (hhpos_spec b).1.1 (hhpos_spec b).1.1 w :=
      ⟨1, zero_lt_one, fun t _ ↦ ⟨_, rfl⟩,
        fun t₁ _ t₂ _ hlt ↦ by
          simpa only [chartCoordS_apply, realEquivEuclideanOne_apply] using hlt⟩
    have hba : ChartOrientAgree (hh b).1 (hhpos_spec b).1.1 w ↔ (σ b).2 = true :=
      (hc3.mp hself_b).symm.trans (hflip_agree b hwb')
    have hab : ChartOrientAgree (hh a).1 (hh b).1 w ↔ ((σ a).2 = true ↔ (σ b).2 = true) := by
      have h1 : agree a b w = true ↔ (σ a).2 = (σ b).2 := by rw [hsign_ab, beq_iff_eq]
      dsimp only [agree] at h1
      rw [decide_eq_true_eq] at h1
      exact h1.trans (by cases (σ a).2 <;> cases (σ b).2 <;> simp)
    have h1 : ChartOrientAgree (hhpos_spec a).1.1 (hh b).1 w ↔ (σ b).2 = true := by
      rw [hc1, hflip_agree a hwa', hab]; cases (σ a).2 <;> cases (σ b).2 <;> simp
    exact hc2.mpr (h1.trans hba.symm)
  refine ⟨hpos, hhpos_spec, fun a b ha hb y t₁ t₂ hlt hin ↦ ?_⟩
  -- Local strict monotonicity at every `t ∈ Icc t₁ t₂` implies global strict monotonicity on `Icc`.
  let φ : ℝ → ℝ := fun t ↦ chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t, y))
  have hφ_cont : ContinuousOn φ (Set.Icc t₁ t₂) :=
    (continuousOn_chartCoordS hb.1).comp
      (ha.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const)).continuousOn
      hin
  have hloc_inc : ∀ t ∈ Set.Icc t₁ t₂, ∃ δ > 0, StrictMonoOn φ (Set.Ioo (t - δ) (t + δ)) := by
    intro t ht
    obtain ⟨δ, hδ, -, hmon⟩ := hpos_agree a b (hpos a (realEquivEuclideanOne t, y))
      ⟨(realEquivEuclideanOne t, y), rfl⟩ (hin t ht)
    simp only [chartCoordS_apply, realEquivEuclideanOne_apply, chartCoordU_apply] at hmon
    exact ⟨δ, hδ, hmon⟩
  -- Standard connectedness argument on `[t₁, t₂]`: `S = {t ∈ Icc t₁ t₂ | t = t₁ ∨ φ t₁ < φ t}`!
  let T : ℝ := sSup {t ∈ Set.Icc t₁ t₂ | ∀ s ∈ Set.Ioc t₁ t, φ t₁ < φ s}
  have hne : {t ∈ Set.Icc t₁ t₂ | ∀ s ∈ Set.Ioc t₁ t, φ t₁ < φ s}.Nonempty :=
    ⟨t₁, ⟨⟨le_rfl, hlt.le⟩, fun s hs ↦ (not_lt_of_ge hs.2 hs.1).elim⟩⟩
  have hbdd : BddAbove {t ∈ Set.Icc t₁ t₂ | ∀ s ∈ Set.Ioc t₁ t, φ t₁ < φ s} :=
    ⟨t₂, fun t ht ↦ ht.1.2⟩
  have hT_ge : t₁ ≤ T := le_csSup hbdd ⟨⟨le_rfl, hlt.le⟩, fun s hs ↦ (not_lt_of_ge hs.2 hs.1).elim⟩
  have hT_le : T ≤ t₂ := csSup_le hne fun t ht ↦ ht.1.2
  have hT_mem : T ∈ Set.Icc t₁ t₂ := ⟨hT_ge, hT_le⟩
  obtain ⟨δ, hδ_pos, hδ_mon⟩ := hloc_inc T hT_mem
  have hφT_ge : φ t₁ ≤ φ T := by
    rcases eq_or_lt_of_le hT_ge with hTeq | hTgt
    · rw [hTeq]
    · obtain ⟨t', ht', ht'_gt⟩ := exists_lt_of_lt_csSup hne (show max t₁ (T - δ / 2) < T from
        max_lt hTgt (by linarith))
      have ht'_gt1 : t₁ < t' := (le_max_left _ _).trans_lt ht'_gt
      have hφt' : φ t₁ < φ t' := ht'.2 t' ⟨ht'_gt1, le_rfl⟩
      have ht'_le_T : t' ≤ T := le_csSup hbdd ht'
      rcases eq_or_lt_of_le ht'_le_T with rfl | ht'_lt
      · exact hφt'.le
      · have hinc := hδ_mon ⟨by linarith [le_max_right t₁ (T - δ / 2)], by linarith⟩
          ⟨by linarith, by linarith⟩ ht'_lt
        linarith
  have hT_eq : T = t₂ := by
    by_contra hne_t₂
    have hT_lt : T < t₂ := lt_of_le_of_ne hT_le hne_t₂
    let T' : ℝ := min t₂ (T + δ / 2)
    have hT'_gt : T < T' := lt_min hT_lt (by linarith)
    have hT'_mem : T' ∈ {t ∈ Set.Icc t₁ t₂ | ∀ s ∈ Set.Ioc t₁ t, φ t₁ < φ s} := by
      refine ⟨⟨hT_ge.trans hT'_gt.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
      by_cases hsT : s < T
      · obtain ⟨t', ht', ht'_gt⟩ := exists_lt_of_lt_csSup hne hsT
        exact ht'.2 s ⟨hs.1, ht'_gt.le⟩
      · push Not at hsT
        rcases eq_or_lt_of_le hsT with rfl | hTs
        · have hTgt : t₁ < T := hs.1
          obtain ⟨t', ht', ht'_gt⟩ := exists_lt_of_lt_csSup hne (show max t₁ (T - δ / 2) < T from
            max_lt hTgt (by linarith))
          have hφt' : φ t₁ < φ t' := ht'.2 t' ⟨(le_max_left _ _).trans_lt ht'_gt, le_rfl⟩
          have ht'_le_T : t' ≤ T := le_csSup hbdd ht'
          rcases eq_or_lt_of_le ht'_le_T with rfl | ht'_lt
          · exact hφt'
          · exact hφt'.trans (hδ_mon ⟨by linarith [le_max_right t₁ (T - δ / 2)], by linarith⟩
              ⟨by linarith, by linarith⟩ ht'_lt)
        · have hinc := hδ_mon ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith [hs.2, min_le_right t₂ (T + δ / 2)]⟩ hTs
          linarith
    exact not_lt_of_ge (le_csSup hbdd hT'_mem) hT'_gt
  rw [hT_eq] at hδ_mon
  obtain ⟨t', ht', ht'_gt⟩ := exists_lt_of_lt_csSup hne (show max t₁ (t₂ - δ / 2) < T from
    hT_eq.symm ▸ max_lt hlt (by linarith))
  have hφt' : φ t₁ < φ t' := ht'.2 t' ⟨(le_max_left _ _).trans_lt ht'_gt, le_rfl⟩
  have ht'_le : t' ≤ t₂ := ht'.1.2
  rcases eq_or_lt_of_le ht'_le with rfl | ht'_lt
  · exact hφt'
  · exact hφt'.trans (hδ_mon ⟨by linarith [le_max_right t₁ (t₂ - δ / 2)], by linarith⟩
      ⟨by linarith, by linarith⟩ ht'_lt)

end GlobalStableOrientation

/-! ### 4. Leaf topologies and Euclidean leaf immersions via `MonotoneCellUnion` -/

section EuclideanLeafImmersions

/-- Intrinsic leaf topology on `W^s(f, x)` generated by horizontal slices of a local-product
atlas `h : E → ℝ^r × ℝ^u → E`. -/
@[instance_reducible]
def stableLeafTopology {E : Type*} [MetricSpace E] {r u : ℕ} {f : E ≃ₜ E} {ε : ℝ}
    (h : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → E)
    (hs_sub : ∀ a : E, localStableSet f ε a ⊆ stableSet f a)
    (hh : ∀ a : E, IsLocalProductChart r u f ε (h a) ∧ h a (0, 0) = a)
    (x : E) : TopologicalSpace ↥(stableSet f x) where
  IsOpen U := ∀ q ∈ U, ∃ δ > 0, ∀ a : EuclideanSpace ℝ (Fin r), ‖a‖ < δ →
    ∃ hm : h q.1 (a, 0) ∈ stableSet f x, ⟨h q.1 (a, 0), hm⟩ ∈ U
  isOpen_univ := fun q _ ↦ ⟨1, zero_lt_one, fun a _ ↦ by
    have hmem : h q.1 (a, 0) ∈ localStableSet f ε q.1 := by
      have h1 : h q.1 (a, 0) ∈ h q.1 '' (Set.univ ×ˢ {0}) := ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      rw [((hh q.1).1.2 0 0).1, (hh q.1).2] at h1; exact h1.1
    exact ⟨mem_stableSet_trans q.2 (hs_sub q.1 hmem), trivial⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := fun q ⟨hq₁, hq₂⟩ ↦ by
    obtain ⟨δ₁, hδ₁, hU₁⟩ := h₁ q hq₁
    obtain ⟨δ₂, hδ₂, hU₂⟩ := h₂ q hq₂
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha ↦ ?_⟩
    obtain ⟨hm, h1⟩ := hU₁ a (ha.trans_le (min_le_left _ _))
    obtain ⟨_, h2⟩ := hU₂ a (ha.trans_le (min_le_right _ _))
    exact ⟨hm, h1, h2⟩
  isOpen_sUnion S hS := fun q ⟨U, hUS, hqU⟩ ↦ by
    obtain ⟨δ, hδ, hU⟩ := hS U hUS q hqU
    exact ⟨δ, hδ, fun a ha ↦ let ⟨hm, hmem⟩ := hU a ha; ⟨hm, U, hUS, hmem⟩⟩

/-- Every global stable leaf `W^s(f, x)` equipped with its intrinsic leaf topology is homeomorphic
to `EuclideanSpace ℝ (Fin r)`, with a continuous bijective immersion `ι : ℝ^r → W^s(f, x)` into `E`
whose local plaque slices are open embeddings. -/
theorem exists_stableLeaf_homeomorph_euclideanSpace {E : Type*} [MetricSpace E] {r u : ℕ}
    {f : E ≃ₜ E} {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (h : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart r u f ε (h a) ∧ h a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (h a) ∧ Set.range (h a) ⊆ Metric.ball a (ε / 4))
    (x : E) :
    let tS := stableLeafTopology h (localStableSet_subset_stableSet_of_exp hlam hcon_s)
      (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x
    Nonempty (@Homeomorph ↥(stableSet f x) (EuclideanSpace ℝ (Fin r)) tS _) ∧
      @Continuous ↥(stableSet f x) E tS _ Subtype.val ∧
      ∀ (q : E) (hq : q ∈ stableSet f x),
        @Topology.IsOpenEmbedding (EuclideanSpace ℝ (Fin r)) ↥(stableSet f x) _ tS
          (fun a ↦ ⟨h q (a, 0), mem_stableSet_trans hq
            (localStableSet_subset_stableSet_of_exp hlam hcon_s q (by
              have h1 : h q (a, 0) ∈ h q '' (Set.univ ×ˢ {0}) :=
                ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
              rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1))⟩) := by
  intro tS
  have hs_sub := localStableSet_subset_stableSet_of_exp hlam hcon_s
  have hplaque_mem : ∀ (y q : E) (_ : q ∈ stableSet f y) (a : EuclideanSpace ℝ (Fin r)),
      h q (a, 0) ∈ stableSet f y := fun y q hq a ↦ by
    refine mem_stableSet_trans hq (hs_sub q ?_)
    have h1 : h q (a, 0) ∈ h q '' (Set.univ ×ˢ {0}) := ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
    rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1
  -- 1. Continuity of inclusion `Subtype.val : (W^s(x), tS) → E`.
  have hval_cont : @Continuous ↥(stableSet f x) E tS _ Subtype.val := by
    rw [@continuous_def _ _ tS]
    intro W hW q hqW
    have hpre : IsOpen ((fun a : EuclideanSpace ℝ (Fin r) ↦ h q.1 (a, 0)) ⁻¹' W) :=
      hW.preimage ((hh q.1).1.1.continuous.comp (continuous_id.prodMk continuous_const))
    have h0 : (0 : EuclideanSpace ℝ (Fin r)) ∈
        (fun a : EuclideanSpace ℝ (Fin r) ↦ h q.1 (a, 0)) ⁻¹' W := by
      change h q.1 (0, 0) ∈ W; rw [(hh q.1).2.1]; exact hqW
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre 0 h0
    refine ⟨δ, hδ_pos, fun a ha ↦
      ⟨hplaque_mem x q.1 q.2 a, hδ_sub (by simpa [Metric.mem_ball] using ha)⟩⟩
  -- 2. Every horizontal plaque `a ↦ h q (a, 0)` is an open embedding into `(W^s(y), tSy)`.
  have hplaque_open : ∀ (y q : E) (hq : q ∈ stableSet f y),
      let tSy := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) y
      @Topology.IsOpenEmbedding (EuclideanSpace ℝ (Fin r)) ↥(stableSet f y) _ tSy
        (fun a ↦ ⟨h q (a, 0), hplaque_mem y q hq a⟩) := by
    intro y q hq tSy
    let ψ : EuclideanSpace ℝ (Fin r) → ↥(stableSet f y) :=
      fun a ↦ ⟨h q (a, 0), hplaque_mem y q hq a⟩
    have hψ_inj : Function.Injective ψ := fun a₁ a₂ heq ↦
      (Prod.ext_iff.mp ((hh q).1.1.injective (congrArg Subtype.val heq))).1
    have hψ_open : ∀ V : Set (EuclideanSpace ℝ (Fin r)), IsOpen V → @IsOpen _ tSy (ψ '' V) := by
      intro V hV z hz
      obtain ⟨a₀, ha₀V, rfl⟩ := hz
      let p := h q (a₀, 0)
      have hopen_pre : IsOpen ((fun a : EuclideanSpace ℝ (Fin r) ↦ h p (a, 0)) ⁻¹'
          (h q '' (V ×ˢ Set.univ))) :=
        ((hh q).1.1.isOpenMap _ (hV.prod isOpen_univ)).preimage
          ((hh p).1.1.continuous.comp (continuous_id.prodMk continuous_const))
      have h0_mem : (0 : EuclideanSpace ℝ (Fin r)) ∈
          (fun a : EuclideanSpace ℝ (Fin r) ↦ h p (a, 0)) ⁻¹' (h q '' (V ×ˢ Set.univ)) := by
        change h p (0, 0) ∈ h q '' (V ×ˢ Set.univ)
        rw [(hh p).2.1]; exact ⟨(a₀, 0), ⟨ha₀V, Set.mem_univ _⟩, rfl⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_mem
      refine ⟨δ, hδ_pos, fun a ha ↦ ⟨hplaque_mem y p (hplaque_mem y q hq a₀) a, ?_⟩⟩
      obtain ⟨⟨a', b'⟩, ⟨ha'V, -⟩, heq⟩ := hδ_sub (by simpa [Metric.mem_ball] using ha)
      have hloc_p : h p (a, 0) ∈ localStableSet f ε p := by
        have h1 : h p (a, 0) ∈ h p '' (Set.univ ×ˢ {0}) := ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [((hh p).1.2 0 0).1, (hh p).2.1] at h1; exact h1.1
      have hmem_hq : h p (a, 0) ∈ localStableSet f ε (h q (a₀, 0)) ∩ Set.range (h q) :=
        ⟨hloc_p, ⟨(a', b'), heq⟩⟩
      rw [← ((hh q).1.2 a₀ 0).1] at hmem_hq
      obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, heq''⟩ := hmem_hq
      simp only [Set.mem_singleton_iff] at hb''
      have hpair := (hh q).1.1.injective (heq.trans heq''.symm)
      have ha''_eq : a'' = a' := (Prod.ext_iff.mp hpair).1.symm
      subst a''; subst hb''
      exact ⟨a', ha'V, Subtype.ext heq''⟩
    have hψ_cont : @Continuous _ _ _ tSy ψ := by
      rw [@continuous_def _ _ _ tSy]
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      intro a₀ ha₀
      obtain ⟨δ, hδ_pos, hδU⟩ := hU (ψ a₀) ha₀
      let p := h q (a₀, 0)
      have hopen_pre : IsOpen ((fun a : EuclideanSpace ℝ (Fin r) ↦ h q (a, 0)) ⁻¹'
          (h p '' (Metric.ball 0 δ ×ˢ Set.univ))) :=
        ((hh p).1.1.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)).preimage
          ((hh q).1.1.continuous.comp (continuous_id.prodMk continuous_const))
      have ha₀_mem : a₀ ∈ (fun a : EuclideanSpace ℝ (Fin r) ↦ h q (a, 0)) ⁻¹'
          (h p '' (Metric.ball 0 δ ×ˢ Set.univ)) := by
        change h q (a₀, 0) ∈ h p '' (Metric.ball 0 δ ×ˢ Set.univ)
        exact ⟨(0, 0), ⟨Metric.mem_ball_self hδ_pos, Set.mem_univ _⟩, (hh p).2.1⟩
      refine ⟨(fun a : EuclideanSpace ℝ (Fin r) ↦ h q (a, 0)) ⁻¹'
          (h p '' (Metric.ball 0 δ ×ˢ Set.univ)), fun a ha ↦ ?_, hopen_pre, ha₀_mem⟩
      obtain ⟨⟨a', b'⟩, ⟨ha'δ, -⟩, heq⟩ := ha
      have hloc_q : h q (a, 0) ∈ localStableSet f ε p := by
        have h1 : h q (a, 0) ∈ h q '' (Set.univ ×ˢ {0}) := ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [((hh q).1.2 a₀ 0).1] at h1; exact h1.1
      have hmem_hp : h q (a, 0) ∈ localStableSet f ε (h p (0, 0)) ∩ Set.range (h p) :=
        ⟨by rw [(hh p).2.1]; exact hloc_q, ⟨(a', b'), heq⟩⟩
      rw [← ((hh p).1.2 0 0).1] at hmem_hp
      obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, heq''⟩ := hmem_hp
      simp only [Set.mem_singleton_iff] at hb''
      have hpair := (hh p).1.1.injective (heq.trans heq''.symm)
      have ha''_eq : a'' = a' := (Prod.ext_iff.mp hpair).1.symm
      subst a''; subst hb''
      obtain ⟨hm, hmemU⟩ := hδU a' (by simpa [Metric.mem_ball] using ha'δ)
      have hsub_eq : ψ a = ⟨h p (a', 0), hm⟩ := Subtype.ext heq''.symm
      change ψ a ∈ U
      rwa [hsub_eq]
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hψ_cont hψ_inj
      (fun V hV ↦ hψ_open V hV)
  -- 3. `f ^ (k : ℤ)` induces a `tS`-homeomorphism `(W^s(x), tS) ≃ₜ (W^s(f^k x), tS_k)`.
  have hpow_homeo : ∀ k : ℕ,
      let tSk := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) ((f ^ (k : ℤ)) x)
      ∃ ek : @Homeomorph ↥(stableSet f x) ↥(stableSet f ((f ^ (k : ℤ)) x)) tS tSk,
        ∀ w : ↥(stableSet f x), (ek w).1 = (f ^ (k : ℤ)) w.1 := by
    intro k tSk
    have hstep_cont : ∀ (y z : E) (hz : z = f y),
        let tY := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) y
        let tZ := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) z
        @Continuous ↥(stableSet f y) ↥(stableSet f z) tY tZ
          (fun w ↦ ⟨f w.1, hz ▸ apply_mem_stableSet_apply_iff.mpr w.2⟩) ∧
        @Continuous ↥(stableSet f z) ↥(stableSet f y) tZ tY
          (fun w ↦ ⟨f.symm w.1, apply_mem_stableSet_apply_iff.mp (by
            simpa only [f.apply_symm_apply, ← hz] using w.2)⟩) := by
      intro y z hz
      subst z
      intro tY tFY
      constructor
      · rw [@continuous_def _ _ tY tFY]
        intro U hU q hqU
        obtain ⟨δ, hδ_pos, hδU⟩ := hU ⟨f q.1, apply_mem_stableSet_apply_iff.mpr q.2⟩ hqU
        have hopen_pre : IsOpen ((fun a : EuclideanSpace ℝ (Fin r) ↦ f (h q.1 (a, 0))) ⁻¹'
            (h (f q.1) '' (Metric.ball 0 δ ×ˢ Set.univ))) :=
          ((hh (f q.1)).1.1.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)).preimage
            (f.continuous.comp
              ((hh q.1).1.1.continuous.comp (continuous_id.prodMk continuous_const)))
        have h0_mem : (0 : EuclideanSpace ℝ (Fin r)) ∈
            (fun a : EuclideanSpace ℝ (Fin r) ↦ f (h q.1 (a, 0))) ⁻¹'
              (h (f q.1) '' (Metric.ball 0 δ ×ˢ Set.univ)) := by
          change f (h q.1 (0, 0)) ∈ h (f q.1) '' (Metric.ball 0 δ ×ˢ Set.univ)
          rw [(hh q.1).2.1]
          exact ⟨(0, 0), ⟨Metric.mem_ball_self hδ_pos, Set.mem_univ _⟩, (hh (f q.1)).2.1⟩
        obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_mem
        refine ⟨δ', hδ'_pos, fun a ha ↦ ?_⟩
        obtain ⟨⟨a', b'⟩, ⟨ha'δ, -⟩, heq⟩ := hδ'_sub (by simpa [Metric.mem_ball] using ha)
        have hloc_q : h q.1 (a, 0) ∈ localStableSet f ε q.1 := by
          have h1 : h q.1 (a, 0) ∈ h q.1 '' (Set.univ ×ˢ {0}) :=
            ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
          rw [((hh q.1).1.2 0 0).1, (hh q.1).2.1] at h1; exact h1.1
        have hloc_fq : f (h q.1 (a, 0)) ∈ localStableSet f ε (f q.1) := fun j ↦ by
          have hstep (w : E) : (f ^ (j : ℤ)) (f w) = (f ^ ((j + 1 : ℕ) : ℤ)) w := by
            rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one, Homeomorph.mul_apply]
          rw [hstep, hstep]; exact hloc_q (j + 1)
        have hmem_hfq : f (h q.1 (a, 0)) ∈
            localStableSet f ε (h (f q.1) (0, 0)) ∩ Set.range (h (f q.1)) :=
          ⟨by rw [(hh (f q.1)).2.1]; exact hloc_fq, ⟨(a', b'), heq⟩⟩
        rw [← ((hh (f q.1)).1.2 0 0).1] at hmem_hfq
        obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, heq''⟩ := hmem_hfq
        simp only [Set.mem_singleton_iff] at hb''
        have hpair := (hh (f q.1)).1.1.injective (heq.trans heq''.symm)
        have ha''_eq : a'' = a' := (Prod.ext_iff.mp hpair).1.symm
        subst a''; subst hb''
        obtain ⟨hm, hmemU⟩ := hδU a' (by simpa [Metric.mem_ball] using ha'δ)
        refine ⟨mem_stableSet_trans q.2 (hs_sub q.1 hloc_q), ?_⟩
        change (⟨f (h q.1 (a, 0)), _⟩ : ↥(stableSet f (f y))) ∈ U
        convert hmemU using 1; exact Subtype.ext heq''.symm
      · rw [@continuous_def _ _ tFY tY]
        intro U hU q hqU
        let q' : ↥(stableSet f y) := ⟨f.symm q.1, apply_mem_stableSet_apply_iff.mp (by
          simpa only [f.apply_symm_apply] using q.2)⟩
        obtain ⟨δ, hδ_pos, hδU⟩ := hU q' hqU
        have hopen_pre : IsOpen ((fun a : EuclideanSpace ℝ (Fin r) ↦ f.symm (h q.1 (a, 0))) ⁻¹'
            (h q'.1 '' (Metric.ball 0 δ ×ˢ Set.univ) ∩ Metric.ball q'.1 ε)) :=
          (((hh q'.1).1.1.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)).inter
            Metric.isOpen_ball).preimage
            (f.symm.continuous.comp ((hh q.1).1.1.continuous.comp
              (continuous_id.prodMk continuous_const)))
        have h0_mem : (0 : EuclideanSpace ℝ (Fin r)) ∈
            (fun a : EuclideanSpace ℝ (Fin r) ↦ f.symm (h q.1 (a, 0))) ⁻¹'
              (h q'.1 '' (Metric.ball 0 δ ×ˢ Set.univ) ∩ Metric.ball q'.1 ε) := by
          change f.symm (h q.1 (0, 0)) ∈
            h q'.1 '' (Metric.ball 0 δ ×ˢ Set.univ) ∩ Metric.ball q'.1 ε
          rw [(hh q.1).2.1]
          exact ⟨⟨(0, 0), ⟨Metric.mem_ball_self hδ_pos, Set.mem_univ _⟩, (hh q'.1).2.1⟩,
            Metric.mem_ball_self hε⟩
        obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_mem
        refine ⟨δ', hδ'_pos, fun a ha ↦ ?_⟩
        obtain ⟨⟨⟨a', b'⟩, ⟨ha'δ, -⟩, heq⟩, hball_ε⟩ :=
          hδ'_sub (by simpa [Metric.mem_ball] using ha)
        have hloc_q : h q.1 (a, 0) ∈ localStableSet f ε q.1 := by
          have h1 : h q.1 (a, 0) ∈ h q.1 '' (Set.univ ×ˢ {0}) :=
            ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
          rw [((hh q.1).1.2 0 0).1, (hh q.1).2.1] at h1; exact h1.1
        have hloc_fsq : f.symm (h q.1 (a, 0)) ∈ localStableSet f ε q'.1 := fun j ↦ by
          cases j with
          | zero =>
            simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
            rw [dist_comm]; exact (Metric.mem_ball.mp hball_ε).le
          | succ j =>
            have hstep (w : E) : (f ^ ((j + 1 : ℕ) : ℤ)) (f.symm w) = (f ^ (j : ℤ)) w := by
              rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one, Homeomorph.mul_apply,
                f.apply_symm_apply]
            change dist ((f ^ ((j + 1 : ℕ) : ℤ)) (f.symm q.1))
              ((f ^ ((j + 1 : ℕ) : ℤ)) (f.symm (h q.1 (a, 0)))) ≤ ε
            rw [hstep, hstep]; exact hloc_q j
        have hmem_hq' : f.symm (h q.1 (a, 0)) ∈
            localStableSet f ε (h q'.1 (0, 0)) ∩ Set.range (h q'.1) :=
          ⟨by rw [(hh q'.1).2.1]; exact hloc_fsq, ⟨(a', b'), heq⟩⟩
        rw [← ((hh q'.1).1.2 0 0).1] at hmem_hq'
        obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, heq''⟩ := hmem_hq'
        simp only [Set.mem_singleton_iff] at hb''
        have hpair := (hh q'.1).1.1.injective (heq.trans heq''.symm)
        have ha''_eq : a'' = a' := (Prod.ext_iff.mp hpair).1.symm
        subst a''; subst hb''
        obtain ⟨hm, hmemU⟩ := hδU a' (by simpa [Metric.mem_ball] using ha'δ)
        refine ⟨mem_stableSet_trans q.2 (hs_sub q.1 hloc_q), ?_⟩
        change (⟨f.symm (h q.1 (a, 0)), _⟩ : ↥(stableSet f y)) ∈ U
        convert hmemU using 1; exact Subtype.ext heq''.symm
    -- Induct on `k` to get continuity of `f^k` and `f^{-k}` in the leaf topologies.
    have hpow_both : ∀ m : ℕ,
        let tSm := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) ((f ^ (m : ℤ)) x)
        @Continuous ↥(stableSet f x) ↥(stableSet f ((f ^ (m : ℤ)) x)) tS tSm
          (fun w ↦ ⟨(f ^ (m : ℤ)) w.1, (zpow_mem_stableSet_zpow_iff (m : ℤ)).mpr w.2⟩) ∧
        @Continuous ↥(stableSet f ((f ^ (m : ℤ)) x)) ↥(stableSet f x) tSm tS
          (fun w ↦ ⟨(f ^ (-(m : ℤ))) w.1, (zpow_mem_stableSet_zpow_iff (m : ℤ)).mp (by
            have : (f ^ (m : ℤ)) ((f ^ (-(m : ℤ))) w.1) = w.1 := by
              rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
                Homeomorph.one_apply]
            rw [this]; exact w.2)⟩) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
        exact ⟨@continuous_id _ tS, @continuous_id _ tS⟩
      | succ m ih =>
        have hstep_f (w : E) : (f ^ ((m + 1 : ℕ) : ℤ)) w = f ((f ^ (m : ℤ)) w) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
        have hstep_fs (w : E) :
            (f ^ (-((m + 1 : ℕ) : ℤ))) w = (f ^ (-(m : ℤ))) (f.symm w) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
          rfl
        let tSm := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) ((f ^ (m : ℤ)) x)
        let tSm1 := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩)
          ((f ^ ((m + 1 : ℕ) : ℤ)) x)
        have hst := hstep_cont ((f ^ (m : ℤ)) x) ((f ^ ((m + 1 : ℕ) : ℤ)) x) (hstep_f x)
        refine ⟨?_, ?_⟩
        · have h1 := @Continuous.comp _ _ _ tS tSm tSm1 _ _ hst.1 ih.1
          have hfun : (fun w : ↥(stableSet f x) ↦
              (⟨(f ^ ((m + 1 : ℕ) : ℤ)) w.1,
                (zpow_mem_stableSet_zpow_iff ((m + 1 : ℕ) : ℤ)).mpr w.2⟩ :
                  ↥(stableSet f ((f ^ ((m + 1 : ℕ) : ℤ)) x)))) =
              (fun w : ↥(stableSet f ((f ^ (m : ℤ)) x)) ↦
                ⟨f w.1, (hstep_f x) ▸ apply_mem_stableSet_apply_iff.mpr w.2⟩) ∘
              (fun w : ↥(stableSet f x) ↦
                ⟨(f ^ (m : ℤ)) w.1, (zpow_mem_stableSet_zpow_iff (m : ℤ)).mpr w.2⟩) := by
            funext w; exact Subtype.ext (hstep_f w.1)
          rwa [hfun]
        · have h2 := @Continuous.comp _ _ _ tSm1 tSm tS _ _ ih.2 hst.2
          have hfun : (fun w : ↥(stableSet f ((f ^ ((m + 1 : ℕ) : ℤ)) x)) ↦
              (⟨(f ^ (-((m + 1 : ℕ) : ℤ))) w.1, (zpow_mem_stableSet_zpow_iff _).mp (by
                have hinv : (f ^ ((m + 1 : ℕ) : ℤ)) ((f ^ (-((m + 1 : ℕ) : ℤ))) w.1) = w.1 := by
                  rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
                    Homeomorph.one_apply]
                rw [hinv]; exact w.2)⟩ : ↥(stableSet f x))) =
              (fun w : ↥(stableSet f ((f ^ (m : ℤ)) x)) ↦
                ⟨(f ^ (-(m : ℤ))) w.1, (zpow_mem_stableSet_zpow_iff _).mp (by
                  have hinv : (f ^ (m : ℤ)) ((f ^ (-(m : ℤ))) w.1) = w.1 := by
                    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
                      Homeomorph.one_apply]
                  rw [hinv]; exact w.2)⟩) ∘
              (fun w : ↥(stableSet f ((f ^ ((m + 1 : ℕ) : ℤ)) x)) ↦
                ⟨f.symm w.1, apply_mem_stableSet_apply_iff.mp (by
                  simpa only [f.apply_symm_apply, ← hstep_f x] using w.2)⟩) := by
            funext w; exact Subtype.ext (hstep_fs w.1)
          rwa [hfun]
    obtain ⟨hc1, hc2⟩ := hpow_both k
    refine ⟨{
      toFun := fun w ↦ ⟨(f ^ (k : ℤ)) w.1, (zpow_mem_stableSet_zpow_iff (k : ℤ)).mpr w.2⟩
      invFun := fun w ↦ ⟨(f ^ (-(k : ℤ))) w.1, (zpow_mem_stableSet_zpow_iff (k : ℤ)).mp (by
        have : (f ^ (k : ℤ)) ((f ^ (-(k : ℤ))) w.1) = w.1 := by
          rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
        rw [this]; exact w.2)⟩
      left_inv := fun w ↦ Subtype.ext (by
        dsimp only
        rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp only
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply])
      continuous_toFun := hc1
      continuous_invFun := hc2 }, fun _ ↦ rfl⟩
  -- 4. Monotone open-cell exhaustion of `(W^s(x), tS)` via `MonotoneCellUnion`!
  let δ : ℝ := min ε (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hr₀)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, 0 < M₀ ∧ lam ^ M₀ * ε < δ := by
    have htend : Filter.Tendsto (fun m : ℕ ↦ lam ^ m * ε) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const ε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1.le _) hε.le)] at h1
    exact h1
  let q : ℕ → E := fun m ↦ (f ^ (m : ℤ)) x
  let U : ℕ → Set ↥(stableSet f x) := fun k ↦
    {z : ↥(stableSet f x) |
      ∃ a : EuclideanSpace ℝ (Fin r), (f ^ ((k * M₀ : ℕ) : ℤ)) z.1 = h (q (k * M₀)) (a, 0)}
  have hδ_in_plaque : ∀ (m : ℕ) (w : E), w ∈ localStableSet f δ (q m) →
      ∃ a : EuclideanSpace ℝ (Fin r), w = h (q m) (a, 0) := fun m w hw ↦ by
    have hw_ball : w ∈ Metric.ball (q m) r₀ := by
      have h0 : dist (q m) w ≤ δ := by simpa using hw 0
      rw [Metric.mem_ball, dist_comm]
      exact h0.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀))
    have hmem : w ∈ localStableSet f ε (h (q m) (0, 0)) ∩ Set.range (h (q m)) :=
      ⟨by rw [(hh (q m)).2.1]; exact localStableSet_mono (min_le_left _ _) _ hw,
        (hh (q m)).2.2.1 hw_ball⟩
    rw [← ((hh (q m)).1.2 0 0).1] at hmem
    obtain ⟨⟨a, b⟩, ⟨-, hb⟩, heq⟩ := hmem
    simp only [Set.mem_singleton_iff] at hb; subst hb
    exact ⟨a, heq.symm⟩
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun k z ⟨a, ha⟩ ↦ by
    have hloc : h (q (k * M₀)) (a, 0) ∈ localStableSet f ε (q (k * M₀)) := by
      have h1 : h (q (k * M₀)) (a, 0) ∈ h (q (k * M₀)) '' (Set.univ ×ˢ {0}) :=
        ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      rw [((hh (q (k * M₀))).1.2 0 0).1, (hh (q (k * M₀))).2.1] at h1; exact h1.1
    refine hδ_in_plaque ((k + 1) * M₀) ((f ^ (((k + 1) * M₀ : ℕ) : ℤ)) z.1) fun j ↦ ?_
    have hshift (w : E) : (f ^ (j : ℤ)) ((f ^ (((k + 1) * M₀ : ℕ) : ℤ)) w) =
        (f ^ ((M₀ + j : ℕ) : ℤ)) ((f ^ ((k * M₀ : ℕ) : ℤ)) w) := by
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add]
      exact congrArg (fun p : ℤ ↦ (f ^ p) w) (by push_cast; ring)
    dsimp only [q]
    rw [hshift x, hshift z.1, ha]
    have h1 := hcon_s _ _ hloc (M₀ + j)
    have h2 : dist (q (k * M₀)) (h (q (k * M₀)) (a, 0)) ≤ ε := by simpa using hloc 0
    have h3 : lam ^ (M₀ + j) ≤ lam ^ M₀ := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hlam.1.le _) (pow_le_one₀ hlam.1.le hlam.2.le)
    calc dist ((f ^ ((M₀ + j : ℕ) : ℤ)) (q (k * M₀)))
          ((f ^ ((M₀ + j : ℕ) : ℤ)) (h (q (k * M₀)) (a, 0)))
        ≤ lam ^ (M₀ + j) * dist (q (k * M₀)) (h (q (k * M₀)) (a, 0)) := h1
      _ ≤ lam ^ M₀ * ε := mul_le_mul h3 h2 dist_nonneg (pow_nonneg hlam.1.le _)
      _ ≤ δ := hM₀.2.le
  have hU_cov : (⋃ k, U k) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (mem_stableSet_iff.mp z.2) δ hδ_pos
    let k : ℕ := L + 1
    refine ⟨k, hδ_in_plaque (k * M₀) ((f ^ ((k * M₀ : ℕ) : ℤ)) z.1) fun j ↦ ?_⟩
    have hge : L ≤ k * M₀ + j := by
      have h1 : k * 1 ≤ k * M₀ := Nat.mul_le_mul_left k hM₀.1
      dsimp only [k] at h1 ⊢; omega
    have hj := hL (k * M₀ + j) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj
    have hsplit (w : E) : (f ^ (j : ℤ)) ((f ^ ((k * M₀ : ℕ) : ℤ)) w) =
        (f ^ ((k * M₀ + j : ℕ) : ℤ)) w := by
      rw [Nat.cast_add, add_comm, zpow_add, Homeomorph.mul_apply]
    dsimp only [q]; rw [hsplit x, hsplit z.1]; exact hj.le
  have hU_open_cell : ∀ k : ℕ, @IsOpen _ tS (U k) ∧
      Nonempty (@Homeomorph ↥(U k) (EuclideanSpace ℝ (Fin r))
        (@instTopologicalSpaceSubtype _ _ tS) _) := by
    intro k
    obtain ⟨ek, hek⟩ := hpow_homeo (k * M₀)
    let tSk := stableLeafTopology h hs_sub (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) (q (k * M₀))
    have hpl_open := hplaque_open (q (k * M₀)) (q (k * M₀)) (mem_stableSet_self f (q (k * M₀)))
    let ψ : EuclideanSpace ℝ (Fin r) → ↥(stableSet f (q (k * M₀))) :=
      fun a ↦ ⟨h (q (k * M₀)) (a, 0), hplaque_mem (q (k * M₀)) (q (k * M₀))
        (mem_stableSet_self f (q (k * M₀))) a⟩
    let φ : EuclideanSpace ℝ (Fin r) → ↥(stableSet f x) := fun a ↦ ek.symm (ψ a)
    have hφ_open : @Topology.IsOpenEmbedding (EuclideanSpace ℝ (Fin r))
        ↥(stableSet f x) _ tS φ :=
      (@Homeomorph.isOpenEmbedding _ _ tSk tS ek.symm).comp hpl_open
    have hφ_range : Set.range φ = U k := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        have h1 : (ek (ek.symm (ψ a))).1 = (f ^ ((k * M₀ : ℕ) : ℤ)) (ek.symm (ψ a)).1 :=
          hek (ek.symm (ψ a))
        rw [ek.apply_symm_apply] at h1
        exact h1.symm
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        apply ek.injective
        rw [ek.apply_symm_apply]
        exact Subtype.ext (ha.symm.trans (hek z).symm)
    refine ⟨hφ_range ▸ hφ_open.isOpen_range, ⟨{
      toFun := fun z ↦ (hφ_range.symm ▸ z.2 : z.1 ∈ Set.range φ).choose
      invFun := fun a ↦ ⟨φ a, hφ_range ▸ ⟨a, rfl⟩⟩
      left_inv := fun z ↦ Subtype.ext (hφ_range.symm ▸ z.2 : z.1 ∈ Set.range φ).choose_spec
      right_inv := fun a ↦ hφ_open.injective (hφ_range.symm ▸ (hφ_range ▸ ⟨a, rfl⟩) :
        φ a ∈ Set.range φ).choose_spec
      continuous_toFun := by
        rw [@continuous_def _ _ (@instTopologicalSpaceSubtype _ _ tS)]
        intro V hV
        have hpre : (fun z : ↥(U k) ↦
            (hφ_range.symm ▸ z.2 : z.1 ∈ Set.range φ).choose) ⁻¹' V =
            Subtype.val ⁻¹' (φ '' V) := by
          ext ⟨z, hz⟩
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro h; exact ⟨_, h, (hφ_range.symm ▸ hz : z ∈ Set.range φ).choose_spec⟩
          · rintro ⟨a, haV, rfl⟩
            have heq := hφ_open.injective (hφ_range.symm ▸ hz : φ a ∈ Set.range φ).choose_spec
            rwa [heq]
        rw [hpre]
        exact @isOpen_induced _ _ tS _ _ (hφ_open.isOpenMap V hV)
      continuous_invFun := @Continuous.subtype_mk _ _ tS _ _ φ hφ_open.continuous _ }⟩⟩
  have hhomeo : Nonempty (@Homeomorph ↥(stableSet f x) (EuclideanSpace ℝ (Fin r)) tS _) :=
    @TopologicalSpace.nonempty_homeomorph_euclideanSpace_of_monotone_isOpen_iUnion
      ↥(stableSet f x) tS r U hU_mono (fun k ↦ (hU_open_cell k).1) hU_cov
      (fun k ↦ (hU_open_cell k).2)
  exact ⟨hhomeo, hval_cont, fun q hq ↦ hplaque_open x q hq⟩

/-- Intrinsic leaf topology on `W^u(f, x)` defined as the pullback of `stableLeafTopology` along
`f.symm` and swapped product charts `h a ∘ Prod.swap`. -/
@[instance_reducible]
def unstableLeafTopology {E : Type*} [MetricSpace E] {r u : ℕ} {f : E ≃ₜ E} {ε : ℝ}
    (h : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → E)
    (hu_sub : ∀ a : E, localUnstableSet f ε a ⊆ unstableSet f a)
    (hh : ∀ a : E, IsLocalProductChart r u f ε (h a) ∧ h a (0, 0) = a)
    (x : E) : TopologicalSpace ↥(unstableSet f x) :=
  @TopologicalSpace.induced ↥(unstableSet f x) ↥(stableSet f.symm x)
    (fun z ↦ ⟨z.1, (unstableSet_eq_stableSet_symm f x) ▸ z.2⟩)
    (stableLeafTopology (fun a ↦ h a ∘ Prod.swap)
      (fun a ↦ by
        rw [← localUnstableSet_eq_localStableSet_symm, ← unstableSet_eq_stableSet_symm]
        exact hu_sub a)
      (fun a ↦ ⟨(hh a).1.symm, (hh a).2⟩) x)

/-- Symmetric dual of `exists_stableLeaf_homeomorph_euclideanSpace`: every global unstable leaf
`(W^u(f, x), τ_u)` is homeomorphic to `EuclideanSpace ℝ (Fin u)`, continuously injected into `E`,
with every vertical plaque `b ↦ h q (0, b)` an open embedding. -/
theorem exists_unstableLeaf_homeomorph_euclideanSpace {E : Type*} [MetricSpace E] {r u : ℕ}
    {f : E ≃ₜ E} {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (h : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart r u f ε (h a) ∧ h a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (h a) ∧ Set.range (h a) ⊆ Metric.ball a (ε / 4))
    (x : E) :
    let tU := unstableLeafTopology h (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u)
      (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x
    Nonempty (@Homeomorph ↥(unstableSet f x) (EuclideanSpace ℝ (Fin u)) tU _) ∧
      @Continuous ↥(unstableSet f x) E tU _ Subtype.val ∧
      ∀ (q : E) (hq : q ∈ unstableSet f x),
        @Topology.IsOpenEmbedding (EuclideanSpace ℝ (Fin u)) ↥(unstableSet f x) _ tU
          (fun b ↦ ⟨h q (0, b), mem_unstableSet_trans hq
            (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q (by
              have h1 : h q (0, b) ∈ h q '' ({0} ×ˢ Set.univ) :=
                ⟨(0, b), ⟨rfl, Set.mem_univ _⟩, rfl⟩
              rw [((hh q).1.2 0 0).2, (hh q).2.1] at h1; exact h1.1))⟩) := by
  intro tU
  have hcon_s' : ∀ a b : E, b ∈ localStableSet f.symm ε a →
      ∀ k : ℕ, dist ((f.symm ^ (k : ℤ)) a) ((f.symm ^ (k : ℤ)) b) ≤ lam ^ k * dist a b := by
    intro a b hab k
    rw [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply]
    exact hcon_u a b (by rwa [localUnstableSet_eq_localStableSet_symm]) k
  have hh' : ∀ a : E, IsLocalProductChart u r f.symm ε (h a ∘ Prod.swap) ∧
      (h a ∘ Prod.swap) (0, 0) = a ∧ Metric.ball a r₀ ⊆ Set.range (h a ∘ Prod.swap) ∧
      Set.range (h a ∘ Prod.swap) ⊆ Metric.ball a (ε / 4) := fun a ↦ by
    have hrg : Set.range (h a ∘ Prod.swap) = Set.range (h a) :=
      Prod.swap_bijective.surjective.range_comp (h a)
    exact ⟨(hh a).1.symm, (hh a).2.1, hrg.symm ▸ (hh a).2.2.1, hrg.symm ▸ (hh a).2.2.2⟩
  obtain ⟨⟨e⟩, hval_cont, hplaque_open⟩ :=
    exists_stableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_s' (fun a ↦ h a ∘ Prod.swap) hh' x
  let tS' := stableLeafTopology (fun a ↦ h a ∘ Prod.swap)
    (localStableSet_subset_stableSet_of_exp hlam hcon_s')
    (fun a ↦ ⟨(hh' a).1, (hh' a).2.1⟩) x
  let eqv : ↥(unstableSet f x) ≃ ↥(stableSet f.symm x) :=
    { toFun := fun z ↦ ⟨z.1, (unstableSet_eq_stableSet_symm f x) ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, (unstableSet_eq_stableSet_symm f x).symm ▸ z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let heqv_hom : @Homeomorph ↥(unstableSet f x) ↥(stableSet f.symm x) tU tS' :=
    { toEquiv := eqv
      continuous_toFun := @continuous_induced_dom _ _ eqv tS'
      continuous_invFun := by
        rw [@continuous_def _ _ tS' tU]
        rintro _ ⟨V, hV, rfl⟩
        have hpre : eqv.invFun ⁻¹' ((fun z : ↥(unstableSet f x) ↦
            (⟨z.1, (unstableSet_eq_stableSet_symm f x) ▸ z.2⟩ : ↥(stableSet f.symm x))) ⁻¹' V) =
            V := by ext z; rfl
        rwa [hpre] }
  refine ⟨⟨heqv_hom.trans e⟩,
    @Continuous.comp _ _ _ tU tS' _ _ _ hval_cont heqv_hom.continuous, fun q hq ↦ ?_⟩
  have hopen' := hplaque_open q ((unstableSet_eq_stableSet_symm f x) ▸ hq)
  exact (@Homeomorph.isOpenEmbedding _ _ tS' tU heqv_hom.symm).comp hopen'

/-- For a globally positively oriented `(1, u)` local product atlas `hpos`, every stable leaf
`(W^s(f, x), τ_s)` admits an **orientation-preserving** homeomorphism `e : (W^s(f, x), τ_s) ≃ₜ ℝ`
sending every horizontal plaque `t ↦ hpos q (realEquivEuclideanOne t, 0)` strictly increasingly
into `ℝ`. -/
theorem exists_positively_oriented_stableLeaf_homeomorph_real {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂, hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (x : E) :
    let tS := stableLeafTopology hpos (localStableSet_subset_stableSet_of_exp hlam hcon_s)
      (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x
    ∃ e : @Homeomorph ↥(stableSet f x) ℝ tS _,
      @Continuous ↥(stableSet f x) E tS _ Subtype.val ∧
      ∀ (q : E) (hq : q ∈ stableSet f x),
        StrictMono (fun t : ℝ ↦ e ⟨hpos q (realEquivEuclideanOne t, 0),
          mem_stableSet_trans hq (localStableSet_subset_stableSet_of_exp hlam hcon_s q (by
            have h1 : hpos q (realEquivEuclideanOne t, 0) ∈ hpos q '' (Set.univ ×ˢ {0}) :=
              ⟨(realEquivEuclideanOne t, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
            rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1))⟩) := by
  intro tS
  obtain ⟨⟨e₀⟩, hval_cont, hplaque_open⟩ :=
    exists_stableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_s hpos hh x
  let e₁ : @Homeomorph ↥(stableSet f x) ℝ tS _ := e₀.trans realEquivEuclideanOne.symm
  have hs_sub := localStableSet_subset_stableSet_of_exp hlam hcon_s
  have hpl_mem : ∀ (q : E) (_ : q ∈ stableSet f x) (t : ℝ),
      hpos q (realEquivEuclideanOne t, 0) ∈ stableSet f x := fun q hq t ↦
    mem_stableSet_trans hq (hs_sub q (by
      have h1 : hpos q (realEquivEuclideanOne t, 0) ∈ hpos q '' (Set.univ ×ˢ {0}) :=
        ⟨(realEquivEuclideanOne t, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1))
  let φ (q : ↥(stableSet f x)) : ℝ → ℝ :=
    fun t ↦ e₁ ⟨hpos q.1 (realEquivEuclideanOne t, 0), hpl_mem q.1 q.2 t⟩
  have hφ_dichot : ∀ q : ↥(stableSet f x), StrictMono (φ q) ∨ StrictAnti (φ q) := fun q ↦ by
    have hcont : Continuous (φ q) :=
      (@Continuous.comp _ _ _ _ tS _ _ _ e₁.continuous
        ((hplaque_open q.1 q.2).continuous.comp realEquivEuclideanOne.continuous))
    have hinj : Function.Injective (φ q) :=
      e₁.injective.comp ((hplaque_open q.1 q.2).injective.comp realEquivEuclideanOne.injective)
    exact strictMono_or_strictAnti_of_continuous_injective hcont hinj
  let S : Set ↥(stableSet f x) := {q | StrictMono (φ q)}
  have hS_loc : ∀ q : ↥(stableSet f x), ∃ δ > 0, ∀ a : EuclideanSpace ℝ (Fin 1), ‖a‖ < δ →
      ∀ hm : hpos q.1 (a, 0) ∈ stableSet f x,
        (StrictMono (φ ⟨hpos q.1 (a, 0), hm⟩) ↔ StrictMono (φ q)) := fun q ↦ by
    refine ⟨1, zero_lt_one, fun a _ hm ↦ ?_⟩
    let p : ↥(stableSet f x) := ⟨hpos q.1 (a, 0), hm⟩
    have hpre : IsOpen ((fun t : ℝ ↦ hpos p.1 (realEquivEuclideanOne t, 0)) ⁻¹'
        Set.range (hpos q.1)) :=
      (hh q.1).1.1.isOpen_range.preimage
        ((hh p.1).1.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const))
    have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ hpos p.1 (realEquivEuclideanOne t, 0)) ⁻¹'
        Set.range (hpos q.1) := by
      change hpos p.1 (realEquivEuclideanOne 0, 0) ∈ Set.range (hpos q.1)
      have h0eq : realEquivEuclideanOne 0 = 0 := by ext i; simp
      rw [h0eq, (hh p.1).2.1]; exact ⟨(a, 0), rfl⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hpre 0 h0_mem
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) (ρ / 2),
        hpos p.1 (realEquivEuclideanOne t, 0) ∈ Set.range (hpos q.1) := fun t ht ↦
      hρ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    have hlt_coord := hinc p.1 q.1 (hh p.1).1 (hh q.1).1 0 (half_pos hρ_pos) hin
    have hpl_eq : ∀ t ∈ Set.Icc (0 : ℝ) (ρ / 2),
        hpos p.1 (realEquivEuclideanOne t, 0) =
          hpos q.1 (realEquivEuclideanOne
            (chartCoordS (hpos q.1) (hh q.1).1.1 (hpos p.1 (realEquivEuclideanOne t, 0))), 0) := by
      intro t ht
      have hloc_p : hpos p.1 (realEquivEuclideanOne t, 0) ∈ localStableSet f ε p.1 := by
        have h1 : hpos p.1 (realEquivEuclideanOne t, 0) ∈ hpos p.1 '' (Set.univ ×ˢ {0}) :=
          ⟨(realEquivEuclideanOne t, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [((hh p.1).1.2 0 0).1, (hh p.1).2.1] at h1; exact h1.1
      have hmem : hpos p.1 (realEquivEuclideanOne t, 0) ∈
          localStableSet f ε (hpos q.1 (a, 0)) ∩ Set.range (hpos q.1) := ⟨hloc_p, hin t ht⟩
      rw [← ((hh q.1).1.2 a 0).1] at hmem
      obtain ⟨⟨a', b'⟩, ⟨-, hb'⟩, heq⟩ := hmem
      simp only [Set.mem_singleton_iff] at hb'; subst hb'
      rw [← heq, chartCoordS_apply]
      congr 1; apply Prod.ext
      · ext i; simp [Fin.eq_zero i]
      · rfl
    have hφp_eq : ∀ t ∈ Set.Icc (0 : ℝ) (ρ / 2),
        φ p t = φ q (chartCoordS (hpos q.1) (hh q.1).1.1 (hpos p.1 (realEquivEuclideanOne t, 0))) :=
      fun t ht ↦ congrArg e₁ (Subtype.ext (hpl_eq t ht))
    have h0_in : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (ρ / 2) := ⟨le_rfl, (half_pos hρ_pos).le⟩
    have h2_in : ρ / 2 ∈ Set.Icc (0 : ℝ) (ρ / 2) := ⟨(half_pos hρ_pos).le, le_rfl⟩
    rcases hφ_dichot p with hp_m | hp_a <;> rcases hφ_dichot q with hq_m | hq_a
    · exact iff_of_true hp_m hq_m
    · exfalso
      have h1 : φ p 0 < φ p (ρ / 2) := hp_m (half_pos hρ_pos)
      rw [hφp_eq 0 h0_in, hφp_eq (ρ / 2) h2_in] at h1
      exact not_lt_of_gt (hq_a hlt_coord) h1
    · exfalso
      have h1 : φ p (ρ / 2) < φ p 0 := hp_a (half_pos hρ_pos)
      rw [hφp_eq 0 h0_in, hφp_eq (ρ / 2) h2_in] at h1
      exact not_lt_of_gt (hq_m hlt_coord) h1
    · exact iff_of_false (fun hm' ↦ not_lt_of_gt (hp_a (half_pos hρ_pos)) (hm' (half_pos hρ_pos)))
        (fun hm' ↦ not_lt_of_gt (hq_a hlt_coord) (hm' hlt_coord))
  have hS_open : @IsOpen _ tS S := fun q hq ↦ by
    obtain ⟨δ, hδ, hloc⟩ := hS_loc q
    refine ⟨δ, hδ, fun a ha ↦ ?_⟩
    have hm : hpos q.1 (a, 0) ∈ stableSet f x := by
      have ha_eq : a = realEquivEuclideanOne (a 0) := by ext i; simp [Fin.eq_zero i]
      rw [ha_eq]; exact hpl_mem q.1 q.2 (a 0)
    exact ⟨hm, (hloc a ha hm).mpr hq⟩
  have hSc_open : @IsOpen _ tS Sᶜ := fun q hq ↦ by
    obtain ⟨δ, hδ, hloc⟩ := hS_loc q
    refine ⟨δ, hδ, fun a ha ↦ ?_⟩
    have hm : hpos q.1 (a, 0) ∈ stableSet f x := by
      have ha_eq : a = realEquivEuclideanOne (a 0) := by ext i; simp [Fin.eq_zero i]
      rw [ha_eq]; exact hpl_mem q.1 q.2 (a 0)
    exact ⟨hm, fun hp ↦ hq ((hloc a ha hm).mp hp)⟩
  let T : Set ℝ := e₁.symm ⁻¹' S
  have hT_open : IsOpen T := hS_open.preimage e₁.symm.continuous
  have hTc_open : IsOpen Tᶜ := hSc_open.preimage e₁.symm.continuous
  have hT_clopen : IsClopen T := ⟨isOpen_compl_iff.mp hTc_open, hT_open⟩
  rcases isClopen_iff.mp hT_clopen with hT_empty | hT_univ
  · refine ⟨e₁.trans (Homeomorph.neg ℝ), hval_cont, fun q hq t₁ t₂ hlt ↦ ?_⟩
    have hnot : ¬ StrictMono (φ ⟨q, hq⟩) := fun hm ↦ by
      have : e₁ ⟨q, hq⟩ ∈ T := by simp only [T, Set.mem_preimage, e₁.symm_apply_apply]; exact hm
      rw [hT_empty] at this; exact this
    exact neg_lt_neg ((hφ_dichot ⟨q, hq⟩).resolve_left hnot hlt)
  · refine ⟨e₁, hval_cont, fun q hq ↦ ?_⟩
    have : e₁ ⟨q, hq⟩ ∈ T := hT_univ.symm ▸ Set.mem_univ _
    simp only [T, Set.mem_preimage, e₁.symm_apply_apply] at this; exact this

end EuclideanLeafImmersions

end Dynamics
