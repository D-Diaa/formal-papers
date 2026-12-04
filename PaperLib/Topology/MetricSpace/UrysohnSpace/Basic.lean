module

public import PaperLib.Topology.MetricSpace.UrysohnSpace.Katetov
public import Mathlib.Topology.MetricSpace.Completion

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Universal Urysohn Metric Space and Katětov's Extension Theorem

This module constructs the complete separable universal Urysohn metric space `Metric.UrysohnSpace`
as the metric completion `UniformSpace.Completion Metric.UrysohnSpaceQ` of Katětov's countable
rational Urysohn space, and establishes its fundamental extension and universality properties:

1. **Real Katětov functions (`Metric.IsKatetov`)**:
   one-point metric extensions `f : A → ℝ` on a pseudometric space `(A, d)` satisfying
   `|f x - f y| ≤ dist x y` and `dist x y ≤ f x + f y` for all `x, y : A`.
2. **Complete separable Urysohn space (`Metric.UrysohnSpace`)**:
   defined as `UniformSpace.Completion Metric.UrysohnSpaceQ` with `MetricSpace`, `CompleteSpace`,
   `SeparableSpace`, `Nonempty`, and `Infinite` instances, together with the dense isometric
   embedding `Metric.urysohnSpaceQToUrysohn : UrysohnSpaceQ → UrysohnSpace`.
3. **Real one-point Katětov extension (`Metric.exists_katetov_extension_urysohnSpace`)**:
   every function `g : UrysohnSpace → ℝ` satisfying the Katětov inequalities on a finite subset
   `S : Finset UrysohnSpace` is realized as exact distances `dist u s = g s` (`s ∈ S`) by a
   point `u : UrysohnSpace`, proved by iterated rational Katětov approximation in `UrysohnSpaceQ`
   and completeness of `UrysohnSpace`.
4. **Isometric universality for all separable metric spaces**:
   every separable metric space `X : Type u` embeds isometrically into `UrysohnSpace`
   (`Metric.exists_isometry_urysohnSpace`), and any prescribed basepoint `b : X` may be sent to any
   prescribed point `u₀ : UrysohnSpace` (`Metric.exists_isometry_urysohnSpace_pointed`).
5. **Non-vacuity and sharpness witnesses**:
   realization of every nonnegative real distance in `UrysohnSpace`, triangle-violation
   obstructions, and positive/negative `Metric.IsKatetov` witnesses on `ℝ`.

## Main declarations

- `Metric.IsKatetov`, `Metric.isKatetov_def`, `Metric.isKatetov_iff`, `Metric.IsKatetov.nonneg`,
  `Metric.IsKatetov.abs_sub_le`, `Metric.IsKatetov.dist_le_add`, `Metric.IsKatetov.le_add_dist`.
- `Metric.UrysohnSpace`, `Metric.urysohnSpaceQToUrysohn`, `Metric.isometry_urysohnSpaceQToUrysohn`,
  `Metric.dist_urysohnSpaceQToUrysohn`, `Metric.denseRange_urysohnSpaceQToUrysohn`,
  `Metric.instSeparableSpaceUrysohnSpace`, `Metric.instNonemptyUrysohnSpace`,
  `Metric.instInfiniteUrysohnSpace`.
- `Metric.exists_katetov_extension_urysohnSpace`.
- `Metric.exists_isometry_urysohnSpace_pointed`, `Metric.exists_isometry_urysohnSpace`.
- `Metric.exists_two_points_dist_urysohnSpace`,
  `Metric.not_exists_katetov_extension_of_triangle_gt`,
  `Metric.exists_triangle_obstruction_urysohnSpace`, `Metric.katetov_witnesses_on_real`.
-/

public section

universe u

namespace Metric

/-! ### Real-Valued Katětov Functions -/

section RealKatetov

variable {A : Type u} [PseudoMetricSpace A]

/-- A real-valued function `f : A → ℝ` on a pseudometric space `A` is a *Katětov function* if it
satisfies `|f x - f y| ≤ dist x y` and `dist x y ≤ f x + f y` for all `x, y : A`. -/
@[expose]
def IsKatetov (f : A → ℝ) : Prop :=
  (∀ x y : A, |f x - f y| ≤ dist x y) ∧ (∀ x y : A, dist x y ≤ f x + f y)

/-- Equational unfolding of `Metric.IsKatetov`. -/
theorem isKatetov_def (f : A → ℝ) :
    IsKatetov f ↔ (∀ x y : A, |f x - f y| ≤ dist x y) ∧ (∀ x y : A, dist x y ≤ f x + f y) :=
  Iff.rfl

/-- Characterization of `Metric.IsKatetov`. -/
@[simp, grind =]
theorem isKatetov_iff {f : A → ℝ} :
    IsKatetov f ↔ (∀ x y : A, |f x - f y| ≤ dist x y) ∧ (∀ x y : A, dist x y ≤ f x + f y) :=
  Iff.rfl

namespace IsKatetov

variable {f : A → ℝ}

/-- Every Katětov function takes nonnegative values. -/
theorem nonneg (hf : IsKatetov f) (x : A) : 0 ≤ f x := by
  have h := hf.2 x x
  rw [dist_self] at h
  linarith

/-- Non-expansiveness bound `|f x - f y| ≤ dist x y` for a Katětov function. -/
theorem abs_sub_le (hf : IsKatetov f) (x y : A) : |f x - f y| ≤ dist x y :=
  hf.1 x y

/-- Triangle lower bound `dist x y ≤ f x + f y` for a Katětov function. -/
theorem dist_le_add (hf : IsKatetov f) (x y : A) : dist x y ≤ f x + f y :=
  hf.2 x y

/-- Upper difference bound `f x ≤ f y + dist x y` for a Katětov function. -/
theorem le_add_dist (hf : IsKatetov f) (x y : A) : f x ≤ f y + dist x y := by
  linarith [(abs_sub_le_iff.mp (hf.1 x y)).1]

end IsKatetov

end RealKatetov

/-! ### The Complete Separable Urysohn Space -/

section UrysohnDefinition

/-- The universal *Urysohn metric space*, constructed as the metric completion
`UniformSpace.Completion Metric.UrysohnSpaceQ` of Katětov's countable rational Urysohn space. -/
@[expose]
def UrysohnSpace : Type :=
  UniformSpace.Completion UrysohnSpaceQ

/-- Canonical metric space instance on `UrysohnSpace`. -/
noncomputable instance instMetricSpaceUrysohnSpace : MetricSpace UrysohnSpace :=
  UniformSpace.Completion.instMetricSpace

/-- `UrysohnSpace` is a complete metric space. -/
instance instCompleteSpaceUrysohnSpace : CompleteSpace UrysohnSpace :=
  UniformSpace.Completion.completeSpace UrysohnSpaceQ

/-- Canonical inclusion of the countable rational Urysohn space `UrysohnSpaceQ` into its
completion `UrysohnSpace`. -/
noncomputable def urysohnSpaceQToUrysohn : UrysohnSpaceQ → UrysohnSpace :=
  ((↑) : UrysohnSpaceQ → UniformSpace.Completion UrysohnSpaceQ)

/-- `urysohnSpaceQToUrysohn` is an isometry. -/
theorem isometry_urysohnSpaceQToUrysohn : Isometry urysohnSpaceQToUrysohn :=
  Isometry.of_dist_eq UniformSpace.Completion.dist_eq

/-- Distance between images of `urysohnSpaceQToUrysohn` equals distance in `UrysohnSpaceQ`. -/
@[simp]
theorem dist_urysohnSpaceQToUrysohn (x y : UrysohnSpaceQ) :
    dist (urysohnSpaceQToUrysohn x) (urysohnSpaceQToUrysohn y) = dist x y :=
  isometry_urysohnSpaceQToUrysohn.dist_eq x y

/-- `urysohnSpaceQToUrysohn` has dense range in `UrysohnSpace`. -/
theorem denseRange_urysohnSpaceQToUrysohn : DenseRange urysohnSpaceQToUrysohn :=
  UniformSpace.Completion.denseRange_coe

/-- `UrysohnSpace` is a separable topological space. -/
instance instSeparableSpaceUrysohnSpace : TopologicalSpace.SeparableSpace UrysohnSpace :=
  denseRange_urysohnSpaceQToUrysohn.separableSpace isometry_urysohnSpaceQToUrysohn.continuous

/-- `UrysohnSpace` is nonempty. -/
instance instNonemptyUrysohnSpace : Nonempty UrysohnSpace :=
  ⟨urysohnSpaceQToUrysohn (Classical.arbitrary UrysohnSpaceQ)⟩

/-- `UrysohnSpace` is infinite. -/
instance instInfiniteUrysohnSpace : Infinite UrysohnSpace :=
  Infinite.of_injective urysohnSpaceQToUrysohn isometry_urysohnSpaceQToUrysohn.injective

end UrysohnDefinition

/-! ### Real One-Point Katětov Extension Property -/

section KatetovExtension

private lemma exists_rat_approx_on_finset (T : Finset UrysohnSpaceQ) (ψ : UrysohnSpaceQ → ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hψ_lip : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → |ψ x - ψ y| < dist x y)
    (hψ_tri : ∀ x ∈ T, ∀ y ∈ T, dist x y < ψ x + ψ y) :
    ∃ r : UrysohnSpaceQ → ℚ,
      (∀ x ∈ T, |(r x : ℝ) - ψ x| ≤ δ₀) ∧
      ∀ x ∈ T, ∀ y ∈ T,
        |r x - r y| ≤ ratMetricSpaceUrysohnSpaceQ.dist x y ∧
          ratMetricSpaceUrysohnSpaceQ.dist x y ≤ r x + r y := by
  classical
  by_cases hT : T.Nonempty
  · let P : Finset (UrysohnSpaceQ × UrysohnSpaceQ) := T ×ˢ T
    have hP : P.Nonempty := hT.product hT
    let slack : UrysohnSpaceQ × UrysohnSpaceQ → ℝ := fun p ↦
      if p.1 = p.2 then (ψ p.1 + ψ p.2 - dist p.1 p.2) / 2
      else min ((dist p.1 p.2 - |ψ p.1 - ψ p.2|) / 2) ((ψ p.1 + ψ p.2 - dist p.1 p.2) / 2)
    have hslack_pos : ∀ p ∈ P, 0 < slack p := by
      intro p hp
      obtain ⟨hxT, hyT⟩ := Finset.mem_product.mp hp
      dsimp only [slack]
      split_ifs with heq
      · have h1 := hψ_tri p.1 hxT p.2 hyT
        linarith only [h1]
      · exact lt_min (by have h1 := hψ_lip p.1 hxT p.2 hyT heq; linarith only [h1])
          (by have h1 := hψ_tri p.1 hxT p.2 hyT; linarith only [h1])
    let η : ℝ := min δ₀ (P.inf' hP slack)
    have hη_pos : 0 < η := lt_min hδ₀ ((Finset.lt_inf'_iff hP).mpr hslack_pos)
    have hη_le_δ : η ≤ δ₀ := min_le_left _ _
    have hη_le : ∀ p ∈ P, η ≤ slack p :=
      fun p hp ↦ le_trans (min_le_right _ _) (Finset.inf'_le slack hp)
    have hex_rat : ∀ x : UrysohnSpaceQ,
        ∃ q : ℚ, ψ x - η / 3 < (q : ℝ) ∧ (q : ℝ) < ψ x + η / 3 :=
      fun x ↦ exists_rat_btwn (by linarith only [hη_pos])
    choose r hr_lo hr_hi using hex_rat
    refine ⟨r, fun x _ ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [abs_le]
      have hlx := hr_lo x; have hux := hr_hi x
      constructor <;> linarith only [hlx, hux, hη_pos, hη_le_δ]
    · have hp : (x, y) ∈ P := Finset.mem_product.mpr ⟨hx, hy⟩
      have hsl := hη_le (x, y) hp
      by_cases hxy : x = y
      · subst hxy
        rw [sub_self, abs_zero, ratMetricSpaceUrysohnSpaceQ.dist_self]
        have hlx := hr_lo x
        have hsl' : η ≤ (ψ x + ψ x - (0 : ℚ)) / 2 := by
          simpa [slack, ratMetricSpaceUrysohnSpaceQ.dist_self] using hsl
        have hnonneg : (0 : ℝ) ≤ (r x : ℝ) + (r x : ℝ) := by linarith only [hlx, hsl', hη_pos]
        exact ⟨le_rfl, by exact_mod_cast hnonneg⟩
      · have hsl1 : η ≤ ((ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ) - |ψ x - ψ y|) / 2 := by
          have h' : η ≤ min (((ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ) - |ψ x - ψ y|) / 2)
              ((ψ x + ψ y - (ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ)) / 2) := by
            simpa [slack, hxy] using hsl
          exact le_trans h' (min_le_left _ _)
        have hsl2 : η ≤ (ψ x + ψ y - (ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ)) / 2 := by
          have h' : η ≤ min (((ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ) - |ψ x - ψ y|) / 2)
              ((ψ x + ψ y - (ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ)) / 2) := by
            simpa [slack, hxy] using hsl
          exact le_trans h' (min_le_right _ _)
        have h1 : |(r x : ℝ) - (r y : ℝ)| ≤ (ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ) := by
          rw [abs_sub_le_iff]
          have hax := (abs_sub_le_iff.mp (le_rfl : |ψ x - ψ y| ≤ |ψ x - ψ y|)).1
          have hay := (abs_sub_le_iff.mp (le_rfl : |ψ x - ψ y| ≤ |ψ x - ψ y|)).2
          have hlx := hr_lo x; have hux := hr_hi x
          have hly := hr_lo y; have huy := hr_hi y
          constructor <;> linarith only [hax, hay, hlx, hux, hly, huy, hsl1, hη_pos]
        have h2 : (ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ) ≤ (r x : ℝ) + (r y : ℝ) := by
          have hlx := hr_lo x; have hly := hr_lo y
          linarith only [hlx, hly, hsl2, hη_pos]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    exact ⟨fun _ ↦ 0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim,
      fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

private lemma exists_rat_katetov_approx_step (S' : Finset UrysohnSpace) (g' : UrysohnSpace → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hg' : ∀ x ∈ S', ∀ y ∈ S', |g' x - g' y| ≤ dist x y ∧ dist x y + ε ≤ g' x + g' y)
    (q : UrysohnSpace → UrysohnSpaceQ)
    (hq : ∀ x ∈ S', dist (urysohnSpaceQToUrysohn (q x)) x < ε / 16) :
    ∃ u : UrysohnSpaceQ, ∀ x ∈ S', |dist (urysohnSpaceQToUrysohn u) x - g' x| ≤ ε / 2 := by
  classical
  by_cases hS' : S'.Nonempty
  · let T : Finset UrysohnSpaceQ := S'.image q
    have hT : T.Nonempty := hS'.image q
    have hex_pre : ∀ t ∈ T, ∃ x ∈ S', q x = t := fun t ht ↦ Finset.mem_image.mp ht
    choose pick hpick_mem hpick_eq using hex_pre
    let φ : UrysohnSpaceQ → ℝ := fun z ↦
      T.inf' hT (fun t ↦ if ht : t ∈ T then g' (pick t ht) + dist z t else 0)
    have hφ_def : ∀ z : UrysohnSpaceQ,
        φ z = T.inf' hT (fun t ↦ if ht : t ∈ T then g' (pick t ht) + dist z t else 0) :=
      fun _ ↦ rfl
    have hφ_le : ∀ (z t : UrysohnSpaceQ) (ht : t ∈ T), φ z ≤ g' (pick t ht) + dist z t := by
      intro z t ht
      have h1 : φ z ≤ (if ht' : t ∈ T then g' (pick t ht') + dist z t else 0) :=
        Finset.inf'_le _ ht
      split_ifs at h1
      exact h1
    have hφ_exists_eq : ∀ z : UrysohnSpaceQ,
        ∃ t : UrysohnSpaceQ, ∃ ht : t ∈ T, φ z = g' (pick t ht) + dist z t := by
      intro z
      obtain ⟨t, ht, hEq⟩ := Finset.exists_mem_eq_inf' hT
        (fun t ↦ if ht : t ∈ T then g' (pick t ht) + dist z t else 0)
      rw [← hφ_def z] at hEq
      split_ifs at hEq
      exact ⟨t, ht, hEq⟩
    have hφ_le_self : ∀ x ∈ S', φ (q x) ≤ g' x + ε / 8 := by
      intro x hx
      have ht : q x ∈ T := Finset.mem_image_of_mem q hx
      have hle : φ (q x) ≤ g' (pick (q x) ht) + dist (q x) (q x) := hφ_le (q x) (q x) ht
      have hpeq : q (pick (q x) ht) = q x := hpick_eq (q x) ht
      have hpmem : pick (q x) ht ∈ S' := hpick_mem (q x) ht
      have hdist_qx : dist (urysohnSpaceQToUrysohn (q x)) x < ε / 16 := hq x hx
      have hdist_qp : dist (urysohnSpaceQToUrysohn (q (pick (q x) ht))) (pick (q x) ht) < ε / 16 :=
        hq _ hpmem
      rw [hpeq] at hdist_qp
      have hdist_xp : dist x (pick (q x) ht) ≤
          dist x (urysohnSpaceQToUrysohn (q x)) +
            dist (urysohnSpaceQToUrysohn (q x)) (pick (q x) ht) :=
        dist_triangle _ _ _
      rw [dist_comm x (urysohnSpaceQToUrysohn (q x))] at hdist_xp
      have hlip := (abs_sub_le_iff.mp (hg' (pick (q x) ht) hpmem x hx).1).1
      rw [dist_comm (pick (q x) ht) x] at hlip
      have hdt : dist (q x) (q x) = 0 := dist_self (q x)
      linarith only [hle, hdt, hlip, hdist_xp, hdist_qx, hdist_qp]
    have hφ_ge_self : ∀ x ∈ S', g' x - ε / 8 ≤ φ (q x) := by
      intro x hx
      refine Finset.le_inf' hT _ fun s hs ↦ ?_
      split_ifs
      have hsmem : pick s hs ∈ S' := hpick_mem s hs
      have hseq : q (pick s hs) = s := hpick_eq s hs
      have hqx : dist (urysohnSpaceQToUrysohn (q x)) x < ε / 16 := hq x hx
      have hqs : dist (urysohnSpaceQToUrysohn s) (pick s hs) < ε / 16 := by
        simpa [hseq] using hq _ hsmem
      have htri : dist x (pick s hs) ≤
          dist x (urysohnSpaceQToUrysohn (q x)) +
            dist (urysohnSpaceQToUrysohn (q x)) (urysohnSpaceQToUrysohn s) +
            dist (urysohnSpaceQToUrysohn s) (pick s hs) :=
        dist_triangle4 _ _ _ _
      rw [dist_comm x (urysohnSpaceQToUrysohn (q x)), dist_urysohnSpaceQToUrysohn] at htri
      have hlip := (abs_sub_le_iff.mp (hg' x hx (pick s hs) hsmem).1).1
      linarith only [hqx, hqs, htri, hlip]
    have hφ_lip : ∀ x y : UrysohnSpaceQ, |φ x - φ y| ≤ dist x y := by
      intro x y
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · obtain ⟨s, hs, hy⟩ := hφ_exists_eq y
        have hle := hφ_le x s hs
        have htri := dist_triangle x y s
        linarith only [hy, hle, htri]
      · obtain ⟨s, hs, hx⟩ := hφ_exists_eq x
        have hle := hφ_le y s hs
        have htri := dist_triangle y x s
        rw [dist_comm y x] at htri
        linarith only [hx, hle, htri]
    have hφ_tri : ∀ x y : UrysohnSpaceQ, dist x y + 7 * ε / 8 ≤ φ x + φ y := by
      intro x y
      obtain ⟨s₁, hs₁T, hs₁⟩ := hφ_exists_eq x
      obtain ⟨s₂, hs₂T, hs₂⟩ := hφ_exists_eq y
      have hm1 : pick s₁ hs₁T ∈ S' := hpick_mem s₁ hs₁T
      have hm2 : pick s₂ hs₂T ∈ S' := hpick_mem s₂ hs₂T
      have hq1 : dist (urysohnSpaceQToUrysohn s₁) (pick s₁ hs₁T) < ε / 16 := by
        simpa [hpick_eq s₁ hs₁T] using hq _ hm1
      have hq2 : dist (urysohnSpaceQToUrysohn s₂) (pick s₂ hs₂T) < ε / 16 := by
        simpa [hpick_eq s₂ hs₂T] using hq _ hm2
      have htri_q : dist s₁ s₂ ≤
          dist (urysohnSpaceQToUrysohn s₁) (pick s₁ hs₁T) +
            dist (pick s₁ hs₁T) (pick s₂ hs₂T) +
            dist (pick s₂ hs₂T) (urysohnSpaceQToUrysohn s₂) := by
        rw [← dist_urysohnSpaceQToUrysohn]
        exact dist_triangle4 _ _ _ _
      rw [dist_comm (pick s₂ hs₂T) (urysohnSpaceQToUrysohn s₂)] at htri_q
      have htri_xy : dist x y ≤ dist x s₁ + dist s₁ s₂ + dist s₂ y :=
        dist_triangle4 x s₁ s₂ y
      rw [dist_comm s₂ y] at htri_xy
      have hg12 := (hg' (pick s₁ hs₁T) hm1 (pick s₂ hs₂T) hm2).2
      linarith only [hs₁, hs₂, hq1, hq2, htri_q, htri_xy, hg12]
    let M : ℝ := T.sup' hT (fun t ↦ |φ t|) + 1
    have hM_pos : 0 < M := by
      have ⟨t₀, ht₀⟩ := hT
      have h0 : 0 ≤ T.sup' hT (fun t ↦ |φ t|) :=
        le_trans (abs_nonneg (φ t₀)) (Finset.le_sup' (fun t ↦ |φ t|) ht₀)
      change 0 < T.sup' hT (fun t ↦ |φ t|) + 1
      linarith only [h0]
    let θ : ℝ := min (1 / 4) (ε / (32 * M))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt_half : θ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hθ_bound : ∀ t ∈ T, θ * |φ t| ≤ ε / 32 := by
      intro t ht
      have hleM : |φ t| ≤ M := by
        have h1 : |φ t| ≤ T.sup' hT (fun s ↦ |φ s|) := Finset.le_sup' (fun s ↦ |φ s|) ht
        change |φ t| ≤ T.sup' hT (fun s ↦ |φ s|) + 1
        linarith only [h1]
      calc θ * |φ t| ≤ (ε / (32 * M)) * M :=
            mul_le_mul (min_le_right _ _) hleM (abs_nonneg _) (by positivity)
        _ = ε / 32 := by field_simp
    let ψ : UrysohnSpaceQ → ℝ := fun z ↦ (1 - θ) * φ z + ε / 8
    obtain ⟨r, hr_approx, hr_kat⟩ := exists_rat_approx_on_finset T ψ (by positivity : 0 < ε / 32)
      (fun x hx y hy hxy ↦ by
        have hpos : 0 < dist x y := dist_pos.mpr hxy
        have h1 : |ψ x - ψ y| = (1 - θ) * |φ x - φ y| := by
          have heq : ψ x - ψ y = (1 - θ) * (φ x - φ y) := by dsimp only [ψ]; ring
          rw [heq, abs_mul, abs_of_pos (by linarith only [hθ_lt_half])]
        have h2 : (1 - θ) * |φ x - φ y| ≤ (1 - θ) * dist x y :=
          mul_le_mul_of_nonneg_left (hφ_lip x y) (by linarith only [hθ_lt_half])
        nlinarith only [hpos, h1, h2, hθ_pos])
      (fun x hx y hy ↦ by
        have hx' := hθ_bound x hx
        have hy' := hθ_bound y hy
        have h1a : θ * φ x ≤ ε / 32 :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self (φ x)) hθ_pos.le) hx'
        have h2a : θ * φ y ≤ ε / 32 :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self (φ y)) hθ_pos.le) hy'
        have htri := hφ_tri x y
        have hsub1 : (1 - θ) * φ x = φ x - θ * φ x := by ring
        have hsub2 : (1 - θ) * φ y = φ y - θ * φ y := by ring
        dsimp only [ψ]
        rw [hsub1, hsub2]
        generalize θ * φ x = ax at h1a ⊢
        generalize θ * φ y = ay at h2a ⊢
        linarith only [h1a, h2a, htri, hε])
    obtain ⟨u, hu⟩ := exists_rat_katetov_extension_urysohnSpaceQ_rat T r hr_kat
    refine ⟨u, fun x hx ↦ ?_⟩
    have hqxT : q x ∈ T := Finset.mem_image_of_mem q hx
    have huq : dist u (q x) = (r (q x) : ℝ) := by
      rw [dist_urysohnSpaceQ_eq, hu (q x) hqxT]
    have h1 : |(r (q x) : ℝ) - ψ (q x)| ≤ ε / 32 := hr_approx (q x) hqxT
    have h2 : |ψ (q x) - φ (q x)| ≤ 5 * ε / 32 := by
      have heq : ψ (q x) - φ (q x) = ε / 8 - θ * φ (q x) := by dsimp only [ψ]; ring
      rw [heq]
      calc |ε / 8 - θ * φ (q x)| ≤ |ε / 8| + |θ * φ (q x)| := abs_sub _ _
        _ = ε / 8 + θ * |φ (q x)| := by
            rw [abs_of_pos (by positivity), abs_mul, abs_of_pos hθ_pos]
        _ ≤ ε / 8 + ε / 32 := add_le_add_right (hθ_bound (q x) hqxT) _
        _ = 5 * ε / 32 := by ring
    have h3 : |φ (q x) - g' x| ≤ ε / 8 := abs_le.mpr
      ⟨by have h := hφ_ge_self x hx; linarith only [h],
       by have h := hφ_le_self x hx; linarith only [h]⟩
    have h4 : |dist (urysohnSpaceQToUrysohn u) x - dist (urysohnSpaceQToUrysohn u)
        (urysohnSpaceQToUrysohn (q x))| ≤ ε / 16 := by
      rw [dist_comm (urysohnSpaceQToUrysohn u) x,
        dist_comm (urysohnSpaceQToUrysohn u) (urysohnSpaceQToUrysohn (q x)), abs_sub_comm]
      exact (abs_dist_sub_le (urysohnSpaceQToUrysohn (q x)) x (urysohnSpaceQToUrysohn u)).trans
        (hq x hx).le
    rw [dist_urysohnSpaceQToUrysohn, huq] at h4
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hε]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS'
    subst hS'
    exact ⟨Classical.arbitrary UrysohnSpaceQ, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

private lemma exists_rat_approx_extension_base (S : Finset UrysohnSpace) (g : UrysohnSpace → ℝ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y ∧ dist x y ≤ g x + g y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : UrysohnSpaceQ, ∀ s ∈ S, |dist (urysohnSpaceQToUrysohn u) s - g s| ≤ ε := by
  classical
  have hex_q : ∀ x : UrysohnSpace, ∃ q : UrysohnSpaceQ,
      dist (urysohnSpaceQToUrysohn q) x < ε / 16 := by
    intro x
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_urysohnSpaceQToUrysohn x (ε / 16)
      (by positivity)
    rw [dist_comm] at hq
    exact ⟨q, hq⟩
  choose q hq using hex_q
  obtain ⟨u, hu⟩ := exists_rat_katetov_approx_step S (fun s ↦ g s + ε / 2) hε
    (fun x hx y hy ↦ by
      obtain ⟨h1, h2⟩ := hg x hx y hy
      refine ⟨?_, by linarith only [h2, hε]⟩
      simpa using h1)
    q (fun x _ ↦ hq x)
  refine ⟨u, fun s hs ↦ ?_⟩
  have h := hu s hs
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

private lemma exists_rat_approx_extension_next (S : Finset UrysohnSpace) (g : UrysohnSpace → ℝ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y ∧ dist x y ≤ g x + g y)
    (u₀ : UrysohnSpaceQ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hu₀ : ∀ s ∈ S, |dist (urysohnSpaceQToUrysohn u₀) s - g s| ≤ δ) :
    ∃ u : UrysohnSpaceQ,
      (∀ s ∈ S, |dist (urysohnSpaceQToUrysohn u) s - g s| ≤ ε) ∧
      dist u u₀ ≤ δ + ε := by
  classical
  let w₀ : UrysohnSpace := urysohnSpaceQToUrysohn u₀
  have hex_q : ∀ x : UrysohnSpace, ∃ q : UrysohnSpaceQ,
      dist (urysohnSpaceQToUrysohn q) x < ε / 16 := by
    intro x
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_urysohnSpaceQToUrysohn x (ε / 16)
      (by positivity)
    rw [dist_comm] at hq
    exact ⟨q, hq⟩
  choose q₀ hq₀ using hex_q
  by_cases hw : w₀ ∈ S
  · obtain ⟨u, hu⟩ := exists_rat_katetov_approx_step S (fun s ↦ g s + ε / 2) hε
      (fun x hx y hy ↦ by
        obtain ⟨h1, h2⟩ := hg x hx y hy
        refine ⟨?_, by linarith only [h2, hε]⟩
        simpa using h1)
      q₀ (fun x _ ↦ hq₀ x)
    refine ⟨u, fun s hs ↦ ?_, ?_⟩
    · have h := hu s hs
      rw [abs_le] at h ⊢
      constructor <;> linarith only [h.1, h.2]
    · have h1 := (abs_le.mp (hu w₀ hw)).2
      have h2 := (abs_le.mp (hu₀ w₀ hw)).1
      have h3 : 0 ≤ dist (urysohnSpaceQToUrysohn u) w₀ := dist_nonneg
      have h4 : dist (urysohnSpaceQToUrysohn u₀) w₀ = 0 := dist_self w₀
      rw [← dist_urysohnSpaceQToUrysohn]
      change dist (urysohnSpaceQToUrysohn u) w₀ ≤ δ + ε
      linarith only [h1, h2, h3, h4]
  · let S' : Finset UrysohnSpace := insert w₀ S
    let m₀ : ℝ := if hS : S.Nonempty then S.sup' hS (fun s ↦ |g s - dist w₀ s|) else 0
    have hm₀_nonneg : 0 ≤ m₀ := by
      dsimp only [m₀]
      split_ifs with hS
      · obtain ⟨s₀, hs₀⟩ := hS
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun s ↦ |g s - dist w₀ s|) hs₀)
      · exact le_rfl
    have hm₀_le_δ : m₀ ≤ δ := by
      dsimp only [m₀]
      split_ifs with hS
      · refine Finset.sup'_le hS _ fun s hs ↦ ?_
        rw [abs_sub_comm]
        exact hu₀ s hs
      · exact hδ.le
    have hm₀_ge_abs : ∀ s ∈ S, |g s - dist w₀ s| ≤ m₀ := by
      intro s hs
      dsimp only [m₀]
      split_ifs with hS
      · exact Finset.le_sup' (fun t ↦ |g t - dist w₀ t|) hs
      · exact False.elim (hS ⟨s, hs⟩)
    have hm₀_le_add : ∀ s ∈ S, m₀ ≤ g s + dist w₀ s := by
      intro s hs
      dsimp only [m₀]
      split_ifs with hS
      · refine Finset.sup'_le hS _ fun t ht ↦ ?_
        have hlip := (abs_sub_le_iff.mp (hg t ht s hs).1).1
        have htri1 : dist t s ≤ dist w₀ s + dist w₀ t := by
          calc dist t s ≤ dist t w₀ + dist w₀ s := dist_triangle t w₀ s
            _ = dist w₀ s + dist w₀ t := by rw [dist_comm t w₀, add_comm]
        have htri2 : dist w₀ t ≤ dist w₀ s + dist s t := dist_triangle w₀ s t
        have hsum := (hg s hs t ht).2
        rw [abs_le]
        constructor <;> linarith only [hlip, htri1, htri2, hsum]
      · exact False.elim (hS ⟨s, hs⟩)
    let g' : UrysohnSpace → ℝ := fun x ↦ if x ∈ S then g x + ε / 2 else m₀ + ε / 2
    have hg'_S : ∀ s ∈ S, g' s = g s + ε / 2 := by
      intro s hs; dsimp only [g']; split_ifs; rfl
    have hg'_w₀ : g' w₀ = m₀ + ε / 2 := by
      dsimp only [g']; split_ifs; rfl
    have hg'_w₀_ge : ∀ s ∈ S, |g' w₀ - g' s| ≤ dist w₀ s := by
      intro s hs
      have h0a := (abs_le.mp (hm₀_ge_abs s hs)).2
      have h0b := hm₀_le_add s hs
      have hdiff : m₀ + ε / 2 - (g s + ε / 2) = m₀ - g s := by ring
      rw [hg'_w₀, hg'_S s hs, hdiff, abs_le]
      constructor <;> linarith only [h0a, h0b]
    have hg' : ∀ x ∈ S', ∀ y ∈ S', |g' x - g' y| ≤ dist x y ∧ dist x y + ε ≤ g' x + g' y := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · rw [sub_self, abs_zero, dist_self, hg'_w₀]
        exact ⟨le_rfl, by linarith only [hm₀_nonneg]⟩
      · refine ⟨hg'_w₀_ge y hyS, ?_⟩
        rw [hg'_w₀, hg'_S y hyS]
        have h0 := (abs_le.mp (hm₀_ge_abs y hyS)).1
        linarith only [h0]
      · rw [abs_sub_comm, dist_comm, add_comm (g' x) (g' w₀)]
        refine ⟨hg'_w₀_ge x hxS, ?_⟩
        rw [hg'_w₀, hg'_S x hxS]
        have h0 := (abs_le.mp (hm₀_ge_abs x hxS)).1
        linarith only [h0]
      · rw [hg'_S x hxS, hg'_S y hyS]
        obtain ⟨h1, h2⟩ := hg x hxS y hyS
        refine ⟨?_, by linarith only [h2]⟩
        simpa using h1
    let q : UrysohnSpace → UrysohnSpaceQ := fun x ↦ if x = w₀ then u₀ else q₀ x
    obtain ⟨u, hu⟩ := exists_rat_katetov_approx_step S' g' hε hg' q fun x _ ↦ by
      dsimp only [q]
      split_ifs with hxw
      · subst hxw
        simpa [w₀, dist_self] using (by positivity : (0 : ℝ) < ε / 16)
      · exact hq₀ x
    refine ⟨u, fun s hs ↦ ?_, ?_⟩
    · have h := hu s (Finset.mem_insert_of_mem hs)
      rw [hg'_S s hs] at h
      rw [abs_le] at h ⊢
      constructor <;> linarith only [h.1, h.2]
    · have h := hu w₀ (Finset.mem_insert_self w₀ S)
      rw [hg'_w₀, dist_urysohnSpaceQToUrysohn] at h
      rw [abs_le] at h
      linarith only [h.1, h.2, hm₀_le_δ]

/-- **Katětov's one-point extension theorem for `UrysohnSpace`**: every function
`g : UrysohnSpace → ℝ` satisfying the Katětov inequalities on a finite subset `S ⊆ UrysohnSpace`
is realized as exact distances `dist u s = g s` (`s ∈ S`) by a point `u : UrysohnSpace`. -/
theorem exists_katetov_extension_urysohnSpace (S : Finset UrysohnSpace) (g : UrysohnSpace → ℝ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y ∧ dist x y ≤ g x + g y) :
    ∃ u : UrysohnSpace, ∀ s ∈ S, dist u s = g s := by
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun _ ↦ by positivity
  let step : ∀ k : ℕ,
      {u : UrysohnSpaceQ // ∀ s ∈ S, |dist (urysohnSpaceQToUrysohn u) s - g s| ≤ ε k} :=
    Nat.rec
      (let h := exists_rat_approx_extension_base S g hg (hε_pos 0)
       ⟨Classical.choose h, Classical.choose_spec h⟩)
      (fun k prev ↦
        let h := exists_rat_approx_extension_next S g hg prev.1 (hε_pos k) (hε_pos (k + 1)) prev.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
  have hstep_dist : ∀ k : ℕ, dist (urysohnSpaceQToUrysohn (step (k + 1)).1)
      (urysohnSpaceQToUrysohn (step k).1) ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    rw [dist_urysohnSpaceQToUrysohn]
    let h := exists_rat_approx_extension_next S g hg (step k).1 (hε_pos k) (hε_pos (k + 1))
      (step k).2
    have hle : dist (step (k + 1)).1 (step k).1 ≤ ε k + ε (k + 1) :=
      (Classical.choose_spec h).2
    have hεk : ε (k + 1) ≤ ε k := by
      dsimp only [ε]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    dsimp only [ε] at hle hεk
    linarith only [hle, hεk]
  let seq : ℕ → UrysohnSpace := fun k ↦ urysohnSpaceQToUrysohn (step k).1
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_dist_le_of_summable (fun k ↦ 2 * (1 / 2 : ℝ) ^ (k + 1))
      (fun k ↦ by rw [dist_comm]; exact hstep_dist k) ?_
    exact Summable.mul_left 2
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h))
  obtain ⟨u, hu_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, fun s hs ↦ ?_⟩
  have hdist_tendsto : Filter.Tendsto (fun k ↦ dist (seq k) s) Filter.atTop (nhds (dist u s)) :=
    (continuous_id.dist continuous_const).continuousAt.tendsto.comp hu_tendsto
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hsub_tendsto : Filter.Tendsto (fun k ↦ |dist (seq k) s - g s|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ (step k).2 s hs) hε_tendsto
  have hsub_tendsto' : Filter.Tendsto (fun k ↦ |dist (seq k) s - g s|) Filter.atTop
      (nhds |dist u s - g s|) :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
      hdist_tendsto
  have habs0 : |dist u s - g s| = 0 := tendsto_nhds_unique hsub_tendsto' hsub_tendsto
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

end KatetovExtension

/-! ### Isometric Universality for All Separable Metric Spaces -/

section SeparableUniversality

private noncomputable def natToUrysohnStep {X : Type u} [MetricSpace X]
    (d : ℕ → X) (u₀ : UrysohnSpace) :
    ∀ n : ℕ, {f : Fin (n + 1) → UrysohnSpace //
      f 0 = u₀ ∧ ∀ i j : Fin (n + 1), dist (f i) (f j) = dist (d i) (d j)}
  | 0 =>
    ⟨fun _ ↦ u₀, rfl, fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, dist_self, dist_self]⟩
  | n + 1 => by
    classical
    let prev := natToUrysohnStep d u₀ n
    let S : Finset UrysohnSpace := Finset.univ.image prev.1
    let g : UrysohnSpace → ℝ := fun u ↦
      if h : ∃ i : Fin (n + 1), prev.1 i = u then dist (d (n + 1)) (d h.choose) else 0
    have hg_at : ∀ i : Fin (n + 1), g (prev.1 i) = dist (d (n + 1)) (d i) := by
      intro i
      have hex : ∃ k : Fin (n + 1), prev.1 k = prev.1 i := ⟨i, rfl⟩
      have hspec := hex.choose_spec
      have hge : g (prev.1 i) = dist (d (n + 1)) (d hex.choose) := by
        dsimp only [g]; split_ifs; rfl
      rw [hge]
      have h0 : dist (d hex.choose) (d i) = 0 := by
        rw [← prev.2.2 hex.choose i, hspec, dist_self]
      rw [eq_of_dist_eq_zero h0]
    have hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y ∧ dist x y ≤ g x + g y := by
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hg_at i, hg_at j, prev.2.2 i j]
      refine ⟨?_, ?_⟩
      · simpa [dist_comm (d (n + 1)), abs_sub_comm] using abs_dist_sub_le (d i) (d j) (d (n + 1))
      · calc dist (d i) (d j) ≤ dist (d i) (d (n + 1)) + dist (d (n + 1)) (d j) :=
              dist_triangle _ _ _
          _ = dist (d (n + 1)) (d i) + dist (d (n + 1)) (d j) := by rw [dist_comm (d i)]
    let hex := exists_katetov_extension_urysohnSpace S g hg
    let u_new := Classical.choose hex
    have hu_new := Classical.choose_spec hex
    let f' : Fin (n + 2) → UrysohnSpace := Fin.lastCases u_new prev.1
    refine ⟨f', ?_, fun i j ↦ ?_⟩
    · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      dsimp only [f']
      rw [h0, Fin.lastCases_castSucc]
      exact prev.2.1
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          dsimp only [f']
          rw [Fin.lastCases_last, dist_self, dist_self]
        | cast j' =>
          dsimp only [f']
          rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hu_new (prev.1 j') (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans
            (hg_at j')
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          dsimp only [f']
          rw [Fin.lastCases_castSucc, Fin.lastCases_last, dist_comm, dist_comm (d i'.castSucc)]
          exact (hu_new (prev.1 i') (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans
            (hg_at i')
        | cast j' =>
          dsimp only [f']
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact prev.2.2 i' j'

private lemma exists_isometry_nat_to_urysohnSpace {X : Type u} [MetricSpace X]
    (d : ℕ → X) (u₀ : UrysohnSpace) :
    ∃ φ : ℕ → UrysohnSpace, φ 0 = u₀ ∧ ∀ i j : ℕ, dist (φ i) (φ j) = dist (d i) (d j) := by
  let step := natToUrysohnStep d u₀
  refine ⟨fun n ↦ (step n).1 (Fin.last n), ?_, fun i j ↦ ?_⟩
  · have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    dsimp only
    rw [h0]
    exact (step 0).2.1
  · have hagree : ∀ (m n : ℕ) (hmn : m ≤ n),
        (step n).1 ⟨m, Nat.lt_succ_of_le hmn⟩ = (step m).1 (Fin.last m) := by
      intro m n hmn
      induction n with
      | zero =>
        obtain rfl : m = 0 := Nat.le_zero.mp hmn
        rfl
      | succ n ih =>
        rcases Nat.of_le_succ hmn with hle | rfl
        · have hidx : (⟨m, Nat.lt_succ_of_le (Nat.le_succ_of_le hle)⟩ : Fin (n + 2)) =
              (⟨m, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)).castSucc := rfl
          have hstep_succ : ∀ k : Fin (n + 2),
              (step (n + 1)).1 k = Fin.lastCases (Classical.choose _) (step n).1 k :=
            fun _ ↦ rfl
          rw [hidx, hstep_succ, Fin.lastCases_castSucc]
          exact ih hle
        · rfl
    let N := max i j
    dsimp only
    rw [← hagree i N (le_max_left i j), ← hagree j N (le_max_right i j),
      (step N).2.2 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
        ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩]

/-- **Pointed isometric universality of `UrysohnSpace`**: every separable metric space `X` embeds
isometrically into `UrysohnSpace`, sending any chosen basepoint `b : X` to any prescribed target
point `u₀ : UrysohnSpace`. -/
theorem exists_isometry_urysohnSpace_pointed {X : Type u} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (b : X) (u₀ : UrysohnSpace) :
    ∃ ψ : X → UrysohnSpace, Isometry ψ ∧ ψ b = u₀ := by
  classical
  have : Nonempty X := ⟨b⟩
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq X
  let d : ℕ → X := fun n ↦ match n with | 0 => b | n + 1 => d₀ n
  have hd : DenseRange d := by
    refine hd₀.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  obtain ⟨φ, hφ0, hφ_dist⟩ := exists_isometry_nat_to_urysohnSpace d u₀
  have hex_seq : ∀ x : X, ∃ ux : ℕ → ℕ,
      Filter.Tendsto (fun k ↦ d (ux k)) Filter.atTop (nhds x) := by
    intro x
    have hex_k : ∀ k : ℕ, ∃ n : ℕ, dist x (d n) < 1 / ((k : ℝ) + 1) := fun k ↦
      Metric.mem_closure_range_iff.mp (hd x) (1 / ((k : ℝ) + 1)) (by positivity)
    choose ux hux using hex_k
    refine ⟨ux, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hux k).le
  have hex_lim : ∀ x : X, ∃ u : UrysohnSpace, ∀ (seq : ℕ → ℕ),
      Filter.Tendsto (fun k ↦ d (seq k)) Filter.atTop (nhds x) →
      Filter.Tendsto (fun k ↦ φ (seq k)) Filter.atTop (nhds u) := by
    intro x
    obtain ⟨ux, hux⟩ := hex_seq x
    have hcauchy_d : CauchySeq (fun k ↦ d (ux k)) := hux.cauchySeq
    have hcauchy_φ : CauchySeq (fun k ↦ φ (ux k)) := by
      rw [Metric.cauchySeq_iff] at hcauchy_d ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_d ε hε
      exact ⟨N, fun k hk m hm ↦ by rw [hφ_dist]; exact hN k hk m hm⟩
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy_φ
    refine ⟨u, fun seq hseq ↦ ?_⟩
    have hdist0 : Filter.Tendsto (fun k ↦ dist (φ (seq k)) u) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k ↦ dist (d (seq k)) (d (ux k))) Filter.atTop
          (nhds (dist x x)) :=
        Filter.Tendsto.dist hseq hux
      rw [dist_self] at h1
      have h2 : Filter.Tendsto (fun k ↦ dist (φ (seq k)) (φ (ux k))) Filter.atTop (nhds 0) := by
        simpa [hφ_dist] using h1
      have h3 : Filter.Tendsto (fun k ↦ dist (φ (ux k)) u) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hu
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_triangle (φ (seq k)) (φ (ux k)) u) ?_
      simpa using h2.add h3
    exact tendsto_iff_dist_tendsto_zero.mpr hdist0
  choose ψ hψ_lim using hex_lim
  refine ⟨ψ, Isometry.of_dist_eq fun x y ↦ ?_, ?_⟩
  · obtain ⟨ux, hux⟩ := hex_seq x
    obtain ⟨uy, huy⟩ := hex_seq y
    have h1 : Filter.Tendsto (fun k ↦ dist (φ (ux k)) (φ (uy k))) Filter.atTop
        (nhds (dist (ψ x) (ψ y))) :=
      Filter.Tendsto.dist (hψ_lim x ux hux) (hψ_lim y uy huy)
    have h2 : Filter.Tendsto (fun k ↦ dist (d (ux k)) (d (uy k))) Filter.atTop
        (nhds (dist x y)) :=
      Filter.Tendsto.dist hux huy
    have heq : (fun k ↦ dist (φ (ux k)) (φ (uy k))) = (fun k ↦ dist (d (ux k)) (d (uy k))) :=
      funext fun k ↦ hφ_dist (ux k) (uy k)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · have hconst : Filter.Tendsto (fun _ : ℕ ↦ d 0) Filter.atTop (nhds b) :=
      tendsto_const_nhds
    have h1 := hψ_lim b (fun _ ↦ 0) hconst
    exact tendsto_nhds_unique h1 (by simp [hφ0])

/-- **Isometric universality of `UrysohnSpace`**: every separable metric space `X` embeds
isometrically into `UrysohnSpace`. -/
theorem exists_isometry_urysohnSpace {X : Type u} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ ψ : X → UrysohnSpace, Isometry ψ := by
  by_cases hX : Nonempty X
  · rcases hX with ⟨b⟩
    obtain ⟨ψ, hψ, -⟩ := exists_isometry_urysohnSpace_pointed b (Classical.arbitrary UrysohnSpace)
    exact ⟨ψ, hψ⟩
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨fun x ↦ hEmpty.elim x, Isometry.of_dist_eq fun x ↦ hEmpty.elim x⟩

end SeparableUniversality

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every nonnegative real number is realized as the distance between two points of
`UrysohnSpace`. -/
theorem exists_two_points_dist_urysohnSpace {r : ℝ} (hr : 0 ≤ r) :
    ∃ x y : UrysohnSpace, dist x y = r := by
  let x : UrysohnSpace := Classical.arbitrary UrysohnSpace
  have hg : ∀ u ∈ ({x} : Finset UrysohnSpace), ∀ v ∈ ({x} : Finset UrysohnSpace),
      |(fun _ ↦ r) u - (fun _ ↦ r) v| ≤ dist u v ∧ dist u v ≤ (fun _ ↦ r) u + (fun _ ↦ r) v := by
    intro u hu v hv
    rw [Finset.mem_singleton] at hu hv
    subst hu hv
    rw [sub_self, abs_zero, dist_self]
    exact ⟨le_rfl, add_nonneg hr hr⟩
  obtain ⟨y, hy⟩ := exists_katetov_extension_urysohnSpace {x} (fun _ ↦ r) hg
  exact ⟨x, y, by rw [dist_comm, hy x (Finset.mem_singleton_self x)]⟩

/-- Negative sharpness witness: if `dist x y > a + b`, no point `u : UrysohnSpace` can
simultaneously satisfy `dist u x = a` and `dist u y = b`. -/
theorem not_exists_katetov_extension_of_triangle_gt {x y : UrysohnSpace} {a b : ℝ}
    (h : a + b < dist x y) :
    ¬ ∃ u : UrysohnSpace, dist u x = a ∧ dist u y = b := by
  rintro ⟨u, hux, huy⟩
  have htri : dist x y ≤ dist x u + dist u y := dist_triangle x u y
  rw [dist_comm x u, hux, huy] at htri
  linarith

/-- Concrete obstruction witness: `UrysohnSpace` contains points at distance `3`, and no point lies
at distance `1` from both. -/
theorem exists_triangle_obstruction_urysohnSpace :
    ∃ x y : UrysohnSpace, dist x y = (3 : ℝ) ∧
      ¬ ∃ u : UrysohnSpace, dist u x = (1 : ℝ) ∧ dist u y = (1 : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_two_points_dist_urysohnSpace (r := 3) (by norm_num)
  refine ⟨x, y, hxy, not_exists_katetov_extension_of_triangle_gt ?_⟩
  rw [hxy]
  norm_num

/-- Concrete positive and negative `Metric.IsKatetov` witnesses on `ℝ`: `x ↦ |x|` is a Katětov
function on `ℝ`, whereas `x ↦ 2 * |x|` fails non-expansiveness and `x ↦ 0` fails the triangle
lower bound. -/
theorem katetov_witnesses_on_real :
    IsKatetov (fun x : ℝ ↦ |x|) ∧
      ¬ IsKatetov (fun x : ℝ ↦ 2 * |x|) ∧
      ¬ IsKatetov (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨⟨fun x y ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y,
      fun x y ↦ by
        rw [Real.dist_eq]
        calc |x - y| = |x + -y| := by ring_nf
          _ ≤ |x| + |-y| := abs_add_le x (-y)
          _ = |x| + |y| := by rw [abs_neg]⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.1 1 0
    simp [Real.dist_eq] at h1
  · have h2 := h.2 1 0
    simp [Real.dist_eq] at h2
    norm_num at h2

end Witnesses

end Metric
