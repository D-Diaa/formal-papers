module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import PaperLib.Topology.Category.InverseLimit
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.Category.ZigzagLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Near-Homeomorphisms and Morton Brown's Inverse Limit Approximation Theorem

This module formalizes *near-homeomorphisms*—continuous maps uniformly approximable by
homeomorphisms at every positive metric scale—together with Morton Brown's 1960 approximation
theorem (*Proc. Amer. Math. Soc.* **11** (1960), Theorem 4) for countable sequential inverse limits
and directed inverse systems possessing a cofinal countable spine.

## Main declarations

* `Topology.IsNearHomeomorph`, `Homeomorph.isNearHomeomorph`, `Topology.IsNearHomeomorph.comp`,
  `Topology.IsNearHomeomorph.surjective`: near-homeomorphisms, uniform closure, composition, and
  surjectivity on compact spaces.
* `Topology.collapseHalfIcc`, `Topology.isNearHomeomorph_collapseHalfIcc`, `Topology.tentIcc`,
  `Topology.not_isNearHomeomorph_tentIcc`: nontrivial positive and negative witnesses on $[0, 1]$.
* `Topology.InverseLimit.surjective_proj`,
  `Topology.InverseLimit.exists_homeomorph_and_proj_isNearHomeomorph`,
  `Topology.InverseLimit.homeomorph_of_isNearHomeomorph`,
  `Topology.InverseLimit.exists_homeomorph_of_isNearHomeomorph_conj`: Brown's approximation theorem
  and coordinate surjectivity for sequential inverse limits.
* `Topology.DirectedInverseLimit.cofinalSeqHomeomorph`,
  `Topology.DirectedInverseLimit.exists_homeomorph_of_cofinal_isNearHomeomorph`: sequential
  reduction and Brown's theorem for cofinally countable directed inverse systems.
-/

@[expose] public section

open Filter Set Topology

universe u v

namespace Topology

section NearHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A continuous map $f \colon X \to Y$ from a topological space $X$ to a pseudometric space $Y$ is
a *near-homeomorphism* if for every $\varepsilon > 0$ there exists a homeomorphism
$h \colon X \simeq_{\mathrm{t}} Y$ satisfying $\mathrm{dist}(h(x), f(x)) < \varepsilon$ for all
$x \in X$. -/
def IsNearHomeomorph (f : X → Y) : Prop :=
  Continuous f ∧ ∀ ε > 0, ∃ h : X ≃ₜ Y, ∀ x, dist (h x) (f x) < ε

/-- Definitional unfolding of `Topology.IsNearHomeomorph`. -/
lemma isNearHomeomorph_def (f : X → Y) :
    IsNearHomeomorph f = (Continuous f ∧ ∀ ε > 0, ∃ h : X ≃ₜ Y, ∀ x, dist (h x) (f x) < ε) := rfl

/-- Characterization of `Topology.IsNearHomeomorph` by continuity and uniform approximability. -/
lemma isNearHomeomorph_iff {f : X → Y} :
    IsNearHomeomorph f ↔ Continuous f ∧ ∀ ε > 0, ∃ h : X ≃ₜ Y, ∀ x, dist (h x) (f x) < ε :=
  Iff.rfl

end NearHomeomorph

end Topology

/-- Every homeomorphism $e \colon X \simeq_{\mathrm{t}} Y$ into a pseudometric space $Y$ is a
near-homeomorphism. -/
@[simp]
theorem Homeomorph.isNearHomeomorph {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (e : X ≃ₜ Y) : Topology.IsNearHomeomorph e :=
  ⟨e.continuous, fun ε hε ↦ ⟨e, fun x ↦ by simp [hε]⟩⟩

namespace Topology

section NearHomeomorphCalculus

/-- The identity map on a pseudometric space is a near-homeomorphism. -/
@[simp]
theorem isNearHomeomorph_id {Y : Type*} [PseudoMetricSpace Y] : IsNearHomeomorph (id : Y → Y) :=
  (Homeomorph.refl Y).isNearHomeomorph

namespace IsNearHomeomorph

section PseudoMetric

variable {X Y Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f g : X → Y}

/-- Every near-homeomorphism is continuous. -/
@[fun_prop]
theorem continuous (hf : IsNearHomeomorph f) : Continuous f := hf.1

/-- Uniform approximation of a near-homeomorphism by a homeomorphism within $\varepsilon > 0$. -/
theorem exists_homeomorph_dist_lt (hf : IsNearHomeomorph f) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ Y, ∀ x, dist (h x) (f x) < ε := hf.2 ε hε

/-- Existence of a near-homeomorphism $f \colon X \to Y$ implies `Nonempty (X ≃ₜ Y)`. -/
theorem nonempty_homeomorph (hf : IsNearHomeomorph f) : Nonempty (X ≃ₜ Y) :=
  let ⟨h, _⟩ := hf.2 1 one_pos; ⟨h⟩

/-- Pointwise congruence preserves `Topology.IsNearHomeomorph`. -/
theorem congr (hf : IsNearHomeomorph f) (hfg : ∀ x, f x = g x) : IsNearHomeomorph g :=
  funext hfg ▸ hf

/-- Precomposing a near-homeomorphism $f \colon X \to Y$ with any homeomorphism
$e \colon Z \simeq_{\mathrm{t}} X$ yields a near-homeomorphism $f \circ e \colon Z \to Y$. -/
theorem comp_homeomorph [TopologicalSpace Z] (hf : IsNearHomeomorph f) (e : Z ≃ₜ X) :
    IsNearHomeomorph (f ∘ e) := by
  refine ⟨hf.continuous.comp e.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨h, hh⟩ := hf.exists_homeomorph_dist_lt hε
  exact ⟨e.trans h, fun z ↦ hh (e z)⟩

/-- Uniform closure of near-homeomorphisms: if $f \colon X \to Y$ can be uniformly approximated
within every $\varepsilon > 0$ by near-homeomorphisms, then $f$ is continuous and is itself a
near-homeomorphism. -/
theorem of_forall_exists_isNearHomeomorph_dist_lt
    (happrox : ∀ ε > 0, ∃ g : X → Y, IsNearHomeomorph g ∧ ∀ x, dist (g x) (f x) < ε) :
    IsNearHomeomorph f := by
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg, hgf⟩ := happrox (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hg.continuous.continuousAt (ε / 3) (by positivity)]
      with x hx
    have hx_dist : dist (g x) (g x₀) < ε / 3 := hx
    have htri := (dist_triangle (f x) (g x) (f x₀)).trans
      (add_le_add_right (dist_triangle (g x) (g x₀) (f x₀)) _)
    linarith [dist_comm (f x) (g x), hgf x, hgf x₀]
  refine ⟨hcont, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨h, hhg⟩ := hg.exists_homeomorph_dist_lt (half_pos hε)
  exact ⟨h, fun x ↦ (dist_triangle _ _ _).trans_lt (by linarith [hhg x, hgf x])⟩

end PseudoMetric

end IsNearHomeomorph

/-- Precomposing with a homeomorphism preserves `Topology.IsNearHomeomorph` in both directions. -/
@[simp]
theorem isNearHomeomorph_comp_homeomorph_iff {X Y Z : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [TopologicalSpace Z] {f : X → Y} (e : Z ≃ₜ X) :
    IsNearHomeomorph (f ∘ e) ↔ IsNearHomeomorph f :=
  ⟨fun h ↦ (h.comp_homeomorph e.symm).congr fun x ↦ by simp, fun h ↦ h.comp_homeomorph e⟩

end NearHomeomorphCalculus

end Topology

/-- Postcomposing a near-homeomorphism $f \colon X \to Y$ with a uniformly continuous homeomorphism
$e \colon Y \simeq_{\mathrm{t}} Z$ between pseudometric spaces yields a near-homeomorphism. -/
theorem Homeomorph.comp_isNearHomeomorph_of_uniformContinuous {X Y Z : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] (e : Y ≃ₜ Z) (he : UniformContinuous e)
    {f : X → Y} (hf : Topology.IsNearHomeomorph f) : Topology.IsNearHomeomorph (e ∘ f) := by
  refine ⟨e.continuous.comp hf.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, heδ⟩ := Metric.uniformContinuous_iff.mp he ε hε
  obtain ⟨h, hh⟩ := hf.exists_homeomorph_dist_lt hδ
  exact ⟨h.trans e, fun x ↦ heδ (hh x)⟩

/-- Postcomposing a near-homeomorphism $f \colon X \to Y$ into a compact pseudometric space $Y$
with any homeomorphism $e \colon Y \simeq_{\mathrm{t}} Z$ yields a near-homeomorphism. -/
theorem Homeomorph.comp_isNearHomeomorph {X Y Z : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] (e : Y ≃ₜ Z)
    {f : X → Y} (hf : Topology.IsNearHomeomorph f) : Topology.IsNearHomeomorph (e ∘ f) :=
  e.comp_isNearHomeomorph_of_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous e.continuous) hf

namespace Topology

section CompAndSurjective

/-- Postcomposing with a homeomorphism between compact pseudometric spaces preserves
`Topology.IsNearHomeomorph` in both directions. -/
@[simp]
theorem homeomorph_comp_isNearHomeomorph_iff {X Y Z : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] (e : Y ≃ₜ Z) {f : X → Y} :
    IsNearHomeomorph (e ∘ f) ↔ IsNearHomeomorph f := by
  have _ : CompactSpace Z := e.compactSpace
  exact ⟨fun h ↦ (e.symm.comp_isNearHomeomorph h).congr fun x ↦ by simp,
    fun h ↦ e.comp_isNearHomeomorph h⟩

namespace IsNearHomeomorph

/-- Composition of near-homeomorphisms $f \colon X \to Y$ and $g \colon Y \to Z$ is a
near-homeomorphism whenever the intermediate pseudometric space $Y$ is compact. -/
theorem comp {X Y Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    [PseudoMetricSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsNearHomeomorph g) (hf : IsNearHomeomorph f) : IsNearHomeomorph (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨h₂, hh₂⟩ := hg.exists_homeomorph_dist_lt (half_pos hε)
  obtain ⟨h, hh⟩ := (h₂.comp_isNearHomeomorph hf).exists_homeomorph_dist_lt (half_pos hε)
  refine ⟨h, fun x ↦ ?_⟩
  have hhx : dist (h x) (h₂ (f x)) < ε / 2 := hh x
  have hh₂x : dist (h₂ (f x)) ((g ∘ f) x) < ε / 2 := hh₂ (f x)
  exact (dist_triangle (h x) (h₂ (f x)) ((g ∘ f) x)).trans_lt (by linarith)

/-- Every near-homeomorphism from a compact space $X$ into a metric space $Y$ is surjective. -/
theorem surjective {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsNearHomeomorph f) : Function.Surjective f := by
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  intro y
  rw [← Set.mem_range, ← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h, hh⟩ := hf.exists_homeomorph_dist_lt hε
  exact ⟨f (h.symm y), Set.mem_range_self _, by simpa [h.apply_symm_apply] using hh (h.symm y)⟩

end IsNearHomeomorph

end CompAndSurjective

section IntervalWitnesses

/-- The monotone half-interval collapse $c \colon [0, 1] \to [0, 1]$, $c(t) = \max(0, 2t - 1)$. -/
def collapseHalfIcc (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (2 * t.1 - 1), le_max_left 0 _, max_le zero_le_one (by linarith [t.2.2])⟩

/-- Definitional unfolding of `Topology.collapseHalfIcc`. -/
lemma collapseHalfIcc_def :
    collapseHalfIcc = fun t : Set.Icc (0 : ℝ) 1 ↦
      ⟨max 0 (2 * t.1 - 1), le_max_left 0 _, max_le zero_le_one (by linarith [t.2.2])⟩ := rfl

@[simp, grind =]
lemma collapseHalfIcc_coe (t : Set.Icc (0 : ℝ) 1) :
    (collapseHalfIcc t : ℝ) = max 0 (2 * t.1 - 1) := rfl

/-- `Topology.collapseHalfIcc` is continuous on $[0, 1]$. -/
@[fun_prop]
theorem continuous_collapseHalfIcc : Continuous collapseHalfIcc :=
  (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

/-- `Topology.collapseHalfIcc` is not injective on $[0, 1]$, since $0$ and $1/2$ both map to $0$. -/
theorem not_injective_collapseHalfIcc : ¬ Function.Injective collapseHalfIcc := by
  intro hinj
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have heq : collapseHalfIcc t₀ = collapseHalfIcc t₁ := by ext; simp [t₀, t₁]
  have h01 : (0 : ℝ) = 1 / 2 := congrArg Subtype.val (hinj heq); norm_num at h01

/-- Despite failing injectivity, `Topology.collapseHalfIcc` is a near-homeomorphism of $[0, 1]$,
approximated by $g_\theta(t) = (1 - \theta) c(t) + \theta t$ for $\theta \in (0, 1/2]$. -/
theorem isNearHomeomorph_collapseHalfIcc : IsNearHomeomorph collapseHalfIcc := by
  refine ⟨continuous_collapseHalfIcc, fun ε hε ↦ ?_⟩
  let θ : ℝ := min (ε / 2) (1 / 2)
  have hθ_pos : 0 < θ := lt_min (half_pos hε) (by norm_num)
  have hθ_lt_ε : θ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have h1θ_nonneg : 0 ≤ 1 - θ := by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
  let gReal : ℝ → ℝ := fun s ↦ (1 - θ) * max 0 (2 * s - 1) + θ * s
  have hgReal_cont : Continuous gReal := by unfold gReal; fun_prop
  have hg_mem (t : Set.Icc (0 : ℝ) 1) : gReal t.1 ∈ Set.Icc (0 : ℝ) 1 := by
    have hc0 : 0 ≤ max (0 : ℝ) (2 * t.1 - 1) := le_max_left _ _
    have hc1 : max (0 : ℝ) (2 * t.1 - 1) ≤ 1 := max_le zero_le_one (by linarith [t.2.2])
    exact ⟨add_nonneg (mul_nonneg h1θ_nonneg hc0) (mul_nonneg hθ_pos.le t.2.1),
      by linarith [mul_le_mul_of_nonneg_left hc1 h1θ_nonneg,
        mul_le_mul_of_nonneg_left t.2.2 hθ_pos.le]⟩
  let g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t ↦ ⟨gReal t.1, hg_mem t⟩
  have hg_cont : Continuous g := (hgReal_cont.comp continuous_subtype_val).subtype_mk _
  have hg_strict : StrictMono g := fun a b hab ↦ by
    change gReal a.1 < gReal b.1
    have hab_val : a.1 < b.1 := hab
    exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) h1θ_nonneg)
      (mul_lt_mul_of_pos_left hab_val hθ_pos)
  have hg_surj : Function.Surjective g := fun y ↦ by
    have hy_mem : y.1 ∈ Set.Icc (gReal 0) (gReal 1) := by
      have hg0 : gReal 0 = 0 := by simp [gReal]
      have hg1 : gReal 1 = 1 := by simp only [gReal]; norm_num
      rw [hg0, hg1]; exact y.2
    obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc zero_le_one hgReal_cont.continuousOn hy_mem
    exact ⟨⟨s, hs⟩, Subtype.ext hsy⟩
  refine ⟨hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_strict.injective, hg_surj⟩),
    fun t ↦ ?_⟩
  change dist (gReal t.1) (collapseHalfIcc t : ℝ) < ε
  rw [Real.dist_eq]
  have hdiff : gReal t.1 - (collapseHalfIcc t : ℝ) = θ * (t.1 - (collapseHalfIcc t : ℝ)) := by
    simp only [gReal, collapseHalfIcc_coe]; ring
  have habs_le : |t.1 - (collapseHalfIcc t : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [t.2.1, (collapseHalfIcc t).2.2],
      by linarith [t.2.2, (collapseHalfIcc t).2.1]⟩
  rw [hdiff, abs_mul, abs_of_pos hθ_pos]
  linarith [mul_le_mul_of_nonneg_left habs_le hθ_pos.le]

/-- The continuous tent map $\tau \colon [0, 1] \to [0, 1]$ defined by $\tau(t) = 1 - |2t - 1|$. -/
def tentIcc (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - |2 * t.1 - 1|, by
    have habs : |2 * t.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * t.1 - 1)]⟩⟩

/-- Definitional unfolding of `Topology.tentIcc`. -/
lemma tentIcc_def :
    tentIcc = fun t : Set.Icc (0 : ℝ) 1 ↦
      ⟨1 - |2 * t.1 - 1|, by
        have habs : |2 * t.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        exact ⟨by linarith, by linarith [abs_nonneg (2 * t.1 - 1)]⟩⟩ := rfl

@[simp, grind =]
lemma tentIcc_coe (t : Set.Icc (0 : ℝ) 1) : (tentIcc t : ℝ) = 1 - |2 * t.1 - 1| := rfl

/-- `Topology.tentIcc` is continuous on $[0, 1]$. -/
@[fun_prop]
theorem continuous_tentIcc : Continuous tentIcc :=
  (continuous_const.sub
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs).subtype_mk _

/-- `Topology.tentIcc` is surjective onto $[0, 1]$. -/
theorem surjective_tentIcc : Function.Surjective tentIcc := fun y ↦ by
  let τReal : ℝ → ℝ := fun s ↦ 1 - |2 * s - 1|
  have hτ_cont : Continuous τReal := by unfold τReal; fun_prop
  have hy_mem : y.1 ∈ Set.Icc (τReal 0) (τReal (1 / 2)) := by
    have h0 : τReal 0 = 0 := by norm_num [τReal]
    have hhalf : τReal (1 / 2) = 1 := by norm_num [τReal]
    rw [h0, hhalf]; exact y.2
  obtain ⟨s, hs, hsy⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ_cont.continuousOn hy_mem
  exact ⟨⟨s, hs.1, hs.2.trans (by norm_num)⟩, Subtype.ext hsy⟩

/-- Although continuous and surjective on $[0, 1]$, `Topology.tentIcc` is not a
near-homeomorphism. -/
theorem not_isNearHomeomorph_tentIcc : ¬ IsNearHomeomorph tentIcc := by
  intro hnear
  obtain ⟨h, hh⟩ := hnear.exists_homeomorph_dist_lt (by norm_num : (0 : ℝ) < 1 / 3)
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hp₀ : (h p₀ : ℝ) < 1 / 3 := by
    have hd : |(h p₀ : ℝ) - (tentIcc p₀ : ℝ)| < 1 / 3 := hh p₀
    linarith [(abs_lt.mp hd).2, show (tentIcc p₀ : ℝ) = 0 by norm_num [p₀]]
  have hp₁ : 2 / 3 < (h p₁ : ℝ) := by
    have hd : |(h p₁ : ℝ) - (tentIcc p₁ : ℝ)| < 1 / 3 := hh p₁
    linarith [(abs_lt.mp hd).1, show (tentIcc p₁ : ℝ) = 1 by norm_num [p₁]]
  have hp₂ : (h p₂ : ℝ) < 1 / 3 := by
    have hd : |(h p₂ : ℝ) - (tentIcc p₂ : ℝ)| < 1 / 3 := hh p₂
    linarith [(abs_lt.mp hd).2, show (tentIcc p₂ : ℝ) = 0 by norm_num [p₂]]
  let H : ℝ → ℝ := fun s ↦ (h ⟨max 0 (min 1 s), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩ : ℝ)
  have hH_cont : Continuous H :=
    continuous_subtype_val.comp (h.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
  have hH_val {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : H s = (h ⟨s, hs0, hs1⟩ : ℝ) := by
    simp [H, min_eq_right hs1, max_eq_right hs0]
  have hmem₁ : (1 / 2 : ℝ) ∈ Set.Icc (H 0) (H (1 / 2)) := by
    rw [hH_val le_rfl zero_le_one, hH_val (by norm_num) (by norm_num)]; constructor <;> linarith
  have hmem₂ : (1 / 2 : ℝ) ∈ Set.Icc (H 1) (H (1 / 2)) := by
    rw [hH_val zero_le_one le_rfl, hH_val (by norm_num) (by norm_num)]; constructor <;> linarith
  obtain ⟨s₁, hs₁, hHs₁⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hH_cont.continuousOn hmem₁
  obtain ⟨s₂, hs₂, hHs₂⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hH_cont.continuousOn hmem₂
  let q₁ : Set.Icc (0 : ℝ) 1 := ⟨s₁, hs₁.1, hs₁.2.trans (by norm_num)⟩
  let q₂ : Set.Icc (0 : ℝ) 1 := ⟨s₂, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs₂.1, hs₂.2⟩
  have hq₁_eq : (h q₁ : ℝ) = 1 / 2 := (hH_val q₁.2.1 q₁.2.2).symm.trans hHs₁
  have hq₂_eq : (h q₂ : ℝ) = 1 / 2 := (hH_val q₂.2.1 q₂.2.2).symm.trans hHs₂
  have hq₁₂ : q₁ = q₂ := h.injective (Subtype.ext (hq₁_eq.trans hq₂_eq.symm))
  have hs₁_lt : s₁ < 1 / 2 := lt_of_le_of_ne hs₁.2 fun h_eq ↦ by
    subst h_eq; have : (h p₁ : ℝ) = 1 / 2 := hq₁_eq; linarith
  linarith [congrArg Subtype.val hq₁₂, hs₂.1]

/-- The constant zero map on $[0, 1]$ is continuous on a nontrivial compact metric space and is not
a near-homeomorphism. -/
theorem not_isNearHomeomorph_const_zero_Icc :
    ¬ IsNearHomeomorph
      (fun _ : Set.Icc (0 : ℝ) 1 ↦ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) := by
  intro hnear
  obtain ⟨t, ht⟩ := hnear.surjective ⟨1, zero_le_one, le_rfl⟩
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val ht; norm_num at h01

/-- Joint nontrivial positive and negative separation witness for `Topology.IsNearHomeomorph` on
$[0, 1]$. -/
theorem exists_isNearHomeomorph_and_not_isNearHomeomorph_Icc :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
      (∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        IsNearHomeomorph f ∧ ¬ Function.Injective f) ∧
      (∃ g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        Continuous g ∧ Function.Surjective g ∧ ¬ IsNearHomeomorph g) := by
  refine ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦ ?_⟩,
    ⟨collapseHalfIcc, isNearHomeomorph_collapseHalfIcc, not_injective_collapseHalfIcc⟩,
    ⟨tentIcc, continuous_tentIcc, surjective_tentIcc, not_isNearHomeomorph_tentIcc⟩⟩
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at h01

end IntervalWitnesses

namespace InverseLimit

section SurjectiveProj

/-- If every single-step bonding map of `C` is surjective, then `proj C 0` is surjective. -/
theorem surjective_proj_zero {C : InverseSeq.{u}}
    (hsurj : ∀ k : ℕ, Function.Surjective (C.bond k)) :
    Function.Surjective (proj C 0) := fun z₀ ↦ by
  let seq : ∀ k : ℕ, C.obj k := fun k ↦
    Nat.recOn k z₀ (fun l prev ↦ Classical.choose (hsurj l prev))
  exact ⟨⟨seq, fun k ↦ Classical.choose_spec (hsurj k (seq k))⟩, rfl⟩

/-- If every single-step bonding map of `C` is surjective, then every coordinate projection
`proj C n : InverseLimit C → C.obj n` ($n \in \mathbb{N}$) is surjective. -/
theorem surjective_proj {C : InverseSeq.{u}}
    (hsurj : ∀ k : ℕ, Function.Surjective (C.bond k)) (n : ℕ) :
    Function.Surjective (proj C n) := fun z ↦ by
  obtain ⟨y, hy⟩ := surjective_proj_zero (C := C.truncate n) (fun k ↦ hsurj (n + k)) z
  refine ⟨(equivTruncate C n).symm y, ?_⟩
  have happ : equivTruncate C n ((equivTruncate C n).symm y) 0 = y 0 :=
    congrArg (fun w : InverseLimit (C.truncate n) ↦ w 0) ((equivTruncate C n).apply_symm_apply y)
  rw [equivTruncate_apply] at happ; exact happ.trans hy

end SurjectiveProj

section BrownTheorem

/-- Uniform continuity modulus across a finite prefix $0, \dots, k$ of uniformly continuous maps. -/
private lemma exists_common_uniform_modulus {K : Type u} [PseudoMetricSpace K]
    (ψ : ℕ → K → K) (hψ : ∀ m, UniformContinuous (ψ m)) {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, ∃ r > (0 : ℝ), ∀ m ≤ k, ∀ u v : K, dist u v ≤ r → dist (ψ m u) (ψ m v) < ε
  | 0 => by
    obtain ⟨δ, hδ, hδ_mod⟩ := Metric.uniformContinuous_iff.mp (hψ 0) ε hε
    refine ⟨δ / 2, half_pos hδ, fun m hm u v huv ↦ ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm; exact hδ_mod (huv.trans_lt (half_lt_self hδ))
  | k + 1 => by
    obtain ⟨r₁, hr₁, hmod₁⟩ := exists_common_uniform_modulus ψ hψ hε k
    obtain ⟨δ, hδ, hδ_mod⟩ := Metric.uniformContinuous_iff.mp (hψ (k + 1)) ε hε
    refine ⟨min r₁ (δ / 2), lt_min hr₁ (half_pos hδ), fun m hm u v huv ↦ ?_⟩
    rcases Nat.of_le_succ hm with hmk | rfl
    · exact hmod₁ m hmk u v (huv.trans (min_le_left _ _))
    · exact hδ_mod ((huv.trans (min_le_right _ _)).trans_lt (half_lt_self hδ))

/-- Multi-step bonding maps of `{ obj := fun _ ↦ K, bond := f }` on a compact pseudometric space `K`
are near-homeomorphisms whenever all single-step bonding maps are. -/
private lemma isNearHomeomorph_homogeneous_bondingMap {K : Type u} [PseudoMetricSpace K]
    [CompactSpace K] {f : ℕ → K → K} (hf : ∀ n : ℕ, IsNearHomeomorph (f n))
    {m n : ℕ} (hmn : m ≤ n) :
    IsNearHomeomorph (({ obj := fun _ ↦ K, bond := f } : InverseSeq.{u}).bondingMap m n hmn) := by
  let C : InverseSeq.{u} := { obj := fun _ ↦ K, bond := f }
  change IsNearHomeomorph (C.bondingMap m n hmn)
  induction hmn with
  | refl => rw [C.bondingMap_self]; exact isNearHomeomorph_id
  | @step l hml ih => exact (ih.comp (hf l)).congr fun x ↦ (C.bondingMap_succ_right hml x).symm

/-- Single inductive step of Morton Brown's approximation construction at stage `n`. -/
private lemma exists_brown_step {K : Type u} [MetricSpace K] [CompactSpace K]
    {f : ℕ → K → K} (hf : ∀ n : ℕ, IsNearHomeomorph (f n)) (n : ℕ)
    (H : K ≃ₜ K) {prevB : ℝ} (hprev : 0 < prevB) :
    ∃ (h : K ≃ₜ K) (r B : ℝ),
      0 < r ∧
      (∀ m (hmn : m ≤ n) (u v : K), dist u v ≤ r →
        dist (({ obj := fun _ ↦ K, bond := f } : InverseSeq.{u}).bondingMap m n hmn (H.symm u))
          (({ obj := fun _ ↦ K, bond := f } : InverseSeq.{u}).bondingMap m n hmn (H.symm v)) <
            1 / ((n : ℝ) + 1)) ∧
      0 < B ∧ B ≤ (1 / 2 : ℝ) ^ (n + 1) ∧ 4 * B ≤ r ∧ 2 * B ≤ prevB ∧
      ∀ z : K, dist (H (h z)) (H (f n z)) < B := by
  let C : InverseSeq.{u} := { obj := fun _ ↦ K, bond := f }
  have hC_cont : ∀ k, Continuous (C.bond k) := fun k ↦ (hf k).continuous
  let ψ : ℕ → K → K := fun m u ↦ if hmn : m ≤ n then C.bondingMap m n hmn (H.symm u) else u
  have hψ_unif (m : ℕ) : UniformContinuous (ψ m) := by
    apply CompactSpace.uniformContinuous_of_continuous
    by_cases hmn : m ≤ n
    · simp only [ψ, hmn, ↓reduceDIte]
      exact (C.continuous_bondingMap hC_cont hmn).comp H.symm.continuous
    · simp only [ψ, hmn, ↓reduceDIte]; exact continuous_id
  obtain ⟨r, hr_pos, hr_mod⟩ :=
    exists_common_uniform_modulus ψ hψ_unif (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) n
  let B : ℝ := min ((1 / 2 : ℝ) ^ (n + 1)) (min (r / 4) (prevB / 2))
  have hB_pos : 0 < B := lt_min (by positivity) (lt_min (by linarith) (half_pos hprev))
  have hB_r : 4 * B ≤ r := by
    linarith [(min_le_right ((1 / 2 : ℝ) ^ (n + 1)) (min (r / 4) (prevB / 2))).trans
      (min_le_left _ _)]
  have hB_prev : 2 * B ≤ prevB := by
    linarith [(min_le_right ((1 / 2 : ℝ) ^ (n + 1)) (min (r / 4) (prevB / 2))).trans
      (min_le_right _ _)]
  obtain ⟨η, hη_pos, hη_mod⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous H.continuous)
      B hB_pos
  obtain ⟨h, hh⟩ := (hf n).exists_homeomorph_dist_lt hη_pos
  refine ⟨h, r, B, hr_pos, fun m hmn u v huv ↦ ?_, hB_pos, min_le_left _ _, hB_r, hB_prev,
    fun z ↦ hη_mod (hh z)⟩
  simpa only [ψ, hmn, ↓reduceDIte] using hr_mod m hmn u v huv

/-- **Morton Brown's Approximation Theorem**: if $K$ is a compact metric space and
$f_n \colon K \to K$ ($n \in \mathbb{N}$) are near-homeomorphisms, then for
$C = (K, f_n)_{n \in \mathbb{N}}$ there exists a homeomorphism
$\Phi \colon \varprojlim C \simeq_{\mathrm{t}} K$ such that for every $m \in \mathbb{N}$, the
pulled-back projection $y \mapsto p_m(\Phi^{-1}(y))$ is a near-homeomorphism. -/
theorem exists_homeomorph_and_proj_isNearHomeomorph {K : Type u} [MetricSpace K] [CompactSpace K]
    {f : ℕ → K → K} (hf : ∀ n : ℕ, IsNearHomeomorph (f n)) :
    ∃ Φ : InverseLimit { obj := fun _ ↦ K, bond := f } ≃ₜ K,
      ∀ m : ℕ, IsNearHomeomorph
        (fun y : K ↦ proj { obj := fun _ ↦ K, bond := f } m (Φ.symm y)) := by
  let C : InverseSeq.{u} := { obj := fun _ ↦ K, bond := f }
  by_cases hK : Nonempty K
  · have _ : Nonempty K := hK
    have _ : CompactSpace (InverseLimit C) :=
      compactSpace_of_compact_t2 (fun n ↦ (hf n).continuous)
    let stepPkg (n : ℕ) (st : (K ≃ₜ K) × { b : ℝ // 0 < b }) := exists_brown_step hf n st.1 st.2.2
    let nextState (n : ℕ) (st : (K ≃ₜ K) × { b : ℝ // 0 < b }) : (K ≃ₜ K) × { b : ℝ // 0 < b } :=
      ((stepPkg n st).choose.trans st.1, ⟨(stepPkg n st).choose_spec.choose_spec.choose,
        (stepPkg n st).choose_spec.choose_spec.choose_spec.2.2.1⟩)
    let state : ℕ → (K ≃ₜ K) × { b : ℝ // 0 < b } := fun n ↦
      Nat.recOn n (Homeomorph.refl K, ⟨1, one_pos⟩) nextState
    let H : ℕ → K ≃ₜ K := fun n ↦ (state n).1
    let hStep : ℕ → K ≃ₜ K := fun n ↦ (stepPkg n (state n)).choose
    let r : ℕ → ℝ := fun n ↦ (stepPkg n (state n)).choose_spec.choose
    let B : ℕ → ℝ := fun n ↦ (stepPkg n (state n)).choose_spec.choose_spec.choose
    have hSpec (n : ℕ) := (stepPkg n (state n)).choose_spec.choose_spec.choose_spec
    have hr_mod (n : ℕ) {m : ℕ} (hmn : m ≤ n) {u v : K} (huv : dist u v ≤ r n) :
        dist (C.bondingMap m n hmn ((H n).symm u)) (C.bondingMap m n hmn ((H n).symm v)) <
          1 / ((n : ℝ) + 1) := (hSpec n).2.1 m hmn u v huv
    have hB_pos (n : ℕ) : 0 < B n := (hSpec n).2.2.1
    have hB_pow (n : ℕ) : B n ≤ (1 / 2 : ℝ) ^ (n + 1) := (hSpec n).2.2.2.1
    have hB_r (n : ℕ) : 4 * B n ≤ r n := (hSpec n).2.2.2.2.1
    have hB_succ (n : ℕ) : 2 * B (n + 1) ≤ B n := (hSpec (n + 1)).2.2.2.2.2.1
    have hH_dist (n : ℕ) (z : K) : dist (H n (hStep n z)) (H n (f n z)) < B n :=
      (hSpec n).2.2.2.2.2.2 z
    have hthread_step (x : InverseLimit C) (n : ℕ) :
        dist (H (n + 1) (x (n + 1))) (H n (x n)) ≤ B n := by
      have hbond : f n (x (n + 1)) = x n := bond_proj x n
      change dist (H n (hStep n (x (n + 1)))) (H n (x n)) ≤ B n
      rw [← hbond]; exact (hH_dist n (x (n + 1))).le
    have hthread_add (x : InverseLimit C) (n d : ℕ) :
        dist (H (n + d) (x (n + d))) (H n (x n)) ≤ 2 * B n - 2 * B (n + d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : dist (H (n + (d + 1)) (x (n + (d + 1)))) (H (n + d) (x (n + d))) ≤
            B (n + d) := hthread_step x (n + d)
        have htri := dist_triangle
          (H (n + (d + 1)) (x (n + (d + 1)))) (H (n + d) (x (n + d))) (H n (x n))
        have hdec : 2 * B (n + (d + 1)) ≤ B (n + d) := hB_succ (n + d)
        linarith
    have hthread_le (x : InverseLimit C) {n m : ℕ} (hnm : n ≤ m) :
        dist (H m (x m)) (H n (x n)) ≤ 2 * B n := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      linarith [hthread_add x n d, hB_pos (n + d)]
    have hpow_zero : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
    have hcauchy (x : InverseLimit C) : CauchySeq (fun n ↦ H n (x n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ :=
        (hpow_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists_forall_of_atTop
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have hBN : B N < ε / 4 := (hB_pow N).trans_lt (hN N le_rfl)
      have htri : dist (H m (x m)) (H k (x k)) ≤
          dist (H m (x m)) (H N (x N)) + dist (H k (x k)) (H N (x N)) := by
        simpa only [dist_comm (H N (x N))] using dist_triangle (H m (x m)) (H N (x N)) (H k (x k))
      linarith [hthread_le x hm, hthread_le x hk]
    let Φ : InverseLimit C → K := fun x ↦
      Classical.choose (cauchySeq_tendsto_of_complete (hcauchy x))
    have hΦ_approx (x : InverseLimit C) (n : ℕ) : dist (Φ x) (H n (x n)) ≤ 2 * B n := by
      have htend : Tendsto (fun m ↦ H m (x m)) atTop (𝓝 (Φ x)) :=
        Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy x))
      refine le_of_tendsto (htend.dist tendsto_const_nhds) ?_
      filter_upwards [eventually_ge_atTop n] with m hm using hthread_le x hm
    have hΦ_cont : Continuous Φ := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨n, hn⟩ := (hpow_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).exists
      have hBn : 2 * B n < ε / 3 := by linarith [hB_pow n]
      have hΦn_cont : Continuous (fun x : InverseLimit C ↦ H n (proj C n x)) :=
        (H n).continuous.comp (continuous_proj n)
      filter_upwards [Metric.tendsto_nhds.mp hΦn_cont.continuousAt (ε / 3) (by positivity)]
        with x hx
      have hx_dist : dist (H n (x n)) (H n (x₀ n)) < ε / 3 := hx
      have htri₁ := dist_triangle (Φ x) (H n (x n)) (Φ x₀)
      have htri₂ := dist_triangle (H n (x n)) (H n (x₀ n)) (Φ x₀)
      have hcomm : dist (H n (x₀ n)) (Φ x₀) = dist (Φ x₀) (H n (x₀ n)) := dist_comm _ _
      linarith [hΦ_approx x n, hΦ_approx x₀ n]
    have hΦ_inj : Function.Injective Φ := by
      intro x x' hxx'
      ext m
      by_contra hne
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      let n : ℕ := max m N
      have hmn : m ≤ n := le_max_left m N
      have hNn : N ≤ n := le_max_right m N
      have hdist_H : dist (H n (x n)) (H n (x' n)) ≤ r n := by
        have htri : dist (H n (x n)) (H n (x' n)) ≤
            dist (Φ x) (H n (x n)) + dist (Φ x') (H n (x' n)) := by
          simpa only [dist_comm (H n (x n)), hxx'] using
            dist_triangle (H n (x n)) (Φ x) (H n (x' n))
        linarith [hΦ_approx x n, hΦ_approx x' n, hB_r n]
      have hmod := hr_mod n hmn hdist_H
      rw [(H n).symm_apply_apply, (H n).symm_apply_apply, bondingMap_proj x hmn,
        bondingMap_proj x' hmn] at hmod
      have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith
    have hΦ_surj : Function.Surjective Φ := by
      have hclosed : IsClosed (Set.range Φ) := (isCompact_range hΦ_cont).isClosed
      have hf_surj : ∀ k, Function.Surjective (C.bond k) := fun k ↦ (hf k).surjective
      intro y
      rw [← Set.mem_range, ← hclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := (hpow_zero.eventually (gt_mem_nhds (half_pos hε))).exists
      obtain ⟨x, hx⟩ := surjective_proj hf_surj n ((H n).symm y)
      refine ⟨Φ x, Set.mem_range_self _, ?_⟩
      have hHx : H n (x n) = y := by
        have hx' : x n = (H n).symm y := hx; rw [hx', (H n).apply_symm_apply]
      linarith [dist_comm y (Φ x), hHx ▸ hΦ_approx x n, hB_pow n]
    let ΦHomeo : InverseLimit C ≃ₜ K :=
      hΦ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)
    refine ⟨ΦHomeo, fun m ↦ ?_⟩
    refine IsNearHomeomorph.of_forall_exists_isNearHomeomorph_dist_lt fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let n : ℕ := max m N
    have hmn : m ≤ n := le_max_left m N
    have hNn : N ≤ n := le_max_right m N
    refine ⟨C.bondingMap m n hmn ∘ (H n).symm,
      (isNearHomeomorph_homogeneous_bondingMap hf hmn).comp_homeomorph (H n).symm, fun y ↦ ?_⟩
    let x : InverseLimit C := ΦHomeo.symm y
    have hyH : dist y (H n (x n)) ≤ r n := by
      have hΦx : Φ x = y := ΦHomeo.apply_symm_apply y
      linarith [dist_comm y (H n (x n)), hΦx ▸ hΦ_approx x n, hB_r n, hB_pos n]
    have hmod := hr_mod n hmn hyH
    rw [(H n).symm_apply_apply] at hmod
    have hx_eval : C.bondingMap m n hmn (x n) = proj C m x := bondingMap_proj x hmn
    rw [hx_eval] at hmod
    have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact lt_trans (lt_of_lt_of_le hmod hle_div) hN
  · have _ : IsEmpty K := not_nonempty_iff.mp hK
    have _ : IsEmpty (InverseLimit C) := ⟨fun x ↦ isEmptyElim (x 0)⟩
    exact ⟨{ toEquiv := Equiv.equivOfIsEmpty (InverseLimit C) K
             continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x
             continuous_invFun := continuous_iff_continuousAt.mpr fun y ↦ isEmptyElim y },
      fun m ↦ ⟨continuous_iff_continuousAt.mpr fun y ↦ isEmptyElim y,
        fun _ _ ↦ ⟨Homeomorph.refl K, fun y ↦ isEmptyElim y⟩⟩⟩

/-- **Brown's Inverse Limit Corollary**: the sequential inverse limit of a compact metric space $K$
along a sequence of near-homeomorphisms $f_n \colon K \to K$ is homeomorphic to $K$. -/
theorem homeomorph_of_isNearHomeomorph {K : Type u} [MetricSpace K] [CompactSpace K]
    {f : ℕ → K → K} (hf : ∀ n : ℕ, IsNearHomeomorph (f n)) :
    Nonempty (InverseLimit { obj := fun _ ↦ K, bond := f } ≃ₜ K) :=
  let ⟨Φ, _⟩ := exists_homeomorph_and_proj_isNearHomeomorph hf; ⟨Φ⟩

/-- Heterogeneous tower form of Brown's approximation theorem for a countable inverse sequence
$D = (D_n, g_n)_{n \in \mathbb{N}}$ equipped with stage homeomorphisms
$e_n \colon D_n \simeq_{\mathrm{t}} K$ to a compact metric space $K$. -/
theorem exists_homeomorph_of_isNearHomeomorph_conj {D : InverseSeq.{u}}
    [∀ n, TopologicalSpace (D.obj n)] {K : Type v} [MetricSpace K] [CompactSpace K]
    (e : ∀ n : ℕ, D.obj n ≃ₜ K)
    (hnear : ∀ n : ℕ, IsNearHomeomorph (e n ∘ D.bond n ∘ (e (n + 1)).symm)) :
    ∃ Ψ : InverseLimit D ≃ₜ K,
      ∀ m : ℕ, IsNearHomeomorph (fun y : K ↦ e m (proj D m (Ψ.symm y))) := by
  let f : ℕ → K → K := fun n ↦ e n ∘ D.bond n ∘ (e (n + 1)).symm
  let C : InverseSeq.{v} := { obj := fun _ ↦ K, bond := f }
  let E : InverseLimit D ≃ₜ InverseLimit C :=
    { toFun := lift C (fun n x ↦ e n (x n)) fun n x ↦ by simp [C, f, bond_proj]
      invFun := lift D (fun n z ↦ (e n).symm (z n)) fun n z ↦ by
        have hz : e n (D.bond n ((e (n + 1)).symm (z (n + 1)))) = z n := bond_proj z n
        exact ((e n).symm_apply_eq.mpr hz.symm).symm
      left_inv := fun x ↦ ext fun n ↦ (e n).symm_apply_apply (x n)
      right_inv := fun z ↦ ext fun n ↦ (e n).apply_symm_apply (z n)
      continuous_toFun := continuous_lift _ _ fun n ↦ (e n).continuous.comp (continuous_proj n)
      continuous_invFun :=
        continuous_lift _ _ fun n ↦ (e n).symm.continuous.comp (continuous_proj n) }
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_and_proj_isNearHomeomorph hnear
  refine ⟨E.trans Φ, fun m ↦ (hΦ m).congr fun y ↦ ?_⟩
  change proj C m (Φ.symm y) = e m (proj D m (E.symm (Φ.symm y)))
  exact ((e m).apply_symm_apply (Φ.symm y m)).symm

/-- Non-vacuous active tower witness for Brown's approximation theorem on $[0, 1]$ along the
non-injective half-interval collapse `Topology.collapseHalfIcc`. -/
theorem exists_homeomorph_collapseHalfIcc_tower :
    (¬ Function.Injective collapseHalfIcc) ∧
      Nontrivial
        (InverseLimit { obj := fun _ ↦ Set.Icc (0 : ℝ) 1, bond := fun _ ↦ collapseHalfIcc }) ∧
      ∃ Φ : InverseLimit { obj := fun _ ↦ Set.Icc (0 : ℝ) 1, bond := fun _ ↦ collapseHalfIcc } ≃ₜ
          Set.Icc (0 : ℝ) 1,
        ∀ m : ℕ, IsNearHomeomorph
          (fun y : Set.Icc (0 : ℝ) 1 ↦
            proj { obj := fun _ ↦ Set.Icc (0 : ℝ) 1, bond := fun _ ↦ collapseHalfIcc } m
              (Φ.symm y)) := by
  obtain ⟨Φ, hΦ⟩ :=
    exists_homeomorph_and_proj_isNearHomeomorph (f := fun _ ↦ collapseHalfIcc)
      (fun _ ↦ isNearHomeomorph_collapseHalfIcc)
  have _ : Nontrivial (Set.Icc (0 : ℝ) 1) := by
    refine ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦ ?_⟩
    have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at h01
  exact ⟨not_injective_collapseHalfIcc, Φ.symm.toEquiv.injective.nontrivial, Φ, hΦ⟩

end BrownTheorem

end InverseLimit

namespace DirectedInverseLimit

section CofinalSeqHelpers

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)]
  {φ : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
  (hφ_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
    φ (h₁₂.trans h₂₃) x = φ h₁₂ (φ h₂₃ x))
  {u : ℕ → Γ} (hu_mono : Monotone u) {Q : ℕ → Type v} [∀ n, TopologicalSpace (Q n)]
  (e : ∀ n : ℕ, P (u n) ≃ₜ Q n)

include hφ_comp in
/-- Multi-step compatibility of a sequential thread along a monotone sequence $u \colon \mathbb{N}
\to \Gamma$ in a composable inverse system over a preorder. -/
lemma cofinalSeq_step_compat
    (z : InverseLimit
      { obj := Q, bond := fun n ↦ e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm })
    {n m : ℕ} (hnm : n ≤ m) :
    φ (hu_mono hnm) ((e m).symm (z m)) = (e n).symm (z n) := by
  induction hnm with
  | refl =>
    have hstep : φ (hu_mono (Nat.le_succ n)) ((e (n + 1)).symm (z (n + 1))) = (e n).symm (z n) :=
      ((e n).symm_apply_eq.mpr (InverseLimit.bond_proj z n).symm).symm
    calc φ (hu_mono le_rfl) ((e n).symm (z n))
      _ = φ (hu_mono le_rfl) (φ (hu_mono (Nat.le_succ n)) ((e (n + 1)).symm (z (n + 1)))) := by
        rw [hstep]
      _ = φ ((hu_mono le_rfl).trans (hu_mono (Nat.le_succ n)))
            ((e (n + 1)).symm (z (n + 1))) := (hφ_comp _ _ _).symm
      _ = (e n).symm (z n) := hstep
  | @step l hnl ih =>
    have hstep : φ (hu_mono (Nat.le_succ l)) ((e (l + 1)).symm (z (l + 1))) = (e l).symm (z l) :=
      ((e l).symm_apply_eq.mpr (InverseLimit.bond_proj z l).symm).symm
    calc φ (hu_mono (Nat.le_succ_of_le hnl)) ((e (l + 1)).symm (z (l + 1)))
      _ = φ (hu_mono hnl) (φ (hu_mono (Nat.le_succ l)) ((e (l + 1)).symm (z (l + 1)))) :=
        hφ_comp _ _ _
      _ = φ (hu_mono hnl) ((e l).symm (z l)) := by rw [hstep]
      _ = (e n).symm (z n) := ih

include hφ_comp in
/-- Independence of $\varphi_{\gamma \le u(n)}(e_n^{-1}(z_n))$ from $n \in \mathbb{N}$ with
$\gamma \le u(n)$. -/
lemma cofinalSeq_coord_eq
    (z : InverseLimit
      { obj := Q, bond := fun n ↦ e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm })
    {γ : Γ} {n₁ n₂ : ℕ} (h₁ : γ ≤ u n₁) (h₂ : γ ≤ u n₂) :
    φ h₁ ((e n₁).symm (z n₁)) = φ h₂ ((e n₂).symm (z n₂)) := by
  let m : ℕ := max n₁ n₂
  calc φ h₁ ((e n₁).symm (z n₁))
    _ = φ h₁ (φ (hu_mono (le_max_left n₁ n₂)) ((e m).symm (z m))) := by
      rw [cofinalSeq_step_compat hφ_comp hu_mono e z (le_max_left n₁ n₂)]
    _ = φ (h₁.trans (hu_mono (le_max_left n₁ n₂))) ((e m).symm (z m)) := (hφ_comp _ _ _).symm
    _ = φ h₂ (φ (hu_mono (le_max_right n₁ n₂)) ((e m).symm (z m))) := hφ_comp _ _ _
    _ = φ h₂ ((e n₂).symm (z n₂)) := by
      rw [cofinalSeq_step_compat hφ_comp hu_mono e z (le_max_right n₁ n₂)]

end CofinalSeqHelpers

/-- Canonical homeomorphism between a directed topological inverse limit
$\varprojlim_{\gamma \in \Gamma} P_\gamma$ possessing a cofinal monotone sequence
$u \colon \mathbb{N} \to \Gamma$ and the sequential inverse limit transported along stage
homeomorphisms $e_n \colon P_{u(n)} \simeq_{\mathrm{t}} Q_n$. -/
noncomputable def cofinalSeqHomeomorph {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
    [∀ γ, TopologicalSpace (P γ)] {φ : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hφ_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      φ (h₁₂.trans h₂₃) x = φ h₁₂ (φ h₂₃ x))
    (hφ_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (φ h))
    {u : ℕ → Γ} (hu_mono : Monotone u) (hu_cof : ∀ γ : Γ, ∃ n : ℕ, γ ≤ u n)
    {Q : ℕ → Type v} [∀ n, TopologicalSpace (Q n)] (e : ∀ n : ℕ, P (u n) ≃ₜ Q n) :
    DirectedInverseLimit P φ ≃ₜ
      InverseLimit
        { obj := Q, bond := fun n ↦ e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm } where
  toFun := InverseLimit.lift _ (fun n x ↦ e n (x.1 (u n))) fun n x ↦ by
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact congrArg (e n) (x.bond (hu_mono (Nat.le_succ n)))
  invFun z :=
    ⟨fun γ ↦ φ (hu_cof γ).choose_spec ((e (hu_cof γ).choose).symm (z (hu_cof γ).choose)),
      fun γ₁ γ₂ h₁₂ ↦ (hφ_comp h₁₂ (hu_cof γ₂).choose_spec _).symm.trans
        (cofinalSeq_coord_eq hφ_comp hu_mono e z
          (h₁₂.trans (hu_cof γ₂).choose_spec) (hu_cof γ₁).choose_spec)⟩
  left_inv x := ext fun γ ↦ by
    let nγ := (hu_cof γ).choose
    change φ (hu_cof γ).choose_spec ((e nγ).symm (e nγ (x.1 (u nγ)))) = x.1 γ
    rw [(e nγ).symm_apply_apply]; exact x.bond (hu_cof γ).choose_spec
  right_inv z := InverseLimit.ext fun m ↦ by
    let nm := (hu_cof (u m)).choose
    change e m (φ (hu_cof (u m)).choose_spec ((e nm).symm (z nm))) = z m
    rw [cofinalSeq_coord_eq hφ_comp hu_mono e z (hu_cof (u m)).choose_spec (@hu_mono m m le_rfl),
      cofinalSeq_step_compat hφ_comp hu_mono e z le_rfl, (e m).apply_symm_apply]
  continuous_toFun :=
    InverseLimit.continuous_lift _ _ fun n ↦ (e n).continuous.comp (continuous_proj (u n))
  continuous_invFun := (continuous_pi fun γ ↦ (hφ_cont (hu_cof γ).choose_spec).comp
    ((e (hu_cof γ).choose).symm.continuous.comp
      (InverseLimit.continuous_proj (hu_cof γ).choose))).subtype_mk _

section CofinalSeqAPI

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)]
  {φ : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
  (hφ_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
    φ (h₁₂.trans h₂₃) x = φ h₁₂ (φ h₂₃ x))
  (hφ_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (φ h))
  {u : ℕ → Γ} (hu_mono : Monotone u) (hu_cof : ∀ γ : Γ, ∃ n : ℕ, γ ≤ u n)

section StageHomeomorph

variable {Q : ℕ → Type v} [∀ n, TopologicalSpace (Q n)] (e : ∀ n : ℕ, P (u n) ≃ₜ Q n)

/-- Definitional coordinate formula for `Topology.DirectedInverseLimit.cofinalSeqHomeomorph`. -/
lemma cofinalSeqHomeomorph_def (x : DirectedInverseLimit P φ) (n : ℕ) :
    cofinalSeqHomeomorph hφ_comp hφ_cont hu_mono hu_cof e x n = e n (x.1 (u n)) := rfl

@[simp, grind =]
lemma cofinalSeqHomeomorph_apply (x : DirectedInverseLimit P φ) (n : ℕ) :
    cofinalSeqHomeomorph hφ_comp hφ_cont hu_mono hu_cof e x n = e n (x.1 (u n)) := rfl

/-- Coordinate formula for `(cofinalSeqHomeomorph ...).symm` at any index $\gamma \le u(n)$. -/
lemma cofinalSeqHomeomorph_symm_apply_of_le
    (z : InverseLimit
      { obj := Q, bond := fun n ↦ e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm })
    {γ : Γ} {n : ℕ} (h : γ ≤ u n) :
    ((cofinalSeqHomeomorph hφ_comp hφ_cont hu_mono hu_cof e).symm z).1 γ =
      φ h ((e n).symm (z n)) :=
  cofinalSeq_coord_eq hφ_comp hu_mono e z (hu_cof γ).choose_spec h

/-- Evaluating `(cofinalSeqHomeomorph ...).symm z` at $u(m)$ and applying $e_m$ recovers $z_m$. -/
lemma cofinalSeqHomeomorph_symm_apply_u
    (z : InverseLimit
      { obj := Q, bond := fun n ↦ e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm })
    (m : ℕ) :
    e m (proj (u m) ((cofinalSeqHomeomorph hφ_comp hφ_cont hu_mono hu_cof e).symm z)) = z m := by
  change e m (((cofinalSeqHomeomorph hφ_comp hφ_cont hu_mono hu_cof e).symm z).1 (u m)) = z m
  rw [cofinalSeqHomeomorph_symm_apply_of_le hφ_comp hφ_cont hu_mono hu_cof e z
    (@hu_mono m m le_rfl), cofinalSeq_step_compat hφ_comp hu_mono e z le_rfl,
    (e m).apply_symm_apply]

end StageHomeomorph

include hφ_comp hφ_cont hu_mono hu_cof in
/-- **Brown's Approximation Theorem for Cofinally Countable Directed Inverse Systems**: if
$(P_\gamma, \varphi_{\gamma_1 \le \gamma_2})$ is a continuous composable inverse system over a
preordered index type $\Gamma$ admitting a cofinal monotone sequence
$u \colon \mathbb{N} \to \Gamma$ (which automatically makes $\Gamma$ directed), and if each stage
$P_{u(n)}$ admits a homeomorphism $e_n \colon P_{u(n)} \simeq_{\mathrm{t}} K$ to a compact metric
space $K$ such that every conjugated single-step bonding map
$e_n \circ \varphi_{u(n) \le u(n+1)} \circ e_{n+1}^{-1} \colon K \to K$ is a near-homeomorphism,
then there exists a homeomorphism
$\Phi \colon \varprojlim_{\gamma \in \Gamma} P_\gamma \simeq_{\mathrm{t}} K$ such that
$y \mapsto e_m(\pi_{u(m)}(\Phi^{-1}(y)))$ is a near-homeomorphism for every $m \in \mathbb{N}$. -/
theorem exists_homeomorph_of_cofinal_isNearHomeomorph {K : Type*} [MetricSpace K] [CompactSpace K]
    (e : ∀ n : ℕ, P (u n) ≃ₜ K)
    (hnear : ∀ n : ℕ, IsNearHomeomorph (e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm)) :
    ∃ Φ : DirectedInverseLimit P φ ≃ₜ K,
      ∀ m : ℕ, IsNearHomeomorph (fun y : K ↦ e m (proj (u m) (Φ.symm y))) := by
  let R := cofinalSeqHomeomorph hφ_comp hφ_cont hu_mono hu_cof e
  obtain ⟨Φ₀, hΦ₀⟩ := InverseLimit.exists_homeomorph_and_proj_isNearHomeomorph hnear
  refine ⟨R.trans Φ₀, fun m ↦ (hΦ₀ m).congr fun y ↦ ?_⟩
  exact (cofinalSeqHomeomorph_symm_apply_u hφ_comp hφ_cont hu_mono hu_cof e (Φ₀.symm y) m).symm

include hφ_comp hφ_cont hu_mono hu_cof in
/-- Existence of a homeomorphism $\varprojlim_{\gamma \in \Gamma} P_\gamma \simeq_{\mathrm{t}} K$
under the hypotheses of
`Topology.DirectedInverseLimit.exists_homeomorph_of_cofinal_isNearHomeomorph`. -/
theorem nonempty_homeomorph_of_cofinal_isNearHomeomorph {K : Type*} [MetricSpace K]
    [CompactSpace K] (e : ∀ n : ℕ, P (u n) ≃ₜ K)
    (hnear : ∀ n : ℕ, IsNearHomeomorph (e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm)) :
    Nonempty (DirectedInverseLimit P φ ≃ₜ K) :=
  let ⟨Φ, _⟩ :=
    exists_homeomorph_of_cofinal_isNearHomeomorph hφ_comp hφ_cont hu_mono hu_cof e hnear
  ⟨Φ⟩

end CofinalSeqAPI

end DirectedInverseLimit

end Topology
