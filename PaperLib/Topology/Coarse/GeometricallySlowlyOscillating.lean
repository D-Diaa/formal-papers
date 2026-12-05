module

public import PaperLib.Geometry.Metric.IntegralQuasiGeodesic
public import PaperLib.Topology.Coarse.Extension
public import PaperLib.Topology.Compactification.Gelfand
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Geometry.Group.CoarseMap

/-!
# Geometrically Slowly Oscillating Functions and the Quasi-Geodesic Compactification

Develops vanishing cone variation, geometrically slowly oscillating functions, their norm-closed
subalgebras and coarse vanishing ideals, the quasi-geodesic compactification and boundary,
quasi-isometric functoriality, ray convergence, and boundary witnesses.
-/

public section

open Filter Function Set TopologicalSpace WeakDual
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v w

namespace Metric

/-! ### 1. Vanishing cone variation and geometrically slowly oscillating functions -/

section ConeVariation

variable {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E]

/-- A map `f : X → E` has **vanishing cone variation** if for every `ε > 0`, `k ≥ 1`, and
integral `(k, k)`-quasi-geodesic ray `g` from `x₀ = g 1`, `f` has oscillation `< ε` on some
cone `qgCone x₀ k k g m` (`m ≥ 1`). -/
def HasVanishingConeVariation (f : X → E) : Prop :=
  ∀ ε > 0, ∀ k : ℝ, 1 ≤ k → ∀ (x₀ : X) (g : ℕ → X),
    IsIntegralQuasiGeodesicRay k k g → g 1 = x₀ →
      ∃ m ≥ 1, ∀ x ∈ qgCone x₀ k k g m, ∀ y ∈ qgCone x₀ k k g m, dist (f x) (f y) < ε

theorem hasVanishingConeVariation_def (f : X → E) :
    HasVanishingConeVariation f =
      (∀ ε > 0, ∀ k : ℝ, 1 ≤ k → ∀ (x₀ : X) (g : ℕ → X),
        IsIntegralQuasiGeodesicRay k k g → g 1 = x₀ →
          ∃ m ≥ 1, ∀ x ∈ qgCone x₀ k k g m, ∀ y ∈ qgCone x₀ k k g m,
            dist (f x) (f y) < ε) := by rfl

theorem hasVanishingConeVariation_iff {f : X → E} :
    HasVanishingConeVariation f ↔
      ∀ ε > 0, ∀ k : ℝ, 1 ≤ k → ∀ (x₀ : X) (g : ℕ → X),
        IsIntegralQuasiGeodesicRay k k g → g 1 = x₀ →
          ∃ m ≥ 1, ∀ x ∈ qgCone x₀ k k g m, ∀ y ∈ qgCone x₀ k k g m, dist (f x) (f y) < ε :=
  Iff.rfl

@[simp] theorem hasVanishingConeVariation_const (c : E) :
    HasVanishingConeVariation (Function.const X c) :=
  fun _ hε _ _ _ _ _ _ ↦ ⟨1, le_rfl, fun _ _ _ _ ↦ by simpa using hε⟩

@[simp] theorem hasVanishingConeVariation_fun_const (c : E) :
    HasVanishingConeVariation (fun _ : X ↦ c) := hasVanishingConeVariation_const c

@[simp] theorem hasVanishingConeVariation_zero {E' : Type*} [SeminormedAddCommGroup E'] :
    HasVanishingConeVariation (0 : X → E') := hasVanishingConeVariation_const 0

@[simp] theorem hasVanishingConeVariation_one {R : Type*} [PseudoMetricSpace R] [One R] :
    HasVanishingConeVariation (1 : X → R) := hasVanishingConeVariation_const 1

/-- Postcomposition with a Lipschitz map preserves vanishing cone variation. -/
theorem HasVanishingConeVariation.lipschitzWith_comp {F : Type*} [PseudoMetricSpace F]
    {C : ℝ≥0} {h : E → F} (hh : LipschitzWith C h) {f : X → E}
    (hf : HasVanishingConeVariation f) : HasVanishingConeVariation (h ∘ f) := by
  intro ε hε k hk x₀ g hg hg1
  rcases eq_or_lt_of_le C.coe_nonneg with hC0 | hCpos
  · exact ⟨1, le_rfl, fun x _ y _ ↦
      ((hh.dist_le_mul (f x) (f y)).trans_eq (by rw [← hC0, zero_mul])).trans_lt hε⟩
  · obtain ⟨m, hm, hosc⟩ := hf (ε / C) (div_pos hε hCpos) k hk x₀ g hg hg1
    exact ⟨m, hm, fun x hx y hy ↦ (hh.dist_le_mul (f x) (f y)).trans_lt
      ((mul_lt_mul_of_pos_left (hosc x hx y hy) hCpos).trans_eq (mul_div_cancel₀ ε hCpos.ne'))⟩

/-- Vanishing cone variation is closed under uniform limits along any nontrivial filter. -/
theorem HasVanishingConeVariation.uniformLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → X → E} {f : X → E} (htend : TendstoUniformly F f l)
    (hF : ∀ᶠ i in l, HasVanishingConeVariation (F i)) : HasVanishingConeVariation f := by
  intro ε hε k hk x₀ g hg hg1
  obtain ⟨i, hiF, hdist⟩ :=
    (hF.and ((Metric.tendstoUniformly_iff.mp htend) (ε / 3) (by positivity))).exists
  obtain ⟨m, hm, hosc⟩ := hiF (ε / 3) (by positivity) k hk x₀ g hg hg1
  refine ⟨m, hm, fun x hx y hy ↦ ?_⟩
  linarith [dist_triangle4 (f x) (F i x) (F i y) (f y), dist_comm (F i y) (f y),
    hdist x, hdist y, hosc x hx y hy]

theorem HasVanishingConeVariation.add {E' : Type*} [SeminormedAddCommGroup E']
    {f g : X → E'} (hf : HasVanishingConeVariation f) (hg : HasVanishingConeVariation g) :
    HasVanishingConeVariation (f + g) := by
  intro ε hε k hk x₀ γ hγ hγ1
  obtain ⟨m₁, hm₁, hfosc⟩ := hf (ε / 2) (half_pos hε) k hk x₀ γ hγ hγ1
  obtain ⟨m₂, hm₂, hgosc⟩ := hg (ε / 2) (half_pos hε) k hk x₀ γ hγ hγ1
  refine ⟨max m₁ m₂, hm₁.trans (le_max_left m₁ m₂), fun x hx y hy ↦ ?_⟩
  exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add
    (hfosc x (qgCone_antitone x₀ k k γ (le_max_left m₁ m₂) hx)
      y (qgCone_antitone x₀ k k γ (le_max_left m₁ m₂) hy))
    (hgosc x (qgCone_antitone x₀ k k γ (le_max_right m₁ m₂) hx)
      y (qgCone_antitone x₀ k k γ (le_max_right m₁ m₂) hy))).trans_eq (add_halves ε))

theorem HasVanishingConeVariation.neg {E' : Type*} [SeminormedAddCommGroup E']
    {f : X → E'} (hf : HasVanishingConeVariation f) : HasVanishingConeVariation (-f) :=
  fun ε hε k hk x₀ γ hγ hγ1 ↦ let ⟨m, hm, hosc⟩ := hf ε hε k hk x₀ γ hγ hγ1
  ⟨m, hm, fun x hx y hy ↦ by simpa only [Pi.neg_apply, dist_neg_neg] using hosc x hx y hy⟩

theorem HasVanishingConeVariation.sub {E' : Type*} [SeminormedAddCommGroup E']
    {f g : X → E'} (hf : HasVanishingConeVariation f) (hg : HasVanishingConeVariation g) :
    HasVanishingConeVariation (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem HasVanishingConeVariation.smul {𝕜 E' : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] (c : 𝕜) {f : X → E'}
    (hf : HasVanishingConeVariation f) : HasVanishingConeVariation (c • f) := by
  intro ε hε k hk x₀ γ hγ hγ1
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
  · exact ⟨1, le_rfl, fun x _ y _ ↦ by simp [norm_eq_zero.mp hc0.symm, hε]⟩
  · obtain ⟨m, hm, hosc⟩ := hf (ε / ‖c‖) (div_pos hε hcpos) k hk x₀ γ hγ hγ1
    exact ⟨m, hm, fun x hx y hy ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀]
      exact (mul_lt_mul_of_pos_left (hosc x hx y hy) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')⟩

theorem HasVanishingConeVariation.star {E' : Type*} [SeminormedAddCommGroup E']
    [StarAddMonoid E'] [NormedStarGroup E'] {f : X → E'} (hf : HasVanishingConeVariation f) :
    HasVanishingConeVariation (star f) := fun ε hε k hk x₀ γ hγ hγ1 ↦
  let ⟨m, hm, hosc⟩ := hf ε hε k hk x₀ γ hγ hγ1
  ⟨m, hm, fun x hx y hy ↦ by
    simpa only [Pi.star_apply, dist_eq_norm, ← star_sub, norm_star] using hosc x hx y hy⟩

end ConeVariation

section GeometricallySlowlyOscillating

variable {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E]

/-- A bounded continuous function `f : X →ᵇ E` is **geometrically slowly oscillating** if it is
a Higson function (for `CoarseSpace.ofPseudoMetricSpace X`) and has vanishing cone variation. -/
def IsGeometricallySlowlyOscillating (f : X →ᵇ E) : Prop :=
  @CoarseSpace.IsHigsonFunction X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f ∧
    HasVanishingConeVariation (f : X → E)

theorem isGeometricallySlowlyOscillating_def (f : X →ᵇ E) :
    IsGeometricallySlowlyOscillating f =
      (@CoarseSpace.IsHigsonFunction X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f ∧
        HasVanishingConeVariation (f : X → E)) := by rfl

@[simp, grind =] theorem isGeometricallySlowlyOscillating_iff {f : X →ᵇ E} :
    IsGeometricallySlowlyOscillating f ↔
      @CoarseSpace.IsHigsonFunction X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f ∧
        HasVanishingConeVariation (f : X → E) := Iff.rfl

theorem isGeometricallySlowlyOscillating_const (c : E) :
    IsGeometricallySlowlyOscillating (BoundedContinuousFunction.const X c) :=
  ⟨@CoarseSpace.isHigsonFunction_const X E _ (CoarseSpace.ofPseudoMetricSpace X) _ c,
    hasVanishingConeVariation_const c⟩

theorem IsGeometricallySlowlyOscillating.zero {E' : Type*} [SeminormedAddCommGroup E'] :
    IsGeometricallySlowlyOscillating (0 : X →ᵇ E') := isGeometricallySlowlyOscillating_const 0

theorem IsGeometricallySlowlyOscillating.one {R : Type*} [PseudoMetricSpace R] [One R] :
    IsGeometricallySlowlyOscillating (1 : X →ᵇ R) := isGeometricallySlowlyOscillating_const 1

theorem IsGeometricallySlowlyOscillating.add {E' : Type*} [SeminormedAddCommGroup E']
    {f g : X →ᵇ E'} (hf : IsGeometricallySlowlyOscillating f)
    (hg : IsGeometricallySlowlyOscillating g) : IsGeometricallySlowlyOscillating (f + g) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  ⟨CoarseSpace.IsHigsonFunction.add hf.1 hg.1, hf.2.add hg.2⟩

theorem IsGeometricallySlowlyOscillating.neg {E' : Type*} [SeminormedAddCommGroup E']
    {f : X →ᵇ E'} (hf : IsGeometricallySlowlyOscillating f) :
    IsGeometricallySlowlyOscillating (-f) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  ⟨CoarseSpace.IsHigsonFunction.neg hf.1, hf.2.neg⟩

theorem IsGeometricallySlowlyOscillating.sub {E' : Type*} [SeminormedAddCommGroup E']
    {f g : X →ᵇ E'} (hf : IsGeometricallySlowlyOscillating f)
    (hg : IsGeometricallySlowlyOscillating g) : IsGeometricallySlowlyOscillating (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsGeometricallySlowlyOscillating.smul {𝕜 E' : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] (c : 𝕜) {f : X →ᵇ E'}
    (hf : IsGeometricallySlowlyOscillating f) : IsGeometricallySlowlyOscillating (c • f) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  ⟨CoarseSpace.IsHigsonFunction.smul c hf.1, hf.2.smul c⟩

theorem IsGeometricallySlowlyOscillating.mul {R : Type*} [NonUnitalSeminormedRing R]
    {f g : X →ᵇ R} (hf : IsGeometricallySlowlyOscillating f)
    (hg : IsGeometricallySlowlyOscillating g) : IsGeometricallySlowlyOscillating (f * g) := by
  let _ := CoarseSpace.ofPseudoMetricSpace X
  refine ⟨CoarseSpace.IsHigsonFunction.mul hf.1 hg.1, fun ε hε k hk x₀ γ hγ hγ1 ↦ ?_⟩
  let M : ℝ := ‖f‖ + ‖g‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨m₁, hm₁, hfosc⟩ := hf.2 (ε / (2 * M)) (by positivity) k hk x₀ γ hγ hγ1
  obtain ⟨m₂, hm₂, hgosc⟩ := hg.2 (ε / (2 * M)) (by positivity) k hk x₀ γ hγ hγ1
  refine ⟨max m₁ m₂, hm₁.trans (le_max_left m₁ m₂), fun x hx y hy ↦ ?_⟩
  have hdf : ‖f x - f y‖ < ε / (2 * M) := by
    simpa only [dist_eq_norm] using hfosc x (qgCone_antitone x₀ k k γ (le_max_left m₁ m₂) hx)
      y (qgCone_antitone x₀ k k γ (le_max_left m₁ m₂) hy)
  have hdg : ‖g x - g y‖ < ε / (2 * M) := by
    simpa only [dist_eq_norm] using hgosc x (qgCone_antitone x₀ k k γ (le_max_right m₁ m₂) hx)
      y (qgCone_antitone x₀ k k γ (le_max_right m₁ m₂) hy)
  change dist (f x * g x) (f y * g y) < ε
  rw [dist_eq_norm, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by
    simp only [mul_sub, sub_mul, sub_add_sub_cancel]]
  have hle1 : ‖f x‖ * ‖g x - g y‖ < M * (ε / (2 * M)) :=
    (mul_le_mul_of_nonneg_right ((f.norm_coe_le_norm x).trans (by linarith [norm_nonneg g]))
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hdg hMpos)
  have hle2 : ‖f x - f y‖ * ‖g y‖ < (ε / (2 * M)) * M :=
    (mul_le_mul_of_nonneg_left ((g.norm_coe_le_norm y).trans (by linarith [norm_nonneg f]))
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hdf hMpos)
  have hsum := ((norm_add_le (f x * (g x - g y)) ((f x - f y) * g y)).trans
    (add_le_add (norm_mul_le (f x) (g x - g y)) (norm_mul_le (f x - f y) (g y)))).trans_lt
      (add_lt_add hle1 hle2)
  exact hsum.trans_eq (by have hMne : M ≠ 0 := hMpos.ne'; field_simp; ring)

theorem IsGeometricallySlowlyOscillating.star {E' : Type*} [SeminormedAddCommGroup E']
    [StarAddMonoid E'] [NormedStarGroup E'] {f : X →ᵇ E'}
    (hf : IsGeometricallySlowlyOscillating f) : IsGeometricallySlowlyOscillating (star f) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  ⟨CoarseSpace.IsHigsonFunction.star hf.1, hf.2.star⟩

theorem IsGeometricallySlowlyOscillating.comp_lipschitz {F : Type*} [PseudoMetricSpace F]
    {C : ℝ≥0} {g : E → F} (hg : LipschitzWith C g) {f : X →ᵇ E}
    (hf : IsGeometricallySlowlyOscillating f) : IsGeometricallySlowlyOscillating (f.comp g hg) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  ⟨CoarseSpace.IsHigsonFunction.comp hg hf.1, hf.2.lipschitzWith_comp hg⟩

/-- Uniform limit theorem for geometrically slowly oscillating functions. -/
theorem IsGeometricallySlowlyOscillating.tendstoUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → X →ᵇ E} {f : X →ᵇ E} (htend : TendstoUniformly (fun i x ↦ F i x) f l)
    (hF : ∀ᶠ i in l, IsGeometricallySlowlyOscillating (F i)) :
    IsGeometricallySlowlyOscillating f := by
  refine ⟨?_, HasVanishingConeVariation.uniformLimit htend (hF.mono fun _ h ↦ h.2)⟩
  let _ := CoarseSpace.ofPseudoMetricSpace X
  rw [CoarseSpace.isHigsonFunction_iff, CoarseSpace.hasVanishingVariation_def]
  intro E₀ hE₀ ε hε
  obtain ⟨i, hiF, hdist⟩ :=
    (hF.and ((Metric.tendstoUniformly_iff.mp htend) (ε / 3) (by positivity))).exists
  obtain ⟨K, hK, hosc⟩ := hiF.1 hE₀ (ε / 3) (by positivity)
  refine ⟨K, hK, fun {x y} hxy hnot ↦ ?_⟩
  linarith [dist_triangle4 (f x) (F i x) (F i y) (f y), dist_comm (F i y) (f y),
    hdist x, hdist y, hosc hxy hnot]

/-- The set of geometrically slowly oscillating functions is norm-closed in `X →ᵇ E`. -/
theorem IsGeometricallySlowlyOscillating.isClosed :
    IsClosed {f : X →ᵇ E | IsGeometricallySlowlyOscillating f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hf
  have htend : TendstoUniformly (fun n x ↦ u n x) f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_lim) ε hε
    filter_upwards [eventually_ge_atTop N] with n hn x
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)
  exact IsGeometricallySlowlyOscillating.tendstoUniformly htend (Eventually.of_forall hu_mem)

private lemma dist_base_ge_of_seg {x₀ : X} {k Q : ℝ} {n : ℕ} {p : ℕ → X}
    (hp : IsIntegralQuasiGeodesicSeg k Q n p) (hp1 : p 1 = x₀)
    {m i : ℕ} (hm : 1 ≤ m) (hmi : m ≤ i) (hin : i ≤ n) :
    k⁻¹ * ((m : ℝ) - 1) - Q ≤ dist x₀ (p i) := by
  have h1i : 1 ≤ i := hm.trans hmi
  have hlo := hp.le_dist le_rfl hp.one_le_len h1i hin
  rw [hp1, Nat.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr h1i))]
    at hlo
  have hmk : (m : ℝ) - 1 ≤ (i : ℝ) - 1 := by exact_mod_cast Nat.sub_le_sub_right hmi 1
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hmk (inv_nonneg.mpr hp.pos.le)) Q)
    hlo

private lemma exists_nat_cone_outside {x₀ : X} {k Q : ℝ} (hk : 1 ≤ k) (hQ : 0 ≤ Q)
    (g : ℕ → X) (R : ℝ) :
    ∃ m ≥ 1, ∀ p ∈ qgThread x₀ k Q g m, ∀ i : ℕ, m ≤ i → i ≤ p.1 → R < dist x₀ (p.2 i) := by
  obtain ⟨m, hmR⟩ := exists_nat_gt (k * (max R 0 + Q + 1) + 1)
  have hm1 : 1 ≤ m := Nat.one_le_cast.mp (by nlinarith [le_max_right R 0] : (1 : ℝ) ≤ m)
  refine ⟨m, hm1, fun p hp i hmi hip ↦ ?_⟩
  have hfan := (mem_qgFan_iff).mp ((mem_qgThread_iff).mp hp).1
  have hcone := dist_base_ge_of_seg hfan.1 hfan.2 hm1 hmi hip
  have hpos : 0 < k := zero_lt_one.trans_le hk
  have hlt := mul_lt_mul_of_pos_left (by linarith : k * (max R 0 + Q + 1) < (m : ℝ) - 1)
    (inv_pos.mpr hpos)
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hlt
  linarith [le_max_left R 0]

/-- Functions vanishing at coarse infinity have vanishing cone variation. -/
theorem vanishesAtCoarseInfinity_hasVanishingConeVariation {E' : Type*}
    [SeminormedAddCommGroup E'] {f : X →ᵇ E'}
    (hf : @CoarseSpace.VanishesAtCoarseInfinity X E' _ (CoarseSpace.ofPseudoMetricSpace X) _ f) :
    HasVanishingConeVariation (f : X → E') := by
  intro ε hε k hk x₀ g _ _
  obtain ⟨K, hK, hKε⟩ := (@CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos X E' _
    (CoarseSpace.ofPseudoMetricSpace X) _ f).mp hf (ε / 2) (half_pos hε)
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp
    ((CoarseSpace.isBounded_ofPseudoMetricSpace_iff (X := X)).mp hK)
  obtain ⟨m, hm1, hout⟩ := exists_nat_cone_outside hk (zero_le_one.trans hk) g R
  refine ⟨m, hm1, fun x hx y hy ↦ ?_⟩
  have houtside : ∀ z ∈ qgCone x₀ k k g m, z ∉ K := fun z hz hzK ↦ by
    obtain ⟨p, hp, rfl⟩ := (mem_qgCone_iff).mp hz
    have hgt := hout p hp p.1 ((mem_qgThread_iff).mp hp).2.1 le_rfl
    have hball : dist x₀ (p.2 p.1) ≤ R := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hKR hzK)
    linarith
  exact (dist_le_norm_add_norm (f x) (f y)).trans_lt
    ((add_lt_add (hKε x (houtside x hx)) (hKε y (houtside y hy))).trans_eq (add_halves ε))

/-- Every bounded continuous function vanishing at coarse infinity is geometrically slowly
oscillating. -/
theorem vanishesAtCoarseInfinity_isGeometricallySlowlyOscillating {E' : Type*}
    [SeminormedAddCommGroup E'] {f : X →ᵇ E'}
    (hf : @CoarseSpace.VanishesAtCoarseInfinity X E' _ (CoarseSpace.ofPseudoMetricSpace X) _ f) :
    IsGeometricallySlowlyOscillating f :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  ⟨CoarseSpace.VanishesAtCoarseInfinity.isHigsonFunction hf,
    vanishesAtCoarseInfinity_hasVanishingConeVariation hf⟩

/-- **Observation 3.2**: in an integrally quasi-geodesic space where bounded sets admit finite
covers of diameter `< M`, vanishing cone variation implies vanishing coarse variation at infinity.
-/
theorem hasVanishingVariation_of_hasVanishingConeVariation
    (M : ℝ) (hcov : ∀ S : Set X, Bornology.IsBounded S →
      ∃ 𝒰 : Finset (Set X), S ⊆ ⋃ U ∈ 𝒰, U ∧ ∀ U ∈ 𝒰, ∀ u ∈ U, ∀ v ∈ U, dist u v < M)
    (hX : IsIntegrallyQuasiGeodesic X) {f : X → E} (hf : HasVanishingConeVariation f) :
    @CoarseSpace.HasVanishingVariation X E (CoarseSpace.ofPseudoMetricSpace X) _ f := by
  let _ := CoarseSpace.ofPseudoMetricSpace X
  rw [CoarseSpace.hasVanishingVariation_def]
  intro E₀ hE₀ ε hε
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · exact ⟨∅, CoarseSpace.isBounded_empty, fun {x _} _ _ ↦ (hEmpty.false x).elim⟩
  obtain ⟨x₀⟩ := hNe
  obtain ⟨R, hR0, hER⟩ := (CoarseSpace.isControlled_ofPseudoMetricSpace_iff).mp hE₀
  obtain ⟨q, Q, hqQ⟩ := isIntegrallyQuasiGeodesic_iff.mp hX
  by_contra! hno
  have hbad : ∀ n : ℕ, ∃ x y : X, (x, y) ∈ E₀ ∧
      (x, y) ∉ Metric.closedBall x₀ (n : ℝ) ×ˢ Metric.closedBall x₀ (n : ℝ) ∧
      ε ≤ dist (f x) (f y) := fun n ↦ by
    simpa [not_forall] using hno (Metric.closedBall x₀ (n : ℝ))
      ((CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr Metric.isBounded_closedBall)
  choose x y hxyE hxyNot hxyDist using hbad
  choose len gseq hseg hstart hend using fun n ↦ hqQ.exists_seg x₀ (x n)
  let k₀ : ℝ := max q Q
  let M' : ℝ := max M (R + 1)
  have hx_tend : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + R)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdxy : dist (x n) (y n) ≤ R := hER (x n, y n) (hxyE n)
    have hout : (n : ℝ) < dist (x n) x₀ ∨ (n : ℝ) < dist (y n) x₀ := by
      by_contra! hb
      exact hxyNot n ⟨Metric.mem_closedBall.mpr hb.1, Metric.mem_closedBall.mpr hb.2⟩
    have hnR : B + R < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    rcases hout with hlt | hlt <;>
      linarith [dist_comm x₀ (x n), dist_comm x₀ (y n), dist_triangle x₀ (x n) (y n)]
  obtain ⟨g, φ, hseq, -, hg1, hray, hbd, _, _, hpenult, hlast, hthread⟩ := sequenceVsRayLemma
    (fun S hS ↦ let ⟨𝒰, hSU, hd⟩ := hcov S hS
      ⟨𝒰, hSU, fun U hU u hu v hv ↦ lt_of_lt_of_le (hd U hU u hu v hv) (le_max_left _ _)⟩)
    hx_tend (fun n ↦ lt_of_le_of_lt (hER (x n, y n) (hxyE n))
      (lt_of_lt_of_le (by linarith) (le_max_right M (R + 1))))
    (fun n ↦ (hseg n).mono (le_max_left q Q) (le_max_right q Q)) hstart hend
  let k : ℝ := k₀ + 2 * M' + 1 / k₀
  have hk0_ge1 : 1 ≤ k₀ := hqQ.one_le.trans (le_max_left q Q)
  have hM'0 : 0 ≤ M' := le_trans (by linarith) (le_max_right M (R + 1))
  have hk0_le : k₀ ≤ k :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg zero_le_two hM'0)) (by positivity)
  obtain ⟨m, hm1, hosc⟩ := hf ε hε k (hk0_ge1.trans hk0_le) x₀ g (hray.mono hk0_le le_rfl) hg1
  obtain ⟨N₁, hN₁⟩ := hthread m
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (((boundedlyApproachesWith_iff).mp hbd).2.1.eventually_ge_atTop (max 1 m))
  let n : ℕ := max N₁ N₂
  have hthr : (len (φ n) + 1, hseq n) ∈ qgThread x₀ k k g m :=
    qgThread_mono hk0_le le_rfl (hN₁ n (le_max_left N₁ N₂))
  have hm_le := (le_max_right 1 m).trans (hN₂ n (le_max_right N₁ N₂))
  exact (hxyDist (φ n)).not_gt (hosc (x (φ n)) ((mem_qgCone_iff_exists_index).mpr
    ⟨(len (φ n) + 1, hseq n), hthr, len (φ n), hm1.trans hm_le, hm_le, Nat.le_succ _,
      hpenult n⟩) (y (φ n)) ((mem_qgCone_iff).mpr ⟨(len (φ n) + 1, hseq n), hthr, hlast n⟩))

theorem hasVanishingVariation_of_hasVanishingConeVariation_proper [ProperSpace X]
    (hX : IsIntegrallyQuasiGeodesic X) {f : X → E} (hf : HasVanishingConeVariation f) :
    @CoarseSpace.HasVanishingVariation X E (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  hasVanishingVariation_of_hasVanishingConeVariation 1
    (fun _ hS ↦ exists_finset_cover_lt_of_properSpace zero_lt_one hS) hX hf

/-- **Example 3.3**: if `U ⊆ X` is coarsely clopen and `f : X → E` is constant on `U \ B` and on
`Uᶜ \ B` for some bounded set `B`, then `f` has vanishing cone variation. -/
theorem IsCoarselyClopen.hasVanishingConeVariation {U B : Set X}
    (hU : IsCoarselyClopen U) (hB : Bornology.IsBounded B) {f : X → E} {c₁ c₂ : E}
    (hfU : ∀ x ∈ U \ B, f x = c₁) (hfUc : ∀ x ∈ Uᶜ \ B, f x = c₂) :
    HasVanishingConeVariation f := by
  intro ε hε k hk x₀ g _ _
  obtain ⟨B₁, hB₁, hsep⟩ := (isCoarselyClopen_iff.mp hU) (2 * k)
  obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp (hB.union hB₁)
  obtain ⟨m, hm1, hout⟩ := exists_nat_cone_outside hk (zero_le_one.trans hk) g R
  have hnot_seg : ∀ p ∈ qgThread x₀ k k g m, ∀ i : ℕ, m ≤ i → i ≤ p.1 →
      p.2 i ∉ B ∪ B₁ := fun p hp i hmi hip hiBB₁ ↦ by
    have hgt := hout p hp i hmi hip
    have hball : dist x₀ (p.2 i) ≤ R := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hBR hiBB₁)
    linarith
  have hsame : ∀ p ∈ qgThread x₀ k k g m, p.2 p.1 ∈ U ↔ g m ∈ U := fun p hp ↦ by
    have hp_mem := (mem_qgThread_iff).mp hp
    have hfan := (mem_qgFan_iff).mp hp_mem.1
    have hstep : ∀ d : ℕ, m + d ≤ p.1 → (p.2 (m + d) ∈ U ↔ p.2 m ∈ U) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have hmd1 : m + d ≤ p.1 := by omega
        have hdist : dist (p.2 (m + d)) (p.2 (m + d + 1)) ≤ 2 * k := by
          have := hfan.1.dist_step_le (hm1.trans (by omega)) (by omega : m + d < p.1); linarith
        have hn1 := hnot_seg p hp (m + d) (by omega) hmd1
        have hn2 := hnot_seg p hp (m + d + 1) (by omega) hd
        have hiff : p.2 (m + d + 1) ∈ U ↔ p.2 (m + d) ∈ U := by
          constructor <;> intro hmem <;> by_contra hopp
          · linarith [hsep (p.2 (m + d + 1)) ⟨hmem, fun h ↦ hn2 (.inr h)⟩
              (p.2 (m + d)) ⟨hopp, fun h ↦ hn1 (.inr h)⟩, dist_comm (p.2 (m + d + 1)) (p.2 (m + d))]
          · linarith [hsep (p.2 (m + d)) ⟨hmem, fun h ↦ hn1 (.inr h)⟩
              (p.2 (m + d + 1)) ⟨hopp, fun h ↦ hn2 (.inr h)⟩]
        exact hiff.trans (ih hmd1)
    have hfin := hstep (p.1 - m) (by omega)
    rwa [Nat.add_sub_cancel' hp_mem.2.1, hp_mem.2.2 m hm1 le_rfl] at hfin
  refine ⟨m, hm1, fun x hx y hy ↦ ?_⟩
  obtain ⟨px, hpx, rfl⟩ := (mem_qgCone_iff).mp hx; obtain ⟨py, hpy, rfl⟩ := (mem_qgCone_iff).mp hy
  have hnx : px.2 px.1 ∉ B :=
    fun h ↦ hnot_seg px hpx px.1 ((mem_qgThread_iff).mp hpx).2.1 le_rfl (.inl h)
  have hny : py.2 py.1 ∉ B :=
    fun h ↦ hnot_seg py hpy py.1 ((mem_qgThread_iff).mp hpy).2.1 le_rfl (.inl h)
  by_cases hgm : g m ∈ U
  · simpa [hfU _ ⟨(hsame px hpx).mpr hgm, hnx⟩, hfU _ ⟨(hsame py hpy).mpr hgm, hny⟩]
  · simpa [hfUc _ ⟨fun h ↦ hgm ((hsame px hpx).mp h), hnx⟩,
      hfUc _ ⟨fun h ↦ hgm ((hsame py hpy).mp h), hny⟩]

/-- **Example 3.3 (bounded continuous form)**: if `U ⊆ X` is coarsely clopen and `f : X →ᵇ E` is
constant on `U \ B` and on `Uᶜ \ B` for some bounded `B`, then `f` is geometrically slowly
oscillating. -/
theorem isGeometricallySlowlyOscillating_of_eq_on_isCoarselyClopen {U B : Set X}
    (hU : IsCoarselyClopen U) (hB : Bornology.IsBounded B) {f : X →ᵇ E} {c₁ c₂ : E}
    (hfU : ∀ x ∈ U \ B, f x = c₁) (hfUc : ∀ x ∈ Uᶜ \ B, f x = c₂) :
    IsGeometricallySlowlyOscillating f := by
  refine ⟨?_, hU.hasVanishingConeVariation hB hfU hfUc⟩
  let _ := CoarseSpace.ofPseudoMetricSpace X
  rw [CoarseSpace.isHigsonFunction_iff, CoarseSpace.hasVanishingVariation_iff_notMem_and]
  intro E₀ hE₀ ε hε
  obtain ⟨R, -, hER⟩ := (CoarseSpace.isControlled_ofPseudoMetricSpace_iff).mp hE₀
  obtain ⟨B₁, hB₁, hsep⟩ := (isCoarselyClopen_iff.mp hU) R
  refine ⟨B ∪ B₁, (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr (hB.union hB₁),
    fun {x y} hxy ⟨hx, hy⟩ ↦ ?_⟩
  have hdist : dist x y ≤ R := hER (x, y) hxy
  by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
  · simpa [hfU x ⟨hxU, fun h ↦ hx (.inl h)⟩, hfU y ⟨hyU, fun h ↦ hy (.inl h)⟩]
  · exact absurd (hsep x ⟨hxU, fun h ↦ hx (.inr h)⟩ y ⟨hyU, fun h ↦ hy (.inr h)⟩)
      (not_lt_of_ge hdist)
  · exact absurd (hsep y ⟨hyU, fun h ↦ hy (.inr h)⟩ x ⟨hxU, fun h ↦ hx (.inr h)⟩)
      (not_lt_of_ge (dist_comm x y ▸ hdist))
  · simpa [hfUc x ⟨hxU, fun h ↦ hx (.inl h)⟩, hfUc y ⟨hyU, fun h ↦ hy (.inl h)⟩]

end GeometricallySlowlyOscillating

/-! ### 2. Subalgebras, closedness, and coarse vanishing ideals -/

section SubalgebrasAndIdeals

/-- The subalgebra of geometrically slowly oscillating bounded continuous functions `X →ᵇ 𝕜`. -/
def qgSubalgebra (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] : Subalgebra 𝕜 (X →ᵇ 𝕜) where
  carrier := {f | IsGeometricallySlowlyOscillating f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := IsGeometricallySlowlyOscillating.one
  add_mem' hf hg := hf.add hg
  zero_mem' := IsGeometricallySlowlyOscillating.zero
  algebraMap_mem' c := isGeometricallySlowlyOscillating_const ((algebraMap 𝕜 𝕜) c)

theorem qgSubalgebra_def (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] :
    (qgSubalgebra X 𝕜 : Set (X →ᵇ 𝕜)) = {f | IsGeometricallySlowlyOscillating f} := by rfl

@[simp, grind =] theorem mem_qgSubalgebra_iff {X 𝕜 : Type*} [PseudoMetricSpace X] [NormedField 𝕜]
    {f : X →ᵇ 𝕜} : f ∈ qgSubalgebra X 𝕜 ↔ IsGeometricallySlowlyOscillating f := Iff.rfl

instance isClosed_qgSubalgebra (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] :
    IsClosed (qgSubalgebra X 𝕜 : Set (X →ᵇ 𝕜)) := IsGeometricallySlowlyOscillating.isClosed

/-- The $*$-subalgebra of complex-valued geometrically slowly oscillating functions on `X`. -/
noncomputable def qgStarSubalgebra (X : Type*) [PseudoMetricSpace X] :
    StarSubalgebra ℂ (X →ᵇ ℂ) where
  __ := qgSubalgebra X ℂ
  star_mem' hf := hf.star

theorem qgStarSubalgebra_def (X : Type*) [PseudoMetricSpace X] :
    (qgStarSubalgebra X : Set (X →ᵇ ℂ)) = {f | IsGeometricallySlowlyOscillating f} := by rfl

@[simp, grind =] theorem mem_qgStarSubalgebra_iff {X : Type*} [PseudoMetricSpace X] {f : X →ᵇ ℂ} :
    f ∈ qgStarSubalgebra X ↔ IsGeometricallySlowlyOscillating f := Iff.rfl

@[simp] theorem qgStarSubalgebra_toSubalgebra (X : Type*) [PseudoMetricSpace X] :
    (qgStarSubalgebra X).toSubalgebra = qgSubalgebra X ℂ := by rfl

instance isClosed_qgStarSubalgebra (X : Type*) [PseudoMetricSpace X] :
    IsClosed (qgStarSubalgebra X : Set (X →ᵇ ℂ)) := IsGeometricallySlowlyOscillating.isClosed

theorem qgSubalgebra_le_higsonSubalgebra (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] :
    qgSubalgebra X 𝕜 ≤ @CoarseSpace.higsonSubalgebra X 𝕜 _ (CoarseSpace.ofPseudoMetricSpace X) _ :=
  fun _ hf ↦ hf.1

theorem qgStarSubalgebra_le_higsonStarSubalgebra (X : Type*) [PseudoMetricSpace X] :
    qgStarSubalgebra X ≤
      @CoarseSpace.higsonStarSubalgebra X _ (CoarseSpace.ofPseudoMetricSpace X) := fun _ hf ↦ hf.1

theorem coarseVanishingIdeal_subset_qgSubalgebra (X 𝕜 : Type*) [PseudoMetricSpace X]
    [NormedField 𝕜] :
    (@CoarseSpace.coarseVanishingIdeal X 𝕜 _ (CoarseSpace.ofPseudoMetricSpace X) _ :
        Set (X →ᵇ 𝕜)) ⊆ (qgSubalgebra X 𝕜 : Set (X →ᵇ 𝕜)) :=
  fun _ hf ↦ vanishesAtCoarseInfinity_isGeometricallySlowlyOscillating hf

theorem coarseVanishingIdeal_subset_qgStarSubalgebra (X : Type*) [PseudoMetricSpace X] :
    (@CoarseSpace.coarseVanishingIdeal X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _ :
        Set (X →ᵇ ℂ)) ⊆ (qgStarSubalgebra X : Set (X →ᵇ ℂ)) :=
  fun _ hf ↦ vanishesAtCoarseInfinity_isGeometricallySlowlyOscillating hf

/-- The norm-closed ideal of functions vanishing at coarse infinity in `Metric.qgSubalgebra X 𝕜`.
-/
def qgVanishingIdeal (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] :
    Ideal (qgSubalgebra X 𝕜) :=
  (@CoarseSpace.coarseVanishingIdeal X 𝕜 _ (CoarseSpace.ofPseudoMetricSpace X) _).comap
    (qgSubalgebra X 𝕜).val

theorem qgVanishingIdeal_def (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] :
    qgVanishingIdeal X 𝕜 =
      (@CoarseSpace.coarseVanishingIdeal X 𝕜 _ (CoarseSpace.ofPseudoMetricSpace X) _).comap
        (qgSubalgebra X 𝕜).val := by rfl

@[simp, grind =] theorem mem_qgVanishingIdeal_iff {X 𝕜 : Type*} [PseudoMetricSpace X]
    [NormedField 𝕜] {f : qgSubalgebra X 𝕜} :
    f ∈ qgVanishingIdeal X 𝕜 ↔
      @CoarseSpace.VanishesAtCoarseInfinity X 𝕜 _ (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  Iff.rfl

instance isClosed_qgVanishingIdeal (X 𝕜 : Type*) [PseudoMetricSpace X] [NormedField 𝕜] :
    IsClosed (qgVanishingIdeal X 𝕜 : Set (qgSubalgebra X 𝕜)) :=
  (@CoarseSpace.isClosed_coarseVanishingIdeal X 𝕜 _
    (CoarseSpace.ofPseudoMetricSpace X) _).preimage continuous_subtype_val

/-- The norm-closed $*$-invariant ideal of functions vanishing at coarse infinity inside
`Metric.qgStarSubalgebra X`. -/
noncomputable def qgStarVanishingIdeal (X : Type*) [PseudoMetricSpace X] :
    Ideal (qgStarSubalgebra X) :=
  (@CoarseSpace.coarseVanishingIdeal X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _).comap
    (qgStarSubalgebra X).subtype

theorem qgStarVanishingIdeal_def (X : Type*) [PseudoMetricSpace X] :
    qgStarVanishingIdeal X =
      (@CoarseSpace.coarseVanishingIdeal X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _).comap
        (qgStarSubalgebra X).subtype := by rfl

@[simp, grind =] theorem mem_qgStarVanishingIdeal_iff {X : Type*} [PseudoMetricSpace X]
    {f : qgStarSubalgebra X} :
    f ∈ qgStarVanishingIdeal X ↔
      @CoarseSpace.VanishesAtCoarseInfinity X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  Iff.rfl

instance isClosed_qgStarVanishingIdeal (X : Type*) [PseudoMetricSpace X] :
    IsClosed (qgStarVanishingIdeal X : Set (qgStarSubalgebra X)) :=
  (@CoarseSpace.isClosed_coarseVanishingIdeal X ℂ _
    (CoarseSpace.ofPseudoMetricSpace X) _).preimage continuous_subtype_val

theorem star_mem_qgStarVanishingIdeal {X : Type*} [PseudoMetricSpace X] {f : qgStarSubalgebra X}
    (hf : f ∈ qgStarVanishingIdeal X) : star f ∈ qgStarVanishingIdeal X :=
  @CoarseSpace.VanishesAtCoarseInfinity.star X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _ _ _ f hf

end SubalgebrasAndIdeals

/-! ### 3. Quasi-geodesic compactification, boundary, and functoriality -/

section Compactification

/-- The **quasi-geodesic compactification** `GelfandCompactification (qgStarSubalgebra X)`. -/
abbrev QuasiGeodesicCompactification (X : Type u) [PseudoMetricSpace X] : Type u :=
  TopologicalSpace.GelfandCompactification (qgStarSubalgebra X)

/-- The canonical evaluation unit map `X → QuasiGeodesicCompactification X`. -/
noncomputable def qgUnit {X : Type u} [PseudoMetricSpace X] (x : X) :
    QuasiGeodesicCompactification X := TopologicalSpace.gelfandUnit (qgStarSubalgebra X) x

theorem qgUnit_def (X : Type u) [PseudoMetricSpace X] :
    (qgUnit : X → QuasiGeodesicCompactification X) =
      TopologicalSpace.gelfandUnit (qgStarSubalgebra X) := by rfl

theorem qgUnit_apply {X : Type u} [PseudoMetricSpace X] (x : X) :
    qgUnit x = TopologicalSpace.gelfandUnit (qgStarSubalgebra X) x := by rfl

@[simp, grind =] theorem qgUnit_apply_apply {X : Type u} [PseudoMetricSpace X] (x : X)
    (f : qgStarSubalgebra X) : qgUnit x f = (f : X →ᵇ ℂ) x :=
  TopologicalSpace.gelfandUnit_apply_apply (qgStarSubalgebra X) x f

@[continuity, fun_prop] theorem continuous_qgUnit (X : Type u) [PseudoMetricSpace X] :
    Continuous (qgUnit (X := X)) := TopologicalSpace.continuous_gelfandUnit (qgStarSubalgebra X)

theorem denseRange_qgUnit (X : Type u) [PseudoMetricSpace X] : DenseRange (qgUnit (X := X)) :=
  TopologicalSpace.denseRange_gelfandUnit (qgStarSubalgebra X)

/-- The Gelfand extension isomorphism
`qgStarSubalgebra X ≃⋆ₐ[ℂ] C(QuasiGeodesicCompactification X, ℂ)`. -/
noncomputable def qgExtension {X : Type u} [PseudoMetricSpace X] :
    qgStarSubalgebra X ≃⋆ₐ[ℂ] C(QuasiGeodesicCompactification X, ℂ) :=
  TopologicalSpace.gelfandExtension (qgStarSubalgebra X)

theorem qgExtension_def (X : Type u) [PseudoMetricSpace X] :
    (qgExtension : qgStarSubalgebra X ≃⋆ₐ[ℂ] C(QuasiGeodesicCompactification X, ℂ)) =
      TopologicalSpace.gelfandExtension (qgStarSubalgebra X) := by rfl

@[simp, grind =] theorem qgExtension_apply {X : Type u} [PseudoMetricSpace X]
    (f : qgStarSubalgebra X) (ω : QuasiGeodesicCompactification X) :
    qgExtension f ω = ω f := TopologicalSpace.gelfandExtension_apply (qgStarSubalgebra X) f ω

@[grind =] theorem qgExtension_qgUnit {X : Type u} [PseudoMetricSpace X] (f : qgStarSubalgebra X)
    (x : X) : qgExtension f (qgUnit x) = (f : X →ᵇ ℂ) x :=
  TopologicalSpace.gelfandExtension_gelfandUnit (qgStarSubalgebra X) f x

theorem qgExtension_comp_qgUnit {X : Type u} [PseudoMetricSpace X] (f : qgStarSubalgebra X) :
    (qgExtension f : QuasiGeodesicCompactification X → ℂ) ∘ qgUnit = (f : X →ᵇ ℂ) :=
  TopologicalSpace.gelfandExtension_comp_gelfandUnit (qgStarSubalgebra X) f

theorem eq_qgExtension_of_comp_qgUnit {X : Type u} [PseudoMetricSpace X] {f : qgStarSubalgebra X}
    {g : C(QuasiGeodesicCompactification X, ℂ)}
    (h : (g : QuasiGeodesicCompactification X → ℂ) ∘ qgUnit = (f : X →ᵇ ℂ)) :
    g = qgExtension f := TopologicalSpace.eq_gelfandExtension_of_comp_gelfandUnit h

theorem mem_qgStarSubalgebra_iff_exists_continuous_extension {X : Type u} [PseudoMetricSpace X]
    (f : X →ᵇ ℂ) :
    f ∈ qgStarSubalgebra X ↔ ∃ g : C(QuasiGeodesicCompactification X, ℂ),
      (g : QuasiGeodesicCompactification X → ℂ) ∘ qgUnit = f :=
  TopologicalSpace.mem_iff_exists_continuous_extension (qgStarSubalgebra X) f

/-- The **quasi-geodesic boundary** of `X`, defined as `gelfandRemainder (qgStarSubalgebra X)`. -/
noncomputable def quasiGeodesicBoundary (X : Type u) [PseudoMetricSpace X] :
    Set (QuasiGeodesicCompactification X) :=
  TopologicalSpace.gelfandRemainder (qgStarSubalgebra X)

theorem quasiGeodesicBoundary_def (X : Type u) [PseudoMetricSpace X] :
    quasiGeodesicBoundary X = TopologicalSpace.gelfandRemainder (qgStarSubalgebra X) := by rfl

@[simp, grind =] theorem mem_quasiGeodesicBoundary_iff {X : Type u} [PseudoMetricSpace X]
    {ω : QuasiGeodesicCompactification X} :
    ω ∈ quasiGeodesicBoundary X ↔ ω ∉ Set.range (qgUnit (X := X)) :=
  TopologicalSpace.mem_gelfandRemainder_iff (qgStarSubalgebra X)

theorem qgUnit_notMem_quasiGeodesicBoundary {X : Type u} [PseudoMetricSpace X] (x : X) :
    qgUnit x ∉ quasiGeodesicBoundary X :=
  TopologicalSpace.gelfandUnit_notMem_gelfandRemainder (qgStarSubalgebra X) x

/-- On a proper metric space, `Metric.qgUnit` is a Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_qgUnit {X : Type u} [MetricSpace X] [ProperSpace X] :
    IsHausdorffCompactification (qgUnit (X := X)) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  have _ := CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace X
  TopologicalSpace.isHausdorffCompactification_gelfandUnit_of_coarseVanishingIdeal
    (qgStarSubalgebra X) (coarseVanishingIdeal_subset_qgStarSubalgebra X)

/-- The quasi-geodesic compactification bundled as a `TopologicalSpace.HausdorffCompactification
X` when `X` is a proper metric space. -/
noncomputable def qgHausdorffCompactification (X : Type u) [MetricSpace X] [ProperSpace X] :
    TopologicalSpace.HausdorffCompactification X :=
  (isHausdorffCompactification_qgUnit (X := X)).toHausdorffCompactification

theorem qgHausdorffCompactification_def (X : Type u) [MetricSpace X] [ProperSpace X] :
    qgHausdorffCompactification X =
      (isHausdorffCompactification_qgUnit (X := X)).toHausdorffCompactification := by rfl

/-- Canonical homeomorphism between `Metric.qgHausdorffCompactification X` and
`Metric.QuasiGeodesicCompactification X`. -/
noncomputable def qgHausdorffCompactificationHomeomorph (X : Type u) [MetricSpace X]
    [ProperSpace X] : qgHausdorffCompactification X ≃ₜ QuasiGeodesicCompactification X :=
  (isHausdorffCompactification_qgUnit (X := X)).toHausdorffCompactificationHomeomorph

section ProperBoundary

variable {X : Type u} [MetricSpace X] [ProperSpace X]

@[simp, grind =] theorem qgHausdorffCompactificationHomeomorph_emb (x : X) :
    qgHausdorffCompactificationHomeomorph X ((qgHausdorffCompactification X).emb x) = qgUnit x :=
  (isHausdorffCompactification_qgUnit (X := X)).toHausdorffCompactificationHomeomorph_emb x

theorem isOpen_range_qgUnit : IsOpen (Set.range (qgUnit (X := X))) :=
  (isHausdorffCompactification_qgUnit (X := X)).isOpen_range_iff_locallyCompactSpace.mpr
    inferInstance

theorem isClosed_quasiGeodesicBoundary : IsClosed (quasiGeodesicBoundary X) := by
  rw [quasiGeodesicBoundary_def, TopologicalSpace.gelfandRemainder_def,
    TopologicalSpace.compactificationRemainder_def]
  exact isOpen_range_qgUnit.isClosed_compl

theorem isCompact_quasiGeodesicBoundary : IsCompact (quasiGeodesicBoundary X) :=
  isClosed_quasiGeodesicBoundary.isCompact

theorem vanishesAtCoarseInfinity_iff_eq_zero_on_quasiGeodesicBoundary (f : qgStarSubalgebra X) :
    @CoarseSpace.VanishesAtCoarseInfinity X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _ f ↔
      ∀ ω ∈ quasiGeodesicBoundary X, qgExtension f ω = 0 :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  have _ := CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace X
  TopologicalSpace.vanishesAtCoarseInfinity_iff_eq_zero_on_gelfandRemainder
    (qgStarSubalgebra X) (coarseVanishingIdeal_subset_qgStarSubalgebra X) f

end ProperBoundary

section QuasiIsometricPullback

theorem HasVanishingConeVariation.comp_isQuasiIsometricEmbedding {X Y E : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace E] {L C : ℝ} {φ : X → Y}
    (hφ : IsQuasiIsometricEmbedding L C φ) {f : Y → E} (hf : HasVanishingConeVariation f) :
    HasVanishingConeVariation (f ∘ φ) := by
  intro ε hε k hk x₀ g hg hg1
  let k' : ℝ := L * k + C
  have hk_le : L * k ≤ k' := by dsimp only [k']; linarith [hφ.nonneg]
  obtain ⟨m, hm1, hosc⟩ := hf ε hε k' ((one_le_mul_of_one_le_of_one_le hφ.one_le hk).trans hk_le)
    (φ x₀) (φ ∘ g) ((hg.comp_isQuasiIsometricEmbedding hφ).mono hk_le le_rfl) (by simp [hg1])
  have hmap : ∀ z ∈ qgCone x₀ k k g m, φ z ∈ qgCone (φ x₀) k' k' (φ ∘ g) m := fun z hz ↦ by
    obtain ⟨p, hp, rfl⟩ := (mem_qgCone_iff).mp hz
    have hp_mem := (mem_qgThread_iff).mp hp
    have hfan := (mem_qgFan_iff).mp hp_mem.1
    exact (mem_qgCone_iff).mpr ⟨(p.1, φ ∘ p.2), (mem_qgThread_iff).mpr ⟨(mem_qgFan_iff).mpr
      ⟨(hfan.1.comp_isQuasiIsometricEmbedding hφ).mono hk_le le_rfl, by simp [hfan.2]⟩,
      hp_mem.2.1, fun i hi1 him ↦ by simp [hp_mem.2.2 i hi1 him]⟩, rfl⟩
  exact ⟨m, hm1, fun x hx y hy ↦ hosc (φ x) (hmap x hx) (φ y) (hmap y hy)⟩

theorem IsGeometricallySlowlyOscillating.comp_isQuasiIsometricEmbedding {X Y E : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace E] {L C : ℝ} (φ : C(X, Y))
    (hφ : IsQuasiIsometricEmbedding L C φ) {f : Y →ᵇ E}
    (hf : IsGeometricallySlowlyOscillating f) :
    IsGeometricallySlowlyOscillating (f.compContinuous φ) :=
  let _ := CoarseSpace.ofPseudoMetricSpace X
  let _ := CoarseSpace.ofPseudoMetricSpace Y
  ⟨CoarseSpace.IsHigsonFunction.comp_continuous_isCoarseMap hf.1 φ.continuous hφ.isCoarseMap,
    hf.2.comp_isQuasiIsometricEmbedding hφ⟩

section PullbackMap

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ}
  (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L C φ)

/-- Unital $C^*$-algebra pullback `qgStarSubalgebra Y →⋆ₐ[ℂ] qgStarSubalgebra X`. -/
noncomputable def qgPullbackStarAlgHom : qgStarSubalgebra Y →⋆ₐ[ℂ] qgStarSubalgebra X :=
  TopologicalSpace.gelfandPullbackStarAlgHom (qgStarSubalgebra X) (qgStarSubalgebra Y) φ
    fun _ hg ↦ mem_qgStarSubalgebra_iff.mpr
      (IsGeometricallySlowlyOscillating.comp_isQuasiIsometricEmbedding φ hφ
        (mem_qgStarSubalgebra_iff.mp hg))

theorem qgPullbackStarAlgHom_def (g : qgStarSubalgebra Y) :
    (qgPullbackStarAlgHom φ hφ g : X →ᵇ ℂ) = (g : Y →ᵇ ℂ).compContinuous φ :=
  TopologicalSpace.gelfandPullbackStarAlgHom_def (qgStarSubalgebra X) (qgStarSubalgebra Y) φ _ g

@[simp, grind =] theorem coe_qgPullbackStarAlgHom_apply (g : qgStarSubalgebra Y) (x : X) :
    (qgPullbackStarAlgHom φ hφ g : X →ᵇ ℂ) x = (g : Y →ᵇ ℂ) (φ x) :=
  TopologicalSpace.gelfandPullbackStarAlgHom_apply_apply (qgStarSubalgebra X)
    (qgStarSubalgebra Y) φ _ g x

/-- Functorial continuous map `C(QuasiGeodesicCompactification X, QuasiGeodesicCompactification Y)`
induced by a continuous quasi-isometric embedding `φ : C(X, Y)`. -/
noncomputable def qgCompactificationMap :
    C(QuasiGeodesicCompactification X, QuasiGeodesicCompactification Y) :=
  TopologicalSpace.gelfandCompactificationMap (qgStarSubalgebra X) (qgStarSubalgebra Y) φ
    fun _ hg ↦ mem_qgStarSubalgebra_iff.mpr
      (IsGeometricallySlowlyOscillating.comp_isQuasiIsometricEmbedding φ hφ
        (mem_qgStarSubalgebra_iff.mp hg))

theorem qgCompactificationMap_def :
    qgCompactificationMap φ hφ =
      TopologicalSpace.gelfandCompactificationMap (qgStarSubalgebra X) (qgStarSubalgebra Y) φ
        fun _ hg ↦ mem_qgStarSubalgebra_iff.mpr
          (IsGeometricallySlowlyOscillating.comp_isQuasiIsometricEmbedding φ hφ
            (mem_qgStarSubalgebra_iff.mp hg)) := by rfl

@[simp, grind =] theorem qgCompactificationMap_apply_apply (ω : QuasiGeodesicCompactification X)
    (g : qgStarSubalgebra Y) :
    qgCompactificationMap φ hφ ω g = ω (qgPullbackStarAlgHom φ hφ g) :=
  TopologicalSpace.gelfandCompactificationMap_apply_apply (qgStarSubalgebra X)
    (qgStarSubalgebra Y) φ _ ω g

@[simp, grind =] theorem qgCompactificationMap_qgUnit (x : X) :
    qgCompactificationMap φ hφ (qgUnit x) = qgUnit (φ x) := by ext g; simp

end PullbackMap

@[simp] theorem qgCompactificationMap_id {X : Type u} [PseudoMetricSpace X] :
    qgCompactificationMap (ContinuousMap.id X) isometry_id.isQuasiIsometricEmbedding =
      ContinuousMap.id (QuasiGeodesicCompactification X) :=
  TopologicalSpace.gelfandCompactificationMap_id (qgStarSubalgebra X)

theorem qgCompactificationMap_comp {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {L₁ C₁ L₂ C₂ : ℝ}
    (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L₁ C₁ φ)
    (ψ : C(Y, Z)) (hψ : IsQuasiIsometricEmbedding L₂ C₂ ψ) :
    qgCompactificationMap (ψ.comp φ) (hψ.comp hφ) =
      (qgCompactificationMap ψ hψ).comp (qgCompactificationMap φ hφ) :=
  TopologicalSpace.gelfandCompactificationMap_comp (qgStarSubalgebra X) (qgStarSubalgebra Y)
    (qgStarSubalgebra Z) φ ψ _ _ _

/-- On proper metric spaces, `Metric.qgCompactificationMap` maps boundary to boundary. -/
theorem qgCompactificationMap_mapsTo_quasiGeodesicBoundary {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] {L C : ℝ} (φ : C(X, Y))
    (hφ : IsQuasiIsometricEmbedding L C φ) :
    Set.MapsTo (qgCompactificationMap φ hφ) (quasiGeodesicBoundary X)
      (quasiGeodesicBoundary Y) := by
  intro ω hω
  rw [mem_quasiGeodesicBoundary_iff]
  rintro ⟨y₀, hy₀⟩
  let _ := CoarseSpace.ofPseudoMetricSpace X
  let _ := CoarseSpace.ofPseudoMetricSpace Y
  have _ := CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace Y
  obtain ⟨θ, hθ_van, _, hθy₀, _, _⟩ :=
    CoarseSpace.exists_vanishesAtCoarseInfinity_one_zero_complex
      isCompact_singleton isOpen_univ (Set.subset_univ {y₀})
  let θ_qg : qgStarSubalgebra Y := ⟨θ, coarseVanishingIdeal_subset_qgStarSubalgebra Y hθ_van⟩
  have hpb_van : @CoarseSpace.VanishesAtCoarseInfinity X ℂ _
      (CoarseSpace.ofPseudoMetricSpace X) _ (qgPullbackStarAlgHom φ hφ θ_qg : X →ᵇ ℂ) := by
    rw [qgPullbackStarAlgHom_def]
    exact @CoarseSpace.VanishesAtCoarseInfinity.comp_continuous_isCoarselyProper X Y ℂ _
      (CoarseSpace.ofPseudoMetricSpace X) _ (CoarseSpace.ofPseudoMetricSpace Y) _ _ hθ_van
      φ φ.continuous hφ.isCoarseMap.isCoarselyProper
  have hzero : ω (qgPullbackStarAlgHom φ hφ θ_qg) = 0 := by
    rw [← qgExtension_apply]
    exact (vanishesAtCoarseInfinity_iff_eq_zero_on_quasiGeodesicBoundary
      (qgPullbackStarAlgHom φ hφ θ_qg)).mp hpb_van ω hω
  have hone : ω (qgPullbackStarAlgHom φ hφ θ_qg) = 1 := by
    rw [← qgCompactificationMap_apply_apply φ hφ ω θ_qg, ← hy₀, qgUnit_apply_apply]
    exact hθy₀ y₀ (Set.mem_singleton y₀)
  exact one_ne_zero (hone.symm.trans hzero)

end QuasiIsometricPullback

end Compactification

/-! ### 4. Ray convergence, limit characters, and boundary identification -/

section RayLimits

variable {X : Type u} [PseudoMetricSpace X]

theorem HasVanishingConeVariation.cauchySeq_comp {E : Type*} [PseudoMetricSpace E]
    {k Q : ℝ} {g : ℕ → X} (hg : IsIntegralQuasiGeodesicRay k Q g)
    {f : X → E} (hf : HasVanishingConeVariation f) : CauchySeq (fun n ↦ f (g n)) := by
  let k' : ℝ := max k Q
  have hray' : IsIntegralQuasiGeodesicRay k' k' g := hg.mono (le_max_left k Q) (le_max_right k Q)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm1, hosc⟩ := hf ε hε k' (hg.one_le.trans (le_max_left k Q)) (g 1) g hray' rfl
  exact ⟨m, fun i hi j hj ↦
    hosc (g i) (hray'.mem_qgCone rfl hm1 hi) (g j) (hray'.mem_qgCone rfl hm1 hj)⟩

theorem cauchySeq_comp_integralQuasiGeodesicRay {k Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay k Q g) (f : qgStarSubalgebra X) :
    CauchySeq (fun n ↦ (f : X →ᵇ ℂ) (g n)) := f.2.2.cauchySeq_comp hg

theorem tendsto_comp_integralQuasiGeodesicRay {k Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay k Q g) (f : qgStarSubalgebra X) :
    Tendsto (fun n ↦ (f : X →ᵇ ℂ) (g n)) atTop
      (𝓝 (limUnder atTop fun n ↦ (f : X →ᵇ ℂ) (g n))) :=
  (cauchySeq_comp_integralQuasiGeodesicRay hg f).tendsto_limUnder

/-- The canonical limit character `Metric.qgRayLimit hg` in `QuasiGeodesicCompactification X`
associated with an integral quasi-geodesic ray `g`, sending `f` to `lim_{n → ∞} f(g(n))`. -/
noncomputable def qgRayLimit {k Q : ℝ} {g : ℕ → X} (hg : IsIntegralQuasiGeodesicRay k Q g) :
    QuasiGeodesicCompactification X :=
  let hc := fun f ↦ tendsto_comp_integralQuasiGeodesicRay hg f
  let φ₀ : qgStarSubalgebra X →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ limUnder atTop fun n ↦ (f : X →ᵇ ℂ) (g n)
      map_add' := fun f₁ f₂ ↦ tendsto_nhds_unique (hc (f₁ + f₂)) ((hc f₁).add (hc f₂))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hc (c • f)) ((hc f).const_smul c) }
  let φCLM : qgStarSubalgebra X →L[ℂ] ℂ := φ₀.mkContinuous 1 fun f ↦ (one_mul ‖f‖).symm ▸
    le_of_tendsto (hc f).norm (Eventually.of_forall fun n ↦ (f : X →ᵇ ℂ).norm_coe_le_norm (g n))
  ⟨StrongDual.toWeakDual φCLM, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨tendsto_nhds_unique (hc 1) (by simp),
      fun f₁ f₂ ↦ tendsto_nhds_unique (hc (f₁ * f₂)) ((hc f₁).mul (hc f₂))⟩⟩

@[simp, grind =] theorem qgRayLimit_apply {k Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay k Q g) (f : qgStarSubalgebra X) :
    qgRayLimit hg f = limUnder atTop fun n ↦ (f : X →ᵇ ℂ) (g n) := by rfl

@[grind =] theorem qgExtension_qgRayLimit {k Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay k Q g) (f : qgStarSubalgebra X) :
    qgExtension f (qgRayLimit hg) = limUnder atTop fun n ↦ (f : X →ᵇ ℂ) (g n) := by
  rw [qgExtension_apply, qgRayLimit_apply]

theorem tendsto_eval_qgRayLimit {k Q : ℝ} {g : ℕ → X} (hg : IsIntegralQuasiGeodesicRay k Q g)
    (f : qgStarSubalgebra X) :
    Tendsto (fun n ↦ (f : X →ᵇ ℂ) (g n)) atTop (𝓝 (qgExtension f (qgRayLimit hg))) := by
  rw [qgExtension_qgRayLimit]; exact tendsto_comp_integralQuasiGeodesicRay hg f

theorem tendsto_qgUnit_qgRayLimit {k Q : ℝ} {g : ℕ → X} (hg : IsIntegralQuasiGeodesicRay k Q g) :
    Tendsto (fun n ↦ qgUnit (g n)) atTop (𝓝 (qgRayLimit hg)) := by
  rw [tendsto_subtype_rng, tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f
  change Tendsto (fun n ↦ qgUnit (g n) f) atTop (𝓝 (qgRayLimit hg f))
  simp only [qgUnit_apply_apply, qgRayLimit_apply]
  exact tendsto_comp_integralQuasiGeodesicRay hg f

theorem eq_qgRayLimit_of_tendsto_qgUnit {k Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay k Q g) {ω : QuasiGeodesicCompactification X}
    (hω : Tendsto (fun n ↦ qgUnit (g n)) atTop (𝓝 ω)) : ω = qgRayLimit hg :=
  tendsto_nhds_unique hω (tendsto_qgUnit_qgRayLimit hg)

theorem qgRayLimit_mem_quasiGeodesicBoundary {k Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay k Q g) : qgRayLimit hg ∈ quasiGeodesicBoundary X := by
  rw [mem_quasiGeodesicBoundary_iff]
  rintro ⟨x₀, hx₀⟩
  let θ : X →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ((max (1 - dist x₀ x) 0 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_const.dist continuous_id)).max continuous_const))
    1 fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self 1 dist_nonneg) zero_le_one
  have hθ_van : @CoarseSpace.VanishesAtCoarseInfinity X ℂ _
      (CoarseSpace.ofPseudoMetricSpace X) _ θ := by
    let _ := CoarseSpace.ofPseudoMetricSpace X
    rw [CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos]
    refine fun ε hε ↦ ⟨Metric.closedBall x₀ 1,
      (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr Metric.isBounded_closedBall,
      fun x hx ↦ ?_⟩
    have hgt : 1 < dist x₀ x := by rw [Metric.mem_closedBall, dist_comm] at hx; linarith
    change ‖((max (1 - dist x₀ x) 0 : ℝ) : ℂ)‖ < ε
    rwa [max_eq_right (by linarith), Complex.ofReal_zero, norm_zero]
  let θ_qg : qgStarSubalgebra X := ⟨θ, coarseVanishingIdeal_subset_qgStarSubalgebra X hθ_van⟩
  have hone : qgRayLimit hg θ_qg = 1 := by
    rw [← hx₀, qgUnit_apply_apply]; change ((max (1 - dist x₀ x₀) 0 : ℝ) : ℂ) = 1; simp [dist_self]
  have hzero : Tendsto (fun n ↦ (θ_qg : X →ᵇ ℂ) (g n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (((hg.tendsto_dist_atTop x₀).eventually_gt_atTop 1).mono fun n hn ↦ by
      change (0 : ℂ) = ((max (1 - dist x₀ (g n)) 0 : ℝ) : ℂ)
      rw [max_eq_right (by linarith), Complex.ofReal_zero])
  have hlim : qgRayLimit hg θ_qg = 0 := by
    rw [← qgExtension_apply]; exact tendsto_nhds_unique (tendsto_eval_qgRayLimit hg θ_qg) hzero
  exact one_ne_zero (hone.symm.trans hlim)

private lemma dist_bounds_of_approx_seg {k C : ℝ} {L : ℕ} {f h : ℕ → X} (hC : 0 ≤ C)
    (hf : IsIntegralQuasiGeodesicSeg k k L f) (happrox : ∀ i ∈ Icc 1 L, dist (h i) (f i) ≤ C) :
    IsIntegralQuasiGeodesicSeg k (k + 2 * C) L h := by
  rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
  refine ⟨hf.one_le_len, hf.one_le, by linarith [hf.nonneg], fun i hi j hj ↦ ?_⟩
  have hlo := hf.le_dist hi.1 hi.2 hj.1 hj.2; have hhi := hf.dist_le hi.1 hi.2 hj.1 hj.2
  have h1 := dist_triangle4 (h i) (f i) (f j) (h j)
  have h2 := dist_triangle4 (f i) (h i) (h j) (f j)
  have hai := happrox i hi; have haj := happrox j hj
  exact ⟨by linarith [dist_comm (f i) (h i), dist_comm (h j) (f j)],
    by linarith [dist_comm (h j) (f j)]⟩

/-- **Bounded approach convergence (explicit constant)**: if `(k, k)`-segments `gseq n` of
lengths `len n → ∞` boundedly approach `g` with constant `C > 0`, then `qgUnit (gseq n (len n))`
converges to `qgRayLimit` of `g`. -/
theorem BoundedlyApproachesWith.tendsto_qgRayLimit {k C : ℝ} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    {g : ℕ → X} (h : BoundedlyApproachesWith k C gseq len g) {k' Q' : ℝ}
    (hg : IsIntegralQuasiGeodesicRay k' Q' g) :
    Tendsto (fun n ↦ qgUnit (gseq n (len n))) atTop (𝓝 (qgRayLimit hg)) := by
  rw [tendsto_subtype_rng, tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f
  change Tendsto (fun n ↦ qgUnit (gseq n (len n)) f) atTop (𝓝 (qgRayLimit hg f))
  simp only [qgUnit_apply_apply]; rw [Metric.tendsto_atTop]; intro ε hε
  rw [boundedlyApproachesWith_iff] at h; rcases h with ⟨hC, hlen, hseg, hbd⟩
  have hkC_le : k ≤ k + 2 * C := by linarith
  have hray_kC : IsIntegralQuasiGeodesicRay (k + 2 * C) (k + 2 * C) g :=
    (BoundedlyApproachesWith.isIntegralQuasiGeodesicRay
      ((boundedlyApproachesWith_iff).mpr ⟨hC, hlen, hseg, hbd⟩)).mono hkC_le le_rfl
  obtain ⟨m, hm1, hosc⟩ :=
    f.2.2 (ε / 3) (by positivity) (k + 2 * C) ((hseg 0).one_le.trans hkC_le) (g 1) g hray_kC rfl
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_eval_qgRayLimit hg f)) (ε / 3) (by positivity)
  have hj_close : dist ((f : X →ᵇ ℂ) (g (max N m))) (qgRayLimit hg f) < ε / 3 := by
    rw [← qgExtension_apply]; exact hN (max N m) (le_max_left N m)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlen.eventually_ge_atTop (m + 1))
  obtain ⟨N₂, hN₂⟩ := hbd m hm1
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let hn_seq : ℕ → X := fun i ↦ if i ≤ m then g i else gseq n i
  have happrox : ∀ i ∈ Icc 1 (len n), dist (hn_seq i) (gseq n i) ≤ C := fun i hi ↦ by
    dsimp only [hn_seq]; split_ifs with him
    · rw [dist_comm]; exact (hN₂ n ((le_max_right N₁ N₂).trans hn) i hi.1 him).le
    · rw [dist_self]; exact hC.le
  have hgn_cone : gseq n (len n) ∈ qgCone (g 1) (k + 2 * C) (k + 2 * C) g m :=
    (mem_qgCone_iff).mpr ⟨(len n, hn_seq), (mem_qgThread_iff).mpr
      ⟨(mem_qgFan_iff).mpr ⟨(dist_bounds_of_approx_seg hC.le (hseg n) happrox).mono hkC_le le_rfl,
        by simp [hn_seq, hm1]⟩, Nat.le_of_succ_le (hN₁ n ((le_max_left N₁ N₂).trans hn)),
        fun i _ him ↦ by simp [hn_seq, him]⟩,
      by simp [hn_seq, show ¬ (len n ≤ m) by have := hN₁ n ((le_max_left N₁ N₂).trans hn); omega]⟩
  linarith [dist_triangle ((f : X →ᵇ ℂ) (gseq n (len n))) ((f : X →ᵇ ℂ) (g (max N m)))
    (qgRayLimit hg f), hosc _ hgn_cone _ (hray_kC.mem_qgCone rfl hm1 (le_max_right N m))]

/-- **Bounded approach convergence**: if `(k, k)`-segments `gseq n` of lengths `len n → ∞`
boundedly approach `g`, then `qgUnit (gseq n (len n))` converges to `qgRayLimit` of `g`. -/
theorem BoundedlyApproaches.tendsto_qgRayLimit {k : ℝ} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    {g : ℕ → X} (h : BoundedlyApproaches k gseq len g) {k' Q' : ℝ}
    (hg : IsIntegralQuasiGeodesicRay k' Q' g) :
    Tendsto (fun n ↦ qgUnit (gseq n (len n))) atTop (𝓝 (qgRayLimit hg)) :=
  (boundedlyApproaches_iff_exists_boundedlyApproachesWith.mp h).choose_spec.tendsto_qgRayLimit hg

theorem BoundedlyApproaches.tendsto_eval_qgRayLimit {k : ℝ} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    {g : ℕ → X} (h : BoundedlyApproaches k gseq len g) {k' Q' : ℝ}
    (hg : IsIntegralQuasiGeodesicRay k' Q' g) (f : qgStarSubalgebra X) :
    Tendsto (fun n ↦ (f : X →ᵇ ℂ) (gseq n (len n))) atTop
      (𝓝 (qgExtension f (qgRayLimit hg))) := by
  simpa only [Function.comp_def, qgExtension_qgUnit] using
    ((qgExtension f).continuous.tendsto (qgRayLimit hg)).comp (h.tendsto_qgRayLimit hg)

theorem qgRayLimit_eq_of_mem_cone {k₁ Q₁ k₂ Q₂ k' Q' : ℝ} {g₁ g₂ : ℕ → X}
    (hg₁ : IsIntegralQuasiGeodesicRay k₁ Q₁ g₁) (hg₂ : IsIntegralQuasiGeodesicRay k₂ Q₂ g₂)
    (hcone : ∀ m ≥ 1, ∃ n ≥ 1, g₂ n ∈ qgCone (g₁ 1) k' Q' g₁ m) :
    qgRayLimit hg₁ = qgRayLimit hg₂ := by
  obtain ⟨_, -, hn₀⟩ := hcone 1 le_rfl
  obtain ⟨p₀, hp₀, -⟩ := (mem_qgCone_iff).mp hn₀
  have hp₀_seg := ((mem_qgFan_iff).mp ((mem_qgThread_iff).mp hp₀).1).1
  let K : ℝ := max (max k₁ Q₁) (max k' Q')
  have hk₁K : k₁ ≤ K := (le_max_left k₁ Q₁).trans (le_max_left _ _)
  have hk'K : k' ≤ K := (le_max_left k' Q').trans (le_max_right _ _)
  have hQ'K : Q' ≤ K := (le_max_right k' Q').trans (le_max_right _ _)
  have hray₁K : IsIntegralQuasiGeodesicRay K K g₁ :=
    hg₁.mono hk₁K ((le_max_right k₁ Q₁).trans (le_max_left _ _))
  ext f; apply eq_of_forall_dist_le; intro ε hε
  obtain ⟨m₁, hm₁, hosc⟩ :=
    f.2.2 (ε / 3) (by positivity) K (hp₀_seg.one_le.trans hk'K) (g₁ 1) g₁ hray₁K rfl
  obtain ⟨N₂, hN₂⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_eval_qgRayLimit hg₂ f)) (ε / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_eval_qgRayLimit hg₁ f)) (ε / 3) (by positivity)
  let B : ℝ := Finset.sup' (Finset.range (N₂ + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₂)⟩
    (fun i ↦ dist (g₁ 1) (g₂ i))
  obtain ⟨m, hm1, hout⟩ := exists_nat_cone_outside hp₀_seg.one_le hp₀_seg.nonneg g₁ B
  obtain ⟨n, -, hn_cone⟩ := hcone (max m m₁) (hm1.trans (le_max_left m m₁))
  have hn_ge_N₂ : N₂ ≤ n := by
    by_contra! hnlt
    have hleB : dist (g₁ 1) (g₂ n) ≤ B :=
      Finset.le_sup' (fun i ↦ dist (g₁ 1) (g₂ i)) (Finset.mem_range.mpr (by omega))
    obtain ⟨p, hp, hp_eq⟩ := (mem_qgCone_iff).mp hn_cone
    have hp' := qgThread_antitone (g₁ 1) k' Q' g₁ (le_max_left m m₁) hp
    have hgt := hp_eq ▸ hout p hp' p.1 ((mem_qgThread_iff).mp hp').2.1 le_rfl
    linarith
  have hn_cone_m₁ : g₂ n ∈ qgCone (g₁ 1) K K g₁ m₁ := by
    obtain ⟨p, hp, hp_eq⟩ :=
      (mem_qgCone_iff).mp (qgCone_antitone (g₁ 1) k' Q' g₁ (le_max_right m m₁) hn_cone)
    exact (mem_qgCone_iff).mpr ⟨p, qgThread_mono hk'K hQ'K hp, hp_eq⟩
  have h1 := hN₁ (max N₁ m₁) (le_max_left N₁ m₁); have h2 := hN₂ n hn_ge_N₂
  rw [qgExtension_apply] at h1 h2
  have htri := dist_triangle4 (qgRayLimit hg₁ f) ((f : X →ᵇ ℂ) (g₁ (max N₁ m₁)))
    ((f : X →ᵇ ℂ) (g₂ n)) (qgRayLimit hg₂ f)
  linarith [dist_comm (qgRayLimit hg₁ f) ((f : X →ᵇ ℂ) (g₁ (max N₁ m₁))),
    hosc (g₁ (max N₁ m₁)) (hray₁K.mem_qgCone rfl hm₁ (le_max_right N₁ m₁)) (g₂ n) hn_cone_m₁]

/-- **Section 4 sufficient condition for identical boundary points**: if `g₂` frequently visits
every `m`-cone of `g₁`, then `qgRayLimit hg₁ = qgRayLimit hg₂`. -/
theorem qgRayLimit_eq_of_cone_frequently {k₁ Q₁ k₂ Q₂ k' Q' : ℝ} {g₁ g₂ : ℕ → X}
    (hg₁ : IsIntegralQuasiGeodesicRay k₁ Q₁ g₁) (hg₂ : IsIntegralQuasiGeodesicRay k₂ Q₂ g₂)
    (hfreq : ∀ m ≥ 1, ∃ᶠ n in atTop, g₂ n ∈ qgCone (g₁ 1) k' Q' g₁ m) :
    qgRayLimit hg₁ = qgRayLimit hg₂ :=
  qgRayLimit_eq_of_mem_cone hg₁ hg₂ fun m hm ↦
    let ⟨n, hn, hn1⟩ := ((hfreq m hm).and_eventually (eventually_ge_atTop 1)).exists
    ⟨n, hn1, hn⟩

theorem qgRayLimit_eq_of_forall_exists_dist_le {k₁ Q₁ k₂ Q₂ M : ℝ} {g₁ g₂ : ℕ → X}
    (hg₁ : IsIntegralQuasiGeodesicRay k₁ Q₁ g₁) (hg₂ : IsIntegralQuasiGeodesicRay k₂ Q₂ g₂)
    (hdist : ∀ j ≥ 1, ∃ i ≥ 1, dist (g₂ j) (g₁ i) ≤ M) :
    qgRayLimit hg₁ = qgRayLimit hg₂ := by
  let K : ℝ := max k₁ (Q₁ + max M 0 + 1)
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hk₁K : k₁ ≤ K := le_max_left _ _; have hQ₁K : Q₁ + max M 0 + 1 ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := hg₁.one_le.trans hk₁K
  refine qgRayLimit_eq_of_mem_cone hg₁ hg₂ (k' := K) (Q' := K) fun m hm ↦ ?_
  obtain ⟨j, hj_dist⟩ := eventually_atTop.mp
    ((hg₂.tendsto_dist_atTop (g₁ 1)).eventually_gt_atTop (k₁ * ((m : ℝ) - 1) + Q₁ + max M 0))
  let j' : ℕ := max j 1; have hj'1 : 1 ≤ j' := le_max_right j 1
  have hj'B := hj_dist j' (le_max_left j 1)
  obtain ⟨i, hi1, hdi⟩ := hdist j' hj'1
  have hmi : m ≤ i := by
    by_contra! him
    have hhi := hg₁.dist_le le_rfl hi1
    rw [Nat.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hi1))]
      at hhi
    have hi_lt_m : (i : ℝ) - 1 ≤ (m : ℝ) - 1 := by exact_mod_cast Nat.sub_le_sub_right him.le 1
    have hkm := mul_le_mul_of_nonneg_left hi_lt_m hg₁.pos.le
    have htri := dist_triangle (g₁ 1) (g₁ i) (g₂ j')
    linarith [dist_comm (g₁ i) (g₂ j'), le_max_left M 0]
  let h : ℕ → X := fun t ↦ if t ≤ i then g₁ t else g₂ j'
  have hseg : IsIntegralQuasiGeodesicSeg K K (i + 1) h := by
    rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨by omega, hK1, by linarith, fun a ha b hb ↦ ?_⟩
    have hpair : ∀ {u v : ℕ}, u ∈ Icc 1 (i + 1) → v ∈ Icc 1 (i + 1) → u ≤ v →
        K⁻¹ * |(u : ℝ) - (v : ℝ)| - K ≤ dist (h u) (h v) ∧
          dist (h u) (h v) ≤ K * |(u : ℝ) - (v : ℝ)| + K := fun {u v} hu hv huv ↦ by
      by_cases hvi : v ≤ i
      · have hui : u ≤ i := huv.trans hvi; simp only [h, hui, hvi, ↓reduceIte]
        have hsub := hg₁.mono hk₁K (by linarith : Q₁ ≤ K)
        exact ⟨hsub.le_dist hu.1 hv.1, hsub.dist_le hu.1 hv.1⟩
      · obtain rfl : v = i + 1 := by have := hv.2; omega
        by_cases hu_eq : u = i + 1
        · subst hu_eq; simp only [sub_self, abs_zero, mul_zero, zero_sub, dist_self]
          exact ⟨by linarith, by linarith⟩
        · have hui : u ≤ i := by have := hu.2; omega
          rw [show h u = g₁ u by simp [h, hui], show h (i + 1) = g₂ j' by simp [h]]
          have hlo1 := hg₁.le_dist hu.1 hi1; have hhi1 := hg₁.dist_le hu.1 hi1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hui))] at hlo1 hhi1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr huv)),
            Nat.cast_add, Nat.cast_one]
          have htri1 := dist_triangle (g₁ u) (g₁ i) (g₂ j')
          have htri2 := dist_triangle (g₁ u) (g₂ j') (g₁ i)
          have hdiff_nn : 0 ≤ (i : ℝ) + 1 - (u : ℝ) := sub_nonneg.mpr (by exact_mod_cast huv)
          have hinv_mul := mul_le_mul_of_nonneg_right (inv_anti₀ hg₁.pos hk₁K) hdiff_nn
          have hk1_inv : k₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg₁.one_le
          have hmul_hi : k₁ * ((i : ℝ) - (u : ℝ)) ≤ K * ((i : ℝ) + 1 - (u : ℝ)) :=
            (mul_le_mul_of_nonneg_left (by linarith) hg₁.pos.le).trans
              (mul_le_mul_of_nonneg_right hk₁K hdiff_nn)
          have hlo_step : k₁⁻¹ * ((i : ℝ) + 1 - (u : ℝ)) = k₁⁻¹ * ((i : ℝ) - (u : ℝ)) + k₁⁻¹ := by
            ring
          exact ⟨by linarith [dist_comm (g₁ i) (g₂ j'), le_max_left M 0],
            by linarith [dist_comm (g₁ i) (g₂ j'), le_max_left M 0]⟩
    rcases le_total a b with hab | hba
    · exact hpair ha hb hab
    · rw [dist_comm, abs_sub_comm]; exact hpair hb ha hba
  exact ⟨j', hj'1, (mem_qgCone_iff).mpr ⟨(i + 1, h), (mem_qgThread_iff).mpr
    ⟨(mem_qgFan_iff).mpr ⟨hseg, by simp [h, hi1]⟩,
      by omega, fun t ht1 htm ↦ by simp [h, show t ≤ i by omega]⟩, by simp [h]⟩⟩

/-- If two integral quasi-geodesic rays stay within finite Hausdorff distance
(`Metric.hausdorffEDist < ⊤`), they determine the same boundary point `qgRayLimit`. -/
theorem qgRayLimit_eq_of_finite_hausdorff_dist {k₁ Q₁ k₂ Q₂ : ℝ} {g₁ g₂ : ℕ → X}
    (hg₁ : IsIntegralQuasiGeodesicRay k₁ Q₁ g₁) (hg₂ : IsIntegralQuasiGeodesicRay k₂ Q₂ g₂)
    (hH : Metric.hausdorffEDist (g₁ '' Ici 1) (g₂ '' Ici 1) < ⊤) :
    qgRayLimit hg₁ = qgRayLimit hg₂ := by
  have hH' : Metric.hausdorffEDist (g₂ '' Ici 1) (g₁ '' Ici 1) < ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  let M : ℝ := (Metric.hausdorffEDist (g₂ '' Ici 1) (g₁ '' Ici 1)).toReal + 1
  have hlt : Metric.hausdorffEDist (g₂ '' Ici 1) (g₁ '' Ici 1) < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hH'.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  refine qgRayLimit_eq_of_forall_exists_dist_le hg₁ hg₂ (M := M) fun j hj ↦ ?_
  obtain ⟨y, ⟨i, hi, rfl⟩, hy⟩ :=
    Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_image_of_mem g₂ hj) hlt
  rw [edist_dist] at hy
  exact ⟨i, hi, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy).le⟩

theorem qgRayLimit_eq_of_dist_le {k₁ Q₁ k₂ Q₂ M : ℝ} {g₁ g₂ : ℕ → X}
    (hg₁ : IsIntegralQuasiGeodesicRay k₁ Q₁ g₁) (hg₂ : IsIntegralQuasiGeodesicRay k₂ Q₂ g₂)
    (hdist : ∀ n ≥ 1, dist (g₁ n) (g₂ n) ≤ M) : qgRayLimit hg₁ = qgRayLimit hg₂ :=
  qgRayLimit_eq_of_forall_exists_dist_le (M := M) hg₁ hg₂
    fun j hj ↦ ⟨j, hj, by rw [dist_comm]; exact hdist j hj⟩

end RayLimits

/-! ### 5. Compactness and nontriviality witnesses -/
section Witnesses
theorem quasiGeodesicBoundary_eq_empty_of_compactSpace {X : Type u} [MetricSpace X]
    [CompactSpace X] : quasiGeodesicBoundary X = ∅ := by
  rw [quasiGeodesicBoundary_def, TopologicalSpace.gelfandRemainder_def]
  exact (isHausdorffCompactification_qgUnit (X := X)).remainder_eq_empty_of_compactSpace

theorem isEmpty_quasiGeodesicBoundary_of_compactSpace {X : Type u} [MetricSpace X]
    [CompactSpace X] : IsEmpty (quasiGeodesicBoundary X) :=
  Set.isEmpty_coe_sort.mpr quasiGeodesicBoundary_eq_empty_of_compactSpace

/-- **Compactness witness**: `Set.Icc (0 : ℝ) 1` has empty quasi-geodesic boundary. -/
theorem isEmpty_quasiGeodesicBoundary_unitInterval :
    IsEmpty (quasiGeodesicBoundary (Set.Icc (0 : ℝ) 1)) :=
  isEmpty_quasiGeodesicBoundary_of_compactSpace

/-- **Nontriviality witness**: `quasiGeodesicBoundary ℝ` contains at least two distinct points. -/
theorem quasiGeodesicBoundary_real_nontrivial : Nontrivial (quasiGeodesicBoundary ℝ) := by
  let gPos : ℕ → ℝ := fun n ↦ (n : ℝ) - 1; let gNeg : ℕ → ℝ := fun n ↦ -((n : ℝ) - 1)
  have hgPos : IsIntegralQuasiGeodesicRay 1 0 gPos := by
    rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨le_rfl, le_rfl, fun i _ j _ ↦ ?_⟩
    simp [gPos, Real.dist_eq]
  have hgNeg : IsIntegralQuasiGeodesicRay 1 0 gNeg := by
    rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨le_rfl, le_rfl, fun i _ j _ ↦ ?_⟩
    simp only [gNeg, inv_one, one_mul, sub_zero, add_zero, Real.dist_eq]
    rw [show -((i : ℝ) - 1) - -((j : ℝ) - 1) = -((i : ℝ) - (j : ℝ)) by ring, abs_neg]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨f₀, B, hB, _, hf₁, hf₀⟩ :=
    CoarseSpace.exists_higson_one_zero_of_isCoarselyClopen isCoarselyClopen_Ici_real
  let f : qgStarSubalgebra ℝ :=
    ⟨(f₀ : ℝ →ᵇ ℂ), isGeometricallySlowlyOscillating_of_eq_on_isCoarselyClopen
      isCoarselyClopen_Ici_real hB hf₁ hf₀⟩
  obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hB
  have hnotB : ∀ x : ℝ, max R 0 < |x| → x ∉ B := fun x hx hxB ↦ by
    have hb := Metric.mem_closedBall.mp (hBR hxB); rw [Real.dist_eq, sub_zero] at hb
    linarith [le_max_left R 0]
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 + 1)
  have hf_pos : qgRayLimit hgPos f = 1 :=
    tendsto_nhds_unique (tendsto_comp_integralQuasiGeodesicRay hgPos f)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by
        have hx0 : (0 : ℝ) ≤ gPos n := by
          dsimp [gPos]; linarith [le_max_right R 0, (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
        exact (hf₁ (gPos n) ⟨hx0, hnotB (gPos n) (by
          rw [abs_of_nonneg hx0]; dsimp [gPos]
          linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)])⟩).symm))
  have hf_neg : qgRayLimit hgNeg f = 0 :=
    tendsto_nhds_unique (tendsto_comp_integralQuasiGeodesicRay hgNeg f)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by
        have hx0 : gNeg n < 0 := by
          dsimp [gNeg]; linarith [le_max_right R 0, (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
        exact (hf₀ (gNeg n) ⟨not_le.mpr hx0, hnotB (gNeg n) (by
          dsimp [gNeg]; rw [abs_neg, abs_of_nonneg (by linarith)]
          linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)])⟩).symm))
  refine ⟨⟨qgRayLimit hgPos, qgRayLimit_mem_quasiGeodesicBoundary hgPos⟩,
    ⟨qgRayLimit hgNeg, qgRayLimit_mem_quasiGeodesicBoundary hgNeg⟩, fun heq ↦ ?_⟩
  exact one_ne_zero
    (hf_pos.symm.trans ((congrArg (fun ω ↦ ω f) (congrArg Subtype.val heq)).trans hf_neg))
end Witnesses
end Metric
