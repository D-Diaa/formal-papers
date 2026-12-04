module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Bundled Strebel Witnesses and Local Flat Normal Form

Under standard Lean axioms, analytic foundations for Jenkins--Strebel quadratic differentials on
an arbitrary
Riemann surface `X`:

1. `StrebelWitness`: bundled ring-domain chart witness `(U, φ, ψ)` for `q.IsStrebelOn P L` and its
   critical set `K = (⋃ p, U p)ᶜ`.
2. `exists_localFlatChart`: at any point `x` where `q` is holomorphic of finite order `m : ℕ`,
   there exists a biholomorphic flat chart `e ∈ maximalAtlas 𝓘(ℂ) 1 X` centered at `x` with
   `e.target = Metric.ball 0 r` in which `q = ((m + 2) / 2)² w^m dw^{\otimes 2}`.

## Main declarations

* `TauCeti.RiemannSurface.StrebelWitness`, `TauCeti.RiemannSurface.StrebelWitness.criticalSet`,
  `TauCeti.RiemannSurface.StrebelWitness.chart`.
* `TauCeti.RiemannSurface.mem_maximalAtlas_one_of_mdifferentiableOn`,
  `TauCeti.RiemannSurface.refl_mem_maximalAtlas_one`.
* `TauCeti.RiemannSurface.exists_localFlatChart`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C'' : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### 1. Bundled Strebel Witnesses and Maximal-Atlas Helpers -/

section Witness

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A bundled ring-domain chart witness `(U, φ, ψ)` for `q.IsStrebelOn P L`. -/
structure StrebelWitness (q : QuadraticDifferential X) (P : Finset X) (L : X → ℝ) where
  /-- Open ring domain around each pole `p ∈ P`. -/
  U : P → Set X
  /-- Biholomorphism `Metric.ball 0 1 → U p` sending `0` to `p`. -/
  φ : P → ℂ → X
  /-- Inverse biholomorphism `U p → Metric.ball 0 1`. -/
  ψ : P → X → ℂ
  /-- Each ring domain `U p` is open. -/
  isOpen_U : ∀ p, IsOpen (U p)
  /-- Each pole belongs to its own ring domain. -/
  mem_U : ∀ p, p.1 ∈ U p
  /-- Distinct poles have disjoint ring domains. -/
  pairwise_disjoint : Pairwise fun p₁ p₂ ↦ Disjoint (U p₁) (U p₂)
  /-- The union of all ring domains is dense in `X`. -/
  dense_iUnion : Dense (⋃ p : P, U p)
  /-- `φ p` maps the open unit disk into `U p`. -/
  mapsTo_φ : ∀ p, MapsTo (φ p) (Metric.ball 0 1) (U p)
  /-- `ψ p` maps `U p` into the open unit disk. -/
  mapsTo_ψ : ∀ p, MapsTo (ψ p) (U p) (Metric.ball 0 1)
  /-- `ψ p` is a left inverse to `φ p` on the open unit disk. -/
  leftInvOn : ∀ p, LeftInvOn (ψ p) (φ p) (Metric.ball 0 1)
  /-- `φ p` is a left inverse to `ψ p` on `U p`. -/
  rightInvOn : ∀ p, RightInvOn (ψ p) (φ p) (U p)
  /-- `φ p` maps `0` to `p`. -/
  φ_zero : ∀ p, φ p 0 = p.1
  /-- `φ p` is holomorphic on the open unit disk. -/
  mdiff_φ : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ p) (Metric.ball 0 1)
  /-- `ψ p` is holomorphic on `U p`. -/
  mdiff_ψ : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (U p)
  /-- Pullback of `q` along `φ p` equals `-(L p / (2 π))² / z² dz^{\otimes 2}` on `𝔻 \ {0}`. -/
  coeff_pullback_φ : ∀ p z, z ∈ Metric.ball (0 : ℂ) 1 \ {0} →
    (q.pullback (φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
      -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2

/-- Extract a bundled `StrebelWitness` from `q.IsStrebelOn P L`. -/
theorem QuadraticDifferential.IsStrebelOn.nonempty_witness
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ} (hq : q.IsStrebelOn P L) :
    Nonempty (StrebelWitness q P L) := by
  obtain ⟨U, φ, ψ, hU, hdisj, hdense, hchart⟩ := hq.2.2.2.2
  exact ⟨⟨U, φ, ψ, fun p ↦ (hU p).1, fun p ↦ (hU p).2, hdisj, hdense,
    fun p ↦ (hchart p).1, fun p ↦ (hchart p).2.1, fun p ↦ (hchart p).2.2.1,
    fun p ↦ (hchart p).2.2.2.1, fun p ↦ (hchart p).2.2.2.2.1, fun p ↦ (hchart p).2.2.2.2.2.1,
    fun p ↦ (hchart p).2.2.2.2.2.2.1, fun p z hz ↦ (hchart p).2.2.2.2.2.2.2 z hz⟩⟩

namespace StrebelWitness

variable {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ} (W : StrebelWitness q P L)

/-- The closed critical set `K = (⋃ p, U p)ᶜ` of a Strebel witness `W`. -/
def criticalSet : Set X := (⋃ p : P, W.U p)ᶜ

/-- Membership characterization for `StrebelWitness.criticalSet`. -/
@[simp] theorem mem_criticalSet_iff {x : X} :
    x ∈ W.criticalSet ↔ ∀ p : P, x ∉ W.U p := by
  simp [criticalSet]

/-- The critical set of a Strebel witness is closed. -/
theorem isClosed_criticalSet : IsClosed W.criticalSet :=
  (isOpen_iUnion W.isOpen_U).isClosed_compl

/-- No pole belongs to the critical set. -/
theorem notMem_poles_of_mem_criticalSet {x : X} (hx : x ∈ W.criticalSet) : x ∉ P :=
  fun hp ↦ (mem_criticalSet_iff W).mp hx ⟨x, hp⟩ (W.mem_U ⟨x, hp⟩)

/-- `ψ p` sends `p` to `0`. -/
@[simp] theorem ψ_pole (p : P) : W.ψ p p.1 = 0 := by
  rw [← W.φ_zero p]
  exact W.leftInvOn p (Metric.mem_ball_self zero_lt_one)

/-- Inside `U p`, `ψ p x = 0` iff `x = p`. -/
theorem ψ_eq_zero_iff {p : P} {x : X} (hx : x ∈ W.U p) : W.ψ p x = 0 ↔ x = p.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ W.ψ_pole p⟩
  rw [← W.rightInvOn p hx, h, W.φ_zero p]

/-- Inside `Metric.ball 0 1`, `φ p z = p` iff `z = 0`. -/
theorem φ_eq_pole_iff {p : P} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    W.φ p z = p.1 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ W.φ_zero p⟩
  rw [← W.leftInvOn p hz, h, W.ψ_pole p]

/-- `φ p` is continuous on the open unit disk. -/
theorem continuousOn_φ (p : P) : ContinuousOn (W.φ p) (Metric.ball 0 1) :=
  (W.mdiff_φ p).continuousOn

/-- `ψ p` is continuous on `U p`. -/
theorem continuousOn_ψ (p : P) : ContinuousOn (W.ψ p) (W.U p) :=
  (W.mdiff_ψ p).continuousOn

/-- `φ p` is injective on the open unit disk. -/
theorem injOn_φ (p : P) : InjOn (W.φ p) (Metric.ball 0 1) :=
  (W.leftInvOn p).injOn

/-- `ψ p` is injective on `U p`. -/
theorem injOn_ψ (p : P) : InjOn (W.ψ p) (W.U p) :=
  (W.rightInvOn p).injOn

/-- The ring-domain chart `U p ≃ Metric.ball 0 1` packaged as an `OpenPartialHomeomorph`. -/
def chart (p : P) : OpenPartialHomeomorph X ℂ where
  toFun := W.ψ p
  invFun := W.φ p
  source := W.U p
  target := Metric.ball 0 1
  map_source' _ hx := W.mapsTo_ψ p hx
  map_target' _ hz := W.mapsTo_φ p hz
  left_inv' _ hx := W.rightInvOn p hx
  right_inv' _ hz := W.leftInvOn p hz
  open_source := W.isOpen_U p
  open_target := Metric.isOpen_ball
  continuousOn_toFun := W.continuousOn_ψ p
  continuousOn_invFun := W.continuousOn_φ p

/-- Source of `W.chart p` is `W.U p`. -/
@[simp] theorem chart_source (p : P) : (W.chart p).source = W.U p := rfl

/-- Target of `W.chart p` is `Metric.ball 0 1`. -/
@[simp] theorem chart_target (p : P) : (W.chart p).target = Metric.ball 0 1 := rfl

/-- Forward map of `W.chart p` is `W.ψ p`. -/
@[simp] theorem chart_apply (p : P) (x : X) : W.chart p x = W.ψ p x := rfl

/-- Inverse map of `W.chart p` is `W.φ p`. -/
@[simp] theorem chart_symm_apply (p : P) (z : ℂ) : (W.chart p).symm z = W.φ p z := rfl

end StrebelWitness

/-- Any `OpenPartialHomeomorph X ℂ` whose forward and inverse maps are complex-differentiable on
their domains lies in `maximalAtlas 𝓘(ℂ) 1 X`. -/
theorem mem_maximalAtlas_one_of_mdifferentiableOn [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ}
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    e ∈ maximalAtlas 𝓘(ℂ) 1 X := by
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e' he'atlas
  have he'max : e' ∈ maximalAtlas 𝓘(ℂ) 1 X := subset_maximalAtlas he'atlas
  have h1 : ContDiffOn ℂ 1 (e ∘ e'.symm) (e'.symm.trans e).source := by
    have hdiff : DifferentiableOn ℂ (e ∘ e'.symm) (e'.symm.trans e).source := by
      intro z hz
      have hz1 : z ∈ e'.target := hz.1
      have hz2 : e'.symm z ∈ e.source := hz.2
      have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e'.symm z :=
        mdifferentiableAt_symm_of_mem_maximalAtlas he'max hz1
      have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (e'.symm z) :=
        (he _ hz2).mdifferentiableAt (e.open_source.mem_nhds hz2)
      exact (mdifferentiableAt_iff_differentiableAt.mp (hmd2.comp z hmd1)).differentiableWithinAt
    exact (hdiff.contDiffOn (e'.symm.trans e).open_source).of_le le_top
  have h2 : ContDiffOn ℂ 1 (e' ∘ e.symm) (e'.symm.trans e).target := by
    have hdiff : DifferentiableOn ℂ (e' ∘ e.symm) (e'.symm.trans e).target := by
      intro z hz
      have hz1 : z ∈ e.target := hz.1
      have hz2 : e.symm z ∈ e'.source := hz.2
      have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
        (he' _ hz1).mdifferentiableAt (e.open_target.mem_nhds hz1)
      have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e' (e.symm z) :=
        mdifferentiableAt_of_mem_maximalAtlas he'max hz2
      exact (mdifferentiableAt_iff_differentiableAt.mp (hmd2.comp z hmd1)).differentiableWithinAt
    exact (hdiff.contDiffOn (e'.symm.trans e).open_target).of_le le_top
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, preimage_id, inter_univ, Function.comp_id, Function.id_comp] using
        (show ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source from h2)
    · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, preimage_id, inter_univ, Function.comp_id, Function.id_comp] using
        (show ContDiffOn ℂ 1 (e.symm.trans e').symm (e.symm.trans e').target from h1)
  · refine ⟨?_, ?_⟩
    · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, preimage_id, inter_univ, Function.comp_id, Function.id_comp] using
        (show ContDiffOn ℂ 1 (e'.symm.trans e) (e'.symm.trans e).source from h1)
    · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, preimage_id, inter_univ, Function.comp_id, Function.id_comp] using
        (show ContDiffOn ℂ 1 (e'.symm.trans e).symm (e'.symm.trans e).target from h2)

/-- The identity chart `OpenPartialHomeomorph.refl ℂ` lies in `maximalAtlas 𝓘(ℂ) 1 ℂ`. -/
theorem refl_mem_maximalAtlas_one :
    OpenPartialHomeomorph.refl ℂ ∈ maximalAtlas 𝓘(ℂ) 1 ℂ :=
  mem_maximalAtlas_one_of_mdifferentiableOn mdifferentiableOn_id mdifferentiableOn_id

/-- Pullback of a quadratic differential at a point depends only on the germ of the map there. -/
theorem QuadraticDifferential.pullback_congr_apply {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (q : QuadraticDifferential Y) {φ₁ φ₂ : X → Y} {x : X}
    (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    q.pullback φ₁ x = q.pullback φ₂ x :=
  ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
    rw [QuadraticDifferential.pullback_apply, QuadraticDifferential.pullback_apply, h.mfderiv_eq]
    have h0 : φ₁ x = φ₂ x := h.self_of_nhds
    generalize h1 : φ₁ x = y₁
    rw [h1] at h0
    subst h0
    rfl

/-- Every ring-domain chart of a `StrebelWitness` lies in `maximalAtlas 𝓘(ℂ) 1 X`. -/
theorem StrebelWitness.chart_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (p : P) :
    W.chart p ∈ maximalAtlas 𝓘(ℂ) 1 X :=
  mem_maximalAtlas_one_of_mdifferentiableOn (W.mdiff_ψ p) (W.mdiff_φ p)

/-- Outside its pole, every point of a ring domain `W.U p` has order `0` for `q`. -/
theorem StrebelWitness.order_eq_zero_of_mem_U_ne [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (W : StrebelWitness q P L)
    {p : P} {x : X} (hx : x ∈ W.U p) (hne : x ≠ p.1) :
    q.order x = 0 := by
  have hcm := W.chart_mem_maximalAtlas p
  rw [q.order_eq_of_mem_maximalAtlas hcm hx]
  have hz_ball : W.ψ p x ∈ Metric.ball (0 : ℂ) 1 := W.mapsTo_ψ p hx
  have hz0 : W.ψ p x ≠ 0 := fun h ↦ hne ((W.ψ_eq_zero_iff hx).mp h)
  have heq : q.coeff (W.chart p) =ᶠ[𝓝 (W.ψ p x)]
      fun z ↦ -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2 := by
    filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz_ball, hz0⟩] with z hz
    have hcoeff := W.coeff_pullback_φ p z hz
    have hpb := q.coeff_pullback refl_mem_maximalAtlas_one hcm (mem_univ z)
      (W.mapsTo_φ p hz.1)
      ((W.mdiff_φ p _ hz.1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hz.1))
    have hcomp : ((W.chart p ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz.1] with u hu
      exact W.leftInvOn p hu
    have hderiv : deriv ((W.chart p ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) z = 1 := by
      rw [hcomp.deriv_eq, deriv_id z]
    have h0 : (OpenPartialHomeomorph.refl ℂ) z = z := rfl
    have h1 : W.chart p (W.φ p z) = z := W.leftInvOn p hz.1
    rw [h0, h1, hderiv, one_pow, mul_one] at hpb
    rw [← hpb, hcoeff]
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2)
      (W.ψ p x) :=
    analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hz0)
  have hval : -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / (W.ψ p x) ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (hq.isStrebelRingPole p.2).1.ne')
      (mul_ne_zero two_ne_zero pi_ne_zero_C'')))) (pow_ne_zero 2 hz0)
  have hord_eq : _root_.meromorphicOrderAt (q.coeff (W.chart p)) (W.ψ p x) =
      _root_.meromorphicOrderAt (fun z : ℂ ↦ -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2)
        (W.ψ p x) :=
    _root_.meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds)
  rw [StrebelWitness.chart_apply, hord_eq, hana.meromorphicOrderAt_eq,
    hana.analyticOrderAt_eq_zero.mpr hval]
  rfl

/-- Every zero of `q` (`0 < q.order x`) lies in the critical set of any Strebel witness. -/
theorem StrebelWitness.zero_mem_criticalSet [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (W : StrebelWitness q P L)
    {x : X} (hx : 0 < q.order x) : x ∈ W.criticalSet := by
  rw [mem_criticalSet_iff]
  intro p hxp
  by_cases hpeq : x = p.1
  · subst hpeq
    have hord := (hq.isStrebelRingPole p.2).2.2.1
    rw [hord] at hx
    exact absurd (WithTop.coe_lt_coe.mp hx) (by norm_num)
  · rw [W.order_eq_zero_of_mem_U_ne hq hxp hpeq] at hx
    exact lt_irrefl 0 hx

end Witness

/-! ### 2. Local Flat Normal Form -/

section LocalFlatNormalForm

private theorem exists_flat_coord_plane {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hord : analyticOrderAt f z₀ = (m : ENat)) :
    ∃ Φ : ℂ → ℂ, AnalyticAt ℂ Φ z₀ ∧ Φ z₀ = 0 ∧ deriv Φ z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * (Φ z) ^ m * (deriv Φ z) ^ 2 = f z := by
  set k : ℕ := m + 2
  have hk_ne : k ≠ 0 := by omega
  have hk_cast : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
  obtain ⟨h, hh, hh0, hfh⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  obtain ⟨g, hg, hgh⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hh (by norm_num : 2 ≠ 0)).2
    (by rw [hh.analyticOrderAt_eq_zero.mpr hh0]; exact dvd_zero _)
  have hg0 : g z₀ ≠ 0 := fun hz ↦ hh0 (by simpa [hz] using hgh.self_of_nhds)
  let g₀ : ℂ → ℂ := fun w ↦ g (z₀ + w)
  have hg₀_ana : AnalyticAt ℂ g₀ 0 := hg.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hg₀_0 : g₀ 0 ≠ 0 := by simpa [g₀] using hg0
  obtain ⟨p, R, hp⟩ := hg₀_ana
  have hRpos : (0 : ENNReal) < R := hp.r_pos
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ : ∃ ρ : NNReal, 0 < ρ ∧ (ρ : ENNReal) < R := by
    obtain ⟨r, hr0, hrR⟩ := exists_between hRpos
    exact ⟨r.toNNReal, ENNReal.toNNReal_pos hr0.ne' (ne_top_of_lt hrR),
      by rwa [ENNReal.coe_toNNReal (ne_top_of_lt hrR)]⟩
  have hρ_lt_rad : (ρ : ENNReal) < p.radius := lt_of_lt_of_le hρ_lt hp.r_le
  have hρ_real_pos : (0 : ℝ) < (ρ : ℝ) := hρ_pos
  let a : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  let c : ℕ → ℂ := fun n ↦ a n / ((n : ℂ) + (k : ℂ) / 2)
  have hden_pos : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + (k : ℝ) / 2 := fun n ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_eq : ∀ n : ℕ, ((n : ℂ) + (k : ℂ) / 2) = (((n : ℝ) + (k : ℝ) / 2 : ℝ) : ℂ) := fun n ↦ by
    push_cast; ring
  have hden_ne : ∀ n : ℕ, ((n : ℂ) + (k : ℂ) / 2) ≠ 0 := fun n ↦ by
    rw [hden_eq n]; exact Complex.ofReal_ne_zero.mpr (by linarith [hden_pos n])
  have ha_norm : ∀ n : ℕ, ‖a n‖ ≤ ‖p n‖ := fun n ↦ by
    have h := (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℂ))
    simp only [norm_one, Finset.prod_const_one, mul_one] at h
    exact h
  have hsum_p : Summable fun n : ℕ ↦ ‖p n‖ * (ρ : ℝ) ^ n := p.summable_norm_mul_pow hρ_lt_rad
  let G : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * w ^ n
  let term : ℕ → ℂ → ℂ := fun n w ↦ c n * w ^ n
  let dterm : ℕ → ℂ → ℂ := fun n w ↦ (n : ℂ) * c n * w ^ (n - 1)
  have hterm_deriv : ∀ n w, HasDerivAt (term n) (dterm n w) w := fun n w ↦ by
    rcases n with _ | n
    · simpa [term, dterm] using hasDerivAt_const w (c 0)
    · have h1 := (hasDerivAt_pow (n + 1) w).const_mul (c (n + 1))
      convert h1 using 1
      simp only [dterm, Nat.add_sub_cancel]; ring
  let u : ℕ → ℝ := fun n ↦ (ρ : ℝ)⁻¹ * (‖p n‖ * (ρ : ℝ) ^ n)
  have hu_sum : Summable u := hsum_p.mul_left (ρ : ℝ)⁻¹
  have hdterm_bound : ∀ n w, w ∈ Metric.ball (0 : ℂ) (ρ : ℝ) → ‖dterm n w‖ ≤ u n := by
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    rcases n with _ | n
    · simp only [dterm, Nat.cast_zero, zero_mul, norm_zero, u]
      positivity
    · have hden1 : (1 : ℝ) ≤ (n : ℝ) + 1 + (k : ℝ) / 2 := by
        have h := hden_pos (n + 1); push_cast at h; linarith
      have hnorm_den : ‖((n + 1 : ℕ) : ℂ) + (k : ℂ) / 2‖ = (n + 1 : ℝ) + (k : ℝ) / 2 := by
        rw [hden_eq (n + 1), Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hden_pos (n + 1)])]
        push_cast; ring
      have hfrac : ((n + 1 : ℝ)) / ((n + 1 : ℝ) + (k : ℝ) / 2) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        linarith
      have hpow_le : ‖w‖ ^ n ≤ (ρ : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
      have hcalc : ‖dterm (n + 1) w‖ =
          ((n + 1 : ℝ) / ((n + 1 : ℝ) + (k : ℝ) / 2)) * ‖a (n + 1)‖ * ‖w‖ ^ n := by
        simp only [dterm, c, Nat.add_sub_cancel, norm_mul, norm_div, norm_pow, hnorm_den]
        have hnc : ‖((n + 1 : ℕ) : ℂ)‖ = (n + 1 : ℝ) := by
          rw [Complex.norm_natCast]; push_cast; ring
        rw [hnc]; ring
      rw [hcalc]
      calc
        ((n + 1 : ℝ) / ((n + 1 : ℝ) + (k : ℝ) / 2)) * ‖a (n + 1)‖ * ‖w‖ ^ n
          ≤ 1 * ‖p (n + 1)‖ * (ρ : ℝ) ^ n := by
            have h12 : ((n + 1 : ℝ) / ((n + 1 : ℝ) + (k : ℝ) / 2)) * ‖a (n + 1)‖ ≤
                1 * ‖p (n + 1)‖ :=
              mul_le_mul hfrac (ha_norm (n + 1)) (norm_nonneg _) zero_le_one
            exact mul_le_mul h12 hpow_le (by positivity) (by positivity)
        _ = (ρ : ℝ)⁻¹ * (‖p (n + 1)‖ * (ρ : ℝ) ^ (n + 1)) := by
            rw [pow_succ]; field_simp [hρ_real_pos.ne']
  have hterm0_sum : Summable fun n ↦ term n 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [term, zero_pow hn0]
  have hG_deriv : ∀ w ∈ Metric.ball (0 : ℂ) (ρ : ℝ),
      HasDerivAt G (∑' n, dterm n w) w := fun w hw ↦
    hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball (0 : ℂ) (ρ : ℝ)).isPreconnected
      (fun n y _ ↦ hterm_deriv n y) hdterm_bound (Metric.mem_ball_self hρ_real_pos) hterm0_sum hw
  have hG_ana : AnalyticAt ℂ G 0 :=
    DifferentiableOn.analyticAt (fun w hw ↦ (hG_deriv w hw).differentiableAt.differentiableWithinAt)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_real_pos))
  have hG_eq_zero : G 0 = c 0 := by
    have hsum : HasSum (fun n ↦ term n 0) (c 0) := by
      have h0 : HasSum (fun n ↦ term n 0) (term 0 0) :=
        hasSum_single (0 : ℕ) fun n hn ↦ by simp [term, zero_pow hn]
      simpa [term] using h0
    exact hsum.tsum_eq
  have ha0 : a 0 = g₀ 0 := by
    have h0 := hp.hasSum (Metric.mem_eball_self hRpos)
    have hsing : HasSum (fun n : ℕ ↦ p n (fun _ : Fin n ↦ (0 : ℂ))) (a 0) := by
      have h1 : HasSum (fun n : ℕ ↦ p n (fun _ : Fin n ↦ (0 : ℂ)))
          (p 0 (fun _ : Fin 0 ↦ (0 : ℂ))) :=
        hasSum_single (0 : ℕ) fun n hn ↦ by
          obtain ⟨j⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          exact (p n).map_coord_zero j rfl
      have hfun : (fun _ : Fin 0 ↦ (0 : ℂ)) = (fun _ : Fin 0 ↦ (1 : ℂ)) := Subsingleton.elim _ _
      rwa [hfun] at h1
    simpa using hsing.unique h0
  have hG0_ne : G 0 ≠ 0 := by
    rw [hG_eq_zero]
    exact div_ne_zero (ha0.symm ▸ hg₀_0) (hden_ne 0)
  have hG_ode : ∀ w ∈ Metric.ball (0 : ℂ) (ρ : ℝ),
      w * deriv G w + ((k : ℂ) / 2) * G w = g₀ w := by
    intro w hw
    have hw_eb : w ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      have hlt : ENNReal.ofReal ‖w‖ < (ρ : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hρ_real_pos).mpr (mem_ball_zero_iff.mp hw)
      exact lt_of_lt_of_le hlt hρ_lt.le
    have hg₀_sum : HasSum (fun n : ℕ ↦ a n * w ^ n) (g₀ w) := by
      have hs := hp.hasSum hw_eb
      simp only [zero_add] at hs
      convert hs using 1
      funext n
      have hsm : (fun _ : Fin n ↦ w) = fun _ : Fin n ↦ w • (1 : ℂ) := by simp
      rw [hsm, (p n).map_smul_univ]
      simp [a, mul_comm]
    have hsum_dterm : Summable fun n : ℕ ↦ dterm n w :=
      .of_norm_bounded hu_sum fun n ↦ hdterm_bound n w hw
    have hsum_G : Summable fun n : ℕ ↦ c n * w ^ n := by
      refine .of_norm_bounded hsum_p fun n ↦ ?_
      rw [norm_mul, norm_div, norm_pow, hden_eq n, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hden_pos n])]
      have hle1 : ‖a n‖ / ((n : ℝ) + (k : ℝ) / 2) ≤ ‖p n‖ :=
        le_trans (div_le_self (norm_nonneg _) (hden_pos n)) (ha_norm n)
      have hpow : ‖w‖ ^ n ≤ (ρ : ℝ) ^ n :=
        pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le n
      exact mul_le_mul hle1 hpow (by positivity) (norm_nonneg _)
    rw [(hG_deriv w hw).deriv, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum_dterm.mul_left w).tsum_add (hsum_G.mul_left ((k : ℂ) / 2))]
    have hterm_eq : (fun n : ℕ ↦ w * dterm n w + (k : ℂ) / 2 * (c n * w ^ n)) =
        fun n : ℕ ↦ a n * w ^ n := by
      funext n
      rcases n with _ | n
      · simp only [dterm, c, Nat.cast_zero, zero_mul, mul_zero, zero_add, pow_zero, mul_one]
        have hk2_ne : (k : ℂ) / 2 ≠ 0 := div_ne_zero hk_cast two_ne_zero
        rw [mul_div_cancel₀ _ hk2_ne]
      · simp only [dterm, c, Nat.add_sub_cancel]
        have hpw : w * w ^ n = w ^ (n + 1) := by rw [pow_succ']
        have hstep : w * (↑(n + 1) * (a (n + 1) / (↑(n + 1) + ↑k / 2)) * w ^ n) +
            ↑k / 2 * (a (n + 1) / (↑(n + 1) + ↑k / 2) * w ^ (n + 1)) =
            (↑(n + 1) + ↑k / 2) * (a (n + 1) / (↑(n + 1) + ↑k / 2)) * w ^ (n + 1) := by
          linear_combination (↑(n + 1) * (a (n + 1) / (↑(n + 1) + ↑k / 2))) * hpw
        rw [hstep, mul_div_cancel₀ _ (hden_ne (n + 1))]
    rw [hterm_eq]
    exact hg₀_sum.tsum_eq
  -- Take a holomorphic `k`-th root `u₀` of `G ^ 2` near `0`.
  have hGsq_ana : AnalyticAt ℂ (fun w ↦ G w ^ 2) 0 := hG_ana.pow 2
  have hGsq_ne : G 0 ^ 2 ≠ 0 := pow_ne_zero 2 hG0_ne
  obtain ⟨u₀, hu₀_ana, hu₀_eq⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hGsq_ana hk_ne).2
    (by rw [hGsq_ana.analyticOrderAt_eq_zero.mpr hGsq_ne]; exact dvd_zero _)
  have hu₀_0 : u₀ 0 ≠ 0 := fun hz ↦ hGsq_ne (by simpa [hz, hk_ne] using hu₀_eq.self_of_nhds)
  let Ψ : ℂ → ℂ := fun w ↦ w * u₀ w
  let Φ : ℂ → ℂ := fun z ↦ Ψ (z - z₀)
  have hΨ_ana : AnalyticAt ℂ Ψ 0 := analyticAt_id.mul hu₀_ana
  have hΦ_ana : AnalyticAt ℂ Φ z₀ :=
    hΨ_ana.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀)
  have hΦ0 : Φ z₀ = 0 := by simp [Φ, Ψ]
  have hshift : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ ↦ z - z₀) := continuous_id.sub continuous_const
    simpa [sub_self] using (hc.continuousAt (x := z₀)).tendsto
  have hΨ_deriv : ∀ᶠ w in 𝓝 (0 : ℂ), deriv Ψ w = u₀ w + w * deriv u₀ w := by
    filter_upwards [hu₀_ana.eventually_analyticAt] with w hw
    have hd : HasDerivAt Ψ (1 * u₀ w + w * deriv u₀ w) w :=
      (hasDerivAt_id w).fun_mul hw.differentiableAt.hasDerivAt
    simpa using hd.deriv
  have hΦ_deriv_eq : ∀ᶠ z in 𝓝 z₀, deriv Φ z = deriv Ψ (z - z₀) := by
    filter_upwards [hshift.eventually hΨ_ana.eventually_analyticAt] with z hz
    have hd := hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).sub_const z₀)
    simpa [Φ, Function.comp_def] using hd.deriv
  have hΦ_deriv_ne : deriv Φ z₀ ≠ 0 := by
    rw [hΦ_deriv_eq.self_of_nhds, sub_self, hΨ_deriv.self_of_nhds]
    simpa using hu₀_0
  -- Differentiate `G w ^ 2 = u₀ w ^ k` near `0`.
  have hdu₀ : ∀ᶠ w in 𝓝 (0 : ℂ),
      (k : ℂ) * u₀ w ^ (k - 1) * deriv u₀ w = 2 * G w * deriv G w := by
    have hev_nhds := eventually_eventually_nhds.mpr hu₀_eq
    filter_upwards [hev_nhds, hu₀_ana.eventually_analyticAt, hG_ana.eventually_analyticAt]
      with w hweq hwu hwG
    have hL : HasDerivAt (fun x ↦ u₀ x ^ k) ((k : ℂ) * u₀ w ^ (k - 1) * deriv u₀ w) w := by
      simpa [mul_assoc] using (hwu.differentiableAt.hasDerivAt.fun_pow k)
    have hR : HasDerivAt (fun x ↦ G x ^ 2) (2 * G w * deriv G w) w := by
      simpa [pow_one, mul_assoc] using (hwG.differentiableAt.hasDerivAt.fun_pow 2)
    exact hL.unique (hR.congr_of_eventuallyEq (hweq.mono fun _ h ↦ h.symm))
  have hΨ_eq : ∀ᶠ w in 𝓝 (0 : ℂ),
      (((k : ℂ) / 2) ^ 2) * (Ψ w) ^ m * (deriv Ψ w) ^ 2 = w ^ m * h (z₀ + w) := by
    have hgh_shift : ∀ᶠ w in 𝓝 (0 : ℂ), g₀ w ^ 2 = h (z₀ + w) := by
      have hc : Continuous (fun w : ℂ ↦ z₀ + w) := continuous_const.add continuous_id
      have hadd : Tendsto (fun w : ℂ ↦ z₀ + w) (𝓝 0) (𝓝 z₀) := by
        simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto
      exact hadd.eventually (hgh.mono fun _ hx ↦ hx.symm)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_real_pos),
      hu₀_eq, hdu₀, hΨ_deriv, hu₀_ana.continuousAt.eventually_ne hu₀_0, hgh_shift]
      with w hw hpow hd hψd hu_ne hg2
    have hlin : ((k : ℂ) / 2) * u₀ w ^ (k - 1) * deriv Ψ w = G w * g₀ w := by
      have h1 : ((k : ℂ) / 2) * u₀ w ^ (k - 1) * deriv u₀ w = G w * deriv G w := by
        linear_combination hd / 2
      have hpow_split : u₀ w ^ (k - 1) * u₀ w = u₀ w ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      calc
        ((k : ℂ) / 2) * u₀ w ^ (k - 1) * deriv Ψ w
          = ((k : ℂ) / 2) * (u₀ w ^ (k - 1) * u₀ w) +
              w * (((k : ℂ) / 2) * u₀ w ^ (k - 1) * deriv u₀ w) := by rw [hψd]; ring
        _ = ((k : ℂ) / 2) * G w ^ 2 + w * (G w * deriv G w) := by rw [hpow_split, ← hpow, h1]
        _ = G w * (w * deriv G w + ((k : ℂ) / 2) * G w) := by ring
        _ = G w * g₀ w := by rw [hG_ode w hw]
    have hsq := congrArg (· ^ 2) hlin
    have h2km1 : (u₀ w ^ (k - 1)) ^ 2 = u₀ w ^ k * u₀ w ^ m := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    have hcancel : u₀ w ^ k * ((((k : ℂ) / 2) ^ 2) * u₀ w ^ m * (deriv Ψ w) ^ 2) =
        u₀ w ^ k * h (z₀ + w) := by
      calc
        u₀ w ^ k * ((((k : ℂ) / 2) ^ 2) * u₀ w ^ m * (deriv Ψ w) ^ 2)
          = (((k : ℂ) / 2) * u₀ w ^ (k - 1) * deriv Ψ w) ^ 2 := by
            rw [mul_pow, mul_pow, h2km1]; ring
        _ = (G w * g₀ w) ^ 2 := hsq
        _ = G w ^ 2 * g₀ w ^ 2 := by ring
        _ = u₀ w ^ k * h (z₀ + w) := by rw [hpow, hg2]
    have hmul_eq := mul_left_cancel₀ (pow_ne_zero k hu_ne) hcancel
    calc
      (((k : ℂ) / 2) ^ 2) * (Ψ w) ^ m * (deriv Ψ w) ^ 2
        = w ^ m * ((((k : ℂ) / 2) ^ 2) * u₀ w ^ m * (deriv Ψ w) ^ 2) := by
          simp only [Ψ, mul_pow]; ring
      _ = w ^ m * h (z₀ + w) := by rw [hmul_eq]
  refine ⟨Φ, hΦ_ana, hΦ0, hΦ_deriv_ne, ?_⟩
  filter_upwards [hfh, hΦ_deriv_eq, hshift.eventually hΨ_eq] with z hfz hd hψ
  rw [hd, hfz, smul_eq_mul]
  simpa [Φ, add_sub_cancel] using hψ

/-- **Local flat normal form** for a holomorphic quadratic differential on any Riemann surface `X`:
if `q.HolomorphicAt x` and `q.order x = m` (`m : ℕ`), then inside any neighborhood `W ∈ 𝓝 x` there
exist `r > 0` and a biholomorphic chart `e ∈ maximalAtlas 𝓘(ℂ) 1 X` centered at `x` with
`e.target = Metric.ball 0 r` and `q.coeff e w = ((m + 2) / 2)² w^m` on `Metric.ball 0 r`. -/
theorem exists_localFlatChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X} {x : X} {m : ℕ}
    (hq : q.HolomorphicAt x) (hord : q.order x = ((m : ℤ) : WithTop ℤ))
    {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
      0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ x ∈ e.source ∧ e x = 0 ∧
      e.source ⊆ W ∧ e.target = Metric.ball 0 r ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r,
        q.coeff e w = ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * w ^ m := by
  let c := chartAt ℂ x
  let z₀ := c x
  have hfx : AnalyticAt ℂ (q.coeff c) z₀ := hq
  have hord_ana : analyticOrderAt (q.coeff c) z₀ = (m : ENat) := by
    have h1 := hfx.meromorphicOrderAt_eq
    rw [← QuadraticDifferential.order_def, hord] at h1
    rcases eq_or_ne (analyticOrderAt (q.coeff c) z₀) ⊤ with htop | hnt
    · rw [htop, ENat.map_top] at h1; exact (WithTop.coe_ne_top h1).elim
    · lift analyticOrderAt (q.coeff c) z₀ to ℕ using hnt with n hn
      have h2 : ((m : ℤ) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) := by
        simpa using h1
      have hmn : m = n := by exact_mod_cast WithTop.coe_eq_coe.mp h2
      rw [hmn]
  obtain ⟨Φ, hΦ_ana, hΦ0, hΦd, hΦeq⟩ := exists_flat_coord_plane hfx hord_ana
  have hW_pre : c.symm ⁻¹' W ∈ 𝓝 z₀ :=
    (c.continuousAt_symm (c.map_source (mem_chart_source ℂ x))).preimage_mem_nhds
      (by rwa [c.left_inv (mem_chart_source ℂ x)])
  have hsrc_nhds : c.target ∩ c.symm ⁻¹' W ∩
      {z : ℂ | ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * (Φ z) ^ m * (deriv Φ z) ^ 2 = q.coeff c z} ∈
      𝓝 z₀ :=
    inter_mem (inter_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ x))) hW_pre) hΦeq
  obtain ⟨Θ, hΘ_coe, hz₀Θ, hΘ_sub, hΘ_ana, hΘ_inv⟩ := hΦ_ana.exists_openPartialHomeomorph
    (hΦ_ana.hasStrictDerivAt.hasStrictFDerivAt_equiv hΦd).hasFDerivAt.fderiv hsrc_nhds
  have h0Θ : (0 : ℂ) ∈ Θ.target := by
    rw [← hΦ0, ← hΘ_coe]; exact Θ.map_source hz₀Θ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Θ.open_target 0 h0Θ
  let Θr : OpenPartialHomeomorph ℂ ℂ := (Θ.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have hΘr_target : Θr.target = Metric.ball 0 r := by
    simpa [Θr] using inter_eq_right.mpr hr_sub
  have hΘr_source_sub : Θr.source ⊆ Θ.source := by
    intro z hz; exact hz.1
  let e : OpenPartialHomeomorph X ℂ := c.trans Θr
  have he_target : e.target = Metric.ball 0 r := by
    ext w
    simp only [e, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage, hΘr_target,
      and_iff_left_iff_imp]
    intro hw
    have hwΘ : w ∈ Θ.target := hr_sub hw
    have : Θr.symm w = Θ.symm w := rfl
    rw [this]
    exact (hΘ_sub (Θ.map_target hwΘ)).1.1
  have hx_e : x ∈ e.source := by
    refine ⟨mem_chart_source ℂ x, ?_⟩
    change z₀ ∈ Θr.source
    refine ⟨hz₀Θ, ?_⟩
    change Θ z₀ ∈ Metric.ball 0 r
    rw [hΘ_coe, hΦ0]; exact Metric.mem_ball_self hr_pos
  have hex : e x = 0 := by
    change Θ z₀ = 0; rw [hΘ_coe, hΦ0]
  have he_sub : e.source ⊆ W := by
    intro y hy
    have hcy : c y ∈ Θ.source := hΘr_source_sub hy.2
    have hWmem : c.symm (c y) ∈ W := (hΘ_sub hcy).1.2
    rwa [c.left_inv hy.1] at hWmem
  have he_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    intro y hy
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c y :=
      mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy.1
    have h2 : DifferentiableAt ℂ Θ (c y) := by
      rw [hΘ_coe]; exact (hΘ_ana _ (hΘr_source_sub hy.2)).differentiableAt
    exact (h2.mdifferentiableAt.comp y h1).mdifferentiableWithinAt
  have he_symm_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
    intro w hw
    rw [he_target] at hw
    have hwΘ : w ∈ Θ.target := hr_sub hw
    have h1 : DifferentiableAt ℂ Θ.symm w := (hΘ_inv w hwΘ).differentiableAt
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (Θ.symm w) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
        (hΘ_sub (Θ.map_target hwΘ)).1.1
    exact (h2.comp w h1.mdifferentiableAt).mdifferentiableWithinAt
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X :=
    mem_maximalAtlas_one_of_mdifferentiableOn he_mdiff he_symm_mdiff
  refine ⟨r, e, hr_pos, he_max, hx_e, hex, he_sub, he_target, ?_⟩
  intro w hw
  have hw_t : w ∈ e.target := he_target.symm ▸ hw
  have hwΘ : w ∈ Θ.target := hr_sub hw
  have hy_e : e.symm w ∈ e.source := e.map_target hw_t
  have hz_Θ : Θ.symm w ∈ Θ.source := Θ.map_target hwΘ
  have hy_c : e.symm w ∈ c.source := hy_e.1
  have htr := q.coeff_eq_coeff_mul_deriv_sq (chart_mem_maximalAtlas x) he_max hy_c hy_e
  rw [e.right_inv hw_t] at htr
  have hcey : c (e.symm w) = Θ.symm w := by
    change c (c.symm (Θ.symm w)) = Θ.symm w
    exact c.right_inv (hΘ_sub hz_Θ).1.1
  have hcomp_eq : (c ∘ e.symm) =ᶠ[𝓝 w] Θ.symm := by
    filter_upwards [Θ.open_target.mem_nhds hwΘ] with u hu
    change c (c.symm (Θ.symm u)) = Θ.symm u
    exact c.right_inv (hΘ_sub (Θ.map_target hu)).1.1
  have hderiv_eq : deriv (c ∘ e.symm) w = deriv Θ.symm w := hcomp_eq.deriv_eq
  have hchain : deriv Θ (Θ.symm w) * deriv Θ.symm w = 1 := by
    have hcomp_id : Θ ∘ Θ.symm =ᶠ[𝓝 w] id := by
      filter_upwards [Θ.open_target.mem_nhds hwΘ] with u hu
      exact Θ.right_inv hu
    have hd1 : HasDerivAt Θ (deriv Θ (Θ.symm w)) (Θ.symm w) := by
      rw [hΘ_coe]; exact (hΘ_ana _ hz_Θ).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt Θ.symm (deriv Θ.symm w) w :=
      (hΘ_inv _ hwΘ).differentiableAt.hasDerivAt
    exact (hd1.comp w hd2).unique ((hasDerivAt_id w).congr_of_eventuallyEq hcomp_id)
  have hΦ_at : ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * (Φ (Θ.symm w)) ^ m * (deriv Φ (Θ.symm w)) ^ 2 =
      q.coeff c (Θ.symm w) := (hΘ_sub hz_Θ).2
  have hΘw : Φ (Θ.symm w) = w := by rw [← hΘ_coe, Θ.right_inv hwΘ]
  rw [htr, hcey, hderiv_eq, ← hΦ_at, hΘw, ← hΘ_coe]
  calc
    (((↑(m + 2) / 2) ^ 2 * w ^ m * deriv (⇑Θ) (Θ.symm w) ^ 2) * deriv (⇑Θ.symm) w ^ 2)
      = (↑(m + 2) / 2) ^ 2 * w ^ m * (deriv (⇑Θ) (Θ.symm w) * deriv (⇑Θ.symm) w) ^ 2 := by ring
    _ = (↑(m + 2) / 2) ^ 2 * w ^ m := by rw [hchain]; ring

end LocalFlatNormalForm


end TauCeti.RiemannSurface
