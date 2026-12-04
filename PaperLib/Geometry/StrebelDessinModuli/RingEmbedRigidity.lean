module

public import PaperLib.Geometry.StrebelDessinModuli.LocalFlatChart

import PaperLib.Geometry.StrebelDessinModuli.ClosedTrajectoryObstruction
import PaperLib.Geometry.StrebelDessinModuli.RingDomainUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Pullback of Strebel Witnesses and Local Ring-Domain Scaling Rigidity

* `StrebelWitness.pullbackDiffeomorph`: pullback of a bundled `StrebelWitness` along a
  biholomorphism.
* `norm_scale_le_one_of_local_ring_embed`: any injective holomorphic local ring-domain embedding on
  `Metric.ball 0 1` sending `0` to a pole `p` and pulling back `q` to the standard pole normal form
  factors through `W.φ p` by a scalar `c` with `0 < ‖c‖ ≤ 1`.
-/

public noncomputable section

open Complex Filter IsManifold Metric Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

/-! ### 1. Pulling Back a Bundled `StrebelWitness` Along a Biholomorphism -/

section WitnessPullback

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y]

/-- Pull back a bundled `StrebelWitness q P L` along a biholomorphism `e : Y ≃ₘ^(⊤) X` to obtain a
witness for `q.pullback e` on `P.map e.symm.toEquiv.toEmbedding`. -/
@[expose] def StrebelWitness.pullbackDiffeomorph {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (W : StrebelWitness q P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    StrebelWitness (q.pullback e) (P.map e.symm.toEquiv.toEmbedding) (L ∘ e) where
  U p := e ⁻¹' W.U ⟨e p.1, by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp p.2
    simpa [← hxe] using hx⟩
  φ p z := e.symm (W.φ ⟨e p.1, by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp p.2
    simpa [← hxe] using hx⟩ z)
  ψ p y := W.ψ ⟨e p.1, by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp p.2
    simpa [← hxe] using hx⟩ (e y)
  isOpen_U p := (W.isOpen_U _).preimage e.continuous
  mem_U p := W.mem_U _
  pairwise_disjoint p₁ p₂ hne := by
    have hne' : (⟨e p₁.1, by
        obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp p₁.2
        simpa [← hxe] using hx⟩ : P) ≠ ⟨e p₂.1, by
        obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp p₂.2
        simpa [← hxe] using hx⟩ := fun h ↦
      hne (Subtype.ext (e.injective (congrArg Subtype.val h)))
    exact (W.pairwise_disjoint hne').preimage e
  dense_iUnion := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
    obtain ⟨y₀, hy₀⟩ := hUne
    have hne' : (e.symm ⁻¹' U).Nonempty := ⟨e y₀, by simpa using hy₀⟩
    obtain ⟨x, hxU, hxW⟩ := dense_iff_inter_open.mp W.dense_iUnion _ hU' hne'
    obtain ⟨p, hxp⟩ := mem_iUnion.mp hxW
    have hp_mem : e.symm p.1 ∈ P.map e.symm.toEquiv.toEmbedding :=
      Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩
    refine ⟨e.symm x, hxU, mem_iUnion.mpr ⟨⟨e.symm p.1, hp_mem⟩, ?_⟩⟩
    change e (e.symm x) ∈ W.U ⟨e (e.symm p.1), _⟩
    simpa only [e.apply_symm_apply] using hxp
  mapsTo_φ p z hz := by
    change e (e.symm (W.φ _ z)) ∈ W.U _
    rw [e.apply_symm_apply]
    exact W.mapsTo_φ _ hz
  mapsTo_ψ p y hy := W.mapsTo_ψ _ hy
  leftInvOn p z hz := by
    change W.ψ _ (e (e.symm (W.φ _ z))) = z
    rw [e.apply_symm_apply]
    exact W.leftInvOn _ hz
  rightInvOn p y hy := by
    change e.symm (W.φ _ (W.ψ _ (e y))) = y
    rw [W.rightInvOn _ hy, e.symm_apply_apply]
  φ_zero p := by
    rw [W.φ_zero, e.symm_apply_apply]
  mdiff_φ p :=
    (e.symm.contMDiff.mdifferentiable (by simp)).comp_mdifferentiableOn (W.mdiff_φ _)
  mdiff_ψ p :=
    (W.mdiff_ψ _).comp (e.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
      (fun _ hy ↦ hy)
  coeff_pullback_φ p z hz := by
    let pX : P := ⟨e p.1, by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp p.2
      simpa [← hxe] using hx⟩
    have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
    have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
    have hφ_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ e.symm (W.φ pX w)) z :=
      (hes_md (W.φ pX z)).comp z ((W.mdiff_φ pX z hz.1).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds hz.1))
    have hcomp_eq : (e ∘ fun w ↦ e.symm (W.φ pX w)) = W.φ pX :=
      funext fun w ↦ e.apply_symm_apply _
    have hpt : ((q.pullback e).pullback (fun w ↦ e.symm (W.φ pX w))) z =
        (q.pullback (W.φ pX)) z := by
      rw [← q.pullback_comp_apply hφ_at (he_md _), hcomp_eq]
    have hcoeff_eq : ((q.pullback e).pullback (fun w ↦ e.symm (W.φ pX w))).coeff
        (OpenPartialHomeomorph.refl ℂ) z =
        (q.pullback (W.φ pX)).coeff (OpenPartialHomeomorph.refl ℂ) z := by
      change (((q.pullback e).pullback (fun w ↦ e.symm (W.φ pX w))) z) _ _ =
        ((q.pullback (W.φ pX)) z) _ _
      rw [hpt]
    rw [hcoeff_eq]
    exact W.coeff_pullback_φ pX z hz

omit [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] in
/-- Ring domain `U` of a pulled-back witness. -/
@[simp] theorem StrebelWitness.pullbackDiffeomorph_U {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (W : StrebelWitness q P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (p : P.map e.symm.toEquiv.toEmbedding) {hp : e p.1 ∈ P} :
    (W.pullbackDiffeomorph e).U p = e ⁻¹' W.U ⟨e p.1, hp⟩ := rfl

omit [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] in
/-- Ring parametrization `φ` of a pulled-back witness. -/
@[simp] theorem StrebelWitness.pullbackDiffeomorph_φ {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (W : StrebelWitness q P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (p : P.map e.symm.toEquiv.toEmbedding) {hp : e p.1 ∈ P} (z : ℂ) :
    (W.pullbackDiffeomorph e).φ p z = e.symm (W.φ ⟨e p.1, hp⟩ z) := rfl

omit [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] in
/-- Ring coordinate `ψ` of a pulled-back witness. -/
@[simp] theorem StrebelWitness.pullbackDiffeomorph_ψ {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (W : StrebelWitness q P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (p : P.map e.symm.toEquiv.toEmbedding) {hp : e p.1 ∈ P} (y : Y) :
    (W.pullbackDiffeomorph e).ψ p y = W.ψ ⟨e p.1, hp⟩ (e y) := rfl

end WitnessPullback

/-! ### 2. Scaling Rigidity of Local Ring-Domain Embeddings -/

section LocalRingEmbed

private theorem deriv_comp_exp {z₀ α : ℂ} (ζ : ℂ) :
    deriv (fun w : ℂ ↦ z₀ * Complex.exp (α * w)) ζ = α * (z₀ * Complex.exp (α * ζ)) := by
  have h1 : HasDerivAt (fun w : ℂ ↦ α * w) α ζ := by
    simpa using (hasDerivAt_id ζ).const_mul α
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (α * w)) (Complex.exp (α * ζ) * α) ζ :=
    (Complex.hasDerivAt_exp (α * ζ)).comp ζ h1
  rw [(h2.const_mul z₀).deriv]; ring

/-- Any injective holomorphic map `h : ball 0 1 → X` sending `0` to a pole `p ∈ P` and pulling `q`
back to `-(L p / (2π))² / z² dz²` on `ball 0 1 \ {0}` factors through the ring-domain chart `W.φ p`
as `h z = W.φ p (c * z)` for some scalar `c` with `0 < ‖c‖ ≤ 1`. -/
theorem norm_scale_le_one_of_local_ring_embed
    {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) (W : StrebelWitness q P L)
    (p : P) {h : ℂ → X}
    (hh_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (Metric.ball 0 1))
    (hh_inj : Set.InjOn h (Metric.ball 0 1))
    (hh_zero : h 0 = p.1)
    (hh_coeff : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      (q.pullback h).coeff (OpenPartialHomeomorph.refl ℂ) z =
        -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2) :
    ∃ c : ℂ, 0 < ‖c‖ ∧ ‖c‖ ≤ 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, h z = W.φ p (c * z) := by
  have hL_pos : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
  have hL_ne : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hC_ne : -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hL_ne h2pi_ne))
  have hh_cont0 : ContinuousAt h 0 :=
    (hh_mdiff 0 (Metric.mem_ball_self zero_lt_one)).continuousWithinAt.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  obtain ⟨r₀', hr₀'_pos, hr₀'⟩ := Metric.mem_nhds_iff.mp
    (hh_cont0.preimage_mem_nhds ((W.isOpen_U p).mem_nhds (hh_zero ▸ W.mem_U p)))
  let r₀ : ℝ := min 1 r₀'
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one hr₀'_pos
  have hr₀_le : r₀ ≤ 1 := min_le_left _ _
  have hh_maps_U : ∀ z ∈ Metric.ball (0 : ℂ) r₀, h z ∈ W.U p :=
    fun z hz ↦ hr₀' (Metric.ball_subset_ball (min_le_right _ _) hz)
  let g : ℂ → ℂ := W.ψ p ∘ h
  have hg_zero : g 0 = 0 := by simp [g, hh_zero]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r₀) := fun z hz ↦ by
    have hmd := ((W.mdiff_ψ p (h z) (hh_maps_U z hz)).mdifferentiableAt
      ((W.isOpen_U p).mem_nhds (hh_maps_U z hz))).comp z
      ((hh_mdiff z (Metric.ball_subset_ball hr₀_le hz)).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr₀_le hz)))
    exact hmd.differentiableAt.differentiableWithinAt
  have hg_maps_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₀, g z ∈ Metric.ball (0 : ℂ) 1 :=
    fun z hz ↦ W.mapsTo_ψ p (hh_maps_U z hz)
  have hg_ne_zero : ∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, g z ≠ 0 := by
    intro z ⟨hz, hz0⟩ hgz
    have hhz : h z = p.1 := (W.ψ_eq_zero_iff (hh_maps_U z hz)).mp hgz
    exact hz0 (hh_inj (Metric.ball_subset_ball hr₀_le hz) (Metric.mem_ball_self zero_lt_one)
      (hhz.trans hh_zero.symm))
  have hg_ode : ∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, (z * deriv g z) ^ 2 = (g z) ^ 2 := by
    intro z ⟨hz, hz0⟩
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr₀_le hz
    have hgz_ball : g z ∈ Metric.ball (0 : ℂ) 1 := hg_maps_ball z hz
    have hgz0 : g z ≠ 0 := hg_ne_zero z ⟨hz, hz0⟩
    have hcoeff_chart :
        q.coeff (W.chart p) (g z) = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / (g z) ^ 2 := by
      have hpb := q.coeff_pullback refl_mem_maximalAtlas_one (W.chart_mem_maximalAtlas p)
        (mem_univ (g z)) (W.mapsTo_φ p hgz_ball)
        ((W.mdiff_φ p (g z) hgz_ball).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hgz_ball))
      have hψφ : ((W.chart p ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 (g z)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hgz_ball] with w hw
        exact W.leftInvOn p hw
      have hderiv1 :
          deriv ((W.chart p ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) (g z) = 1 := by
        rw [hψφ.deriv_eq]; exact deriv_id (g z)
      have hcg : W.chart p (W.φ p (g z)) = g z := W.leftInvOn p hgz_ball
      rw [OpenPartialHomeomorph.refl_apply, id_eq, hcg, hderiv1, one_pow, mul_one] at hpb
      rw [← hpb]
      exact W.coeff_pullback_φ p (g z) ⟨hgz_ball, hgz0⟩
    have hpb_h := q.coeff_pullback refl_mem_maximalAtlas_one (W.chart_mem_maximalAtlas p)
      (mem_univ z) (hh_maps_U z hz)
      ((hh_mdiff z hz1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hz1))
    rw [OpenPartialHomeomorph.refl_apply, id_eq] at hpb_h
    have hchart_eq : ((W.chart p ∘ h) ∘ (OpenPartialHomeomorph.refl ℂ).symm) = g := rfl
    rw [hchart_eq] at hpb_h
    have hch_z : W.chart p (h z) = g z := rfl
    rw [hch_z, hcoeff_chart, hh_coeff z ⟨hz1, hz0⟩] at hpb_h
    have hdiv : (1 : ℂ) / z ^ 2 = (1 / (g z) ^ 2) * (deriv g z) ^ 2 := by
      apply mul_left_cancel₀ hC_ne
      calc -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) * (1 / z ^ 2)
          = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2 := by ring
        _ = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / (g z) ^ 2 * (deriv g z) ^ 2 := hpb_h
        _ = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) * (1 / (g z) ^ 2 * (deriv g z) ^ 2) := by ring
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hg2 : (g z) ^ 2 ≠ 0 := pow_ne_zero 2 hgz0
    calc (z * deriv g z) ^ 2
        = (g z) ^ 2 * (z ^ 2 * (1 / (g z) ^ 2 * (deriv g z) ^ 2)) := by
            field_simp [hg2]
      _ = (g z) ^ 2 * (z ^ 2 * (1 / z ^ 2)) := by rw [← hdiv]
      _ = (g z) ^ 2 := by rw [mul_one_div, div_self hz2, mul_one]
  have hg_ana0 : AnalyticAt ℂ g 0 :=
    (hg_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr₀_pos)
  have hg_ord_nt : analyticOrderAt g 0 ≠ ⊤ := by
    intro htop
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (analyticOrderAt_eq_top.mp htop)
    let w : ℂ := ((min (r₀ / 2) (ε / 2) : ℝ) : ℂ)
    have hw_pos : 0 < min (r₀ / 2) (ε / 2) := lt_min (half_pos hr₀_pos) (half_pos hε_pos)
    have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hw_r₀ : w ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
    have hw_ε : dist w 0 < ε := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
    exact hg_ne_zero w ⟨hw_r₀, hw_ne⟩ (hε hw_ε)
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hg_ord_nt
  obtain ⟨v, hv_ana, hv0, hgv⟩ := (hg_ana0.analyticOrderAt_eq_natCast).mp hk_eq.symm
  have hk_ne0 : k ≠ 0 := by
    intro hk0; subst hk0
    exact hv0 ((by simpa using hgv.self_of_nhds : g 0 = v 0).symm.trans hg_zero)
  have hgv' : g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z ^ k * v z :=
    hgv.mono fun z hz ↦ by simpa [smul_eq_mul] using hz
  have hk_eq1 : k = 1 := by
    have hv_diff : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ v z :=
      hv_ana.eventually_analyticAt.mono fun _ hz ↦ hz.differentiableAt
    have hderiv_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
        z * deriv g z = z ^ k * ((k : ℂ) * v z + z * deriv v z) := by
      filter_upwards [hgv'.eventuallyEq_nhds, hv_diff] with z hzg hzv
      have hhd : HasDerivAt (fun w : ℂ ↦ w ^ k * v w)
          ((k : ℂ) * z ^ (k - 1) * v z + z ^ k * deriv v z) z := by
        have hp : HasDerivAt (fun w : ℂ ↦ w ^ k) ((k : ℂ) * z ^ (k - 1)) z := by
          simpa using (hasDerivAt_pow k z)
        simpa [mul_comm, mul_assoc, mul_left_comm] using hp.fun_mul hzv.hasDerivAt
      rw [hzg.deriv_eq, hhd.deriv]
      have hzk : z * z ^ (k - 1) = z ^ k := by
        cases k with
        | zero => exact absurd rfl hk_ne0
        | succ m => simp [pow_succ']
      calc z * ((k : ℂ) * z ^ (k - 1) * v z + z ^ k * deriv v z)
          = (k : ℂ) * (z * z ^ (k - 1)) * v z + z ^ k * (z * deriv v z) := by ring
        _ = z ^ k * ((k : ℂ) * v z + z * deriv v z) := by rw [hzk]; ring
    have hsq_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ((k : ℂ) * v z + z * deriv v z) ^ 2 = (v z) ^ 2 := by
      filter_upwards [nhdsWithin_le_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)),
        self_mem_nhdsWithin, nhdsWithin_le_nhds hgv', nhdsWithin_le_nhds hderiv_ev]
        with z hz hz0 hgz hdz
      have hode := hg_ode z ⟨hz, hz0⟩
      rw [hdz, hgz, mul_pow, mul_pow] at hode
      exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero k hz0)) hode
    have hlim_l : Tendsto (fun z : ℂ ↦ ((k : ℂ) * v z + z * deriv v z) ^ 2) (𝓝[≠] 0)
        (𝓝 (((k : ℂ) * v 0 + 0 * deriv v 0) ^ 2)) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ ((k : ℂ) * v z + z * deriv v z) ^ 2) 0 :=
        ((continuousAt_const.mul hv_ana.continuousAt).add
          (continuousAt_id.mul hv_ana.deriv.continuousAt)).pow 2
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_r : Tendsto (fun z : ℂ ↦ (v z) ^ 2) (𝓝[≠] 0) (𝓝 ((v 0) ^ 2)) :=
      (hv_ana.continuousAt.pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_eq : ((k : ℂ) * v 0 + 0 * deriv v 0) ^ 2 = (v 0) ^ 2 :=
      tendsto_nhds_unique (hlim_l.congr' hsq_ev) hlim_r
    simp only [zero_mul, add_zero, mul_pow] at hlim_eq
    have hk2 : ((k : ℂ) ^ 2) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hv0); simpa using hlim_eq
    have hk2_nat : k * k = 1 := by
      have h := congrArg Complex.re hk2
      have hre : ((k : ℂ) ^ 2).re = (k : ℝ) * (k : ℝ) := by
        rw [sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre, Complex.one_re] at h
      exact_mod_cast h
    nlinarith
  let u : ℂ → ℂ := dslope g 0
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 r₀) :=
    (Complex.differentiableOn_dslope
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).mpr hg_diff
  have hu_mul : ∀ z : ℂ, z * u z = g z := fun z ↦ by
    simpa [u, hg_zero, smul_eq_mul] using sub_smul_dslope g 0 z
  have hu0 : u 0 = v 0 := by
    have hev_u : u =ᶠ[𝓝[≠] 0] v := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgv'] with z hz0 hgz
      have h1 : z * u z = z * v z := by
        rw [hu_mul z]; simpa [hk_eq1] using hgz
      exact mul_left_cancel₀ hz0 h1
    have hcont_u : ContinuousAt u 0 :=
      (hu_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt
    exact tendsto_nhds_unique (hcont_u.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev_u)
      (hv_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hu_ana0 : AnalyticAt ℂ u 0 :=
    (hu_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr₀_pos)
  have h2u_cont : ContinuousAt (fun z ↦ 2 * u z + z * deriv u z) 0 :=
    (continuousAt_const.mul hu_ana0.continuousAt).add
      (continuousAt_id.mul hu_ana0.deriv.continuousAt)
  have h2u_ne0 : 2 * u 0 + 0 * deriv u 0 ≠ 0 := by
    rw [zero_mul, add_zero, hu0]; exact mul_ne_zero two_ne_zero hv0
  obtain ⟨r₁', hr₁'_pos, hr₁'⟩ := Metric.mem_nhds_iff.mp (h2u_cont.eventually_ne h2u_ne0)
  let r₁ : ℝ := min r₀ r₁'
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hr₁'_pos
  have hderiv_u_zero : ∀ z ∈ Metric.ball (0 : ℂ) r₁, deriv u z = 0 := by
    have hne0 : ∀ z ∈ Metric.ball (0 : ℂ) r₁ \ {0}, deriv u z = 0 := by
      intro z ⟨hz, hz0⟩
      have hzr₀ : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball (min_le_left _ _) hz
      have hdu : HasDerivAt u (deriv u z) z :=
        (hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hzr₀)).hasDerivAt
      have hdg : HasDerivAt g (u z + z * deriv u z) z := by
        have hmul := (hasDerivAt_id' z).fun_mul hdu
        rw [show (fun w : ℂ ↦ w * u w) = g from funext hu_mul] at hmul
        simpa [one_mul] using hmul
      have hode := hg_ode z ⟨hzr₀, hz0⟩
      rw [hdg.deriv, ← hu_mul z] at hode
      have hfac : z ^ 2 * (z * deriv u z * (2 * u z + z * deriv u z)) = 0 := by
        linear_combination hode
      have hfac1 : z * deriv u z * (2 * u z + z * deriv u z) = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hz0)
      have hfac2 : z * deriv u z = 0 :=
        (mul_eq_zero.mp hfac1).resolve_right (hr₁' (Metric.ball_subset_ball (min_le_right _ _) hz))
      exact (mul_eq_zero.mp hfac2).resolve_left hz0
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hev0 : deriv u =ᶠ[𝓝[≠] 0] 0 := by
        filter_upwards [nhdsWithin_le_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)),
          self_mem_nhdsWithin] with w hw hw0
        exact hne0 w ⟨hw, hw0⟩
      exact tendsto_nhds_unique
        (hu_ana0.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev0)
        tendsto_const_nhds
    · exact hne0 z ⟨hz, hz0⟩
  let c : ℂ := u 0
  have hc_ne : c ≠ 0 := by dsimp only [c]; rw [hu0]; exact hv0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hu_const : ∀ z ∈ Metric.ball (0 : ℂ) r₁, u z = c := fun z hz ↦
    IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball (0 : ℂ) r₁).isPreconnected
      (hu_diff.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun w hw ↦ hderiv_u_zero w hw) hz (Metric.mem_ball_self hr₁_pos)
  have hh_eq_loc : h =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ W.φ p (c * z)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with z hz
    have hzr₀ : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hgz : g z = c * z := by rw [← hu_mul z, hu_const z hz, mul_comm]
    rw [← hgz]
    exact (W.rightInvOn p (hh_maps_U z hzr₀)).symm
  let R : ℝ := min 1 ‖c‖⁻¹
  have hR_pos : 0 < R := lt_min zero_lt_one (inv_pos.mpr hc_pos)
  have hh_eq_R : Set.EqOn h (fun z ↦ W.φ p (c * z)) (Metric.ball 0 R) := by
    refine eqOn_of_mdifferentiableOn_of_eventuallyEq Metric.isOpen_ball
      (convex_ball 0 R).isPreconnected
      (hh_mdiff.mono (Metric.ball_subset_ball (min_le_left _ _))) ?_
      (Metric.mem_ball_self hR_pos) hh_eq_loc
    have hmul_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ c * z) (Metric.ball 0 R) :=
      (differentiable_id.const_mul c).mdifferentiable.mdifferentiableOn
    refine (W.mdiff_φ p).comp hmul_md fun z hz ↦ ?_
    rw [Set.mem_preimage, mem_ball_zero_iff, norm_mul]
    calc ‖c‖ * ‖z‖ < ‖c‖ * ‖c‖⁻¹ :=
          mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)) hc_pos
      _ = 1 := mul_inv_cancel₀ hc_pos.ne'
  have hc_le : ‖c‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hr_lt1 : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hR_eq : R = ‖c‖⁻¹ := min_eq_right hr_lt1.le
    let α : ℂ := ((2 * Real.pi / L p.1 : ℝ) : ℂ) * Complex.I
    let γ : ℝ → X := fun t ↦ h (c⁻¹ * Complex.exp (α * (t : ℂ)))
    have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (α * (t : ℂ))‖ = 1 := fun t ↦ by
      rw [Complex.norm_exp]; simp [α, Complex.mul_re]
    have hnorm_arg : ∀ t : ℝ, ‖c⁻¹ * Complex.exp (α * (t : ℂ))‖ = ‖c‖⁻¹ := fun t ↦ by
      rw [norm_mul, norm_inv, hnorm_exp, mul_one]
    have hper : ∀ t : ℝ, γ (t + L p.1) = γ t := fun t ↦ by
      simp only [γ]; congr 2
      have harg : α * ((t + L p.1 : ℝ) : ℂ) = α * (t : ℂ) + 2 * Real.pi * Complex.I := by
        simp only [α, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        field_simp [hL_ne]
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hcrit : ∀ t : ℝ, γ t ∈ W.criticalSet := by
      intro t
      rw [W.mem_criticalSet_iff]
      intro p' hmem
      let z₀ : ℂ := c⁻¹ * Complex.exp (α * (t : ℂ))
      have hz₀_norm : ‖z₀‖ = ‖c‖⁻¹ := hnorm_arg t
      have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hz₀_norm]; exact hr_lt1
      have hh_cont_z₀ : ContinuousAt h z₀ :=
        (hh_mdiff z₀ hz₀_ball).continuousWithinAt.continuousAt
          (Metric.isOpen_ball.mem_nhds hz₀_ball)
      have hrad_tend : Tendsto (fun s : ℝ ↦ (s : ℂ) * z₀) (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
        have hcont : Continuous (fun s : ℝ ↦ (s : ℂ) * z₀) :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hrad_in_p' : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), h ((s : ℂ) * z₀) ∈ W.U p' :=
        (hh_cont_z₀.tendsto.comp hrad_tend).eventually ((W.isOpen_U p').mem_nhds hmem)
      have hrad_in_Ioo : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsLT zero_lt_one
      have hrad_eq_φ : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ),
          h ((s : ℂ) * z₀) = W.φ p ((s : ℂ) * Complex.exp (α * (t : ℂ))) := by
        filter_upwards [hrad_in_Ioo] with s hs
        have hsz_R : (s : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, hR_eq, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs.1.le, hz₀_norm]
          exact mul_lt_of_lt_one_left (inv_pos.mpr hc_pos) hs.2
        rw [hh_eq_R hsz_R]; dsimp only
        rw [show c * ((s : ℂ) * z₀) = (s : ℂ) * Complex.exp (α * (t : ℂ)) by
          simp only [z₀]; field_simp [hc_ne]]
      have hp'_eq : p' = p := by
        obtain ⟨s, hsIoo, hsp', hsφ⟩ := (hrad_in_Ioo.and (hrad_in_p'.and hrad_eq_φ)).exists
        have hsp : h ((s : ℂ) * z₀) ∈ W.U p := by
          rw [hsφ]
          refine W.mapsTo_φ p ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hsIoo.1.le, hnorm_exp, mul_one]; exact hsIoo.2
        by_contra hne
        exact Set.disjoint_left.mp (W.pairwise_disjoint hne) hsp' hsp
      rcases hp'_eq with rfl
      have hψ_cont : ContinuousAt (fun s : ℝ ↦ ‖W.ψ p' (h ((s : ℂ) * z₀))‖) (1 : ℝ) := by
        have h1 : ContinuousAt (W.ψ p') (h z₀) :=
          (W.continuousOn_ψ p' (h z₀) hmem).continuousAt ((W.isOpen_U p').mem_nhds hmem)
        have h2 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * z₀) (1 : ℝ) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousAt
        have hh_at1 : ContinuousAt h (((1 : ℝ) : ℂ) * z₀) := by simpa using hh_cont_z₀
        have h3 : ContinuousAt (fun s : ℝ ↦ h ((s : ℂ) * z₀)) (1 : ℝ) :=
          ContinuousAt.comp (g := h) (f := fun s : ℝ ↦ (s : ℂ) * z₀) hh_at1 h2
        have h1' : ContinuousAt (W.ψ p') (h (((1 : ℝ) : ℂ) * z₀)) := by simpa using h1
        exact (ContinuousAt.comp (g := W.ψ p')
          (f := fun s : ℝ ↦ h ((s : ℂ) * z₀)) h1' h3).norm
      have hlim_lt : Tendsto (fun s : ℝ ↦ ‖W.ψ p' (h ((s : ℂ) * z₀))‖) (𝓝[<] (1 : ℝ))
          (𝓝 ‖W.ψ p' (h z₀)‖) := by
        simpa using hψ_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_one : Tendsto (fun s : ℝ ↦ ‖W.ψ p' (h ((s : ℂ) * z₀))‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
          continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
        refine hid.congr' ?_
        filter_upwards [hrad_in_Ioo, hrad_eq_φ] with s hsIoo hsφ
        have hsb : (s : ℂ) * Complex.exp (α * (t : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hsIoo.1.le, hnorm_exp, mul_one]; exact hsIoo.2
        rw [hsφ, W.leftInvOn p' hsb, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hsIoo.1.le, hnorm_exp, mul_one]
      have heq1 : ‖W.ψ p' (h z₀)‖ = 1 := tendsto_nhds_unique hlim_lt hlim_one
      have hlt1 : ‖W.ψ p' (h z₀)‖ < 1 := mem_ball_zero_iff.mp (W.mapsTo_ψ p' hmem)
      linarith
    have hflat : ∀ t : ℝ, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
        0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ γ t ∈ e.source ∧ e (γ t) = 0 ∧
        e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
        (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) ∧
        (∀ s : ℝ, |s| < r → γ (t + s) = e.symm (s : ℂ)) := by
      intro t
      let z₀ : ℂ := c⁻¹ * Complex.exp (α * (t : ℂ))
      let E₀ : ℂ → ℂ := fun ζ ↦ z₀ * Complex.exp (α * ζ)
      let E : ℂ → X := h ∘ E₀
      have hE₀_zero : E₀ 0 = z₀ := by simp [E₀]
      have hE_zero : E 0 = γ t := by simp [E, E₀, z₀, γ]
      have hE₀_ball0 : E₀ 0 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [hE₀_zero, mem_ball_zero_iff]; exact (hnorm_arg t).trans_lt hr_lt1
      have hE₀_cont : Continuous E₀ :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
      obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp
        (hE₀_cont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hE₀_ball0))
      have hE₀_diff_all : Differentiable ℂ E₀ :=
        (differentiable_const z₀).mul
          (Complex.differentiable_exp.comp (differentiable_id.const_mul α))
      have hE_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E (Metric.ball 0 r₁) :=
        hh_mdiff.comp hE₀_diff_all.mdifferentiable.mdifferentiableOn (fun ζ hζ ↦ hr₁_ball hζ)
      have hE_pullback : ∀ ζ ∈ Metric.ball (0 : ℂ) r₁,
          (q.pullback E).coeff (OpenPartialHomeomorph.refl ℂ) ζ = 1 := by
        intro ζ hζ
        have hE₀_ne : E₀ ζ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (inv_ne_zero hc_ne) (Complex.exp_ne_zero _))
            (Complex.exp_ne_zero _)
        have hE₀_diff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E₀ ζ := (hE₀_diff_all ζ).mdifferentiableAt
        have hh_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h (E₀ ζ) :=
          (hh_mdiff (E₀ ζ) (hr₁_ball hζ)).mdifferentiableAt
            (Metric.isOpen_ball.mem_nhds (hr₁_ball hζ))
        have hcomp_pb : (q.pullback E).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
            ((q.pullback h).pullback E₀).coeff (OpenPartialHomeomorph.refl ℂ) ζ := by
          have hpt := q.pullback_comp_apply hE₀_diff hh_at
          change (q.pullback (h ∘ E₀) ζ) _ _ = (((q.pullback h).pullback E₀) ζ) _ _
          rw [hpt]
        rw [hcomp_pb]
        have hpb := (q.pullback h).coeff_pullback refl_mem_maximalAtlas_one
          refl_mem_maximalAtlas_one (mem_univ ζ) (mem_univ (E₀ ζ)) hE₀_diff
        simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
          Function.comp_def, id_eq] at hpb
        rw [hpb, hh_coeff (E₀ ζ) ⟨hr₁_ball hζ, hE₀_ne⟩, deriv_comp_exp]
        have hα2 : α ^ 2 = -(((2 * (Real.pi : ℂ) / (L p.1 : ℂ))) ^ 2) := by
          simp only [α, mul_pow, Complex.I_sq, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          ring
        have hE₀2 : (E₀ ζ) ^ 2 ≠ 0 := pow_ne_zero 2 hE₀_ne
        calc -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / (E₀ ζ) ^ 2 * (α * E₀ ζ) ^ 2
            = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) * α ^ 2 * ((E₀ ζ) ^ 2 / (E₀ ζ) ^ 2) := by ring
          _ = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) *
                (-(((2 * (Real.pi : ℂ) / (L p.1 : ℂ))) ^ 2)) * 1 := by
              rw [hα2, div_self hE₀2]
          _ = 1 := by field_simp [hL_ne, h2pi_ne]
      let cX := chartAt ℂ (γ t)
      have hE_cont0 : ContinuousAt E 0 :=
        (hE_mdiff 0 (Metric.mem_ball_self hr₁_pos)).continuousWithinAt.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
        (hE_cont0.preimage_mem_nhds (cX.open_source.mem_nhds (hE_zero ▸ mem_chart_source ℂ (γ t))))
      let r₃ : ℝ := min r₁ r₂
      have hr₃_pos : 0 < r₃ := lt_min hr₁_pos hr₂_pos
      let F : ℂ → ℂ := cX ∘ E
      have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 r₃) := fun ζ hζ ↦ by
        have hmd := (mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (γ t))
          (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hζ))).comp ζ
          ((hE_mdiff ζ (Metric.ball_subset_ball (min_le_left _ _) hζ)).mdifferentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hζ)))
        exact hmd.differentiableAt.differentiableWithinAt
      have hF_ana0 : AnalyticAt ℂ F 0 :=
        (hF_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr₃_pos)
      have hF_deriv_ne : deriv F 0 ≠ 0 := by
        intro hd0
        have hpb0 := q.coeff_pullback refl_mem_maximalAtlas_one
          (IsManifold.chart_mem_maximalAtlas (γ t)) (mem_univ (0 : ℂ))
          (hE_zero ▸ mem_chart_source ℂ (γ t))
          ((hE_mdiff 0 (Metric.mem_ball_self hr₁_pos)).mdifferentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)))
        simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id_eq] at hpb0
        have hF_eq : ((cX ∘ E) ∘ id) = F := rfl
        rw [hF_eq, hd0, zero_pow two_ne_zero, mul_zero,
          hE_pullback 0 (Metric.mem_ball_self hr₁_pos)] at hpb0
        exact one_ne_zero hpb0
      let hF_sf := hF_ana0.hasStrictDerivAt.hasStrictFDerivAt_equiv hF_deriv_ne
      let φ_loc := hF_sf.toOpenPartialHomeomorph F
      let e₀ : OpenPartialHomeomorph X ℂ := cX.trans φ_loc.symm
      have he₀_src : γ t ∈ e₀.source := by
        refine ⟨mem_chart_source ℂ (γ t), ?_⟩
        change cX (γ t) ∈ φ_loc.target
        rw [← hE_zero]
        exact hF_sf.image_mem_toOpenPartialHomeomorph_target
      have he₀_zero : e₀ (γ t) = 0 := by
        change φ_loc.symm (cX (γ t)) = 0
        rw [← hE_zero]
        exact φ_loc.left_inv hF_sf.mem_toOpenPartialHomeomorph_source
      have hP_open : IsOpen ((P : Set X)ᶜ) := (Finset.finite_toSet P).isClosed.isOpen_compl
      have hγ_notP : γ t ∈ (P : Set X)ᶜ := W.notMem_poles_of_mem_criticalSet (hcrit t)
      have htgt_mem : (0 : ℂ) ∈ e₀.target := he₀_zero ▸ e₀.map_source he₀_src
      have he₀_symm_cont0 : ContinuousAt e₀.symm 0 := e₀.continuousAt_symm htgt_mem
      have he₀_symm0 : e₀.symm 0 = γ t := by rw [← he₀_zero, e₀.left_inv he₀_src]
      have hnhds : e₀.target ∩ (e₀.symm ⁻¹' (P : Set X)ᶜ) ∩
          (φ_loc.source ∩ Metric.ball 0 r₃) ∈ 𝓝 (0 : ℂ) :=
        Filter.inter_mem
          (Filter.inter_mem (e₀.open_target.mem_nhds htgt_mem)
            (he₀_symm_cont0.preimage_mem_nhds (hP_open.mem_nhds (he₀_symm0.symm ▸ hγ_notP))))
          (Filter.inter_mem (φ_loc.open_source.mem_nhds hF_sf.mem_toOpenPartialHomeomorph_source)
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₃_pos)))
      obtain ⟨r₄, hr₄_pos, hr₄⟩ := Metric.mem_nhds_iff.mp hnhds
      let e : OpenPartialHomeomorph X ℂ :=
        (e₀.symm.restrOpen (Metric.ball 0 r₄) Metric.isOpen_ball).symm
      have he_tgt : e.target = Metric.ball 0 r₄ :=
        Set.inter_eq_right.mpr fun w hw ↦ (hr₄ hw).1.1
      have he_symm_eq : ∀ w ∈ Metric.ball (0 : ℂ) r₄, e.symm w = E w := by
        intro w hw
        have hEw_src : E w ∈ cX.source :=
          hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) (hr₄ hw).2.2)
        change cX.symm (cX (E w)) = E w
        exact cX.left_inv hEw_src
      have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X := by
        refine mem_maximalAtlas_one_of_mdifferentiableOn ?_ ?_
        · intro x hx
          have hx_cX : x ∈ cX.source := hx.1.1
          have hcx_tgt : cX x ∈ φ_loc.target := hx.1.2
          have hmem : φ_loc.symm (cX x) ∈ Metric.ball 0 r₄ := hx.2
          have hφ_at : AnalyticAt ℂ F (φ_loc.symm (cX x)) :=
            (hF_diff.analyticOnNhd Metric.isOpen_ball) _ (hr₄ hmem).2.2
          have hφ_d_ne : deriv F (φ_loc.symm (cX x)) ≠ 0 := by
            have hmem1 : φ_loc.symm (cX x) ∈ Metric.ball 0 r₁ :=
              Metric.ball_subset_ball (min_le_left _ _) (hr₄ hmem).2.2
            intro hd0
            have hpb := q.coeff_pullback refl_mem_maximalAtlas_one
              (IsManifold.chart_mem_maximalAtlas (γ t)) (mem_univ _)
              (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) (hr₄ hmem).2.2))
              ((hE_mdiff _ hmem1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hmem1))
            simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
              id_eq] at hpb
            have hF_eq : ((cX ∘ E) ∘ id) = F := rfl
            rw [hF_eq, hd0, zero_pow two_ne_zero, mul_zero, hE_pullback _ hmem1] at hpb
            exact one_ne_zero hpb
          have hinv_diff : DifferentiableAt ℂ φ_loc.symm (cX x) :=
            (HasDerivAt.of_local_left_inverse (φ_loc.continuousAt_symm hcx_tgt)
              hφ_at.differentiableAt.hasDerivAt hφ_d_ne
              (φ_loc.eventually_right_inverse hcx_tgt)).differentiableAt
          have hcX_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) cX x :=
            mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (γ t)) hx_cX
          exact (hinv_diff.mdifferentiableAt.comp x hcX_md).mdifferentiableWithinAt
        · intro w hw
          have hw4 : w ∈ Metric.ball (0 : ℂ) r₄ := by rwa [he_tgt] at hw
          have hw1 : w ∈ Metric.ball (0 : ℂ) r₁ :=
            Metric.ball_subset_ball (min_le_left _ _) (hr₄ hw4).2.2
          have heq : e.symm =ᶠ[𝓝 w] E := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw4] with u hu
            exact he_symm_eq u hu
          exact (((hE_mdiff w hw1).mdifferentiableAt
            (Metric.isOpen_ball.mem_nhds hw1)).congr_of_eventuallyEq heq).mdifferentiableWithinAt
      refine ⟨r₄, e, hr₄_pos, he_max, ?_, he₀_zero, he_tgt, ?_, ?_, ?_⟩
      · refine ⟨he₀_src, ?_⟩
        change e₀ (γ t) ∈ Metric.ball 0 r₄
        rw [he₀_zero]
        exact Metric.mem_ball_self hr₄_pos
      · intro x hx
        have hx_eq : e₀.symm (e x) = x := e₀.left_inv hx.1
        rw [← hx_eq]; exact (hr₄ hx.2).1.2
      · intro w hw
        have hw1 : w ∈ Metric.ball (0 : ℂ) r₁ :=
          Metric.ball_subset_ball (min_le_left _ _) (hr₄ hw).2.2
        have hcomp_eq : ((e ∘ E) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 w] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
          simp only [Function.comp_def, OpenPartialHomeomorph.refl_symm,
            OpenPartialHomeomorph.refl_apply, id_eq, ← he_symm_eq u hu]
          exact e.right_inv (he_tgt.symm ▸ hu)
        have he_Ew : e (E w) = w := by
          rw [← he_symm_eq w hw]; exact e.right_inv (he_tgt.symm ▸ hw)
        have hEw_src : E w ∈ e.source := by
          rw [← he_symm_eq w hw]; exact e.map_target (he_tgt.symm ▸ hw)
        have hpbE := q.coeff_pullback refl_mem_maximalAtlas_one he_max (mem_univ w) hEw_src
          ((hE_mdiff w hw1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw1))
        simp only [OpenPartialHomeomorph.refl_apply, id_eq] at hpbE
        rw [he_Ew, hcomp_eq.deriv_eq, deriv_id w, one_pow, mul_one, hE_pullback w hw1] at hpbE
        exact hpbE.symm
      · intro s hs
        have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) r₄ := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
        rw [he_symm_eq (s : ℂ) hs_ball]
        simp only [E, E₀, z₀, γ]; congr 1
        dsimp only
        rw [show c⁻¹ * Complex.exp (α * (t : ℂ)) * Complex.exp (α * (s : ℂ)) =
            c⁻¹ * Complex.exp (α * (t : ℂ) + α * (s : ℂ)) by
              rw [Complex.exp_add, mul_assoc]]
        congr 2; simp only [α]; push_cast; ring
    exact W.no_closed_regular_trajectory hq hP hL_pos hper hcrit hflat
  have hR_eq1 : R = 1 := min_eq_left ((one_le_inv₀ hc_pos).mpr hc_le)
  exact ⟨c, hc_pos, hc_le, fun z hz ↦ hh_eq_R (hR_eq1.symm ▸ hz)⟩

end LocalRingEmbed

end TauCeti.RiemannSurface
