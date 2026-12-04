module

public import PaperLib.Analysis.PDE.MixedParabolic.Hopf
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Weak Maximum Principle and Uniqueness for Mixed Parabolic Problems

This module develops the strong spatial slice property, weak maximum principle, and uniqueness
theorem for linear second-order parabolic equations in non-divergence form with mixed Dirichlet and
Robin/oblique-Neumann boundary conditions on compact cylinders `[0, T] × K`.

## Main declarations

* `ParabolicPDE.lt_of_perturbed_parabolic_max_slice`: strict spatial slice inequality at a
  perturbed parabolic maximum.
* `ParabolicPDE.le_of_parabolic_mixed_robin_le_parabolicBoundary`: weak maximum principle for mixed
  Dirichlet--Robin/oblique-Neumann boundary conditions on compact domains.
* `ParabolicPDE.eqOn_of_parabolic_mixed_robin_eq`: uniqueness for mixed
  Dirichlet--Robin/oblique-Neumann parabolic initial-boundary value problems with zeroth-order
  coefficient bounded above (`c t x ≤ γ`).
* `ParabolicPDE.not_le_of_parabolic_mixed_robin_neg_alpha`: sharpness counterexample showing that
  the weak maximum principle fails when the Robin coefficient `α_R < 0` has the wrong sign.
* `ParabolicPDE.mixedParabolicUniquenessWitness`: concrete non-vacuity witness for mixed
  Dirichlet--Robin parabolic uniqueness on `EuclideanSpace ℝ (Fin 1)` over `Icc 0 1`.
-/

@[expose] public section

noncomputable section

namespace ParabolicPDE

open Filter Function Matrix Metric Set RealInnerProductSpace TauCeti TauCeti.PDE Topology

section MixedBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strict spatial slice inequality at a perturbed parabolic maximum.**

If `u(t, x) - ε * t` attains a nonnegative maximum over `[0, τ] × K` at `(t₀, x₀)` with
`t₀ ∈ (0, τ]` and `ε > 0`, and on `{t₀} × interior K` the spatial slice `u t₀` is `C²`, `u` is
differentiable in time at `t₀`, `a t₀ x` has nonnegative quadratic form, `c t₀ x ≤ 0`, and
`parabolicNonDivOp a b c u t₀ x ≤ 0`, then `u t₀ x < u t₀ x₀` for every `x ∈ interior K`. -/
theorem lt_of_perturbed_parabolic_max_slice
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {K : Set (EuclideanSpace ℝ ι)} {τ ε t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hε : 0 < ε) (ht₀ : t₀ ∈ Ioc 0 τ) (_hx₀ : x₀ ∈ K)
    (hmax : ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ ⦃x⦄, x ∈ K → u t x - ε * t ≤ u t₀ x₀ - ε * t₀)
    (hnonneg : 0 ≤ u t₀ x₀ - ε * t₀)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      0 ≤ (a t₀ x).toQuadraticForm' ξ)
    (hc : ∀ ⦃x⦄, x ∈ interior K → c t₀ x ≤ 0)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t₀) x)
    (hdiff : ∀ ⦃x⦄, x ∈ interior K → DifferentiableAt ℝ (fun s ↦ u s x) t₀)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → parabolicNonDivOp a b c u t₀ x ≤ 0) :
    ∀ ⦃x⦄, x ∈ interior K → u t₀ x < u t₀ x₀ := by
  intro x hx
  by_contra! hge
  have hxK : x ∈ K := interior_subset hx
  have ht₀_cc : t₀ ∈ Icc 0 τ := ⟨ht₀.1.le, ht₀.2⟩
  have hle : u t₀ x ≤ u t₀ x₀ := by
    have h := hmax ht₀_cc hxK
    linarith
  have heq : u t₀ x = u t₀ x₀ := le_antisymm hle hge
  have hloc : IsLocalMax (u t₀) x :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ by
      have h := hmax ht₀_cc (interior_subset hy)
      linarith
  have hgrad : fderiv ℝ (u t₀) x (b t₀ x) = 0 := by
    rw [hloc.fderiv_eq_zero, _root_.zero_apply]
  have hhess : ∑ i, ∑ j, a t₀ x i j * fderiv ℝ (fderiv ℝ (u t₀)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
    sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (ha hx) (hcd hx) hloc
  have hupos : 0 < u t₀ x := by
    have hεt : 0 < ε * t₀ := mul_pos hε ht₀.1
    linarith
  have hcu : c t₀ x * u t₀ x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc hx) hupos.le
  have hleft : IsLocalMaxOn (fun s ↦ u s x - ε * s) (Iic t₀) t₀ :=
    Filter.mem_of_superset (Icc_mem_nhdsLE ht₀.1) fun s hs ↦
      (hmax ⟨hs.1, hs.2.trans ht₀.2⟩ hxK).trans_eq (by dsimp; rw [← heq])
  have hg : HasDerivAt (fun s ↦ u s x - ε * s) (deriv (fun s ↦ u s x) t₀ - ε) t₀ := by
    simpa using (hdiff hx).hasDerivAt.fun_sub ((hasDerivAt_id t₀).const_mul ε)
  have hdt : ε ≤ deriv (fun s ↦ u s x) t₀ := by
    linarith [hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt]
  have hP := hsub hx
  rw [parabolicNonDivOp_apply] at hP
  linarith

/-- **Weak maximum principle for mixed Dirichlet--Robin/oblique-Neumann boundary conditions.**

Let `K` be a compact subset of `EuclideanSpace ℝ ι`, `T : ℝ`, and `GammaD ⊆ frontier K`. Suppose
that:
* `u` is continuous on `[0, T] × K`, `C²` in space and differentiable in time on
  `(0, T) × interior K`, and satisfies `parabolicNonDivOp a b c u t x ≤ 0` with `a t x` having
  nonnegative quadratic form and `c t x ≤ 0` on `(0, T) × interior K`;
* at every `x₀ ∈ frontier K \ GammaD`, there exist an interior touching ball
  `Metric.ball y R ⊆ interior K` (`0 < R`) with `x₀ ∈ Metric.sphere y R` on which `a` is uniformly
  elliptic (`lam > 0`), `a.trace ≤ Λ`, and `‖b‖ ≤ β₀`, and at every `t ∈ (0, T)` there exist an
  outward oblique direction `β` (`0 < ⟪x₀ - y, β⟫`) and a within-`K` Fréchet derivative `L` of
  `u t` at `x₀` satisfying `L β + α_R t x₀ * u t x₀ ≤ 0` with `0 ≤ α_R t x₀`;
* `0 ≤ m` bounds `u` on the initial slice `{0} × K` and on the Dirichlet boundary
  `[0, T] × GammaD`.

Then `u t x ≤ m` for all `(t, x) ∈ [0, T] × K`. -/
theorem le_of_parabolic_mixed_robin_le_parabolicBoundary
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c α_R u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {K GammaD : Set (EuclideanSpace ℝ ι)} {T m : ℝ}
    (hK : IsCompact K) (hGammaD : GammaD ⊆ frontier K)
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      0 ≤ (a t x).toQuadraticForm' ξ)
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → c t x ≤ 0)
    (hm : 0 ≤ m)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      parabolicNonDivOp a b c u t x ≤ 0)
    (hα : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD → 0 ≤ α_R t x₀)
    (hrobin : ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD →
      ∃ y R lam Λ β₀, 0 < R ∧ Metric.ball y R ⊆ interior K ∧ x₀ ∈ Metric.sphere y R ∧ 0 < lam ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
          lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
        ∀ ⦃t⦄, t ∈ Ioo 0 T →
          ∃ (β : EuclideanSpace ℝ ι) (L : EuclideanSpace ℝ ι →L[ℝ] ℝ),
            0 < ⟪x₀ - y, β⟫ ∧ HasFDerivWithinAt (u t) L K x₀ ∧
            L β + α_R t x₀ * u t x₀ ≤ 0)
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ m)
    (hdir : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ GammaD → u t x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ m := by
  intro t ht x hx
  refine le_of_continuousOn_of_forall_mem_Ico_le hcont hx (hinit hx) (fun τ hτ ↦ ?_) ht
  refine le_of_forall_pos_mul_le (C := τ) fun ε hε ↦ ?_
  suffices h : u τ x - ε * τ ≤ m by linarith
  set w : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ Function.uncurry u p - ε * p.1
  have hsub' : Icc 0 τ ×ˢ K ⊆ Icc 0 T ×ˢ K := prod_mono (Icc_subset_Icc_right hτ.2.le) le_rfl
  have hwcont : ContinuousOn w (Icc 0 τ ×ˢ K) :=
    (hcont.mono hsub').sub (continuousOn_const.mul continuousOn_fst)
  obtain ⟨⟨t₀, x₀⟩, hmem, hmax⟩ :=
    (isCompact_Icc.prod hK).exists_isMaxOn ⟨(τ, x), ⟨hτ.1, le_rfl⟩, hx⟩ hwcont
  have ht₀ : t₀ ∈ Icc 0 τ := hmem.1
  have hx₀ : x₀ ∈ K := hmem.2
  have hmax' : ∀ ⦃s⦄, s ∈ Icc 0 τ → ∀ ⦃z⦄, z ∈ K → u s z - ε * s ≤ u t₀ x₀ - ε * t₀ :=
    fun s hs z hz ↦ isMaxOn_iff.mp hmax (s, z) ⟨hs, hz⟩
  refine (hmax' ⟨hτ.1, le_rfl⟩ hx).trans ?_
  rcases ht₀.1.eq_or_lt with h0 | ht₀_pos
  · rw [← h0, mul_zero, sub_zero]
    exact hinit hx₀
  by_contra! hm_lt
  have hw_pos : 0 < u t₀ x₀ - ε * t₀ := hm.trans_lt hm_lt
  have ht₀_oc : t₀ ∈ Ioc 0 τ := ⟨ht₀_pos, ht₀.2⟩
  have ht₀_oo : t₀ ∈ Ioo 0 T := ⟨ht₀_pos, ht₀.2.trans_lt hτ.2⟩
  have hx₀_parts : x₀ ∈ interior K ∨ x₀ ∈ GammaD ∨ x₀ ∈ frontier K \ GammaD := by
    have hK_eq : K = interior K ∪ (GammaD ∪ (frontier K \ GammaD)) := by
      rw [union_sdiff_cancel hGammaD, ← closure_eq_interior_union_frontier, hK.isClosed.closure_eq]
    rw [hK_eq] at hx₀
    rcases hx₀ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hx₀_parts with hx₀_int | hx₀_D | hx₀_N
  · exact (lt_of_perturbed_parabolic_max_slice hε ht₀_oc hx₀ hmax' hw_pos.le
      (ha ht₀_oo) (hc ht₀_oo) (hcd ht₀_oo) (hdiff ht₀_oo) (hsub ht₀_oo) hx₀_int).false
  · have hdir_le := hdir ⟨ht₀.1, ht₀.2.trans hτ.2.le⟩ hx₀_D
    have hεt : 0 < ε * t₀ := mul_pos hε ht₀_pos
    linarith
  · obtain ⟨y, R, lam, Λ, β₀, hR, hball_sub, hx₀_sph, hlam, ha_ball, htr_ball, hb_ball,
      hrobin_t⟩ := hrobin hx₀_N
    obtain ⟨β, L, hβ, hL, hrobin_ineq⟩ := hrobin_t ht₀_oo
    set y'' := midpoint ℝ y x₀ with hy''
    set R'' := R / 2 with hR''
    have hR''_pos : 0 < R'' := by positivity
    have hx₀_dist : dist x₀ y = R := mem_sphere.mp hx₀_sph
    have hx₀y'' : dist x₀ y'' = R'' := by
      rw [hy'', dist_comm, dist_midpoint_right, Real.norm_two, dist_comm, hx₀_dist]
      ring
    have hx₀_sph'' : x₀ ∈ Metric.sphere y'' R'' := mem_sphere.mpr hx₀y''
    have hclosed_sdiff : ∀ z ∈ Metric.closedBall y'' R'', z ≠ x₀ → z ∈ Metric.ball y R := by
      intro z hz hzx₀
      have hap :=
        EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z y x₀
      rw [← hy'', dist_comm y x₀, hx₀_dist] at hap
      have hpos : 0 < dist z x₀ := dist_pos.mpr hzx₀
      have hdz : dist z y'' ≤ R'' := mem_closedBall.mp hz
      rw [mem_ball]
      nlinarith [dist_nonneg (x := z) (y := y), dist_nonneg (x := z) (y := y'')]
    have hball_sub'' : Metric.ball y'' R'' ⊆ Metric.ball y R := fun z hz ↦ by
      refine hclosed_sdiff z (ball_subset_closedBall hz) fun h ↦ ?_
      rw [h, mem_ball, hx₀y''] at hz
      exact lt_irrefl _ hz
    have hclosed_sub_K : Metric.closedBall y'' R'' ⊆ K := fun z hz ↦ by
      by_cases hzx₀ : z = x₀
      · exact hzx₀ ▸ hx₀
      · exact interior_subset (hball_sub (hclosed_sdiff z hz hzx₀))
    have htime_oo : Ioo (t₀ / 2) t₀ ⊆ Ioo 0 T := fun s hs ↦
      ⟨by linarith [hs.1], hs.2.trans ht₀_oo.2⟩
    have htime_cc : Icc (t₀ / 2) t₀ ⊆ Icc 0 τ := fun s hs ↦
      ⟨by linarith [hs.1], hs.2.trans ht₀.2⟩
    have hQ_oo : Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y'' R'' ⊆ Ioo 0 T ×ˢ Metric.ball y R :=
      prod_mono htime_oo hball_sub''
    have hQ_int : Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y'' R'' ⊆ Ioo 0 T ×ˢ interior K :=
      prod_mono htime_oo (hball_sub''.trans hball_sub)
    have hQ_cc : Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y'' R'' ⊆ Icc 0 T ×ˢ K :=
      prod_mono (fun s hs ↦ ⟨(htime_cc hs).1, (htime_cc hs).2.trans hτ.2.le⟩) hclosed_sub_K
    have hlt_cyl : ∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y'' R'',
        p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀ := by
      rintro ⟨s, z⟩ ⟨hs, hz⟩ hne
      rcases hs.2.lt_or_eq with hst₀ | rfl
      · have hmax_sz := hmax' (htime_cc hs) (hclosed_sub_K hz)
        have hεs : 0 < ε * (t₀ - s) := mul_pos hε (sub_pos.mpr hst₀)
        linarith
      · have hzx₀ : z ≠ x₀ := fun h ↦ hne (by rw [h])
        have hz_int : z ∈ interior K := hball_sub (hclosed_sdiff z hz hzx₀)
        exact lt_of_perturbed_parabolic_max_slice hε ht₀_oc hx₀ hmax' hw_pos.le
          (ha ht₀_oo) (hc ht₀_oo) (hcd ht₀_oo) (hdiff ht₀_oo) (hsub ht₀_oo) hz_int
    have hupos : 0 < u t₀ x₀ := by
      have hεt : 0 < ε * t₀ := mul_pos hε ht₀_pos
      linarith
    have hβ'' : 0 < ⟪x₀ - y'', β⟫ := by
      have hdiff_vec : x₀ - y'' = (2⁻¹ : ℝ) • (x₀ - y) := by
        rw [hy'', midpoint_eq_smul_add, invOf_eq_inv]
        module
      rw [hdiff_vec, inner_smul_left, conj_trivial]
      exact mul_pos (by positivity) hβ
    have hL_pos := pos_of_hasFDerivWithinAt_parabolic_hopf_of_pos
      hR''_pos hx₀_sph'' ht₀_pos hlam
      (fun p hp ξ ↦ ha_ball p (hQ_oo hp) ξ)
      (fun p hp ↦ htr_ball p (hQ_oo hp))
      (fun p hp ↦ hb_ball p (hQ_oo hp))
      (fun p hp ↦ hc (hQ_int hp).1 (hQ_int hp).2)
      (hcont.mono hQ_cc)
      (fun p hp ↦ hcd (hQ_int hp).1 (hQ_int hp).2)
      (fun p hp ↦ hdiff (hQ_int hp).1 (hQ_int hp).2)
      (fun p hp ↦ hsub (hQ_int hp).1 (hQ_int hp).2)
      hlt_cyl hupos hβ'' hclosed_sub_K hL
    have hα_nonneg : 0 ≤ α_R t₀ x₀ := hα ht₀_oo hx₀_N
    nlinarith

/-- Comparison inequality for mixed Dirichlet--Robin/oblique-Neumann parabolic operators with
`c t x ≤ γ`. -/
private theorem le_of_parabolic_mixed_robin_le
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c α_R u₁ u₂ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {K GammaD : Set (EuclideanSpace ℝ ι)} {T γ : ℝ}
    (hK : IsCompact K) (hGammaD : GammaD ⊆ frontier K)
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      0 ≤ (a t x).toQuadraticForm' ξ)
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → c t x ≤ γ)
    (hu₁cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ K))
    (hu₂cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ K))
    (hu₁cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u₁ t) x)
    (hu₂cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u₂ t) x)
    (hu₁diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (hu₂diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      parabolicNonDivOp a b c u₁ t x ≤ parabolicNonDivOp a b c u₂ t x)
    (hα : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD → 0 ≤ α_R t x₀)
    (hrobin : ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD →
      ∃ y R lam Λ β₀, 0 < R ∧ Metric.ball y R ⊆ interior K ∧ x₀ ∈ Metric.sphere y R ∧ 0 < lam ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
          lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
        ∀ ⦃t⦄, t ∈ Ioo 0 T →
          ∃ (β : EuclideanSpace ℝ ι) (L₁ L₂ : EuclideanSpace ℝ ι →L[ℝ] ℝ),
            0 < ⟪x₀ - y, β⟫ ∧
            HasFDerivWithinAt (u₁ t) L₁ K x₀ ∧ HasFDerivWithinAt (u₂ t) L₂ K x₀ ∧
            L₁ β + α_R t x₀ * u₁ t x₀ ≤ L₂ β + α_R t x₀ * u₂ t x₀)
    (hinit : ∀ ⦃x⦄, x ∈ K → u₁ 0 x ≤ u₂ 0 x)
    (hdir : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ GammaD → u₁ t x ≤ u₂ t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u₁ t x ≤ u₂ t x := by
  set v : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ Real.exp (-(γ * t)) * (u₁ t x - u₂ t x)
  have hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K) :=
    ((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      Real.exp (-(γ * p.1))).continuousOn.mul (hu₁cont.sub hu₂cont))
  have hv_le := le_of_parabolic_mixed_robin_le_parabolicBoundary
    (u := v) (b := b) (c := fun t x ↦ c t x - γ) (α_R := α_R) (m := 0)
    hK hGammaD ha (fun t ht x hx ↦ sub_nonpos.mpr (hc ht hx)) le_rfl hvcont
    (fun t ht x hx ↦ ((hu₁cd ht hx).sub (hu₂cd ht hx)).const_smul (Real.exp (-(γ * t))))
    (fun t ht x hx ↦ by
      simp only [v]
      fun_prop (disch := first | exact hu₁diff ht hx | exact hu₂diff ht hx))
    (fun t ht x hx ↦ by
      set e := Real.exp (-(γ * t))
      have hexp : HasDerivAt (fun s ↦ Real.exp (-(γ * s))) (-γ * e) t := by
        simpa [e, mul_comm] using ((hasDerivAt_id t).const_mul γ).neg.exp
      have hsub_diff : HasDerivAt (fun s ↦ u₁ s x - u₂ s x)
          (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) t :=
        (hu₁diff ht hx).hasDerivAt.sub (hu₂diff ht hx).hasDerivAt
      have hdt : deriv (fun s ↦ v s x) t = -γ * e * (u₁ t x - u₂ t x) +
          e * (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) := by
        simp only [v]
        rw [(hexp.fun_mul hsub_diff).deriv]
      have hvt : v t = e • (u₁ t - u₂ t) := funext fun z ↦ rfl
      have hcd12 : ContDiffAt ℝ 2 (u₁ t - u₂ t) x := (hu₁cd ht hx).sub (hu₂cd ht hx)
      have hlin12 : ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u₁ t - u₂ t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (u₁ t - u₂ t) x (b t x) =
          (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u₁ t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (u₁ t) x (b t x)) -
          (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u₂ t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (u₂ t) x (b t x)) := by
        have heq : u₁ t - u₂ t = u₁ t + (-1 : ℝ) • u₂ t := by
          ext z; simp [sub_eq_add_neg]
        rw [heq]
        have hsum := sum_mul_fderiv_fderiv_add_fderiv_add_smul
          (A := a t x) (hu₁cd ht hx) (hu₂cd ht hx) (-1) (b t x)
        simpa [sub_eq_add_neg] using hsum
      have hlin_e : ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (v t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (v t) x (b t x) =
          e * (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u₁ t - u₂ t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (u₁ t - u₂ t) x (b t x)) := by
        rw [hvt]
        have heq : e • (u₁ t - u₂ t) =
            (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) + e • (u₁ t - u₂ t) := by
          ext z; simp
        rw [heq]
        have hsum := sum_mul_fderiv_fderiv_add_fderiv_add_smul
          (A := a t x) (contDiffAt_const (c := (0 : ℝ))) hcd12 e (b t x)
        simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, _root_.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add] at hsum
        exact hsum
      rw [parabolicNonDivOp_apply]
      have hP12 := hP ht hx
      rw [parabolicNonDivOp_apply, parabolicNonDivOp_apply] at hP12
      have hv_pt : v t x = e * (u₁ t x - u₂ t x) := rfl
      have he_nonneg : 0 ≤ e := (Real.exp_pos _).le
      have hmul_le : e * parabolicNonDivOp a b c u₁ t x ≤ e * parabolicNonDivOp a b c u₂ t x :=
        mul_le_mul_of_nonneg_left (hP ht hx) he_nonneg
      rw [parabolicNonDivOp_apply, parabolicNonDivOp_apply] at hmul_le
      nlinarith)
    hα
    (fun x₀ hx₀ ↦ by
      obtain ⟨y, R, lam, Λ, β₀, hR, hball, hx₀_sph, hlam, ha_b, htr_b, hb_b, hrob⟩ :=
        hrobin hx₀
      refine ⟨y, R, lam, Λ, β₀, hR, hball, hx₀_sph, hlam, ha_b, htr_b, hb_b, fun t ht ↦ ?_⟩
      obtain ⟨β, L₁, L₂, hβ, hL₁, hL₂, hineq⟩ := hrob ht
      set e := Real.exp (-(γ * t))
      refine ⟨β, e • (L₁ - L₂), hβ, (hL₁.sub hL₂).const_smul e, ?_⟩
      have he_nonneg : 0 ≤ e := (Real.exp_pos _).le
      have hv_pt : v t x₀ = e * (u₁ t x₀ - u₂ t x₀) := rfl
      simp only [smul_apply, sub_apply, smul_eq_mul, hv_pt]
      nlinarith)
    (fun x hx ↦ by simpa [v] using hinit hx)
    (fun t ht x hx ↦ by
      have he_nonneg : 0 ≤ Real.exp (-(γ * t)) := (Real.exp_pos _).le
      have hdir_tx := hdir ht hx
      simp only [v]
      nlinarith)
  intro t ht x hx
  have hle0 := hv_le ht hx
  simp only [v] at hle0
  have he_pos : 0 < Real.exp (-(γ * t)) := Real.exp_pos _
  nlinarith

/-- **Uniqueness for mixed Dirichlet--Robin/oblique-Neumann parabolic IBVPs.**

Under the domain and operator hypotheses of `le_of_parabolic_mixed_robin_le_parabolicBoundary`
with `c t x ≤ γ` on `(0, T) × interior K` for some `γ : ℝ`, two functions `u₁, u₂` continuous
on `[0, T] × K`, `C²` in space and differentiable in time on `(0, T) × interior K`, that satisfy
`parabolicNonDivOp a b c u₁ t x = parabolicNonDivOp a b c u₂ t x` on `(0, T) × interior K`, agree
on the initial slice `{0} × K` and on the Dirichlet boundary `[0, T] × GammaD`, and satisfy the
same linear Robin/oblique-Neumann boundary condition on `(0, T) × (frontier K \ GammaD)` with
`0 ≤ α_R t x₀` must agree on all of `[0, T] × K`. -/
theorem eqOn_of_parabolic_mixed_robin_eq
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c α_R u₁ u₂ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {K GammaD : Set (EuclideanSpace ℝ ι)} {T γ : ℝ}
    (hK : IsCompact K) (hGammaD : GammaD ⊆ frontier K)
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      0 ≤ (a t x).toQuadraticForm' ξ)
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → c t x ≤ γ)
    (hu₁cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ K))
    (hu₂cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ K))
    (hu₁cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u₁ t) x)
    (hu₂cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u₂ t) x)
    (hu₁diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (hu₂diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      parabolicNonDivOp a b c u₁ t x = parabolicNonDivOp a b c u₂ t x)
    (hα : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD → 0 ≤ α_R t x₀)
    (hrobin : ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD →
      ∃ y R lam Λ β₀, 0 < R ∧ Metric.ball y R ⊆ interior K ∧ x₀ ∈ Metric.sphere y R ∧ 0 < lam ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
          lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
        (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
        ∀ ⦃t⦄, t ∈ Ioo 0 T →
          ∃ (β : EuclideanSpace ℝ ι) (L₁ L₂ : EuclideanSpace ℝ ι →L[ℝ] ℝ),
            0 < ⟪x₀ - y, β⟫ ∧
            HasFDerivWithinAt (u₁ t) L₁ K x₀ ∧ HasFDerivWithinAt (u₂ t) L₂ K x₀ ∧
            L₁ β + α_R t x₀ * u₁ t x₀ = L₂ β + α_R t x₀ * u₂ t x₀)
    (hinit : EqOn (u₁ 0) (u₂ 0) K)
    (hdir : ∀ ⦃t⦄, t ∈ Icc 0 T → EqOn (u₁ t) (u₂ t) GammaD) :
    EqOn (Function.uncurry u₁) (Function.uncurry u₂) (Icc 0 T ×ˢ K) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine le_antisymm ?_ ?_
  · exact le_of_parabolic_mixed_robin_le hK hGammaD ha hc hu₁cont hu₂cont hu₁cd hu₂cd
      hu₁diff hu₂diff (fun s hs z hz ↦ (hP hs hz).le) hα
      (fun x₀ hx₀ ↦ by
        obtain ⟨y, R, lam, Λ, β₀, hR, hball, hx₀_sph, hlam, ha_b, htr_b, hb_b, hrob⟩ :=
          hrobin hx₀
        refine ⟨y, R, lam, Λ, β₀, hR, hball, hx₀_sph, hlam, ha_b, htr_b, hb_b, fun s hs ↦ ?_⟩
        obtain ⟨β, L₁, L₂, hβ, hL₁, hL₂, heq⟩ := hrob hs
        exact ⟨β, L₁, L₂, hβ, hL₁, hL₂, heq.le⟩)
      (fun z hz ↦ (hinit hz).le) (fun s hs z hz ↦ (hdir hs hz).le) ht hx
  · exact le_of_parabolic_mixed_robin_le hK hGammaD ha hc hu₂cont hu₁cont hu₂cd hu₁cd
      hu₂diff hu₁diff (fun s hs z hz ↦ (hP hs hz).ge) hα
      (fun x₀ hx₀ ↦ by
        obtain ⟨y, R, lam, Λ, β₀, hR, hball, hx₀_sph, hlam, ha_b, htr_b, hb_b, hrob⟩ :=
          hrobin hx₀
        refine ⟨y, R, lam, Λ, β₀, hR, hball, hx₀_sph, hlam, ha_b, htr_b, hb_b, fun s hs ↦ ?_⟩
        obtain ⟨β, L₁, L₂, hβ, hL₁, hL₂, heq⟩ := hrob hs
        exact ⟨β, L₂, L₁, hβ, hL₂, hL₁, heq.ge⟩)
      (fun z hz ↦ (hinit hz).ge) (fun s hs z hz ↦ (hdir hs hz).ge) ht hx

end MixedBoundary

section Witnesses

private lemma toQuadraticForm'_one_fin1 (ξ : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  rw [toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
    EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq]

private lemma hasFDerivAt_coord0_add_const_sq_fin1 (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + c) ^ 2)
      ((2 * (x 0 + c)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)) x := by
  let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 + c) pr x := by
    simpa [pr] using pr.hasFDerivAt.add_const c
  refine (hg.pow 2).congr_fderiv ?_
  ext v
  simp only [pr, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  dsimp [pr]
  ring

private lemma fderiv_fderiv_coord0_add_const_sq_fin1 (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + c) ^ 2) x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 2 := by
  let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + c) ^ 2) =
      fun z ↦ (2 * (z 0 + c)) • pr :=
    funext fun z ↦ (hasFDerivAt_coord0_add_const_sq_fin1 c z).fderiv
  have hg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 2 * (z 0 + c))
      ((2 : ℝ) • pr) x := by
    simpa [pr] using (pr.hasFDerivAt.add_const c).const_mul 2
  have hsm : HasFDerivAt (fun z ↦ (2 * (z 0 + c)) • pr) (((2 : ℝ) • pr).smulRight pr) x :=
    hg.smul_const pr
  rw [h1, hsm.fderiv, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
  simp [pr]

/-- **Sharpness counterexample for negative Robin coefficient `α_R < 0`.**

On `EuclideanSpace ℝ (Fin 1)` over `Icc 0 1` with `K = closedBall 0 1`, `GammaD = {-e₀}`,
`a = 1`, `b = 0`, `c = 0`, `m = 0`, `u(t, x) = (x 0 + 1) ^ 2 + 2 * t - 4`, and
`α_R(t, x) = -2 / t < 0` on `Ioo 0 1`, every hypothesis of
`le_of_parabolic_mixed_robin_le_parabolicBoundary` except `0 ≤ α_R t x₀` is satisfied, yet
`u 1 e₀ = 2 > 0 = m`. -/
theorem not_le_of_parabolic_mixed_robin_neg_alpha :
    ∃ (a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (c α_R u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (K GammaD : Set (EuclideanSpace ℝ (Fin 1))) (T m : ℝ),
      IsCompact K ∧ GammaD ⊆ frontier K ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ (Fin 1),
        0 ≤ (a t x).toQuadraticForm' ξ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → c t x ≤ 0) ∧
      0 ≤ m ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
        DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
        parabolicNonDivOp a b c u t x ≤ 0) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD → α_R t x₀ < 0) ∧
      (∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD →
        ∃ y R lam Λ β₀, 0 < R ∧ Metric.ball y R ⊆ interior K ∧ x₀ ∈ Metric.sphere y R ∧ 0 < lam ∧
          (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ (Fin 1),
            lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
          (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
          (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
          ∀ ⦃t⦄, t ∈ Ioo 0 T →
            ∃ (β : EuclideanSpace ℝ (Fin 1)) (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
              0 < ⟪x₀ - y, β⟫ ∧ HasFDerivWithinAt (u t) L K x₀ ∧
              L β + α_R t x₀ * u t x₀ ≤ 0) ∧
      (∀ ⦃x⦄, x ∈ K → u 0 x ≤ m) ∧
      (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ GammaD → u t x ≤ m) ∧
      ¬ (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ m) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let GammaD : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀}
  let a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let c : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let α_R : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ -2 / t
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ (x 0 + 1) ^ 2 + 2 * t - 4
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hK_compact : IsCompact K := isCompact_closedBall 0 1
  have hGammaD_sub : GammaD ⊆ frontier K := by
    intro x hx
    rw [mem_singleton_iff] at hx
    dsimp only [K]
    rw [hx, frontier_closedBall 0 one_ne_zero, mem_sphere, dist_zero_right, norm_neg, he₀_norm]
  have hfr_sdiff : ∀ x₀ ∈ frontier K \ GammaD, x₀ = e₀ := by
    intro x₀ ⟨hx₀_fr, hx₀_nD⟩
    dsimp only [K] at hx₀_fr
    rw [frontier_closedBall 0 one_ne_zero, mem_sphere, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), abs_eq zero_le_one] at hx₀_fr
    rcases hx₀_fr with hx1 | hx1
    · exact PiLp.ext fun i ↦ by fin_cases i; simpa [e₀] using hx1
    · exfalso
      apply hx₀_nD
      rw [mem_singleton_iff]
      exact PiLp.ext fun i ↦ by fin_cases i; simpa [e₀] using hx1
  refine ⟨a, b, c, α_R, u, K, GammaD, 1, 0, hK_compact, hGammaD_sub, ?_, ?_, le_rfl, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ ξ
    rw [toQuadraticForm'_one_fin1]
    exact sq_nonneg _
  · intro _ _ _ _
    exact le_rfl
  · exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      (p.2 0 + 1) ^ 2 + 2 * p.1 - 4).continuousOn
  · intro t _ x _
    dsimp only [u]
    exact (((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.add
      contDiff_const).pow 2).add contDiff_const).sub contDiff_const).contDiffAt
  · intro t _ x _
    dsimp only [u]
    fun_prop
  · intro t _ x _
    rw [parabolicNonDivOp_apply]
    have hdt : deriv (fun s ↦ u s x) t = 2 := by
      have hd : HasDerivAt (fun s : ℝ ↦ (x 0 + 1) ^ 2 + 2 * s - 4) 2 t := by
        simpa using ((hasDerivAt_const t ((x 0 + 1) ^ 2)).add
          ((hasDerivAt_id t).const_mul 2)).sub_const 4
      exact hd.deriv
    have hdx : fderiv ℝ (fderiv ℝ (u t)) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 2 := by
      have heq : u t = (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1) ^ 2) +
          (1 : ℝ) • (fun _ ↦ 2 * t - 4) := by
        ext z; dsimp [u]; ring
      rw [heq]
      have hcd1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1) ^ 2) x :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.add
          contDiff_const).pow 2).contDiffAt
      have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul
        (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) hcd1 (contDiffAt_const (c := 2 * t - 4)) 1 0
      simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, fderiv_fun_const,
        fderiv_zero, Pi.zero_apply, zero_apply, add_zero,
        fderiv_fderiv_coord0_add_const_sq_fin1, map_zero] at hlin
      exact hlin
    simp only [a, b, c, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, map_zero, zero_mul]
    rw [hdt, hdx]
    norm_num
  · intro t ht x₀ _
    exact div_neg_of_neg_of_pos (by norm_num) ht.1
  · intro x₀ hx₀
    have hx₀_eq : x₀ = e₀ := hfr_sdiff x₀ hx₀
    subst hx₀_eq
    refine ⟨0, 1, 1, 1, 0, zero_lt_one, ?_, ?_, zero_lt_one, ?_, ?_, ?_, ?_⟩
    · dsimp only [K]
      rw [interior_closedBall 0 one_ne_zero]
    · simp [e₀]
    · intro _ _ ξ
      rw [one_mul, toQuadraticForm'_one_fin1]
    · intro _ _
      simp [a]
    · intro _ _
      simp [b]
    · intro t ht
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        (4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
      have hL : HasFDerivWithinAt (u t) L K e₀ := by
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1) ^ 2) L e₀ := by
          have he₀0 : e₀ 0 = 1 := by simp [e₀]
          simpa [L, he₀0, show (2 : ℝ) * (1 + 1) = 4 by norm_num] using
            hasFDerivAt_coord0_add_const_sq_fin1 1 e₀
        have h2 : HasFDerivAt (u t) L e₀ := by
          have heq : u t = fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1) ^ 2 + (2 * t - 4) := by
            ext z; simp [u]; ring
          rw [heq]
          exact h1.add_const (2 * t - 4)
        exact h2.hasFDerivWithinAt
      refine ⟨e₀, L, by simp [e₀], hL, ?_⟩
      have hLe₀ : L e₀ = 4 := by simp [L, e₀]
      have hue₀ : u t e₀ = 2 * t := by
        have he₀0 : e₀ 0 = 1 := by simp [e₀]
        simp only [u, he₀0]
        ring
      rw [hLe₀, hue₀]
      simp only [α_R]
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hcalc : 4 + -2 / t * (2 * t) = 0 := by
        field_simp
        ring
      linarith
  · intro x hx
    dsimp only [K] at hx
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_le] at hx
    simp only [u, mul_zero, add_zero]
    nlinarith [hx.1, hx.2]
  · intro t ht x hx
    rw [mem_singleton_iff] at hx
    rw [hx]
    have hme₀0 : (-e₀) 0 = -1 := by simp [e₀]
    simp only [u, hme₀0]
    linarith [ht.2]
  · intro hle
    have he₀_K : e₀ ∈ K := by
      dsimp only [K]
      rw [mem_closedBall, dist_zero_right, he₀_norm]
    have h1 := hle (right_mem_Icc.mpr zero_le_one) he₀_K
    have he₀0 : e₀ 0 = 1 := by simp [e₀]
    simp only [u, he₀0] at h1
    norm_num at h1

/-- **Concrete non-vacuity witness for mixed Dirichlet--Robin parabolic uniqueness.**

On `EuclideanSpace ℝ (Fin 1)` over `Icc 0 1` with `K = closedBall 0 1`, `GammaD = {e₀}`,
`a = 1`, `b = 0`, `c = 0`, `γ = 0`, and `α_R(t, x) = 1 / (4 - 2 * t) ≥ 0`, the non-trivial
quadratic heat polynomial `u(t, x) = 17 / 4 - (x 0 + 1 / 2) ^ 2 - 2 * t` satisfies
`parabolicNonDivOp a b c u t x = 0` and every hypothesis of `eqOn_of_parabolic_mixed_robin_eq`
with `u 0 0 = 4 ≠ 0`. -/
theorem mixedParabolicUniquenessWitness :
    ∃ (a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (c α_R u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (K GammaD : Set (EuclideanSpace ℝ (Fin 1))) (T γ : ℝ),
      IsCompact K ∧ GammaD ⊆ frontier K ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ (Fin 1),
        0 ≤ (a t x).toQuadraticForm' ξ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → c t x ≤ γ) ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
        DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
        parabolicNonDivOp a b c u t x = 0) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD → 0 ≤ α_R t x₀) ∧
      (∀ ⦃x₀⦄, x₀ ∈ frontier K \ GammaD →
        ∃ y R lam Λ β₀, 0 < R ∧ Metric.ball y R ⊆ interior K ∧ x₀ ∈ Metric.sphere y R ∧ 0 < lam ∧
          (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ (Fin 1),
            lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
          (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
          (∀ p ∈ Ioo 0 T ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
          ∀ ⦃t⦄, t ∈ Ioo 0 T →
            ∃ (β : EuclideanSpace ℝ (Fin 1)) (L₁ L₂ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
              0 < ⟪x₀ - y, β⟫ ∧
              HasFDerivWithinAt (u t) L₁ K x₀ ∧ HasFDerivWithinAt (u t) L₂ K x₀ ∧
              L₁ β + α_R t x₀ * u t x₀ = L₂ β + α_R t x₀ * u t x₀) ∧
      EqOn (u 0) (u 0) K ∧
      (∀ ⦃t⦄, t ∈ Icc 0 T → EqOn (u t) (u t) GammaD) ∧
      u 0 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let GammaD : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
  let a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let c : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let α_R : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 1 / (4 - 2 * t)
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ 17 / 4 - (x 0 + 1 / 2) ^ 2 - 2 * t
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hK_compact : IsCompact K := isCompact_closedBall 0 1
  have hGammaD_sub : GammaD ⊆ frontier K := by
    intro x hx
    rw [mem_singleton_iff] at hx
    dsimp only [K]
    rw [hx, frontier_closedBall 0 one_ne_zero, mem_sphere, dist_zero_right, he₀_norm]
  have hfr_sdiff : ∀ x₀ ∈ frontier K \ GammaD, x₀ = -e₀ := by
    intro x₀ ⟨hx₀_fr, hx₀_nD⟩
    dsimp only [K] at hx₀_fr
    rw [frontier_closedBall 0 one_ne_zero, mem_sphere, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), abs_eq zero_le_one] at hx₀_fr
    rcases hx₀_fr with hx1 | hx1
    · exfalso
      apply hx₀_nD
      rw [mem_singleton_iff]
      exact PiLp.ext fun i ↦ by fin_cases i; simpa [e₀] using hx1
    · exact PiLp.ext fun i ↦ by fin_cases i; simpa [e₀] using hx1
  refine ⟨a, b, c, α_R, u, K, GammaD, 1, 0, hK_compact, hGammaD_sub, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_⟩
  · intro _ _ _ _ ξ
    rw [toQuadraticForm'_one_fin1]
    exact sq_nonneg _
  · intro _ _ _ _
    exact le_rfl
  · exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      17 / 4 - (p.2 0 + 1 / 2) ^ 2 - 2 * p.1).continuousOn
  · intro t _ x _
    dsimp only [u]
    exact ((contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.add
      contDiff_const).pow 2)).sub contDiff_const).contDiffAt
  · intro t _ x _
    dsimp only [u]
    fun_prop
  · intro t _ x _
    rw [parabolicNonDivOp_apply]
    have hdt : deriv (fun s ↦ u s x) t = -2 := by
      have hd : HasDerivAt (fun s : ℝ ↦ 17 / 4 - (x 0 + 1 / 2) ^ 2 - 2 * s) (-2) t :=
        ((hasDerivAt_const t (17 / 4 - (x 0 + 1 / 2) ^ 2)).sub
          ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
      exact hd.deriv
    have hdx : fderiv ℝ (fderiv ℝ (u t)) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = -2 := by
      have heq : u t = (fun _ ↦ 17 / 4 - 2 * t) +
          (-1 : ℝ) • (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1 / 2) ^ 2) := by
        ext z; dsimp [u]; ring
      rw [heq]
      have hcd2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1 / 2) ^ 2) x :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.add
          contDiff_const).pow 2).contDiffAt
      have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul
        (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (contDiffAt_const (c := 17 / 4 - 2 * t)) hcd2 (-1) 0
      simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, fderiv_fun_const,
        fderiv_zero, Pi.zero_apply, zero_apply, add_zero, zero_add,
        fderiv_fderiv_coord0_add_const_sq_fin1, map_zero] at hlin
      linarith
    simp only [a, b, c, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, map_zero, zero_mul]
    rw [hdt, hdx]
    norm_num
  · intro t ht x₀ _
    have hden : 0 ≤ 4 - 2 * t := by linarith [ht.2]
    exact div_nonneg zero_le_one hden
  · intro x₀ hx₀
    have hx₀_eq : x₀ = -e₀ := hfr_sdiff x₀ hx₀
    subst hx₀_eq
    refine ⟨0, 1, 1, 1, 0, zero_lt_one, ?_, ?_, zero_lt_one, ?_, ?_, ?_, ?_⟩
    · dsimp only [K]
      rw [interior_closedBall 0 one_ne_zero]
    · simp [e₀]
    · intro _ _ ξ
      rw [one_mul, toQuadraticForm'_one_fin1]
    · intro _ _
      simp [a]
    · intro _ _
      simp [b]
    · intro t _
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        (1 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
      have hL : HasFDerivWithinAt (u t) L K (-e₀) := by
        have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0 + 1 / 2) ^ 2) L (-e₀) := by
          have hme₀0 : (-e₀) 0 = -1 := by simp [e₀]
          refine (hasFDerivAt_coord0_add_const_sq_fin1 (1 / 2) (-e₀)).neg.congr_fderiv ?_
          ext v
          simp only [L, one_smul, neg_apply, smul_apply, smul_eq_mul, hme₀0]
          dsimp
          ring
        have h2 : HasFDerivAt (u t) L (-e₀) := by
          have heq : u t = fun z : EuclideanSpace ℝ (Fin 1) ↦
              -(z 0 + 1 / 2) ^ 2 + (17 / 4 - 2 * t) := by
            ext z; dsimp [u]; ring
          rw [heq]
          exact hp.add_const (17 / 4 - 2 * t)
        exact h2.hasFDerivWithinAt
      exact ⟨-e₀, L, L, by simp [e₀], hL, hL, rfl⟩
  · simp [u]
    norm_num

end Witnesses


end ParabolicPDE

end
