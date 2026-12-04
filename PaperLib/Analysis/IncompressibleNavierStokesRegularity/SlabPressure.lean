module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Gluing
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.BallSobolev
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Suitable Slab Representatives, $L^{10/3}$ Integrability, and Exterior Energy Decay

For a global suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (0, T)$ whose every point in
$\mathbb{R}^3 \times (0, T]$ is regular:
1. Transfers `IsSuitableWeakSolutionOn` to the glued spatial-$C^\infty$ representative $U$, upgrades
   the $L^2(\mathbb{R}^3)$ energy bound $\le E_0$ and divergence-free condition to every slice
   $t \in (0, T]$, and identifies the weak gradient $H =^{\mathrm{a.e.}} \nabla_x U$.
2. Proves global space-time integrability $U \in L^2 \cap L^3 \cap L^{10/3}$ on
   $\mathbb{R}^3 \times (0, T)$, yielding uniform spatial-infinity smallness of
   $C(U; z_0, r_0) + D(\pi; z_0, r_0)$ on $[a, T]$ for every $a \in (0, T)$.

## Main declarations
* `IncompressibleNavierStokes.isSuitableWeakSolutionOn_of_ae_eq`
* `IncompressibleNavierStokes.exists_continuousOn_closedBall_prod_Icc`
* `IncompressibleNavierStokes.memLp_two_and_integral_sq_le_of_suitable`
* `IncompressibleNavierStokes.spatialDiv_eq_zero_of_suitable_of_contDiff`
* `IncompressibleNavierStokes.ae_eq_spatialVelGrad_of_hasWeakVelGradOn_contDiff`
* `IncompressibleNavierStokes.integrableOn_slab_norm_cube_of_suitable`
* `IncompressibleNavierStokes.exterior_scaledL3VelC_add_scaledPressureD_le`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### Weak-$L^2$ slice upgrade and `IsSuitableWeakSolutionOn` transfer -/

lemma le_of_continuousOn_Ioc_of_ae_Ioo {a b C : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc a b)) (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ C)
    {t : ℝ} (ht : t ∈ Ioc a b) : f t ≤ C := by
  by_contra hlt
  push Not at hlt
  let a' := (a + t) / 2
  have ha't : a' < t := by dsimp [a']; linarith [ht.1]
  have ha_lt : a < a' := by dsimp [a']; linarith [ht.1]
  have hsub_Icc : Icc a' t ⊆ Ioc a b := fun s hs ↦ ⟨ha_lt.trans_le hs.1, hs.2.trans ht.2⟩
  have hsub_Ioo : Ioo a' t ⊆ Ioo a b := Ioo_subset_Ioo ha_lt.le ht.2
  have hf' : ContinuousOn f (Icc a' t) := hf.mono hsub_Icc
  obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp
    (hf'.continuousWithinAt ⟨ha't.le, le_rfl⟩ (Ioi_mem_nhds hlt))
  rcases Metric.nhds_basis_ball.mem_iff.mp (hU_open.mem_nhds htU) with ⟨r, hr, hrU⟩
  let l := max a' (t - r / 2)
  have hlt_u : l < t := max_lt ha't (by linarith)
  have hsub : Ioo l t ⊆ Ioo a b := (Ioo_subset_Ioo (le_max_left _ _) le_rfl).trans hsub_Ioo
  have hvol : 0 < volume (Ioo l t) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt_u)
  have : NeBot (ae (volume.restrict (Ioo l t))) :=
    ae_neBot.mpr fun h0 ↦ hvol.ne' (by simpa using congr_arg (fun μ : Measure ℝ ↦ μ univ) h0)
  obtain ⟨s, hs_mem, hs_le⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae_restrict_of_subset hsub hae)).exists
  have hs_ball : s ∈ ball t r := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right a' (t - r / 2)).trans_lt hs_mem.1], by linarith [hs_mem.2]⟩
  have hgt : C < f s := hU_sub ⟨hrU hs_ball, ⟨(le_max_left _ _).trans hs_mem.1.le, hs_mem.2.le⟩⟩
  linarith

lemma eq_zero_of_continuousOn_Ioc_of_ae_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc a b)) (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s = 0)
    {t : ℝ} (ht : t ∈ Ioc a b) : f t = 0 := by
  have h1 := le_of_continuousOn_Ioc_of_ae_Ioo (C := 0) (continuous_abs.comp_continuousOn hf)
    (hae.mono fun s hs ↦ by simp [hs]) ht
  exact abs_nonpos_iff.mp h1

lemma prod_restrict_univ_Ioo (t₁ t₂ : ℝ) :
    (volume : Measure Spacetime3).restrict (univ ×ˢ Ioo t₁ t₂) =
      (volume : Measure Vec3).prod (volume.restrict (Ioo t₁ t₂)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma ae_ae_swap_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h

/-- Transfer `IsSuitableWeakSolutionOn Set.univ t₁ t₂ u π` to any `U` agreeing a.e. with `u` on
the open slab and on every time slice $t \in (t_1, t_2]$. -/
theorem isSuitableWeakSolutionOn_of_ae_eq {t₁ t₂ : ℝ} {u U : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ t₁ t₂ u π)
    (hae_slab : u =ᵐ[volume.restrict (univ ×ˢ Ioo t₁ t₂)] U)
    (hae_slice : ∀ t ∈ Ioc t₁ t₂, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t))) :
    IsSuitableWeakSolutionOn Set.univ t₁ t₂ U π := by
  obtain ⟨hΩ, ht, hu_m, hπ_m, hπ_int, hu_loc, hu_cont, hdiv,
    E₀, H, hE₀, hslice, hH_m, hH_int, hmom, hlocE⟩ := hsw
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hae_slice t ⟨ht.1, ht.2.le⟩
  refine ⟨hΩ, ht, hu_m.congr hae_slab, hπ_m, hπ_int, ?_, ?_, ?_,
    E₀, H, hE₀, ?_, hH_m, hH_int, ?_, ?_⟩
  · intro t ht_mem
    exact (hu_loc t ht_mem).congr (by simpa using hae_slice t ht_mem)
  · intro ψ hψ hψ_cs hψ_sub
    have heq : EqOn (fun t ↦ ∫ x in univ, ⟪u (x, t), ψ x⟫)
        (fun t ↦ ∫ x in univ, ⟪U (x, t), ψ x⟫) (Ioc t₁ t₂) := fun t ht_mem ↦ by
      dsimp only; rw [setIntegral_univ, setIntegral_univ]
      exact integral_congr_ae ((hae_slice t ht_mem).mono fun x hx ↦ congrArg (⟪·, ψ x⟫) hx)
    exact (hu_cont ψ hψ hψ_cs hψ_sub).congr heq.symm
  · refine hdiv.congr (hae_Ioo.mono fun t ht_ae ↦ ?_)
    exact ⟨fun h ↦ h.congr_ae (by simpa using ht_ae),
      fun h ↦ h.congr_ae (by simpa using ht_ae.symm)⟩
  · refine (hslice.and hae_Ioo).mono fun t ⟨⟨hlp, hle, hwg⟩, ht_ae⟩ ↦ ?_
    have hlp' : MemLp (fun x ↦ U (x, t)) 2 (volume.restrict univ) :=
      hlp.ae_eq (by simpa using ht_ae)
    have hle' : (∫ x in univ, ‖U (x, t)‖ ^ 2) ≤ E₀ := by
      have heq : (∫ x in univ, ‖U (x, t)‖ ^ 2) = ∫ x in univ, ‖u (x, t)‖ ^ 2 := by
        rw [setIntegral_univ, setIntegral_univ]
        exact integral_congr_ae (ht_ae.symm.mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx)
      rw [heq]
      exact hle
    exact ⟨hlp', hle', hwg.congr_ae (by simpa using ht_ae) EventuallyEq.rfl⟩
  · intro ψ hψ hψ_cs hψ_sub
    obtain ⟨hint, heq⟩ := hmom ψ hψ hψ_cs hψ_sub
    have hcg : (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (H z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
        π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =ᵐ[volume.restrict (univ ×ˢ Ioo t₁ t₂)]
        (fun z ↦ -⟪U z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (H z) (spatialVelGrad ψ z) - convPairing (U z) (spatialVelGrad ψ z) -
          π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) :=
      hae_slab.mono fun z hz ↦ by dsimp only; rw [hz]
    have hmeas_slab : MeasurableSet ((univ : Set Vec3) ×ˢ Ioo t₁ t₂) :=
      MeasurableSet.univ.prod measurableSet_Ioo
    have hs_eq : (∫ z in univ ×ˢ Ioo t₁ t₂, -⟪U z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (H z) (spatialVelGrad ψ z) - convPairing (U z) (spatialVelGrad ψ z) -
          π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
        ∫ z in univ ×ˢ Ioo t₁ t₂, -⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (H z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
          π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1 :=
      setIntegral_congr_ae hmeas_slab ((ae_restrict_iff' hmeas_slab).mp hcg.symm)
    exact ⟨hint.congr_fun_ae hcg, hs_eq.trans heq⟩
  · intro φ hφ
    refine ((hlocE φ hφ).and (ae_restrict_mem measurableSet_Ioc)).mono fun t ⟨hineq, ht_mem⟩ ↦ ?_
    have hae_sub : u =ᵐ[volume.restrict (univ ×ˢ Ioo t₁ t)] U :=
      ae_restrict_of_ae_restrict_of_subset (prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl ht_mem.2))
        hae_slab
    have hlhs_eq : (∫ x in univ, ‖U (x, t)‖ ^ 2 * φ (x, t)) =
        ∫ x in univ, ‖u (x, t)‖ ^ 2 * φ (x, t) := by
      rw [setIntegral_univ, setIntegral_univ]
      exact integral_congr_ae
        ((hae_slice t ht_mem).symm.mono fun x hx ↦ congrArg (‖·‖ ^ 2 * φ (x, t)) hx)
    have hmeas_sub : MeasurableSet ((univ : Set Vec3) ×ˢ Ioo t₁ t) :=
      MeasurableSet.univ.prod measurableSet_Ioo
    have hrhs_eq : (∫ z in univ ×ˢ Ioo t₁ t,
          ‖U z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z)) =
        ∫ z in univ ×ˢ Ioo t₁ t,
          ‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z) :=
      setIntegral_congr_ae hmeas_sub
        ((ae_restrict_iff' hmeas_sub).mp (hae_sub.symm.mono fun z hz ↦ by rw [hz]))
    rw [hlhs_eq, hrhs_eq]
    exact hineq

/-! ### Left-continuity on compact balls and slice energy / divergence-free upgrades -/

/-- From local backward-cylinder continuity on `closedTopSlab T`, any compact spatial ball
`closedBall 0 R` and slice `t₀ ∈ (0, T]` admit a uniform left-time interval `[t₀ - η, t₀]`
(`0 < t₀ - η`) on which `U` is jointly continuous. -/
theorem exists_continuousOn_closedBall_prod_Icc {T : ℝ} {U : Spacetime3 → Vec3}
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {t₀ R : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ 0 < t₀ - η ∧
      ContinuousOn U (closedBall (0 : Vec3) R ×ˢ Icc (t₀ - η) t₀) := by
  classical
  have hcover : ∀ y : {x : Vec3 // x ∈ closedBall (0 : Vec3) R}, ∃ δ : ℝ, 0 < δ ∧
      ContinuousOn U (closedTopParabolicCyl (y.1, t₀) δ) := fun y ↦
    hU_cyl (y.1, t₀) (mem_closedTopSlab_iff.mpr ht₀)
  choose δ hδ_pos hδ_cont using hcover
  have hcpt : IsCompact (closedBall (0 : Vec3) R) := isCompact_closedBall 0 R
  obtain ⟨s, hcov⟩ := hcpt.elim_finite_subcover
    (fun y : {x : Vec3 // x ∈ closedBall (0 : Vec3) R} ↦ ball y.1 (δ y))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hne : s.Nonempty := by
    have h0 : (0 : Vec3) ∈ closedBall (0 : Vec3) R := mem_closedBall_self hR
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hcov h0)
    exact ⟨x, hx⟩
  let δmin : ℝ := s.inf' hne fun x ↦ δ x ^ 2
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ sq_pos_of_pos (hδ_pos x)
  let η : ℝ := min (t₀ / 2) (δmin / 2)
  have hη_pos : 0 < η := lt_min (half_pos ht₀.1) (half_pos hδmin_pos)
  have hη_lt : 0 < t₀ - η := by
    have : η ≤ t₀ / 2 := min_le_left _ _
    linarith [ht₀.1]
  refine ⟨η, hη_pos, hη_lt, fun p hp ↦ ?_⟩
  obtain ⟨x, hx_s, hx_ball⟩ := mem_iUnion₂.mp (hcov hp.1)
  have hx_le : δmin ≤ δ x ^ 2 := Finset.inf'_le (fun y ↦ δ y ^ 2) hx_s
  have hη_le : η ≤ δ x ^ 2 / 2 := (min_le_right _ _).trans (by linarith)
  have hp_t : p.2 ∈ Ioc (t₀ - δ x ^ 2) t₀ :=
    ⟨by linarith [hp.2.1, sq_pos_of_pos (hδ_pos x)], hp.2.2⟩
  have hp_cyl : p ∈ closedTopParabolicCyl (x.1, t₀) (δ x) :=
    mem_closedTopParabolicCyl_iff.mpr ⟨mem_ball.mp hx_ball, hp_t⟩
  have hcont_cyl : ContinuousWithinAt U (closedTopParabolicCyl (x.1, t₀) (δ x)) p :=
    hδ_cont x p hp_cyl
  let O : Set Spacetime3 := ball x.1 (δ x) ×ˢ Ioi (t₀ - δ x ^ 2)
  have hO_open : IsOpen O := isOpen_ball.prod isOpen_Ioi
  have hp_O : p ∈ O := ⟨hx_ball, hp_t.1⟩
  have hsub_cyl : (closedBall (0 : Vec3) R ×ˢ Icc (t₀ - η) t₀) ∩ O ⊆
      closedTopParabolicCyl (x.1, t₀) (δ x) := fun q ⟨hqK, hqO⟩ ↦
    mem_closedTopParabolicCyl_iff.mpr ⟨mem_ball.mp hqO.1, hqO.2, hqK.2.2⟩
  exact (continuousWithinAt_inter'
    (mem_nhdsWithin_of_mem_nhds (hO_open.mem_nhds hp_O))).mp (hcont_cyl.mono hsub_cyl)

private lemma continuous_slice_of_cyl {T : ℝ} {U : Spacetime3 → Vec3}
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : Continuous (fun x ↦ U (x, t)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨δ, hδ, hcont⟩ := hU_cyl (x, t) (mem_closedTopSlab_iff.mpr ht)
  have hsub : ball x δ ⊆ {y : Vec3 | (y, t) ∈ closedTopParabolicCyl (x, t) δ} :=
    fun y hy ↦ mem_closedTopParabolicCyl_iff.mpr
      ⟨mem_ball.mp hy, by linarith [sq_pos_of_pos hδ], le_rfl⟩
  have hc1 : ContinuousOn (fun y ↦ U (y, t)) (ball x δ) :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) hsub
  exact hc1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))

/-- Upgrade `MemLp (fun x ↦ U (x, t)) 2 volume` and `(∫ x, ‖U (x, t)‖ ^ 2) ≤ E₀` from a.e.
$t \in (0, T)$ to EVERY $t \in (0, T]$. -/
theorem memLp_two_and_integral_sq_le_of_suitable {T : ℝ} {U : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ)) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ t ∈ Ioc 0 T, MemLp (fun x ↦ U (x, t)) 2 volume ∧ (∫ x, ‖U (x, t)‖ ^ 2) ≤ E₀ := by
  obtain ⟨_, hT, _, _, _, _, _, _, E₀, _, hE₀, hslice, _, _, _, _⟩ := hsw
  have hae_E₀ : ∀ᵐ s ∂volume.restrict (Ioo 0 T), (∫ x : Vec3, ‖U (x, s)‖ ^ 2) ≤ E₀ :=
    hslice.mono fun s ⟨_, hle, _⟩ ↦ by simpa only [Measure.restrict_univ] using hle
  refine ⟨E₀, hE₀, fun t ht ↦ ?_⟩
  have hball_le : ∀ n : ℕ, ∫ x in ball (0 : Vec3) n, ‖U (x, t)‖ ^ 2 ≤ E₀ := fun n ↦ by
    obtain ⟨η, hη_pos, hη_lt, hcont⟩ :=
      exists_continuousOn_closedBall_prod_Icc hU_cyl ht (Nat.cast_nonneg n)
    have ht_Ioc : t ∈ Ioc (t - η) t := ⟨by linarith, le_rfl⟩
    have hcont_B : ContinuousOn (fun s ↦ ∫ x in ball (0 : Vec3) n, ‖U (x, s)‖ ^ 2)
        (Icc (t - η) t) := by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Vec3) n).prod
        isCompact_Icc).exists_bound_of_continuousOn hcont
      have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) (n : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      refine continuousOn_of_dominated (bound := fun _ ↦ max C 0 ^ 2) ?_ ?_ (integrable_const _) ?_
      · intro s hs
        have hcs : ContinuousOn (fun x ↦ U (x, s)) (closedBall (0 : Vec3) n) :=
          hcont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
        exact ((hcs.mono ball_subset_closedBall).norm.pow 2).aestronglyMeasurable
          measurableSet_ball
      · intro s hs
        refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hC (x, s) ⟨ball_subset_closedBall hx, hs⟩).trans (le_max_left _ _)) 2
      · refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
        exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨ball_subset_closedBall hx, hs⟩).norm.pow 2
    have hsub_Ioo : Ioo (t - η) t ⊆ Ioo 0 T := Ioo_subset_Ioo hη_lt.le ht.2
    have hae_ball : ∀ᵐ s ∂volume.restrict (Ioo (t - η) t),
        ∫ x in ball (0 : Vec3) n, ‖U (x, s)‖ ^ 2 ≤ E₀ := by
      refine ((ae_restrict_of_ae_restrict_of_subset hsub_Ioo hslice).and
        (ae_restrict_of_ae_restrict_of_subset hsub_Ioo hae_E₀)).mono fun s ⟨⟨hlp, _, _⟩, hle⟩ ↦ ?_
      have hlp' : MemLp (fun x ↦ U (x, s)) 2 volume := by simpa using hlp
      exact (setIntegral_le_integral hlp'.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans hle
    exact le_of_continuousOn_Ioc_of_ae_Ioo (hcont_B.mono Ioc_subset_Icc_self) hae_ball ht_Ioc
  have hU_cont_t : Continuous (fun x ↦ U (x, t)) := continuous_slice_of_cyl hU_cyl ht
  have hU_asm : AEStronglyMeasurable (fun x ↦ U (x, t)) volume := hU_cont_t.aestronglyMeasurable
  let F : ℕ → Vec3 → ℝ≥0∞ := fun n x ↦
    (ball (0 : Vec3) n).indicator (fun x ↦ ‖U (x, t)‖ₑ ^ (2 : ℝ)) x
  have hF_mono : Monotone F := fun m n hmn x ↦ by
    dsimp only [F]
    by_cases hx : x ∈ ball (0 : Vec3) m
    · rw [indicator_of_mem hx, indicator_of_mem (ball_subset_ball (Nat.cast_le.mpr hmn) hx)]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hF_sup : (fun x ↦ ‖U (x, t)‖ₑ ^ (2 : ℝ)) = fun x ↦ ⨆ n, F n x := funext fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ _ x)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine le_iSup_of_le n ?_
    dsimp only [F]
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hn)]
  have hlint_le : (∫⁻ x, ‖U (x, t)‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal E₀ := by
    have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n ↦
      (hU_asm.eNorm.pow_const 2).indicator measurableSet_ball
    rw [hF_sup, lintegral_iSup' hF_meas (Eventually.of_forall fun _ _ _ hmn ↦ hF_mono hmn _)]
    refine iSup_le fun n ↦ ?_
    rw [show ∫⁻ x, F n x = ∫⁻ x in ball (0 : Vec3) n, ‖U (x, t)‖ₑ ^ (2 : ℝ) from
      lintegral_indicator measurableSet_ball _]
    have hint_n : IntegrableOn (fun x ↦ ‖U (x, t)‖ ^ 2) (ball (0 : Vec3) n) volume :=
      (hU_cont_t.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 n)
        |>.mono_set ball_subset_closedBall
    have hcongr : ∫⁻ x in ball (0 : Vec3) n, ‖U (x, t)‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in ball (0 : Vec3) n, ENNReal.ofReal (‖U (x, t)‖ ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hball_le n)
  have hmem2 : MemLp (fun x ↦ U (x, t)) 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hU_asm]
    simp only [ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_le_rpow hlint_le (by norm_num)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  refine ⟨hmem2, (ENNReal.ofReal_le_ofReal_iff hE₀).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (hmem2.integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine (lintegral_congr fun x ↦ ?_).trans_le hlint_le
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private lemma integral_inner_gradient_eq_neg_spatialDiv {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x : Vec3, ⟪w x, ∇ φ x⟫ = -∫ x : Vec3, φ x * spatialDiv w x := by
  have hi_int : ∀ i : Fin 3,
      Integrable (fun x ↦ w x i * ∇ φ x i) volume := fun i ↦ by
    have hcont : Continuous (fun x ↦ w x i * ∇ φ x i) :=
      ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hw.continuous).mul
        ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
          ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
            (hφ.continuous_fderiv (by simp))))
    refine hcont.integrable_of_hasCompactSupport ?_
    exact (hφ_cs.mono' fun x hx ↦ by
      by_contra hnot
      apply hx
      simp [TauCeti.gradient_of_notMem_tsupport hnot]).mul_left
  have hi_ibp : ∀ i : Fin 3,
      ∫ x : Vec3, w x i * ∇ φ x i =
        -∫ x : Vec3, φ x * fderiv ℝ (fun y ↦ w y i) x (single i 1) := fun i ↦ by
    have hwg := hasWeakVelGradOn_of_contDiffOn isOpen_univ (hw.of_le (by simp) |>.contDiffOn)
    have h1 := ((hasWeakVelGradOn_iff_hasWeakFDerivOn isOpen_univ).mp hwg i).hasWeakLineDerivOn
      (single i 1)
    have h2 := (TauCeti.hasWeakLineDerivOn_iff h1.locallyIntegrableOn
      h1.locallyIntegrableOn_deriv).mp h1 φ hφ hφ_cs (subset_univ _)
    have hline : ∀ x, lineDeriv ℝ φ x (single i 1) = ∇ φ x i := fun x ↦ by
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        PiLp.inner_apply]; simp
    have hinner : ∀ x, innerSL ℝ (WithLp.toLp 2 fun j ↦ ∇ (fun y ↦ w y i) x j) (single i 1) =
        fderiv ℝ (fun y ↦ w y i) x (single i 1) := fun x ↦ by
      rw [innerSL_apply_apply,
        show (WithLp.toLp 2 fun j ↦ ∇ (fun y ↦ w y i) x j) = ∇ (fun y ↦ w y i) x from by
          ext j; simp,
        inner_gradient_left]
    simp_rw [smul_eq_mul, hline, hinner, mul_comm (∇ φ _ i)] at h2
    linarith
  have hi_r : ∀ i : Fin 3,
      Integrable (fun x ↦ φ x * fderiv ℝ (fun y ↦ w y i) x (single i 1)) volume := fun i ↦ by
    have hcont : Continuous (fun x ↦ φ x * fderiv ℝ (fun y ↦ w y i) x (single i 1)) :=
      hφ.continuous.mul (((ContinuousLinearMap.apply ℝ ℝ (single i 1)).continuous).comp
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw).continuous_fderiv (by simp)))
    exact hcont.integrable_of_hasCompactSupport hφ_cs.mul_right
  calc ∫ x : Vec3, ⟪w x, ∇ φ x⟫
      = ∫ x : Vec3, ∑ i : Fin 3, w x i * ∇ φ x i := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [PiLp.inner_apply]; simp [mul_comm]
    _ = ∑ i : Fin 3, ∫ x : Vec3, w x i * ∇ φ x i := integral_finsetSum _ fun i _ ↦ hi_int i
    _ = ∑ i : Fin 3, -∫ x : Vec3, φ x * fderiv ℝ (fun y ↦ w y i) x (single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ hi_ibp i
    _ = -∑ i : Fin 3, ∫ x : Vec3, φ x * fderiv ℝ (fun y ↦ w y i) x (single i 1) := by
        rw [Finset.sum_neg_distrib]
    _ = -∫ x : Vec3, ∑ i : Fin 3, φ x * fderiv ℝ (fun y ↦ w y i) x (single i 1) := by
        rw [integral_finsetSum _ fun i _ ↦ hi_r i]
    _ = -∫ x : Vec3, φ x * spatialDiv w x := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [spatialDiv_apply, Finset.mul_sum]

/-- If `(U, π)` is suitable on `univ × (0, T)` and `U(·, t)` is $C^\infty(\mathbb{R}^3)$ at
every `t ∈ (0, T]`, then `spatialDiv (fun x ↦ U (x, t)) x = 0` everywhere on `ℝ^3 × (0, T]`. -/
theorem spatialDiv_eq_zero_of_suitable_of_contDiff {T : ℝ} {U : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cd : ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (fun x ↦ U (x, t))) :
    ∀ t ∈ Ioc 0 T, ∀ x : Vec3, spatialDiv (fun y ↦ U (y, t)) x = 0 := by
  obtain ⟨_, _, _, _, _, _, hu_cont, hdiv, _⟩ := hsw
  intro t ht
  have hdiv_t : ∀ φ : Vec3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : Vec3, φ x * spatialDiv (fun y ↦ U (y, t)) x = 0 := fun φ hφ hφ_cs ↦ by
    let ψ : Vec3 → Vec3 := ∇ φ
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))
    have hψ_cs : HasCompactSupport ψ :=
      hφ_cs.mono' fun x hx ↦ by_contra fun hn ↦ hx (TauCeti.gradient_of_notMem_tsupport hn)
    have hcont_t : ContinuousOn (fun s ↦ ∫ x in Set.univ, ⟪U (x, s), ψ x⟫) (Ioc 0 T) :=
      hu_cont ψ hψ_cd hψ_cs (subset_univ _)
    have hae0 : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∫ x in Set.univ, ⟪U (x, s), ψ x⟫ = 0 :=
      hdiv.mono fun s hs ↦ hs.2 φ hφ hφ_cs (subset_univ _)
    have h0 := eq_zero_of_continuousOn_Ioc_of_ae_Ioo hcont_t hae0 ht
    rw [Measure.restrict_univ] at h0
    rw [integral_inner_gradient_eq_neg_spatialDiv (hU_cd t ht) hφ hφ_cs] at h0
    linarith
  have hdiv_cont : Continuous (spatialDiv (fun y ↦ U (y, t))) :=
    ((hU_cd t ht).spatialDiv (m := 0) (by simp)).continuous
  have hae : spatialDiv (fun y ↦ U (y, t)) =ᵐ[volume] fun _ ↦ 0 := by
    have h0 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdiv_cont.locallyIntegrable.locallyIntegrableOn univ) fun φ hφ hφ_cs _ ↦ by
        simpa only [smul_eq_mul] using hdiv_t φ hφ hφ_cs
    exact h0.mono fun x hx ↦ hx (mem_univ x)
  intro x
  exact Measure.eqOn_open_of_ae_eq (by simpa using hae) isOpen_univ
    hdiv_cont.continuousOn continuousOn_const (mem_univ x)

private lemma volume_slab_diff_iUnion_parabolicCyl_eq_zero {T : ℝ}
    (δ : {q : Spacetime3 // q ∈ closedTopSlab T} → ℝ)
    (hδ : ∀ z, 0 < δ z) :
    volume ((univ ×ˢ Ioo 0 T) \ ⋃ z, parabolicCyl z.1 (δ z)) = 0 := by
  classical
  let O := ⋃ z : {q : Spacetime3 // q ∈ closedTopSlab T}, parabolicCyl z.1 (δ z)
  let D := (univ ×ˢ Ioo 0 T) \ O
  have hO_open : IsOpen O := isOpen_iUnion fun z ↦ isOpen_parabolicCyl z.1 (δ z)
  have hD_meas : MeasurableSet D :=
    (MeasurableSet.univ.prod measurableSet_Ioo).diff hO_open.measurableSet
  have hae_compl : ∀ᵐ z : Spacetime3 ∂volume, z ∉ D := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae hD_meas.compl).mpr (Eventually.of_forall fun x ↦ ?_)
    let E_x : Set ℝ := Prod.mk x ⁻¹' D
    let Iv : ℝ → Set ℝ := fun t ↦
      if ht : (x, t) ∈ closedTopSlab T then Ioo (t - (δ ⟨(x, t), ht⟩) ^ 2) t else ∅
    have hdisj : E_x.PairwiseDisjoint Iv := by
      intro t₁ ht₁ t₂ ht₂ hne
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact (this ht₂ ht₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      have hs₁ : (x, t₁) ∈ closedTopSlab T :=
        mem_closedTopSlab_iff.mpr ⟨ht₁.1.2.1, ht₁.1.2.2.le⟩
      have hs₂ : (x, t₂) ∈ closedTopSlab T :=
        mem_closedTopSlab_iff.mpr ⟨ht₂.1.2.1, ht₂.1.2.2.le⟩
      change Disjoint (Iv t₁) (Iv t₂)
      dsimp only [Iv]; split_ifs
      exact disjoint_left.mpr fun s hsA hsB ↦ ht₁.2 <| mem_iUnion.mpr ⟨⟨(x, t₂), hs₂⟩,
        mem_parabolicCyl_iff.mpr
          ⟨by rw [dist_self]; exact hδ _, by linarith [hsA.2, hsB.1], hlt⟩⟩
    have hE_cnt : E_x.Countable := hdisj.countable_of_isOpen
      (fun t ht ↦ by
        have hs : (x, t) ∈ closedTopSlab T := mem_closedTopSlab_iff.mpr ⟨ht.1.2.1, ht.1.2.2.le⟩
        dsimp only [Iv]; split_ifs; exact isOpen_Ioo)
      (fun t ht ↦ by
        have hs : (x, t) ∈ closedTopSlab T := mem_closedTopSlab_iff.mpr ⟨ht.1.2.1, ht.1.2.2.le⟩
        dsimp only [Iv]; split_ifs
        exact nonempty_Ioo.mpr (by linarith [sq_pos_of_pos (hδ ⟨(x, t), hs⟩)]))
    rw [ae_iff]; convert hE_cnt.measure_zero volume using 2; ext y; simp [E_x]
  rwa [ae_iff, show {z : Spacetime3 | ¬ z ∉ D} = D from Set.ext fun _ ↦ Classical.not_not]
    at hae_compl

/-- For a global suitable weak solution `(U, π)` whose spatial derivatives are locally jointly
continuous on `closedTopParabolicCyl`s, the weak velocity gradient witness `H` agrees a.e. on
`univ × (0, T)` with the classical Jacobian `spatialVelGrad U`. -/
theorem ae_eq_spatialVelGrad_of_hasWeakVelGradOn_contDiff {T : ℝ} {U : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cd : ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (fun x ↦ U (x, t)))
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ) ∧
      ContinuousOn (fun q ↦ iteratedFDeriv ℝ 1 (fun x ↦ U (x, q.2)) q.1)
        (closedTopParabolicCyl z δ)) :
    ∃ E₀ H, 0 ≤ E₀ ∧
      (∀ t ∈ Ioc 0 T, MemLp (fun x ↦ U (x, t)) 2 volume ∧ (∫ x, ‖U (x, t)‖ ^ 2) ≤ E₀) ∧
      AEStronglyMeasurable H (volume.restrict (Set.univ ×ˢ Ioo 0 T)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasWeakVelGradOn Set.univ (fun x ↦ U (x, t)) (fun x ↦ H (x, t))) ∧
      IsDistributionalMomentumOn Set.univ 0 T U H π ∧
      (∀ φ, IsLocalEnergyCutoffOn Set.univ 0 φ → ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∫ x in Set.univ, ‖U (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Set.univ ×ˢ Ioo 0 t, velGradNormSq (H z) * φ z) ≤
        ∫ z in Set.univ ×ˢ Ioo 0 t,
          (‖U z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))) ∧
      H =ᵐ[volume.restrict (Set.univ ×ˢ Ioo 0 T)] spatialVelGrad U := by
  classical
  obtain ⟨E₀, hE₀, hslice_all⟩ := memLp_two_and_integral_sq_le_of_suitable hsw
    fun z hz ↦ let ⟨δ, hδ, hc, _⟩ := hU_cyl z hz; ⟨δ, hδ, hc⟩
  obtain ⟨_, hT, _, _, _, _, _, _, _, H, _, hslice, hH_m, hH_int, hmom, hlocE⟩ := hsw
  refine ⟨E₀, H, hE₀, hslice_all, hH_m, hH_int, hslice.mono fun _ ht ↦ ht.2.2, hmom, hlocE, ?_⟩
  let δ : {q : Spacetime3 // q ∈ closedTopSlab T} → ℝ := fun z ↦ (hU_cyl z.1 z.2).choose
  have hδ : ∀ z, 0 < δ z := fun z ↦ (hU_cyl z.1 z.2).choose_spec.1
  let O : Set Spacetime3 := ⋃ z, parabolicCyl z.1 (δ z)
  have hO_open : IsOpen O := isOpen_iUnion fun z ↦ isOpen_parabolicCyl z.1 (δ z)
  let OI : Set Spacetime3 := O ∩ (univ ×ˢ Ioo 0 T)
  have hOI_open : IsOpen OI := hO_open.inter (isOpen_univ.prod isOpen_Ioo)
  have hsvg_cont_OI : ContinuousOn (fun q ↦ spatialVelGrad U q) OI := by
    intro q hq
    obtain ⟨z, hqz⟩ := mem_iUnion.mp hq.1
    have hcont1 := (hU_cyl z.1 z.2).choose_spec.2.2
    let G₀ : Spacetime3 → VelGrad3 := fun p i j ↦
      (iteratedFDeriv ℝ 1 (fun x ↦ U (x, p.2)) p.1 ![single j 1]) i
    have hcont_G₀ : ContinuousOn G₀ (closedTopParabolicCyl z.1 (δ z)) := by
      rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
      exact (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec3) Vec3
          ![single j 1]).continuous)).comp_continuousOn hcont1)
    let Uq : Set Spacetime3 := parabolicCyl z.1 (δ z) ∩ (univ ×ˢ Ioo 0 T)
    have hUq_open : IsOpen Uq := (isOpen_parabolicCyl _ _).inter (isOpen_univ.prod isOpen_Ioo)
    have hq_Uq : q ∈ Uq := ⟨hqz, hq.2⟩
    have heq_Uq : EqOn (spatialVelGrad U) G₀ Uq := fun p hp ↦ by
      ext i j
      have hd : DifferentiableAt ℝ (fun x ↦ U (x, p.2)) p.1 :=
        (hU_cd p.2 ⟨hp.2.2.1, hp.2.2.2.le⟩).differentiable (by simp) p.1
      rw [spatialVelGrad_apply,
        show (∇ (fun x ↦ U (x, p.2) i) p.1) j = ⟪∇ (fun x ↦ U (x, p.2) i) p.1, single j 1⟫ from by
          rw [PiLp.inner_apply]; simp,
        inner_gradient_left]
      have hc := ((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
      change (fderiv ℝ (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ fun x ↦ U (x, p.2)) p.1) (single j 1) =
        G₀ p i j
      rw [hc, ContinuousLinearMap.comp_apply]
      simp [G₀, iteratedFDeriv_one_apply]
    have hG₀_at : ContinuousAt G₀ q :=
      (hcont_G₀.mono (parabolicCyl_subset_closedTopParabolicCyl _ _)).continuousAt
        ((isOpen_parabolicCyl _ _).mem_nhds hqz)
    have hsp_at : ContinuousAt (spatialVelGrad U) q :=
      hG₀_at.congr (Filter.eventuallyEq_of_mem (hUq_open.mem_nhds hq_Uq)
        fun p hp ↦ (heq_Uq hp).symm)
    exact hsp_at.continuousWithinAt
  have hD_null : volume ((univ ×ˢ Ioo 0 T) \ O) = 0 :=
    volume_slab_diff_iUnion_parabolicCyl_eq_zero δ hδ
  have hsvg_asm : AEStronglyMeasurable (spatialVelGrad U) (volume.restrict (univ ×ˢ Ioo 0 T)) := by
    have hsub_eq : univ ×ˢ Ioo 0 T = OI ∪ ((univ ×ˢ Ioo 0 T) \ O) := by
      ext z; by_cases hzO : z ∈ O <;> simp [OI, hzO]
    have hdisj : Disjoint OI ((univ ×ˢ Ioo 0 T) \ O) :=
      disjoint_left.mpr fun z hz1 hz2 ↦ hz2.2 hz1.1
    have hres_eq : volume.restrict (univ ×ˢ Ioo 0 T) = volume.restrict OI := by
      rw [hsub_eq, Measure.restrict_union' hdisj hOI_open.measurableSet,
        Measure.restrict_eq_zero.mpr hD_null, add_zero]
    rw [hres_eq]
    exact hsvg_cont_OI.aestronglyMeasurable hOI_open.measurableSet
  have hae_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ H (x, t)) =ᵐ[volume] (fun x ↦ spatialVelGrad U (x, t)) := by
    refine (hslice.and (ae_restrict_mem measurableSet_Ioo)).mono fun t ⟨ht_s, ht_mem⟩ ↦ ?_
    have h1 : HasWeakVelGradOn univ (fun x ↦ U (x, t)) (fun x ↦ H (x, t)) := ht_s.2.2
    have h2 : HasWeakVelGradOn univ (fun x ↦ U (x, t)) (fun x ↦ spatialVelGrad U (x, t)) :=
      hasWeakVelGradOn_of_contDiffOn isOpen_univ
        ((hU_cd t ⟨ht_mem.1, ht_mem.2.le⟩).of_le (by simp) |>.contDiffOn)
    simpa using h1.ae_eq isOpen_univ h2
  have hprod := prod_restrict_univ_Ioo 0 T
  let f₁ := hH_m.mk H
  let f₂ := hsvg_asm.mk (spatialVelGrad U)
  have hf₁ : H =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] f₁ := hH_m.ae_eq_mk
  have hf₂ : spatialVelGrad U =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] f₂ := hsvg_asm.ae_eq_mk
  have hmeas_set : MeasurableSet {z : Spacetime3 | f₁ z ≠ f₂ z} := by
    have hsub : {z : Spacetime3 | f₁ z ≠ f₂ z} = ((fun z ↦ f₁ z - f₂ z) ⁻¹' {0})ᶜ := by
      ext z; simp [sub_eq_zero]
    rw [hsub]
    exact (((hH_m.stronglyMeasurable_mk.measurable.sub
      hsvg_asm.stronglyMeasurable_mk.measurable) (measurableSet_singleton 0)).compl)
  have hae_f : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ f₁ (x, t)) =ᵐ[volume] (fun x ↦ f₂ (x, t)) := by
    have h1 := ae_ae_swap_prod (hprod ▸ hf₁)
    have h2 := ae_ae_swap_prod (hprod ▸ hf₂)
    filter_upwards [hae_slice, h1, h2] with t hst h1t h2t
    have h1t' : (fun x ↦ H (x, t)) =ᵐ[volume] fun x ↦ f₁ (x, t) := h1t
    have h2t' : (fun x ↦ spatialVelGrad U (x, t)) =ᵐ[volume] fun x ↦ f₂ (x, t) := h2t
    exact (h1t'.symm.trans hst).trans h2t'
  have hnull_f : (volume.restrict (univ ×ˢ Ioo 0 T)) {z : Spacetime3 | f₁ z ≠ f₂ z} = 0 := by
    rw [hprod, Measure.prod_apply_symm hmeas_set]
    rw [lintegral_congr_ae (hae_f.mono fun t ht ↦ show volume _ = (0 : ℝ≥0∞) by
      simpa [Filter.EventuallyEq, ae_iff, Set.preimage] using ht), lintegral_zero]
  have hf12 : f₁ =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] f₂ := by
    rwa [Filter.EventuallyEq, ae_iff]
  exact hf₁.trans (hf12.trans hf₂.symm)

/-! ### Global $L^{10/3}$ and $L^3$ slab integrability and exterior $(C + D)$ decay -/

private lemma inv_six_add_inv_finrank_vec3_sp :
    (6 : ℝ≥0∞)⁻¹ + (finrank ℝ Vec3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have h : (6 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    simpa [ENNReal.coe_inv] using
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (6 : ℝ≥0)⁻¹ + 3⁻¹ = 2⁻¹)
  simpa [finrank_euclideanSpace_fin] using h

private lemma wholeSpace_scalar_h1_l6
    (u : TauCeti.W1p (volume : Measure Vec3) ⊤ 2) :
    MemLp (TauCeti.W1p.value u : Vec3 → ℝ) 6 volume ∧
      (∫ x : Vec3, |TauCeti.W1p.value u x| ^ 6) ^ (1 / 3 : ℝ) ≤
        wholeSpaceH1L6Const * ∫ x : Vec3, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  let μ₃ : Measure Vec3 := volume
  let S := TauCeti.W1p.sobolevEmbeddingTopL (mu := μ₃) ENNReal.ofNat_ne_top
    inv_six_add_inv_finrank_vec3_sp u
  have hS_ae : (S : Vec3 → ℝ) =ᵐ[volume] TauCeti.W1p.value u := by
    simpa using TauCeti.W1p.coeFn_sobolevEmbeddingTopL (mu := μ₃)
      ENNReal.ofNat_ne_top inv_six_add_inv_finrank_vec3_sp u
  refine ⟨(by simpa using Lp.memLp S : MemLp (S : _ → ℝ) 6 volume).ae_eq hS_ae, ?_⟩
  have hnorm_le := TauCeti.W1p.norm_sobolevEmbeddingTopL_le (mu := μ₃)
    ENNReal.ofNat_ne_top inv_six_add_inv_finrank_vec3_sp u
  rw [ENNReal.toReal_ofNat] at hnorm_le
  have hsq_le := pow_le_pow_left₀ (norm_nonneg S) hnorm_le 2
  have h6 : ∫ x : Vec3, |TauCeti.W1p.value u x| ^ 6 = ‖S‖ ^ 6 := by
    have hLp := Lp.integral_norm_rpow_eq_norm_rpow (p := 6) (by norm_num) (by norm_num) S
    simp only [Opens.coe_top, Measure.restrict_univ, ENNReal.toReal_ofNat, Real.rpow_ofNat] at hLp
    exact (integral_congr_ae (hS_ae.mono fun x hx ↦ by
      change |TauCeti.W1p.value u x| ^ 6 = ‖S x‖ ^ 6; rw [← hx, Real.norm_eq_abs])).trans hLp
  have hgrad_sq : ∫ x : Vec3, ‖TauCeti.W1p.gradient u x‖ ^ 2 =
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    simpa using TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  rw [h6, show (‖S‖ ^ 6) ^ (1 / 3 : ℝ) = ‖S‖ ^ 2 by
    rw [← Real.rpow_natCast ‖S‖ 6, ← Real.rpow_mul (norm_nonneg S)]; norm_num, hgrad_sq]
  let C_gns : ℝ :=
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Vec3) 2 : ℝ)
  have hC_le : C_gns ^ 2 ≤ wholeSpaceH1L6Const := by
    rw [wholeSpaceH1L6Const_def]
    nlinarith [sq_nonneg C_gns]
  calc ‖S‖ ^ 2 ≤ (C_gns * ‖TauCeti.W1p.gradient u‖) ^ 2 := hsq_le
    _ = C_gns ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := mul_pow _ _ _
    _ ≤ wholeSpaceH1L6Const * ‖TauCeti.W1p.gradient u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)

private lemma slice_ten_div_three_of_w1p {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw2 : MemLp w 2 volume) (hwg : HasWeakVelGradOn Set.univ w G)
    (hG_int : Integrable (fun x ↦ velGradNormSq (G x)) volume) :
    Integrable (fun x ↦ ‖w x‖ ^ (10 / 3 : ℝ)) volume ∧
      ∫ x, ‖w x‖ ^ (10 / 3 : ℝ) ≤
        3 * wholeSpaceH1L6Const * (∫ x, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ) *
          ∫ x, velGradNormSq (G x) := by
  choose w_sob hw_val hw_grad using exists_w1p_of_hasWeakVelGradOn isOpen_univ hwg
    (by simpa only [Measure.restrict_univ] using hw2)
    (memLp_velGrad_of_hasWeakVelGradOn hwg (by simpa only [Measure.restrict_univ] using hG_int))
  have hw_val' : ∀ i : Fin 3, TauCeti.W1p.value (w_sob i) =ᵐ[volume] fun x ↦ w x i := fun i ↦ by
    simpa only [Measure.restrict_univ] using hw_val i
  have hw_grad' : ∀ i : Fin 3,
      TauCeti.W1p.gradient (w_sob i) =ᵐ[volume] fun x ↦ WithLp.toLp 2 (G x i) := fun i ↦ by
    simpa only [Measure.restrict_univ] using hw_grad i
  have hi_mem6 : ∀ i : Fin 3, MemLp (fun x ↦ w x i) 6 volume :=
    fun i ↦ (wholeSpace_scalar_h1_l6 (w_sob i)).1.ae_eq (hw_val' i)
  have hi_int6 : ∀ i : Fin 3, Integrable (fun x ↦ |w x i| ^ 6) volume := fun i ↦ by
    simpa only [Real.norm_eq_abs] using (hi_mem6 i).integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
  have hw6 : Integrable (fun x ↦ ‖w x‖ ^ 6) volume :=
    (memLp_piLp_iff.2 hi_mem6).integrable_norm_pow (by norm_num)
  have hi_est : ∀ i : Fin 3,
      (∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) ≤ wholeSpaceH1L6Const * ∫ x, ∑ j : Fin 3, G x i j ^ 2 :=
    fun i ↦ by
      have h6_eq : (∫ x, |TauCeti.W1p.value (w_sob i) x| ^ 6) = ∫ x, |w x i| ^ 6 :=
        integral_congr_ae ((hw_val' i).mono fun _ hx ↦ congr_arg (fun t : ℝ ↦ |t| ^ 6) hx)
      have hg_eq : (∫ x, ‖TauCeti.W1p.gradient (w_sob i) x‖ ^ 2) =
          ∫ x, ∑ j : Fin 3, G x i j ^ 2 :=
        integral_congr_ae ((hw_grad' i).mono fun _ hx ↦ by
          simp only [hx, EuclideanSpace.real_norm_sq_eq])
      rw [← h6_eq, ← hg_eq]; exact (wholeSpace_scalar_h1_l6 (w_sob i)).2
  have hg_int : ∀ i : Fin 3, Integrable (fun x ↦ ∑ j : Fin 3, G x i j ^ 2) volume := fun i ↦ by
    have hgrad_int : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (w_sob i) x‖ ^ 2) volume := by
      simpa using (Lp.memLp (TauCeti.W1p.gradient (w_sob i))).norm.integrable_sq
    exact hgrad_int.congr ((hw_grad' i).mono fun _ hx ↦ by
      simp only [hx, EuclideanSpace.real_norm_sq_eq])
  have hsum_G : ∑ i : Fin 3, ∫ x, ∑ j : Fin 3, G x i j ^ 2 = ∫ x, velGradNormSq (G x) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (velGradNormSq_apply _).symm)
  have hpt6 : ∀ x, ‖w x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, |w x i| ^ 6 := fun x ↦ by
    have hcheb := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun i : Fin 3 ↦ |w x i| ^ 2) (fun _ _ ↦ sq_nonneg _) 2
    have hsq : ‖w x‖ ^ 2 = ∑ i : Fin 3, |w x i| ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, sq_abs]
    rw [show ‖w x‖ ^ 6 = (‖w x‖ ^ 2) ^ 3 by ring, hsq]
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ← pow_mul,
      show (3 : ℝ) ^ 2 = 9 by norm_num] using hcheb
  have hint6_le : ∫ x, ‖w x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, ∫ x, |w x i| ^ 6 :=
    (integral_mono hw6 ((integrable_finsetSum Finset.univ fun i _ ↦ hi_int6 i).const_mul 9)
      hpt6).trans_eq ((integral_const_mul 9 _).trans
      (congrArg (9 * ·) (integral_finsetSum Finset.univ fun i _ ↦ hi_int6 i)))
  have hi_nn : ∀ i : Fin 3, 0 ≤ ∫ x, |w x i| ^ 6 :=
    fun _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 6
  have h9 : (9 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 :=
    (Real.rpow_le_rpow (by positivity) (show (9 : ℝ) ≤ 3 ^ 3 by norm_num) (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by positivity)]; norm_num)
  have hsum_rpow : (∑ i : Fin 3, ∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) ≤
      ∑ i : Fin 3, (∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) := by
    simp only [Fin.sum_univ_three]
    exact (Real.rpow_add_le_add_rpow (p := 1 / 3) (add_nonneg (hi_nn 0) (hi_nn 1)) (hi_nn 2)
      (by norm_num) (by norm_num)).trans (add_le_add
        (Real.rpow_add_le_add_rpow (p := 1 / 3) (hi_nn 0) (hi_nn 1) (by norm_num) (by norm_num))
        le_rfl)
  have h6_rpow_le : (∫ x, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      3 * wholeSpaceH1L6Const * ∫ x, velGradNormSq (G x) := by
    calc (∫ x, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ)
        ≤ (9 * ∑ i : Fin 3, ∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint6_le (by positivity)
      _ = (9 : ℝ) ^ (1 / 3 : ℝ) * (∑ i : Fin 3, ∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hi_nn i)
      _ ≤ 3 * ∑ i : Fin 3, (∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) :=
          mul_le_mul h9 hsum_rpow (by positivity) (by positivity)
      _ ≤ 3 * ∑ i : Fin 3, wholeSpaceH1L6Const * ∫ x, ∑ j : Fin 3, G x i j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_est i) (by norm_num)
      _ = 3 * wholeSpaceH1L6Const * ∫ x, velGradNormSq (G x) := by
          rw [← Finset.mul_sum, hsum_G, mul_assoc]
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hw2_int : Integrable (fun x ↦ ‖w x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable).mp hw2
  have hf_asm : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ (4 / 3 : ℝ)) volume :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
      hw2.aestronglyMeasurable.norm
  have hg_asm : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ (2 : ℝ)) volume :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp_aestronglyMeasurable
      hw2.aestronglyMeasurable.norm
  have hf_mem : MemLp (fun x ↦ ‖w x‖ ^ (4 / 3 : ℝ)) (ENNReal.ofReal (3 / 2)) volume :=
    (integrable_norm_rpow_iff hf_asm (ENNReal.ofReal_pos.2 hpq.pos).ne'
      ENNReal.ofReal_ne_top).1 (by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal hpq.nonneg, ← Real.rpow_mul (norm_nonneg _),
          show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num, Real.rpow_ofNat] using hw2_int)
  have hg_mem : MemLp (fun x ↦ ‖w x‖ ^ (2 : ℝ)) (ENNReal.ofReal 3) volume :=
    (integrable_norm_rpow_iff hg_asm (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top).1 (by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal hpq.symm.nonneg, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℝ) * 3 = (6 : ℕ) by norm_num, Real.rpow_natCast] using hw6)
  have : ENNReal.HolderConjugate (ENNReal.ofReal (3 / 2)) (ENNReal.ofReal 3) := hpq.ennrealOfReal
  have hmul_eq : (fun x ↦ ‖w x‖ ^ (4 / 3 : ℝ) * ‖w x‖ ^ (2 : ℝ)) =
      fun x ↦ ‖w x‖ ^ (10 / 3 : ℝ) := funext fun x ↦ by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num), show (4 / 3 : ℝ) + 2 = 10 / 3 by norm_num]
  refine ⟨hmul_eq ▸ hf_mem.integrable_mul hg_mem, ?_⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hf_mem hg_mem
  rw [hmul_eq] at hhold
  simp only [show (fun x ↦ (‖w x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)) = fun x ↦ ‖w x‖ ^ 2 from
      funext fun x ↦ by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num,
    show (fun x ↦ (‖w x‖ ^ (2 : ℝ)) ^ (3 : ℝ)) = fun x ↦ ‖w x‖ ^ 6 from
      funext fun x ↦ by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  refine hhold.trans ?_
  calc (∫ x, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ) * (∫ x, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ)
      ≤ (∫ x, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ) * (3 * wholeSpaceH1L6Const * ∫ x, velGradNormSq (G x)) :=
        mul_le_mul_of_nonneg_left h6_rpow_le
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
    _ = 3 * wholeSpaceH1L6Const * (∫ x, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ) *
          ∫ x, velGradNormSq (G x) := by ring

/-- Global space-time $L^2$, $L^{10/3}$, and $L^3$ integrability of a suitable weak solution on
$\mathbb{R}^3 \times (0, T)$. -/
theorem integrableOn_slab_norm_cube_of_suitable {T : ℝ} {U : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π) :
    IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (Set.univ ×ˢ Ioo 0 T) volume ∧
      IntegrableOn (fun z ↦ ‖U z‖ ^ (10 / 3 : ℝ)) (Set.univ ×ˢ Ioo 0 T) volume ∧
      IntegrableOn (fun z ↦ ‖U z‖ ^ 3) (Set.univ ×ˢ Ioo 0 T) volume := by
  obtain ⟨_, hT, hu_m, _, _, _, _, _, E₀, H, hE₀, hslice, _, hH_int, _, _⟩ := hsw
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict ((univ : Set Vec3) ×ˢ Ioo 0 T) =
      (volume : Measure Vec3).prod ν := prod_restrict_univ_Ioo 0 T
  have hu_prod : AEStronglyMeasurable U ((volume : Measure Vec3).prod ν) := hprod ▸ hu_m
  have hG_prod : Integrable (fun z ↦ velGradNormSq (H z)) ((volume : Measure Vec3).prod ν) := by
    rwa [IntegrableOn, hprod] at hH_int
  have hG_sl := ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).1
  have hG_t : Integrable (fun t ↦ ∫ x, velGradNormSq (H (x, t))) ν :=
    ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).2.congr
      (Eventually.of_forall fun _ ↦ integral_congr_ae (Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (velGradNormSq_nonneg _)))
  have hu2_m : AEStronglyMeasurable (fun z ↦ ‖U z‖ ^ 2) ((volume : Measure Vec3).prod ν) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hu_prod
  have hu2_sl : ∀ᵐ t ∂ν, Integrable (fun x ↦ ‖U (x, t)‖ ^ 2) volume ∧
      (∫ x, ‖U (x, t)‖ ^ 2) ≤ E₀ := hslice.mono fun t ⟨hlp, hle, _⟩ ↦ by
    have hlp' : MemLp (fun x ↦ U (x, t)) 2 volume := by simpa using hlp
    exact ⟨hlp'.norm.integrable_sq, by simpa only [Measure.restrict_univ] using hle⟩
  have hint2 : IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (univ ×ˢ Ioo 0 T) volume := by
    rw [IntegrableOn, hprod, integrable_prod_iff' hu2_m]
    refine ⟨hu2_sl.mono fun _ h ↦ h.1, (integrable_const E₀).mono'
      hu2_m.norm.prod_swap.integral_prod_right' (hu2_sl.mono fun t ⟨_, hle⟩ ↦ ?_)⟩
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hle
  have hu10_m : AEStronglyMeasurable (fun z ↦ ‖U z‖ ^ (10 / 3 : ℝ))
      ((volume : Measure Vec3).prod ν) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
      hu_prod.norm
  have hu10_sl : ∀ᵐ t ∂ν, Integrable (fun x ↦ ‖U (x, t)‖ ^ (10 / 3 : ℝ)) volume ∧
      (∫ x, ‖U (x, t)‖ ^ (10 / 3 : ℝ)) ≤
        3 * wholeSpaceH1L6Const * E₀ ^ (2 / 3 : ℝ) * ∫ x, velGradNormSq (H (x, t)) := by
    refine (hslice.and hG_sl).mono fun t ⟨⟨hlp, hle, hwg⟩, hGt⟩ ↦ ?_
    have hlp' : MemLp (fun x ↦ U (x, t)) 2 volume := by simpa using hlp
    have hle' : (∫ x, ‖U (x, t)‖ ^ 2) ≤ E₀ := by simpa only [Measure.restrict_univ] using hle
    obtain ⟨hint_t, hle_t⟩ := slice_ten_div_three_of_w1p hlp' hwg hGt
    refine ⟨hint_t, hle_t.trans ?_⟩
    have hrpow : (∫ x, ‖U (x, t)‖ ^ 2) ^ (2 / 3 : ℝ) ≤ E₀ ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hle' (by norm_num)
    have hG_nn : 0 ≤ ∫ x, velGradNormSq (H (x, t)) :=
      integral_nonneg fun _ ↦ velGradNormSq_nonneg _
    have hc_nn : 0 ≤ 3 * wholeSpaceH1L6Const := by linarith [wholeSpaceH1L6Const_pos]
    nlinarith [mul_le_mul_of_nonneg_left hrpow hc_nn]
  have hint10 : IntegrableOn (fun z ↦ ‖U z‖ ^ (10 / 3 : ℝ)) (univ ×ˢ Ioo 0 T) volume := by
    rw [IntegrableOn, hprod, integrable_prod_iff' hu10_m]
    refine ⟨hu10_sl.mono fun _ h ↦ h.1,
      (hG_t.const_mul (3 * wholeSpaceH1L6Const * E₀ ^ (2 / 3 : ℝ))).mono'
        hu10_m.norm.prod_swap.integral_prod_right' (hu10_sl.mono fun t ⟨_, hle⟩ ↦ ?_)⟩
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle.trans_eq (by ring)
  have hint3 : IntegrableOn (fun z ↦ ‖U z‖ ^ 3) (univ ×ˢ Ioo 0 T) volume := by
    refine (hint2.add hint10).mono' ((continuous_norm.pow 3).comp_aestronglyMeasurable hu_m) ?_
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    dsimp only [Pi.add_apply]
    by_cases h1 : ‖U z‖ ≤ 1
    · have h32 : ‖U z‖ ^ 3 ≤ ‖U z‖ ^ 2 := by nlinarith [norm_nonneg (U z), sq_nonneg ‖U z‖]
      linarith [Real.rpow_nonneg (norm_nonneg (U z)) (10 / 3 : ℝ)]
    · push Not at h1
      have h310 : ‖U z‖ ^ 3 ≤ ‖U z‖ ^ (10 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ‖U z‖ 3]
        exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
      linarith [sq_nonneg ‖U z‖]
  exact ⟨hint2, hint10, hint3⟩

/-- Uniform spatial-infinity decay of $C(U; (x_0, t_0), r_0) + D(\pi; (x_0, t_0), r_0)$ for
global suitable weak solutions $(U, \pi)$ on $\mathbb{R}^3 \times (0, T)$. -/
theorem exterior_scaledL3VelC_add_scaledPressureD_le {T : ℝ} {U : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ (x₀ : Vec3) (t₀ : ℝ), R₀ ≤ ‖x₀‖ → 0 ≤ t₀ - r₀ ^ 2 → t₀ ≤ T →
      scaledL3VelC U (x₀, t₀) r₀ + scaledPressureD π (x₀, t₀) r₀ ≤ ε := by
  have hu3 := (integrableOn_slab_norm_cube_of_suitable hsw).2.2
  obtain ⟨_, _, _, hπ_m, hπ_int, _, _, _, _⟩ := hsw
  let F : Spacetime3 → ℝ := fun z ↦ ‖U z‖ ^ 3 + |π z| ^ (3 / 2 : ℝ)
  have hF_int : IntegrableOn F (Set.univ ×ˢ Ioo 0 T) volume := hu3.add hπ_int
  let S : ℕ → Set Spacetime3 := fun n ↦ {z : Spacetime3 | (n : ℝ) ≤ ‖z.1‖}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_le measurable_const (continuous_norm.comp continuous_fst).measurable
  let g : ℕ → Spacetime3 → ℝ := fun n z ↦ (S n).indicator F z
  have hg_m : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Set.univ ×ˢ Ioo 0 T)) :=
    fun n ↦ hF_int.aestronglyMeasurable.indicator (hS_meas n)
  have hg_bd : ∀ n, ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Ioo 0 T), ‖g n z‖ ≤ F z := fun n ↦
    Eventually.of_forall fun z ↦ by
      dsimp only [g]
      have hF_nn : 0 ≤ F z := add_nonneg (pow_nonneg (norm_nonneg _) 3)
        (Real.rpow_nonneg (abs_nonneg _) _)
      by_cases hz : z ∈ S n
      · rw [indicator_of_mem hz, Real.norm_of_nonneg hF_nn]
      · rw [indicator_of_notMem hz, norm_zero]; exact hF_nn
  have hg_lim : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Ioo 0 T),
      Tendsto (fun n ↦ g n z) atTop (𝓝 0) := Eventually.of_forall fun z ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖z.1‖
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [g]
      have hnot : z ∉ S n := by
        change ¬ (n : ℝ) ≤ ‖z.1‖
        push Not
        exact hN.trans_le (Nat.cast_le.mpr hn)
      exact (indicator_of_notMem hnot F).symm)
  have htend := tendsto_integral_of_dominated_convergence F hg_m hF_int hg_bd hg_lim
  rw [integral_zero] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r₀ ^ 2 * ε))).exists
  refine ⟨(N : ℝ) + r₀, by positivity, fun x₀ t₀ hx₀ ht_lo ht_hi ↦ ?_⟩
  have hQ_sub : parabolicCyl (x₀, t₀) r₀ ⊆ Set.univ ×ˢ Ioo 0 T := fun z hz ↦ by
    rw [mem_parabolicCyl_iff] at hz
    exact ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hg_eq : ∫ z in parabolicCyl (x₀, t₀) r₀, F z =
      ∫ z in parabolicCyl (x₀, t₀) r₀, g N z := by
    refine setIntegral_congr_fun (measurableSet_parabolicCyl _ _) fun z hz ↦ ?_
    have hz_ball : dist z.1 x₀ < r₀ := (mem_parabolicCyl_iff.mp hz).1
    have hx_le : ‖x₀‖ ≤ ‖z.1‖ + ‖z.1 - x₀‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le z.1 (z.1 - x₀)
    rw [dist_eq_norm] at hz_ball
    have hge : (N : ℝ) ≤ ‖z.1‖ := by linarith
    exact (indicator_of_mem hge F).symm
  have hgN_nn : ∀ z, 0 ≤ g N z := fun z ↦ by
    dsimp only [g]
    exact indicator_nonneg (fun _ _ ↦ add_nonneg (pow_nonneg (norm_nonneg _) 3)
      (Real.rpow_nonneg (abs_nonneg _) _)) z
  have hsum_le : (∫ z in parabolicCyl (x₀, t₀) r₀, F z) ≤ r₀ ^ 2 * ε := by
    rw [hg_eq]
    have hgN_int : IntegrableOn (g N) (Set.univ ×ˢ Ioo 0 T) volume :=
      hF_int.mono' (hg_m N) (hg_bd N)
    calc ∫ z in parabolicCyl (x₀, t₀) r₀, g N z
        ≤ ∫ z in Set.univ ×ˢ Ioo 0 T, g N z :=
          setIntegral_mono_set hgN_int (Eventually.of_forall hgN_nn) hQ_sub.eventuallySubset
      _ ≤ r₀ ^ 2 * ε := hN.le
  rw [scaledL3VelC_apply, scaledPressureD_apply, ← mul_add,
    ← integral_add (hu3.mono_set hQ_sub) (hπ_int.mono_set hQ_sub)]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by field_simp [hr₀.ne'])


end IncompressibleNavierStokes

end
