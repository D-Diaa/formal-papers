module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import PaperLib.Dynamics.Complex.ClassK.Classification
public import PaperLib.Dynamics.Complex.FatouSullivan.BeltramiHolomorphy
public import PaperLib.Dynamics.Complex.FatouSullivan.ConstantRank
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness

import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Disk Rotation Matching, Grand-Orbit Beltrami Pullback, and Julia-Set Rigidity

This module supplies the dynamical rigidity and grand-orbit Beltrami pullback steps for Sullivan's
no-wandering-domains theorem:

1. `exists_disk_rotation_of_beltrami_match`: matching two Beltrami homeomorphisms on a wandering
   domain `U₀ ∋ ∞` yields a circle rotation `u : Circle` intertwining `ψ s` and `ψ t` with
   `Ψ = (Φ t).symm ∘ Φ s`.
2. `exists_grandOrbit_beltrami_family`: constructing a `C¹` family of `f`-invariant compactly
   supported Beltrami coefficients on the grand orbit of a simply connected wandering domain `U₀`
   from a smooth disk-deformation family.
3. `eqOn_sphereJuliaSet_of_commute_path`: any continuous path `Ψ τ` of homeomorphisms commuting
   with a non-Möbius rational map `f` and starting at `Ψ 0 = id` fixes every point of
   `sphereJuliaSet ∅ f`.

## References

- Dennis Sullivan, *Quasiconformal homeomorphisms and dynamics I. Solution of the Fatou–Julia
  problem on wandering domains*, Annals of Mathematics (2) **122** (1985), no. 3, 401–418,
  DOI `10.2307/1971308`.
-/

public section

namespace PaperLib.Dynamics

open Complex _root_.Dynamics Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal ComplexConjugate ContDiff Distributions Manifold

section BeltramiConjugacy

/-! ### Section 4: Disk rotation matching from Beltrami solutions -/

/-- Given two Beltrami solutions `ρ_s, ρ_t` whose `OnePoint ℂ` extensions `Φ_s, Φ_t` satisfy
`Φ_s '' U₀ = Φ_t '' U₀` on an open `U₀ ∋ ∞` biholomorphic to `ball 0 1` via `h` (`h 0 = ∞`), and
smooth norm-preserving disk maps `ψ_s, ψ_t` whose pullbacks `ψ_s ∘ h_ℂ⁻¹` and `ψ_t ∘ h_ℂ⁻¹` solve
the `μ_s` and `μ_t` Beltrami equations on `U₀ \ {∞}`, there exists a rotation `u : Circle` such
that `h ((ψ_t).symm (u * ψ_s w)) = (Φ_t.symm ∘ Φ_s) (h w)` for all `w ∈ ball 0 1`. -/
theorem exists_disk_rotation_of_beltrami_match {U₀ : Set (OnePoint ℂ)} (hU₀ : IsOpen U₀)
    {h : ℂ → OnePoint ℂ} (hh0 : h 0 = (OnePoint.infty : OnePoint ℂ))
    (hh_bij : Set.BijOn h (ball (0 : ℂ) 1) U₀)
    (hh_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (ball (0 : ℂ) 1))
    {k : ℝ} {μ_s μ_t : ℂ → ℂ} {ρ_s ρ_t : ℂ ≃ₜ ℂ}
    (hρs : IsCompactBeltramiSolution k μ_s ρ_s) (hρt : IsCompactBeltramiSolution k μ_t ρ_t)
    {ψ_s ψ_t : ℂ ≃ₜ ℂ}
    (hψs_cd : ContDiff ℝ 1 (ψ_s : ℂ → ℂ)) (hψt_cd : ContDiff ℝ 1 (ψ_t : ℂ → ℂ))
    (hψs_norm : ∀ z : ℂ, ‖ψ_s z‖ = ‖z‖) (hψt_norm : ∀ z : ℂ, ‖ψ_t z‖ = ‖z‖)
    (hmatch_s : ∀ᵐ z : ℂ ∂volume.restrict (OnePoint.some ⁻¹' U₀),
      planarWirtingerDerivBar (fun u ↦ ψ_s (Function.invFunOn h (ball 0 1) (u : OnePoint ℂ))) z =
        μ_s z * planarWirtingerDeriv
          (fun u ↦ ψ_s (Function.invFunOn h (ball 0 1) (u : OnePoint ℂ))) z)
    (hmatch_t : ∀ᵐ z : ℂ ∂volume.restrict (OnePoint.some ⁻¹' U₀),
      planarWirtingerDerivBar (fun u ↦ ψ_t (Function.invFunOn h (ball 0 1) (u : OnePoint ℂ))) z =
        μ_t z * planarWirtingerDeriv
          (fun u ↦ ψ_t (Function.invFunOn h (ball 0 1) (u : OnePoint ℂ))) z)
    (himg_eq : onePointHomeomorphOfHomeomorph ρ_s '' U₀ =
      onePointHomeomorphOfHomeomorph ρ_t '' U₀) :
    ∃ u : Circle, ∀ w ∈ ball (0 : ℂ) 1,
      h (ψ_t.symm ((u : ℂ) * ψ_s w)) =
        (onePointHomeomorphOfHomeomorph ρ_t).symm (onePointHomeomorphOfHomeomorph ρ_s (h w)) := by
  let Φ_s := onePointHomeomorphOfHomeomorph ρ_s
  let Φ_t := onePointHomeomorphOfHomeomorph ρ_t
  let Ψ' : OnePoint ℂ ≃ₜ OnePoint ℂ := Φ_s.trans Φ_t.symm
  have hΨ'_apply : ∀ z, Ψ' z = Φ_t.symm (Φ_s z) := fun _ ↦ rfl
  have hΨ'_U₀ : ∀ z ∈ U₀, Ψ' z ∈ U₀ := fun z hz ↦ by
    have hmem : Φ_s z ∈ Φ_t '' U₀ := himg_eq ▸ ⟨z, hz, rfl⟩
    rcases hmem with ⟨z', hz', hz'eq⟩
    rw [hΨ'_apply, ← hz'eq, Φ_t.symm_apply_apply]; exact hz'
  let h_inv : OnePoint ℂ → ℂ := Function.invFunOn h (ball (0 : ℂ) 1)
  have hleft : LeftInvOn h_inv h (ball (0 : ℂ) 1) := hh_bij.injOn.leftInvOn_invFunOn
  have hright : RightInvOn h_inv h U₀ := hh_bij.surjOn.rightInvOn_invFunOn
  have hmaps : MapsTo h_inv U₀ (ball (0 : ℂ) 1) := hh_bij.surjOn.mapsTo_invFunOn
  have hh_inv_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h_inv U₀ :=
    mdifferentiableOn_invFunOn_ball hh_bij hh_md
  let U₀_fin : Opens ℂ := ⟨OnePoint.some ⁻¹' U₀, hU₀.preimage OnePoint.continuous_coe⟩
  have hh_inv_diff : DifferentiableOn ℂ (fun u : ℂ ↦ h_inv (u : OnePoint ℂ)) (U₀_fin : Set ℂ) := by
    intro u hu
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) u :=
      OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : ℂ ↦ h_inv (x : OnePoint ℂ)) u :=
      ((hh_inv_md (u : OnePoint ℂ) hu).mdifferentiableAt (hU₀.mem_nhds hu)).comp u hcoe_md
    exact (mdifferentiableAt_iff_differentiableAt.mp hmd).differentiableWithinAt
  have hGs_cd : ContDiffOn ℝ 1 (fun u : ℂ ↦ ψ_s (h_inv (u : OnePoint ℂ))) (U₀_fin : Set ℂ) :=
    hψs_cd.comp_contDiffOn ((hh_inv_diff.contDiffOn U₀_fin.isOpen).restrict_scalars ℝ
      |>.of_le le_top)
  have hGt_cd : ContDiffOn ℝ 1 (fun u : ℂ ↦ ψ_t (h_inv (u : OnePoint ℂ))) (U₀_fin : Set ℂ) :=
    hψt_cd.comp_contDiffOn ((hh_inv_diff.contDiffOn U₀_fin.isOpen).restrict_scalars ℝ
      |>.of_le le_top)
  have hAs_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ψ_s (h_inv (ρ_s.symm w : OnePoint ℂ)))
      (ρ_s '' (U₀_fin : Set ℂ)) :=
    differentiableOn_smooth_comp_symm hρs U₀_fin hGs_cd hmatch_s
  have hAt_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ψ_t (h_inv (ρ_t.symm w : OnePoint ℂ)))
      (ρ_t '' (U₀_fin : Set ℂ)) :=
    differentiableOn_smooth_comp_symm hρt U₀_fin hGt_cd hmatch_t
  have hΩ_eq : ρ_s '' (U₀_fin : Set ℂ) = ρ_t '' (U₀_fin : Set ℂ) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hmem : Φ_s (z : OnePoint ℂ) ∈ Φ_t '' U₀ := himg_eq ▸ ⟨(z : OnePoint ℂ), hz, rfl⟩
      rcases hmem with ⟨z', hz', hz'eq⟩
      cases z' with
      | infty =>
        have : ((ρ_s z : ℂ) : OnePoint ℂ) = OnePoint.infty := by simpa [Φ_s, Φ_t] using hz'eq.symm
        exact absurd this (OnePoint.coe_ne_infty _)
      | coe u =>
        exact ⟨u, hz', OnePoint.coe_injective (by simpa [Φ_s, Φ_t] using hz'eq)⟩
    · rintro ⟨z, hz, rfl⟩
      have hmem : Φ_t (z : OnePoint ℂ) ∈ Φ_s '' U₀ := himg_eq.symm ▸ ⟨(z : OnePoint ℂ), hz, rfl⟩
      rcases hmem with ⟨z', hz', hz'eq⟩
      cases z' with
      | infty =>
        have : ((ρ_t z : ℂ) : OnePoint ℂ) = OnePoint.infty := by simpa [Φ_s, Φ_t] using hz'eq.symm
        exact absurd this (OnePoint.coe_ne_infty _)
      | coe u =>
        exact ⟨u, hz', OnePoint.coe_injective (by simpa [Φ_s, Φ_t] using hz'eq)⟩
  let A_s : ℂ → ℂ := fun w ↦ ψ_s (h_inv (ρ_s.symm w : OnePoint ℂ))
  let A_t : ℂ → ℂ := fun w ↦ ψ_t (h_inv (ρ_t.symm w : OnePoint ℂ))
  have hΩ_open : IsOpen (ρ_s '' (U₀_fin : Set ℂ)) := ρ_s.isOpenMap _ U₀_fin.isOpen
  have hAs_inj : Set.InjOn A_s (ρ_s '' (U₀_fin : Set ℂ)) := by
    rintro w₁ ⟨z₁, hz₁, rfl⟩ w₂ ⟨z₂, hz₂, rfl⟩ hEq
    have h1 : h_inv (z₁ : OnePoint ℂ) = h_inv (z₂ : OnePoint ℂ) := by
      apply ψ_s.injective; simpa [A_s] using hEq
    have h2 : (z₁ : OnePoint ℂ) = (z₂ : OnePoint ℂ) := by
      rw [← hright hz₁, ← hright hz₂, h1]
    exact congrArg ρ_s (OnePoint.coe_injective h2)
  have hAs_img : A_s '' (ρ_s '' (U₀_fin : Set ℂ)) = ball (0 : ℂ) 1 \ {0} := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hball : h_inv (z : OnePoint ℂ) ∈ ball (0 : ℂ) 1 := hmaps hz
      have hne : h_inv (z : OnePoint ℂ) ≠ 0 := fun h0 ↦ by
        have := hright hz; rw [h0, hh0] at this; exact OnePoint.coe_ne_infty z this.symm
      refine ⟨?_, ?_⟩
      · simpa [A_s, mem_ball_zero_iff, hψs_norm] using hball
      · intro h0; apply hne
        simp only [mem_singleton_iff, A_s, ρ_s.symm_apply_apply] at h0
        have : ‖ψ_s (h_inv (z : OnePoint ℂ))‖ = 0 := by rw [h0, norm_zero]
        rw [hψs_norm, norm_eq_zero] at this; exact this
    · rintro ⟨hy_ball, hy_ne⟩
      let w : ℂ := ψ_s.symm y
      have hw_ball : w ∈ ball (0 : ℂ) 1 := by
        have hnorm : ‖w‖ = ‖y‖ := by rw [← hψs_norm w, ψ_s.apply_symm_apply]
        simpa [mem_ball_zero_iff, hnorm] using hy_ball
      have hw_ne : w ≠ 0 := fun h0 ↦ hy_ne (by
        have hnorm : ‖y‖ = 0 := by
          rw [← ψ_s.apply_symm_apply y, hψs_norm]; change ‖w‖ = 0; rw [h0, norm_zero]
        exact norm_eq_zero.mp hnorm)
      have hhw_ne : h w ≠ (OnePoint.infty : OnePoint ℂ) := fun hinf ↦
        hw_ne (hh_bij.injOn hw_ball (mem_ball_self zero_lt_one) (hinf.trans hh0.symm))
      cases hhw : h w with
      | infty => exact absurd hhw hhw_ne
      | coe z =>
        have hzU : (z : OnePoint ℂ) ∈ U₀ := hhw ▸ hh_bij.mapsTo hw_ball
        refine ⟨ρ_s z, ⟨z, hzU, rfl⟩, ?_⟩
        change ψ_s (h_inv (ρ_s.symm (ρ_s z) : OnePoint ℂ)) = y
        rw [ρ_s.symm_apply_apply, ← hhw, hleft hw_ball, ψ_s.apply_symm_apply]
  let m : ℂ → ℂ := fun y ↦ ψ_t (h_inv (Ψ' (h (ψ_s.symm y))))
  have hψs0 : ψ_s 0 = 0 := norm_eq_zero.mp (by rw [hψs_norm, norm_zero])
  have hψt0 : ψ_t 0 = 0 := norm_eq_zero.mp (by rw [hψt_norm, norm_zero])
  have hm0 : m 0 = 0 := by
    have hs0 : ψ_s.symm 0 = 0 := by
      calc ψ_s.symm 0 = ψ_s.symm (ψ_s 0) := by rw [hψs0]
        _ = 0 := ψ_s.symm_apply_apply 0
    have hinf : Ψ' (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := rfl
    have hinv_inf : h_inv (OnePoint.infty : OnePoint ℂ) = 0 := by
      rw [← hh0, hleft (mem_ball_self zero_lt_one)]
    simp [m, hs0, hh0, hinf, hinv_inf, hψt0]
  have hm_eq_comp : ∀ y ∈ ball (0 : ℂ) 1 \ {0},
      m y = A_t (Function.invFunOn A_s (ρ_s '' (U₀_fin : Set ℂ)) y) := by
    intro y hy
    have hy_mem : y ∈ A_s '' (ρ_s '' (U₀_fin : Set ℂ)) := hAs_img.symm ▸ hy
    rcases hy_mem with ⟨w, hw, rfl⟩
    rw [hAs_inj.leftInvOn_invFunOn hw]
    rcases hw with ⟨z, hz, rfl⟩
    have h1 : ψ_s.symm (A_s (ρ_s z)) = h_inv (z : OnePoint ℂ) := by
      simp [A_s]
    have h2 : h (h_inv (z : OnePoint ℂ)) = (z : OnePoint ℂ) := hright hz
    have h3 : Ψ' (z : OnePoint ℂ) = ((ρ_t.symm (ρ_s z) : ℂ) : OnePoint ℂ) := rfl
    simp [m, A_t, h1, h2, h3]
  have hm_diff_punc : DifferentiableOn ℂ m (ball (0 : ℂ) 1 \ {0}) := by
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn A_s (ρ_s '' (U₀_fin : Set ℂ)))
        (ball (0 : ℂ) 1 \ {0}) := by
      rw [← hAs_img]
      exact DifferentiableOn.invFunOn hAs_diff hΩ_open hAs_inj
    have hinv_maps : MapsTo (Function.invFunOn A_s (ρ_s '' (U₀_fin : Set ℂ)))
        (ball (0 : ℂ) 1 \ {0}) (ρ_t '' (U₀_fin : Set ℂ)) := by
      rw [← hΩ_eq, ← hAs_img]
      exact (surjOn_image A_s _).mapsTo_invFunOn
    exact ((hAt_diff.comp hinv_diff hinv_maps).congr fun y hy ↦ hm_eq_comp y hy)
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro y hy
    have hw_ball : ψ_s.symm y ∈ ball (0 : ℂ) 1 := by
      have hnorm : ‖ψ_s.symm y‖ = ‖y‖ := by rw [← hψs_norm (ψ_s.symm y), ψ_s.apply_symm_apply]
      simpa [mem_ball_zero_iff, hnorm] using hy
    have hball : h_inv (Ψ' (h (ψ_s.symm y))) ∈ ball (0 : ℂ) 1 :=
      hmaps (hΨ'_U₀ _ (hh_bij.mapsTo hw_ball))
    simpa [m, mem_ball_zero_iff, hψt_norm] using hball
  have hm_cont : ContinuousOn m (ball (0 : ℂ) 1) := by
    have h1 : ContinuousOn (fun y ↦ Ψ' (h (ψ_s.symm y))) (ball (0 : ℂ) 1) := by
      refine Ψ'.continuous.comp_continuousOn (hh_md.continuousOn.comp
        ψ_s.symm.continuous.continuousOn fun y hy ↦ ?_)
      have hnorm : ‖ψ_s.symm y‖ = ‖y‖ := by rw [← hψs_norm (ψ_s.symm y), ψ_s.apply_symm_apply]
      simpa [mem_ball_zero_iff, hnorm] using hy
    have h2 : MapsTo (fun y ↦ Ψ' (h (ψ_s.symm y))) (ball (0 : ℂ) 1) U₀ := by
      intro y hy
      have hw_ball : ψ_s.symm y ∈ ball (0 : ℂ) 1 := by
        have hnorm : ‖ψ_s.symm y‖ = ‖y‖ := by rw [← hψs_norm (ψ_s.symm y), ψ_s.apply_symm_apply]
        simpa [mem_ball_zero_iff, hnorm] using hy
      exact hΨ'_U₀ _ (hh_bij.mapsTo hw_ball)
    exact ψ_t.continuous.comp_continuousOn (hh_inv_md.continuousOn.comp h1 h2)
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) := by
    have hbdd : BddAbove (norm ∘ m '' (ball (0 : ℂ) 1 \ {0})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact le_of_lt (mem_ball_zero_iff.mp (hm_maps hy.1))
    have hup := Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds (0 : ℂ) zero_lt_one) hm_diff_punc hbdd
    have hlim : limUnder (𝓝[≠] (0 : ℂ)) m = m 0 := by
      have hc0 : ContinuousAt m 0 :=
        hm_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    rwa [hlim, Function.update_eq_self] at hup
  have hm_inj : InjOn m (ball (0 : ℂ) 1) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hw₁ : ψ_s.symm y₁ ∈ ball (0 : ℂ) 1 := by
      have hnorm : ‖ψ_s.symm y₁‖ = ‖y₁‖ := by rw [← hψs_norm (ψ_s.symm y₁), ψ_s.apply_symm_apply]
      simpa [mem_ball_zero_iff, hnorm] using hy₁
    have hw₂ : ψ_s.symm y₂ ∈ ball (0 : ℂ) 1 := by
      have hnorm : ‖ψ_s.symm y₂‖ = ‖y₂‖ := by rw [← hψs_norm (ψ_s.symm y₂), ψ_s.apply_symm_apply]
      simpa [mem_ball_zero_iff, hnorm] using hy₂
    have h1 : h_inv (Ψ' (h (ψ_s.symm y₁))) = h_inv (Ψ' (h (ψ_s.symm y₂))) := ψ_t.injective hEq
    have h2 : Ψ' (h (ψ_s.symm y₁)) = Ψ' (h (ψ_s.symm y₂)) := by
      rw [← hright (hΨ'_U₀ _ (hh_bij.mapsTo hw₁)), ← hright (hΨ'_U₀ _ (hh_bij.mapsTo hw₂)), h1]
    exact ψ_s.symm.injective (hh_bij.injOn hw₁ hw₂ (Ψ'.injective h2))
  have hm_img : m '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    refine Subset.antisymm (mapsTo_iff_image_subset.mp hm_maps) fun z hz ↦ ?_
    have hz_t : ψ_t.symm z ∈ ball (0 : ℂ) 1 := by
      have hnorm : ‖ψ_t.symm z‖ = ‖z‖ := by rw [← hψt_norm (ψ_t.symm z), ψ_t.apply_symm_apply]
      simpa [mem_ball_zero_iff, hnorm] using hz
    have hpre_U₀ : Ψ'.symm (h (ψ_t.symm z)) ∈ U₀ := by
      have hmem : Φ_t (h (ψ_t.symm z)) ∈ Φ_s '' U₀ :=
        himg_eq.symm ▸ ⟨h (ψ_t.symm z), hh_bij.mapsTo hz_t, rfl⟩
      rcases hmem with ⟨u, hu, hueq⟩
      change Φ_s.symm (Φ_t (h (ψ_t.symm z))) ∈ U₀
      rw [← hueq, Φ_s.symm_apply_apply]; exact hu
    let y : ℂ := ψ_s (h_inv (Ψ'.symm (h (ψ_t.symm z))))
    have hy_ball : y ∈ ball (0 : ℂ) 1 := by
      simpa [y, mem_ball_zero_iff, hψs_norm] using hmaps hpre_U₀
    refine ⟨y, hy_ball, ?_⟩
    simp only [m, y, ψ_s.symm_apply_apply, hright hpre_U₀, Ψ'.apply_symm_apply, hleft hz_t,
      ψ_t.apply_symm_apply]
  obtain ⟨u, hu⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    isOpen_ball differentiableOn_id hm_diff (injOn_id _) hm_inj (image_id _) hm_img
    (mem_ball_self zero_lt_one) rfl hm0
  refine ⟨u, fun w hw ↦ ?_⟩
  have hψw : ψ_s w ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, hψs_norm] using hw
  have heq : ψ_t (h_inv (Ψ' (h w))) = (u : ℂ) * ψ_s w := by
    have h1 := hu hψw
    dsimp only [m, id] at h1
    rwa [ψ_s.symm_apply_apply] at h1
  rw [← heq, ψ_t.symm_apply_apply, hright (hΨ'_U₀ _ (hh_bij.mapsTo hw))]
  rfl

/-! ### Section 5: Grand-orbit Beltrami family from a disk deformation family -/

/-- **Grand-orbit Beltrami family**: given a non-Möbius globally holomorphic map `f` with a
wandering open set `U₀ ∋ ∞` whose forward images `f^[n] '' U₀` are pairwise disjoint with `f`
bijective from `f^[k] '' U₀` onto `f^[k + 1] '' U₀`, a biholomorphism `h : ball 0 1 → U₀` with
`h 0 = OnePoint.infty`, and a `C¹` disk-deformation family `(ψ, ν, dν)`, there exist a compact set
`K ⊆ closedBall 0 R` disjoint from `h '' ball 0 (1 / 2)` and a `C¹` family `(μ, dμ)` of
`f`-invariant Beltrami coefficients matching `ψ t ∘ h⁻¹` on `U₀ \ {∞}`. -/
theorem exists_grandOrbit_beltrami_family {M : ℕ} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) {U₀ : Set (OnePoint ℂ)} (hU₀ : IsOpen U₀)
    (hdisj : Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' U₀) (f^[n] '' U₀))
    (hbij : ∀ k : ℕ, Set.BijOn f (f^[k] '' U₀) (f^[k + 1] '' U₀))
    {h : ℂ → OnePoint ℂ} (hh0 : h 0 = (OnePoint.infty : OnePoint ℂ))
    (hh_bij : Set.BijOn h (ball (0 : ℂ) 1) U₀)
    (hh_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (ball (0 : ℂ) 1))
    {ε₀ C₁ : ℝ} (hε₀ : 0 < ε₀) (hC₁ : 0 < C₁)
    {ψ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ)} {ν : (Fin M → ℝ) → ℂ → ℂ}
    {dν : (Fin M → ℝ) → ℂ → ((Fin M → ℝ) →L[ℝ] ℂ)}
    (hψ0 : ψ 0 = Homeomorph.refl ℂ)
    (hψ_props : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀,
      ContDiff ℝ 1 (ψ t : ℂ → ℂ) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        planarWirtingerDerivBar (ψ t) z = ν t z * planarWirtingerDeriv (ψ t) z) ∧
      Measurable (ν t) ∧
      (∀ z : ℂ, (z ∉ ball (0 : ℂ) 1 ∨ z ∈ ball (0 : ℂ) (1 / 2)) → ν t z = 0) ∧
      (∀ z : ℂ, ‖ν t z‖ ≤ 1 / 2) ∧
      (∀ v : Fin M → ℝ, Measurable (fun z ↦ dν t z v)) ∧
      (∀ z : ℂ, (z ∉ ball (0 : ℂ) 1 ∨ z ∈ ball (0 : ℂ) (1 / 2)) → dν t z = 0) ∧
      (∀ z : ℂ, ‖dν t z‖ ≤ C₁))
    (hψ_diff : ∀ s ∈ ball (0 : Fin M → ℝ) ε₀, ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ z : ℂ,
      ‖ν s z - ν t z - dν t z (s - t)‖ ≤ C₁ * ‖s - t‖ ^ 2 ∧
      ‖dν s z - dν t z‖ ≤ C₁ * ‖s - t‖) :
    ∃ (K : Set ℂ) (R : ℝ) (μ : (Fin M → ℝ) → ℂ → ℂ)
      (dμ : (Fin M → ℝ) → ℂ → ((Fin M → ℝ) →L[ℝ] ℂ)),
      IsClosed K ∧ K ⊆ closedBall (0 : ℂ) R ∧
      Disjoint (OnePoint.some ⁻¹'
        (h '' ball (0 : ℂ) (1 / 2) ∪ f '' (h '' ball (0 : ℂ) (1 / 2)))) K ∧
      μ 0 = 0 ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, AEStronglyMeasurable (μ t) volume) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, Function.support (μ t) ⊆ K) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ᵐ z : ℂ ∂volume, ‖μ t z‖ ≤ 1 / 2) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ v : Fin M → ℝ,
        AEStronglyMeasurable (fun z ↦ dμ t z v) volume) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ v : Fin M → ℝ,
        Function.support (fun z ↦ dμ t z v) ⊆ K) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ᵐ z : ℂ ∂volume, ‖dμ t z‖ ≤ C₁) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
        ∀ᵐ z : ℂ ∂volume, ‖dμ s z - dμ t z‖ ≤ C₁ * ‖s - t‖) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
        ∀ᵐ z : ℂ ∂volume, ‖μ s z - μ t z - dμ t z (s - t)‖ ≤ C₁ * ‖s - t‖ ^ 2) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ (W : Opens ℂ) (F : ℂ → ℂ),
        (∀ z ∈ (W : Set ℂ), f (z : OnePoint ℂ) = (F z : OnePoint ℂ)) →
        ∀ᵐ z : ℂ ∂volume.restrict (W : Set ℂ),
          μ t z * deriv F z = μ t (F z) * conj (deriv F z)) ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀,
        ∀ᵐ z : ℂ ∂volume.restrict (OnePoint.some ⁻¹' U₀),
          planarWirtingerDerivBar
            (fun u ↦ ψ t (Function.invFunOn h (ball 0 1) (u : OnePoint ℂ))) z =
          μ t z * planarWirtingerDeriv
            (fun u ↦ ψ t (Function.invFunOn h (ball 0 1) (u : OnePoint ℂ))) z) := by
  classical
  have hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ hf.mdifferentiableAt (by simp)
  have hf_md_iter : ∀ n : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[n]) := fun n ↦ by
    induction n with
    | zero => exact mdifferentiable_id
    | succ n ih => rw [Function.iterate_succ']; exact hf_md.comp ih
  -- Iterate bijectivity `f^[m] : U₀ ↔ f^[m] '' U₀`.
  have hbij_iter : ∀ m : ℕ, Set.BijOn (f^[m]) U₀ (f^[m] '' U₀) := by
    intro m
    induction m with
    | zero => simpa using bijOn_id U₀
    | succ m ih =>
      have hcomp := (hbij m).comp ih
      have hfun : f ∘ f^[m] = f^[m + 1] := (Function.iterate_succ' f m).symm
      rwa [hfun] at hcomp
  -- Openness of each `f^[m] '' U₀`.
  have hopen_iter : ∀ m : ℕ, IsOpen (f^[m] '' U₀) := by
    intro m
    have hcomp_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f^[m] ∘ h) (ball (0 : ℂ) 1) :=
      ((hf_md_iter m).mdifferentiableOn (s := univ)).comp hh_md (mapsTo_univ _ _)
    have hcomp_inj : InjOn (f^[m] ∘ h) (ball (0 : ℂ) 1) :=
      (hbij_iter m).injOn.comp hh_bij.injOn hh_bij.mapsTo
    have heq : (f^[m] ∘ h) '' ball (0 : ℂ) 1 = f^[m] '' U₀ := by
      rw [Set.image_comp, hh_bij.image_eq]
    rw [← heq]
    exact isOpen_image_of_mdifferentiableOn_injOn_ball hcomp_md hcomp_inj isOpen_ball subset_rfl
  -- Inverse `h_inv : U₀ → ball 0 1` and `φ_m : f^[m] '' U₀ → ball 0 1`.
  let h_inv : OnePoint ℂ → ℂ := Function.invFunOn h (ball (0 : ℂ) 1)
  have hh_inv_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h_inv U₀ :=
    mdifferentiableOn_invFunOn_ball hh_bij hh_md
  let ψ_m : ℕ → OnePoint ℂ → ℂ := fun m ↦ Function.invFunOn (f^[m] ∘ h) (ball (0 : ℂ) 1)
  have hψm_bij : ∀ m, Set.BijOn (f^[m] ∘ h) (ball (0 : ℂ) 1) (f^[m] '' U₀) := fun m ↦
    (hbij_iter m).comp hh_bij
  have hψm_md : ∀ m, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ_m m) (f^[m] '' U₀) := fun m ↦
    mdifferentiableOn_invFunOn_ball (hψm_bij m)
      (((hf_md_iter m).mdifferentiableOn (s := univ)).comp hh_md (mapsTo_univ _ _))
  -- Open sets `A n m := {z : ℂ | f^[n] z ∈ f^[m] '' U₀}` and global grand orbit `Ω`.
  let A : ℕ → ℕ → Set ℂ := fun n m ↦ {z : ℂ | f^[n] (z : OnePoint ℂ) ∈ f^[m] '' U₀}
  have hA_open : ∀ n m, IsOpen (A n m) := fun n m ↦
    (hopen_iter m).preimage ((hf_md_iter n).continuous.comp OnePoint.continuous_coe)
  let Ω : Set ℂ := ⋃ n : ℕ, ⋃ m : ℕ, A n m
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun n ↦ isOpen_iUnion fun m ↦ hA_open n m
  -- Consistency on overlaps `A n₁ m₁ ∩ A n₂ m₂`.
  have hoverlap : ∀ n₁ m₁ n₂ m₂ (z : ℂ), z ∈ A n₁ m₁ → z ∈ A n₂ m₂ →
      ψ_m m₁ (f^[n₁] (z : OnePoint ℂ)) = ψ_m m₂ (f^[n₂] (z : OnePoint ℂ)) := by
    suffices hle : ∀ n₁ m₁ n₂ m₂ (z : ℂ), n₁ ≤ n₂ → z ∈ A n₁ m₁ → z ∈ A n₂ m₂ →
        ψ_m m₁ (f^[n₁] (z : OnePoint ℂ)) = ψ_m m₂ (f^[n₂] (z : OnePoint ℂ)) by
      intro n₁ m₁ n₂ m₂ z h1 h2
      rcases le_total n₁ n₂ with h | h
      · exact hle n₁ m₁ n₂ m₂ z h h1 h2
      · exact (hle n₂ m₂ n₁ m₁ z h h2 h1).symm
    intro n₁ m₁ n₂ m₂ z hn h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hfk : f^[n₁ + k] (z : OnePoint ℂ) = f^[k] (f^[n₁] (z : OnePoint ℂ)) := by
      rw [add_comm, Function.iterate_add_apply]
    have hmem_add : f^[n₁ + k] (z : OnePoint ℂ) ∈ f^[m₁ + k] '' U₀ := by
      rcases h1 with ⟨u, hu, hu_eq⟩
      refine ⟨u, hu, ?_⟩
      rw [hfk, ← hu_eq, add_comm m₁ k, Function.iterate_add_apply]
    have hm_eq : m₂ = m₁ + k := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) h2 hmem_add
    subst hm_eq
    set w₁ : ℂ := ψ_m m₁ (f^[n₁] (z : OnePoint ℂ))
    have hw₁_ball : w₁ ∈ ball (0 : ℂ) 1 := (hψm_bij m₁).surjOn.mapsTo_invFunOn h1
    have hw₁_eq : f^[m₁] (h w₁) = f^[n₁] (z : OnePoint ℂ) :=
      (hψm_bij m₁).surjOn.rightInvOn_invFunOn h1
    have hEq : (f^[m₁ + k] ∘ h) w₁ = f^[n₁ + k] (z : OnePoint ℂ) := by
      change f^[m₁ + k] (h w₁) = _
      rw [add_comm m₁ k, Function.iterate_add_apply, hw₁_eq, ← hfk]
    rw [← hEq]
    exact ((hψm_bij (m₁ + k)).injOn.leftInvOn_invFunOn hw₁_ball).symm
  -- Define single global holomorphic map `Φ_grand : ℂ → ℂ` on `Ω`.
  let Φ_grand : ℂ → ℂ := fun z ↦
    if hz : z ∈ Ω then
      let n := (Set.mem_iUnion.mp hz).choose
      let m := (Set.mem_iUnion.mp (Set.mem_iUnion.mp hz).choose_spec).choose
      ψ_m m (f^[n] (z : OnePoint ℂ))
    else 0
  have hΦ_eq_on : ∀ n m (z : ℂ), z ∈ A n m → Φ_grand z = ψ_m m (f^[n] (z : OnePoint ℂ)) := by
    intro n m z hz
    have hzΩ : z ∈ Ω := Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, hz⟩⟩
    simp only [Φ_grand, hzΩ, ↓reduceDIte]
    exact hoverlap _ _ n m z (Set.mem_iUnion.mp (Set.mem_iUnion.mp hzΩ).choose_spec).choose_spec hz
  have hΦ_maps : ∀ z ∈ Ω, Φ_grand z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨m, hm⟩
    rw [hΦ_eq_on n m z hm]
    exact (hψm_bij m).surjOn.mapsTo_invFunOn hm
  have hΦ_U₀ : ∀ z ∈ OnePoint.some ⁻¹' U₀, Φ_grand z = h_inv (z : OnePoint ℂ) := by
    intro z hz
    have hzA : z ∈ A 0 0 := by simpa [A] using hz
    rw [hΦ_eq_on 0 0 z hzA]; rfl
  have hΦ_diff : DifferentiableOn ℂ Φ_grand Ω := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨m, hm⟩
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z :=
      OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
    have hmd_loc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ ψ_m m (f^[n] (u : OnePoint ℂ))) z :=
      ((hψm_md m _ hm).mdifferentiableAt ((hopen_iter m).mem_nhds hm)).comp z
        (((hf_md_iter n) (z : OnePoint ℂ)).comp z hcoe_md)
    have hev : Φ_grand =ᶠ[𝓝 z] fun u : ℂ ↦ ψ_m m (f^[n] (u : OnePoint ℂ)) := by
      filter_upwards [(hA_open n m).mem_nhds hm] with u hu
      exact hΦ_eq_on n m u hu
    exact ((mdifferentiableAt_iff_differentiableAt.mp hmd_loc).congr_of_eventuallyEq
      hev).differentiableWithinAt
  -- Exact `f`-invariance of `Ω` and `Φ_grand`.
  have hΩ_inv : ∀ (z w : ℂ), f (z : OnePoint ℂ) = (w : OnePoint ℂ) → (z ∈ Ω ↔ w ∈ Ω) := by
    intro z w hfw
    constructor
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨m, hm⟩
      cases n with
      | zero =>
        refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨m + 1, ?_⟩⟩
        change (w : OnePoint ℂ) ∈ f^[m + 1] '' U₀
        rw [← hfw]
        exact (hbij m).mapsTo (by simpa [A] using hm)
      | succ n =>
        refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
        change f^[n] (w : OnePoint ℂ) ∈ f^[m] '' U₀
        rw [← hfw, ← Function.iterate_succ_apply f n]
        exact hm
    · intro hw
      rcases Set.mem_iUnion.mp hw with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨m, hm⟩
      refine Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
      change f^[n + 1] (z : OnePoint ℂ) ∈ f^[m] '' U₀
      rw [Function.iterate_succ_apply, hfw]; exact hm
  have hΦ_inv : ∀ (z w : ℂ), z ∈ Ω → f (z : OnePoint ℂ) = (w : OnePoint ℂ) →
      Φ_grand w = Φ_grand z := by
    intro z w hz hfw
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨m, hm⟩
    have hw : w ∈ Ω := (hΩ_inv z w hfw).mp hz
    rcases Set.mem_iUnion.mp hw with ⟨n', hn'⟩
    rcases Set.mem_iUnion.mp hn' with ⟨m', hm'⟩
    have hz' : z ∈ A (n' + 1) m' := by
      change f^[n' + 1] (z : OnePoint ℂ) ∈ f^[m'] '' U₀
      rw [Function.iterate_succ_apply, hfw]; exact hm'
    rw [hΦ_eq_on n' m' w hm', hΦ_eq_on (n' + 1) m' z hz']
    rw [Function.iterate_succ_apply, hfw]
  -- Countability of critical set `{z ∈ Ω | deriv Φ_grand z = 0}`.
  have hcrit_null : volume {z : ℂ | z ∈ Ω ∧ deriv Φ_grand z = 0} = 0 := by
    have hsub : {z : ℂ | z ∈ Ω ∧ deriv Φ_grand z = 0} ⊆
        ⋃ n : ℕ, OnePoint.some ⁻¹'
          {x : OnePoint ℂ | 1 < TauCeti.RiemannSurface.localMultiplicity (f^[n]) x} := by
      intro z ⟨hzΩ, hd0⟩
      rcases Set.mem_iUnion.mp hzΩ with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨m, hm⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      by_contra hnot
      have hle : TauCeti.RiemannSurface.localMultiplicity (f^[n]) (z : OnePoint ℂ) ≤ 1 :=
        not_lt.mp hnot
      have hpos : 0 < TauCeti.RiemannSurface.localMultiplicity (f^[n]) (z : OnePoint ℂ) := by
        have hfn_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[n]) := hf_md_iter n
        have hnc : ¬ EventuallyConst (f^[n]) (𝓝 (z : OnePoint ℂ)) :=
          (hf.iterate n).not_eventuallyConst (by simp [iterateDom_def])
        have hfn_nc : ∃ x y, f^[n] x ≠ f^[n] y := by
          by_contra h; push Not at h
          exact hnc (eventuallyConst_iff_exists_eventuallyEq.mpr
            ⟨f^[n] (z : OnePoint ℂ), Eventually.of_forall fun u ↦ h u (z : OnePoint ℂ)⟩)
        have _ : ConnectedSpace (OnePoint ℂ) := by
          have h1 := OnePoint.denseRange_coe (X := ℂ)
          have hpre : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
            rw [← h1.closure_range, ← Set.image_univ]
            exact (isPreconnected_univ.image OnePoint.some
              OnePoint.continuous_coe.continuousOn).closure
          exact connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, hpre⟩
        let Fn := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hfn_md hfn_nc
        have hFn_coe : (Fn : OnePoint ℂ → OnePoint ℂ) = f^[n] :=
          TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable hfn_md hfn_nc
        simpa [hFn_coe] using TauCeti.RiemannSurface.localMultiplicity_pos Fn (z : OnePoint ℂ)
      have heq1 : TauCeti.RiemannSurface.localMultiplicity (f^[n]) (z : OnePoint ℂ) = 1 := by omega
      obtain ⟨U_inj, hU_nhds, hU_inj⟩ :=
        (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
          (Eventually.of_forall fun x ↦ (hf_md_iter n) x)).mp heq1
      -- On a small neighborhood of `z` inside `A n m`, `Φ_grand` is injective and holomorphic,
      -- so `deriv Φ_grand z ≠ 0`!
      have hV_nhds : (A n m ∩ OnePoint.some ⁻¹' U_inj) ∈ 𝓝 z :=
        inter_mem ((hA_open n m).mem_nhds hm)
          (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU_nhds)
      have hΦ_inj_loc : InjOn Φ_grand (A n m ∩ OnePoint.some ⁻¹' U_inj) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        rw [hΦ_eq_on n m u₁ hu₁.1, hΦ_eq_on n m u₂ hu₂.1] at hEq
        have hEq' : Function.invFunOn (f^[m] ∘ h) (ball (0 : ℂ) 1) (f^[n] (u₁ : OnePoint ℂ)) =
            Function.invFunOn (f^[m] ∘ h) (ball (0 : ℂ) 1) (f^[n] (u₂ : OnePoint ℂ)) := hEq
        have h1 : f^[n] (u₁ : OnePoint ℂ) = f^[n] (u₂ : OnePoint ℂ) := by
          rw [← (hψm_bij m).surjOn.rightInvOn_invFunOn hu₁.1,
            ← (hψm_bij m).surjOn.rightInvOn_invFunOn hu₂.1, hEq']
        exact OnePoint.coe_injective (hU_inj hu₁.2 hu₂.2 h1)
      have hΦ_an : AnalyticAt ℂ Φ_grand z := hΦ_diff.analyticAt (hΩ_open.mem_nhds hzΩ)
      exact ((TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hΦ_an).mp
        ⟨A n m ∩ OnePoint.some ⁻¹' U_inj, hV_nhds, hΦ_inj_loc⟩) hd0
    have hcount : (⋃ n : ℕ, OnePoint.some ⁻¹'
        {x : OnePoint ℂ | 1 < TauCeti.RiemannSurface.localMultiplicity (f^[n]) x}).Countable := by
      refine Set.countable_iUnion fun n ↦ ?_
      have hfn_fin :
          {x : OnePoint ℂ | 1 < TauCeti.RiemannSurface.localMultiplicity (f^[n]) x}.Finite := by
        have hfn_K : IsClassK ∅ (f^[n]) := by
          have := hf.iterate n
          simpa [iterateDom_def] using this
        exact finite_ramificationPts_of_isClassK_empty hfn_K
      exact (hfn_fin.preimage OnePoint.coe_injective.injOn).countable
    exact measure_mono_null hsub (hcount.measure_zero volume)
  -- Define unimodular phase `u z` and Beltrami family `(μ, dμ)`.
  let u : ℂ → ℂ := fun z ↦
    if z ∈ Ω ∧ deriv Φ_grand z ≠ 0 then conj (deriv Φ_grand z) / deriv Φ_grand z else 0
  have hu_norm : ∀ z : ℂ, ‖u z‖ ≤ 1 := fun z ↦ by
    dsimp only [u]
    split_ifs with h
    · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h.2)]
    · simp
  have hu_meas : Measurable u := by
    have hd_meas : Measurable (deriv Φ_grand) := measurable_deriv Φ_grand
    have hS_meas : MeasurableSet {z : ℂ | z ∈ Ω ∧ deriv Φ_grand z ≠ 0} :=
      hΩ_open.measurableSet.inter (measurableSet_eq_fun hd_meas measurable_const).compl
    exact Measurable.ite hS_meas ((Complex.continuous_conj.measurable.comp hd_meas).div hd_meas)
      measurable_const
  have hΦ_meas : Measurable Φ_grand := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hopen_inter : IsOpen (Ω ∩ Φ_grand ⁻¹' U) :=
      hΦ_diff.continuousOn.isOpen_inter_preimage hΩ_open hU
    by_cases h0U : (0 : ℂ) ∈ U
    · have heq : Φ_grand ⁻¹' U = (Ω ∩ Φ_grand ⁻¹' U) ∪ Ωᶜ := by
        ext z; by_cases hz : z ∈ Ω
        · simp [hz]
        · simp [Φ_grand, hz, h0U]
      rw [heq]
      exact hopen_inter.measurableSet.union hΩ_open.measurableSet.compl
    · have heq : Φ_grand ⁻¹' U = Ω ∩ Φ_grand ⁻¹' U := by
        ext z; by_cases hz : z ∈ Ω
        · simp [hz]
        · simp [Φ_grand, hz, h0U]
      rw [heq]
      exact hopen_inter.measurableSet
  let μ : (Fin M → ℝ) → ℂ → ℂ := fun t z ↦ u z * ν t (Φ_grand z)
  let dμ : (Fin M → ℝ) → ℂ → ((Fin M → ℝ) →L[ℝ] ℂ) :=
    fun t z ↦ (ContinuousLinearMap.mulLeftRight ℝ ℂ (u z) 1).comp (dν t (Φ_grand z))
  -- Compact support set `K := (OnePoint.some ⁻¹' (W₀ ∪ f '' W₀))ᶜ`.
  let W₀ : Set (OnePoint ℂ) := h '' ball (0 : ℂ) (1 / 2)
  have hW₀_open : IsOpen W₀ :=
    isOpen_image_of_mdifferentiableOn_injOn_ball hh_md hh_bij.injOn isOpen_ball
      (ball_subset_ball (by norm_num))
  have hW₁_open : IsOpen (f '' W₀) := by
    have hfh_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f ∘ h) (ball (0 : ℂ) 1) :=
      (hf_md.mdifferentiableOn (s := univ)).comp hh_md (mapsTo_univ _ _)
    have hfh_inj : InjOn (f ∘ h) (ball (0 : ℂ) 1) :=
      (hbij 0).injOn.comp hh_bij.injOn (by simpa using hh_bij.mapsTo)
    have heq : (f ∘ h) '' ball (0 : ℂ) (1 / 2) = f '' W₀ := Set.image_comp f h _
    rw [← heq]
    exact isOpen_image_of_mdifferentiableOn_injOn_ball hfh_md hfh_inj isOpen_ball
      (ball_subset_ball (by norm_num))
  have hinf_W₀ : (OnePoint.infty : OnePoint ℂ) ∈ W₀ := ⟨0, mem_ball_self (by norm_num), hh0⟩
  let K : Set ℂ := (OnePoint.some ⁻¹' (W₀ ∪ f '' W₀))ᶜ
  have hK_cl : IsClosed K :=
    ((hW₀_open.union hW₁_open).preimage OnePoint.continuous_coe).isClosed_compl
  have hK_cpt : IsCompact K := by
    have hnhds : W₀ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) := hW₀_open.mem_nhds hinf_W₀
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup] at hnhds
    obtain ⟨C, ⟨hC_cl, hC_cpt⟩, hC_sub⟩ :=
      Filter.hasBasis_coclosedCompact.mem_iff.mp (Filter.mem_map.mp hnhds.1)
    have hKC : K ⊆ C := by
      intro z hz
      by_contra hzC
      exact hz (Or.inl (hC_sub hzC))
    exact hC_cpt.of_isClosed_subset hK_cl hKC
  obtain ⟨R, hR_sub⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  -- `ν 0 = 0` everywhere since `ψ 0 = id`.
  have hν0 : ∀ w : ℂ, ν 0 w = 0 := fun w ↦ by
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · have h0 := (hψ_props 0 (mem_ball_self hε₀)).2.1 w hw
      rw [hψ0] at h0
      have hid_bar : planarWirtingerDerivBar (Homeomorph.refl ℂ) w = 0 := by
        rw [planarWirtingerDerivBar_eq_fderiv]; simp
      have hid_part : planarWirtingerDeriv (Homeomorph.refl ℂ) w = 1 := by
        rw [planarWirtingerDeriv_eq_fderiv]; simp; norm_num
      rw [hid_bar, hid_part, mul_one] at h0
      exact h0.symm
    · exact (hψ_props 0 (mem_ball_self hε₀)).2.2.2.1 w (Or.inl hw)
  have hΦ_half_of_notK : ∀ z : ℂ, z ∉ K → Φ_grand z ∈ ball (0 : ℂ) (1 / 2) := by
    intro z hz
    have hmem : (z : OnePoint ℂ) ∈ W₀ ∪ f '' W₀ := not_not.mp hz
    rcases hmem with ⟨w, hw_half, hhw⟩ | ⟨u, ⟨w, hw_half, rfl⟩, hfw⟩
    · have hzU : (z : OnePoint ℂ) ∈ U₀ :=
        hhw ▸ hh_bij.mapsTo (ball_subset_ball (by norm_num) hw_half)
      have hΦz : Φ_grand z = w := by
        rw [hΦ_U₀ z hzU, ← hhw]
        exact hh_bij.injOn.leftInvOn_invFunOn (ball_subset_ball (by norm_num) hw_half)
      rwa [hΦz]
    · have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hw_half
      have hzA : z ∈ A 0 1 := by
        change (z : OnePoint ℂ) ∈ f^[1] '' U₀
        rw [← hfw]
        exact ⟨h w, hh_bij.mapsTo hw1, rfl⟩
      have hΦz : Φ_grand z = w := by
        rw [hΦ_eq_on 0 1 z hzA]
        change ψ_m 1 (z : OnePoint ℂ) = w
        rw [← hfw]
        exact (hψm_bij 1).injOn.leftInvOn_invFunOn hw1
      rwa [hΦz]
  have hμ_supp : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, Function.support (μ t) ⊆ K := by
    intro t ht z hz
    by_contra hnotK
    have h0 : ν t (Φ_grand z) = 0 :=
      (hψ_props t ht).2.2.2.1 _ (Or.inr (hΦ_half_of_notK z hnotK))
    exact hz (by simp [μ, h0])
  have hdμ_supp : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ v : Fin M → ℝ,
      Function.support (fun z ↦ dμ t z v) ⊆ K := by
    intro t ht v z hz
    by_contra hnotK
    have h0 : dν t (Φ_grand z) = 0 :=
      (hψ_props t ht).2.2.2.2.2.2.1 _ (Or.inr (hΦ_half_of_notK z hnotK))
    exact hz (by simp [dμ, h0])
  have hdμ_apply : ∀ t z v, dμ t z v = u z * dν t (Φ_grand z) v := fun t z v ↦ by
    simp [dμ]
  refine ⟨K, R, μ, dμ, hK_cl, hR_sub, disjoint_compl_right, ?_, ?_, hμ_supp, ?_, ?_, hdμ_supp,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext z; simp [μ, hν0]
  · intro t ht
    exact (hu_meas.mul ((hψ_props t ht).2.2.1.comp hΦ_meas)).aestronglyMeasurable
  · intro t ht
    refine ae_of_all _ fun z ↦ ?_
    calc ‖μ t z‖ = ‖u z‖ * ‖ν t (Φ_grand z)‖ := norm_mul _ _
      _ ≤ 1 * (1 / 2) := mul_le_mul (hu_norm z) ((hψ_props t ht).2.2.2.2.1 _) (norm_nonneg _)
          zero_le_one
      _ = 1 / 2 := one_mul _
  · intro t ht v
    have heq : (fun z ↦ dμ t z v) = fun z ↦ u z * dν t (Φ_grand z) v := funext (hdμ_apply t · v)
    rw [heq]
    exact (hu_meas.mul (((hψ_props t ht).2.2.2.2.2.1 v).comp hΦ_meas)).aestronglyMeasurable
  · intro t ht
    refine ae_of_all _ fun z ↦ ContinuousLinearMap.opNorm_le_bound _ hC₁.le fun v ↦ ?_
    rw [hdμ_apply, norm_mul]
    calc ‖u z‖ * ‖dν t (Φ_grand z) v‖
        ≤ 1 * (C₁ * ‖v‖) := mul_le_mul (hu_norm z)
          (((dν t (Φ_grand z)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right ((hψ_props t ht).2.2.2.2.2.2.2 _) (norm_nonneg _)))
          (norm_nonneg _) zero_le_one
      _ = C₁ * ‖v‖ := one_mul _
  · intro t ht s hs
    refine ae_of_all _ fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖dμ s z v - dμ t z v‖ ≤ _
    rw [hdμ_apply, hdμ_apply, ← mul_sub, norm_mul]
    calc ‖u z‖ * ‖dν s (Φ_grand z) v - dν t (Φ_grand z) v‖
        ≤ 1 * (C₁ * ‖s - t‖ * ‖v‖) := mul_le_mul (hu_norm z)
          ((((dν s (Φ_grand z) - dν t (Φ_grand z)).le_opNorm v)).trans
            (mul_le_mul_of_nonneg_right (hψ_diff s hs t ht _).2 (norm_nonneg _)))
          (norm_nonneg _) zero_le_one
      _ = C₁ * ‖s - t‖ * ‖v‖ := one_mul _
  · intro t ht s hs
    refine ae_of_all _ fun z ↦ ?_
    rw [hdμ_apply]
    have hfac : μ s z - μ t z - u z * dν t (Φ_grand z) (s - t) =
        u z * (ν s (Φ_grand z) - ν t (Φ_grand z) - dν t (Φ_grand z) (s - t)) := by
      dsimp only [μ]; ring
    rw [hfac, norm_mul]
    calc ‖u z‖ * ‖ν s (Φ_grand z) - ν t (Φ_grand z) - dν t (Φ_grand z) (s - t)‖
        ≤ 1 * (C₁ * ‖s - t‖ ^ 2) := mul_le_mul (hu_norm z) (hψ_diff s hs t ht _).1
          (norm_nonneg _) zero_le_one
      _ = C₁ * ‖s - t‖ ^ 2 := one_mul _
  · -- `f`-invariance of `μ t` on every finite chart open set `W`.
    intro t ht W F hF_eq
    have hF_diff : DifferentiableOn ℂ F (W : Set ℂ) := by
      intro z hz
      have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : ℂ ↦ (F x : OnePoint ℂ)) z := by
        have hev : (fun x : ℂ ↦ (F x : OnePoint ℂ)) =ᶠ[𝓝 z] fun x ↦ f (x : OnePoint ℂ) := by
          filter_upwards [W.isOpen.mem_nhds hz] with x hx; exact (hF_eq x hx).symm
        have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z :=
          OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
        exact ((hf_md (z : OnePoint ℂ)).comp z hcoe_md).congr_of_eventuallyEq hev
      exact (mdifferentiableAt_iff_differentiableAt.mp
        (OnePoint.mdifferentiableAt_coe_comp_iff.mp hmd)).differentiableWithinAt
    have hnot_crit : ∀ᵐ z : ℂ ∂volume.restrict (W : Set ℂ), ¬ (z ∈ Ω ∧ deriv Φ_grand z = 0) :=
      ae_restrict_of_ae (by simpa [ae_iff] using hcrit_null)
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet, hnot_crit] with z hzW hnc
    by_cases hzΩ : z ∈ Ω
    · have hFzΩ : F z ∈ Ω := (hΩ_inv z (F z) (hF_eq z hzW)).mp hzΩ
      have hdΦ_ne : deriv Φ_grand z ≠ 0 := fun h0 ↦ hnc ⟨hzΩ, h0⟩
      have hcomp_eq : Φ_grand ∘ F =ᶠ[𝓝 z] Φ_grand := by
        filter_upwards [inter_mem (W.isOpen.mem_nhds hzW) (hΩ_open.mem_nhds hzΩ)] with x ⟨hxW, hxΩ⟩
        exact hΦ_inv x (F x) hxΩ (hF_eq x hxW)
      have hchain : deriv Φ_grand (F z) * deriv F z = deriv Φ_grand z := by
        have h1 : HasDerivAt Φ_grand (deriv Φ_grand (F z)) (F z) :=
          (hΦ_diff.differentiableAt (hΩ_open.mem_nhds hFzΩ)).hasDerivAt
        have h2 : HasDerivAt F (deriv F z) z :=
          (hF_diff.differentiableAt (W.isOpen.mem_nhds hzW)).hasDerivAt
        have h3 := (h1.comp z h2).congr_of_eventuallyEq hcomp_eq.symm
        exact h3.deriv.symm
      have hdF_ne : deriv F z ≠ 0 := fun h0 ↦ hdΦ_ne (by rw [← hchain, h0, mul_zero])
      have hdΦF_ne : deriv Φ_grand (F z) ≠ 0 := fun h0 ↦ hdΦ_ne (by rw [← hchain, h0, zero_mul])
      have hΦFz : Φ_grand (F z) = Φ_grand z := hΦ_inv z (F z) hzΩ (hF_eq z hzW)
      have hu_rel : u z * deriv F z = u (F z) * conj (deriv F z) := by
        simp only [u, hzΩ, hdΦ_ne, hFzΩ, hdΦF_ne, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [← hchain, map_mul]
        field_simp [hdΦF_ne, hdF_ne]
      dsimp only [μ]
      rw [hΦFz]
      linear_combination ν t (Φ_grand z) * hu_rel
    · have hFz_notΩ : F z ∉ Ω := fun h ↦ hzΩ ((hΩ_inv z (F z) (hF_eq z hzW)).mpr h)
      have hu1 : u z = 0 := by simp [u, hzΩ]
      have hu2 : u (F z) = 0 := by simp [u, hFz_notΩ]
      simp [μ, hu1, hu2]
  · -- Matching `ψ t ∘ h_inv` on `U₀ \ {∞}`.
    intro t ht
    let U₀_fin : Set ℂ := OnePoint.some ⁻¹' U₀
    have hU₀_fin_open : IsOpen U₀_fin := hU₀.preimage OnePoint.continuous_coe
    have hU₀_sub_Ω : U₀_fin ⊆ Ω := fun z hz ↦
      Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, by simpa [A, U₀_fin] using hz⟩⟩
    have hh_inv_diff : DifferentiableOn ℂ (fun x : ℂ ↦ h_inv (x : OnePoint ℂ)) U₀_fin := by
      intro z hz
      have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
      exact (mdifferentiableAt_iff_differentiableAt.mp
        (((hh_inv_md (z : OnePoint ℂ) hz).mdifferentiableAt (hU₀.mem_nhds hz)).comp z
          hcoe_md)).differentiableWithinAt
    have hnot_crit : ∀ᵐ z : ℂ ∂volume.restrict U₀_fin, ¬ (z ∈ Ω ∧ deriv Φ_grand z = 0) :=
      ae_restrict_of_ae (by simpa [ae_iff] using hcrit_null)
    filter_upwards [ae_restrict_mem hU₀_fin_open.measurableSet, hnot_crit] with z hzU hnc
    have hzΩ : z ∈ Ω := hU₀_sub_Ω hzU
    have hdΦ_ne : deriv Φ_grand z ≠ 0 := fun h0 ↦ hnc ⟨hzΩ, h0⟩
    have hev_h : (fun x : ℂ ↦ h_inv (x : OnePoint ℂ)) =ᶠ[𝓝 z] Φ_grand := by
      filter_upwards [hU₀_fin_open.mem_nhds hzU] with x hx
      exact (hΦ_U₀ x hx).symm
    have hd_eq : deriv (fun x : ℂ ↦ h_inv (x : OnePoint ℂ)) z = deriv Φ_grand z :=
      hev_h.deriv_eq
    have hfd_comp : fderiv ℝ (fun x : ℂ ↦ ψ t (h_inv (x : OnePoint ℂ))) z =
        (fderiv ℝ (ψ t : ℂ → ℂ) (h_inv (z : OnePoint ℂ))).comp
          (fderiv ℝ (fun x : ℂ ↦ h_inv (x : OnePoint ℂ)) z) :=
      (((hψ_props t ht).1.differentiable one_ne_zero _).hasFDerivAt.comp z
        ((hh_inv_diff.differentiableAt (hU₀_fin_open.mem_nhds hzU)).restrictScalars ℝ).hasFDerivAt)
        |>.fderiv
    have ⟨hw1, hwb1⟩ := wirtingerCLM_fderiv_of_differentiableAt
      (hh_inv_diff.differentiableAt (hU₀_fin_open.mem_nhds hzU))
    have hpart : planarWirtingerDeriv (fun x : ℂ ↦ ψ t (h_inv (x : OnePoint ℂ))) z =
        planarWirtingerDeriv (ψ t) (h_inv (z : OnePoint ℂ)) * deriv Φ_grand z := by
      rw [← wirtingerCLM_fderiv, hfd_comp, wirtingerCLM_comp, hw1, hwb1, wirtingerCLM_fderiv,
        map_zero, mul_zero, add_zero, hd_eq]
    have hbar : planarWirtingerDerivBar (fun x : ℂ ↦ ψ t (h_inv (x : OnePoint ℂ))) z =
        planarWirtingerDerivBar (ψ t) (h_inv (z : OnePoint ℂ)) * conj (deriv Φ_grand z) := by
      rw [← wirtingerBarCLM_fderiv, hfd_comp, wirtingerBarCLM_comp, hw1, hwb1,
        wirtingerBarCLM_fderiv, mul_zero, zero_add, hd_eq]
    have hbelt_ψ : planarWirtingerDerivBar (ψ t) (h_inv (z : OnePoint ℂ)) =
        ν t (h_inv (z : OnePoint ℂ)) * planarWirtingerDeriv (ψ t) (h_inv (z : OnePoint ℂ)) :=
      (hψ_props t ht).2.1 _ (hh_bij.surjOn.mapsTo_invFunOn hzU)
    rw [hbar, hpart, hbelt_ψ]
    have hu_val : u z = conj (deriv Φ_grand z) / deriv Φ_grand z := by
      simp [u, hzΩ, hdΦ_ne]
    dsimp only [μ]
    rw [hu_val, hΦ_U₀ z hzU]
    field_simp [hdΦ_ne]

/-! ### Section 6: Boundary rigidity along a commuting isotopy on `sphereJuliaSet` -/

/-- Any continuous path `Ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ)` on a connected set `I ∋ 0` with
`Ψ 0 = id` and commuting with a non-Möbius rational map `f` (`IsClassK ∅ f`) fixes every point of
`sphereJuliaSet ∅ f`. -/
theorem eqOn_sphereJuliaSet_of_commute_path {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (hnm : ¬ IsMobiusSphere f)
    {I : Set ℝ} (hI_conn : IsPreconnected I) (h0I : (0 : ℝ) ∈ I)
    {Ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ)} (hΨ0 : Ψ 0 = Homeomorph.refl (OnePoint ℂ))
    (hcont : ∀ z : OnePoint ℂ, ContinuousOn (fun τ ↦ Ψ τ z) I)
    (hcomm : ∀ τ ∈ I, ∀ z : OnePoint ℂ, Ψ τ (f z) = f (Ψ τ z)) :
    ∀ τ ∈ I, ∀ q ∈ sphereJuliaSet ∅ f, Ψ τ q = q := by
  have hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ hf.mdifferentiableAt (by simp)
  have hf_md_iter : ∀ n : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[n]) := fun n ↦ by
    induction n with
    | zero => exact mdifferentiable_id
    | succ n ih => rw [Function.iterate_succ']; exact hf_md.comp ih
  have hper_fin : ∀ p : ℕ, 0 < p → {z : OnePoint ℂ | Function.IsPeriodicPt f p z}.Finite := by
    intro p hp
    have hfp_K : IsClassK ∅ (f^[p]) := by
      have := hf.iterate p; simpa [iterateDom_def] using this
    have hfp_nm : ¬ IsMobiusSphere (f^[p]) := hf.not_isMobiusSphere_iterate hnm hp
    have hfp_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[p]) := hf_md_iter p
    have hfp_nc : ∃ x y, f^[p] x ≠ f^[p] y := by
      by_contra h; push Not at h
      exact hfp_K.not_eventuallyConst (z := (OnePoint.infty : OnePoint ℂ)) (by simp)
        (eventuallyConst_iff_exists_eventuallyEq.mpr
          ⟨f^[p] OnePoint.infty, Eventually.of_forall fun z ↦ h z OnePoint.infty⟩)
    have hdeg_ge : 2 ≤ TauCeti.RiemannSurface.degree (f^[p]) :=
      two_le_degree_of_isClassK_empty hfp_K hfp_nm
    have hid_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (id : OnePoint ℂ → OnePoint ℂ) := mdifferentiable_id
    have hid_nc : ∃ x y : OnePoint ℂ, id x ≠ id y :=
      ⟨((0 : ℂ) : OnePoint ℂ), OnePoint.infty, OnePoint.coe_ne_infty 0⟩
    have hdeg_id : TauCeti.RiemannSurface.degree (id : OnePoint ℂ → OnePoint ℂ) ≤
        TauCeti.RiemannSurface.degree (f^[p]) := by
      have h1 : TauCeti.RiemannSurface.degree (id : OnePoint ℂ → OnePoint ℂ) = 1 := by
        have _ : ConnectedSpace (OnePoint ℂ) := by
          have h1 := OnePoint.denseRange_coe (X := ℂ)
          have hpre : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
            rw [← h1.closure_range, ← Set.image_univ]
            exact (isPreconnected_univ.image OnePoint.some
              OnePoint.continuous_coe.continuousOn).closure
          exact connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, hpre⟩
        let hF := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hid_md hid_nc
        have hcoe : (hF : OnePoint ℂ → OnePoint ℂ) = id :=
          TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable hid_md hid_nc
        have hfin : (hF.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset =
            {((0 : ℂ) : OnePoint ℂ)} := by
          ext x; simp [hcoe]
        have hlm : TauCeti.RiemannSurface.localMultiplicity (hF : OnePoint ℂ → OnePoint ℂ)
            ((0 : ℂ) : OnePoint ℂ) = 1 :=
          (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
            (Eventually.of_forall fun _ ↦ hF.holomorphic _)).mpr
            ⟨univ, univ_mem, by rw [hcoe]; exact injOn_id univ⟩
        have hdeg1 := TauCeti.RiemannSurface.degree_eq_fiber_sum hF ((0 : ℂ) : OnePoint ℂ)
        rw [hfin, Finset.sum_singleton, hlm, hcoe] at hdeg1
        exact hdeg1
      omega
    by_contra hinf
    have hinf_set : {z : OnePoint ℂ | Function.IsPeriodicPt f p z}.Infinite := hinf
    have hinf' : ({z : OnePoint ℂ | Function.IsPeriodicPt f p z} \ {OnePoint.infty}).Infinite :=
      hinf_set.sdiff (finite_singleton OnePoint.infty)
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf'
      (2 * TauCeti.RiemannSurface.degree (f^[p]) + 1)
    have heq_id : f^[p] = id :=
      eq_of_eqOn_finset_of_degree_le hfp_md hfp_nc le_rfl hid_md hid_nc hdeg_id hS_card.ge
        fun x hx ↦ ⟨(hS_sub hx).1, by rw [show f^[p] x = x from (hS_sub hx).1]; exact (hS_sub hx).2⟩
    exact hfp_nm (heq_id ▸ isMobiusSphere_id)
  have hfix_per : ∀ z : OnePoint ℂ, (∃ p : ℕ, 0 < p ∧ Function.IsPeriodicPt f p z) →
      ∀ τ ∈ I, Ψ τ z = z := by
    rintro z ⟨p, hp, hz⟩ τ hτ
    have hcomm_p : ∀ σ ∈ I, Ψ σ (f^[p] z) = f^[p] (Ψ σ z) := by
      intro σ hσ
      have : ∀ k : ℕ, Ψ σ (f^[k] z) = f^[k] (Ψ σ z) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm σ hσ, ih]
      exact this p
    have hmaps : MapsTo (fun σ ↦ Ψ σ z) I {w : OnePoint ℂ | Function.IsPeriodicPt f p w} := by
      intro σ hσ
      change f^[p] (Ψ σ z) = Ψ σ z
      rw [← hcomm_p σ hσ, hz]
    have himg_conn : IsPreconnected ((fun σ ↦ Ψ σ z) '' I) := hI_conn.image _ (hcont z)
    have himg_fin : ((fun σ ↦ Ψ σ z) '' I).Finite :=
      (hper_fin p hp).subset (mapsTo_iff_image_subset.mp hmaps)
    have h1 : Ψ τ z ∈ (fun σ ↦ Ψ σ z) '' I := ⟨τ, hτ, rfl⟩
    have h2 : Ψ 0 z ∈ (fun σ ↦ Ψ σ z) '' I := ⟨0, h0I, rfl⟩
    have hEq : Ψ τ z = Ψ 0 z := by
      by_contra hne
      let U₁ : Set (OnePoint ℂ) := ({Ψ 0 z}ᶜ)
      let U₂ : Set (OnePoint ℂ) := (((fun σ ↦ Ψ σ z) '' I) \ {Ψ 0 z})ᶜ
      have hU₁ : IsOpen U₁ := isClosed_singleton.isOpen_compl
      have hU₂ : IsOpen U₂ := (himg_fin.sdiff).isClosed.isOpen_compl
      have hcov : (fun σ ↦ Ψ σ z) '' I ⊆ U₁ ∪ U₂ := fun x hx ↦ by
        by_cases hx0 : x = Ψ 0 z
        · exact Or.inr fun h ↦ h.2 hx0
        · exact Or.inl hx0
      have hne1 : (((fun σ ↦ Ψ σ z) '' I) ∩ U₁).Nonempty := ⟨Ψ τ z, h1, hne⟩
      have hne2 : (((fun σ ↦ Ψ σ z) '' I) ∩ U₂).Nonempty := ⟨Ψ 0 z, h2, fun h ↦ h.2 rfl⟩
      obtain ⟨x, hx, hx1, hx2⟩ := himg_conn U₁ U₂ hU₁ hU₂ hcov hne1 hne2
      exact hx2 ⟨hx, hx1⟩
    simpa [hΨ0] using hEq
  intro τ hτ
  have hcl : IsClosed {z : OnePoint ℂ | Ψ τ z = z} :=
    isClosed_eq (Ψ τ).continuous continuous_id
  have hsub : {z : OnePoint ℂ | ∃ p : ℕ, 0 < p ∧ z ∈ iterateDom ∅ f p ∧
      Function.IsPeriodicPt f p z ∧
      1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ))} ⊆
      {z : OnePoint ℂ | Ψ τ z = z} := by
    rintro z ⟨p, hp, _, hper, _⟩
    exact hfix_per z ⟨p, hp, hper⟩ τ hτ
  intro q hq
  rw [hf.sphereJuliaSet_eq_closure_repellingPeriodicPts hnm] at hq
  exact (hcl.closure_subset_iff.mpr hsub) hq

end BeltramiConjugacy

end PaperLib.Dynamics
