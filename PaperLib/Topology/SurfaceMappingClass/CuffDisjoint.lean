module

public import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
public import PaperLib.Topology.SurfaceMappingClass.KleinDisk

import PaperLib.Topology.SurfaceMappingClass.CuffAnnulus
import PaperLib.Topology.SurfaceMappingClass.PlanarAnnulus
import PaperLib.Topology.SurfaceMappingClass.PlanarBigon
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Disjoint-Cuff Straightening and Pointwise-Fixing Equivariant Isotopies

This module proves the two equivariant cuff-fixing theorems for a discrete subgroup
`Γ ≤ PSL(2, ℝ)` and a `Γ`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ`:

1. **`exists_equivariant_isotopy_fixing_geodesicLine_of_image_eq`**: if `f` already preserves
   a uniformly collar-separated hyperbolic axis `L₀ = Set.range (geodesicLine h₀)` setwise
   (`f '' L₀ = L₀`), and fixes a `Γ`-invariant set `M` at positive distance from `L₀`, then
   there is a `Γ`-equivariant ambient isotopy `Φ` fixing `M` pointwise such that
   `Φ.finalHomeomorph (f z) = z` for all `z ∈ L₀`.
2. **`exists_equivariant_isotopy_fixing_geodesicLine_of_disjoint`**: if `f` has uniformly bounded
   hyperbolic displacement (`∃ M₀, ∀ z, dist z (f z) ≤ M₀`), satisfies `Disjoint (f '' L₀) (γ • L₀)`
   for every `γ : Γ`, and fixes pointwise a closed `Γ`-invariant union `M` of hyperbolic geodesics
   disjoint from `L₀`, then there is a `Γ`-equivariant ambient isotopy `Φ` fixing `M` pointwise
   such that `Φ.finalHomeomorph (f z) = z` for all `z ∈ L₀`.

## Proof Overview

- Section 1 proves Theorem 1 via `geodesicCollarReparamIsotopy` and
  `stabilizedStripEquivariantIsotopy`, deriving strict monotonicity of the induced `τ₀`-periodic
  axis reparametrization directly from `0 < τ₀`.
- Section 2 proves `not_subset_collar_of_geodesicLine_ne` via the Klein-disk collar bound
  `y_K² ≤ (1 - x_K²) · tanh² R'`.
- Section 3 resolves the inner-curve case (`J = E '' sphere 0 1 ⊆ ball 0 1`) by proving
  connectedness, disjointness from `M`, and disjoint coset translates of the lifted annulus strip
  `B = annulusProj⁻¹(A)`, invoking `exists_ambientIsotopy_complex_innerJordan_to_sphere` and
  `liftAnnulusAmbientIsotopy` from `CuffAnnulus`, and extending equivariantly across `Γ` via
  `stabilizedStripEquivariantIsotopy`.
- Section 4 proves Theorem 2 by reducing the outer-curve case `J ⊆ (closedBall 0 1)ᶜ` to the
  inner-curve case applied to `f.symm` via conjugation `Ψ.symm.conj f`, then composing with
  Theorem 1.
-/

public section

open scoped UpperHalfPlane Real unitInterval MatrixGroups Pointwise OnePoint
open Set Function Filter Metric Topology UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation)

namespace TauCeti.UpperHalfPlane

/-! ### 1. Pointwise Fixing a Setwise-Preserved Geodesic Axis -/

section SetwisePreserved

private lemma strictMono_of_homeomorph_periodic (u : ℝ ≃ₜ ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hper : ∀ t : ℝ, u (t + τ₀) = u t + τ₀) : StrictMono u := by
  have hper_nat : ∀ (n : ℕ) (t : ℝ), u (t + n * τ₀) = u t + n * τ₀ := by
    intro n; induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih, add_assoc]
  intro a b hab
  by_contra hge
  have hlt : u b < u a := lt_of_le_of_ne (not_lt.mp hge) (u.injective.ne hab.ne')
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / τ₀)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos (sub_pos.mpr hab) hτ₀) hn
  have hbc : b < a + n * τ₀ := by
    have := (div_lt_iff₀ hτ₀).mp hn; linarith
  have huac : u a < u (a + n * τ₀) := by
    rw [hper_nat]; linarith [mul_pos hnpos hτ₀]
  obtain ⟨x, hx, hux⟩ := intermediate_value_Icc hbc.le u.continuous.continuousOn ⟨hlt.le, huac.le⟩
  have hxa : x = a := u.injective hux
  linarith [hx.1]

/-- **Theorem 1 (Pointwise fixing of a setwise-preserved geodesic axis)**: if `f : ℍ ≃ₜ ℍ` is
`Γ`-equivariant, preserves the uniformly collar-separated geodesic axis
`L₀ = Set.range (geodesicLine h₀)` setwise (`f '' L₀ = L₀`), and `M ⊆ ℍ` is `Γ`-invariant at
uniform positive distance `wM > 0` from `L₀`, then there is a `Γ`-equivariant ambient isotopy `Φ`
fixing `M` pointwise for all `t : I` such that `Φ.finalHomeomorph (f z) = z` for every `z ∈ L₀`. -/
theorem exists_equivariant_isotopy_fixing_geodesicLine_of_image_eq
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (g₀ : Γ)
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    {wM : ℝ} (hwM : 0 < wM)
    (hM_dist : ∀ z ∈ M, wM ≤ Metric.infDist z (Set.range (geodesicLine h₀)))
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_img : f '' Set.range (geodesicLine h₀) = Set.range (geodesicLine h₀)) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ Set.range (geodesicLine h₀), Φ.finalHomeomorph (f z) = z) := by
  set L₀ : Set ℍ := Set.range (geodesicLine h₀)
  have hf_symm_img : f.symm '' L₀ = L₀ := by
    ext z; simp only [mem_image]; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← hf_img] at hw; obtain ⟨x, hx, rfl⟩ := hw; simpa using hx
    · intro hz; exact ⟨f z, hf_img ▸ ⟨z, hz, rfl⟩, f.symm_apply_apply z⟩
  have hgeod_fwd : ∀ t : ℝ,
      geodesicLine h₀ ((fermiCoord h₀).symm (f (geodesicLine h₀ t))).1 = f (geodesicLine h₀ t) := by
    intro t
    have hmem : f (geodesicLine h₀ t) ∈ L₀ := hf_img ▸ ⟨geodesicLine h₀ t, ⟨t, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    rw [← hs, ← fermiCoord_zero_snd h₀ s, Homeomorph.symm_apply_apply]
    exact (fermiCoord_zero_snd h₀ s).symm
  have hgeod_inv : ∀ t : ℝ,
      geodesicLine h₀ ((fermiCoord h₀).symm (f.symm (geodesicLine h₀ t))).1 =
        f.symm (geodesicLine h₀ t) := by
    intro t
    have hmem : f.symm (geodesicLine h₀ t) ∈ L₀ :=
      hf_symm_img ▸ ⟨geodesicLine h₀ t, ⟨t, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    rw [← hs, ← fermiCoord_zero_snd h₀ s, Homeomorph.symm_apply_apply]
    exact (fermiCoord_zero_snd h₀ s).symm
  let u : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ ((fermiCoord h₀).symm (f (geodesicLine h₀ t))).1
      invFun := fun t ↦ ((fermiCoord h₀).symm (f.symm (geodesicLine h₀ t))).1
      left_inv := fun t ↦ geodesicLine_injective h₀ <| by
        rw [hgeod_inv, hgeod_fwd, f.symm_apply_apply]
      right_inv := fun t ↦ geodesicLine_injective h₀ <| by
        rw [hgeod_fwd, hgeod_inv, f.apply_symm_apply]
      continuous_toFun := continuous_fst.comp
        ((fermiCoord h₀).symm.continuous.comp
          (f.continuous.comp (isometry_geodesicLine h₀).continuous))
      continuous_invFun := continuous_fst.comp
        ((fermiCoord h₀).symm.continuous.comp
          (f.symm.continuous.comp (isometry_geodesicLine h₀).continuous)) }
  have hu_per : ∀ t : ℝ, u (t + τ₀) = u t + τ₀ := fun t ↦ geodesicLine_injective h₀ <| by
    have h1 : geodesicLine h₀ (t + τ₀) = (g₀ : PSL(2, ℝ)) • geodesicLine h₀ t := by
      rw [← fermiCoord_zero_snd, ← fermiCoord_zero_snd, hg₀, fermiCoord_add_fst]
    have h2 : geodesicLine h₀ (u t + τ₀) = (g₀ : PSL(2, ℝ)) • geodesicLine h₀ (u t) := by
      rw [← fermiCoord_zero_snd, ← fermiCoord_zero_snd, hg₀, fermiCoord_add_fst]
    change geodesicLine h₀ ((fermiCoord h₀).symm (f (geodesicLine h₀ (t + τ₀)))).1 = _
    rw [hgeod_fwd, h1, h2]
    change f (g₀ • geodesicLine h₀ t) = g₀ • geodesicLine h₀ (u t)
    rw [hf_eq g₀ (geodesicLine h₀ t)]; congr 1
    exact (hgeod_fwd t).symm
  have hu_mono : StrictMono u := strictMono_of_homeomorph_periodic u hτ₀ hu_per
  have hu_symm_mono : StrictMono u.symm := fun a b hab ↦ by
    by_contra hge
    exact not_lt.mpr (hu_mono.monotone (not_lt.mp hge))
      (by rwa [u.apply_symm_apply, u.apply_symm_apply])
  have hu_symm_per : ∀ t : ℝ, u.symm (t + τ₀) = u.symm t + τ₀ := fun t ↦ u.injective <| by
    rw [u.apply_symm_apply, hu_per, u.apply_symm_apply]
  set w : ℝ := min (δ / 3) (wM / 2)
  have hw_pos : 0 < w := lt_min (by linarith) (by linarith)
  have hw_lt_δ : 2 * w < δ := by linarith [min_le_left (δ / 3) (wM / 2)]
  have hw_lt_M : w < wM := by linarith [min_le_right (δ / 3) (wM / 2)]
  set B : Set ℍ := {z : ℍ | Metric.infDist z L₀ ≤ w}
  set K₀ : Set ℍ := fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-w) w)
  have hB_closed : IsClosed B := isClosed_le (Metric.continuous_infDist_pt L₀) continuous_const
  have hK₀ : IsCompact K₀ := (isCompact_Icc.prod isCompact_Icc).image (fermiCoord h₀).continuous
  have hB_cov : B = ⋃ k : ℤ, (g₀ ^ k) • K₀ := closedCollar_cov h₀ hτ₀ g₀ hg₀ w
  have hdisj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g₀ := fun γ ⟨z, hz1, hz2⟩ ↦ by
    by_contra hnot
    obtain ⟨u₁, hu₁, rfl⟩ := hz1
    rcases hp1 : (fermiCoord h₀).symm u₁ with ⟨t₁, r₁⟩
    have hu₁_eq : fermiCoord h₀ (t₁, r₁) = u₁ := by rw [← hp1, Homeomorph.apply_symm_apply]
    rcases hp2 : (fermiCoord h₀).symm (γ • u₁) with ⟨t₂, r₂⟩
    have hu₂_eq : fermiCoord h₀ (t₂, r₂) = γ • u₁ := by rw [← hp2, Homeomorph.apply_symm_apply]
    have hd1 : dist (γ • u₁) (γ • geodesicLine h₀ t₁) ≤ w := by
      rw [show γ • u₁ = (γ : PSL(2, ℝ)) • u₁ from rfl,
        show γ • geodesicLine h₀ t₁ = (γ : PSL(2, ℝ)) • geodesicLine h₀ t₁ from rfl,
        (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, ← hu₁_eq,
        dist_fermiCoord_geodesicLine_self]
      change Metric.infDist u₁ L₀ ≤ w at hu₁
      rwa [← hu₁_eq, infDist_fermiCoord_range_geodesicLine] at hu₁
    have hd2 : dist (γ • u₁) (geodesicLine h₀ t₂) ≤ w := by
      rw [← hu₂_eq, dist_fermiCoord_geodesicLine_self]
      change Metric.infDist (γ • u₁) L₀ ≤ w at hz2
      rwa [← hu₂_eq, infDist_fermiCoord_range_geodesicLine] at hz2
    have hge := hsep γ hnot (geodesicLine h₀ t₂) ⟨t₂, rfl⟩
      (γ • geodesicLine h₀ t₁) ⟨geodesicLine h₀ t₁, ⟨t₁, rfl⟩, rfl⟩
    have htri := dist_triangle_left (geodesicLine h₀ t₂) (γ • geodesicLine h₀ t₁) (γ • u₁)
    linarith
  let Φ₀ : TauCeti.AmbientIsotopy ℍ :=
    geodesicCollarReparamIsotopy h₀ w u.symm hu_symm_mono hτ₀.ne' hu_symm_per
  have hcomm : ∀ (t : I) (z : ℍ), Φ₀.toContinuousMap (t, g₀ • z) = g₀ • Φ₀.toContinuousMap (t, z) :=
    fun t z ↦ by
      change Φ₀.toContinuousMap (t, (g₀ : PSL(2, ℝ)) • z) =
        (g₀ : PSL(2, ℝ)) • Φ₀.toContinuousMap (t, z)
      rw [hg₀]
      exact geodesicCollarReparamIsotopy_smul_conj_dilation h₀ w u.symm hu_symm_mono hτ₀.ne'
        hu_symm_per t z
  have hfix : ∀ (t : I) (z : ℍ), z ∉ B → Φ₀.toContinuousMap (t, z) = z := fun t z hz ↦
    geodesicCollarReparamIsotopy_eq_self_of_le_infDist h₀ hw_pos u.symm hu_symm_mono hτ₀.ne'
      hu_symm_per t (le_of_not_ge hz)
  refine ⟨stabilizedStripEquivariantIsotopy Γ g₀ hB_closed hK₀ hB_cov hdisj Φ₀ hcomm hfix,
    stabilizedStripEquivariantIsotopy_isEquivariant Γ g₀ hB_closed hK₀ hB_cov hdisj Φ₀ hcomm hfix,
    fun t z hzM ↦ ?_, fun z hzL ↦ ?_⟩
  · refine stabilizedStripEquivariantIsotopy_apply_not_mem Γ g₀ hB_closed hK₀ hB_cov hdisj Φ₀ hcomm
      hfix t ?_
    rw [Set.mem_iUnion]; rintro ⟨γ, y, hyB, rfl⟩
    have hyM : y ∈ M := by
      have := hM_inv γ⁻¹ (γ • y) hzM
      rwa [inv_smul_smul] at this
    linarith [hM_dist y hyM, show Metric.infDist y L₀ ≤ w from hyB]
  · obtain ⟨s, rfl⟩ := hzL
    have hf_mem : f (geodesicLine h₀ s) ∈ B := by
      have : f (geodesicLine h₀ s) ∈ L₀ := hf_img ▸ ⟨geodesicLine h₀ s, ⟨s, rfl⟩, rfl⟩
      change Metric.infDist (f (geodesicLine h₀ s)) L₀ ≤ w
      rw [Metric.infDist_zero_of_mem this]; exact hw_pos.le
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      stabilizedStripEquivariantIsotopy_apply_mem Γ g₀ hB_closed hK₀ hB_cov hdisj Φ₀ hcomm hfix
        1 hf_mem,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      ← hgeod_fwd s]
    change Φ₀.finalHomeomorph (geodesicLine h₀ (u s)) = geodesicLine h₀ s
    rw [geodesicCollarReparamIsotopy_finalHomeomorph_geodesicLine, u.symm_apply_apply]

end SetwisePreserved

/-! ### 2. Collar Divergence of Distinct Hyperbolic Geodesics -/

section StripSeparation

/-- **No distinct hyperbolic geodesic stays in a bounded collar around `geodesicLine h₀`**: for any
`h₀, m : PSL(2, ℝ)` with `Set.range (geodesicLine m) ≠ Set.range (geodesicLine h₀)` and any `R : ℝ`,
`Set.range (geodesicLine m)` is not contained in
`{z | infDist z (range (geodesicLine h₀)) ≤ R}`. -/
theorem not_subset_collar_of_geodesicLine_ne (h₀ m : PSL(2, ℝ)) (R : ℝ)
    (hne : Set.range (geodesicLine m) ≠ Set.range (geodesicLine h₀)) :
    ¬ (Set.range (geodesicLine m) ⊆
      {z : ℍ | Metric.infDist z (Set.range (geodesicLine h₀)) ≤ R}) := by
  intro hsub
  set m' : PSL(2, ℝ) := h₀⁻¹ * m
  have hne' : Set.range (geodesicLine m') ≠ Set.range (geodesicLine 1) := fun h ↦ hne <| by
    have h1 := congrArg (fun S : Set ℍ ↦ h₀ • S) h
    simpa [m', smul_range_geodesicLine, mul_assoc] using h1
  have hsub' : ∀ s : ℝ, Metric.infDist (geodesicLine m' s) (Set.range (geodesicLine 1)) ≤ R := by
    intro s
    have h1 := hsub ⟨s, rfl⟩
    have hm' : geodesicLine m' s = h₀⁻¹ • geodesicLine m s := by rw [smul_geodesicLine]
    have hL1 : Set.range (geodesicLine 1) =
        (fun x : ℍ ↦ h₀⁻¹ • x) '' Set.range (geodesicLine h₀) := by
      change Set.range (geodesicLine 1) = h₀⁻¹ • Set.range (geodesicLine h₀)
      rw [smul_range_geodesicLine, inv_mul_cancel]
    rw [hm', hL1, Metric.infDist_image (isometry_smul ℍ h₀⁻¹)]
    exact h1
  have hnot_both : ¬ ((m' • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∨
        m' • ((0 : ℝ) : OnePoint ℝ) = ∞) ∧
      (m' • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∨ m' • (∞ : OnePoint ℝ) = ∞)) := by
    have hne_end : m' • ((0 : ℝ) : OnePoint ℝ) ≠ m' • (∞ : OnePoint ℝ) :=
      (MulAction.injective m').ne (OnePoint.coe_ne_infty 0)
    rintro ⟨h0 | h0, hi | hi⟩
    · exact hne_end (h0.trans hi.symm)
    · apply hne'
      have him := image_kleinHomeomorph_range_geodesicLine m'
      have him1 := image_kleinHomeomorph_range_geodesicLine 1
      rw [h0, hi] at him
      rw [one_smul, one_smul] at him1
      exact (Subtype.val_injective.comp kleinHomeomorph.injective).image_injective
        (him.trans him1.symm)
    · apply hne'
      have him := image_kleinHomeomorph_range_geodesicLine m'
      have him1 := image_kleinHomeomorph_range_geodesicLine 1
      rw [h0, hi, openSegment_symm] at him
      rw [one_smul, one_smul] at him1
      exact (Subtype.val_injective.comp kleinHomeomorph.injective).image_injective
        (him.trans him1.symm)
    · exact hne_end (h0.trans hi.symm)
  obtain ⟨k, hk_sub, hk_inf⟩ : ∃ k : PSL(2, ℝ),
      (∀ s : ℝ, Metric.infDist (geodesicLine k s) (Set.range (geodesicLine 1)) ≤ R) ∧
      k • (∞ : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) ∧ k • (∞ : OnePoint ℝ) ≠ ∞ := by
    by_cases hi : m' • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∨ m' • (∞ : OnePoint ℝ) = ∞
    · have h0 : m' • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) ∧
          m' • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := by
        constructor <;> intro h <;> exact hnot_both ⟨by tauto, hi⟩
      refine ⟨m' * pslS, fun s ↦ ?_, ?_, ?_⟩
      · rw [geodesicLine_mul_pslS]; exact hsub' (-s)
      · rw [mul_smul, pslS_smul_infty]; exact h0.1
      · rw [mul_smul, pslS_smul_infty]; exact h0.2
    · push Not at hi
      exact ⟨m', hsub', hi.1, hi.2⟩
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hklein_ineq : ∀ s : ℝ,
      ((kleinHomeomorph (geodesicLine k s) : ℂ).im) ^ 2 ≤
        (1 - ((kleinHomeomorph (geodesicLine k s) : ℂ).re) ^ 2) * (Real.tanh R') ^ 2 := by
    intro s
    set z : ℍ := geodesicLine k s
    rcases hp : (fermiCoord 1).symm z with ⟨t, r⟩
    have hzeq : fermiCoord 1 (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have hdist_le : dist z (geodesicLine 1 t) ≤ R' := by
      have h1 : Metric.infDist z (Set.range (geodesicLine 1)) ≤ R := hk_sub s
      rw [← hzeq, dist_fermiCoord_geodesicLine_self]
      rw [← hzeq, infDist_fermiCoord_range_geodesicLine] at h1
      exact h1.trans (le_max_left R 0)
    have hcosh_le : Real.cosh (dist z (geodesicLine 1 t)) ≤ Real.cosh R' :=
      Real.cosh_le_cosh.mpr
        (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hR'_nn]; exact hdist_le)
    rw [UpperHalfPlane.cosh_dist, geodesicLine_one_apply, Complex.dist_eq, Complex.sq_norm,
      Complex.normSq_apply] at hcosh_le
    have hy_pos : 0 < z.im := z.im_pos
    have het_pos : 0 < Real.exp t := Real.exp_pos t
    have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    have hsimp_cosh : (z.re ^ 2 + z.im ^ 2 + Real.exp t ^ 2) / (2 * z.im * Real.exp t) ≤
        Real.cosh R' := by
      simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, sub_zero] at hcosh_le
      change 1 + (z.re * z.re + (z.im - Real.exp t) * (z.im - Real.exp t)) /
          (2 * z.im * Real.exp t) ≤ Real.cosh R' at hcosh_le
      have heq_lhs : 1 + (z.re * z.re + (z.im - Real.exp t) * (z.im - Real.exp t)) /
          (2 * z.im * Real.exp t) =
          (z.re ^ 2 + z.im ^ 2 + Real.exp t ^ 2) / (2 * z.im * Real.exp t) := by
        field_simp [hy_pos.ne', het_pos.ne']; ring
      rwa [heq_lhs] at hcosh_le
    have hamgm : 2 * z.im * Real.exp t * Real.cosh R' ≥ z.re ^ 2 + z.im ^ 2 + Real.exp t ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * z.im * Real.exp t)).mp hsimp_cosh
      linarith
    have hsq_bound : (z.re ^ 2 + z.im ^ 2) ≤ z.im ^ 2 * Real.cosh R' ^ 2 := by
      have hquad : 0 ≤ (Real.exp t - z.im * Real.cosh R') ^ 2 := sq_nonneg _
      nlinarith
    have hre_bound : z.re ^ 2 * Real.cosh R' ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * Real.sinh R' ^ 2 := by
      have hcs : Real.cosh R' ^ 2 - Real.sinh R' ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq R'
      nlinarith
    rw [kleinHomeomorph_re, kleinHomeomorph_im, hns, Real.tanh_eq_sinh_div_cosh]
    have hden_pos : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by positivity
    have hcosh_pos : 0 < Real.cosh R' := Real.cosh_pos R'
    have h1_sub : 1 - ((z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)) ^ 2 =
        4 * (z.re ^ 2 + z.im ^ 2) / (z.re ^ 2 + z.im ^ 2 + 1) ^ 2 := by
      field_simp [hden_pos.ne']; ring
    rw [h1_sub, div_pow, div_pow, div_mul_div_comm,
      div_le_div_iff₀ (sq_pos_of_pos hden_pos)
        (mul_pos (sq_pos_of_pos hden_pos) (sq_pos_of_pos hcosh_pos))]
    nlinarith [sq_pos_of_pos hden_pos]
  set u : ℂ := (cayleyBoundary (k • (∞ : OnePoint ℝ)) : ℂ)
  have hlim_u := tendsto_kleinHomeomorph_geodesicLine_atTop k
  have hlim_lhs : Tendsto (fun s ↦ ((kleinHomeomorph (geodesicLine k s) : ℂ).im) ^ 2)
      atTop (𝓝 (u.im ^ 2)) :=
    ((Complex.continuous_im.pow 2).continuousAt.tendsto).comp hlim_u
  have hlim_rhs : Tendsto (fun s ↦
      (1 - ((kleinHomeomorph (geodesicLine k s) : ℂ).re) ^ 2) * (Real.tanh R') ^ 2)
      atTop (𝓝 ((1 - u.re ^ 2) * (Real.tanh R') ^ 2)) :=
    (((continuous_const.sub (Complex.continuous_re.pow 2)).mul
      continuous_const).continuousAt.tendsto).comp hlim_u
  have hlim_le : u.im ^ 2 ≤ (1 - u.re ^ 2) * (Real.tanh R') ^ 2 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hklein_ineq)
  have hu_norm : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_apply] at h1; nlinarith
  have hu_im_ne : u.im ≠ 0 := by
    intro him0
    have hre_sq : u.re ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hre_sq with hre1 | hre_neg1
    · have hu1 : cayleyBoundary (k • (∞ : OnePoint ℝ)) = cayleyBoundary (∞ : OnePoint ℝ) := by
        apply Subtype.ext; rw [cayleyBoundary_infty, Circle.coe_one]
        exact Complex.ext hre1 him0
      exact hk_inf.2 (cayleyBoundary.injective hu1)
    · have hu0 : cayleyBoundary (k • (∞ : OnePoint ℝ)) =
          cayleyBoundary ((0 : ℝ) : OnePoint ℝ) := by
        apply Subtype.ext; rw [cayleyBoundary_zero]
        exact Complex.ext hre_neg1 (by simpa using him0)
      exact hk_inf.1 (cayleyBoundary.injective hu0)
  have htanh_lt : (Real.tanh R') ^ 2 < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos R'))]
    linarith [Real.cosh_sq_sub_sinh_sq R']
  have him_pos : 0 < u.im ^ 2 := sq_pos_of_ne_zero hu_im_ne
  rw [show 1 - u.re ^ 2 = u.im ^ 2 by linarith] at hlim_le
  nlinarith

end StripSeparation

/-! ### 3. Inner-Curve Case: Lifted Strip Separation and Equivariant Annulus Shift -/

section InnerCurveCase

private lemma exists_equivariant_isotopy_image_eq_of_inner
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (g₀ : Γ)
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_closed : IsClosed M)
    (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    {M₀ : ℝ} (hM₀ : ∀ z : ℍ, dist z (f z) ≤ M₀)
    (hf_disj : ∀ γ : Γ, Disjoint (f '' Set.range (geodesicLine h₀))
      (γ • Set.range (geodesicLine h₀)))
    (hM_fix : ∀ z ∈ M, f z = z)
    (hM_geod : ∀ z ∈ M, ∃ m : PSL(2, ℝ), z ∈ Set.range (geodesicLine m) ∧
      Set.range (geodesicLine m) ⊆ M ∧
      Disjoint (Set.range (geodesicLine m)) (Set.range (geodesicLine h₀)))
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = 0)
    (hE_proj : ∀ z : ℍ, E (annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ (f z))
    (hJ_ball : E '' sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1) :
    (∃ wM > 0, ∀ z ∈ M, wM ≤ Metric.infDist z (Set.range (geodesicLine h₀))) ∧
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      Φ.finalHomeomorph '' (f '' Set.range (geodesicLine h₀)) = Set.range (geodesicLine h₀) := by
  set L₀ : Set ℍ := Set.range (geodesicLine h₀)
  set J : Set ℂ := E '' sphere (0 : ℂ) 1
  have hS_jc : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) :=
    TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one
  have hJ_jc : TauCeti.IsJordanCurve J := hS_jc.image_homeomorph E
  have hfilled_J : TauCeti.filledHull J = E '' closedBall (0 : ℂ) 1 := by
    rw [← TauCeti.homeomorph_image_filledHull_of_jordanCurve E hS_jc,
      TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
  have hfilled_J_sdiff : TauCeti.filledHull J \ J = E '' ball (0 : ℂ) 1 := by
    rw [hfilled_J, ← Set.image_sdiff E.injective, closedBall_sdiff_sphere]
  have h0_in_J : (0 : ℂ) ∈ TauCeti.filledHull J \ J := by
    rw [hfilled_J_sdiff]; exact ⟨0, mem_ball_self zero_lt_one, hE0⟩
  have hfilled_J_sub_ball : TauCeti.filledHull J ⊆ ball (0 : ℂ) 1 := by
    obtain ⟨ρ, hρ_lt, hJ_sub_ρ⟩ : ∃ ρ < (1 : ℝ), J ⊆ closedBall (0 : ℂ) ρ := by
      have hJ_ne : J.Nonempty := ⟨E 1, 1, by simp, rfl⟩
      obtain ⟨w₀, hw₀J, hw₀max⟩ :=
        hJ_jc.isCompact.exists_isMaxOn hJ_ne continuous_norm.continuousOn
      refine ⟨‖w₀‖, mem_ball_zero_iff.mp (hJ_ball hw₀J), fun w hw ↦
        mem_closedBall_zero_iff.mpr (hw₀max hw)⟩
    have hρ_nn : 0 ≤ ρ := (norm_nonneg (E 1)).trans
      (mem_closedBall_zero_iff.mp (hJ_sub_ρ ⟨1, by simp, rfl⟩))
    exact (TauCeti.filledHull_mono hJ_sub_ρ).trans <| by
      rw [← TauCeti.filledHull_sphere (0 : ℂ) hρ_nn, TauCeti.filledHull_filledHull,
        TauCeti.filledHull_sphere (0 : ℂ) hρ_nn]
      exact closedBall_subset_ball hρ_lt
  set A : Set ℂ := closedBall (0 : ℂ) 1 \ (TauCeti.filledHull J \ J)
  have hA_eq : A = TauCeti.filledHull (sphere (0 : ℂ) 1) \ (TauCeti.filledHull J \ J) := by
    rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
  have hA_closed : IsClosed A := isClosed_closedBall.sdiff hJ_jc.isClosed.isOpen_filledHull_sdiff
  have hS_sub_A : sphere (0 : ℂ) 1 ⊆ A := fun w hw ↦
    ⟨sphere_subset_closedBall hw, fun h ↦
      (mem_ball_zero_iff.mp (hfilled_J_sub_ball h.1)).ne (mem_sphere_zero_iff_norm.mp hw)⟩
  have hJ_sub_A : J ⊆ A := fun w hw ↦ ⟨ball_subset_closedBall (hJ_ball hw), fun h ↦ h.2 hw⟩
  set B : Set ℍ := annulusProj h₀ τ₀ ⁻¹' A
  have hB_closed : IsClosed B := hA_closed.preimage (continuous_annulusProj h₀ hτ₀)
  have hB_collar : B ⊆ {z : ℍ | Metric.infDist z L₀ ≤ M₀} := by
    have hball_M0_disj : Disjoint (ball (0 : ℂ) (Real.exp (-M₀))) J := by
      rw [Set.disjoint_left]; rintro _ hw ⟨u, huS, rfl⟩
      have hu_ne : u ≠ 0 := by intro h; subst h; simp at huS
      obtain ⟨z, rfl⟩ := annulusProj_surjective h₀ hτ₀ u hu_ne
      have hzL : z ∈ L₀ := (annulusProj_mem_sphere_iff h₀ τ₀ z).mp huS
      rw [hE_proj, mem_ball_zero_iff, norm_annulusProj] at hw
      have hr : ((fermiCoord h₀).symm (f z)).2 < -M₀ := Real.exp_lt_exp.mp hw
      have hinf : Metric.infDist (f z) L₀ = |((fermiCoord h₀).symm (f z)).2| := by
        rcases hp : (fermiCoord h₀).symm (f z) with ⟨t, r⟩
        have hfeq : fermiCoord h₀ (t, r) = f z := by rw [← hp, Homeomorph.apply_symm_apply]
        rw [← hfeq, infDist_fermiCoord_range_geodesicLine]
      have hle : Metric.infDist (f z) L₀ ≤ dist (f z) z := Metric.infDist_le_dist_of_mem hzL
      rw [dist_comm] at hle
      have hM0_nn : 0 ≤ M₀ := dist_nonneg.trans (hM₀ UpperHalfPlane.I)
      linarith [(abs_of_neg (by linarith : ((fermiCoord h₀).symm (f z)).2 < 0)) ▸ hinf, hM₀ z]
    have hball_M0_in : ball (0 : ℂ) (Real.exp (-M₀)) ⊆ TauCeti.filledHull J \ J := by
      have hcc := (convex_ball (0 : ℂ) (Real.exp (-M₀))).isPreconnected.subset_connectedComponentIn
        (mem_ball_self (Real.exp_pos (-M₀))) (Set.subset_compl_iff_disjoint_right.mpr hball_M0_disj)
      rwa [← hJ_jc.filledHull_sdiff_eq_connectedComponentIn h0_in_J] at hcc
    intro z hzB
    rcases hp : (fermiCoord h₀).symm z with ⟨t, r⟩
    have hzeq : fermiCoord h₀ (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have h1 : Real.exp r ≤ 1 := by
      have hmem := mem_closedBall_zero_iff.mp hzB.1
      rwa [← hzeq, norm_annulusProj_fermiCoord] at hmem
    have h2 : Real.exp (-M₀) ≤ Real.exp r := by
      by_contra hlt
      have hmem : annulusProj h₀ τ₀ z ∈ ball (0 : ℂ) (Real.exp (-M₀)) := by
        rw [mem_ball_zero_iff, ← hzeq, norm_annulusProj_fermiCoord]
        exact not_le.mp hlt
      exact hzB.2 (hball_M0_in hmem)
    have hr_le : r ≤ 0 := by rwa [← Real.exp_zero, Real.exp_le_exp] at h1
    have hr_ge : -M₀ ≤ r := Real.exp_le_exp.mp h2
    change Metric.infDist z L₀ ≤ M₀
    rw [← hzeq, infDist_fermiCoord_range_geodesicLine, abs_of_nonpos hr_le]; linarith
  have hpre_J : annulusProj h₀ τ₀ ⁻¹' J = f '' L₀ := by
    ext z; simp only [mem_preimage, J]
    constructor
    · rintro ⟨u, huS, huE⟩
      have hu_eq : annulusProj h₀ τ₀ (f.symm z) = u := E.injective <| by
        rw [hE_proj, f.apply_symm_apply, huE]
      exact ⟨f.symm z, (annulusProj_mem_sphere_iff h₀ τ₀ (f.symm z)).mp (hu_eq ▸ huS),
        f.apply_symm_apply z⟩
    · rintro ⟨w, hwL, rfl⟩
      exact ⟨annulusProj h₀ τ₀ w, (annulusProj_mem_sphere_iff h₀ τ₀ w).mpr hwL, hE_proj w⟩
  have hB_open_sdiff : IsOpen (B \ (L₀ ∪ f '' L₀)) := by
    have heq : B \ (L₀ ∪ f '' L₀) =
        annulusProj h₀ τ₀ ⁻¹' (ball (0 : ℂ) 1 \ TauCeti.filledHull J) := by
      ext z; simp only [B, A, Set.mem_sdiff, mem_preimage, mem_union, ← hpre_J]
      have hL_iff : z ∈ L₀ ↔ annulusProj h₀ τ₀ z ∈ sphere (0 : ℂ) 1 :=
        (annulusProj_mem_sphere_iff h₀ τ₀ z).symm
      have hsubJ : annulusProj h₀ τ₀ z ∈ J → annulusProj h₀ τ₀ z ∈ TauCeti.filledHull J :=
        fun h ↦ TauCeti.subset_filledHull h
      have h1 : annulusProj h₀ τ₀ z ∈ closedBall (0 : ℂ) 1 \ sphere (0 : ℂ) 1 ↔
          annulusProj h₀ τ₀ z ∈ ball (0 : ℂ) 1 := by rw [closedBall_sdiff_sphere]
      rw [Set.mem_sdiff] at h1
      tauto
    rw [heq]
    exact (isOpen_ball.sdiff hJ_jc.isClosed.isClosed_filledHull).preimage
      (continuous_annulusProj h₀ hτ₀)
  have hclopen : ∀ S : Set ℍ, IsPreconnected S → Disjoint S (L₀ ∪ f '' L₀) →
      Disjoint S B ∨ S ⊆ B := fun S hSconn hSdisj ↦ by
    by_cases hne : (S ∩ B).Nonempty
    · right
      have hsub : S ⊆ (B \ (L₀ ∪ f '' L₀)) ∪ Bᶜ := fun x hx ↦ by
        by_cases hxB : x ∈ B
        · exact Or.inl ⟨hxB, Set.disjoint_left.mp hSdisj hx⟩
        · exact Or.inr hxB
      by_contra hnot_sub
      obtain ⟨y, hyS, hyB⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨x, hxS, hxB⟩ := hne
      have h1 : (S ∩ (B \ (L₀ ∪ f '' L₀))).Nonempty :=
        ⟨x, hxS, hxB, Set.disjoint_left.mp hSdisj hxS⟩
      obtain ⟨p, _, hp1, hp2⟩ :=
        hSconn _ _ hB_open_sdiff hB_closed.isOpen_compl hsub h1 ⟨y, hyS, hyB⟩
      exact hp2 hp1.1
    · left; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  have hgeod_disj_B : ∀ m : PSL(2, ℝ),
      Disjoint (Set.range (geodesicLine m)) L₀ →
      Disjoint (Set.range (geodesicLine m)) (f '' L₀) →
      Disjoint (Set.range (geodesicLine m)) B := fun m hm1 hm2 ↦ by
    have hm_ne : Set.range (geodesicLine m) ≠ L₀ := fun h ↦
      Set.disjoint_left.mp hm1 (h ▸ ⟨0, rfl⟩) ⟨0, rfl⟩
    have hm_conn : IsPreconnected (Set.range (geodesicLine m)) := by
      simpa using isPreconnected_univ.image (geodesicLine m)
        (isometry_geodesicLine m).continuous.continuousOn
    rcases hclopen _ hm_conn (disjoint_union_right.mpr ⟨hm1, hm2⟩) with hdisj | hsub
    · exact hdisj
    · exact absurd (hsub.trans hB_collar) (not_subset_collar_of_geodesicLine_ne h₀ m M₀ hm_ne)
  have hM_disj_B : Disjoint M B := by
    rw [Set.disjoint_left]; intro z hzM hzB
    obtain ⟨m, hzm, hmM, hmL₀⟩ := hM_geod z hzM
    have hmfL₀ : Disjoint (Set.range (geodesicLine m)) (f '' L₀) := by
      rw [Set.disjoint_left]; rintro _ hwm ⟨x, hxL, rfl⟩
      have hfxM : f x ∈ M := hmM hwm
      have hx_eq : f x = x := f.injective (hM_fix (f x) hfxM)
      exact Set.disjoint_left.mp hmL₀ (hx_eq ▸ hwm) hxL
    exact Set.disjoint_left.mp (hgeod_disj_B m hmL₀ hmfL₀) hzm hzB
  have hL₀_conn : IsPreconnected L₀ := by
    simpa using isPreconnected_univ.image (geodesicLine h₀)
      (isometry_geodesicLine h₀).continuous.continuousOn
  -- `B` is preconnected: lift radial segments in `A` to connect every point of `B` to `L₀`
  have hB_conn : IsPreconnected B := by
    have hJ_sub_intS : J ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
      rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one, closedBall_sdiff_sphere]; exact hJ_ball
    obtain ⟨eA', _, heA1'⟩ :=
      TauCeti.exists_homeomorph_annulus_of_jordanCurves hJ_jc hS_jc hJ_sub_intS
    let eA : (Circle × I) ≃ₜ A := eA'.trans (Homeomorph.setCongr hA_eq.symm)
    have heA1 : (fun p : Circle × I ↦ (eA p : ℂ)) '' (univ ×ˢ {(1 : I)}) = sphere (0 : ℂ) 1 :=
      heA1'
    have hL₀_sub_B : L₀ ⊆ B := fun z hz ↦ hS_sub_A ((annulusProj_mem_sphere_iff h₀ τ₀ z).mpr hz)
    have hsub_cc : B ⊆ connectedComponentIn B (geodesicLine h₀ 0) := fun z hzB ↦ by
      obtain ⟨⟨ζ, s₀⟩, hζs⟩ := eA.surjective ⟨annulusProj h₀ τ₀ z, hzB⟩
      have hcov := isCoveringMap_annulusProjSub h₀ hτ₀
      let seg : I → I := fun t ↦
        ⟨(1 - (t : ℝ)) * (s₀ : ℝ) + (t : ℝ), by
          constructor <;> nlinarith [t.2.1, t.2.2, s₀.2.1, s₀.2.2]⟩
      have hseg : Continuous seg :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val).subtype_mk _
      let γ : C(I, {w : ℂ // w ≠ 0}) :=
        { toFun := fun t ↦
            ⟨(eA (ζ, seg t) : ℂ), fun h0 ↦ absurd (h0 ▸ h0_in_J) (eA _).2.2⟩
          continuous_toFun := (continuous_subtype_val.comp
            (eA.continuous.comp (continuous_const.prodMk hseg))).subtype_mk _ }
      have hγ0 : γ 0 = annulusProjSub h₀ τ₀ z := Subtype.ext <| by
        rw [← annulusProj_def]
        change (eA (ζ, seg 0) : ℂ) = annulusProj h₀ τ₀ z
        have hEq : seg 0 = s₀ := Subtype.ext (by simp [seg])
        rw [hEq]; exact congrArg Subtype.val hζs
      obtain ⟨pLift, hpLift_lifts, hpLift0⟩ := hcov.exists_path_lifts γ z hγ0
      have hpLift_mem : Set.range pLift ⊆ B := by
        rintro _ ⟨t, rfl⟩
        change annulusProj h₀ τ₀ (pLift t) ∈ A
        have hl : (annulusProjSub h₀ τ₀ (pLift t)).1 = (γ t).1 :=
          congrArg Subtype.val (congrFun hpLift_lifts t)
        rw [annulusProj_def, hl]; exact (eA _).2
      have hpLift1_L₀ : pLift 1 ∈ L₀ := by
        rw [← annulusProj_mem_sphere_iff h₀ τ₀]
        have hl : (annulusProjSub h₀ τ₀ (pLift 1)).1 = (γ 1).1 :=
          congrArg Subtype.val (congrFun hpLift_lifts 1)
        rw [annulusProj_def, hl]
        change (eA (ζ, _) : ℂ) ∈ sphere (0 : ℂ) 1
        rw [← heA1]
        refine ⟨(ζ, 1), ⟨trivial, rfl⟩, ?_⟩
        congr 2; exact Subtype.ext (by simp [seg])
      have hpLift_conn : IsPreconnected (Set.range pLift) := by
        simpa using isPreconnected_univ.image pLift pLift.continuous.continuousOn
      have hcc_L₀ : L₀ ⊆ connectedComponentIn B (geodesicLine h₀ 0) :=
        hL₀_conn.subset_connectedComponentIn ⟨0, rfl⟩ hL₀_sub_B
      have hpLift_sub := hpLift_conn.subset_connectedComponentIn ⟨1, rfl⟩ hpLift_mem
      exact connectedComponentIn_eq (hcc_L₀ hpLift1_L₀) ▸ hpLift_sub ⟨0, hpLift0⟩
    have hB_eq : B = connectedComponentIn B (geodesicLine h₀ 0) :=
      Set.Subset.antisymm hsub_cc (connectedComponentIn_subset B (geodesicLine h₀ 0))
    rw [hB_eq]; exact isPreconnected_connectedComponentIn
  -- Disjointness of `γ • B` from `B` for `γ ∉ zpowers g₀`
  have hB_disj_coset : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint (γ • B) B := by
    have hγL_disj_B : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint (γ • L₀) B := fun γ hnot ↦ by
      have hγL_eq : γ • L₀ = Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h₀)) := by
        change (γ : PSL(2, ℝ)) • Set.range (geodesicLine h₀) = _
        rw [smul_range_geodesicLine]
      rw [hγL_eq]
      refine hgeod_disj_B ((γ : PSL(2, ℝ)) * h₀) ?_ ?_
      · rw [Set.disjoint_left]; intro z h1 h2
        rw [← hγL_eq] at h1
        linarith [hsep γ hnot z h2 z h1, dist_self z]
      · rw [← hγL_eq]; exact (hf_disj γ).symm
    have hγfL_disj_B : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint (γ • (f '' L₀)) B :=
      fun γ hnot ↦ by
        have hconn : IsPreconnected (γ • (f '' L₀)) :=
          (hL₀_conn.image f f.continuous.continuousOn).image
            (fun z ↦ γ • z) (continuous_const_smul γ).continuousOn
        have hdisj_bd : Disjoint (γ • (f '' L₀)) (L₀ ∪ f '' L₀) := by
          rw [disjoint_union_right]; constructor
          · rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hL
            exact Set.disjoint_left.mp (hf_disj γ⁻¹) hu ⟨γ • u, hL, by simp⟩
          · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨y, hyL, hxy⟩
            have h1 : f (γ • x) = f y := by rw [hf_eq]; exact hxy.symm
            have h2 : γ • x = y := f.injective h1
            have hdist := hsep γ hnot y hyL (γ • x) ⟨x, hxL, rfl⟩
            rw [h2, dist_self] at hdist; linarith
        rcases hclopen _ hconn hdisj_bd with hdisj | hsub
        · exact hdisj
        · exfalso
          have hγL_eq : γ • L₀ = Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h₀)) := by
            change (γ : PSL(2, ℝ)) • Set.range (geodesicLine h₀) = _
            rw [smul_range_geodesicLine]
          have hne_L : Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h₀)) ≠ L₀ := fun h ↦ by
            have hmem : geodesicLine h₀ 0 ∈ γ • L₀ := hγL_eq.symm ▸ h.symm ▸ ⟨0, rfl⟩
            linarith [hsep γ hnot (geodesicLine h₀ 0) ⟨0, rfl⟩ _ hmem,
              dist_self (geodesicLine h₀ 0)]
          refine not_subset_collar_of_geodesicLine_ne h₀ ((γ : PSL(2, ℝ)) * h₀) (2 * M₀) hne_L ?_
          intro z hz
          rw [← hγL_eq] at hz
          obtain ⟨x, hxL, rfl⟩ := hz
          have hinf_fx : Metric.infDist (γ • f x) L₀ ≤ M₀ :=
            hB_collar (hsub ⟨f x, ⟨x, hxL, rfl⟩, rfl⟩)
          have htri := Metric.infDist_le_infDist_add_dist (x := γ • x) (y := γ • f x) (s := L₀)
          have hdist_eq : dist (γ • x) (γ • f x) = dist x (f x) :=
            (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq x (f x)
          change Metric.infDist (γ • x) L₀ ≤ 2 * M₀
          linarith [hM₀ x]
    intro γ hnot
    have hnot_inv : γ⁻¹ ∉ Subgroup.zpowers g₀ := fun h ↦ hnot (by simpa using inv_mem h)
    have hγB_disj_bd : Disjoint (γ • B) (L₀ ∪ f '' L₀) := by
      rw [Set.disjoint_left]; rintro z ⟨u, huB, rfl⟩ (hzL | hzfL)
      · exact Set.disjoint_left.mp (hγL_disj_B γ⁻¹ hnot_inv) ⟨γ • u, hzL, by simp⟩ huB
      · exact Set.disjoint_left.mp (hγfL_disj_B γ⁻¹ hnot_inv) ⟨γ • u, hzfL, by simp⟩ huB
    have hγB_conn : IsPreconnected (γ • B) :=
      hB_conn.image _ (continuous_const_smul γ).continuousOn
    rcases hclopen _ hγB_conn hγB_disj_bd with hdisj | hsub
    · exact hdisj
    · exfalso
      have hL₀_sub_B : L₀ ⊆ B := fun z hz ↦ hS_sub_A ((annulusProj_mem_sphere_iff h₀ τ₀ z).mpr hz)
      have hz0 : γ • geodesicLine h₀ 0 ∈ γ • B := ⟨geodesicLine h₀ 0, hL₀_sub_B ⟨0, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hγL_disj_B γ hnot) ⟨geodesicLine h₀ 0, ⟨0, rfl⟩, rfl⟩ (hsub hz0)
  -- Compact fundamental domain `K₀` of `B` and uniform positive separation from `M` and `N_bad`
  set K₀ : Set ℍ := B ∩ fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-M₀) M₀)
  have hK₀_comp : IsCompact K₀ :=
    ((isCompact_Icc.prod isCompact_Icc).image (fermiCoord h₀).continuous).inter_left hB_closed
  have hB_g₀_inv : ∀ k : ℤ, (g₀ ^ k) • B = B := fun k ↦ by
    ext z; simp only [Set.mem_smul_set, B, mem_preimage]
    constructor
    · rintro ⟨w, hwA, rfl⟩
      rwa [(annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ ((g₀ ^ k) • w) w).mpr ⟨k, rfl⟩]
    · intro hzA
      refine ⟨(g₀ ^ (-k)) • z, ?_,
        by rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]⟩
      rwa [(annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ ((g₀ ^ (-k)) • z) z).mpr ⟨-k, rfl⟩]
  have hB_cov : B = ⋃ k : ℤ, (g₀ ^ k) • K₀ := by
    ext z; constructor
    · intro hzB
      have hz_col : z ∈ ⋃ k : ℤ, (g₀ ^ k) • (fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-M₀) M₀)) :=
        (closedCollar_cov h₀ hτ₀ g₀ hg₀ M₀) ▸ hB_collar hzB
      obtain ⟨k, u, hu, rfl⟩ := Set.mem_iUnion.mp hz_col
      have huB : u ∈ B := by
        have h1 : (g₀ ^ (-k)) • ((g₀ ^ k) • u) ∈ (g₀ ^ (-k)) • B := ⟨_, hzB, rfl⟩
        rw [hB_g₀_inv (-k), ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h1
        exact h1
      exact Set.mem_iUnion.mpr ⟨k, u, ⟨huB, hu⟩, rfl⟩
    · intro hz
      obtain ⟨k, u, huK, rfl⟩ := Set.mem_iUnion.mp hz
      rw [← hB_g₀_inv k]; exact ⟨u, huK.1, rfl⟩
  let cosetB : (Γ ⧸ Subgroup.zpowers g₀) → Set ℍ :=
    Quotient.lift (fun γ : Γ ↦ γ • B) fun γ₁ γ₂ h ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.leftRel_apply).mp h)
      have h1 : γ₂ = γ₁ * g₀ ^ k := by rw [hk, mul_inv_cancel_left]
      change γ₁ • B = γ₂ • B; rw [h1, mul_smul, hB_g₀_inv k]
  have hloc_B : LocallyFinite cosetB := by
    have : LocallyCompactSpace ℍ := UpperHalfPlane.isOpenEmbedding_coe.locallyCompactSpace
    intro z
    obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds z
    refine ⟨V, hV_nhds, ?_⟩
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK₀_comp hV_comp
    refine (hfin.image (QuotientGroup.mk : Γ → Γ ⧸ Subgroup.zpowers g₀)).subset ?_
    intro c hc
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨w, ⟨u, huB, rfl⟩, hwV⟩ := hc
    rw [hB_cov] at huB
    obtain ⟨k, v, hvK, rfl⟩ := Set.mem_iUnion.mp huB
    refine ⟨γ * g₀ ^ k, ⟨(γ * g₀ ^ k) • v, ⟨v, hvK, rfl⟩, by dsimp only at hwV; rwa [mul_smul]⟩,
      ?_⟩
    symm; rw [QuotientGroup.eq]; exact ⟨k, by group⟩
  let c₁ : Γ ⧸ Subgroup.zpowers g₀ := QuotientGroup.mk (1 : Γ)
  have hmk_eq_c₁ : ∀ γ : Γ, QuotientGroup.mk γ = c₁ ↔ γ ∈ Subgroup.zpowers g₀ := fun γ ↦ by
    change QuotientGroup.mk γ = QuotientGroup.mk (1 : Γ) ↔ _
    rw [QuotientGroup.eq]; simp
  set N_bad : Set ℍ := ⋃ (c : Γ ⧸ Subgroup.zpowers g₀) (_ : c ≠ c₁), cosetB c
  have hN_closed : IsClosed N_bad := by
    have hloc_sub : LocallyFinite (fun c : {c : Γ ⧸ Subgroup.zpowers g₀ // c ≠ c₁} ↦ cosetB c.1) :=
      hloc_B.comp_injective Subtype.val_injective
    have heq : N_bad = ⋃ c : {c : Γ ⧸ Subgroup.zpowers g₀ // c ≠ c₁}, cosetB c.1 := by
      ext z; simp [N_bad]
    rw [heq]
    exact hloc_sub.isClosed_iUnion fun ⟨c, _⟩ ↦ by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      exact (Homeomorph.smul γ).isClosed_image.mpr hB_closed
  have hN_disj_B : Disjoint B N_bad := by
    rw [Set.disjoint_left]; intro z hzB hzN
    simp only [N_bad, mem_iUnion] at hzN
    obtain ⟨c, hc_ne, hzc⟩ := hzN
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
    have hnot : γ ∉ Subgroup.zpowers g₀ := fun h ↦ hc_ne ((hmk_eq_c₁ γ).mpr h)
    exact Set.disjoint_left.mp (hB_disj_coset γ hnot) hzc hzB
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    exists_pos_le_dist_of_isCompact_isClosed_disjoint hK₀_comp hN_closed
      (hN_disj_B.mono_left Set.inter_subset_left)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    exists_pos_le_dist_of_isCompact_isClosed_disjoint hK₀_comp hM_closed
      (hM_disj_B.symm.mono_left Set.inter_subset_left)
  have hB_dist_N : ∀ x ∈ B, ∀ y ∈ N_bad, r₁ ≤ dist x y := fun x hxB y hyN ↦ by
    rw [hB_cov] at hxB
    obtain ⟨k, u, huK, rfl⟩ := Set.mem_iUnion.mp hxB
    have hyN' : (g₀ ^ (-k)) • y ∈ N_bad := by
      simp only [N_bad, mem_iUnion] at hyN ⊢
      obtain ⟨c, hc_ne, hzc⟩ := hyN
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      have hnot : γ ∉ Subgroup.zpowers g₀ := fun h ↦ hc_ne ((hmk_eq_c₁ γ).mpr h)
      refine ⟨QuotientGroup.mk (g₀ ^ (-k) * γ), fun h ↦ hnot ?_, ?_⟩
      · have h1 := (hmk_eq_c₁ _).mp h
        have h2 := mul_mem (Subgroup.zpow_mem_zpowers g₀ k) h1
        simpa [← mul_assoc] using h2
      · obtain ⟨w, hwB, rfl⟩ := hzc
        exact ⟨w, hwB, by dsimp only; rw [mul_smul]⟩
    have h1 := hr₁ u huK ((g₀ ^ (-k)) • y) hyN'
    have h2 : dist u ((g₀ ^ (-k)) • y) = dist ((g₀ ^ k) • u) y := by
      have := (isometry_smul ℍ ((g₀ ^ k : Γ) : PSL(2, ℝ))).dist_eq u ((g₀ ^ (-k)) • y)
      rw [← this]; congr 1
      change (g₀ ^ k) • ((g₀ ^ (-k)) • y) = y
      rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
    rwa [← h2]
  have hB_dist_M : ∀ x ∈ B, ∀ y ∈ M, r₂ ≤ dist x y := fun x hxB y hyM ↦ by
    rw [hB_cov] at hxB
    obtain ⟨k, u, huK, rfl⟩ := Set.mem_iUnion.mp hxB
    have h1 := hr₂ u huK ((g₀ ^ (-k)) • y) (hM_inv (g₀ ^ (-k)) y hyM)
    have h2 : dist u ((g₀ ^ (-k)) • y) = dist ((g₀ ^ k) • u) y := by
      have := (isometry_smul ℍ ((g₀ ^ k : Γ) : PSL(2, ℝ))).dist_eq u ((g₀ ^ (-k)) • y)
      rw [← this]; congr 1
      change (g₀ ^ k) • ((g₀ ^ (-k)) • y) = y
      rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
    rwa [← h2]
  have hM_dist_L₀ : ∀ y ∈ M, r₂ ≤ Metric.infDist y L₀ := fun y hyM ↦ by
    refine (Metric.le_infDist (Set.range_nonempty _)).mpr fun x hxL ↦ ?_
    rw [dist_comm]
    exact hB_dist_M x (hS_sub_A ((annulusProj_mem_sphere_iff h₀ τ₀ x).mpr hxL)) y hyM
  refine ⟨⟨r₂, hr₂_pos, hM_dist_L₀⟩, ?_⟩
  -- Safe open `⟨g₀⟩`-invariant neighborhood `U_safe` of `B` and its planar projection `V_safe`
  set r_safe : ℝ := min (r₁ / 3) (r₂ / 2)
  have hr_safe_pos : 0 < r_safe := lt_min (by linarith) (by linarith)
  set U_safe : Set ℍ := {z : ℍ | ∃ x ∈ B, dist z x < r_safe}
  have hU_open : IsOpen U_safe := by
    have : U_safe = ⋃ x ∈ B, ball x r_safe := by ext z; simp [U_safe, mem_ball]
    rw [this]; exact isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hU_disj_M : Disjoint U_safe M := by
    rw [Set.disjoint_left]; rintro z ⟨x, hxB, hzx⟩ hzM
    have h1 := hB_dist_M x hxB z hzM
    rw [dist_comm] at h1
    linarith [min_le_right (r₁ / 3) (r₂ / 2)]
  have hU_disj_coset : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint (γ • U_safe) U_safe := by
    intro γ hnot
    rw [Set.disjoint_left]; rintro z ⟨w, ⟨x₂, hx₂B, hwx₂⟩, rfl⟩ ⟨x₁, hx₁B, hzx₁⟩
    have h1 : γ • x₂ ∈ N_bad := by
      simp only [N_bad, mem_iUnion]
      exact ⟨QuotientGroup.mk γ, fun h ↦ hnot ((hmk_eq_c₁ γ).mp h), ⟨x₂, hx₂B, rfl⟩⟩
    have h2 : dist (γ • w) (γ • x₂) = dist w x₂ :=
      (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq w x₂
    have h3 := hB_dist_N x₁ hx₁B (γ • x₂) h1
    have htri := dist_triangle x₁ (γ • w) (γ • x₂)
    rw [dist_comm x₁ (γ • w)] at htri
    linarith [min_le_left (r₁ / 3) (r₂ / 2)]
  have hU_g₀_inv : ∀ k : ℤ, (g₀ ^ k) • U_safe = U_safe := fun k ↦ by
    ext z; simp only [Set.mem_smul_set, U_safe, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨x, hxB, hwx⟩, rfl⟩
      refine ⟨(g₀ ^ k) • x, hB_g₀_inv k ▸ ⟨x, hxB, rfl⟩, ?_⟩
      change dist (((g₀ ^ k : Γ) : PSL(2, ℝ)) • w) (((g₀ ^ k : Γ) : PSL(2, ℝ)) • x) < r_safe
      rwa [(isometry_smul ℍ ((g₀ ^ k : Γ) : PSL(2, ℝ))).dist_eq]
    · rintro ⟨x, hxB, hzx⟩
      refine ⟨(g₀ ^ (-k)) • z, ⟨(g₀ ^ (-k)) • x, hB_g₀_inv (-k) ▸ ⟨x, hxB, rfl⟩, ?_⟩,
        by rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]⟩
      change dist (((g₀ ^ (-k) : Γ) : PSL(2, ℝ)) • z) (((g₀ ^ (-k) : Γ) : PSL(2, ℝ)) • x) < r_safe
      rwa [(isometry_smul ℍ ((g₀ ^ (-k) : Γ) : PSL(2, ℝ))).dist_eq]
  set V_safe : Set ℂ := annulusProj h₀ τ₀ '' U_safe
  have hV_open : IsOpen V_safe := by
    have hcov := isCoveringMap_annulusProjSub h₀ hτ₀
    have h1 : IsOpen (annulusProjSub h₀ τ₀ '' U_safe) := hcov.isOpenMap _ hU_open
    have h2 : IsOpen (Subtype.val '' (annulusProjSub h₀ τ₀ '' U_safe)) :=
      (IsOpen.isOpenEmbedding_subtypeVal isClosed_singleton.isOpen_compl).isOpenMap _ h1
    simpa [V_safe, Set.image_image, annulusProj_def] using h2
  have hpre_V : annulusProj h₀ τ₀ ⁻¹' V_safe = U_safe := by
    ext z; constructor
    · rintro ⟨w, hwU, hwz⟩
      obtain ⟨k, hk⟩ := (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ z w).mp hwz.symm
      rw [hk, ← hU_g₀_inv k]; exact ⟨w, hwU, rfl⟩
    · intro hzU; exact ⟨z, hzU, rfl⟩
  have h0_notV : (0 : ℂ) ∉ V_safe := by
    rintro ⟨z, _, hz0⟩; exact annulusProj_ne_zero h₀ τ₀ z hz0
  have hA_sub_V : A ⊆ V_safe := fun w hwA ↦ by
    have hw_ne : w ≠ 0 := fun h0 ↦ hwA.2 (h0 ▸ h0_in_J)
    obtain ⟨z, rfl⟩ := annulusProj_surjective h₀ hτ₀ w hw_ne
    exact ⟨z, ⟨z, hwA, by simpa using hr_safe_pos⟩, rfl⟩
  -- Invoke the planar inner-Jordan annulus thickening and shift isotopy from `CuffAnnulus`
  obtain ⟨A_ext, Φ_ℂ, hAext_comp, hAext_sub_V, h0_not_Aext, hA_sub_Aext, hΦ_ℂ_out, hΦ_ℂ_in,
      hΦ_ℂ_J⟩ :=
    exists_ambientIsotopy_complex_innerJordan_to_sphere E hJ_ball hV_open h0_notV hA_sub_V
  have hΦ_ℂ_0 : ∀ t : I, Φ_ℂ.toContinuousMap (t, 0) = 0 := fun t ↦ hΦ_ℂ_out t h0_not_Aext
  -- Lift `Φ_ℂ` to `ℍ` along `annulusProj h₀ τ₀`
  let Φ_lift : TauCeti.AmbientIsotopy ℍ := liftAnnulusAmbientIsotopy h₀ hτ₀ Φ_ℂ hΦ_ℂ_0
  set B_ext : Set ℍ := annulusProj h₀ τ₀ ⁻¹' A_ext
  have hBext_sub_U : B_ext ⊆ U_safe := (preimage_mono hAext_sub_V).trans hpre_V.subset
  have hBext_closed : IsClosed B_ext := hAext_comp.isClosed.preimage (continuous_annulusProj h₀ hτ₀)
  have hBext_collar : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ B_ext ⊆ {z : ℍ | Metric.infDist z L₀ ≤ R₀} := by
    have hne_Aext : A_ext.Nonempty := ⟨1, hA_sub_Aext (hS_sub_A (by simp))⟩
    obtain ⟨wmax, _, hwmax⟩ := hAext_comp.exists_isMaxOn hne_Aext continuous_norm.continuousOn
    obtain ⟨wmin, hwmin_mem, hwmin⟩ :=
      hAext_comp.exists_isMinOn hne_Aext continuous_norm.continuousOn
    have hwmin_pos : 0 < ‖wmin‖ := norm_pos_iff.mpr fun h0 ↦ h0_not_Aext (h0 ▸ hwmin_mem)
    set R₀ : ℝ := max (|Real.log ‖wmax‖|) (|Real.log ‖wmin‖|)
    refine ⟨R₀, le_trans (abs_nonneg _) (le_max_left _ _), fun z hz ↦ ?_⟩
    rcases hp : (fermiCoord h₀).symm z with ⟨t, r⟩
    have hzeq : fermiCoord h₀ (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have hn : Real.exp r = ‖annulusProj h₀ τ₀ z‖ := by
      rw [← hzeq, norm_annulusProj_fermiCoord]
    have hr_le : r ≤ Real.log ‖wmax‖ := by
      rw [← Real.log_exp r, hn]; exact Real.log_le_log (hn ▸ Real.exp_pos r) (hwmax hz)
    have hr_ge : Real.log ‖wmin‖ ≤ r := by
      rw [← Real.log_exp r, hn]; exact Real.log_le_log hwmin_pos (hwmin hz)
    change Metric.infDist z L₀ ≤ R₀
    rw [← hzeq, infDist_fermiCoord_range_geodesicLine, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log ‖wmin‖),
        le_max_right |Real.log ‖wmax‖| |Real.log ‖wmin‖|],
      by linarith [le_abs_self (Real.log ‖wmax‖),
        le_max_left |Real.log ‖wmax‖| |Real.log ‖wmin‖|]⟩
  obtain ⟨R₀, _, hBext_col⟩ := hBext_collar
  set K_ext : Set ℍ := B_ext ∩ fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-R₀) R₀)
  have hKext_comp : IsCompact K_ext :=
    ((isCompact_Icc.prod isCompact_Icc).image (fermiCoord h₀).continuous).inter_left hBext_closed
  have hBext_g₀_inv : ∀ k : ℤ, (g₀ ^ k) • B_ext = B_ext := fun k ↦ by
    ext z; simp only [Set.mem_smul_set, B_ext, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [(annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ ((g₀ ^ k) • w) w).mpr ⟨k, rfl⟩]
    · intro hz
      refine ⟨(g₀ ^ (-k)) • z, ?_,
        by rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]⟩
      rwa [(annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ ((g₀ ^ (-k)) • z) z).mpr ⟨-k, rfl⟩]
  have hBext_cov : B_ext = ⋃ k : ℤ, (g₀ ^ k) • K_ext := by
    ext z; constructor
    · intro hzB
      have hz_col : z ∈ ⋃ k : ℤ, (g₀ ^ k) • (fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-R₀) R₀)) :=
        (closedCollar_cov h₀ hτ₀ g₀ hg₀ R₀) ▸ hBext_col hzB
      obtain ⟨k, u, hu, rfl⟩ := Set.mem_iUnion.mp hz_col
      have huB : u ∈ B_ext := by
        have h1 : (g₀ ^ (-k)) • ((g₀ ^ k) • u) ∈ (g₀ ^ (-k)) • B_ext := ⟨_, hzB, rfl⟩
        rw [hBext_g₀_inv (-k), ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h1
        exact h1
      exact Set.mem_iUnion.mpr ⟨k, u, ⟨huB, hu⟩, rfl⟩
    · intro hz
      obtain ⟨k, u, huK, rfl⟩ := Set.mem_iUnion.mp hz
      rw [← hBext_g₀_inv k]; exact ⟨u, huK.1, rfl⟩
  have hBext_disj : ∀ γ : Γ, (γ • B_ext ∩ B_ext).Nonempty → γ ∈ Subgroup.zpowers g₀ :=
    fun γ ⟨z, h1, h2⟩ ↦ by
      by_contra hnot
      exact Set.disjoint_left.mp (hU_disj_coset γ hnot)
        (Set.smul_set_mono hBext_sub_U h1) (hBext_sub_U h2)
  have hΦlift_comm : ∀ (t : I) (z : ℍ),
      Φ_lift.toContinuousMap (t, g₀ • z) = g₀ • Φ_lift.toContinuousMap (t, z) := fun t z ↦
    liftAnnulusAmbientIsotopy_comm h₀ hτ₀ g₀ hg₀ Φ_ℂ hΦ_ℂ_0 t z
  have hΦlift_fix : ∀ (t : I) (z : ℍ), z ∉ B_ext → Φ_lift.toContinuousMap (t, z) = z :=
    fun t z hz ↦ liftAnnulusAmbientIsotopy_fix h₀ hτ₀ Φ_ℂ hΦ_ℂ_0 (fun s ↦ hΦ_ℂ_out s hz) t
  -- Extend `Φ_lift` equivariantly across `Γ`
  let Φ : TauCeti.AmbientIsotopy ℍ :=
    stabilizedStripEquivariantIsotopy Γ g₀ hBext_closed hKext_comp hBext_cov hBext_disj
      Φ_lift hΦlift_comm hΦlift_fix
  have hΦ_final_img : Φ.finalHomeomorph '' (f '' L₀) = L₀ := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzJ : annulusProj h₀ τ₀ z ∈ J := by change z ∈ annulusProj h₀ τ₀ ⁻¹' J; rwa [hpre_J]
      have hz_Bext : z ∈ B_ext := hA_sub_Aext (hJ_sub_A hzJ)
      rw [← annulusProj_mem_sphere_iff h₀ τ₀, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply,
        stabilizedStripEquivariantIsotopy_apply_mem Γ g₀ hBext_closed hKext_comp hBext_cov
          hBext_disj Φ_lift hΦlift_comm hΦlift_fix 1 hz_Bext,
        liftAnnulusAmbientIsotopy_proj, ← TauCeti.AmbientIsotopy.final_apply,
        ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, ← hΦ_ℂ_J]
      exact ⟨annulusProj h₀ τ₀ z, hzJ, rfl⟩
    · intro hyL
      have hy_Bext : y ∈ B_ext :=
        hA_sub_Aext (hS_sub_A ((annulusProj_mem_sphere_iff h₀ τ₀ y).mpr hyL))
      set z := Φ.finalHomeomorph.symm y
      have hz_Bext : z ∈ B_ext := by
        by_contra hnot
        have hfix_z : Φ.finalHomeomorph z = z := by
          by_cases hmem : ∃ γ : Γ, z ∈ γ • B_ext
          · obtain ⟨γ, w, hwB, hzw⟩ := hmem
            dsimp only at hzw
            have hnotg₀ : γ ∉ Subgroup.zpowers g₀ := fun hg ↦ hnot <| by
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
              rw [← hzw, ← hk, ← hBext_g₀_inv k]; exact ⟨w, hwB, rfl⟩
            have h1 : Φ.finalHomeomorph (γ • w) ∈ γ • B_ext := by
              have hΦ_eq := (isEquivariantAmbientIsotopy_def Γ Φ).mp
                (stabilizedStripEquivariantIsotopy_isEquivariant Γ g₀ hBext_closed
                  hKext_comp hBext_cov hBext_disj Φ_lift hΦlift_comm hΦlift_fix) 1 γ w
              rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
                hΦ_eq]
              refine ⟨Φ.toContinuousMap (1, w), ?_, rfl⟩
              rw [stabilizedStripEquivariantIsotopy_apply_mem Γ g₀ hBext_closed hKext_comp hBext_cov
                hBext_disj Φ_lift hΦlift_comm hΦlift_fix 1 hwB]
              change annulusProj h₀ τ₀ (Φ_lift.toContinuousMap (1, w)) ∈ A_ext
              rw [liftAnnulusAmbientIsotopy_proj]
              exact hΦ_ℂ_in 1 hwB
            rw [hzw, Φ.finalHomeomorph.apply_symm_apply] at h1
            exact absurd (hBext_disj γ ⟨y, h1, hy_Bext⟩) hnotg₀
          · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
            exact stabilizedStripEquivariantIsotopy_apply_not_mem Γ g₀ hBext_closed hKext_comp
              hBext_cov hBext_disj Φ_lift hΦlift_comm hΦlift_fix 1
              (fun h ↦ hmem (Set.mem_iUnion.mp h))
        rw [Φ.finalHomeomorph.apply_symm_apply] at hfix_z
        exact hnot (hfix_z ▸ hy_Bext)
      have hz_proj : Φ_ℂ.finalHomeomorph (annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ y := by
        have h1 : Φ.toContinuousMap (1, z) = y := by
          rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
          exact Φ.finalHomeomorph.apply_symm_apply y
        rw [← h1, stabilizedStripEquivariantIsotopy_apply_mem Γ g₀ hBext_closed hKext_comp hBext_cov
            hBext_disj Φ_lift hΦlift_comm hΦlift_fix 1 hz_Bext,
          liftAnnulusAmbientIsotopy_proj, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]
      have hz_J : annulusProj h₀ τ₀ z ∈ J := by
        have hyS : annulusProj h₀ τ₀ y ∈ sphere (0 : ℂ) 1 :=
          (annulusProj_mem_sphere_iff h₀ τ₀ y).mpr hyL
        rw [← hΦ_ℂ_J] at hyS
        obtain ⟨v, hvJ, hvEq⟩ := hyS
        rwa [Φ_ℂ.finalHomeomorph.injective (hz_proj.trans hvEq.symm)]
      exact ⟨z, by rw [← hpre_J]; exact hz_J, Φ.finalHomeomorph.apply_symm_apply y⟩
  refine ⟨Φ,
    stabilizedStripEquivariantIsotopy_isEquivariant Γ g₀ hBext_closed hKext_comp hBext_cov
      hBext_disj Φ_lift hΦlift_comm hΦlift_fix,
    fun t z hzM ↦ ?_, hΦ_final_img⟩
  refine stabilizedStripEquivariantIsotopy_apply_not_mem Γ g₀ hBext_closed hKext_comp hBext_cov
    hBext_disj Φ_lift hΦlift_comm hΦlift_fix t ?_
  rw [Set.mem_iUnion]; rintro ⟨γ, u, huB, rfl⟩
  have huM : u ∈ M := by
    have := hM_inv γ⁻¹ (γ • u) hzM; rwa [inv_smul_smul] at this
  exact Set.disjoint_left.mp hU_disj_M (hBext_sub_U huB) huM

end InnerCurveCase

/-! ### 4. Main Disjoint-Cuff Straightening and Pointwise-Fixing Theorem -/

section DisjointCuff

/-- **Theorem 2 (Disjoint-cuff straightening and pointwise fixing)**: given a discrete subgroup
`Γ ≤ PSL(2, ℝ)`, a uniformly collar-separated hyperbolic axis `L₀ = Set.range (geodesicLine h₀)`
with generator `g₀ = h₀ * dilation τ₀ * h₀⁻¹ ∈ Γ` (`0 < τ₀`), a closed `Γ`-invariant union `M`
of hyperbolic geodesics disjoint from `L₀`, and a `Γ`-equivariant bounded-displacement
homeomorphism `f : ℍ ≃ₜ ℍ` fixing `M` pointwise with `∀ γ : Γ, Disjoint (f '' L₀) (γ • L₀)`,
there exists a `Γ`-equivariant ambient isotopy `Φ` fixing `M` pointwise for all `t : I` such that
`Φ.finalHomeomorph (f z) = z` for all `z ∈ L₀`. -/
theorem exists_equivariant_isotopy_fixing_geodesicLine_of_disjoint
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (g₀ : Γ)
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_closed : IsClosed M)
    (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_bdd : ∃ M₀ : ℝ, ∀ z : ℍ, dist z (f z) ≤ M₀)
    (hf_disj : ∀ γ : Γ, Disjoint (f '' Set.range (geodesicLine h₀))
      (γ • Set.range (geodesicLine h₀)))
    (hM_fix : ∀ z ∈ M, f z = z)
    (hM_geod : ∀ z ∈ M, ∃ m : PSL(2, ℝ), z ∈ Set.range (geodesicLine m) ∧
      Set.range (geodesicLine m) ⊆ M ∧
      Disjoint (Set.range (geodesicLine m)) (Set.range (geodesicLine h₀))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ Set.range (geodesicLine h₀), Φ.finalHomeomorph (f z) = z) := by
  set L₀ : Set ℍ := Set.range (geodesicLine h₀)
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  obtain ⟨E, hE0, hE_proj⟩ :=
    exists_descendToComplexHomeomorph h₀ hτ₀ g₀ hg₀ f (fun z ↦ hf_eq g₀ z) hM₀
  set J : Set ℂ := E '' sphere (0 : ℂ) 1
  have hS_jc : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) :=
    TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one
  have hJ_jc : TauCeti.IsJordanCurve J := hS_jc.image_homeomorph E
  have hJ_disj_S : Disjoint J (sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, huS, rfl⟩ hEuS
    have hu_ne : u ≠ 0 := by intro h; subst h; simp at huS
    obtain ⟨z, rfl⟩ := annulusProj_surjective h₀ hτ₀ u hu_ne
    have hzL : z ∈ L₀ := (annulusProj_mem_sphere_iff h₀ τ₀ z).mp huS
    have hfzL : f z ∈ L₀ := (annulusProj_mem_sphere_iff h₀ τ₀ (f z)).mp (hE_proj z ▸ hEuS)
    exact Set.disjoint_left.mp (hf_disj 1) ⟨z, hzL, rfl⟩ (by simpa using hfzL)
  have hJ_split : J ⊆ ball (0 : ℂ) 1 ∨ J ⊆ (closedBall (0 : ℂ) 1)ᶜ := by
    have hJ_conn : IsPreconnected J := hJ_jc.isConnected.isPreconnected
    have hcov : J ⊆ ball (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 1)ᶜ := fun w hw ↦ by
      by_cases h1 : w ∈ ball (0 : ℂ) 1
      · exact Or.inl h1
      · right; intro h2
        exact Set.disjoint_left.mp hJ_disj_S hw (by
          rw [← closedBall_sdiff_sphere] at h1
          by_contra hnotS; exact h1 ⟨h2, hnotS⟩)
    by_cases h1 : (J ∩ ball (0 : ℂ) 1).Nonempty
    · left; by_contra hnot
      obtain ⟨y, hyJ, hy_not⟩ := Set.not_subset.mp hnot
      have h2 : (J ∩ (closedBall (0 : ℂ) 1)ᶜ).Nonempty :=
        ⟨y, hyJ, (hcov hyJ).resolve_left hy_not⟩
      obtain ⟨p, _, hp1, hp2⟩ :=
        hJ_conn _ _ isOpen_ball isClosed_closedBall.isOpen_compl hcov h1 h2
      exact hp2 (ball_subset_closedBall hp1)
    · right; intro w hw
      exact (hcov hw).resolve_left fun hball ↦ h1 ⟨w, hw, hball⟩
  -- Obtain `Φ₁` carrying `f '' L₀` onto `L₀` and uniform separation `wM > 0` of `M` from `L₀`
  obtain ⟨⟨wM, hwM_pos, hM_dist⟩, Φ₁, hΦ₁_eq, hΦ₁_M, hΦ₁_img⟩ :
      (∃ wM > 0, ∀ z ∈ M, wM ≤ Metric.infDist z L₀) ∧
      ∃ Φ₁ : TauCeti.AmbientIsotopy ℍ,
        IsEquivariantAmbientIsotopy Γ Φ₁ ∧
        (∀ (t : I) (z : ℍ), z ∈ M → Φ₁.toContinuousMap (t, z) = z) ∧
        Φ₁.finalHomeomorph '' (f '' L₀) = L₀ := by
    rcases hJ_split with hJ_in | hJ_out
    · exact exists_equivariant_isotopy_image_eq_of_inner Γ h₀ hτ₀ g₀ hg₀ hδ hsep hM_closed hM_inv
        f hf_eq hM₀ hf_disj hM_fix hM_geod E hE0 hE_proj hJ_in
    · -- Outer-curve case: `J ⊆ (closedBall 0 1)ᶜ`, so `E.symm '' sphere 0 1 ⊆ ball 0 1`!
      have hfilled_J_sdiff : TauCeti.filledHull J \ J = E '' ball (0 : ℂ) 1 := by
        rw [← TauCeti.homeomorph_image_filledHull_of_jordanCurve E hS_jc,
          TauCeti.filledHull_sphere (0 : ℂ) zero_le_one,
          ← Set.image_sdiff E.injective, closedBall_sdiff_sphere]
      have h0_in_J : (0 : ℂ) ∈ TauCeti.filledHull J \ J := by
        rw [hfilled_J_sdiff]; exact ⟨0, mem_ball_self zero_lt_one, hE0⟩
      have hcb_in_J : closedBall (0 : ℂ) 1 ⊆ TauCeti.filledHull J \ J := by
        have hdisj_cb : Disjoint (closedBall (0 : ℂ) 1) J :=
          Set.disjoint_left.mpr fun x hx1 hx2 ↦ hJ_out hx2 hx1
        have hcc := (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
          (mem_closedBall_self zero_le_one) (Set.subset_compl_iff_disjoint_right.mpr hdisj_cb)
        rwa [← hJ_jc.filledHull_sdiff_eq_connectedComponentIn h0_in_J] at hcc
      have hJ_symm_ball : E.symm '' sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 := by
        rintro _ ⟨w, hwS, rfl⟩
        obtain ⟨u, huB, rfl⟩ : w ∈ E '' ball (0 : ℂ) 1 :=
          hfilled_J_sdiff ▸ hcb_in_J (sphere_subset_closedBall hwS)
        rwa [E.symm_apply_apply]
      have hf_symm_eq : ∀ (γ : Γ) (z : ℍ), f.symm (γ • z) = γ • f.symm z := fun γ z ↦
        f.injective <| by rw [f.apply_symm_apply, hf_eq, f.apply_symm_apply]
      have hM₀_symm : ∀ z : ℍ, dist z (f.symm z) ≤ M₀ := fun z ↦ by
        have := hM₀ (f.symm z); rwa [f.apply_symm_apply, dist_comm] at this
      have hf_symm_disj : ∀ γ : Γ, Disjoint (f.symm '' L₀) (γ • L₀) := fun γ ↦ by
        rw [Set.disjoint_left]; rintro _ ⟨x, hxL, rfl⟩ ⟨y, hyL, hxy⟩
        dsimp only at hxy
        have h1 : x = f (γ • y) := by rw [hxy, f.apply_symm_apply]
        have h2 : γ⁻¹ • x = f y := by rw [h1, hf_eq, inv_smul_smul]
        exact Set.disjoint_left.mp (hf_disj γ⁻¹) ⟨y, hyL, h2.symm⟩ ⟨x, hxL, rfl⟩
      have hM_fix_symm : ∀ z ∈ M, f.symm z = z := fun z hz ↦
        f.injective <| by rw [f.apply_symm_apply, hM_fix z hz]
      have hE_symm_0 : E.symm 0 = 0 := E.injective <| by rw [E.apply_symm_apply, hE0]
      have hE_symm_proj : ∀ z : ℍ, E.symm (annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ (f.symm z) :=
        fun z ↦ E.injective <| by rw [E.apply_symm_apply, hE_proj, f.apply_symm_apply]
      obtain ⟨hsepM, Ψ, hΨ_eq, hΨ_M, hΨ_img⟩ :=
        exists_equivariant_isotopy_image_eq_of_inner Γ h₀ hτ₀ g₀ hg₀ hδ hsep hM_closed hM_inv
          f.symm hf_symm_eq hM₀_symm hf_symm_disj hM_fix_symm hM_geod E.symm hE_symm_0
          hE_symm_proj hJ_symm_ball
      refine ⟨hsepM, Ψ.symm.conj f, hΨ_eq.symm.conj hf_eq, fun t z hzM ↦ ?_, ?_⟩
      · rw [TauCeti.AmbientIsotopy.conj_apply, hM_fix_symm z hzM]
        have h1 := Ψ.symm_apply_apply_slice t z
        rw [hΨ_M t z hzM] at h1
        rw [h1, hM_fix z hzM]
      · ext y
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj]
        simp only [mem_image, TauCeti.AmbientIsotopy.finalHomeomorph_symm]
        constructor
        · rintro ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
          have hx_in : x ∈ Ψ.finalHomeomorph '' (f.symm '' L₀) := hΨ_img.symm ▸ hxL
          obtain ⟨_, ⟨u, huL, rfl⟩, hux⟩ := hx_in
          rw [← hux, Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply,
            f.symm_apply_apply, Ψ.finalHomeomorph.symm_apply_apply, f.apply_symm_apply]
          exact huL
        · intro hyL
          have hmem : Ψ.finalHomeomorph (f.symm y) ∈ L₀ := by
            change Ψ.finalHomeomorph (f.symm y) ∈ Set.range (geodesicLine h₀)
            rw [← hΨ_img]; exact ⟨f.symm y, ⟨y, hyL, rfl⟩, rfl⟩
          refine ⟨f (Ψ.finalHomeomorph (f.symm y)), ⟨Ψ.finalHomeomorph (f.symm y), hmem, rfl⟩, ?_⟩
          rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply,
            f.symm_apply_apply, Ψ.finalHomeomorph.symm_apply_apply, f.apply_symm_apply]
  -- Compose with Theorem 1 to fix `L₀` pointwise
  let f₁ : ℍ ≃ₜ ℍ := f.trans Φ₁.finalHomeomorph
  have hf₁_eq : ∀ (γ : Γ) (z : ℍ), f₁ (γ • z) = γ • f₁ z := fun γ z ↦ by
    change Φ₁.finalHomeomorph (f (γ • z)) = γ • Φ₁.finalHomeomorph (f z)
    rw [hf_eq, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def Γ Φ₁).mp hΦ₁_eq 1 γ (f z),
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hf₁_img : f₁ '' L₀ = L₀ := by
    change (Φ₁.finalHomeomorph ∘ f) '' L₀ = L₀
    rw [Set.image_comp, hΦ₁_img]
  obtain ⟨Φ₂, hΦ₂_eq, hΦ₂_M, hΦ₂_fix⟩ :=
    exists_equivariant_isotopy_fixing_geodesicLine_of_image_eq Γ h₀ hτ₀ g₀ hg₀ hδ hsep hM_inv
      hwM_pos hM_dist f₁ hf₁_eq hf₁_img
  refine ⟨Φ₁.trans Φ₂, hΦ₁_eq.trans hΦ₂_eq, fun t z hzM ↦ ?_, fun z hzL ↦ ?_⟩
  · rw [TauCeti.AmbientIsotopy.trans_apply, hΦ₁_M t z hzM, hΦ₂_M t z hzM]
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
    exact hΦ₂_fix z hzL

end DisjointCuff

end TauCeti.UpperHalfPlane

end
