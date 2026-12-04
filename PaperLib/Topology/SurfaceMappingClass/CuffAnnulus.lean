module

public import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
public import PaperLib.Topology.SurfaceMappingClass.KleinDisk
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Topology.SurfaceMappingClass.PlanarAnnulus
import PaperLib.Topology.SurfaceMappingClass.PlanarBigon
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod

/-!
# Annular Covering Projection, Isotopy Lifting, and Planar Inner-Jordan Annulus Shift

Annular covering and planar annulus-isotopy infrastructure for `CuffDisjoint`:
- `zpow_smul_fermiCoord`, `closedCollar_cov`, `exists_pos_le_dist_of_isCompact_isClosed_disjoint`:
  Fermi translation, collar covering, and compact-closed metric separation.
- `annulusProj`, `annulusProjSub`, `isCoveringMap_annulusProjSub`, `annulusProj_eq_iff`,
  `annulusProj_mem_sphere_iff`: annular covering map `ℍ → ℂ \ {0}` with deck group `⟨g₀⟩`.
- `liftAnnulusAmbientIsotopy`: covering-space lift of an ambient isotopy of `ℂ` fixing `0`.
- `exists_descendToComplexHomeomorph`: descends a `⟨g₀⟩`-equivariant bounded-displacement
  homeomorphism of `ℍ` to a global homeomorphism `E : ℂ ≃ₜ ℂ` fixing `0`.
- `exists_ambientIsotopy_complex_innerJordan_to_sphere`: thickens the compact annulus between
  `E '' sphere 0 1 ⊆ ball 0 1` and `sphere 0 1` inside an open neighborhood `V_safe ⊆ ℂ \ {0}`
  and constructs an ambient isotopy of `ℂ` carrying `E '' sphere 0 1` onto `sphere 0 1`.
-/

public section

open scoped UpperHalfPlane Real unitInterval MatrixGroups Pointwise
open Set Function Filter Metric Topology UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation)

namespace TauCeti.UpperHalfPlane

/-! ### 1. Fermi Translation, Collar Covering, and Metric Separation -/

section CollarHelpers

private lemma norm_exp_mul_circle (r : ℝ) (ζ : Circle) :
    ‖(Real.exp r : ℂ) * (ζ : ℂ)‖ = Real.exp r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
    Circle.norm_coe, mul_one]

/-- Iterated action of `g₀ = h₀ * dilation τ₀ * h₀⁻¹` shifts the first Fermi coordinate by
`k * τ₀`. -/
theorem zpow_smul_fermiCoord (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (g₀ : PSL(2, ℝ))
    (hg₀ : g₀ = h₀ * ↑(dilation τ₀) * h₀⁻¹) (k : ℤ) (t r : ℝ) :
    (g₀ ^ k) • fermiCoord h₀ (t, r) = fermiCoord h₀ (t + k * τ₀, r) := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_smul, hg₀, ← fermiCoord_add_fst, ← hg₀, ih]
    congr 1; push_cast; ring_nf
  | pred n ih =>
    have hinv : g₀⁻¹ • fermiCoord h₀ (t, r) = fermiCoord h₀ (t - τ₀, r) := by
      have h := fermiCoord_add_fst h₀ (t - τ₀) τ₀ r
      rw [sub_add_cancel, ← hg₀] at h
      simpa only [inv_smul_smul] using congrArg (g₀⁻¹ • ·) h
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]
    congr 1; push_cast; ring_nf

/-- A closed `w`-collar around `geodesicLine h₀` is covered by the `⟨g₀⟩`-translates of the
compact rectangle `fermiCoord h₀ '' ([0, τ₀] × [-w, w])`. -/
theorem closedCollar_cov (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {Γ : Subgroup PSL(2, ℝ)} (g₀ : Γ) (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    (w : ℝ) :
    {z : ℍ | Metric.infDist z (Set.range (geodesicLine h₀)) ≤ w} =
      ⋃ k : ℤ, (g₀ ^ k) • (fermiCoord h₀ '' (Icc 0 τ₀ ×ˢ Icc (-w) w)) := by
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hz
    rcases hp : (fermiCoord h₀).symm z with ⟨t, r⟩
    have hz_eq : fermiCoord h₀ (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    rw [← hz_eq, infDist_fermiCoord_range_geodesicLine, abs_le] at hz
    set k : ℤ := ⌊t / τ₀⌋
    have hk_le : (k : ℝ) * τ₀ ≤ t := (le_div_iff₀ hτ₀).mp (Int.floor_le (t / τ₀))
    have ht_lt : t < ((k : ℝ) + 1) * τ₀ := (div_lt_iff₀ hτ₀).mp (Int.lt_floor_add_one (t / τ₀))
    refine ⟨k, fermiCoord h₀ (t - k * τ₀, r), ⟨(t - k * τ₀, r),
      ⟨⟨by linarith, by linarith⟩, hz⟩, rfl⟩, ?_⟩
    change ((g₀ : PSL(2, ℝ)) ^ k) • fermiCoord h₀ (t - k * τ₀, r) = z
    rw [zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, sub_add_cancel, hz_eq]
  · rintro ⟨k, u, ⟨⟨t, r⟩, ⟨_, hr⟩, rfl⟩, rfl⟩
    change Metric.infDist (((g₀ : PSL(2, ℝ)) ^ k) • fermiCoord h₀ (t, r)) _ ≤ w
    rw [zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, infDist_fermiCoord_range_geodesicLine, abs_le]
    exact hr

/-- Any disjoint compact set `K` and closed set `S` in a metric space are separated by a uniform
positive distance `r > 0`. -/
theorem exists_pos_le_dist_of_isCompact_isClosed_disjoint {X : Type*} [MetricSpace X]
    {K S : Set X} (hK : IsCompact K) (hS : IsClosed S) (hdisj : Disjoint K S) :
    ∃ r > 0, ∀ x ∈ K, ∀ y ∈ S, r ≤ dist x y := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, zero_lt_one, fun _ _ _ hy ↦ hy.elim⟩
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt S).continuousOn
  have hpos : 0 < Metric.infDist x₀ S :=
    (hS.notMem_iff_infDist_pos hSne).mp (Set.disjoint_left.mp hdisj hx₀K)
  exact ⟨Metric.infDist x₀ S, hpos, fun x hxK y hyS ↦
    (hx₀min hxK).trans (Metric.infDist_le_dist_of_mem hyS)⟩

end CollarHelpers

/-! ### 2. Annular Covering Projection and Covering-Space Isotopy Lifting -/

section AnnulusProjection

private noncomputable def polarHomeo : (Circle × ℝ) ≃ₜ {w : ℂ // w ≠ 0} where
  toFun p := ⟨(Real.exp p.2 : ℂ) * (p.1 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos p.2).ne') (Circle.coe_ne_zero p.1)⟩
  invFun w := (⟨‖w.1‖⁻¹ • w.1, by
      simp [Submonoid.unitSphere, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.2)]⟩,
    Real.log ‖w.1‖)
  left_inv := fun ⟨ζ, r⟩ ↦ by
    have hnorm := norm_exp_mul_circle r ζ
    refine Prod.ext (Subtype.ext ?_) (by simp)
    change (‖(Real.exp r : ℂ) * (ζ : ℂ)‖⁻¹ : ℝ) • ((Real.exp r : ℂ) * (ζ : ℂ)) = (ζ : ℂ)
    rw [hnorm, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'), one_mul]
  right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    change (Real.exp (Real.log ‖w‖) : ℂ) * ((‖w‖⁻¹ : ℝ) • w) = w
    rw [Real.exp_log hpos, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
  continuous_toFun := ((Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp continuous_snd)).mul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  continuous_invFun := by
    have hne : ∀ w : {w : ℂ // w ≠ 0}, ‖w.1‖ ≠ 0 := fun w ↦ norm_ne_zero_iff.mpr w.2
    refine Continuous.prodMk ?_ (continuous_iff_continuousAt.mpr fun w ↦
      ContinuousAt.log (continuous_norm.comp continuous_subtype_val).continuousAt (hne w))
    exact (((continuous_norm.comp continuous_subtype_val).inv₀ hne).smul
      continuous_subtype_val).subtype_mk _

/-- Annular covering projection from `ℍ` to `{w : ℂ // w ≠ 0}` about `geodesicLine h₀` with
period `τ₀`, sending `fermiCoord h₀ (t, r)` to `exp r · exp (2πi t / τ₀)`. -/
noncomputable def annulusProjSub (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (z : ℍ) : {w : ℂ // w ≠ 0} :=
  let p := (fermiCoord h₀).symm z
  polarHomeo (Circle.exp (2 * π * (p.1 / τ₀)), p.2)

/-- Complex-valued annular covering projection `ℍ → ℂ` about `geodesicLine h₀` with period `τ₀`. -/
noncomputable def annulusProj (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (z : ℍ) : ℂ :=
  (annulusProjSub h₀ τ₀ z).1

/-- Unfolding lemma for `annulusProj` in terms of `annulusProjSub`. -/
theorem annulusProj_def (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (z : ℍ) :
    annulusProj h₀ τ₀ z = (annulusProjSub h₀ τ₀ z).1 := by
  unfold annulusProj; rfl

/-- Evaluation of `annulusProj` in Fermi coordinates. -/
@[simp]
theorem annulusProj_fermiCoord (h₀ : PSL(2, ℝ)) (τ₀ t r : ℝ) :
    annulusProj h₀ τ₀ (fermiCoord h₀ (t, r)) =
      (Real.exp r : ℂ) * (Circle.exp (2 * π * (t / τ₀)) : ℂ) := by
  simp [annulusProj, annulusProjSub, polarHomeo]

/-- Norm of `annulusProj` in Fermi coordinates equals `exp r`. -/
theorem norm_annulusProj_fermiCoord (h₀ : PSL(2, ℝ)) (τ₀ t r : ℝ) :
    ‖annulusProj h₀ τ₀ (fermiCoord h₀ (t, r))‖ = Real.exp r := by
  rw [annulusProj_fermiCoord, norm_exp_mul_circle]

/-- Norm of `annulusProj` equals `exp ((fermiCoord h₀).symm z).2`. -/
theorem norm_annulusProj (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (z : ℍ) :
    ‖annulusProj h₀ τ₀ z‖ = Real.exp ((fermiCoord h₀).symm z).2 := by
  rcases hp : (fermiCoord h₀).symm z with ⟨t, r⟩
  have hzeq : fermiCoord h₀ (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, norm_annulusProj_fermiCoord]

/-- `annulusProj` never takes the value `0`. -/
@[simp]
theorem annulusProj_ne_zero (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (z : ℍ) :
    annulusProj h₀ τ₀ z ≠ 0 := (annulusProjSub h₀ τ₀ z).2

/-- `annulusProjSub h₀ τ₀` is a covering map onto `{w : ℂ // w ≠ 0}` whenever `0 < τ₀`. -/
theorem isCoveringMap_annulusProjSub (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    IsCoveringMap (annulusProjSub h₀ τ₀) := by
  let a : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 * π / τ₀) (div_ne_zero (by positivity) hτ₀.ne')
  have h1 : IsCoveringMap (Circle.exp ∘ a) := Circle.isCoveringMap_exp.comp_homeomorph a
  have h2 : IsCoveringMap (Prod.map (Circle.exp ∘ a) id) := h1.prodMap (IsCoveringMap.id (X := ℝ))
  have h3 : IsCoveringMap (polarHomeo ∘ Prod.map (Circle.exp ∘ a) id ∘ (fermiCoord h₀).symm) :=
    (h2.comp_homeomorph (fermiCoord h₀).symm).homeomorph_comp polarHomeo
  convert h3 using 1
  ext z
  simp only [annulusProjSub, Function.comp_apply, a]
  apply congrArg (fun p ↦ (polarHomeo p).1)
  refine Prod.ext (congrArg Circle.exp ?_) rfl
  change 2 * π * (((fermiCoord h₀).symm z).1 / τ₀) = 2 * π / τ₀ * ((fermiCoord h₀).symm z).1
  ring

/-- `annulusProj h₀ τ₀ : ℍ → ℂ` is continuous. -/
theorem continuous_annulusProj (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    Continuous (annulusProj h₀ τ₀) :=
  continuous_subtype_val.comp (isCoveringMap_annulusProjSub h₀ hτ₀).continuous

/-- `annulusProj h₀ τ₀` surjects onto `ℂ \ {0}`. -/
theorem annulusProj_surjective (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∀ w : ℂ, w ≠ 0 → ∃ z : ℍ, annulusProj h₀ τ₀ z = w := fun w hw ↦ by
  rcases hp : polarHomeo.symm ⟨w, hw⟩ with ⟨ζ, r⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ζ
  refine ⟨fermiCoord h₀ (θ * τ₀ / (2 * π), r), ?_⟩
  have harg : 2 * π * (θ * τ₀ / (2 * π) / τ₀) = θ := by
    field_simp [Real.pi_ne_zero, hτ₀.ne']
  have h1 : annulusProjSub h₀ τ₀ (fermiCoord h₀ (θ * τ₀ / (2 * π), r)) = polarHomeo (ζ, r) := by
    simp [annulusProjSub, harg, hθ]
  rw [annulusProj_def, h1, ← hp, polarHomeo.apply_symm_apply]

/-- Two points in `ℍ` have the same `annulusProj` image iff they lie in the same
`⟨h₀ * dilation τ₀ * h₀⁻¹⟩`-orbit. -/
theorem annulusProj_eq_iff (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (g₀ : PSL(2, ℝ))
    (hg₀ : g₀ = h₀ * ↑(dilation τ₀) * h₀⁻¹) (z₁ z₂ : ℍ) :
    annulusProj h₀ τ₀ z₁ = annulusProj h₀ τ₀ z₂ ↔ ∃ k : ℤ, z₁ = (g₀ ^ k) • z₂ := by
  rcases hp1 : (fermiCoord h₀).symm z₁ with ⟨t₁, r₁⟩
  have hz1 : fermiCoord h₀ (t₁, r₁) = z₁ := by rw [← hp1, Homeomorph.apply_symm_apply]
  rcases hp2 : (fermiCoord h₀).symm z₂ with ⟨t₂, r₂⟩
  have hz2 : fermiCoord h₀ (t₂, r₂) = z₂ := by rw [← hp2, Homeomorph.apply_symm_apply]
  rw [← hz1, ← hz2]
  constructor
  · intro heq
    have hsub : annulusProjSub h₀ τ₀ (fermiCoord h₀ (t₁, r₁)) =
        annulusProjSub h₀ τ₀ (fermiCoord h₀ (t₂, r₂)) := Subtype.ext heq
    have hpair := polarHomeo.injective hsub
    simp only [Homeomorph.symm_apply_apply] at hpair
    have hr : r₁ = r₂ := (Prod.mk.inj hpair).2
    have hcirc : Circle.exp (2 * π * (t₁ / τ₀)) = Circle.exp (2 * π * (t₂ / τ₀)) :=
      (Prod.mk.inj hpair).1
    have hsub1 : Circle.exp (2 * π * (t₁ / τ₀) - 2 * π * (t₂ / τ₀)) = 1 := by
      rw [Circle.exp_sub, hcirc, div_self']
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hsub1
    refine ⟨k, ?_⟩
    rw [zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, hr]
    congr 1; refine Prod.ext ?_ rfl
    have h2pi : (2 : ℝ) * π ≠ 0 := by positivity
    have hdiv : (t₁ - t₂) / τ₀ = k := mul_left_cancel₀ h2pi <| by
      calc 2 * π * ((t₁ - t₂) / τ₀) = 2 * π * (t₁ / τ₀) - 2 * π * (t₂ / τ₀) := by ring
        _ = ↑k * (2 * π) := hk
        _ = 2 * π * ↑k := by ring
    linarith [(div_eq_iff hτ₀.ne').mp hdiv]
  · rintro ⟨k, hk⟩
    rw [hk, zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, annulusProj_fermiCoord, annulusProj_fermiCoord]
    congr 1; apply congrArg Subtype.val
    rw [show 2 * π * ((t₂ + k * τ₀) / τ₀) = 2 * π * (t₂ / τ₀) + k * (2 * π) by
      field_simp [hτ₀.ne'], Circle.exp_add, Circle.exp_eq_one.mpr ⟨k, rfl⟩, mul_one]

/-- `annulusProj h₀ τ₀` is invariant under `g₀ = h₀ * dilation τ₀ * h₀⁻¹`. -/
theorem annulusProj_smul_g₀ (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (g₀ : PSL(2, ℝ))
    (hg₀ : g₀ = h₀ * ↑(dilation τ₀) * h₀⁻¹) (z : ℍ) :
    annulusProj h₀ τ₀ (g₀ • z) = annulusProj h₀ τ₀ z :=
  (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ (g₀ • z) z).mpr ⟨1, by simp⟩

/-- The preimage of the unit circle `sphere (0 : ℂ) 1` under `annulusProj h₀ τ₀` is
`Set.range (geodesicLine h₀)`. -/
theorem annulusProj_mem_sphere_iff (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (z : ℍ) :
    annulusProj h₀ τ₀ z ∈ sphere (0 : ℂ) 1 ↔ z ∈ Set.range (geodesicLine h₀) := by
  rw [mem_sphere_zero_iff_norm, norm_annulusProj, Real.exp_eq_one_iff]
  rcases hp : (fermiCoord h₀).symm z with ⟨t, r⟩
  have hzeq : fermiCoord h₀ (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  constructor
  · intro hr; subst hr; exact ⟨t, by rw [← fermiCoord_zero_snd, hzeq]⟩
  · rintro ⟨s, rfl⟩
    have : (fermiCoord h₀).symm (geodesicLine h₀ s) = (s, 0) := by
      rw [← fermiCoord_zero_snd, Homeomorph.symm_apply_apply]
    rw [this] at hp; exact (Prod.mk.inj hp).2.symm

private lemma ambientIsotopy_ne_zero_of_fix_zero (Φ : TauCeti.AmbientIsotopy ℂ)
    (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0) (s : I) {w : ℂ} (hw : w ≠ 0) :
    Φ.toContinuousMap (s, w) ≠ 0 := fun heq ↦ by
  have h1 := Φ.symm_apply_apply_slice s w
  have h0_symm : Φ.symm.toContinuousMap (s, 0) = 0 := by
    have := Φ.symm_apply_apply_slice s 0; rwa [h0 s] at this
  rw [heq, h0_symm] at h1; exact hw h1.symm

private noncomputable def liftAnnulusHomotopy (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0) : C(I × ℍ, ℍ) :=
  (isCoveringMap_annulusProjSub h₀ hτ₀).liftHomotopy
    { toFun := fun q ↦ ⟨Φ.toContinuousMap (q.1, annulusProj h₀ τ₀ q.2),
        ambientIsotopy_ne_zero_of_fix_zero Φ h0 q.1 (annulusProj_ne_zero h₀ τ₀ q.2)⟩
      continuous_toFun := (Φ.continuous.comp (continuous_fst.prodMk
        ((continuous_annulusProj h₀ hτ₀).comp continuous_snd))).subtype_mk _ }
    (ContinuousMap.id ℍ) (fun _ ↦ Subtype.ext (Φ.map_zero_left _))

private lemma liftAnnulusHomotopy_proj (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0) (s : I) (z : ℍ) :
    annulusProj h₀ τ₀ (liftAnnulusHomotopy h₀ hτ₀ Φ h0 (s, z)) =
      Φ.toContinuousMap (s, annulusProj h₀ τ₀ z) :=
  congrArg Subtype.val
    (congrFun ((isCoveringMap_annulusProjSub h₀ hτ₀).liftHomotopy_lifts _ _ _) (s, z))

private lemma liftAnnulusHomotopy_zero (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0) (z : ℍ) :
    liftAnnulusHomotopy h₀ hτ₀ Φ h0 (0, z) = z :=
  (isCoveringMap_annulusProjSub h₀ hτ₀).liftHomotopy_zero _ _ _ z

/-- Lift an ambient isotopy `Φ` of `ℂ` fixing `0` along `annulusProj h₀ τ₀` to an ambient isotopy
of `ℍ`. -/
noncomputable def liftAnnulusAmbientIsotopy (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0) :
    TauCeti.AmbientIsotopy ℍ := by
  have hcov := isCoveringMap_annulusProjSub h₀ hτ₀
  have h0_symm : ∀ s : I, Φ.symm.toContinuousMap (s, 0) = 0 := fun s ↦ by
    have := Φ.symm_apply_apply_slice s 0; rwa [h0 s] at this
  let L := liftAnnulusHomotopy h₀ hτ₀ Φ h0
  let Linv := liftAnnulusHomotopy h₀ hτ₀ Φ.symm h0_symm
  let totalH : (I × ℍ) ≃ₜ (I × ℍ) :=
    { toFun := fun q ↦ (q.1, L q)
      invFun := fun q ↦ (q.1, Linv q)
      left_inv := fun ⟨s, z⟩ ↦ Prod.ext rfl <| by
        have hcomp : annulusProjSub h₀ τ₀ ∘ (fun t : I ↦ Linv (t, L (t, z))) =
            annulusProjSub h₀ τ₀ ∘ (fun _ : I ↦ z) := funext fun t ↦ Subtype.ext <| by
          change annulusProj h₀ τ₀ (Linv (t, L (t, z))) = annulusProj h₀ τ₀ z
          rw [liftAnnulusHomotopy_proj, liftAnnulusHomotopy_proj, Φ.symm_apply_apply_slice]
        exact congrFun (hcov.eq_of_comp_eq (Linv.continuous.comp (continuous_id.prodMk
          (L.continuous.comp (continuous_id.prodMk continuous_const)))) continuous_const hcomp 0
          (by dsimp only [Function.comp_apply, id_eq]
              rw [liftAnnulusHomotopy_zero, liftAnnulusHomotopy_zero])) s
      right_inv := fun ⟨s, z⟩ ↦ Prod.ext rfl <| by
        have hcomp : annulusProjSub h₀ τ₀ ∘ (fun t : I ↦ L (t, Linv (t, z))) =
            annulusProjSub h₀ τ₀ ∘ (fun _ : I ↦ z) := funext fun t ↦ Subtype.ext <| by
          change annulusProj h₀ τ₀ (L (t, Linv (t, z))) = annulusProj h₀ τ₀ z
          rw [liftAnnulusHomotopy_proj, liftAnnulusHomotopy_proj, Φ.apply_symm_apply_slice]
        exact congrFun (hcov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk
          (Linv.continuous.comp (continuous_id.prodMk continuous_const)))) continuous_const hcomp 0
          (by dsimp only [Function.comp_apply, id_eq]
              rw [liftAnnulusHomotopy_zero, liftAnnulusHomotopy_zero])) s
      continuous_toFun := continuous_fst.prodMk L.continuous
      continuous_invFun := continuous_fst.prodMk Linv.continuous }
  exact { toContinuousMap := L, isHomeomorph_total' := totalH.isHomeomorph,
          map_zero_left' := liftAnnulusHomotopy_zero h₀ hτ₀ Φ h0 }

/-- `liftAnnulusAmbientIsotopy` projects under `annulusProj h₀ τ₀` to `Φ`. -/
@[simp]
theorem liftAnnulusAmbientIsotopy_proj (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0)
    (s : I) (z : ℍ) :
    annulusProj h₀ τ₀ ((liftAnnulusAmbientIsotopy h₀ hτ₀ Φ h0).toContinuousMap (s, z)) =
      Φ.toContinuousMap (s, annulusProj h₀ τ₀ z) :=
  liftAnnulusHomotopy_proj h₀ hτ₀ Φ h0 s z

/-- `liftAnnulusAmbientIsotopy` commutes with the deck generator `g₀ = h₀ * dilation τ₀ * h₀⁻¹`. -/
theorem liftAnnulusAmbientIsotopy_comm (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (g₀ : PSL(2, ℝ)) (hg₀ : g₀ = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0)
    (s : I) (z : ℍ) :
    (liftAnnulusAmbientIsotopy h₀ hτ₀ Φ h0).toContinuousMap (s, g₀ • z) =
      g₀ • (liftAnnulusAmbientIsotopy h₀ hτ₀ Φ h0).toContinuousMap (s, z) := by
  set Ψ := liftAnnulusAmbientIsotopy h₀ hτ₀ Φ h0
  have hcov := isCoveringMap_annulusProjSub h₀ hτ₀
  have hcomp : annulusProjSub h₀ τ₀ ∘ (fun t : I ↦ Ψ.toContinuousMap (t, g₀ • z)) =
      annulusProjSub h₀ τ₀ ∘ (fun t : I ↦ g₀ • Ψ.toContinuousMap (t, z)) := funext fun t ↦
    Subtype.ext <| by
      change annulusProj h₀ τ₀ (Ψ.toContinuousMap (t, g₀ • z)) =
        annulusProj h₀ τ₀ (g₀ • Ψ.toContinuousMap (t, z))
      rw [liftAnnulusAmbientIsotopy_proj, annulusProj_smul_g₀ h₀ hτ₀ g₀ hg₀,
        annulusProj_smul_g₀ h₀ hτ₀ g₀ hg₀, liftAnnulusAmbientIsotopy_proj]
  exact congrFun (hcov.eq_of_comp_eq
    (Ψ.continuous.comp (continuous_id.prodMk continuous_const))
    ((isometry_smul ℍ g₀).continuous.comp
      (Ψ.continuous.comp (continuous_id.prodMk continuous_const)))
    hcomp 0 (by simp [Ψ.map_zero_left])) s

/-- If `Φ` fixes `annulusProj h₀ τ₀ z` for all `s : I`, then `liftAnnulusAmbientIsotopy` fixes `z`
for all `s : I`. -/
theorem liftAnnulusAmbientIsotopy_fix (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (Φ : TauCeti.AmbientIsotopy ℂ) (h0 : ∀ s : I, Φ.toContinuousMap (s, 0) = 0)
    {z : ℍ} (hz : ∀ s : I, Φ.toContinuousMap (s, annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ z)
    (s : I) :
    (liftAnnulusAmbientIsotopy h₀ hτ₀ Φ h0).toContinuousMap (s, z) = z := by
  set Ψ := liftAnnulusAmbientIsotopy h₀ hτ₀ Φ h0
  have hcov := isCoveringMap_annulusProjSub h₀ hτ₀
  have hcomp : annulusProjSub h₀ τ₀ ∘ (fun t : I ↦ Ψ.toContinuousMap (t, z)) =
      annulusProjSub h₀ τ₀ ∘ (fun _ : I ↦ z) := funext fun t ↦ Subtype.ext <| by
    change annulusProj h₀ τ₀ (Ψ.toContinuousMap (t, z)) = annulusProj h₀ τ₀ z
    rw [liftAnnulusAmbientIsotopy_proj, hz t]
  exact congrFun (hcov.eq_of_comp_eq
    (Ψ.continuous.comp (continuous_id.prodMk continuous_const))
    continuous_const hcomp 0 (Ψ.map_zero_left z)) s

end AnnulusProjection

/-! ### 3. Bounded-Displacement Descent to a Global Homeomorphism of `ℂ` -/

section ComplexDescent

private lemma fermi_snd_le_add_of_lt_neg (h₀ : PSL(2, ℝ)) (f : ℍ ≃ₜ ℍ) {M₀ : ℝ}
    (hM₀ : ∀ z : ℍ, dist z (f z) ≤ M₀) (t r : ℝ) (hr : r < -M₀) :
    ((fermiCoord h₀).symm (f (fermiCoord h₀ (t, r)))).2 ≤ r + M₀ := by
  set z := fermiCoord h₀ (t, r)
  set w := f z
  have hM0_nn : 0 ≤ M₀ := dist_nonneg.trans (hM₀ z)
  have hinf_z : Metric.infDist z (Set.range (geodesicLine h₀)) = -r := by
    rw [infDist_fermiCoord_range_geodesicLine, abs_of_neg (by linarith)]
  have hinf_diff : |Metric.infDist w (Set.range (geodesicLine h₀)) -
      Metric.infDist z (Set.range (geodesicLine h₀))| ≤ M₀ := by
    rw [abs_le]
    have h1 := Metric.infDist_le_infDist_add_dist (x := w) (y := z)
      (s := Set.range (geodesicLine h₀))
    have h2 := Metric.infDist_le_infDist_add_dist (x := z) (y := w)
      (s := Set.range (geodesicLine h₀))
    rw [dist_comm] at h1
    exact ⟨by linarith [hM₀ z], by linarith [hM₀ z]⟩
  have hseg_disj : Disjoint (geodesicSegment z w) (Set.range (geodesicLine h₀)) := by
    rw [Set.disjoint_left]
    intro p hp hpL
    obtain ⟨s, hs, rfl⟩ := (mem_geodesicSegment_iff z w p).mp hp
    have hd : dist z (geodesicLine (geodesicBetween z w) s) ≤ dist z w := by
      nth_rw 1 [← geodesicLine_geodesicBetween_zero z w]
      rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs.1]
      exact hs.2
    linarith [Metric.infDist_le_dist_of_mem (x := z) hpL, hM₀ z]
  have hseg_conn : IsPreconnected (geodesicSegment z w) :=
    (isPathConnected_geodesicSegment z w).isConnected.isPreconnected
  have hw_not_lh : w ∉ leftHalfPlane h₀ := by
    intro hw_lh
    have hz_rh : z ∈ rightHalfPlane h₀ := by
      have hnotL : z ∉ Set.range (geodesicLine h₀) := fun h ↦ by
        have := Metric.infDist_zero_of_mem h; linarith
      have hnotlh : z ∉ leftHalfPlane h₀ := by
        rw [fermiCoord_mem_leftHalfPlane_iff]; linarith
      have hsf := (mem_range_geodesicLine_iff_sideForm_eq_zero h₀ z).not.mp hnotL
      have hge : 0 ≤ sideForm h₀ z :=
        not_lt.mp ((mem_leftHalfPlane_iff_sideForm_neg h₀ z).not.mp hnotlh)
      exact (mem_rightHalfPlane_iff_sideForm_pos h₀ z).mpr (lt_of_le_of_ne hge (Ne.symm hsf))
    have hsub : geodesicSegment z w ⊆ leftHalfPlane h₀ ∪ rightHalfPlane h₀ := fun p hp ↦ by
      have hne : sideForm h₀ p ≠ 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero h₀ p).not.mp
          (Set.disjoint_left.mp hseg_disj hp)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ((mem_leftHalfPlane_iff_sideForm_neg h₀ p).mpr hlt)
      · exact Or.inr ((mem_rightHalfPlane_iff_sideForm_pos h₀ p).mpr hgt)
    have h1 : (geodesicSegment z w ∩ leftHalfPlane h₀).Nonempty :=
      ⟨w, right_mem_geodesicSegment z w, hw_lh⟩
    have h2 : (geodesicSegment z w ∩ rightHalfPlane h₀).Nonempty :=
      ⟨z, left_mem_geodesicSegment z w, hz_rh⟩
    obtain ⟨p, _, hpl, hpr⟩ := hseg_conn (leftHalfPlane h₀) (rightHalfPlane h₀)
      (isOpen_leftHalfPlane h₀) (isOpen_rightHalfPlane h₀) hsub h1 h2
    exact (mem_leftHalfPlane_iff_sideForm_neg h₀ p).mp hpl |>.not_gt
      ((mem_rightHalfPlane_iff_sideForm_pos h₀ p).mp hpr)
  rcases hpw : (fermiCoord h₀).symm w with ⟨tw, rw'⟩
  have hweq : fermiCoord h₀ (tw, rw') = w := by rw [← hpw, Homeomorph.apply_symm_apply]
  have hrw_nonpos : rw' ≤ 0 := by
    rw [← hweq, fermiCoord_mem_leftHalfPlane_iff] at hw_not_lh; exact not_lt.mp hw_not_lh
  have hinf_w : Metric.infDist w (Set.range (geodesicLine h₀)) = -rw' := by
    rw [← hweq, infDist_fermiCoord_range_geodesicLine, abs_of_nonpos hrw_nonpos]
  linarith [(abs_le.mp hinf_diff).1]

/-- Descend a `⟨g₀⟩`-equivariant bounded-displacement homeomorphism `f : ℍ ≃ₜ ℍ` through
`annulusProj h₀ τ₀` to a global homeomorphism `E : ℂ ≃ₜ ℂ` with `E 0 = 0` and
`E (annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ (f z)`. -/
theorem exists_descendToComplexHomeomorph (h₀ : PSL(2, ℝ)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (g₀ : PSL(2, ℝ)) (hg₀ : g₀ = h₀ * ↑(dilation τ₀) * h₀⁻¹) (f : ℍ ≃ₜ ℍ)
    (hf_g₀ : ∀ z : ℍ, f (g₀ • z) = g₀ • f z) {M₀ : ℝ} (hM₀ : ∀ z : ℍ, dist z (f z) ≤ M₀) :
    ∃ E : ℂ ≃ₜ ℂ, E 0 = 0 ∧ ∀ z : ℍ, E (annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ (f z) := by
  classical
  have hf_symm_g₀ : ∀ z : ℍ, f.symm (g₀ • z) = g₀ • f.symm z := fun z ↦ f.injective <| by
    rw [f.apply_symm_apply, hf_g₀, f.apply_symm_apply]
  have hM₀_symm : ∀ z : ℍ, dist z (f.symm z) ≤ M₀ := fun z ↦ by
    have := hM₀ (f.symm z); rwa [f.apply_symm_apply, dist_comm] at this
  let mkFun (h : ℍ ≃ₜ ℍ) : ℂ → ℂ := fun w ↦
    if hw : w = 0 then 0 else annulusProj h₀ τ₀ (h (annulusProj_surjective h₀ hτ₀ w hw).choose)
  have hmk_proj : ∀ (h : ℍ ≃ₜ ℍ), (∀ z, h (g₀ • z) = g₀ • h z) → ∀ z : ℍ,
      mkFun h (annulusProj h₀ τ₀ z) = annulusProj h₀ τ₀ (h z) := fun h hh z ↦ by
    have hne := annulusProj_ne_zero h₀ τ₀ z
    dsimp only [mkFun]; rw [dite_eq_right hne]
    set z' := (annulusProj_surjective h₀ hτ₀ (annulusProj h₀ τ₀ z) hne).choose
    have hz' : annulusProj h₀ τ₀ z' = annulusProj h₀ τ₀ z :=
      (annulusProj_surjective h₀ hτ₀ (annulusProj h₀ τ₀ z) hne).choose_spec
    obtain ⟨k, hk⟩ := (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ z' z).mp hz'
    have hh_zpow : ∀ (m : ℤ) (x : ℍ), h ((g₀ ^ m) • x) = (g₀ ^ m) • h x := by
      have hh_inv : ∀ x : ℍ, h (g₀⁻¹ • x) = g₀⁻¹ • h x := fun x ↦ by
        have h1 := hh (g₀⁻¹ • x); rw [smul_inv_smul] at h1
        simpa only [inv_smul_smul] using congrArg (g₀⁻¹ • ·) h1.symm
      intro m; induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih => intro x; rw [zpow_add, zpow_one, mul_smul, ih, hh, ← mul_smul]
      | pred n ih =>
        intro x; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, ih, hh_inv, ← mul_smul]
    exact (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ _ _).mpr ⟨k, by rw [hk, hh_zpow]⟩
  have hmk_cont : ∀ (h : ℍ ≃ₜ ℍ), (∀ z, h (g₀ • z) = g₀ • h z) →
      (∀ z, dist z (h z) ≤ M₀) → Continuous (mkFun h) := fun h hh hMh ↦ by
    rw [continuous_iff_continuousAt]; intro w₀
    by_cases hw₀ : w₀ = 0
    · subst hw₀
      rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨min (Real.exp (-M₀)) (ε / Real.exp M₀),
        lt_min (Real.exp_pos _) (div_pos hε (Real.exp_pos _)), fun w hw ↦ ?_⟩
      have h0 : mkFun h 0 = 0 := by dsimp [mkFun]; rw [dite_eq_left rfl]
      rw [h0, Complex.dist_eq, sub_zero]
      by_cases hw0 : w = 0
      · subst hw0; rwa [h0, norm_zero]
      · obtain ⟨z, rfl⟩ := annulusProj_surjective h₀ hτ₀ w hw0
        rw [hmk_proj h hh z]
        rcases hp : (fermiCoord h₀).symm z with ⟨t, r⟩
        have hzeq : fermiCoord h₀ (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
        have hnorm_w : ‖annulusProj h₀ τ₀ z‖ = Real.exp r := by
          rw [← hzeq, norm_annulusProj_fermiCoord]
        have hw1 : Real.exp r < Real.exp (-M₀) := by
          simpa [Complex.dist_eq, hnorm_w] using lt_of_lt_of_le hw (min_le_left _ _)
        have hw2 : Real.exp r < ε / Real.exp M₀ := by
          simpa [Complex.dist_eq, hnorm_w] using lt_of_lt_of_le hw (min_le_right _ _)
        have hle := fermi_snd_le_add_of_lt_neg h₀ h hMh t r (Real.exp_lt_exp.mp hw1)
        rw [norm_annulusProj, ← hzeq]
        calc Real.exp ((fermiCoord h₀).symm (h (fermiCoord h₀ (t, r)))).2
            ≤ Real.exp (r + M₀) := Real.exp_le_exp.mpr hle
          _ = Real.exp r * Real.exp M₀ := Real.exp_add r M₀
          _ < (ε / Real.exp M₀) * Real.exp M₀ :=
              mul_lt_mul_of_pos_right hw2 (Real.exp_pos M₀)
          _ = ε := div_mul_cancel₀ ε (Real.exp_pos M₀).ne'
    · have hcov := isCoveringMap_annulusProjSub h₀ hτ₀
      have hq : Topology.IsQuotientMap (annulusProjSub h₀ τ₀) :=
        hcov.isQuotientMap fun ⟨w, hw⟩ ↦ by
          obtain ⟨z, hz⟩ := annulusProj_surjective h₀ hτ₀ w hw
          exact ⟨z, Subtype.ext hz⟩
      have hcont_sub : Continuous (fun w : {w : ℂ // w ≠ 0} ↦ mkFun h w.1) := by
        rw [hq.continuous_iff]
        have heq : (fun w : {w : ℂ // w ≠ 0} ↦ mkFun h w.1) ∘ annulusProjSub h₀ τ₀ =
            annulusProj h₀ τ₀ ∘ h := funext fun z ↦ hmk_proj h hh z
        rw [heq]; exact (continuous_annulusProj h₀ hτ₀).comp h.continuous
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hw₀)
  refine ⟨{ toFun := mkFun f
            invFun := mkFun f.symm
            left_inv := fun w ↦ by
              by_cases hw : w = 0
              · subst hw; simp [mkFun]
              · obtain ⟨z, rfl⟩ := annulusProj_surjective h₀ hτ₀ w hw
                rw [hmk_proj f hf_g₀, hmk_proj f.symm hf_symm_g₀, f.symm_apply_apply]
            right_inv := fun w ↦ by
              by_cases hw : w = 0
              · subst hw; simp [mkFun]
              · obtain ⟨z, rfl⟩ := annulusProj_surjective h₀ hτ₀ w hw
                rw [hmk_proj f.symm hf_symm_g₀, hmk_proj f hf_g₀, f.apply_symm_apply]
            continuous_toFun := hmk_cont f hf_g₀ hM₀
            continuous_invFun := hmk_cont f.symm hf_symm_g₀ hM₀_symm },
    by simp [mkFun], hmk_proj f hf_g₀⟩

end ComplexDescent

/-! ### 4. Planar Inner-Jordan Annulus Thickening and Shift Isotopy -/

section PlanarAnnulusShift

private noncomputable def shiftFwd (t s : ℝ) : ℝ :=
  if s ≤ 0 then (1 + t) * s + t else t + (2 - t) / 2 * s

private noncomputable def shiftInv (t u : ℝ) : ℝ :=
  if u ≤ t then (u - t) / (1 + t) else 2 * (u - t) / (2 - t)

private lemma continuous_shiftFwd : Continuous (fun p : I × ℝ ↦ shiftFwd p.1 p.2) := by
  refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun ⟨t, s⟩ hs ↦ ?_
  · exact ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      continuous_snd).add (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_subtype_val.comp continuous_fst).add
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2).mul
        continuous_snd)
  · dsimp only at hs; rw [hs]; ring

private lemma continuous_shiftInv : Continuous (fun p : I × ℝ ↦ shiftInv p.1 p.2) := by
  have hne1 : ∀ p : I × ℝ, (1 : ℝ) + (p.1 : ℝ) ≠ 0 := fun p ↦ by linarith [p.1.2.1]
  have hne2 : ∀ p : I × ℝ, (2 : ℝ) - (p.1 : ℝ) ≠ 0 := fun p ↦ by linarith [p.1.2.2]
  refine Continuous.if_le ?_ ?_ continuous_snd (continuous_subtype_val.comp continuous_fst)
    fun ⟨t, u⟩ hu ↦ ?_
  · exact (continuous_snd.sub (continuous_subtype_val.comp continuous_fst)).div
      (continuous_const.add (continuous_subtype_val.comp continuous_fst)) hne1
  · exact (continuous_const.mul
      (continuous_snd.sub (continuous_subtype_val.comp continuous_fst))).div
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) hne2
  · dsimp only at hu; rw [hu, sub_self, zero_div, mul_zero, zero_div]

private lemma shiftFwd_mem_Icc (t : I) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    shiftFwd t s ∈ Icc (-1 : ℝ) 2 := by
  unfold shiftFwd; split_ifs with h <;> constructor <;> nlinarith [t.2.1, t.2.2, hs.1, hs.2]

private lemma shiftInv_mem_Icc (t : I) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 2) :
    shiftInv t u ∈ Icc (-1 : ℝ) 2 := by
  have h1 : (0 : ℝ) < 1 + t := by linarith [t.2.1]
  have h2 : (0 : ℝ) < 2 - t := by linarith [t.2.2]
  unfold shiftInv; split_ifs with h
  · exact ⟨(le_div_iff₀ h1).mpr (by linarith [hu.1, t.2.1]),
      (div_le_iff₀ h1).mpr (by linarith [h, t.2.1])⟩
  · exact ⟨(le_div_iff₀ h2).mpr (by linarith [h, t.2.2]),
      (div_le_iff₀ h2).mpr (by linarith [hu.2, t.2.2])⟩

private lemma shiftInv_shiftFwd (t : I) (s : ℝ) : shiftInv t (shiftFwd t s) = s := by
  have h1 : (0 : ℝ) < 1 + t := by linarith [t.2.1]
  have h2 : (0 : ℝ) < 2 - t := by linarith [t.2.2]
  unfold shiftFwd shiftInv
  by_cases hs : s ≤ 0
  · have hle : (1 + (t : ℝ)) * s + (t : ℝ) ≤ (t : ℝ) := by nlinarith [t.2.1, hs]
    simp only [hs, ↓reduceIte, hle]; field_simp [h1.ne']; ring
  · have hgt : ¬ ((t : ℝ) + (2 - (t : ℝ)) / 2 * s ≤ (t : ℝ)) := by nlinarith [t.2.2, not_le.mp hs]
    simp only [hs, ↓reduceIte, hgt]; field_simp [h2.ne']; ring

private lemma shiftFwd_shiftInv (t : I) (u : ℝ) : shiftFwd t (shiftInv t u) = u := by
  have h1 : (0 : ℝ) < 1 + t := by linarith [t.2.1]
  have h2 : (0 : ℝ) < 2 - t := by linarith [t.2.2]
  unfold shiftFwd shiftInv
  by_cases hu : u ≤ t
  · have hle : (u - (t : ℝ)) / (1 + (t : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) h1.le
    simp only [hu, ↓reduceIte, hle]; field_simp [h1.ne']; ring
  · have hgt : ¬ (2 * (u - (t : ℝ)) / (2 - (t : ℝ)) ≤ 0) :=
      not_le.mpr (div_pos (by linarith [not_le.mp hu]) h2)
    simp only [hu, ↓reduceIte, hgt]; field_simp [h2.ne']; ring

private noncomputable def annulusShiftIsotopy :
    TauCeti.AmbientIsotopy (Circle × Icc (-1 : ℝ) 2) := by
  let F : I × (Circle × Icc (-1 : ℝ) 2) → Circle × Icc (-1 : ℝ) 2 :=
    fun q ↦ (q.2.1, ⟨shiftFwd q.1 q.2.2.1, shiftFwd_mem_Icc q.1 q.2.2.2⟩)
  let G : I × (Circle × Icc (-1 : ℝ) 2) → Circle × Icc (-1 : ℝ) 2 :=
    fun q ↦ (q.2.1, ⟨shiftInv q.1 q.2.2.1, shiftInv_mem_Icc q.1 q.2.2.2⟩)
  have hF_cont : Continuous F := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_shiftFwd.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).subtype_mk _)
  have hG_cont : Continuous G := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_shiftInv.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).subtype_mk _)
  let totalH : (I × (Circle × Icc (-1 : ℝ) 2)) ≃ₜ (I × (Circle × Icc (-1 : ℝ) 2)) :=
    { toFun := fun q ↦ (q.1, F q)
      invFun := fun q ↦ (q.1, G q)
      left_inv := fun ⟨t, _, ⟨s, _⟩⟩ ↦
        Prod.ext rfl (Prod.ext rfl (Subtype.ext (shiftInv_shiftFwd t s)))
      right_inv := fun ⟨t, _, ⟨u, _⟩⟩ ↦
        Prod.ext rfl (Prod.ext rfl (Subtype.ext (shiftFwd_shiftInv t u)))
      continuous_toFun := continuous_fst.prodMk hF_cont
      continuous_invFun := continuous_fst.prodMk hG_cont }
  exact { toContinuousMap := ⟨F, hF_cont⟩, isHomeomorph_total' := totalH.isHomeomorph,
          map_zero_left' := fun ⟨_, ⟨s, _⟩⟩ ↦ Prod.ext rfl <| Subtype.ext <| by
            change shiftFwd (0 : I) s = s; unfold shiftFwd; split_ifs <;> simp }

private lemma annulusShiftIsotopy_apply (t : I) (ζ : Circle) (s : Icc (-1 : ℝ) 2) :
    annulusShiftIsotopy.toContinuousMap (t, (ζ, s)) =
      (ζ, ⟨shiftFwd t s.1, shiftFwd_mem_Icc t s.2⟩) := rfl

private noncomputable def extendEmbeddedFun {D X : Type*}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι) (Ψ : TauCeti.AmbientIsotopy D)
    (p : I × X) : X := by
  classical
  let e : D ≃ₜ Set.range ι :=
    (hιc.subtype_mk mem_range_self).homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hιi)
  exact if h : p.2 ∈ Set.range ι then ι (Ψ.toContinuousMap (p.1, e.symm ⟨p.2, h⟩)) else p.2

private lemma extendEmbeddedFun_in {D X : Type*}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι) (Ψ : TauCeti.AmbientIsotopy D)
    (t : I) (d : D) :
    extendEmbeddedFun ι hιc hιi Ψ (t, ι d) = ι (Ψ.toContinuousMap (t, d)) := by
  classical
  dsimp only [extendEmbeddedFun]
  rw [dite_eq_left ⟨d, rfl⟩]
  have hs : ((hιc.subtype_mk mem_range_self).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective ι hιi)).symm ⟨ι d, ⟨d, rfl⟩⟩ = d :=
    ((hιc.subtype_mk mem_range_self).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective ι hιi)).symm_apply_apply d
  rw [hs]

private lemma extendEmbeddedFun_out {D X : Type*}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι) (Ψ : TauCeti.AmbientIsotopy D)
    (t : I) {x : X} (hx : x ∉ Set.range ι) :
    extendEmbeddedFun ι hιc hιi Ψ (t, x) = x := by
  classical
  dsimp only [extendEmbeddedFun]; rw [dite_eq_right hx]

private lemma continuous_extendEmbeddedFun {D X : Type*}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    {B : Set D} (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι)
    (hopen : IsOpen (ι '' Bᶜ)) (Ψ : TauCeti.AmbientIsotopy D)
    (hfix : ∀ t : I, ∀ d ∈ B, Ψ.toContinuousMap (t, d) = d) :
    Continuous (extendEmbeddedFun ι hιc hιi Ψ) := by
  classical
  let e : D ≃ₜ Set.range ι :=
    (hιc.subtype_mk mem_range_self).homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hιi)
  have hcov : (univ ×ˢ Set.range ι) ∪ (univ ×ˢ (ι '' Bᶜ)ᶜ) = (univ : Set (I × X)) := by
    ext ⟨t, x⟩; simp only [mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
    by_cases hx : x ∈ Set.range ι
    · exact Or.inl hx
    · exact Or.inr fun ⟨d, _, hd⟩ ↦ hx ⟨d, hd⟩
  refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_univ.prod (isCompact_range hιc).isClosed) (isClosed_univ.prod hopen.isClosed_compl))
  · have hcont : Continuous (fun q : ↥(univ ×ˢ Set.range ι) ↦
        ι (Ψ.toContinuousMap (q.1.1, e.symm ⟨q.1.2, q.2.2⟩))) :=
      hιc.comp (Ψ.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (e.symm.continuous.comp (Continuous.subtype_mk
          (continuous_snd.comp continuous_subtype_val) _))))
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    convert hcont using 1
    ext ⟨⟨t, x⟩, ⟨_, hx⟩⟩
    change extendEmbeddedFun ι hιc hιi Ψ (t, x) = ι (Ψ.toContinuousMap (t, e.symm ⟨x, hx⟩))
    rcases hx with ⟨d, hd⟩
    dsimp only at hd
    have hEq : extendEmbeddedFun ι hιc hιi Ψ (t, x) = ι (Ψ.toContinuousMap (t, d)) := by
      rw [← hd]; exact extendEmbeddedFun_in ι hιc hιi Ψ t d
    have heEq : e.symm ⟨x, ⟨d, hd⟩⟩ = d := by
      have h1 : (⟨x, ⟨d, hd⟩⟩ : Set.range ι) = e d := Subtype.ext hd.symm
      rw [h1, e.symm_apply_apply]
    rw [hEq, heEq]
  · refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hcont : Continuous (fun q : ↥((univ : Set I) ×ˢ (ι '' Bᶜ)ᶜ) ↦ q.1.2) :=
      continuous_snd.comp continuous_subtype_val
    convert hcont using 1
    ext ⟨⟨t, x⟩, ⟨_, hx⟩⟩
    change extendEmbeddedFun ι hιc hιi Ψ (t, x) = x
    by_cases hr : x ∈ Set.range ι
    · obtain ⟨d, rfl⟩ := hr
      have hdB : d ∈ B := by_contra fun hnB ↦ hx ⟨d, hnB, rfl⟩
      rw [extendEmbeddedFun_in, hfix t d hdB]
    · exact extendEmbeddedFun_out ι hιc hιi Ψ t hr

private noncomputable def extendEmbeddedIsotopy {D X : Type*}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    {B : Set D} (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι)
    (hopen : IsOpen (ι '' Bᶜ)) (Φ : TauCeti.AmbientIsotopy D)
    (hfix : ∀ t : I, ∀ d ∈ B, Φ.toContinuousMap (t, d) = d) :
    TauCeti.AmbientIsotopy X := by
  have hsymm_fix : ∀ t : I, ∀ d ∈ B, Φ.symm.toContinuousMap (t, d) = d := fun t d hd ↦ by
    have h1 := Φ.symm_apply_apply_slice t d; rwa [hfix t d hd] at h1
  have hFc := continuous_extendEmbeddedFun ι hιc hιi hopen Φ hfix
  have hGc := continuous_extendEmbeddedFun ι hιc hιi hopen Φ.symm hsymm_fix
  let H : (I × X) ≃ₜ (I × X) :=
    { toFun := fun p ↦ (p.1, extendEmbeddedFun ι hιc hιi Φ p)
      invFun := fun p ↦ (p.1, extendEmbeddedFun ι hιc hιi Φ.symm p)
      left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
        dsimp only
        by_cases hx : x ∈ Set.range ι
        · rcases hx with ⟨d, rfl⟩
          rw [extendEmbeddedFun_in, extendEmbeddedFun_in, Φ.symm_apply_apply_slice]
        · rw [extendEmbeddedFun_out ι hιc hιi Φ t hx, extendEmbeddedFun_out ι hιc hιi Φ.symm t hx]
      right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
        dsimp only; by_cases hx : x ∈ Set.range ι
        · rcases hx with ⟨d, rfl⟩
          rw [extendEmbeddedFun_in, extendEmbeddedFun_in, Φ.apply_symm_apply_slice]
        · rw [extendEmbeddedFun_out ι hιc hιi Φ.symm t hx, extendEmbeddedFun_out ι hιc hιi Φ t hx]
      continuous_toFun := continuous_fst.prodMk hFc
      continuous_invFun := continuous_fst.prodMk hGc }
  exact { toContinuousMap := ⟨extendEmbeddedFun ι hιc hιi Φ, hFc⟩
          map_zero_left' := fun x ↦ by
            by_cases hx : x ∈ Set.range ι
            · rcases hx with ⟨d, rfl⟩; rw [extendEmbeddedFun_in, Φ.map_zero_left]
            · exact extendEmbeddedFun_out ι hιc hιi Φ 0 hx
          isHomeomorph_total' := H.isHomeomorph }

private lemma exists_tube_eps_around_sphere {V : Set ℂ} (hV_open : IsOpen V)
    (hS : sphere (0 : ℂ) 1 ⊆ V) :
    ∃ ε > 0, closedBall (0 : ℂ) (Real.exp ε) \ ball (0 : ℂ) (Real.exp (-ε)) ⊆ V := by
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_le_dist_of_isCompact_isClosed_disjoint
    (isCompact_sphere (0 : ℂ) 1) hV_open.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hS)
  set ε : ℝ := Real.log (1 + η / 2)
  refine ⟨ε, Real.log_pos (by linarith), fun w ⟨hw1, hw2⟩ ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hw1; rw [mem_ball_zero_iff, not_lt] at hw2
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (Real.exp_pos _) hw2
  set u : ℂ := (‖w‖⁻¹ : ℝ) • w
  have huS : u ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have hdist : dist u w < η := by
    rw [Complex.dist_eq, show u - w = ((‖w‖⁻¹ - 1 : ℝ) : ℂ) * w by
      simp [u, Complex.real_smul]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : |‖w‖⁻¹ - 1| * ‖w‖ = |1 - ‖w‖| := by
      nth_rw 2 [← abs_of_pos hw_pos]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ hw_pos.ne', one_mul]
    rw [hmul, abs_lt]
    have hexp_pos : Real.exp ε = 1 + η / 2 := Real.exp_log (by linarith)
    have hexp_neg : Real.exp (-ε) = (1 + η / 2)⁻¹ := by rw [Real.exp_neg, hexp_pos]
    have hinv_gt : 1 - η < (1 + η / 2)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + η / 2)]
      nlinarith [sq_pos_of_pos hη_pos]
    constructor <;> linarith [hexp_pos ▸ hw1, hexp_neg ▸ hw2]
  by_contra hwV; linarith [hη u huS w hwV]

private noncomputable def polarAnnulusHomeo (E : ℂ ≃ₜ ℂ) (φ : Circle ≃ₜ Circle)
    {ε : ℝ} (hε : 0 < ε) (a b c : ℝ) :
    ↥((univ : Set Circle) ×ˢ Icc a b) ≃ₜ
      ↥(E '' (closedBall (0 : ℂ) (Real.exp (ε * (b - c))) \
        ball (0 : ℂ) (Real.exp (ε * (a - c))))) where
  toFun p := ⟨E ((Real.exp (ε * (p.1.2 - c)) : ℂ) * (φ p.1.1 : ℂ)),
    ⟨_, ⟨by rw [mem_closedBall_zero_iff, norm_exp_mul_circle, Real.exp_le_exp]
            nlinarith [p.2.2.2],
      by rw [mem_ball_zero_iff, not_lt, norm_exp_mul_circle, Real.exp_le_exp]
         nlinarith [p.2.2.1]⟩, rfl⟩⟩
  invFun w := by
    have hpre : E.symm w.1 ∈ closedBall (0 : ℂ) (Real.exp (ε * (b - c))) \
        ball (0 : ℂ) (Real.exp (ε * (a - c))) := by
      obtain ⟨u, hu, huw⟩ := w.2; rwa [← huw, E.symm_apply_apply]
    have hne : E.symm w.1 ≠ 0 := fun h0 ↦
      hpre.2 (by rw [h0, mem_ball_zero_iff, norm_zero]; exact Real.exp_pos _)
    let q := polarHomeo.symm ⟨E.symm w.1, hne⟩
    exact ⟨(φ.symm q.1, q.2 / ε + c), ⟨trivial, by
      have hq2 : q.2 = Real.log ‖E.symm w.1‖ := rfl
      have h1 : Real.exp (ε * (a - c)) ≤ ‖E.symm w.1‖ := by simpa [mem_ball_zero_iff] using hpre.2
      have h2 : ‖E.symm w.1‖ ≤ Real.exp (ε * (b - c)) := mem_closedBall_zero_iff.mp hpre.1
      have hpos : 0 < ‖E.symm w.1‖ := lt_of_lt_of_le (Real.exp_pos _) h1
      have hlog1 : ε * (a - c) ≤ Real.log ‖E.symm w.1‖ := (Real.le_log_iff_exp_le hpos).mpr h1
      have hlog2 : Real.log ‖E.symm w.1‖ ≤ ε * (b - c) := (Real.log_le_iff_le_exp hpos).mpr h2
      change a ≤ q.2 / ε + c ∧ q.2 / ε + c ≤ b
      rw [hq2]
      exact ⟨by linarith [(le_div_iff₀ hε).mpr (by linarith : (a - c) * ε ≤ Real.log ‖E.symm w.1‖)],
        by linarith [(div_le_iff₀ hε).mpr (by linarith : Real.log ‖E.symm w.1‖ ≤ (b - c) * ε)]⟩⟩⟩
  left_inv := fun ⟨⟨ζ, s⟩, ⟨_, hs⟩⟩ ↦ Subtype.ext <| by
    have hsub : (⟨E.symm (E ((Real.exp (ε * (s - c)) : ℂ) * (φ ζ : ℂ))),
        by rw [E.symm_apply_apply]; exact (polarHomeo (φ ζ, ε * (s - c))).2⟩ : {w : ℂ // w ≠ 0}) =
        polarHomeo (φ ζ, ε * (s - c)) := Subtype.ext (E.symm_apply_apply _)
    change (φ.symm (polarHomeo.symm _).1, (polarHomeo.symm _).2 / ε + c) = (ζ, s)
    rw [hsub, polarHomeo.symm_apply_apply, φ.symm_apply_apply, mul_div_cancel_left₀ _ hε.ne',
      sub_add_cancel]
  right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
    have hpre : E.symm w ∈ closedBall (0 : ℂ) (Real.exp (ε * (b - c))) \
        ball (0 : ℂ) (Real.exp (ε * (a - c))) := by
      obtain ⟨u, hu, huw⟩ := hw; rwa [← huw, E.symm_apply_apply]
    have hne : E.symm w ≠ 0 := fun h0 ↦
      hpre.2 (by rw [h0, mem_ball_zero_iff, norm_zero]; exact Real.exp_pos _)
    change E ((Real.exp (ε * ((polarHomeo.symm ⟨E.symm w, hne⟩).2 / ε + c - c)) : ℂ) *
      (φ (φ.symm (polarHomeo.symm ⟨E.symm w, hne⟩).1) : ℂ)) = w
    rw [φ.apply_symm_apply, add_sub_cancel_right, mul_div_cancel₀ _ hε.ne']
    have hpol := congrArg Subtype.val (polarHomeo.apply_symm_apply ⟨E.symm w, hne⟩)
    change E ((polarHomeo (polarHomeo.symm ⟨E.symm w, hne⟩)).1) = w
    rw [hpol, E.apply_symm_apply]
  continuous_toFun := (E.continuous.comp ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_snd.comp continuous_subtype_val).sub continuous_const)))).mul
    (continuous_subtype_val.comp (φ.continuous.comp
      (continuous_fst.comp continuous_subtype_val))))).subtype_mk _
  continuous_invFun := by
    have hsub_cont : Continuous (fun w : ↥(E '' (closedBall (0 : ℂ) (Real.exp (ε * (b - c))) \
        ball (0 : ℂ) (Real.exp (ε * (a - c))))) ↦
        (⟨E.symm w.1, fun h0 ↦ by
          obtain ⟨u, hu, huw⟩ := w.2
          have h1 : E.symm w.1 = u := by rw [← huw, E.symm_apply_apply]
          rw [h1] at h0; subst h0; exact hu.2 (mem_ball_self (Real.exp_pos _))⟩ :
          {w : ℂ // w ≠ 0})) :=
      (E.symm.continuous.comp continuous_subtype_val).subtype_mk _
    exact ((φ.symm.continuous.comp
      (continuous_fst.comp (polarHomeo.symm.continuous.comp hsub_cont))).prodMk
      (((continuous_snd.comp (polarHomeo.symm.continuous.comp hsub_cont)).div_const ε).add
        continuous_const)).subtype_mk _

private noncomputable def boundaryCircleHomeo {A : Set ℂ} (eA : (Circle × I) ≃ₜ A)
    (E : ℂ ≃ₜ ℂ) (t₀ : I) (hsub : E '' sphere (0 : ℂ) 1 ⊆ A)
    (heq : (fun p : Circle × I ↦ (eA p : ℂ)) '' (univ ×ˢ {t₀}) = E '' sphere (0 : ℂ) 1) :
    Circle ≃ₜ Circle := by
  have hmem : ∀ ζ : Circle, E.symm (eA (ζ, t₀) : ℂ) ∈ Submonoid.unitSphere ℂ := fun ζ ↦ by
    obtain ⟨u, huS, huE⟩ := (heq ▸ ⟨(ζ, t₀), ⟨trivial, rfl⟩, rfl⟩ :
      (eA (ζ, t₀) : ℂ) ∈ E '' sphere (0 : ℂ) 1)
    simp [Submonoid.unitSphere, ← huE, mem_sphere_zero_iff_norm.mp huS]
  exact
    { toFun := fun ζ ↦ ⟨E.symm (eA (ζ, t₀) : ℂ), hmem ζ⟩
      invFun := fun u ↦ (eA.symm ⟨E (u : ℂ), hsub ⟨u, u.2, rfl⟩⟩).1
      left_inv := fun ζ ↦ by
        have h1 : (⟨E (E.symm (eA (ζ, t₀) : ℂ)),
            hsub ⟨E.symm (eA (ζ, t₀) : ℂ), hmem ζ, rfl⟩⟩ : A) = eA (ζ, t₀) :=
          Subtype.ext (E.apply_symm_apply _)
        exact (congrArg (fun a : A ↦ (eA.symm a).1) h1).trans (by simp [eA.symm_apply_apply])
      right_inv := fun u ↦ Subtype.ext <| by
        set p := eA.symm ⟨E (u : ℂ), hsub ⟨u, u.2, rfl⟩⟩
        have hp_mem : (eA p : ℂ) ∈ E '' sphere (0 : ℂ) 1 := by
          rw [eA.apply_symm_apply]; exact ⟨u, u.2, rfl⟩
        rw [← heq] at hp_mem
        obtain ⟨⟨ζ', t'⟩, ⟨_, ht'⟩, hpeq⟩ := hp_mem
        have hp2 : p.2 = t₀ := (Prod.mk.inj (eA.injective (Subtype.ext hpeq))).2.symm.trans ht'
        have hp_eq : (p.1, t₀) = p := Prod.ext rfl hp2.symm
        change E.symm (eA (p.1, t₀) : ℂ) = (u : ℂ)
        rw [hp_eq, eA.apply_symm_apply, E.symm_apply_apply]
      continuous_toFun := (E.symm.continuous.comp (continuous_subtype_val.comp
        (eA.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk hmem
      continuous_invFun := continuous_fst.comp (eA.symm.continuous.comp
        ((E.continuous.comp continuous_subtype_val).subtype_mk fun u ↦ hsub ⟨u, u.2, rfl⟩)) }

/-- **Planar inner-Jordan annulus thickening and shift isotopy**: given `E : ℂ ≃ₜ ℂ`,
`J := E '' sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1`, and an open set `V_safe ⊆ ℂ` containing the compact
annulus `A = closedBall 0 1 \ (filledHull J \ J)` with `0 ∉ V_safe`, there exist a compact set
`A_ext ⊆ V_safe` containing `A` (with `0 ∉ A_ext`) and an ambient isotopy `Φ_ℂ` of `ℂ` such that:
1. `Φ_ℂ` fixes `A_extᶜ` pointwise for all `t : I` (in particular `Φ_ℂ (t, 0) = 0`),
2. `Φ_ℂ` maps `A_ext` into `A_ext` for all `t : I`,
3. `Φ_ℂ.finalHomeomorph '' J = sphere (0 : ℂ) 1`. -/
theorem exists_ambientIsotopy_complex_innerJordan_to_sphere
    (E : ℂ ≃ₜ ℂ) (hJ_ball : E '' sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1)
    {V_safe : Set ℂ} (hV_open : IsOpen V_safe) (h0_notV : (0 : ℂ) ∉ V_safe)
    (hA_sub_V : closedBall (0 : ℂ) 1 \
      (TauCeti.filledHull (E '' sphere (0 : ℂ) 1) \ (E '' sphere (0 : ℂ) 1)) ⊆ V_safe) :
    ∃ (A_ext : Set ℂ) (Φ_ℂ : TauCeti.AmbientIsotopy ℂ),
      IsCompact A_ext ∧ A_ext ⊆ V_safe ∧ (0 : ℂ) ∉ A_ext ∧
      closedBall (0 : ℂ) 1 \
        (TauCeti.filledHull (E '' sphere (0 : ℂ) 1) \ (E '' sphere (0 : ℂ) 1)) ⊆ A_ext ∧
      (∀ (t : I) {w : ℂ}, w ∉ A_ext → Φ_ℂ.toContinuousMap (t, w) = w) ∧
      (∀ (t : I) {w : ℂ}, w ∈ A_ext → Φ_ℂ.toContinuousMap (t, w) ∈ A_ext) ∧
      Φ_ℂ.finalHomeomorph '' (E '' sphere (0 : ℂ) 1) = sphere (0 : ℂ) 1 := by
  set J : Set ℂ := E '' sphere (0 : ℂ) 1
  have hS_jc : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) :=
    TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one
  have hJ_jc : TauCeti.IsJordanCurve J := hS_jc.image_homeomorph E
  have hfilled_J : TauCeti.filledHull J = E '' closedBall (0 : ℂ) 1 := by
    rw [← TauCeti.homeomorph_image_filledHull_of_jordanCurve E hS_jc,
      TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
  have hfilled_J_sdiff : TauCeti.filledHull J \ J = E '' ball (0 : ℂ) 1 := by
    rw [hfilled_J, ← Set.image_sdiff E.injective, closedBall_sdiff_sphere]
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
  have hJ_sub_A : J ⊆ A := fun w hw ↦ ⟨ball_subset_closedBall (hJ_ball hw), fun h ↦ h.2 hw⟩
  have hS_sub_A : sphere (0 : ℂ) 1 ⊆ A := fun w hw ↦
    ⟨sphere_subset_closedBall hw, fun h ↦
      (mem_ball_zero_iff.mp (hfilled_J_sub_ball h.1)).ne (mem_sphere_zero_iff_norm.mp hw)⟩
  have hJ_sub_intS : J ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one, closedBall_sdiff_sphere]; exact hJ_ball
  obtain ⟨eA', heA0', heA1'⟩ :=
    TauCeti.exists_homeomorph_annulus_of_jordanCurves hJ_jc hS_jc hJ_sub_intS
  let eA : (Circle × I) ≃ₜ A := eA'.trans (Homeomorph.setCongr hA_eq.symm)
  have heA0 : (fun p : Circle × I ↦ (eA p : ℂ)) '' (univ ×ˢ {(0 : I)}) = J := heA0'
  have heA1 : (fun p : Circle × I ↦ (eA p : ℂ)) '' (univ ×ˢ {(1 : I)}) = sphere (0 : ℂ) 1 := heA1'
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_tube_eps_around_sphere hV_open (hS_sub_A.trans hA_sub_V)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_tube_eps_around_sphere
    (hV_open.preimage E.continuous) (fun w hwS ↦ hA_sub_V (hJ_sub_A ⟨w, hwS, rfl⟩))
  set ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  set A_in : Set ℂ := E '' (closedBall (0 : ℂ) 1 \ ball (0 : ℂ) (Real.exp (-ε)))
  set A_out : Set ℂ := closedBall (0 : ℂ) (Real.exp ε) \ ball (0 : ℂ) 1
  have hAin_sub_V : A_in ⊆ V_safe := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact hε₂ ⟨closedBall_subset_closedBall (Real.one_le_exp hε₂_pos.le) hw1,
      fun h ↦ hw2 (ball_subset_ball (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))) h)⟩
  have hAout_sub_V : A_out ⊆ V_safe := fun w ⟨hw1, hw2⟩ ↦
    hε₁ ⟨closedBall_subset_closedBall (Real.exp_le_exp.mpr (min_le_left _ _)) hw1,
      fun h ↦ hw2 (ball_subset_ball (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε₁_pos.le)) h)⟩
  have hAin_closed : IsClosed A_in :=
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset |>.image E.continuous).isClosed
  have hAout_closed : IsClosed A_out := isClosed_closedBall.sdiff isOpen_ball
  let φ₀ : Circle ≃ₜ Circle := boundaryCircleHomeo eA E 0 hJ_sub_A heA0
  let φ₁ : Circle ≃ₜ Circle := boundaryCircleHomeo eA (Homeomorph.refl ℂ) 1
    (by simpa using hS_sub_A) (by simpa using heA1)
  set S₁ : Set (Circle × ℝ) := univ ×ˢ Icc (-1 : ℝ) 0
  set S₂ : Set (Circle × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set S₃ : Set (Circle × ℝ) := univ ×ˢ Icc (1 : ℝ) 2
  have hS₁_cl : IsClosed S₁ := isClosed_univ.prod isClosed_Icc
  have hS₂_cl : IsClosed S₂ := isClosed_univ.prod isClosed_Icc
  have hS₃_cl : IsClosed S₃ := isClosed_univ.prod isClosed_Icc
  have hAin_sub_ball : A_in ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨u, hu, rfl⟩; exact hfilled_J_sub_ball (hfilled_J ▸ ⟨u, hu.1, rfl⟩)
  have hAin_eq : E '' (closedBall (0 : ℂ) (Real.exp (ε * (0 - 0))) \
      ball (0 : ℂ) (Real.exp (ε * (-1 - 0)))) = A_in := by simp [A_in]
  have hAout_eq : (Homeomorph.refl ℂ) '' (closedBall (0 : ℂ) (Real.exp (ε * (2 - 1))) \
      ball (0 : ℂ) (Real.exp (ε * (1 - 1)))) = A_out := by simp [A_out]; norm_num
  let e₁ : S₁ ≃ₜ A_in :=
    (polarAnnulusHomeo E φ₀ hε_pos (-1) 0 0).trans (Homeomorph.setCongr hAin_eq)
  let e₂ : S₂ ≃ₜ A :=
    { toFun := fun p ↦ eA (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun w ↦ ⟨((eA.symm w).1, (eA.symm w).2.1), ⟨trivial, (eA.symm w).2.2⟩⟩
      left_inv := fun ⟨⟨ζ, s⟩, ⟨_, hs⟩⟩ ↦ Subtype.ext <| by simp [eA.symm_apply_apply]
      right_inv := fun w ↦ by simp [eA.apply_symm_apply]
      continuous_toFun := eA.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      continuous_invFun := ((continuous_fst.comp eA.symm.continuous).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp eA.symm.continuous))).subtype_mk _ }
  let e₃ : S₃ ≃ₜ A_out :=
    (polarAnnulusHomeo (Homeomorph.refl ℂ) φ₁ hε_pos 1 2 1).trans (Homeomorph.setCongr hAout_eq)
  have he₁_val : ∀ p : S₁, (e₁ p : ℂ) = E ((Real.exp (ε * p.1.2) : ℂ) * (φ₀ p.1.1 : ℂ)) :=
    fun p ↦ by change E ((Real.exp (ε * (p.1.2 - 0)) : ℂ) * (φ₀ p.1.1 : ℂ)) = _; rw [sub_zero]
  have he₃_val : ∀ p : S₃, (e₃ p : ℂ) = (Real.exp (ε * (p.1.2 - 1)) : ℂ) * (φ₁ p.1.1 : ℂ) :=
    fun _ ↦ rfl
  have he₁₂_agree : ∀ p (h1 : p ∈ S₁) (h2 : p ∈ S₂), (e₁ ⟨p, h1⟩ : ℂ) = (e₂ ⟨p, h2⟩ : ℂ) := by
    rintro ⟨ζ, s⟩ h1 h2
    have hs0 : s = 0 := le_antisymm h1.2.2 h2.2.1; subst hs0
    rw [he₁_val]
    change E ((Real.exp (ε * 0) : ℂ) * (φ₀ ζ : ℂ)) = (eA (ζ, 0) : ℂ)
    rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]; exact E.apply_symm_apply _
  have he₁₂_mem1 : ∀ p (h1 : p ∈ S₁), (e₁ ⟨p, h1⟩ : ℂ) ∈ A → p ∈ S₂ := by
    rintro ⟨ζ, s⟩ h1 hmemA
    have hJ_mem : (e₁ ⟨(ζ, s), h1⟩ : ℂ) ∈ J := by
      have hin : (e₁ ⟨(ζ, s), h1⟩ : ℂ) ∈ TauCeti.filledHull J := by
        rw [hfilled_J]; obtain ⟨u, hu, huE⟩ := (e₁ ⟨(ζ, s), h1⟩).2; exact ⟨u, hu.1, huE⟩
      by_contra hnotJ; exact hmemA.2 ⟨hin, hnotJ⟩
    obtain ⟨u, huS, huE⟩ := hJ_mem
    rw [he₁_val] at huE
    have hn := congrArg norm (E.injective huE.symm)
    rw [norm_exp_mul_circle, mem_sphere_zero_iff_norm.mp huS, Real.exp_eq_one_iff] at hn
    have hs0 : s = 0 := (mul_eq_zero.mp hn).resolve_left hε_pos.ne'
    exact ⟨trivial, hs0.ge, by linarith⟩
  have he₁₂_mem2 : ∀ p (h2 : p ∈ S₂), (e₂ ⟨p, h2⟩ : ℂ) ∈ A_in → p ∈ S₁ := by
    rintro ⟨ζ, s⟩ h2 hmemAin
    have hJ_mem : (e₂ ⟨(ζ, s), h2⟩ : ℂ) ∈ J := by
      have hin : (e₂ ⟨(ζ, s), h2⟩ : ℂ) ∈ TauCeti.filledHull J := by
        rw [hfilled_J]; obtain ⟨u, hu, huE⟩ := hmemAin; exact ⟨u, hu.1, huE⟩
      by_contra hnotJ; exact (e₂ ⟨(ζ, s), h2⟩).2.2 ⟨hin, hnotJ⟩
    rw [← heA0] at hJ_mem
    obtain ⟨⟨ζ', t'⟩, ⟨_, ht'⟩, hEq⟩ := hJ_mem
    have hs0 : s = 0 := by
      have h2' := congrArg (fun p : Circle × I ↦ (p.2 : ℝ)) (eA.injective (Subtype.ext hEq))
      have ht0 : (t' : ℝ) = 0 := congrArg Subtype.val ht'
      linarith
    exact ⟨trivial, by linarith, hs0.le⟩
  let e₁₂ : ↥(S₁ ∪ S₂) ≃ₜ ↥(A_in ∪ A) :=
    TauCeti.homeomorphUnionOfClosed hS₁_cl hS₂_cl hAin_closed hA_closed e₁ e₂
      he₁₂_agree he₁₂_mem1 he₁₂_mem2
  let e₁₂₃ : ↥((S₁ ∪ S₂) ∪ S₃) ≃ₜ ↥((A_in ∪ A) ∪ A_out) :=
    TauCeti.homeomorphUnionOfClosed (hS₁_cl.union hS₂_cl) hS₃_cl (hAin_closed.union hA_closed)
      hAout_closed e₁₂ e₃
      (fun ⟨ζ, s⟩ h12 h3 ↦ by
        have hs1 : s = 1 := by
          rcases h12 with h1 | h2
          · linarith [h1.2.2, h3.2.1]
          · exact le_antisymm h2.2.2 h3.2.1
        subst hs1
        have h2 : (ζ, (1 : ℝ)) ∈ S₂ := ⟨trivial, zero_le_one, le_rfl⟩
        rw [TauCeti.coe_homeomorphUnionOfClosed_right hS₁_cl hS₂_cl hAin_closed hA_closed e₁ e₂
          he₁₂_agree he₁₂_mem1 he₁₂_mem2 h2]
        change (eA (ζ, 1) : ℂ) = (Real.exp (ε * (1 - 1)) : ℂ) * (φ₁ ζ : ℂ)
        rw [sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]; rfl)
      (fun ⟨ζ, s⟩ h12 hmemAout ↦ by
        have hnorm1 : ‖(e₁₂ ⟨(ζ, s), h12⟩ : ℂ)‖ = 1 := by
          have hge1 : 1 ≤ ‖(e₁₂ ⟨(ζ, s), h12⟩ : ℂ)‖ := by simpa [mem_ball_zero_iff] using hmemAout.2
          have hle1 : ‖(e₁₂ ⟨(ζ, s), h12⟩ : ℂ)‖ ≤ 1 := by
            rcases (e₁₂ ⟨(ζ, s), h12⟩).2 with hAin | hA
            · exact (mem_ball_zero_iff.mp (hAin_sub_ball hAin)).le
            · exact mem_closedBall_zero_iff.mp hA.1
          exact le_antisymm hle1 hge1
        have hnot1 : (ζ, s) ∉ S₁ := fun h1 ↦ by
          have hEq := TauCeti.coe_homeomorphUnionOfClosed_left hS₁_cl hS₂_cl hAin_closed hA_closed
            e₁ e₂ he₁₂_agree he₁₂_mem1 he₁₂_mem2 (x := ⟨(ζ, s), h12⟩) h1
          linarith [mem_ball_zero_iff.mp (hEq ▸ hAin_sub_ball (e₁ ⟨(ζ, s), h1⟩).2)]
        have h2 : (ζ, s) ∈ S₂ := h12.resolve_left hnot1
        have hEq := TauCeti.coe_homeomorphUnionOfClosed_right hS₁_cl hS₂_cl hAin_closed hA_closed
          e₁ e₂ he₁₂_agree he₁₂_mem1 he₁₂_mem2 (x := ⟨(ζ, s), h12⟩) h2
        have hS_mem : (eA (ζ, ⟨s, h2.2⟩) : ℂ) ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm]
          change ‖(e₂ ⟨(ζ, s), h2⟩ : ℂ)‖ = 1; rw [← hEq]; exact hnorm1
        rw [← heA1] at hS_mem
        obtain ⟨⟨ζ', t'⟩, ⟨_, ht'⟩, hEq'⟩ := hS_mem
        have hs1 : s = 1 := by
          have h2' := congrArg (fun p : Circle × I ↦ (p.2 : ℝ)) (eA.injective (Subtype.ext hEq'))
          have ht1 : (t' : ℝ) = 1 := congrArg Subtype.val ht'; linarith
        exact ⟨trivial, hs1.ge, by linarith⟩)
      (fun ⟨ζ, s⟩ h3 hmem12 ↦ by
        have hle1 : ‖(e₃ ⟨(ζ, s), h3⟩ : ℂ)‖ ≤ 1 := by
          rcases hmem12 with hAin | hA
          · exact (mem_ball_zero_iff.mp (hAin_sub_ball hAin)).le
          · exact mem_closedBall_zero_iff.mp hA.1
        have hn : ‖(e₃ ⟨(ζ, s), h3⟩ : ℂ)‖ = Real.exp (ε * (s - 1)) := norm_exp_mul_circle _ _
        rw [hn, Real.exp_le_one_iff] at hle1
        exact Or.inr ⟨trivial, by linarith [h3.2.1],
          (le_antisymm (by nlinarith [hε_pos]) h3.2.1).le⟩)
  let ι : Circle × Icc (-1 : ℝ) 2 → ℂ := fun p ↦
    (e₁₂₃ ⟨(p.1, p.2.1), by
      rcases le_total p.2.1 0 with h0 | h0
      · exact Or.inl (Or.inl ⟨trivial, p.2.2.1, h0⟩)
      · rcases le_total p.2.1 1 with h1 | h1
        · exact Or.inl (Or.inr ⟨trivial, h0, h1⟩)
        · exact Or.inr ⟨trivial, h1, p.2.2.2⟩⟩ : ℂ)
  have hι_S₁ : ∀ ζ s hs (h1 : (ζ, s) ∈ S₁), ι (ζ, ⟨s, hs⟩) = (e₁ ⟨(ζ, s), h1⟩ : ℂ) :=
    fun ζ s hs h1 ↦ by
      dsimp only [ι]
      rw [TauCeti.coe_homeomorphUnionOfClosed_left (h₁ := Or.inl h1),
        TauCeti.coe_homeomorphUnionOfClosed_left (h₁ := h1)]
  have hι_S₂ : ∀ ζ s hs (h2 : (ζ, s) ∈ S₂), ι (ζ, ⟨s, hs⟩) = (e₂ ⟨(ζ, s), h2⟩ : ℂ) :=
    fun ζ s hs h2 ↦ by
      dsimp only [ι]
      rw [TauCeti.coe_homeomorphUnionOfClosed_left (h₁ := Or.inr h2),
        TauCeti.coe_homeomorphUnionOfClosed_right (h₂ := h2)]
  have hι_S₃ : ∀ ζ s hs (h3 : (ζ, s) ∈ S₃), ι (ζ, ⟨s, hs⟩) = (e₃ ⟨(ζ, s), h3⟩ : ℂ) :=
    fun ζ s hs h3 ↦ by dsimp only [ι]; rw [TauCeti.coe_homeomorphUnionOfClosed_right (h₂ := h3)]
  have hι_cont : Continuous ι :=
    continuous_subtype_val.comp (e₁₂₃.continuous.comp
      ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  have hι_inj : Function.Injective ι := fun ⟨ζ₁, ⟨s₁, hs₁⟩⟩ ⟨ζ₂, ⟨s₂, hs₂⟩⟩ h ↦ by
    have h2 : (ζ₁, s₁) = (ζ₂, s₂) := congrArg Subtype.val (e₁₂₃.injective (Subtype.ext h))
    exact Prod.ext (Prod.mk.inj h2).1 (Subtype.ext (Prod.mk.inj h2).2)
  have hι_range : Set.range ι = (A_in ∪ A) ∪ A_out := by
    ext w; constructor
    · rintro ⟨p, rfl⟩; exact (e₁₂₃ _).2
    · intro hw
      obtain ⟨⟨⟨ζ, s⟩, hs⟩, hws⟩ := e₁₂₃.surjective ⟨w, hw⟩
      have hsIcc : s ∈ Icc (-1 : ℝ) 2 := by
        rcases hs with (h1 | h2) | h3
        · exact ⟨h1.2.1, by linarith [h1.2.2]⟩
        · exact ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
        · exact ⟨by linarith [h3.2.1], h3.2.2⟩
      exact ⟨(ζ, ⟨s, hsIcc⟩), congrArg Subtype.val hws⟩
  set Bd : Set (Circle × Icc (-1 : ℝ) 2) := {p | p.2.1 = -1 ∨ p.2.1 = 2}
  have hι_open_int : IsOpen (ι '' Bdᶜ) := by
    have heq : ι '' Bdᶜ =
        ball (0 : ℂ) (Real.exp ε) \ (E '' closedBall (0 : ℂ) (Real.exp (-ε))) := by
      ext w; constructor
      · rintro ⟨⟨ζ, ⟨s, hs⟩⟩, hnotBd, rfl⟩
        have hs_gt : -1 < s := lt_of_le_of_ne hs.1 (fun h ↦ hnotBd (Or.inl h.symm))
        have hs_lt : s < 2 := lt_of_le_of_ne hs.2 (fun h ↦ hnotBd (Or.inr h))
        rcases le_total s 0 with h0 | h0
        · have h1 : (ζ, s) ∈ S₁ := ⟨trivial, hs.1, h0⟩
          rw [hι_S₁ ζ s hs h1]
          refine ⟨ball_subset_ball (Real.one_le_exp hε_pos.le)
            (hAin_sub_ball (e₁ ⟨(ζ, s), h1⟩).2), ?_⟩
          rintro ⟨u, hu, huE⟩
          rw [he₁_val] at huE
          have hn := mem_closedBall_zero_iff.mp hu
          rw [E.injective huE, norm_exp_mul_circle, Real.exp_le_exp] at hn; nlinarith [hε_pos]
        · rcases le_total s 1 with h1 | h1
          · have h2 : (ζ, s) ∈ S₂ := ⟨trivial, h0, h1⟩
            rw [hι_S₂ ζ s hs h2]
            refine ⟨closedBall_subset_ball (Real.one_lt_exp_iff.mpr hε_pos)
              (e₂ ⟨(ζ, s), h2⟩).2.1, ?_⟩
            rintro ⟨u, hu, huE⟩
            exact (e₂ ⟨(ζ, s), h2⟩).2.2 (hfilled_J_sdiff ▸ ⟨u,
              closedBall_subset_ball (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε_pos)) hu, huE⟩)
          · have h3 : (ζ, s) ∈ S₃ := ⟨trivial, h1, hs.2⟩
            rw [hι_S₃ ζ s hs h3]
            have hn : ‖(e₃ ⟨(ζ, s), h3⟩ : ℂ)‖ = Real.exp (ε * (s - 1)) := norm_exp_mul_circle _ _
            refine ⟨by rw [mem_ball_zero_iff, hn, Real.exp_lt_exp]; nlinarith [hε_pos], ?_⟩
            rintro ⟨u, hu, huE⟩
            exact (e₃ ⟨(ζ, s), h3⟩).2.2 (hfilled_J_sub_ball <| hfilled_J ▸ ⟨u,
              closedBall_subset_closedBall (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε_pos.le)) hu,
              huE⟩)
      · rintro ⟨hw_ball, hw_notE⟩
        have hw_mem : w ∈ (A_in ∪ A) ∪ A_out := by
          by_cases hw1 : w ∈ ball (0 : ℂ) 1
          · by_cases hwJ : w ∈ TauCeti.filledHull J \ J
            · left; left; rw [hfilled_J_sdiff] at hwJ; obtain ⟨u, huB, rfl⟩ := hwJ
              exact ⟨u, ⟨ball_subset_closedBall huB,
                fun h ↦ hw_notE ⟨u, ball_subset_closedBall h, rfl⟩⟩, rfl⟩
            · left; right; exact ⟨ball_subset_closedBall hw1, hwJ⟩
          · right; exact ⟨ball_subset_closedBall hw_ball, hw1⟩
        rw [← hι_range] at hw_mem
        obtain ⟨⟨ζ, ⟨s, hs⟩⟩, rfl⟩ := hw_mem
        refine ⟨(ζ, ⟨s, hs⟩), fun hBd ↦ ?_, rfl⟩
        rcases hBd with hs_neg | hs_two
        · dsimp only at hs_neg
          have h1 : (ζ, s) ∈ S₁ := ⟨trivial, hs.1, by linarith⟩
          rw [hι_S₁ ζ s hs h1] at hw_notE
          refine hw_notE ⟨(Real.exp (ε * s) : ℂ) * (φ₀ ζ : ℂ), ?_, (he₁_val ⟨(ζ, s), h1⟩).symm⟩
          rw [mem_closedBall_zero_iff, norm_exp_mul_circle, hs_neg, mul_neg_one]
        · dsimp only at hs_two
          have h3 : (ζ, s) ∈ S₃ := ⟨trivial, by linarith, hs.2⟩
          rw [hι_S₃ ζ s hs h3, mem_ball_zero_iff] at hw_ball
          have hn : ‖(e₃ ⟨(ζ, s), h3⟩ : ℂ)‖ = Real.exp (ε * (s - 1)) := norm_exp_mul_circle _ _
          rw [hn, hs_two] at hw_ball; norm_num at hw_ball
    rw [heq]
    exact isOpen_ball.sdiff
      ((isCompact_closedBall (0 : ℂ) (Real.exp (-ε))).image E.continuous).isClosed
  have hshift_fix : ∀ t : I, ∀ p ∈ Bd, annulusShiftIsotopy.toContinuousMap (t, p) = p := by
    intro t ⟨ζ, ⟨s, hs⟩⟩ hp
    rw [annulusShiftIsotopy_apply]; refine Prod.ext rfl (Subtype.ext ?_); dsimp only at hp ⊢
    rcases hp with rfl | rfl
    · unfold shiftFwd; simp only [show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte]; ring
    · unfold shiftFwd; simp only [show ¬ ((2 : ℝ) ≤ 0) by norm_num, ↓reduceIte]; ring
  let Φ_ℂ : TauCeti.AmbientIsotopy ℂ :=
    extendEmbeddedIsotopy ι hι_cont hι_inj hι_open_int annulusShiftIsotopy hshift_fix
  have hrange_sub_V : Set.range ι ⊆ V_safe := by
    rw [hι_range]; exact union_subset (union_subset hAin_sub_V hA_sub_V) hAout_sub_V
  have hι_0 : ∀ ζ : Circle, ι (ζ, ⟨0, by norm_num, by norm_num⟩) = (eA (ζ, 0) : ℂ) := fun ζ ↦
    hι_S₂ ζ 0 ⟨by norm_num, by norm_num⟩ ⟨trivial, le_rfl, zero_le_one⟩
  have hι_1 : ∀ ζ : Circle, ι (ζ, ⟨1, by norm_num, by norm_num⟩) = (eA (ζ, 1) : ℂ) := fun ζ ↦
    hι_S₂ ζ 1 ⟨by norm_num, by norm_num⟩ ⟨trivial, zero_le_one, le_rfl⟩
  have hsh01 : ∀ ζ : Circle,
      annulusShiftIsotopy.toContinuousMap (1, (ζ, ⟨0, by norm_num, by norm_num⟩)) =
        (ζ, ⟨1, by norm_num, by norm_num⟩) := fun ζ ↦ by
    rw [annulusShiftIsotopy_apply]; refine Prod.ext rfl (Subtype.ext ?_)
    dsimp only; unfold shiftFwd; simp only [le_rfl, ↓reduceIte]; norm_num
  refine ⟨Set.range ι, Φ_ℂ, isCompact_range hι_cont, hrange_sub_V,
    fun h0 ↦ h0_notV (hrange_sub_V h0),
    hι_range ▸ (subset_union_right.trans subset_union_left),
    fun t w hw ↦ extendEmbeddedFun_out ι hι_cont hι_inj annulusShiftIsotopy t hw,
    fun t w hw ↦ by
      obtain ⟨p, rfl⟩ := hw
      change extendEmbeddedFun ι hι_cont hι_inj annulusShiftIsotopy (t, ι p) ∈ Set.range ι
      rw [extendEmbeddedFun_in]; exact ⟨_, rfl⟩, ?_⟩
  ext w; constructor
  · rintro ⟨v, hvJ, rfl⟩
    rw [← heA0] at hvJ; obtain ⟨⟨ζ, t⟩, ⟨_, ht⟩, rfl⟩ := hvJ; subst ht; dsimp only
    rw [← hι_0 ζ, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change extendEmbeddedFun ι hι_cont hι_inj annulusShiftIsotopy (1, ι _) ∈ sphere (0 : ℂ) 1
    rw [extendEmbeddedFun_in, hsh01 ζ, hι_1 ζ, ← heA1]; exact ⟨(ζ, 1), ⟨trivial, rfl⟩, rfl⟩
  · intro hwS
    rw [← heA1] at hwS; obtain ⟨⟨ζ, t⟩, ⟨_, ht⟩, rfl⟩ := hwS; subst ht; dsimp only
    refine ⟨ι (ζ, ⟨0, by norm_num, by norm_num⟩), by
      rw [hι_0 ζ, ← heA0]; exact ⟨(ζ, 0), ⟨trivial, rfl⟩, rfl⟩, ?_⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change extendEmbeddedFun ι hι_cont hι_inj annulusShiftIsotopy (1, ι _) = _
    rw [extendEmbeddedFun_in, hsh01 ζ, hι_1 ζ]

end PlanarAnnulusShift
end TauCeti.UpperHalfPlane
end
