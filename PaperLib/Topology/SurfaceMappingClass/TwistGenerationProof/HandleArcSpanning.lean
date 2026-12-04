module

public import PaperLib.Topology.SurfaceMappingClass.BrickGraph
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceCurves

import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import PaperLib.Topology.SurfaceMappingClass.AnnulusSpanning
import PaperLib.Topology.SurfaceMappingClass.BigonElimination
import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut
import PaperLib.Topology.SurfaceMappingClass.StripQuad
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSpherePi1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Planar Spanning-Arc Homeomorphisms and Apollonian Möbius Maps

Provides two planar / `OnePoint ℂ` building blocks for `HandleArcMove.lean`:

1. `TopologicalSpace.exists_homeomorph_onePoint_annulus_spanning_arc`: given `0 < r₁ < r₂` and a
   simple arc `α : C(I, ℂ)` spanning `closedAnnulus r₁ r₂` from `r₁` to `r₂` with interior in
   `openAnnulus r₁ r₂`, constructs `φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` fixing
   `(openAnnulus r₁ r₂)ᶜ` pointwise (and fixing `∞`) and mapping `[r₁, r₂]` onto `range α`.
2. `TopologicalSpace.apolloniusMoebius`: explicit `GL (Fin 2) ℂ` Möbius homeomorphism
   `z ↦ (a - (z - mᵢ)) / (a + (z - mᵢ))` (`a = √15 / 2`, `mᵢ = 8i + 2`) mapping the complement of
   the `i`-th handle's two open disks onto `closedAnnulus apollR1 apollR2`, mapping
   `handleLongitudeSeg i` onto `[apollR1, apollR2]`, and mapping the slit complement onto the open
   connected planar domain `slitOpenAnnulus`.

## Main declarations

- `TopologicalSpace.onePointCongr_mem_isotopyIdentitySubgroup_of_fix_compl_ball`
- `TopologicalSpace.exists_homeomorph_onePoint_annulus_spanning_arc`
- `TopologicalSpace.apollA`, `TopologicalSpace.apollR1`, `TopologicalSpace.apollR2`,
  `TopologicalSpace.apolloniusMoebius`, `TopologicalSpace.slitOpenAnnulus`,
  `TopologicalSpace.isOpen_slitOpenAnnulus`, `TopologicalSpace.isConnected_slitOpenAnnulus`
-/

public section

noncomputable section

open Complex Filter Metric Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Spanning-Arc Homeomorphism of `closedAnnulus r₁ r₂` -/

section SpanningArc

/-- Any self-homeomorphism of `ℂ` fixing `{z | R ≤ ‖z‖}` pointwise (`0 < R`) extends via
`Homeomorph.onePointCongr` into `Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)`. -/
theorem onePointCongr_mem_isotopyIdentitySubgroup_of_fix_compl_ball {f : ℂ ≃ₜ ℂ} {R : ℝ}
    (hR : 0 < R) (hfix : ∀ z : ℂ, R ≤ ‖z‖ → f z = z) :
    f.onePointCongr ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  let S : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero R hR.ne').symm
  let f₀ : ℂ ≃ₜ ℂ := S.symm.trans (f.trans S)
  have hf₀_apply (w : ℂ) : f₀ w = R⁻¹ • f (R • w) := rfl
  have hf₀_fix : ∀ w : ℂ, 1 ≤ ‖w‖ → f₀ w = w := fun w hw ↦ by
    rw [hf₀_apply, hfix (R • w) (by rw [norm_smul, Real.norm_of_nonneg hR.le]; nlinarith),
      inv_smul_smul₀ hR.ne']
  have hf₀_bound : ∀ w : ℂ, ‖f₀ w - w‖ ≤ 2 := fun w ↦ by
    by_cases hw : 1 ≤ ‖w‖
    · rw [hf₀_fix w hw, sub_self, norm_zero]; norm_num
    · push Not at hw
      have hfw : ‖f₀ w‖ < 1 := by
        by_contra hle; push Not at hle
        exact hw.not_ge (by simpa [f₀.injective (hf₀_fix (f₀ w) hle)] using hle)
      exact (norm_sub_le (f₀ w) w).trans (by linarith)
  let Φalex := f₀.alexanderIsotopy 2 hf₀_bound
  have hΦalex_fix : ∀ (t : I) (w : ℂ), 1 ≤ ‖w‖ → Φalex.toContinuousMap (t, w) = w :=
    fun t w hw ↦ f₀.alexanderIsotopy_apply_of_le_norm 2 hf₀_bound hf₀_fix t (t.2.2.trans hw)
  let Φ₁ : TauCeti.AmbientIsotopy (OnePoint ℂ) := extendBoundedComplexIsotopy Φalex hΦalex_fix
  have hΦ₁_fin : Φ₁.finalHomeomorph = f₀.onePointCongr := Homeomorph.ext fun x ↦ by
    induction x using OnePoint.rec with
    | infty =>
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        extendBoundedComplexIsotopy_apply_infty]; rfl
    | coe w =>
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        extendBoundedComplexIsotopy_apply_coe, ← TauCeti.AmbientIsotopy.final_apply,
        Homeomorph.alexanderIsotopy_final]; rfl
  have hf₀_mem : f₀.onePointCongr ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₁, hΦ₁_fin⟩
  have hconj : f.onePointCongr = S.symm.onePointCongr * f₀.onePointCongr * S.onePointCongr := by
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change (f z : OnePoint ℂ) = (S.symm (f₀ (S z)) : OnePoint ℂ)
      simp [f₀]
  rw [hconj, show S.onePointCongr = S.symm.onePointCongr⁻¹ from by
    ext x; induction x using OnePoint.rec <;> rfl]
  exact (Homeomorph.instNormalIsotopyIdentitySubgroup (OnePoint ℂ)).conj_mem _ hf₀_mem _

private lemma isOpen_openAnnulus {r₁ r₂ : ℝ} : IsOpen (openAnnulus r₁ r₂) := by
  have heq : openAnnulus r₁ r₂ = {z : ℂ | r₁ < ‖z‖} ∩ {z : ℂ | ‖z‖ < r₂} := by
    ext z; simp [mem_openAnnulus_iff]
  rw [heq]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

private lemma isConnected_openAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    IsConnected (openAnnulus r₁ r₂) := by
  let g : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hdom : IsConnected ((Set.univ : Set ℝ) ×ˢ Ioo r₁ r₂) :=
    isConnected_univ.prod (isConnected_Ioo hr₁₂)
  have hrange : g '' ((Set.univ : Set ℝ) ×ˢ Ioo r₁ r₂) = openAnnulus r₁ r₂ := by
    ext z; simp only [mem_image, mem_prod, mem_univ, true_and, mem_openAnnulus_iff]
    constructor
    · rintro ⟨⟨θ, r⟩, ⟨hr1, hr2⟩, rfl⟩
      have hnorm : ‖g (θ, r)‖ = r := by
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm]; exact ⟨hr1, hr2⟩
    · rintro ⟨hz1, hz2⟩
      let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (by linarith)]⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
      refine ⟨(θ, ‖z‖), ⟨hz1, hz2⟩, ?_⟩
      dsimp only [g]
      have hθ' : Complex.exp ((θ : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
        simpa [Circle.coe_exp, u] using congrArg Subtype.val hθ
      rw [hθ', mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
  rw [← hrange]
  exact hdom.image g hg_cont.continuousOn

private lemma exists_lift_spanning_arc {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {α : C(I, ℂ)} (hα0 : α 0 = (r₁ : ℂ)) (hα1 : α 1 = (r₂ : ℂ))
    (hα_open : ∀ t ∈ Ioo (0 : I) 1, α t ∈ openAnnulus r₁ r₂) :
    ∃ (β₀ : C(I, ℂ)) (k : ℤ),
      (∀ t : I, annulusMap r₁ r₂ (β₀ t) = α t) ∧
      β₀ 0 = 0 ∧
      β₀ 1 = (k : ℝ) + Complex.I ∧
      (∀ t ∈ Ioo (0 : I) 1, (β₀ t).im ∈ Ioo (0 : ℝ) 1) := by
  have hα_ann : ∀ t : I, α t ∈ closedAnnulus r₁ r₂ := fun t ↦ by
    by_cases h0 : t = 0
    · subst h0; rw [hα0, mem_closedAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
      exact ⟨le_rfl, hr₁₂.le⟩
    · by_cases h1 : t = 1
      · subst h1; rw [hα1, mem_closedAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg (hr₁.trans hr₁₂).le]
        exact ⟨hr₁₂.le, le_rfl⟩
      · have ho := mem_openAnnulus_iff.mp
          (hα_open t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩)
        exact ⟨ho.1.le, ho.2.le⟩
  have hne : ∀ t : I, α t ≠ 0 := fun t h ↦ by
    have := (mem_closedAnnulus_iff.mp (hα_ann t)).1; rw [h, norm_zero] at this; linarith
  let u := dirPath (⟨α, rfl, rfl⟩ : Path (α 0) (α 1)) hne
  obtain ⟨θ, hθ⟩ := Circle.exists_lift u
  have hθ0_exp : Circle.exp (θ 0) = 1 := by
    rw [hθ 0]; apply Subtype.ext
    change (dirPath (⟨α, rfl, rfl⟩ : Path (α 0) (α 1)) hne 0 : ℂ) = 1
    rw [coe_dirPath_apply]; change α 0 / (‖α 0‖ : ℂ) = 1
    rw [hα0, Complex.norm_real, Real.norm_of_nonneg hr₁.le,
      div_self (Complex.ofReal_ne_zero.mpr hr₁.ne')]
  have hθ1_exp : Circle.exp (θ 1) = 1 := by
    rw [hθ 1]; apply Subtype.ext
    change (dirPath (⟨α, rfl, rfl⟩ : Path (α 0) (α 1)) hne 1 : ℂ) = 1
    rw [coe_dirPath_apply]; change α 1 / (‖α 1‖ : ℂ) = 1
    rw [hα1, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hr₁₂).le,
      div_self (Complex.ofReal_ne_zero.mpr (hr₁.trans hr₁₂).ne')]
  obtain ⟨m₀, hm₀⟩ := Complex.exp_eq_one_iff.mp (by
    simpa [Circle.coe_exp] using congrArg Subtype.val hθ0_exp)
  obtain ⟨m₁, hm₁⟩ := Complex.exp_eq_one_iff.mp (by
    simpa [Circle.coe_exp] using congrArg Subtype.val hθ1_exp)
  have hθ0_eq : θ 0 = m₀ * (2 * Real.pi) := by
    have := congrArg Complex.im hm₀
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, intCast_re,
      mul_re, re_ofNat, sub_zero, intCast_im, zero_mul] at this
    linarith
  have hθ1_eq : θ 1 = m₁ * (2 * Real.pi) := by
    have := congrArg Complex.im hm₁
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, intCast_re,
      mul_re, re_ofNat, sub_zero, intCast_im, zero_mul] at this
    linarith
  let f : I → ℂ := fun t ↦
    ((θ t / (2 * Real.pi) - (m₀ : ℝ) : ℝ) : ℂ) +
      (((‖α t‖ - r₁) / (r₂ - r₁) : ℝ) : ℂ) * Complex.I
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hre_f (t : I) : (f t).re = θ t / (2 * Real.pi) - (m₀ : ℝ) := by
    dsimp only [f]
    rw [add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]; ring
  have him_f (t : I) : (f t).im = (‖α t‖ - r₁) / (r₂ - r₁) := by
    dsimp only [f]
    rw [add_im, ofReal_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]; ring
  refine ⟨⟨f, hf_cont⟩, m₁ - m₀, fun t ↦ ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · change ((r₁ + (r₂ - r₁) * (f t).im : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((f t).re : ℂ)) = α t
    rw [him_f t, hre_f t]
    have hr : r₁ + (r₂ - r₁) * ((‖α t‖ - r₁) / (r₂ - r₁)) = ‖α t‖ := by
      field_simp [(sub_pos.mpr hr₁₂).ne']; ring
    rw [hr]
    have harg : 2 * Real.pi * Complex.I * ((θ t / (2 * Real.pi) - (m₀ : ℝ) : ℝ) : ℂ) =
        (θ t : ℂ) * Complex.I + ((-m₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hu_t : Complex.exp ((θ t : ℂ) * Complex.I) = α t / (‖α t‖ : ℂ) := by
      simpa [Circle.coe_exp, u, coe_dirPath_apply] using congrArg Subtype.val (hθ t)
    rw [hu_t, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t)))]
  · change f 0 = 0
    apply Complex.ext
    · rw [hre_f 0, hθ0_eq]; simp [Real.pi_ne_zero]
    · rw [him_f 0, hα0, Complex.norm_real, Real.norm_of_nonneg hr₁.le]; simp
  · change f 1 = ((m₁ - m₀ : ℤ) : ℝ) + Complex.I
    apply Complex.ext
    · rw [hre_f 1, hθ1_eq, add_re, ofReal_re, I_re, add_zero]
      push_cast; field_simp [Real.pi_ne_zero]
    · rw [him_f 1, hα1, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hr₁₂).le,
        div_self (sub_pos.mpr hr₁₂).ne']; simp
  · change (f t).im ∈ Ioo (0 : ℝ) 1
    rw [him_f t, mem_Ioo]
    have ho := mem_openAnnulus_iff.mp (hα_open t ht)
    exact ⟨div_pos (sub_pos.mpr ho.1) (sub_pos.mpr hr₁₂),
      (div_lt_one (sub_pos.mpr hr₁₂)).mpr (by linarith [ho.2])⟩

/-- **Spanning-arc homeomorphism on `OnePoint ℂ`**: given `0 < r₁ < r₂` and a simple arc
`α : C(I, ℂ)` from `r₁` to `r₂` with open interior in `openAnnulus r₁ r₂`, produces
`φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` fixing `(openAnnulus r₁ r₂)ᶜ` pointwise and
mapping the real segment `[r₁, r₂]` onto `range α`. -/
theorem exists_homeomorph_onePoint_annulus_spanning_arc
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {α : C(I, ℂ)} (hα_inj : Function.Injective α)
    (hα0 : α 0 = (r₁ : ℂ)) (hα1 : α 1 = (r₂ : ℂ))
    (hα_open : ∀ t ∈ Ioo (0 : I) 1, α t ∈ openAnnulus r₁ r₂) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ z : ℂ, z ∉ openAnnulus r₁ r₂ → φ (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      φ OnePoint.infty = OnePoint.infty ∧
      φ '' (((↑) : ℂ → OnePoint ℂ) ''
          (Set.range fun t : I ↦ ((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ))) =
        ((↑) : ℂ → OnePoint ℂ) '' Set.range α := by
  classical
  obtain ⟨β₀, k, hβ₀_map, hβ₀0, hβ₀1, hβ₀_open⟩ :=
    exists_lift_spanning_arc hr₁ hr₁₂ hα0 hα1 hα_open
  let β : ℤ → C(I, ℂ) := fun n ↦
    ⟨fun t ↦ β₀ t + (n : ℝ), β₀.continuous.add continuous_const⟩
  have hβ_map (n : ℤ) (t : I) : annulusMap r₁ r₂ (β n t) = α t := by
    change annulusMap r₁ r₂ (β₀ t + (n : ℝ)) = α t
    rw [annulusMap_add_int, hβ₀_map]
  have hβ_inj (n : ℤ) : Function.Injective (β n) := fun s t hst ↦
    hα_inj (by rw [← hβ_map n s, ← hβ_map n t, hst])
  have hβ0 (n : ℤ) : (β n 0).im = 0 := by simp [β, hβ₀0]
  have hβ1 (n : ℤ) : (β n 1).im = 1 := by simp [β, hβ₀1]
  have hβ_open (n : ℤ) (t : I) (ht : t ∈ Ioo (0 : I) 1) : (β n t).im ∈ Ioo (0 : ℝ) 1 := by
    simpa [β] using hβ₀_open t ht
  have hβ_disj : ∀ n m : ℤ, n ≠ m → Disjoint (range (β n)) (range (β m)) := by
    intro n m hnm
    rw [disjoint_left]; rintro z ⟨s, rfl⟩ ⟨t, ht⟩
    have hst : s = t := hα_inj (by rw [← hβ_map n s, ← hβ_map m t, ht])
    subst hst
    have hre := congrArg Complex.re ht
    simp only [β, ContinuousMap.coe_mk, add_re, ofReal_re] at hre
    exact hnm (Int.cast_injective (by linarith : (n : ℝ) = m))
  have hβ_bot : ∀ n m : ℤ, n < m → (β n 0).re < (β m 0).re := by
    intro n m hnm; simp only [β, ContinuousMap.coe_mk, hβ₀0, zero_add, ofReal_re]
    exact_mod_cast hnm
  have hβ_top : ∀ n m : ℤ, n < m → (β n 1).re < (β m 1).re := by
    intro n m hnm
    simp only [β, ContinuousMap.coe_mk, hβ₀1, add_re, ofReal_re, I_re, add_zero]
    have : (n : ℝ) < m := by exact_mod_cast hnm
    linarith
  have hJ0 : IsJordanCurve (stripQuadBdy (β 0) (β 1)) :=
    stripQuad_isJordanCurve (hβ_inj 0) (hβ_inj 1) (hβ0 0) (hβ1 0) (hβ_open 0)
      (hβ0 1) (hβ1 1) (hβ_open 1) (hβ_disj 0 1 (by omega))
  let bot : Path (β 0 0) (β 1 0) := segPath (β 0 0) (β 1 0)
  let top : Path (β 0 1) (β 1 1) := segPath (β 0 1) (β 1 1)
  let lft : Path (β 0 0) (β 0 1) := ⟨β 0, rfl, rfl⟩
  let rgt : Path (β 1 0) (β 1 1) := ⟨β 1, rfl, rfl⟩
  have hJ_eq : range bot ∪ range top ∪ range lft ∪ range rgt = stripQuadBdy (β 0) (β 1) := by
    rw [stripQuadBdy_def]; simp [bot, top, lft, rgt, segPath_range]
  have hβ_eq0 (n : ℤ) (t : I) (ht : (β n t).im = 0) : t = 0 := by
    by_contra h0; by_cases h1 : t = 1
    · subst h1; linarith [hβ1 n]
    · linarith [(hβ_open n t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩).1]
  have hβ_eq1 (n : ℤ) (t : I) (ht : (β n t).im = 1) : t = 1 := by
    by_contra h1; by_cases h0 : t = 0
    · subst h0; linarith [hβ0 n]
    · linarith [(hβ_open n t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩).2]
  have hbl : range bot ∩ range lft = {β 0 0} := by
    ext z; simp only [mem_inter_iff, mem_singleton_iff, bot, lft, segPath_range]
    refine ⟨?_, by rintro rfl; exact ⟨left_mem_segment ℝ _ _, ⟨0, rfl⟩⟩⟩
    rintro ⟨hb, ⟨t, rfl⟩⟩
    have him := mem_segment_im_eq hb ((hβ0 0).trans (hβ0 1).symm)
    rw [hβ0 0] at him; rw [hβ_eq0 0 t him]; rfl
  have hbr : range bot ∩ range rgt = {β 1 0} := by
    ext z; simp only [mem_inter_iff, mem_singleton_iff, bot, rgt, segPath_range]
    refine ⟨?_, by rintro rfl; exact ⟨right_mem_segment ℝ _ _, ⟨0, rfl⟩⟩⟩
    rintro ⟨hb, ⟨t, rfl⟩⟩
    have him := mem_segment_im_eq hb ((hβ0 0).trans (hβ0 1).symm)
    rw [hβ0 0] at him; rw [hβ_eq0 1 t him]; rfl
  have htl : range top ∩ range lft = {β 0 1} := by
    ext z; simp only [mem_inter_iff, mem_singleton_iff, top, lft, segPath_range]
    refine ⟨?_, by rintro rfl; exact ⟨left_mem_segment ℝ _ _, ⟨1, rfl⟩⟩⟩
    rintro ⟨ht, ⟨t, rfl⟩⟩
    have him := mem_segment_im_eq ht ((hβ1 0).trans (hβ1 1).symm)
    rw [hβ1 0] at him; rw [hβ_eq1 0 t him]; rfl
  have htr : range top ∩ range rgt = {β 1 1} := by
    ext z; simp only [mem_inter_iff, mem_singleton_iff, top, rgt, segPath_range]
    refine ⟨?_, by rintro rfl; exact ⟨right_mem_segment ℝ _ _, ⟨1, rfl⟩⟩⟩
    rintro ⟨ht, ⟨t, rfl⟩⟩
    have him := mem_segment_im_eq ht ((hβ1 0).trans (hβ1 1).symm)
    rw [hβ1 0] at him; rw [hβ_eq1 1 t him]; rfl
  have hbt : Disjoint (range bot) (range top) := by
    rw [disjoint_left]; intro z hb ht; rw [segPath_range] at hb ht
    have i0 := mem_segment_im_eq hb ((hβ0 0).trans (hβ0 1).symm)
    have i1 := mem_segment_im_eq ht ((hβ1 0).trans (hβ1 1).symm)
    linarith [hβ0 0, hβ1 0]
  have hbot_inj : Function.Injective bot := segPath_injective fun h ↦
    disjoint_left.mp (hβ_disj 0 1 (by omega)) (mem_range_self 0) (h ▸ mem_range_self 0)
  have htop_inj : Function.Injective top := segPath_injective fun h ↦
    disjoint_left.mp (hβ_disj 0 1 (by omega)) (mem_range_self 1) (h ▸ mem_range_self 1)
  obtain ⟨G, hG_bot, hG_top, hG_lft, hG_rgt, hG_open⟩ :=
    exists_homeomorph_unitSquare_filledHull_fourSides hbot_inj htop_inj (hβ_inj 0) (hβ_inj 1)
      hbl hbr htl htr hbt (hβ_disj 0 1 (by omega)) (hJ_eq ▸ hJ0)
  have hG_im_Icc (w : unitSquare) : (G w : ℂ).im ∈ Icc (0 : ℝ) 1 := by
    have hmem : (G w : ℂ) ∈ filledHull (stripQuadBdy (β 0) (β 1)) := hJ_eq ▸ (G w).2
    by_cases hJ : (G w : ℂ) ∈ stripQuadBdy (β 0) (β 1)
    · rw [stripQuadBdy_def] at hJ
      rcases hJ with ((hb | ht) | ⟨t, ht⟩) | ⟨t, ht⟩
      · have hi := mem_segment_im_eq hb ((hβ0 0).trans (hβ0 1).symm)
        rw [hβ0 0] at hi; rw [hi]; exact ⟨le_rfl, zero_le_one⟩
      · have hi := mem_segment_im_eq ht ((hβ1 0).trans (hβ1 1).symm)
        rw [hβ1 0] at hi; rw [hi]; exact ⟨zero_le_one, le_rfl⟩
      · rw [← ht]
        by_cases h0 : t = 0
        · subst h0; rw [hβ0 0]; exact ⟨le_rfl, zero_le_one⟩
        · by_cases h1 : t = 1
          · subst h1; rw [hβ1 0]; exact ⟨zero_le_one, le_rfl⟩
          · have ho := hβ_open 0 t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
            exact ⟨ho.1.le, ho.2.le⟩
      · rw [← ht]
        by_cases h0 : t = 0
        · subst h0; rw [hβ0 1]; exact ⟨le_rfl, zero_le_one⟩
        · by_cases h1 : t = 1
          · subst h1; rw [hβ1 1]; exact ⟨zero_le_one, le_rfl⟩
          · have ho := hβ_open 1 t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
            exact ⟨ho.1.le, ho.2.le⟩
    · have hIn : (G w : ℂ) ∈ jordanInside (stripQuadBdy (β 0) (β 1)) :=
        mem_jordanInside_iff.mpr ⟨hmem, hJ⟩
      have ho := stripQuad_jordanInside_im_mem_Ioo hJ0 (hβ0 0) (hβ1 0) (hβ_open 0)
        (hβ0 1) (hβ1 1) (hβ_open 1) (hβ_bot 0 1 (by omega)) (hβ_top 0 1 (by omega)) hIn
      exact ⟨ho.1.le, ho.2.le⟩
  have hG_im_Ioo (w : unitSquare) (hw : 0 < w.1.im ∧ w.1.im < 1) :
      (G w : ℂ).im ∈ Ioo (0 : ℝ) 1 := by
    by_cases h0 : w.1.re = 0
    · let t : I := ⟨w.1.im, hw.1.le, hw.2.le⟩
      have hweq : w = ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩ :=
        Subtype.ext (Complex.ext (by simp [h0]) (by simp [t]))
      rw [hweq, hG_lft t]; exact hβ_open 0 t ⟨hw.1, hw.2⟩
    · by_cases h1 : w.1.re = 1
      · let t : I := ⟨w.1.im, hw.1.le, hw.2.le⟩
        have hweq : w = ⟨1 + (t : ℝ) * Complex.I, mem_unitSquare_of_rgt t⟩ :=
          Subtype.ext (Complex.ext (by simp [h1]) (by simp [t]))
        rw [hweq, hG_rgt t]; exact hβ_open 1 t ⟨hw.1, hw.2⟩
      · have hopen : w.1 ∈ openUnitSquare := by
          have hsq := mem_unitSquare_iff.mp w.2
          exact ⟨⟨lt_of_le_of_ne hsq.1.1 (Ne.symm h0), lt_of_le_of_ne hsq.1.2 h1⟩, hw⟩
        have hIn : (G w : ℂ) ∈ jordanInside (stripQuadBdy (β 0) (β 1)) := hJ_eq ▸ hG_open w hopen
        exact stripQuad_jordanInside_im_mem_Ioo hJ0 (hβ0 0) (hβ1 0) (hβ_open 0)
          (hβ0 1) (hβ1 1) (hβ_open 1) (hβ_bot 0 1 (by omega)) (hβ_top 0 1 (by omega)) hIn
  have hq_mem (w : unitSquare) : annulusMap r₁ r₂ w.1 ∈ closedAnnulus r₁ r₂ := by
    have hsq := mem_unitSquare_iff.mp w.2
    rw [mem_closedAnnulus_iff, norm_annulusMap hr₁ hr₁₂ hsq.2.1]
    exact ⟨by nlinarith [hsq.2.1], by nlinarith [hsq.2.2]⟩
  let q : unitSquare → closedAnnulus r₁ r₂ := fun w ↦ ⟨annulusMap r₁ r₂ w.1, hq_mem w⟩
  have hq_cont : Continuous q :=
    ((continuous_annulusMap r₁ r₂).comp continuous_subtype_val).subtype_mk hq_mem
  have hq_surj : Function.Surjective q := by
    rintro ⟨z, hz1, hz2⟩
    let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (by linarith)]⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
    let x : ℝ := Int.fract (θ / (2 * Real.pi))
    let y : ℝ := (‖z‖ - r₁) / (r₂ - r₁)
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hy : y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (sub_pos.mpr hr₁₂).le,
       (div_le_one (sub_pos.mpr hr₁₂)).mpr (by linarith)⟩
    refine ⟨⟨(x : ℂ) + (y : ℂ) * Complex.I, by
      rw [mem_unitSquare_iff]; simp [hx, hy]⟩, Subtype.ext ?_⟩
    change ((r₁ + (r₂ - r₁) * ((x : ℂ) + (y : ℂ) * Complex.I).im : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) + (y : ℂ) * Complex.I).re : ℂ)) = z
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, add_re, mul_re, sub_zero]
    have hr : r₁ + (r₂ - r₁) * y = ‖z‖ := by
      dsimp only [y]; field_simp [(sub_pos.mpr hr₁₂).ne']; ring
    rw [hr]
    have hx_eq : (x : ℂ) = (θ / (2 * Real.pi) : ℝ) - (⌊θ / (2 * Real.pi)⌋ : ℤ) := by
      dsimp only [x]; rw [Int.fract]; push_cast; rfl
    have harg : 2 * Real.pi * Complex.I * (x : ℂ) =
        (θ : ℂ) * Complex.I + ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hx_eq]; push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hu' : Complex.exp ((θ : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
      simpa [Circle.coe_exp, u] using congrArg Subtype.val hθ
    rw [hu', mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
  have hunitSq_compact : IsCompact unitSquare := by
    have heq : unitSquare = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      ext z; simp only [mem_unitSquare_iff, mem_image, mem_prod]
      exact ⟨fun h ↦ ⟨(z.re, z.im), h, by simp⟩, by rintro ⟨⟨a, b⟩, h, rfl⟩; simpa using h⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hq_quot : Topology.IsQuotientMap q := by
    have : CompactSpace unitSquare := isCompact_iff_compactSpace.mp hunitSq_compact
    exact (hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj)
  have hG_ann_mem (w : unitSquare) : annulusMap r₁ r₂ (G w : ℂ) ∈ closedAnnulus r₁ r₂ := by
    have him := hG_im_Icc w
    rw [mem_closedAnnulus_iff, norm_annulusMap hr₁ hr₁₂ him.1]
    exact ⟨by nlinarith [him.1], by nlinarith [him.2]⟩
  have hq_eq_imp : ∀ w₁ w₂ : unitSquare, q w₁ = q w₂ →
      annulusMap r₁ r₂ (G w₁ : ℂ) = annulusMap r₁ r₂ (G w₂ : ℂ) := by
    intro w₁ w₂ hq12
    have hsq1 := mem_unitSquare_iff.mp w₁.2
    have hsq2 := mem_unitSquare_iff.mp w₂.2
    obtain ⟨him, n, hre⟩ := (annulusMap_eq_iff hr₁ hr₁₂ hsq1.2.1 hsq2.2.1).mp
      (congrArg Subtype.val hq12)
    have hn_cases : n = 0 ∨ n = 1 ∨ n = -1 := by
      have h1 : (-1 : ℝ) ≤ (n : ℝ) := by linarith [hsq1.1.1, hsq2.1.2]
      have h2 : (n : ℝ) ≤ 1 := by linarith [hsq1.1.2, hsq2.1.1]
      have h1' : (-1 : ℤ) ≤ n := by exact_mod_cast h1
      have h2' : n ≤ (1 : ℤ) := by exact_mod_cast h2
      omega
    rcases hn_cases with rfl | rfl | rfl
    · have hw : w₁ = w₂ := Subtype.ext (Complex.ext (by simpa using hre) him)
      rw [hw]
    · push_cast at hre
      have hw1_re : w₁.1.re = 1 := by linarith [hsq1.1.2, hsq2.1.1]
      have hw2_re : w₂.1.re = 0 := by linarith [hsq1.1.2, hsq2.1.1]
      let t : I := ⟨w₁.1.im, hsq1.2⟩
      have hw1 : w₁ = ⟨1 + (t : ℝ) * Complex.I, mem_unitSquare_of_rgt t⟩ :=
        Subtype.ext (Complex.ext (by simp [hw1_re]) (by simp [t]))
      have hw2 : w₂ = ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩ :=
        Subtype.ext (Complex.ext (by simp [hw2_re]) (by simp [t, him]))
      rw [hw1, hw2, hG_rgt t, hG_lft t]
      change annulusMap r₁ r₂ (β 1 t) = annulusMap r₁ r₂ (β 0 t)
      rw [hβ_map 1 t, hβ_map 0 t]
    · push_cast at hre
      have hw1_re : w₁.1.re = 0 := by linarith [hsq1.1.1, hsq2.1.2]
      have hw2_re : w₂.1.re = 1 := by linarith [hsq1.1.1, hsq2.1.2]
      let t : I := ⟨w₁.1.im, hsq1.2⟩
      have hw1 : w₁ = ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩ :=
        Subtype.ext (Complex.ext (by simp [hw1_re]) (by simp [t]))
      have hw2 : w₂ = ⟨1 + (t : ℝ) * Complex.I, mem_unitSquare_of_rgt t⟩ :=
        Subtype.ext (Complex.ext (by simp [hw2_re]) (by simp [t, him]))
      rw [hw1, hw2, hG_lft t, hG_rgt t]
      change annulusMap r₁ r₂ (β 0 t) = annulusMap r₁ r₂ (β 1 t)
      rw [hβ_map 0 t, hβ_map 1 t]
  let fAnn : closedAnnulus r₁ r₂ → closedAnnulus r₁ r₂ :=
    fun z ↦ ⟨annulusMap r₁ r₂ (G (hq_surj z).choose : ℂ), hG_ann_mem _⟩
  have hfAnn_q (w : unitSquare) :
      (fAnn (q w) : ℂ) = annulusMap r₁ r₂ (G w : ℂ) :=
    hq_eq_imp _ w (hq_surj (q w)).choose_spec
  have hfAnn_cont : Continuous fAnn := by
    rw [hq_quot.continuous_iff]
    have hcomp : fAnn ∘ q = fun w ↦ ⟨annulusMap r₁ r₂ (G w : ℂ), hG_ann_mem w⟩ :=
      funext fun w ↦ Subtype.ext (hfAnn_q w)
    rw [hcomp]
    exact ((continuous_annulusMap r₁ r₂).comp (continuous_subtype_val.comp G.continuous)).subtype_mk
      hG_ann_mem
  have hfAnn_inj : Function.Injective fAnn := by
    intro z₁ z₂ h12
    obtain ⟨w₁, rfl⟩ := hq_surj z₁
    obtain ⟨w₂, rfl⟩ := hq_surj z₂
    have hmap : annulusMap r₁ r₂ (G w₁ : ℂ) = annulusMap r₁ r₂ (G w₂ : ℂ) := by
      simpa [hfAnn_q] using congrArg Subtype.val h12
    obtain ⟨hm_im, m, hm_re⟩ :=
      (annulusMap_eq_iff hr₁ hr₁₂ (hG_im_Icc w₁).1 (hG_im_Icc w₂).1).mp hmap
    have hGw_shift : (G w₁ : ℂ) = (G w₂ : ℂ) + (m : ℝ) :=
      Complex.ext (by simpa using hm_re) (by simpa using hm_im)
    by_cases hm0 : m = 0
    · subst hm0
      have hw : w₁ = w₂ := G.injective (Subtype.ext (by simpa using hGw_shift))
      rw [hw]
    · have hshift_mem (w : unitSquare) (n : ℤ) :
          (G w : ℂ) + (n : ℝ) ∈ filledHull (stripQuadBdy (β n) (β (n + 1))) := by
        have hGw0 : (G w : ℂ) ∈ filledHull (stripQuadBdy (β 0) (β 1)) := hJ_eq ▸ (G w).2
        have hT : (fun z : ℂ ↦ z + (n : ℝ)) '' filledHull (stripQuadBdy (β 0) (β 1)) =
            filledHull ((fun z : ℂ ↦ z + (n : ℝ)) '' stripQuadBdy (β 0) (β 1)) := by
          let τ : ℂ ≃ₜ ℂ := Homeomorph.addRight ((n : ℝ) : ℂ)
          have hτ_lip : LipschitzWith 1 τ := (isometry_add_right ((n : ℝ) : ℂ)).lipschitzWith
          have hτs_lip : LipschitzWith 1 τ.symm :=
            (isometry_add_right (-((n : ℝ) : ℂ))).lipschitzWith
          have hcc : ∀ x : ℂ, τ '' connectedComponentIn (stripQuadBdy (β 0) (β 1))ᶜ x =
              connectedComponentIn (τ '' stripQuadBdy (β 0) (β 1))ᶜ (τ x) := fun x ↦ by
            have hcompl : τ '' (stripQuadBdy (β 0) (β 1))ᶜ = (τ '' stripQuadBdy (β 0) (β 1))ᶜ :=
              Set.image_compl_eq τ.bijective
            rw [← hcompl]
            by_cases hx : x ∈ (stripQuadBdy (β 0) (β 1))ᶜ
            · exact τ.image_connectedComponentIn hx
            · have htx : τ x ∉ τ '' (stripQuadBdy (β 0) (β 1))ᶜ := fun ⟨y, hy, hyx⟩ ↦
                hx (τ.injective hyx ▸ hy)
              have he1 : connectedComponentIn (stripQuadBdy (β 0) (β 1))ᶜ x = ∅ :=
                Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
                  hx (connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩)
              have he2 : connectedComponentIn (τ '' (stripQuadBdy (β 0) (β 1))ᶜ) (τ x) = ∅ :=
                Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
                  htx (connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩)
              rw [he1, he2, image_empty]
          change τ '' filledHull (stripQuadBdy (β 0) (β 1)) =
            filledHull (τ '' stripQuadBdy (β 0) (β 1))
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩
            rw [mem_filledHull_iff] at hx ⊢
            rw [← hcc x]
            exact hτ_lip.isBounded_image hx
          · intro hy
            refine ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩
            rw [mem_filledHull_iff] at hy ⊢
            have hby : Bornology.IsBounded
                (τ '' connectedComponentIn (stripQuadBdy (β 0) (β 1))ᶜ (τ.symm y)) := by
              rw [hcc, τ.apply_symm_apply]; exact hy
            have hpre := hτs_lip.isBounded_image hby
            rwa [← Set.image_comp, show (τ.symm ∘ τ) = id from funext τ.symm_apply_apply,
              Set.image_id] at hpre
        have htrBdy : (fun z : ℂ ↦ z + (n : ℝ)) '' stripQuadBdy (β 0) (β 1) =
            stripQuadBdy (β n) (β (n + 1)) := by
          have h1 := translate_stripQuadBdy (β 0) (β 1) n
          have hb0 : (⟨fun t ↦ (β 0) t + (n : ℝ),
              (β 0).continuous.add continuous_const⟩ : C(I, ℂ)) = β n := by
            ext t; simp [β]
          have hb1 : (⟨fun t ↦ (β 1) t + (n : ℝ),
              (β 1).continuous.add continuous_const⟩ : C(I, ℂ)) = β (n + 1) := by
            ext t; simp [β]; ring
          change ⇑(Homeomorph.addRight ((n : ℝ) : ℂ)) '' stripQuadBdy (β 0) (β 1) = _
          rw [← h1, hb0, hb1]
        rw [← htrBdy, ← hT]
        exact mem_image_of_mem _ hGw0
      have hcase : ∀ u₁ u₂ : unitSquare, ∀ d : ℤ, 0 < d → (G u₁ : ℂ) = (G u₂ : ℂ) + (d : ℝ) →
          q u₁ = q u₂ := by
        intro u₁ u₂ d hd hu
        have hmem0 : (G u₁ : ℂ) ∈ filledHull (stripQuadBdy (β 0) (β 1)) := hJ_eq ▸ (G u₁).2
        have hmemd : (G u₁ : ℂ) ∈ filledHull (stripQuadBdy (β d) (β (d + 1))) := by
          rw [hu]; exact hshift_mem u₂ d
        have hd_info := stripQuad_filledHull_inter_disjoint hβ_inj hβ0 hβ1 hβ_open hβ_disj
          hβ_bot hβ_top hd
        by_cases hd1 : d = 1
        · subst hd1
          have hβ1_mem : (G u₁ : ℂ) ∈ range (β 1) := hd_info.2.2 rfl ⟨hmem0, hmemd⟩
          obtain ⟨t, ht⟩ := hβ1_mem
          have hu1 : u₁ = ⟨1 + (t : ℝ) * Complex.I, mem_unitSquare_of_rgt t⟩ :=
            G.injective (Subtype.ext (by rw [← ht, hG_rgt t]; rfl))
          have hu2_eq : (G u₂ : ℂ) = β 0 t := by
            have hβ10 : β 1 t = β 0 t + 1 := by simp [β]
            have h1 : (G u₂ : ℂ) + 1 = β 0 t + 1 := by
              have hu' : (G u₁ : ℂ) = (G u₂ : ℂ) + 1 := by simpa using hu
              rw [← hβ10, ht, hu']
            exact add_right_cancel h1
          have hu2 : u₂ = ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩ :=
            G.injective (Subtype.ext (by rw [hu2_eq, hG_lft t]; rfl))
          apply Subtype.ext
          change annulusMap r₁ r₂ u₁.1 = annulusMap r₁ r₂ u₂.1
          rw [hu1, hu2]
          change annulusMap r₁ r₂ (1 + (t : ℝ) * Complex.I) = annulusMap r₁ r₂ ((t : ℝ) * Complex.I)
          have hadd : (1 : ℂ) + (t : ℝ) * Complex.I =
              ((t : ℝ) * Complex.I) + (((1 : ℤ) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hadd, annulusMap_add_int]
        · have hd_gt : (0 : ℤ) + 1 < d := by omega
          exact (disjoint_left.mp (hd_info.2.1 hd_gt) hmem0 hmemd).elim
      rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
      · have hneg : (G w₂ : ℂ) = (G w₁ : ℂ) + ((-m : ℤ) : ℝ) := by
          push_cast; linear_combination -hGw_shift
        exact (hcase w₂ w₁ (-m) (by omega) hneg).symm
      · exact hcase w₁ w₂ m hm_pos hGw_shift
  have hfAnn_fix_bdy : ∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ ∨ ‖(z : ℂ)‖ = r₂ → fAnn z = z := by
    intro z hnorm
    obtain ⟨w, rfl⟩ := hq_surj z
    have hsq := mem_unitSquare_iff.mp w.2
    have hn : ‖(q w : ℂ)‖ = r₁ + (r₂ - r₁) * w.1.im := norm_annulusMap hr₁ hr₁₂ hsq.2.1
    apply Subtype.ext; rw [hfAnn_q]
    rcases hnorm with h1 | h2
    · have him0 : w.1.im = 0 := by nlinarith
      let s : I := ⟨w.1.re, hsq.1⟩
      have hweq : w = ⟨(s : ℝ), mem_unitSquare_of_bot s⟩ :=
        Subtype.ext (Complex.ext (by simp [s]) (by simp [him0]))
      rw [hweq, hG_bot s]
      change annulusMap r₁ r₂ (bot s) = annulusMap r₁ r₂ (s : ℝ)
      have hbot_s : bot s = (s : ℝ) := by
        change (1 - (s : ℝ)) • β 0 0 + (s : ℝ) • β 1 0 = (s : ℝ)
        simp [β, hβ₀0, Complex.real_smul]
      rw [hbot_s]
    · have him1 : w.1.im = 1 := by nlinarith
      let s : I := ⟨w.1.re, hsq.1⟩
      have hweq : w = ⟨(s : ℝ) + Complex.I, mem_unitSquare_of_top s⟩ :=
        Subtype.ext (Complex.ext (by simp [s]) (by simp [him1]))
      rw [hweq, hG_top s]
      change annulusMap r₁ r₂ (top s) = annulusMap r₁ r₂ ((s : ℝ) + Complex.I)
      have htop_s : top s = ((s : ℝ) + Complex.I) + ((k : ℝ) : ℂ) := by
        change (1 - (s : ℝ)) • β 0 1 + (s : ℝ) • β 1 1 = ((s : ℝ) + Complex.I) + ((k : ℝ) : ℂ)
        simp only [β, ContinuousMap.coe_mk, hβ₀1, Int.cast_zero, Int.cast_one, Complex.real_smul]
        push_cast; ring
      rw [htop_s, annulusMap_add_int]
  have hfAnn_open_maps : ∀ z : closedAnnulus r₁ r₂, (z : ℂ) ∈ openAnnulus r₁ r₂ →
      (fAnn z : ℂ) ∈ openAnnulus r₁ r₂ := by
    intro z hz
    obtain ⟨w, rfl⟩ := hq_surj z
    have hsq := mem_unitSquare_iff.mp w.2
    have hn : ‖(q w : ℂ)‖ = r₁ + (r₂ - r₁) * w.1.im := norm_annulusMap hr₁ hr₁₂ hsq.2.1
    have hzo := mem_openAnnulus_iff.mp hz
    have hw_im : 0 < w.1.im ∧ w.1.im < 1 := ⟨by nlinarith, by nlinarith⟩
    have hGim := hG_im_Ioo w hw_im
    rw [hfAnn_q, mem_openAnnulus_iff, norm_annulusMap hr₁ hr₁₂ hGim.1.le]
    exact ⟨by nlinarith [hGim.1], by nlinarith [hGim.2]⟩
  have hfAnn_surj : Function.Surjective fAnn := by
    let F₀ : ℂ → ℂ := fun z ↦
      if h : z ∈ closedAnnulus r₁ r₂ then (fAnn ⟨z, h⟩ : ℂ) else z
    have hopen_sub_cl : openAnnulus r₁ r₂ ⊆ closedAnnulus r₁ r₂ := fun z hz ↦ by
      have ho := mem_openAnnulus_iff.mp hz
      exact mem_closedAnnulus_iff.mpr ⟨ho.1.le, ho.2.le⟩
    have hF₀_cont : ContinuousOn F₀ (openAnnulus r₁ r₂) := by
      have hfun : ContinuousOn (fun z : ℂ ↦ if h : z ∈ closedAnnulus r₁ r₂ then
          (fAnn ⟨z, h⟩ : ℂ) else z) (closedAnnulus r₁ r₂) := by
        have hcomp : Continuous (fun z : closedAnnulus r₁ r₂ ↦ (fAnn z : ℂ)) :=
          continuous_subtype_val.comp hfAnn_cont
        rw [continuousOn_iff_continuous_domRestrict]
        convert hcomp using 1
        ext ⟨z, hz⟩
        simp [Set.domRestrict, hz]
      exact hfun.mono hopen_sub_cl
    have hF₀_inj : Set.InjOn F₀ (openAnnulus r₁ r₂) := by
      intro a ha b hb hab
      have ha' := hopen_sub_cl ha
      have hb' := hopen_sub_cl hb
      simp only [F₀, ha', hb', ↓reduceDIte] at hab
      exact congrArg Subtype.val (hfAnn_inj (Subtype.ext hab))
    have hOpen_img : IsOpen (F₀ '' openAnnulus r₁ r₂) :=
      Homeomorph.MappingClassGroup.isOpen_image_of_continuous_injective_plane
        isOpen_openAnnulus hF₀_cont hF₀_inj
    have hSub_img : F₀ '' openAnnulus r₁ r₂ ⊆ openAnnulus r₁ r₂ := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hopen_sub_cl hz
      simp only [F₀, hz', ↓reduceDIte]
      exact hfAnn_open_maps ⟨z, hz'⟩ hz
    have hNe_img : (F₀ '' openAnnulus r₁ r₂).Nonempty := by
      have hmid : (((r₁ + r₂) / 2 : ℝ) : ℂ) ∈ openAnnulus r₁ r₂ := by
        rw [mem_openAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact ⟨by linarith, by linarith⟩
      exact ⟨_, mem_image_of_mem _ hmid⟩
    have hCl_img : (F₀ '' openAnnulus r₁ r₂) =
        ((fun z : closedAnnulus r₁ r₂ ↦ (fAnn z : ℂ)) '' Set.univ) ∩ openAnnulus r₁ r₂ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' := hopen_sub_cl hz
        refine ⟨⟨⟨z, hz'⟩, mem_univ _, ?_⟩, ?_⟩
        · simp only [F₀, hz', ↓reduceDIte]
        · simp only [F₀, hz', ↓reduceDIte]
          exact hfAnn_open_maps ⟨z, hz'⟩ hz
      · rintro ⟨⟨z, -, rfl⟩, hyo⟩
        dsimp only at hyo
        have hzo : (z : ℂ) ∈ openAnnulus r₁ r₂ := by
          have hzann := mem_closedAnnulus_iff.mp z.2
          rw [mem_openAnnulus_iff]
          refine ⟨lt_of_le_of_ne hzann.1 fun heq ↦ ?_, lt_of_le_of_ne hzann.2 fun heq ↦ ?_⟩
          · have hfix := congrArg Subtype.val (hfAnn_fix_bdy z (Or.inl heq.symm))
            rw [hfix] at hyo; linarith [(mem_openAnnulus_iff.mp hyo).1]
          · have hfix := congrArg Subtype.val (hfAnn_fix_bdy z (Or.inr heq))
            rw [hfix] at hyo; linarith [(mem_openAnnulus_iff.mp hyo).2]
        exact ⟨z, hzo, by simp only [F₀, z.2, ↓reduceDIte]⟩
    have hClosedAnn_compact : IsCompact (closedAnnulus r₁ r₂) := by
      have hsub : closedAnnulus r₁ r₂ ⊆ Metric.closedBall (0 : ℂ) r₂ := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_closedAnnulus_iff.mp hz).2
      have hcl : IsClosed (closedAnnulus r₁ r₂) := by
        have heq : closedAnnulus r₁ r₂ = {z : ℂ | r₁ ≤ ‖z‖} ∩ {z : ℂ | ‖z‖ ≤ r₂} := by
          ext z; simp [mem_closedAnnulus_iff]
        rw [heq]
        exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset hcl hsub
    have hImg_closed : IsClosed ((fun z : closedAnnulus r₁ r₂ ↦ (fAnn z : ℂ)) '' Set.univ) := by
      have : CompactSpace (closedAnnulus r₁ r₂) :=
        isCompact_iff_compactSpace.mp hClosedAnn_compact
      exact (isCompact_univ.image (continuous_subtype_val.comp hfAnn_cont)).isClosed
    have hOpen_eq : F₀ '' openAnnulus r₁ r₂ = openAnnulus r₁ r₂ := by
      have hconn := isConnected_openAnnulus hr₁ hr₁₂
      by_contra hne
      have hcompl_ne : (openAnnulus r₁ r₂ \ (F₀ '' openAnnulus r₁ r₂)).Nonempty :=
        Set.sdiff_nonempty.mpr fun h ↦ hne (hSub_img.antisymm h)
      have hdisj : openAnnulus r₁ r₂ ⊆ (F₀ '' openAnnulus r₁ r₂) ∪
          ((fun z : closedAnnulus r₁ r₂ ↦ (fAnn z : ℂ)) '' Set.univ)ᶜ := fun y hy ↦ by
        by_cases hmem : y ∈ F₀ '' openAnnulus r₁ r₂
        · exact Or.inl hmem
        · refine Or.inr fun hcl ↦ hmem ?_
          rw [hCl_img]; exact ⟨hcl, hy⟩
      have h1 : (openAnnulus r₁ r₂ ∩ (F₀ '' openAnnulus r₁ r₂)).Nonempty :=
        hNe_img.mono (subset_inter hSub_img Subset.rfl)
      have h2 : (openAnnulus r₁ r₂ ∩
          ((fun z : closedAnnulus r₁ r₂ ↦ (fAnn z : ℂ)) '' Set.univ)ᶜ).Nonempty := by
        obtain ⟨y, hyo, hynot⟩ := hcompl_ne
        exact ⟨y, hyo, fun hcl ↦ hynot (by rw [hCl_img]; exact ⟨hcl, hyo⟩)⟩
      obtain ⟨y, hyo, hy1, hy2⟩ :=
        hconn.isPreconnected _ _ hOpen_img hImg_closed.isOpen_compl hdisj h1 h2
      rw [hCl_img] at hy1
      exact hy2 hy1.1
    intro y
    have hyann := mem_closedAnnulus_iff.mp y.2
    by_cases h1 : ‖(y : ℂ)‖ = r₁
    · exact ⟨y, hfAnn_fix_bdy y (Or.inl h1)⟩
    · by_cases h2 : ‖(y : ℂ)‖ = r₂
      · exact ⟨y, hfAnn_fix_bdy y (Or.inr h2)⟩
      · have hyo : (y : ℂ) ∈ openAnnulus r₁ r₂ :=
          mem_openAnnulus_iff.mpr ⟨lt_of_le_of_ne hyann.1 (Ne.symm h1), lt_of_le_of_ne hyann.2 h2⟩
        rw [← hOpen_eq] at hyo
        obtain ⟨z, hzo, hzy⟩ := hyo
        have hz' := hopen_sub_cl hzo
        simp only [F₀, hz', ↓reduceDIte] at hzy
        exact ⟨⟨z, hz'⟩, Subtype.ext hzy⟩
  have hopen_sub_cl : openAnnulus r₁ r₂ ⊆ closedAnnulus r₁ r₂ := fun z hz ↦ by
    have ho := mem_openAnnulus_iff.mp hz
    exact mem_closedAnnulus_iff.mpr ⟨ho.1.le, ho.2.le⟩
  have hClosedAnn_compact : IsCompact (closedAnnulus r₁ r₂) := by
    have hsub : closedAnnulus r₁ r₂ ⊆ Metric.closedBall (0 : ℂ) r₂ := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_closedAnnulus_iff.mp hz).2
    have hcl : IsClosed (closedAnnulus r₁ r₂) := by
      have heq : closedAnnulus r₁ r₂ = {z : ℂ | r₁ ≤ ‖z‖} ∩ {z : ℂ | ‖z‖ ≤ r₂} := by
        ext z; simp [mem_closedAnnulus_iff]
      rw [heq]
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset hcl hsub
  have : CompactSpace (closedAnnulus r₁ r₂) := isCompact_iff_compactSpace.mp hClosedAnn_compact
  let eAnn : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fAnn ⟨hfAnn_inj, hfAnn_surj⟩)
      hfAnn_cont
  have heAnn_apply (z : closedAnnulus r₁ r₂) : eAnn z = fAnn z := rfl
  have heAnn_symm_fix : ∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ ∨ ‖(z : ℂ)‖ = r₂ →
      eAnn.symm z = z := fun z hz ↦ by
    apply eAnn.injective; rw [eAnn.apply_symm_apply, heAnn_apply, hfAnn_fix_bdy z hz]
  let fC : ℂ → ℂ := fun z ↦
    if h : z ∈ closedAnnulus r₁ r₂ then (eAnn ⟨z, h⟩ : ℂ) else z
  let gC : ℂ → ℂ := fun z ↦
    if h : z ∈ closedAnnulus r₁ r₂ then (eAnn.symm ⟨z, h⟩ : ℂ) else z
  have hfC_cont : Continuous fC := by
    have hcl1 : IsClosed (closedAnnulus r₁ r₂) := hClosedAnn_compact.isClosed
    have hcl2 : IsClosed (openAnnulus r₁ r₂)ᶜ := isOpen_openAnnulus.isClosed_compl
    have hunion : closedAnnulus r₁ r₂ ∪ (openAnnulus r₁ r₂)ᶜ = Set.univ := by
      ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : z ∈ openAnnulus r₁ r₂
      · exact Or.inl (hopen_sub_cl h)
      · exact Or.inr h
    have hcont1 : ContinuousOn fC (closedAnnulus r₁ r₂) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert (continuous_subtype_val.comp eAnn.continuous) using 1
      ext ⟨z, hz⟩
      simp only [Set.domRestrict, Function.comp_apply, fC, hz, ↓reduceDIte]
    have hcont2 : ContinuousOn fC (openAnnulus r₁ r₂)ᶜ := by
      refine continuousOn_id.congr fun z hz ↦ ?_
      dsimp only [fC]; split_ifs with hcl
      · have hcl' := mem_closedAnnulus_iff.mp hcl
        have hnot : ¬ (r₁ < ‖z‖ ∧ ‖z‖ < r₂) := by simpa [mem_openAnnulus_iff] using hz
        have hbdy : ‖z‖ = r₁ ∨ ‖z‖ = r₂ := by
          by_cases h1 : ‖z‖ = r₁
          · exact Or.inl h1
          · refine Or.inr (le_antisymm hcl'.2 ?_)
            by_contra hlt; push Not at hlt
            exact hnot ⟨lt_of_le_of_ne hcl'.1 (Ne.symm h1), hlt⟩
        exact congrArg Subtype.val (hfAnn_fix_bdy ⟨z, hcl⟩ hbdy)
      · rfl
    rw [← continuousOn_univ, ← hunion]
    exact hcont1.union_of_isClosed hcont2 hcl1 hcl2
  have hgC_cont : Continuous gC := by
    have hcl1 : IsClosed (closedAnnulus r₁ r₂) := hClosedAnn_compact.isClosed
    have hcl2 : IsClosed (openAnnulus r₁ r₂)ᶜ := isOpen_openAnnulus.isClosed_compl
    have hunion : closedAnnulus r₁ r₂ ∪ (openAnnulus r₁ r₂)ᶜ = Set.univ := by
      ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : z ∈ openAnnulus r₁ r₂
      · exact Or.inl (hopen_sub_cl h)
      · exact Or.inr h
    have hcont1 : ContinuousOn gC (closedAnnulus r₁ r₂) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert (continuous_subtype_val.comp eAnn.symm.continuous) using 1
      ext ⟨z, hz⟩
      simp only [Set.domRestrict, Function.comp_apply, gC, hz, ↓reduceDIte]
    have hcont2 : ContinuousOn gC (openAnnulus r₁ r₂)ᶜ := by
      refine continuousOn_id.congr fun z hz ↦ ?_
      dsimp only [gC]; split_ifs with hcl
      · have hcl' := mem_closedAnnulus_iff.mp hcl
        have hnot : ¬ (r₁ < ‖z‖ ∧ ‖z‖ < r₂) := by simpa [mem_openAnnulus_iff] using hz
        have hbdy : ‖z‖ = r₁ ∨ ‖z‖ = r₂ := by
          by_cases h1 : ‖z‖ = r₁
          · exact Or.inl h1
          · refine Or.inr (le_antisymm hcl'.2 ?_)
            by_contra hlt; push Not at hlt
            exact hnot ⟨lt_of_le_of_ne hcl'.1 (Ne.symm h1), hlt⟩
        exact congrArg Subtype.val (heAnn_symm_fix ⟨z, hcl⟩ hbdy)
      · rfl
    rw [← continuousOn_univ, ← hunion]
    exact hcont1.union_of_isClosed hcont2 hcl1 hcl2
  let fHomeo : ℂ ≃ₜ ℂ :=
    { toFun := fC
      invFun := gC
      left_inv := fun z ↦ by
        by_cases h1 : z ∈ closedAnnulus r₁ r₂
        · simp only [fC, gC, h1, ↓reduceDIte, Subtype.coe_prop, Subtype.coe_eta,
            Homeomorph.symm_apply_apply]
        · simp only [fC, gC, h1, ↓reduceDIte]
      right_inv := fun z ↦ by
        by_cases h1 : z ∈ closedAnnulus r₁ r₂
        · simp only [fC, gC, h1, ↓reduceDIte, Subtype.coe_prop, Subtype.coe_eta,
            Homeomorph.apply_symm_apply]
        · simp only [fC, gC, h1, ↓reduceDIte]
      continuous_toFun := hfC_cont
      continuous_invFun := hgC_cont }
  have hfHomeo_fix_compl : ∀ z : ℂ, z ∉ openAnnulus r₁ r₂ → fHomeo z = z := fun z hz ↦ by
    change fC z = z; dsimp only [fC]; split_ifs with hcl
    · have hcl' := mem_closedAnnulus_iff.mp hcl
      have hnot : ¬ (r₁ < ‖z‖ ∧ ‖z‖ < r₂) := by simpa [mem_openAnnulus_iff] using hz
      have hbdy : ‖z‖ = r₁ ∨ ‖z‖ = r₂ := by
        by_cases h1 : ‖z‖ = r₁
        · exact Or.inl h1
        · refine Or.inr (le_antisymm hcl'.2 ?_)
          by_contra hlt; push Not at hlt
          exact hnot ⟨lt_of_le_of_ne hcl'.1 (Ne.symm h1), hlt⟩
      exact congrArg Subtype.val (hfAnn_fix_bdy ⟨z, hcl⟩ hbdy)
    · rfl
  have hfHomeo_mem : fHomeo.onePointCongr ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    onePointCongr_mem_isotopyIdentitySubgroup_of_fix_compl_ball (hr₁.trans hr₁₂) fun z hz ↦
      hfHomeo_fix_compl z fun ho ↦ (mem_openAnnulus_iff.mp ho).2.not_ge hz
  have hfHomeo_seg (t : I) :
      fHomeo.onePointCongr ((((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ) : OnePoint ℂ)) =
        (α t : OnePoint ℂ) := by
    change (fHomeo ((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ) : OnePoint ℂ) = (α t : OnePoint ℂ)
    congr 1
    let w : unitSquare := ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩
    have hqw : (q w : ℂ) = ((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ) := by
      change ((r₁ + (r₂ - r₁) * ((t : ℝ) * Complex.I).im : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((t : ℝ) * Complex.I).re : ℂ)) = _
      simp [mul_comm]
    have hcl : ((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ) ∈ closedAnnulus r₁ r₂ := hqw ▸ (q w).2
    change fC _ = α t
    simp only [fC, hcl, ↓reduceDIte]
    have hsub : (⟨((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ), hcl⟩ : closedAnnulus r₁ r₂) = q w :=
      Subtype.ext hqw.symm
    rw [hsub, heAnn_apply, hfAnn_q w, hG_lft t]
    exact hβ_map 0 t
  refine ⟨fHomeo.onePointCongr, hfHomeo_mem, fun z hz ↦ ?_, rfl, ?_⟩
  · change (fHomeo z : OnePoint ℂ) = (z : OnePoint ℂ)
    rw [hfHomeo_fix_compl z hz]
  · ext x; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨α t, ⟨t, rfl⟩, (hfHomeo_seg t).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(((r₁ + (t : ℝ) * (r₂ - r₁) : ℝ) : ℂ) : OnePoint ℂ),
        ⟨_, ⟨t, rfl⟩, rfl⟩, hfHomeo_seg t⟩

end SpanningArc

/-! ### Section 2: Apollonian Möbius Map for Handle `i` -/

section ApollonianMoebius

/-- Apollonian half-distance `a = √15 / 2` for the two disks of radius `1 / 2` at distance `4`. -/
def apollA : ℝ := Real.sqrt 15 / 2

/-- Inner Apollonian radius `4 - √15`. -/
def apollR1 : ℝ := 4 - Real.sqrt 15

/-- Outer Apollonian radius `4 + √15`. -/
def apollR2 : ℝ := 4 + Real.sqrt 15

/-- Midpoint `8 * i + 2` between the `i`-th handle's two seam disks `D_{2i}` and `D_{2i+1}`. -/
def handleMidpoint (i : ℕ) : ℝ := 4 * ((2 * i : ℕ) : ℝ) + 2

theorem apollA_sq : apollA ^ 2 = 15 / 4 := by
  unfold apollA; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem apollA_pos : 0 < apollA := by
  unfold apollA; positivity

theorem apollA_gt_three_halves : (3 / 2 : ℝ) < apollA := by
  unfold apollA
  have h : (3 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem apollA_lt_two : apollA < 2 := by
  unfold apollA
  have h : Real.sqrt 15 < (4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem apollR1_pos : 0 < apollR1 := by
  unfold apollR1
  have h : Real.sqrt 15 < (4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem apollR1_lt_one : apollR1 < 1 := by
  unfold apollR1
  have h : (3 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem one_lt_apollR2 : 1 < apollR2 := by
  unfold apollR2; linarith [Real.sqrt_nonneg 15]

theorem apollR1_lt_apollR2 : apollR1 < apollR2 := apollR1_lt_one.trans one_lt_apollR2

@[simp]
theorem apollR1_mul_apollR2 : apollR1 * apollR2 = 1 := by
  unfold apollR1 apollR2
  have h : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Matrix `!![-1, mᵢ + a; 1, -(mᵢ - a)]` in `GL (Fin 2) ℂ` representing the Apollonian Möbius
transformation `z ↦ (a - (z - mᵢ)) / (a + (z - mᵢ))`. -/
def apolloniusMatrix (i : ℕ) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(-1 : ℂ), ((handleMidpoint i + apollA : ℝ) : ℂ);
       (1 : ℂ), -((handleMidpoint i - apollA : ℝ) : ℂ)]
    (by
      rw [Matrix.det_fin_two_of]
      have h : (-1 : ℂ) * -((handleMidpoint i - apollA : ℝ) : ℂ) -
          ((handleMidpoint i + apollA : ℝ) : ℂ) * 1 = ((-2 * apollA : ℝ) : ℂ) := by
        push_cast; ring
      rw [h, Complex.ofReal_ne_zero]
      linarith [apollA_pos])

/-- Explicit Möbius homeomorphism of `OnePoint ℂ` sending the complement of the `i`-th handle's two
open disks onto `closedAnnulus apollR1 apollR2` and `handleLongitudeSeg i` onto
`[apollR1, apollR2]`. -/
def apolloniusMoebius (i : ℕ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.smul (apolloniusMatrix i)

@[simp]
theorem apolloniusMoebius_infty (i : ℕ) :
    apolloniusMoebius i OnePoint.infty = ((-1 : ℂ) : OnePoint ℂ) := by
  change apolloniusMatrix i • (OnePoint.infty : OnePoint ℂ) = _
  rw [OnePoint.smul_infty_eq_ite]
  simp [apolloniusMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem apolloniusMoebius_pole (i : ℕ) :
    apolloniusMoebius i (((handleMidpoint i - apollA : ℝ) : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  change apolloniusMatrix i • (((handleMidpoint i - apollA : ℝ) : ℂ) : OnePoint ℂ) = OnePoint.infty
  rw [OnePoint.smul_some_eq_ite]
  simp [apolloniusMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem apolloniusMoebius_coe_of_ne (i : ℕ) {z : ℂ}
    (hz : z ≠ ((handleMidpoint i - apollA : ℝ) : ℂ)) :
    apolloniusMoebius i (z : OnePoint ℂ) =
      ((((apollA : ℂ) - (z - (handleMidpoint i : ℂ))) /
        ((apollA : ℂ) + (z - (handleMidpoint i : ℂ)))) : OnePoint ℂ) := by
  have hden : z + ((apollA : ℂ) - (handleMidpoint i : ℂ)) ≠ 0 := by
    intro h; apply hz; push_cast; linear_combination h
  have hstep :
      apolloniusMatrix i • (z : OnePoint ℂ) =
        if z + ((apollA : ℂ) - (handleMidpoint i : ℂ)) = 0 then OnePoint.infty
        else (((-z + ((handleMidpoint i : ℂ) + (apollA : ℂ))) /
          (z + ((apollA : ℂ) - (handleMidpoint i : ℂ)))) : OnePoint ℂ) := by
    rw [OnePoint.smul_some_eq_ite]
    simp [apolloniusMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  change apolloniusMatrix i • (z : OnePoint ℂ) = _
  rw [hstep, ite_eq_right (fun h ↦ absurd h hden)]
  congr 1; ring

private lemma apoll_norm_sq_sub_R1 (w : ℂ) :
    ‖(apollA : ℂ) - w‖ ^ 2 - apollR1 ^ 2 * ‖(apollA : ℂ) + w‖ ^ 2 =
      4 * apollA * apollR1 * (‖w - 2‖ ^ 2 - 1 / 4) := by
  have h1 : ‖(apollA : ℂ) - w‖ ^ 2 = (apollA - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖(apollA : ℂ) + w‖ ^ 2 = (apollA + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h3 : ‖w - 2‖ ^ 2 = (w.re - 2) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [h1, h2, h3]
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  unfold apollA apollR1
  nlinarith

private lemma apoll_norm_sq_sub_R2 (w : ℂ) :
    apollR2 ^ 2 * ‖(apollA : ℂ) + w‖ ^ 2 - ‖(apollA : ℂ) - w‖ ^ 2 =
      4 * apollA * apollR2 * (‖w + 2‖ ^ 2 - 1 / 4) := by
  have h1 : ‖(apollA : ℂ) - w‖ ^ 2 = (apollA - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖(apollA : ℂ) + w‖ ^ 2 = (apollA + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h3 : ‖w + 2‖ ^ 2 = (w.re + 2) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [h1, h2, h3]
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  unfold apollA apollR2
  nlinarith

private lemma pole_mem_ball_left (i : ℕ) :
    ((handleMidpoint i - apollA : ℝ) : ℂ) ∈ Metric.ball ((4 * ((2 * i : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : ((handleMidpoint i - apollA : ℝ) : ℂ) - (4 * ((2 * i : ℕ) : ℝ) : ℂ) =
      ((2 - apollA : ℝ) : ℂ) := by
    unfold handleMidpoint; push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith [apollA_lt_two])]
  linarith [apollA_gt_three_halves]

private lemma pole_notMem_closedBall_right (i : ℕ) :
    ((handleMidpoint i - apollA : ℝ) : ℂ) ∉
      Metric.closedBall ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le]
  have hsub : ((handleMidpoint i - apollA : ℝ) : ℂ) - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) =
      ((-(2 + apollA) : ℝ) : ℂ) := by
    unfold handleMidpoint; push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by linarith [apollA_pos])]
  linarith [apollA_pos]

private lemma sub_handleMidpoint_sub_two (i : ℕ) (z : ℂ) :
    (z - (handleMidpoint i : ℂ)) - 2 = z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) := by
  unfold handleMidpoint; push_cast; ring

private lemma sub_handleMidpoint_add_two (i : ℕ) (z : ℂ) :
    (z - (handleMidpoint i : ℂ)) + 2 = z - (4 * ((2 * i : ℕ) : ℝ) : ℂ) := by
  unfold handleMidpoint; push_cast; ring

theorem apolloniusMoebius_mem_ball_R1_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) apollR1 ↔
      x ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [apolloniusMoebius_infty]
    constructor
    · rintro ⟨w, hw, hw'⟩
      have hweq : w = -1 := OnePoint.coe_injective hw'
      subst hweq
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_one] at hw
      linarith [apollR1_lt_one]
    · rintro ⟨w, -, h⟩; exact absurd h (OnePoint.coe_ne_infty w)
  | coe z =>
    by_cases hpole : z = ((handleMidpoint i - apollA : ℝ) : ℂ)
    · subst hpole
      rw [apolloniusMoebius_pole]
      constructor
      · rintro ⟨w, -, h⟩; exact absurd h (OnePoint.coe_ne_infty w)
      · rintro ⟨w, hw, hweq⟩
        have := OnePoint.coe_injective hweq; subst this
        exact absurd (Metric.ball_subset_closedBall hw) (pole_notMem_closedBall_right i)
    · rw [apolloniusMoebius_coe_of_ne i hpole]
      have hden : (apollA : ℂ) + (z - (handleMidpoint i : ℂ)) ≠ 0 := fun h ↦ hpole <| by
        push_cast; linear_combination h
      have hden_pos : 0 < ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ := norm_pos_iff.mpr hden
      have hfac : 0 < 4 * apollA * apollR1 := by
        have := apollA_pos; have := apollR1_pos; positivity
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_ball, dist_eq_norm,
        sub_zero, norm_div]
      rw [div_lt_iff₀ hden_pos]
      have hsq_iff : ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ <
          apollR1 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ ↔
          ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ ^ 2 <
            (apollR1 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖) ^ 2 := by
        constructor
        · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
        · intro h; exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg apollR1_pos.le hden_pos.le) h
      rw [hsq_iff, mul_pow, ← sub_lt_zero, apoll_norm_sq_sub_R1, sub_handleMidpoint_sub_two]
      constructor
      · intro h
        have hlt : ‖z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt
      · intro h
        have hlt : ‖z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
        nlinarith

theorem apolloniusMoebius_mem_closedBall_R1_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) apollR1 ↔
      x ∈ ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [apolloniusMoebius_infty]
    constructor
    · rintro ⟨w, hw, hw'⟩
      have hweq : w = -1 := OnePoint.coe_injective hw'
      subst hweq
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_one] at hw
      linarith [apollR1_lt_one]
    · rintro ⟨w, -, h⟩; exact absurd h (OnePoint.coe_ne_infty w)
  | coe z =>
    by_cases hpole : z = ((handleMidpoint i - apollA : ℝ) : ℂ)
    · subst hpole
      rw [apolloniusMoebius_pole]
      constructor
      · rintro ⟨w, -, h⟩; exact absurd h (OnePoint.coe_ne_infty w)
      · rintro ⟨w, hw, hweq⟩
        have := OnePoint.coe_injective hweq; subst this
        exact absurd hw (pole_notMem_closedBall_right i)
    · rw [apolloniusMoebius_coe_of_ne i hpole]
      have hden : (apollA : ℂ) + (z - (handleMidpoint i : ℂ)) ≠ 0 := fun h ↦ hpole <| by
        push_cast; linear_combination h
      have hden_pos : 0 < ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ := norm_pos_iff.mpr hden
      have hfac : 0 < 4 * apollA * apollR1 := by
        have := apollA_pos; have := apollR1_pos; positivity
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        dist_eq_norm, sub_zero, norm_div]
      rw [div_le_iff₀ hden_pos]
      have hsq_iff : ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ ≤
          apollR1 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ ↔
          ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ ^ 2 ≤
            (apollR1 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖) ^ 2 := by
        constructor
        · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
        · intro h
          exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg apollR1_pos.le hden_pos.le) h
      rw [hsq_iff, mul_pow, ← sub_nonpos, apoll_norm_sq_sub_R1, sub_handleMidpoint_sub_two]
      constructor
      · intro h
        have hle : ‖z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hle
      · intro h
        have hle : ‖z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith

theorem apolloniusMoebius_mem_closedBall_R2_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) apollR2 ↔
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball ((4 * ((2 * i : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [apolloniusMoebius_infty]
    refine ⟨fun _ ⟨w, _, h⟩ ↦ OnePoint.coe_ne_infty w h, fun _ ↦ ⟨-1, ?_, rfl⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_one]
    exact one_lt_apollR2.le
  | coe z =>
    by_cases hpole : z = ((handleMidpoint i - apollA : ℝ) : ℂ)
    · subst hpole
      rw [apolloniusMoebius_pole]
      refine ⟨fun ⟨w, _, h⟩ ↦ absurd h (OnePoint.coe_ne_infty w), fun h ↦ absurd ?_ h⟩
      exact ⟨_, pole_mem_ball_left i, rfl⟩
    · rw [apolloniusMoebius_coe_of_ne i hpole]
      have hden : (apollA : ℂ) + (z - (handleMidpoint i : ℂ)) ≠ 0 := fun h ↦ hpole <| by
        push_cast; linear_combination h
      have hden_pos : 0 < ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ := norm_pos_iff.mpr hden
      have hR2_pos : 0 < apollR2 := apollR1_pos.trans apollR1_lt_apollR2
      have hfac : 0 < 4 * apollA * apollR2 := by
        have := apollA_pos; positivity
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        Metric.mem_ball, dist_eq_norm, sub_zero, norm_div, not_lt]
      rw [div_le_iff₀ hden_pos]
      have hsq_iff : ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ ≤
          apollR2 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ ↔
          ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ ^ 2 ≤
            (apollR2 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖) ^ 2 := by
        constructor
        · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
        · intro h; exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hR2_pos.le hden_pos.le) h
      rw [hsq_iff, mul_pow, ← sub_nonneg, apoll_norm_sq_sub_R2, sub_handleMidpoint_add_two]
      constructor
      · intro h
        have hge : (1 / 2 : ℝ) ^ 2 ≤ ‖z - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ ^ 2 := by nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hge
      · intro h
        have hge : (1 / 2 : ℝ) ^ 2 ≤ ‖z - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h 2
        nlinarith

theorem apolloniusMoebius_mem_ball_R2_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) apollR2 ↔
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((4 * ((2 * i : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [apolloniusMoebius_infty]
    refine ⟨fun _ ⟨w, _, h⟩ ↦ OnePoint.coe_ne_infty w h, fun _ ↦ ⟨-1, ?_, rfl⟩⟩
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_one]
    exact one_lt_apollR2
  | coe z =>
    by_cases hpole : z = ((handleMidpoint i - apollA : ℝ) : ℂ)
    · subst hpole
      rw [apolloniusMoebius_pole]
      refine ⟨fun ⟨w, _, h⟩ ↦ absurd h (OnePoint.coe_ne_infty w), fun h ↦ absurd ?_ h⟩
      exact ⟨_, Metric.ball_subset_closedBall (pole_mem_ball_left i), rfl⟩
    · rw [apolloniusMoebius_coe_of_ne i hpole]
      have hden : (apollA : ℂ) + (z - (handleMidpoint i : ℂ)) ≠ 0 := fun h ↦ hpole <| by
        push_cast; linear_combination h
      have hden_pos : 0 < ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ := norm_pos_iff.mpr hden
      have hR2_pos : 0 < apollR2 := apollR1_pos.trans apollR1_lt_apollR2
      have hfac : 0 < 4 * apollA * apollR2 := by
        have := apollA_pos; positivity
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        Metric.mem_ball, dist_eq_norm, sub_zero, norm_div, not_le]
      rw [div_lt_iff₀ hden_pos]
      have hsq_iff : ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ <
          apollR2 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ ↔
          ‖(apollA : ℂ) - (z - (handleMidpoint i : ℂ))‖ ^ 2 <
            (apollR2 * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖) ^ 2 := by
        constructor
        · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
        · intro h; exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hR2_pos.le hden_pos.le) h
      rw [hsq_iff, mul_pow, ← sub_pos, apoll_norm_sq_sub_R2, sub_handleMidpoint_add_two]
      constructor
      · intro h
        have hgt : (1 / 2 : ℝ) ^ 2 < ‖z - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hgt
      · intro h
        have hgt : (1 / 2 : ℝ) ^ 2 < ‖z - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ ^ 2 :=
          pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        nlinarith

theorem apolloniusMoebius_mem_closedAnnulus_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedAnnulus apollR1 apollR2 ↔
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball ((4 * ((2 * i : ℕ) : ℝ) : ℂ)) (1 / 2) ∧
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  rw [← apolloniusMoebius_mem_closedBall_R2_iff, ← apolloniusMoebius_mem_ball_R1_iff]
  generalize apolloniusMoebius i x = y
  induction y using OnePoint.rec with
  | infty =>
    simp only [mem_image, OnePoint.coe_ne_infty, and_false, exists_false, false_iff, not_and,
      not_false_eq_true]
    intro h; exact h.elim
  | coe w =>
    simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_closedAnnulus_iff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    exact and_comm

theorem apolloniusMoebius_mem_openAnnulus_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' openAnnulus apollR1 apollR2 ↔
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((4 * ((2 * i : ℕ) : ℝ) : ℂ)) (1 / 2) ∧
      x ∉ ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)) (1 / 2) := by
  rw [← apolloniusMoebius_mem_ball_R2_iff, ← apolloniusMoebius_mem_closedBall_R1_iff]
  generalize apolloniusMoebius i x = y
  induction y using OnePoint.rec with
  | infty =>
    simp only [mem_image, OnePoint.coe_ne_infty, and_false, exists_false, false_iff, not_and,
      not_false_eq_true]
    intro h; exact h.elim
  | coe w =>
    simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_openAnnulus_iff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_le]
    exact and_comm

theorem apolloniusMoebius_seamRightPt_one (i : ℕ) :
    apolloniusMoebius i (seamRightPt i 1) = ((apollR1 : ℂ) : OnePoint ℂ) := by
  rw [seamRightPt_def, seamRightComplex_def]
  have hne : (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) - 1 / 2 * star (1 : Circle).1 ≠
      ((handleMidpoint i - apollA : ℝ) : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp [handleMidpoint] at hre
    linarith [apollA_gt_three_halves]
  rw [apolloniusMoebius_coe_of_ne i hne]
  congr 1
  have hnum : (apollA : ℂ) -
      ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) - 1 / 2 * star (1 : Circle).1 - (handleMidpoint i : ℂ)) =
      ((apollA - 3 / 2 : ℝ) : ℂ) := by
    unfold handleMidpoint; simp only [Circle.coe_one, star_one, mul_one]; push_cast; ring
  have hden : (apollA : ℂ) +
      ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) - 1 / 2 * star (1 : Circle).1 - (handleMidpoint i : ℂ)) =
      ((apollA + 3 / 2 : ℝ) : ℂ) := by
    unfold handleMidpoint; simp only [Circle.coe_one, star_one, mul_one]; push_cast; ring
  rw [hnum, hden, ← Complex.ofReal_div]
  congr 1
  have hpos : apollA + 3 / 2 ≠ 0 := by linarith [apollA_pos]
  rw [div_eq_iff hpos]
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  unfold apollA apollR1; nlinarith

theorem apolloniusMoebius_seamLeftPt_one (i : ℕ) :
    apolloniusMoebius i (seamLeftPt i 1) = ((apollR2 : ℂ) : OnePoint ℂ) := by
  rw [seamLeftPt_def, seamLeftComplex_def]
  have hne : (4 * ((2 * i : ℕ) : ℝ) : ℂ) + 1 / 2 * (1 : Circle).1 ≠
      ((handleMidpoint i - apollA : ℝ) : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp [handleMidpoint] at hre
    linarith [apollA_gt_three_halves]
  rw [apolloniusMoebius_coe_of_ne i hne]
  congr 1
  have hnum : (apollA : ℂ) -
      ((4 * ((2 * i : ℕ) : ℝ) : ℂ) + 1 / 2 * (1 : Circle).1 - (handleMidpoint i : ℂ)) =
      ((apollA + 3 / 2 : ℝ) : ℂ) := by
    unfold handleMidpoint; simp only [Circle.coe_one, mul_one]; push_cast; ring
  have hden : (apollA : ℂ) +
      ((4 * ((2 * i : ℕ) : ℝ) : ℂ) + 1 / 2 * (1 : Circle).1 - (handleMidpoint i : ℂ)) =
      ((apollA - 3 / 2 : ℝ) : ℂ) := by
    unfold handleMidpoint; simp only [Circle.coe_one, mul_one]; push_cast; ring
  rw [hnum, hden, ← Complex.ofReal_div]
  congr 1
  have hpos : apollA - 3 / 2 ≠ 0 := by linarith [apollA_gt_three_halves]
  rw [div_eq_iff hpos]
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  unfold apollA apollR2; nlinarith

theorem apolloniusMoebius_image_handleLongitudeSeg (i : ℕ) :
    apolloniusMoebius i '' (((↑) : ℂ → OnePoint ℂ) '' Set.range (handleLongitudeSeg i)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        (Set.range fun t : I ↦ ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ)) := by
  have hlon_val (s : I) :
      apolloniusMoebius i (handleLongitudeSeg i s : OnePoint ℂ) =
        ((((apollA - (3 * (s : ℝ) - 3 / 2)) / (apollA + (3 * (s : ℝ) - 3 / 2)) : ℝ) : ℂ) :
          OnePoint ℂ) := by
    have hne : handleLongitudeSeg i s ≠ ((handleMidpoint i - apollA : ℝ) : ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      rw [handleLongitudeSeg_def] at hre
      simp only [ofReal_re, handleMidpoint] at hre
      linarith [s.2.1, apollA_gt_three_halves]
    rw [apolloniusMoebius_coe_of_ne i hne]
    congr 1
    rw [handleLongitudeSeg_def, Complex.ofReal_div]
    congr 1 <;> (unfold handleMidpoint; push_cast; ring)
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
    rw [hlon_val s]
    let r : ℝ := (apollA - (3 * (s : ℝ) - 3 / 2)) / (apollA + (3 * (s : ℝ) - 3 / 2))
    have hden : 0 < apollA + (3 * (s : ℝ) - 3 / 2) := by linarith [s.2.1, apollA_gt_three_halves]
    have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hr1 : apollR1 ≤ r := by
      dsimp only [r]; rw [le_div_iff₀ hden]
      have h1 : apollR1 * (apollA + 3 / 2) = apollA - 3 / 2 := by
        unfold apollA apollR1; nlinarith
      nlinarith [s.2.2, apollR1_pos, h1]
    have hr2 : r ≤ apollR2 := by
      dsimp only [r]; rw [div_le_iff₀ hden]
      have h1 : apollR2 * (apollA - 3 / 2) = apollA + 3 / 2 := by
        unfold apollA apollR2; nlinarith
      nlinarith [s.2.1, one_lt_apollR2, h1]
    let t : I := ⟨(r - apollR1) / (apollR2 - apollR1),
      div_nonneg (by linarith) (sub_pos.mpr apollR1_lt_apollR2).le,
      (div_le_one (sub_pos.mpr apollR1_lt_apollR2)).mpr (by linarith)⟩
    refine ⟨(r : ℂ), ⟨t, ?_⟩, rfl⟩
    congr 1; dsimp only [t]
    field_simp [(sub_pos.mpr apollR1_lt_apollR2).ne']; ring
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    let r : ℝ := apollR1 + (t : ℝ) * (apollR2 - apollR1)
    have hr1 : apollR1 ≤ r := by dsimp only [r]; nlinarith [t.2.1, apollR1_lt_apollR2]
    have hr2 : r ≤ apollR2 := by dsimp only [r]; nlinarith [t.2.2, apollR1_lt_apollR2]
    have hr_pos : 0 < r := apollR1_pos.trans_le hr1
    let w : ℝ := apollA * (1 - r) / (1 + r)
    have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hw_lo : -3 / 2 ≤ w := by
      dsimp only [w]; rw [le_div_iff₀ (by linarith)]
      have h1 : (apollA - 3 / 2) * apollR2 = apollA + 3 / 2 := by
        unfold apollA apollR2; nlinarith
      nlinarith [apollA_gt_three_halves, h1]
    have hw_hi : w ≤ 3 / 2 := by
      dsimp only [w]; rw [div_le_iff₀ (by linarith)]
      have h1 : (apollA + 3 / 2) * apollR1 = apollA - 3 / 2 := by
        unfold apollA apollR1; nlinarith
      nlinarith [apollA_gt_three_halves, h1]
    let s : I := ⟨(w + 3 / 2) / 3, by linarith, by linarith⟩
    refine ⟨(handleLongitudeSeg i s : OnePoint ℂ), ⟨_, ⟨s, rfl⟩, rfl⟩, ?_⟩
    rw [hlon_val s]
    congr 2
    have hs_eq : 3 * (s : ℝ) - 3 / 2 = w := by dsimp only [s]; ring
    rw [hs_eq]
    have hden : apollA + w ≠ 0 := by linarith [hw_lo, apollA_gt_three_halves]
    rw [div_eq_iff hden]
    dsimp only [w]
    field_simp [(by linarith : (1 : ℝ) + r ≠ 0)]; ring

/-- Open slit annulus `openAnnulus apollR1 apollR2 \ [apollR1, apollR2]`. -/
def slitOpenAnnulus : Set ℂ :=
  openAnnulus apollR1 apollR2 \
    Set.range (fun t : I ↦ ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ))

theorem isOpen_slitOpenAnnulus : IsOpen slitOpenAnnulus := by
  have hcomp : IsCompact (Set.range fun t : I ↦
      ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ)) :=
    isCompact_range (by fun_prop)
  exact isOpen_openAnnulus.sdiff hcomp.isClosed

theorem isConnected_slitOpenAnnulus : IsConnected slitOpenAnnulus := by
  let g : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hdom : IsConnected (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo apollR1 apollR2) :=
    (isConnected_Ioo (by positivity)).prod (isConnected_Ioo apollR1_lt_apollR2)
  have hrange : g '' (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo apollR1 apollR2) = slitOpenAnnulus := by
    ext z
    simp only [mem_image, mem_prod, slitOpenAnnulus, Set.mem_sdiff, mem_openAnnulus_iff,
      mem_range, not_exists]
    constructor
    · rintro ⟨⟨θ, r⟩, ⟨⟨hθ0, hθ2π⟩, ⟨hr1, hr2⟩⟩, rfl⟩
      have hr_pos : 0 < r := apollR1_pos.trans hr1
      have hnorm : ‖g (θ, r)‖ = r := by
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨⟨by rw [hnorm]; exact hr1, by rw [hnorm]; exact hr2⟩, fun t ht ↦ ?_⟩
      dsimp only [g] at ht
      have hre_pos : 0 < apollR1 + (t : ℝ) * (apollR2 - apollR1) := by
        nlinarith [t.2.1, apollR1_pos, apollR1_lt_apollR2]
      have hnorm_eq : apollR1 + (t : ℝ) * (apollR2 - apollR1) = r := by
        have h1 := congrArg norm ht
        rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        exact h1
      rw [hnorm_eq] at ht
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
        have h1 : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = (r : ℂ) * 1 := by
          simpa using ht.symm
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have him := congrArg Complex.im hm
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, intCast_re,
        mul_re, re_ofNat, sub_zero, intCast_im, zero_mul] at him
      have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      have hm_lt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h0 : (0 : ℤ) < m := by exact_mod_cast hm_pos
      have h1 : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    · rintro ⟨⟨hz1, hz2⟩, hnot⟩
      have hz_pos : 0 < ‖z‖ := apollR1_pos.trans hz1
      let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']⟩
      obtain ⟨φ, hφ⟩ := Circle.exp_surjective u
      let θ : ℝ := 2 * Real.pi * Int.fract (φ / (2 * Real.pi))
      have hθ_ge : 0 ≤ θ := mul_nonneg (by positivity) (Int.fract_nonneg _)
      have hθ_lt : θ < 2 * Real.pi := by
        dsimp only [θ]; nlinarith [Int.fract_lt_one (φ / (2 * Real.pi)), Real.pi_pos]
      have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
        have hθ_eq : (θ : ℂ) * Complex.I =
            (φ : ℂ) * Complex.I + ((-⌊φ / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [θ]; rw [Int.fract]; push_cast; field_simp [Real.pi_ne_zero]; ring
        rw [hθ_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        simpa [Circle.coe_exp, u] using congrArg Subtype.val hφ
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_ge fun h0 ↦ by
        rw [← h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hexp_θ
        have hz_real : z = (‖z‖ : ℂ) := by
          have := (div_eq_iff (Complex.ofReal_ne_zero.mpr hz_pos.ne')).mp hexp_θ.symm
          simpa using this
        let t : I := ⟨(‖z‖ - apollR1) / (apollR2 - apollR1),
          div_nonneg (by linarith) (sub_pos.mpr apollR1_lt_apollR2).le,
          (div_le_one (sub_pos.mpr apollR1_lt_apollR2)).mpr (by linarith)⟩
        refine hnot t ?_
        rw [hz_real]; congr 1; dsimp only [t]
        field_simp [(sub_pos.mpr apollR1_lt_apollR2).ne']; ring
      refine ⟨(θ, ‖z‖), ⟨⟨hθ_pos, hθ_lt⟩, ⟨hz1, hz2⟩⟩, ?_⟩
      dsimp only [g]
      rw [hexp_θ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
  rw [← hrange]
  exact hdom.image g hg_cont.continuousOn

theorem apolloniusMoebius_mem_slitOpenAnnulus_iff (i : ℕ) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' slitOpenAnnulus ↔
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((4 * ((2 * i : ℕ) : ℝ) : ℂ)) (1 / 2) ∧
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)) (1 / 2) ∧
      x ∉ ((↑) : ℂ → OnePoint ℂ) '' Set.range (handleLongitudeSeg i) := by
  have h1 := apolloniusMoebius_mem_openAnnulus_iff i x
  have h2 : apolloniusMoebius i x ∈
      ((↑) : ℂ → OnePoint ℂ) ''
        (Set.range fun t : I ↦ ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ)) ↔
      x ∈ ((↑) : ℂ → OnePoint ℂ) '' Set.range (handleLongitudeSeg i) := by
    rw [← apolloniusMoebius_image_handleLongitudeSeg i]
    exact (apolloniusMoebius i).injective.mem_set_image
  rw [slitOpenAnnulus, Set.image_sdiff OnePoint.coe_injective, Set.mem_sdiff, h1, h2]
  tauto

end ApollonianMoebius

end TopologicalSpace

end
