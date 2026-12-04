module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.BigonPush
public import PaperLib.Topology.SurfaceMappingClass.BrickGraph
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.SurfaceMappingClass.AnnulusBrickWall
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import PaperLib.Topology.SurfaceMappingClass.BigonElimination
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Covering.Quotient

/-!
# Torus Cylinder Covering, Brick-Wall Taming, and Radial Winding Trichotomy

Builds the analytic and topological infrastructure needed for (under standard Lean axioms)
classification of
essential simple closed curves on `Circle × Circle`:

1. The exponential-polar cylinder map `expCyl : Circle × ℝ → ℂ`, the torus covering map
   `torusCover`, and the punctured-plane covering map `torusPlaneCover`.
2. The disjoint-from-meridian base case `isAmbientlyIsotopicSet_torusMeridianCurve_of_disjoint`.
3. Homological slope reduction `exists_gl_slope_zero_of_isEssential` and brick-wall taming
   `exists_tamed_brick_curve` with a uniform radial collar `HasUniformCollar`.
4. The radial winding-degree trichotomy `radialLoop_degree_trichotomy` and circular arc paths
   `circArcPath`.
-/

public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Cylinder-Plane Covering Map and Disjoint-from-Meridian Base Case -/

section TorusCoverAndBaseCase

/-- Exponential-polar embedding `Circle × ℝ → ℂ`, `(u, y) ↦ Real.exp y • (u : ℂ)`. -/
def expCyl (p : Circle × ℝ) : ℂ := Real.exp p.2 • (p.1 : ℂ)

/-- Definitional expansion of `expCyl`. -/
theorem expCyl_def (p : Circle × ℝ) : expCyl p = Real.exp p.2 • (p.1 : ℂ) := by rfl

/-- The norm of `expCyl (u, y)` is `Real.exp y`. -/
@[simp] theorem norm_expCyl (p : Circle × ℝ) : ‖expCyl p‖ = Real.exp p.2 := by
  simp [expCyl]

/-- `expCyl p` is always nonzero. -/
@[simp] theorem expCyl_ne_zero (p : Circle × ℝ) : expCyl p ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_expCyl]; exact Real.exp_pos p.2)

/-- Radial projection of `expCyl p` recovers `p.1`. -/
theorem expCyl_div_norm (p : Circle × ℝ) : expCyl p / (‖expCyl p‖ : ℂ) = (p.1 : ℂ) := by
  rw [norm_expCyl, expCyl, Complex.real_smul]
  exact mul_div_cancel_left₀ (p.1 : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos p.2).ne')

private def expCylHomeo : Circle × ℝ ≃ₜ ({z : ℂ | z ≠ 0} : Set ℂ) where
  toFun p := ⟨expCyl p, expCyl_ne_zero p⟩
  invFun z :=
    (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), norm_div_norm_mem_unitSphere z.2⟩,
      Real.log ‖(z : ℂ)‖)
  left_inv p := Prod.ext (Subtype.ext (expCyl_div_norm p)) (by simp [norm_expCyl])
  right_inv z := Subtype.ext <| by
    change Real.exp (Real.log ‖(z : ℂ)‖) • ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
    rw [Real.exp_log (norm_pos_iff.mpr z.2), Complex.real_smul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2))]
  continuous_toFun :=
    (show Continuous expCyl from
      (Real.continuous_exp.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk expCyl_ne_zero
  continuous_invFun :=
    ((continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
      fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)).subtype_mk _).prodMk
      ((continuous_norm.comp continuous_subtype_val).log fun z ↦ norm_ne_zero_iff.mpr z.2)

/-- Continuity of `expCyl`. -/
theorem continuous_expCyl : Continuous expCyl :=
  continuous_subtype_val.comp expCylHomeo.continuous

/-- Injectivity of `expCyl`. -/
theorem expCyl_injective : Function.Injective expCyl :=
  fun _ _ h ↦ expCylHomeo.injective (Subtype.ext h)

/-- `expCyl` maps open sets in `Circle × ℝ` to open sets in `ℂ`. -/
theorem isOpen_image_expCyl {W : Set (Circle × ℝ)} (hW : IsOpen W) :
    IsOpen (expCyl '' W) := by
  have h1 : IsOpen (((↑) : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) '' (expCylHomeo '' W)) :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (expCylHomeo.isOpenMap W hW)
  convert h1 using 1
  ext z
  simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨p, hp, hpeq⟩ ↦ ⟨hpeq ▸ expCyl_ne_zero p, ⟨p, hp, Subtype.ext hpeq⟩⟩,
    fun ⟨_, p, hp, hpeq⟩ ↦ ⟨p, hp, congrArg Subtype.val hpeq⟩⟩

/-- Cylinder covering map `Circle × ℝ → Circle × Circle`, `(u, y) ↦ (u, Circle.exp y)`. -/
def torusCover (q : Circle × ℝ) : Circle × Circle := (q.1, Circle.exp q.2)

/-- Definitional expansion of `torusCover`. -/
theorem torusCover_def (q : Circle × ℝ) : torusCover q = (q.1, Circle.exp q.2) := by rfl

/-- Continuity of `torusCover`. -/
theorem continuous_torusCover : Continuous torusCover :=
  continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)

/-- `torusCover` is a local homeomorphism. -/
theorem isLocalHomeomorph_torusCover : IsLocalHomeomorph torusCover := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro ⟨u, y⟩
  obtain ⟨U, hU, hemb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp
    Circle.isCoveringMap_exp.isLocalHomeomorph y
  refine ⟨(Set.univ : Set Circle) ×ˢ U, prod_mem_nhds Filter.univ_mem hU, ?_⟩
  let e1 : ((Set.univ : Set Circle) ×ˢ U : Set (Circle × ℝ)) ≃ₜ Circle × U :=
    { toFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun p ↦ ⟨(p.1, p.2.1), trivial, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 : IsOpenEmbedding (Prod.map (id : Circle → Circle) (U.domRestrict Circle.exp)) :=
    IsOpenEmbedding.id.prodMap hemb
  exact h2.comp e1.isOpenEmbedding

/-- `torusCover` is injective on every open strip `Circle × (a, a + 2π)`. -/
theorem injOn_torusCover_Ioo (a : ℝ) :
    Set.InjOn torusCover ((Set.univ : Set Circle) ×ˢ Ioo a (a + 2 * π)) := by
  intro q₁ h₁ q₂ h₂ heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h2
  have hpi : 0 < 2 * π := by positivity
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.2.1, h₂.2.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [h₁.2.2, h₂.2.1]
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact Prod.ext h1 hk

/-- Image of the open strip `Circle × (a, a + 2π)` under `torusCover`. -/
theorem torusCover_image_Ioo (a : ℝ) :
    torusCover '' ((Set.univ : Set Circle) ×ˢ Ioo a (a + 2 * π)) =
      (Set.univ : Set Circle) ×ˢ ({Circle.exp a}ᶜ : Set Circle) := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u', y⟩, hy, heq⟩ hveq
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ((congrArg Prod.snd heq).trans hveq)
    have hpi : 0 < 2 * π := by positivity
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hy.1]
    · simp at hk; linarith [hy.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hy.2]
  · intro hv
    obtain ⟨y₀, rfl⟩ := Circle.exp_surjective v
    let k : ℤ := ⌊(y₀ - a) / (2 * π)⌋
    let y : ℝ := y₀ - k * (2 * π)
    have hpi : 0 < 2 * π := by positivity
    have hy_ge : a ≤ y := by
      have := (le_div_iff₀ hpi).mp (Int.floor_le ((y₀ - a) / (2 * π))); dsimp [y]; linarith
    have hy_lt : y < a + 2 * π := by
      have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((y₀ - a) / (2 * π)))
      dsimp [y]; linarith
    have hy_exp : Circle.exp y = Circle.exp y₀ := by
      dsimp [y]
      rw [show y₀ - (k : ℝ) * (2 * π) = y₀ + ((-k : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact ⟨(u, y), ⟨lt_of_le_of_ne hy_ge fun h ↦ hv (hy_exp.symm.trans (h ▸ rfl)), hy_lt⟩,
      Prod.ext rfl hy_exp⟩

/-- Covering map on `ℂ \ {0}` induced by `torusCover ∘ expCylHomeo.symm` (equal to `(1, 1)`
at `0`). -/
def torusPlaneCover (z : ℂ) : Circle × Circle :=
  @dite _ (z = 0) (Classical.propDecidable _)
    (fun _ ↦ (1, 1))
    (fun h ↦ torusCover (expCylHomeo.symm ⟨z, h⟩))

/-- `torusPlaneCover` composed with `expCyl` equals `torusCover`. -/
@[simp] theorem torusPlaneCover_expCyl (p : Circle × ℝ) :
    torusPlaneCover (expCyl p) = torusCover p := by
  dsimp only [torusPlaneCover]; simp only [expCyl_ne_zero p, ↓reduceDIte]
  exact congrArg torusCover (expCylHomeo.symm_apply_apply p)

/-- Formula for `torusPlaneCover z` at any nonzero `z : ℂ`. -/
theorem torusPlaneCover_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    torusPlaneCover z =
      (⟨z / (‖z‖ : ℂ), norm_div_norm_mem_unitSphere hz⟩,
        Circle.exp (Real.log ‖z‖)) := by
  dsimp only [torusPlaneCover]; simp only [hz, ↓reduceDIte]; rfl

/-- `torusPlaneCover` is continuous on every subset of `ℂ \ {0}`. -/
theorem continuousOn_torusPlaneCover {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) :
    ContinuousOn torusPlaneCover U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (U.domRestrict torusPlaneCover) = fun z : U ↦
      torusCover (expCylHomeo.symm ⟨z.1, fun h ↦ h0 (h ▸ z.2)⟩) :=
    funext fun z ↦ by
      dsimp only [Set.domRestrict, torusPlaneCover]
      have hz : z.1 ≠ 0 := fun h ↦ h0 (h ▸ z.2)
      simp only [hz, ↓reduceDIte]
  rw [hEq]
  exact continuous_torusCover.comp (expCylHomeo.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))

/-- Image of `Circle × (a, b)` under `expCyl` is the open annulus `(exp a, exp b)`. -/
theorem expCyl_image_Ioo (a b : ℝ) :
    expCyl '' ((Set.univ : Set Circle) ×ˢ Ioo a b) = openAnnulus (Real.exp a) (Real.exp b) := by
  ext z; constructor
  · rintro ⟨p, ⟨-, h1, h2⟩, rfl⟩
    rw [mem_openAnnulus_iff, norm_expCyl]
    exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_lt_exp.mpr h2⟩
  · intro hz; rw [mem_openAnnulus_iff] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (Real.exp_pos a) hz.1)
    let p := expCylHomeo.symm ⟨z, hz0⟩
    have hpz : expCyl p = z := congrArg Subtype.val (expCylHomeo.apply_symm_apply ⟨z, hz0⟩)
    have hpn : Real.exp p.2 = ‖z‖ := by rw [← norm_expCyl, hpz]
    exact ⟨p, ⟨mem_univ _, Real.exp_lt_exp.mp (hpn.symm ▸ hz.1),
      Real.exp_lt_exp.mp (hpn.symm ▸ hz.2)⟩, hpz⟩

/-- On any open set `W ⊆ Circle × ℝ` where `torusCover` is injective, `torusPlaneCover`
restricts to an open embedding on `expCyl '' W`. -/
theorem isOpenEmbedding_torusPlaneCover_of_injOn {W : Set (Circle × ℝ)}
    (hW : IsOpen W) (hinj : Set.InjOn torusCover W) :
    IsOpenEmbedding ((expCyl '' W).domRestrict torusPlaneCover) := by
  let U := expCyl '' W
  have hU_open : IsOpen U := isOpen_image_expCyl hW
  have h0U : (0 : ℂ) ∉ U := by rintro ⟨p, -, hp⟩; exact expCyl_ne_zero p hp
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_torusPlaneCover h0U)) ?_ ?_
  · rintro ⟨_, p₁, hp₁, rfl⟩ ⟨_, p₂, hp₂, rfl⟩ heq
    change torusPlaneCover (expCyl p₁) = torusPlaneCover (expCyl p₂) at heq
    rw [torusPlaneCover_expCyl, torusPlaneCover_expCyl] at heq
    exact Subtype.ext (congrArg expCyl (hinj hp₁ hp₂ heq))
  · intro S hS
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hS
    have hpre : IsOpen (expCyl ⁻¹' (V ∩ U)) :=
      (hVo.inter hU_open).preimage continuous_expCyl
    have hEq : U.domRestrict torusPlaneCover '' (Subtype.val ⁻¹' V) =
        torusCover '' (expCyl ⁻¹' (V ∩ U)) := by
      ext x; constructor
      · rintro ⟨⟨z, p, hpW, rfl⟩, hzV, rfl⟩
        exact ⟨p, ⟨hzV, p, hpW, rfl⟩, (torusPlaneCover_expCyl p).symm⟩
      · rintro ⟨p, ⟨hpV, q, hqW, hqp⟩, rfl⟩
        obtain rfl := expCyl_injective hqp.symm
        exact ⟨⟨expCyl p, p, hqW, rfl⟩, hpV, torusPlaneCover_expCyl p⟩
    rw [hEq]; exact isLocalHomeomorph_torusCover.isOpenMap _ hpre

/-- `torusPlaneCover` restricts to an open embedding on `openAnnulus (exp a) (exp (a + 2π))`. -/
theorem isOpenEmbedding_torusPlaneCover_openAnnulus (a : ℝ) :
    IsOpenEmbedding ((openAnnulus (Real.exp a) (Real.exp (a + 2 * π))).domRestrict
      torusPlaneCover) := by
  rw [← expCyl_image_Ioo]
  exact isOpenEmbedding_torusPlaneCover_of_injOn (isOpen_univ.prod isOpen_Ioo)
    (injOn_torusCover_Ioo a)

/-- Rotating the second coordinate of `Circle × Circle` yields an ambient isotopy carrying
`Set.univ ×ˢ {Circle.exp s₀}` to `torusMeridianCurve`. -/
private lemma isAmbientlyIsotopicSet_meridian_rotate (s₀ : ℝ) :
    IsAmbientlyIsotopicSet ((Set.univ : Set Circle) ×ˢ {Circle.exp s₀}) torusMeridianCurve := by
  let e : (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle)) :=
    { toFun := fun p ↦ (p.1, (p.2.1, Circle.exp (-(p.1 : ℝ) * s₀) * p.2.2))
      invFun := fun p ↦ (p.1, (p.2.1, Circle.exp ((p.1 : ℝ) * s₀) * p.2.2))
      left_inv := fun ⟨t, a, b⟩ ↦ by simp [← mul_assoc]
      right_inv := fun ⟨t, a, b⟩ ↦ by simp [← mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ : AmbientIsotopy (Circle × Circle) :=
    { toContinuousMap :=
        ⟨fun p ↦ (p.2.1, Circle.exp (-(p.1 : ℝ) * s₀) * p.2.2), by fun_prop⟩
      isHomeomorph_total' := e.isHomeomorph
      map_zero_left' := fun ⟨a, b⟩ ↦ by simp }
  refine ⟨Φ, ?_⟩
  ext ⟨a, b⟩
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_singleton_iff, mem_torusMeridianCurve_iff]
  constructor
  · rintro ⟨⟨a', b'⟩, rfl, heq⟩
    have h2 := congrArg Prod.snd heq
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] at h2
    simpa [Φ] using h2.symm
  · rintro rfl; refine ⟨(a, Circle.exp s₀), rfl, ?_⟩
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]; simp [Φ]

/-- If a Jordan curve `Γ ⊆ ℂ \ {0}` does not enclose `0`, then `torusPlaneCover '' Γ` is
null-homotopic in `Circle × Circle` (hence not essential). -/
private lemma not_isEssential_of_not_mem_jordanInside {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (h0Γ : (0 : ℂ) ∉ Γ) (hnot : (0 : ℂ) ∉ jordanInside Γ)
    {C : Set (Circle × Circle)} (hC_eq : torusPlaneCover '' Γ = C)
    (hinj : Set.InjOn torusPlaneCover Γ) :
    ¬ IsEssentialSimpleClosedCurve C := by
  intro hC
  have h0_fill : (0 : ℂ) ∉ filledHull Γ := fun h ↦
    hnot (mem_jordanInside_iff.mpr ⟨h, h0Γ⟩)
  obtain ⟨φ, hφ_sph, -, hφ_ball⟩ := hΓ.exists_homeomorph_image_sphere
  have hφ_ne : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ≠ 0 := fun z hz h0 ↦
    h0_fill (hφ_ball ▸ ⟨z, hz, h0⟩)
  let fC : Γ → C := fun z ↦ ⟨torusPlaneCover z.1, hC_eq ▸ ⟨z.1, z.2, rfl⟩⟩
  have hfC_cont : Continuous fC :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_torusPlaneCover h0Γ)).subtype_mk _
  have hfC_bij : Function.Bijective fC :=
    ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)),
     fun x ↦ by
       have hx : x.1 ∈ torusPlaneCover '' Γ := hC_eq.symm ▸ x.2
       obtain ⟨z, hzΓ, hzx⟩ := hx
       exact ⟨⟨z, hzΓ⟩, Subtype.ext hzx⟩⟩
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ.isCompact
  let hΓ_homeo : Γ ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fC hfC_bij) hfC_cont
  let g : C → ℂ := fun x ↦ φ.symm (hΓ_homeo.symm x).1
  have hg_cont : Continuous g := φ.symm.continuous.comp
    (continuous_subtype_val.comp hΓ_homeo.symm.continuous)
  have hrad_ball :
      ∀ (t : I) (x : C), ((1 - (t : ℝ)) • g x) ∈ closedBall (0 : ℂ) 1 := fun t x ↦ by
    obtain ⟨w, hw, hweq⟩ : (hΓ_homeo.symm x).1 ∈ φ '' sphere (0 : ℂ) 1 :=
      hφ_sph.symm ▸ (hΓ_homeo.symm x).2
    have hgw : g x = w := by dsimp [g]; rw [← hweq, φ.symm_apply_apply]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), hgw,
      mem_sphere_zero_iff_norm.mp hw, mul_one]
    linarith [t.2.1]
  let F : I × C → ℂ := fun p ↦ φ ((1 - (p.1 : ℝ)) • g p.2)
  have hF_cont : Continuous F := φ.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hg_cont.comp continuous_snd))
  have hF_ne : ∀ p : I × C, F p ≠ 0 := fun p ↦ hφ_ne _ (hrad_ball p.1 p.2)
  let H : C(I × C, Circle × Circle) :=
    ⟨fun p ↦ torusPlaneCover (F p), by
      have hEq : (fun p : I × C ↦ torusPlaneCover (F p)) = fun p ↦
          torusCover (expCylHomeo.symm ⟨F p, hF_ne p⟩) :=
        funext fun p ↦ by
          dsimp only [torusPlaneCover]; simp only [hF_ne p, ↓reduceDIte]
      rw [hEq]
      exact continuous_torusCover.comp
        (expCylHomeo.symm.continuous.comp (hF_cont.subtype_mk hF_ne))⟩
  refine hC.2 ⟨torusPlaneCover (φ 0), ⟨{
    toContinuousMap := H
    map_zero_left := fun x ↦ by
      change torusPlaneCover (φ ((1 - (0 : ℝ)) • φ.symm (hΓ_homeo.symm x).1)) = x.1
      rw [sub_zero, one_smul, φ.apply_symm_apply]
      exact congrArg Subtype.val (hΓ_homeo.apply_symm_apply x)
    map_one_left := fun x ↦ by
      change torusPlaneCover (φ ((1 - (1 : ℝ)) • g x)) = torusPlaneCover (φ 0)
      rw [sub_self, zero_smul] }⟩⟩

/-- **Disjoint-from-meridian base case**: any essential simple closed curve on `Circle × Circle`
disjoint from some meridian `Set.univ ×ˢ {v₁}` is ambiently isotopic to `torusMeridianCurve`. -/
theorem isAmbientlyIsotopicSet_torusMeridianCurve_of_disjoint
    {C : Set (Circle × Circle)} (hC : IsEssentialSimpleClosedCurve C)
    {v₁ : Circle} (hdisj : Disjoint C ((Set.univ : Set Circle) ×ˢ {v₁})) :
    IsAmbientlyIsotopicSet C torusMeridianCurve := by
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective v₁
  let U : Set ℂ := openAnnulus (Real.exp θ₁) (Real.exp (θ₁ + 2 * π))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h0U : (0 : ℂ) ∉ U := fun h ↦ by
    have h1 := (mem_openAnnulus_iff.mp h).1; rw [norm_zero] at h1; linarith [Real.exp_pos θ₁]
  have hEmb : IsOpenEmbedding (U.domRestrict torusPlaneCover) :=
    isOpenEmbedding_torusPlaneCover_openAnnulus θ₁
  have hU_img : torusPlaneCover '' U =
      (Set.univ : Set Circle) ×ˢ ({Circle.exp θ₁}ᶜ : Set Circle) := by
    dsimp only [U]
    rw [← expCyl_image_Ioo, ← Set.image_comp,
      show torusPlaneCover ∘ expCyl = torusCover from funext torusPlaneCover_expCyl,
      torusCover_image_Ioo]
  have hC_sub : C ⊆ torusPlaneCover '' U := by
    rw [hU_img]; intro x hx
    exact ⟨mem_univ _, fun h2 ↦ Set.disjoint_left.mp hdisj hx ⟨mem_univ _, h2⟩⟩
  let Γ : Set ℂ := U ∩ torusPlaneCover ⁻¹' C
  have hΓ_sub : Γ ⊆ U := inter_subset_left
  have hΓ_img : torusPlaneCover '' Γ = C := by
    ext x; constructor
    · rintro ⟨z, ⟨-, hzC⟩, rfl⟩; exact hzC
    · intro hx; obtain ⟨z, hzU, rfl⟩ := hC_sub hx; exact ⟨z, ⟨hzU, hx⟩, rfl⟩
  have hΓ_inj : Set.InjOn torusPlaneCover Γ := fun a ha b hb hab ↦
    congrArg Subtype.val (hEmb.injective (show U.domRestrict torusPlaneCover ⟨a, ha.1⟩ =
      U.domRestrict torusPlaneCover ⟨b, hb.1⟩ from hab))
  have hΓ_J : IsJordanCurve Γ := by
    obtain ⟨φC⟩ := hC.1
    have hImgEq : U.domRestrict torusPlaneCover '' Set.univ = torusPlaneCover '' U := by
      ext x; simp [Set.mem_image]
    let eU : U ≃ₜ (torusPlaneCover '' U) :=
      ((Homeomorph.Set.univ U).symm.trans (hEmb.isEmbedding.homeomorphImage Set.univ)).trans
        (Homeomorph.setCongr hImgEq)
    have heU_val : ∀ z : U, (eU z : Circle × Circle) = torusPlaneCover z.1 := fun _ ↦ rfl
    have heU_inv : ∀ y : torusPlaneCover '' U, torusPlaneCover (eU.symm y).1 = y.1 := fun y ↦
      (heU_val (eU.symm y)).symm.trans (congrArg Subtype.val (eU.apply_symm_apply y))
    let eΓ : Γ ≃ₜ C :=
      { toFun := fun z ↦ ⟨torusPlaneCover z.1, z.2.2⟩
        invFun := fun y ↦
          let w := eU.symm ⟨y.1, hC_sub y.2⟩
          ⟨w.1, w.2, by
            change torusPlaneCover w.1 ∈ C
            rw [heU_inv ⟨y.1, hC_sub y.2⟩]; exact y.2⟩
        left_inv := fun z ↦ Subtype.ext <| hΓ_inj
          ⟨(eU.symm ⟨torusPlaneCover z.1, ⟨z.1, z.2.1, rfl⟩⟩).2, by
            change torusPlaneCover _ ∈ C
            rw [heU_inv ⟨torusPlaneCover z.1, ⟨z.1, z.2.1, rfl⟩⟩]; exact z.2.2⟩ z.2
          (heU_inv ⟨torusPlaneCover z.1, ⟨z.1, z.2.1, rfl⟩⟩)
        right_inv := fun y ↦ Subtype.ext (heU_inv ⟨y.1, hC_sub y.2⟩)
        continuous_toFun :=
          (continuousOn_iff_continuous_domRestrict.mp
            ((continuousOn_torusPlaneCover h0U).mono hΓ_sub)).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp (eU.symm.continuous.comp
            (continuous_subtype_val.subtype_mk fun y : C ↦ hC_sub y.2))).subtype_mk _ }
    exact isJordanCurve_iff.mpr ⟨eΓ.trans φC.symm⟩
  have h0_in : (0 : ℂ) ∈ jordanInside Γ := by
    by_contra hnot
    exact not_isEssential_of_not_mem_jordanInside hΓ_J (fun h ↦ h0U (hΓ_sub h))
      hnot hΓ_img hΓ_inj hC
  obtain ⟨zMin, hzMin, hMin⟩ :=
    hΓ_J.isCompact.exists_isMinOn hΓ_J.nonempty continuous_norm.continuousOn
  obtain ⟨zMax, hzMax, hMax⟩ :=
    hΓ_J.isCompact.exists_isMaxOn hΓ_J.nonempty continuous_norm.continuousOn
  let r₁ : ℝ := (Real.exp θ₁ + ‖zMin‖) / 2
  let r₂ : ℝ := (‖zMax‖ + Real.exp (θ₁ + 2 * π)) / 2
  let r₀ : ℝ := (r₁ + r₂) / 2
  have h1_gt : Real.exp θ₁ < r₁ := by
    dsimp [r₁]; linarith [(mem_openAnnulus_iff.mp (hΓ_sub hzMin)).1]
  have h1_lt : r₁ < ‖zMin‖ := by
    dsimp [r₁]; linarith [(mem_openAnnulus_iff.mp (hΓ_sub hzMin)).1]
  have h2_gt : ‖zMax‖ < r₂ := by
    dsimp [r₂]; linarith [(mem_openAnnulus_iff.mp (hΓ_sub hzMax)).2]
  have h2_lt : r₂ < Real.exp (θ₁ + 2 * π) := by
    dsimp [r₂]; linarith [(mem_openAnnulus_iff.mp (hΓ_sub hzMax)).2]
  have hr₁_pos : 0 < r₁ := (Real.exp_pos θ₁).trans h1_gt
  have h12 : r₁ < r₂ := h1_lt.trans (lt_of_le_of_lt (hMin hzMax) h2_gt)
  have h10 : r₁ < r₀ := by dsimp [r₀]; linarith
  have h02 : r₀ < r₂ := by dsimp [r₀]; linarith
  obtain ⟨H, hH_fix, hH_fin⟩ :=
    exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus hr₁_pos h10 h02 hΓ_J
      (fun z hz ↦ ⟨h1_lt.trans_le (hMin hz), (hMax hz).trans_lt h2_gt⟩) h0_in
  let K : Set ℂ := closedAnnulus r₁ r₂
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz ↦ mem_closedBall_zero_iff.mpr (mem_closedAnnulus_iff.mp hz).2
  have hKU : K ⊆ U := fun z hz ↦ by
    rw [mem_closedAnnulus_iff] at hz; rw [mem_openAnnulus_iff]
    exact ⟨h1_gt.trans_le hz.1, hz.2.trans_lt h2_lt⟩
  have hH_supp : ∀ (t : I) (z : ℂ), z ∉ K → H.toContinuousMap (t, z) = z := by
    intro t z hz
    rw [mem_closedAnnulus_iff] at hz; push Not at hz
    rcases lt_or_ge ‖z‖ r₁ with h | h
    · exact hH_fix t z (Or.inl h.le)
    · exact hH_fix t z (Or.inr (hz h).le)
  let Ψ := pushAmbientIsotopyOn hU_open hEmb hK_comp hKU H hH_supp
  have hΨ_img : Ψ.finalHomeomorph ''
      ((Set.univ : Set Circle) ×ˢ {Circle.exp (Real.log r₀)}) = C := by
    have hS_sub : sphere (0 : ℂ) r₀ ⊆ U := fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm] at hz; rw [mem_openAnnulus_iff, hz]
      exact ⟨h1_gt.trans h10, h02.trans h2_lt⟩
    have hS_img : torusPlaneCover '' sphere (0 : ℂ) r₀ =
        (Set.univ : Set Circle) ×ˢ {Circle.exp (Real.log r₀)} := by
      ext ⟨u, v⟩
      simp only [mem_image, mem_sphere_zero_iff_norm, mem_prod, mem_univ, true_and,
        mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, heq⟩
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; linarith)
        rw [torusPlaneCover_of_ne_zero hz0] at heq
        have h2 : Circle.exp (Real.log ‖z‖) = v := congrArg Prod.snd heq
        rw [hz] at h2; exact h2.symm
      · rintro rfl
        refine ⟨expCyl (u, Real.log r₀), ?_, by rw [torusPlaneCover_expCyl]; rfl⟩
        rw [norm_expCyl, Real.exp_log (hr₁_pos.trans h10)]
    rw [← hS_img, ← hΓ_img, ← hH_fin, Set.image_image, Set.image_image]
    refine Set.image_congr fun z hz ↦ ?_
    simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact pushAmbientIsotopyOn_apply_of_mem hU_open hEmb hK_comp hKU H hH_supp 1 (hS_sub hz)
  exact (IsAmbientlyIsotopicSet.symm ⟨Ψ, hΨ_img⟩).trans
    (isAmbientlyIsotopicSet_meridian_rotate (Real.log r₀))

end TorusCoverAndBaseCase

/-! ### Section 2: Homological Slope Reduction and Brick-Wall Taming with Uniform Collar -/

section SlopeAndTaming

/-- Uniform radial collar condition along the meridian `Circle × {Circle.exp θ₁}`: `C` meets a
symmetric band `Circle × exp '' [θ₁ - η, θ₁ + η]` in a finite vertical grid
`F × exp '' [θ₁ - η, θ₁ + η]`. -/
def HasUniformCollar (C : Set (Circle × Circle)) (θ₁ : ℝ) (F : Set Circle) : Prop :=
  F.Finite ∧ ∃ η : ℝ, 0 < η ∧ η < π / 2 ∧
    C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) =
      F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))

/-- Characterization of `HasUniformCollar`. -/
theorem hasUniformCollar_iff {C : Set (Circle × Circle)} {θ₁ : ℝ} {F : Set Circle} :
    HasUniformCollar C θ₁ F ↔ F.Finite ∧ ∃ η : ℝ, 0 < η ∧ η < π / 2 ∧
      C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) =
        F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)) := Iff.rfl

private lemma torusHomeomorph_image_meridian_eq' {A : GL (Fin 2) ℤ} {v : PrimitiveSlope}
    (h0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = v.1.1)
    (h1 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.1.2) :
    A.torusHomeomorph '' torusMeridianCurve = torusLinearCurve v := by
  ext z; simp only [mem_image, mem_torusMeridianCurve_iff, mem_torusLinearCurve_iff]
  exact ⟨fun ⟨⟨a, _⟩, hb, hz⟩ ↦ ⟨a, by
      subst hb; rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply, h0, h1]; simp⟩,
    fun ⟨a, hz⟩ ↦ ⟨(a, 1), rfl, by
      rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply, h0, h1]; simp⟩⟩

/-- Homological slope reduction: given an essential simple closed curve `C` on `Circle × Circle`,
produces a primitive slope `v` and `A ∈ GL(2, ℤ)` carrying `torusMeridianCurve` to
`torusLinearCurve v` so `A⁻¹ '' C` has nonzero horizontal degree and zero vertical degree. -/
theorem exists_gl_slope_zero_of_isEssential {C : Set (Circle × Circle)}
    (hC : IsEssentialSimpleClosedCurve C) :
    ∃ (v : PrimitiveSlope) (A : GL (Fin 2) ℤ)
      (e₁ : Circle ≃ₜ (A⁻¹.torusHomeomorph '' C)),
      A.torusHomeomorph '' torusMeridianCurve = torusLinearCurve v ∧
      (⟨fun u ↦ (e₁ u).1.1,
        continuous_fst.comp (continuous_subtype_val.comp e₁.continuous)⟩ :
        C(Circle, Circle)).circleDegree ≠ 0 ∧
      (⟨fun u ↦ (e₁ u).1.2,
        continuous_snd.comp (continuous_subtype_val.comp e₁.continuous)⟩ :
        C(Circle, Circle)).circleDegree = 0 := by
  obtain ⟨e⟩ := hC.1
  let f₁ : C(Circle, Circle) :=
    ⟨fun u ↦ (e u).1.1, continuous_fst.comp (continuous_subtype_val.comp e.continuous)⟩
  let f₂ : C(Circle, Circle) :=
    ⟨fun u ↦ (e u).1.2, continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩
  let p : ℤ := f₁.circleDegree
  let q : ℤ := f₂.circleDegree
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨H₁⟩ := ContinuousMap.homotopic_iff_circleDegree_eq.mpr (by simpa [p] using h0.1 :
      f₁.circleDegree = (ContinuousMap.const Circle 1).circleDegree)
    obtain ⟨H₂⟩ := ContinuousMap.homotopic_iff_circleDegree_eq.mpr (by simpa [q] using h0.2 :
      f₂.circleDegree = (ContinuousMap.const Circle 1).circleDegree)
    refine hC.2 ⟨(1, 1), ⟨{
      toContinuousMap :=
        ⟨fun z ↦ (H₁ (z.1, e.symm z.2), H₂ (z.1, e.symm z.2)), by fun_prop⟩
      map_zero_left := fun x ↦ by
        change (H₁ (0, e.symm x), H₂ (0, e.symm x)) = x.1
        rw [H₁.apply_zero, H₂.apply_zero]
        exact Prod.ext (congrArg (fun y : C ↦ y.1.1) (e.apply_symm_apply x))
          (congrArg (fun y : C ↦ y.1.2) (e.apply_symm_apply x))
      map_one_left := fun x ↦ by
        change (H₁ (1, e.symm x), H₂ (1, e.symm x)) = (1, 1)
        rw [H₁.apply_one, H₂.apply_one]; rfl }⟩⟩
  let d : ℕ := Int.gcd p q
  have hd_pos : 0 < d := by
    rcases hpq with hp | hq
    · exact Nat.pos_of_ne_zero fun h ↦ hp (Int.gcd_eq_zero_iff.mp h).1
    · exact Nat.pos_of_ne_zero fun h ↦ hq (Int.gcd_eq_zero_iff.mp h).2
  let p₀ : ℤ := p / (d : ℤ)
  let q₀ : ℤ := q / (d : ℤ)
  have hp_eq : p = (d : ℤ) * p₀ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq_eq : q = (d : ℤ) * q₀ := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  have hgcd0 : Int.gcd p₀ q₀ = 1 := by
    have hmul : d * Int.gcd p₀ q₀ = d := by
      have h1 : Int.gcd ((d : ℤ) * p₀) ((d : ℤ) * q₀) =
          (d : ℤ).natAbs * Int.gcd p₀ q₀ := Int.gcd_mul_left (d : ℤ) p₀ q₀
      simpa [← hp_eq, ← hq_eq, d] using h1.symm
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans (mul_one d).symm)
  let v : PrimitiveSlope := ⟨(p₀, q₀), hgcd0⟩
  let A : GL (Fin 2) ℤ :=
    Matrix.GeneralLinearGroup.mk'' !![p₀, -Int.gcdB p₀ q₀; q₀, Int.gcdA p₀ q₀] <| by
      have h := Int.gcd_eq_gcd_ab p₀ q₀; rw [hgcd0, Nat.cast_one] at h
      rw [Matrix.det_fin_two_of,
        show p₀ * Int.gcdA p₀ q₀ - (-Int.gcdB p₀ q₀) * q₀ = 1 by linarith]
      exact isUnit_one
  have hA0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p₀ := by simp [A]
  have hA1 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = q₀ := by simp [A]
  let e₁ : Circle ≃ₜ (A⁻¹.torusHomeomorph '' C) := e.trans (A⁻¹.torusHomeomorph.image C)
  let M : Matrix (Fin 2) (Fin 2) ℤ := (A⁻¹ : GL (Fin 2) ℤ)
  have hMA : M * (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    change ((A⁻¹ * A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1; simp
  have hMA00 : M 0 0 * p₀ + M 0 1 * q₀ = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1] using congrFun (congrFun hMA 0) 0
  have hMA10 : M 1 0 * p₀ + M 1 1 * q₀ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1] using congrFun (congrFun hMA 1) 0
  refine ⟨v, A, e₁, torusHomeomorph_image_meridian_eq' hA0 hA1, ?_, ?_⟩
  · have hEq : (⟨fun u ↦ (e₁ u).1.1,
        continuous_fst.comp (continuous_subtype_val.comp e₁.continuous)⟩ : C(Circle, Circle)) =
        f₁ ^ M 0 0 * f₂ ^ M 0 1 := by
      refine ContinuousMap.ext fun u ↦ ?_
      change (A⁻¹.torusHomeomorph (e u).1).1 = _
      rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply]; rfl
    rw [hEq, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_zpow,
      ContinuousMap.circleDegree_zpow]
    change M 0 0 * p + M 0 1 * q ≠ 0
    rw [hp_eq, hq_eq, show M 0 0 * ((d : ℤ) * p₀) + M 0 1 * ((d : ℤ) * q₀) =
      (d : ℤ) * (M 0 0 * p₀ + M 0 1 * q₀) by ring, hMA00, mul_one]
    exact_mod_cast hd_pos.ne'
  · have hEq : (⟨fun u ↦ (e₁ u).1.2,
        continuous_snd.comp (continuous_subtype_val.comp e₁.continuous)⟩ : C(Circle, Circle)) =
        f₁ ^ M 1 0 * f₂ ^ M 1 1 := by
      refine ContinuousMap.ext fun u ↦ ?_
      change (A⁻¹.torusHomeomorph (e u).1).2 = _
      rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply]; rfl
    rw [hEq, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_zpow,
      ContinuousMap.circleDegree_zpow]
    change M 1 0 * p + M 1 1 * q = 0
    rw [hp_eq, hq_eq, show M 1 0 * ((d : ℤ) * p₀) + M 1 1 * ((d : ℤ) * q₀) =
      (d : ℤ) * (M 1 0 * p₀ + M 1 1 * q₀) by ring, hMA10, mul_zero]

/-- Any continuous map `g : C(Circle, Circle)` of degree `0` lifts to `ψ : C(Circle, ℝ)` with
`Circle.exp (ψ u) = g u`. -/
theorem exists_lift_of_circleDegree_eq_zero (g : C(Circle, Circle))
    (hg : g.circleDegree = 0) :
    ∃ ψ : C(Circle, ℝ), ∀ u : Circle, Circle.exp (ψ u) = g u := by
  obtain ⟨F, hF⟩ := g.exists_isCircleLift
  have hq : Topology.IsQuotientMap Circle.exp :=
    (Circle.isCoveringMap_exp.isOpenQuotientMap Circle.exp_surjective).isQuotientMap
  have hfac : Function.FactorsThrough (⟨F, hF.continuous⟩ : C(ℝ, ℝ)) Circle.exp := by
    intro s t hst; obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.mp hst
    have h1 := hF.add_int_mul_two_pi t k
    simpa [hg] using h1
  let ψ : C(Circle, ℝ) := hq.lift ⟨F, hF.continuous⟩ hfac
  refine ⟨ψ, fun u ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  have h1 : ψ (Circle.exp t) = F t :=
    DFunLike.congr_fun (hq.lift_comp ⟨F, hF.continuous⟩ hfac) t
  rw [h1, hF.exp_eq]

/-- Any brick-wall grid curve `Γ` in `openAnnulus r₁ r₂` projects under `torusPlaneCover` to a
curve admitting a `HasUniformCollar` along a generic meridian angle `θ₁`. -/
private lemma exists_uniformCollar_of_brick_grid {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) {N : ℕ} (hN2 : 2 ≤ N) {Lℤ : List (ℤ × ℤ)}
    (hLch : List.IsChain IntGridAdj Lℤ)
    (hLim : ∀ (k : ℕ) (hk : k < Lℤ.length), 0 < Lℤ[k].2 ∧ Lℤ[k].2 < 2 * (N : ℤ))
    {Γ : Set ℂ} (hΓ_open : Γ ⊆ openAnnulus r₁ r₂)
    (hΓ_union : Γ = ⋃ i : Fin (Lℤ.length - 1),
      annulusMap r₁ r₂ '' ((fun z : ℂ ↦ ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) * z) ''
        segment ℝ (intGridPt (Lℤ[i.val]'(by omega)))
          (intGridPt (Lℤ[i.val + 1]'(by omega))))) :
    ∃ (θ₁ : ℝ) (F : Set Circle), HasUniformCollar (torusPlaneCover '' Γ) θ₁ F := by
  classical
  let gridRad (m : Fin (2 * N + 1)) : ℝ :=
    r₁ + (r₂ - r₁) * ((m.val : ℝ) / (2 * (N : ℝ)))
  let badCirc : Finset Circle :=
    Finset.univ.image (fun m : Fin (2 * N + 1) ↦ Circle.exp (Real.log (gridRad m)))
  have hInf : Set.Infinite (Set.univ : Set Circle) := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ Circle.exp (π / ((n : ℝ) + 2)))
      (fun a b hab ↦ ?_) (fun _ ↦ mem_univ _)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hab
    have hpi : 0 < π := Real.pi_pos
    have ha : 0 < π / ((a : ℝ) + 2) ∧ π / ((a : ℝ) + 2) < π :=
      ⟨by positivity, div_lt_self hpi (by linarith)⟩
    have hb : 0 < π / ((b : ℝ) + 2) ∧ π / ((b : ℝ) + 2) < π :=
      ⟨by positivity, div_lt_self hpi (by linarith)⟩
    have hk0 : k = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    have h1 := mul_left_cancel₀ hpi.ne' (by simpa [div_eq_mul_inv] using hk :
      π * ((a : ℝ) + 2)⁻¹ = π * ((b : ℝ) + 2)⁻¹)
    exact_mod_cast (by linarith [inv_injective h1] : (a : ℝ) = b)
  obtain ⟨v₁, -, hv₁_good⟩ := hInf.exists_notMem_finset badCirc
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective v₁
  have hpre_open : IsOpen (Circle.exp ⁻¹' (badCirc : Set Circle)ᶜ) :=
    badCirc.finite_toSet.isClosed.isOpen_compl.preimage Circle.exp.continuous
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.isOpen_iff.mp hpre_open θ₁ hv₁_good
  let η : ℝ := min (η₀ / 2) (π / 4)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by positivity)
  have hη_lt : η < π / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hη_avoid : ∀ (m : Fin (2 * N + 1)) (θ : ℝ), θ ∈ Icc (θ₁ - η) (θ₁ + η) →
      Circle.exp (Real.log (gridRad m)) ≠ Circle.exp θ := fun m θ hθ heq ↦ by
    have hmem : θ ∈ Metric.ball θ₁ η₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : η ≤ η₀ / 2 := min_le_left _ _; constructor <;> linarith [hθ.1, hθ.2]
    exact hη₀_sub hmem (heq ▸ Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
  let scale : ℂ → ℂ := fun w ↦ ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) * w
  let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
    annulusMap r₁ r₂ '' (scale ''
      segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega))))
  have hscale_re : ∀ w : ℂ, (scale w).re = w.re / (2 * (N : ℝ)) := fun w ↦ by
    simp only [scale, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; ring
  have hscale_im : ∀ w : ℂ, (scale w).im = w.im / (2 * (N : ℝ)) := fun w ↦ by
    simp only [scale, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; ring
  have hedge_collar : ∀ (i : Fin (Lℤ.length - 1)) (z : ℂ) (θ : ℝ),
      z ∈ edge i → θ ∈ Icc (θ₁ - η) (θ₁ + η) →
      (torusPlaneCover z).2 = Circle.exp θ →
      (torusPlaneCover z).1 =
        Circle.exp (2 * π * (((Lℤ[i.val]'(by omega)).1 : ℝ) / (2 * (N : ℝ)))) ∧
      ∀ θ' ∈ Icc (θ₁ - η) (θ₁ + η),
        ∃ z' ∈ edge i, torusPlaneCover z' = ((torusPlaneCover z).1, Circle.exp θ') := by
    intro i z θ hz hθ hz2
    set pA := Lℤ[i.val]'(by omega)
    set pB := Lℤ[i.val + 1]'(by omega)
    have hpA_im : 0 < pA.2 ∧ pA.2 < 2 * (N : ℤ) := hLim i.val (by omega)
    have hpB_im : 0 < pB.2 ∧ pB.2 < 2 * (N : ℤ) := hLim (i.val + 1) (by omega)
    have hz_ne0 : z ≠ 0 := norm_pos_iff.mp (hr₁.trans (mem_openAnnulus_iff.mp
      (hΓ_open (hΓ_union ▸ mem_iUnion.mpr ⟨i, hz⟩))).1)
    have hz_exp : Circle.exp (Real.log ‖z‖) = Circle.exp θ := by
      rw [torusPlaneCover_of_ne_zero hz_ne0] at hz2; exact hz2
    have hrad : pA.1 = pB.1 ∧ (pA.2 + 1 = pB.2 ∨ pB.2 + 1 = pA.2) := by
      rcases (List.isChain_iff_getElem.mp hLch) i.val (by omega) with hv | hh
      · exact hv
      · exfalso
        have hEq2 : pA.2 = pB.2 := hh.1
        obtain ⟨_, ⟨w, hw_seg, rfl⟩, rfl⟩ := hz
        rw [segment_eq_image] at hw_seg; obtain ⟨t, ht, rfl⟩ := hw_seg
        have him_eq : ((1 - t) • intGridPt pA + t • intGridPt pB).im = (pA.2 : ℝ) := by
          simp [Complex.real_smul, intGridPt_im, hEq2]; ring
        let m : Fin (2 * N + 1) := ⟨pA.2.toNat, by omega⟩
        have hm_cast : (m.val : ℝ) = (pA.2 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ pA.2)
        have hn :
            ‖annulusMap r₁ r₂ (scale ((1 - t) • intGridPt pA + t • intGridPt pB))‖ =
              gridRad m := by
          rw [norm_annulusMap hr₁ hr₁₂ (by
            rw [hscale_im, him_eq]
            exact div_nonneg (by exact_mod_cast hpA_im.1.le) (by positivity)),
            hscale_im, him_eq, ← hm_cast]
        exact hη_avoid m θ hθ (by rw [← hn, hz_exp])
    let mA : Fin (2 * N + 1) := ⟨pA.2.toNat, by omega⟩
    let mB : Fin (2 * N + 1) := ⟨pB.2.toNat, by omega⟩
    have hmA_c : (mA.val : ℝ) = (pA.2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ pA.2)
    have hmB_c : (mB.val : ℝ) = (pB.2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ pB.2)
    let u₀ : Circle := Circle.exp (2 * π * ((pA.1 : ℝ) / (2 * (N : ℝ))))
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        let r_t : ℝ := (1 - t) * gridRad mA + t * gridRad mB
        0 < r_t ∧ annulusMap r₁ r₂ (scale ((1 - t) • intGridPt pA + t • intGridPt pB)) =
          expCyl (u₀, Real.log r_t) := by
      intro t ht r_t
      have hre_v : (scale ((1 - t) • intGridPt pA + t • intGridPt pB)).re =
          (pA.1 : ℝ) / (2 * (N : ℝ)) := by
        rw [hscale_re]; simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
          intGridPt_re, intGridPt_im, zero_mul, sub_zero, hrad.1]; ring
      have him_v : (scale ((1 - t) • intGridPt pA + t • intGridPt pB)).im =
          ((1 - t) * (mA.val : ℝ) + t * (mB.val : ℝ)) / (2 * (N : ℝ)) := by
        rw [hscale_im, hmA_c, hmB_c]
        simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im,
          intGridPt_re, intGridPt_im, zero_mul, add_zero]
      have him_nn : 0 ≤ (scale ((1 - t) • intGridPt pA + t • intGridPt pB)).im := by
        rw [him_v]; apply div_nonneg _ (by positivity); nlinarith [ht.1, ht.2]
      have hr_eq : r₁ + (r₂ - r₁) *
          (scale ((1 - t) • intGridPt pA + t • intGridPt pB)).im = r_t := by
        rw [him_v]; dsimp [r_t, gridRad]; ring
      have hr_pos : 0 < r_t := by rw [← hr_eq]; nlinarith [hr₁, hr₁₂, him_nn]
      refine ⟨hr_pos, ?_⟩
      set w_t := annulusMap r₁ r₂ (scale ((1 - t) • intGridPt pA + t • intGridPt pB))
      have hn : ‖w_t‖ = r_t := by rw [norm_annulusMap hr₁ hr₁₂ him_nn, hr_eq]
      have hd : w_t / (‖w_t‖ : ℂ) = (u₀ : ℂ) := by
        rw [annulusMap_div_norm hr₁ hr₁₂ him_nn, hre_v]
        simp only [u₀, Circle.coe_exp]; congr 1; push_cast; ring
      rw [expCyl, Real.exp_log hr_pos, Complex.real_smul, ← hd, hn,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    obtain ⟨_, ⟨w₀, hw₀_seg, rfl⟩, rfl⟩ := hz
    rw [segment_eq_image] at hw₀_seg; obtain ⟨t₀, ht₀, rfl⟩ := hw₀_seg
    have h0 := hseg t₀ ht₀
    have hz1 : (torusPlaneCover (annulusMap r₁ r₂
        (scale ((1 - t₀) • intGridPt pA + t₀ • intGridPt pB)))).1 = u₀ := by
      rw [h0.2, torusPlaneCover_expCyl]; rfl
    refine ⟨hz1, fun θ' hθ' ↦ ?_⟩
    have hz_norm :
        ‖annulusMap r₁ r₂ (scale ((1 - t₀) • intGridPt pA + t₀ • intGridPt pB))‖ =
          (1 - t₀) * gridRad mA + t₀ * gridRad mB := by
      rw [h0.2, norm_expCyl, Real.exp_log h0.1]
    obtain ⟨k₀, hk₀⟩ := Circle.exp_eq_exp.mp hz_exp
    let lo : ℝ := Real.log (min (gridRad mA) (gridRad mB))
    let hi : ℝ := Real.log (max (gridRad mA) (gridRad mB))
    have hA_pos : 0 < gridRad mA := by
      have hdiv : (0 : ℝ) ≤ (mA.val : ℝ) / (2 * (N : ℝ)) :=
        div_nonneg (Nat.cast_nonneg _) (by positivity)
      dsimp [gridRad]; nlinarith [hr₁, hr₁₂]
    have hB_pos : 0 < gridRad mB := by
      have hdiv : (0 : ℝ) ≤ (mB.val : ℝ) / (2 * (N : ℝ)) :=
        div_nonneg (Nat.cast_nonneg _) (by positivity)
      dsimp [gridRad]; nlinarith [hr₁, hr₁₂]
    have hmem_Icc : Real.log ‖annulusMap r₁ r₂
        (scale ((1 - t₀) • intGridPt pA + t₀ • intGridPt pB))‖ ∈ Icc lo hi := by
      rw [hz_norm]
      have hmin_le : min (gridRad mA) (gridRad mB) ≤
          (1 - t₀) * gridRad mA + t₀ * gridRad mB := by
        have h1 := min_le_left (gridRad mA) (gridRad mB)
        have h2 := min_le_right (gridRad mA) (gridRad mB)
        nlinarith [ht₀.1, ht₀.2]
      have hle_max : (1 - t₀) * gridRad mA + t₀ * gridRad mB ≤
          max (gridRad mA) (gridRad mB) := by
        have h1 := le_max_left (gridRad mA) (gridRad mB)
        have h2 := le_max_right (gridRad mA) (gridRad mB)
        nlinarith [ht₀.1, ht₀.2]
      exact ⟨Real.log_le_log (lt_min hA_pos hB_pos) hmin_le, Real.log_le_log h0.1 hle_max⟩
    have hnot_lo : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), lo ≠ s + k₀ * (2 * π) := by
      intro s hs h
      have hexp : Circle.exp lo = Circle.exp s := by
        rw [h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      rcases min_choice (gridRad mA) (gridRad mB) with hm | hm
      · exact hη_avoid mA s hs (by simpa [lo, hm] using hexp)
      · exact hη_avoid mB s hs (by simpa [lo, hm] using hexp)
    have hnot_hi : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), hi ≠ s + k₀ * (2 * π) := by
      intro s hs h
      have hexp : Circle.exp hi = Circle.exp s := by
        rw [h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      rcases max_choice (gridRad mA) (gridRad mB) with hm | hm
      · exact hη_avoid mA s hs (by simpa [hi, hm] using hexp)
      · exact hη_avoid mB s hs (by simpa [hi, hm] using hexp)
    have hlo_lt : lo < θ₁ - η + k₀ * (2 * π) := by
      by_contra hge; push Not at hge
      have hle : lo ≤ θ + k₀ * (2 * π) := hk₀ ▸ hmem_Icc.1
      exact hnot_lo (lo - k₀ * (2 * π)) ⟨by linarith, by linarith [hθ.2]⟩ (by ring)
    have hhi_gt : θ₁ + η + k₀ * (2 * π) < hi := by
      by_contra hle; push Not at hle
      have hge : θ + k₀ * (2 * π) ≤ hi := hk₀ ▸ hmem_Icc.2
      exact hnot_hi (hi - k₀ * (2 * π)) ⟨by linarith [hθ.1], by linarith⟩ (by ring)
    let r' : ℝ := Real.exp (θ' + k₀ * (2 * π))
    have hr'_btwn :
        min (gridRad mA) (gridRad mB) ≤ r' ∧ r' ≤ max (gridRad mA) (gridRad mB) := by
      have h1 : lo < θ' + k₀ * (2 * π) := by linarith [hθ'.1]
      have h2 : θ' + k₀ * (2 * π) < hi := by linarith [hθ'.2]
      exact ⟨by rw [← Real.exp_log (lt_min hA_pos hB_pos)]; exact (Real.exp_lt_exp.mpr h1).le,
             by rw [← Real.exp_log (lt_of_lt_of_le hA_pos (le_max_left _ _))]
                exact (Real.exp_lt_exp.mpr h2).le⟩
    have hAB_ne : gridRad mA ≠ gridRad mB := fun h ↦ by
      have h1 : (mA.val : ℝ) = (mB.val : ℝ) := by
        dsimp [gridRad] at h
        have h2 : (r₂ - r₁) * ((mA.val : ℝ) / (2 * (N : ℝ))) =
            (r₂ - r₁) * ((mB.val : ℝ) / (2 * (N : ℝ))) := by linarith
        have h3 := mul_left_cancel₀ (sub_ne_zero.mpr hr₁₂.ne') h2
        exact mul_right_cancel₀ (inv_ne_zero (by positivity : (2 * (N : ℝ)) ≠ 0))
          (by simpa [div_eq_mul_inv] using h3)
      rw [hmA_c, hmB_c] at h1
      have : pA.2 = pB.2 := by exact_mod_cast h1
      omega
    let t' : ℝ := (r' - gridRad mA) / (gridRad mB - gridRad mA)
    have ht' : t' ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hAB_ne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr'_btwn
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hr'_btwn
        have h1 : r' - gridRad mA ≤ 0 := by linarith
        have h2 : gridRad mB - gridRad mA < 0 := by linarith
        exact ⟨div_nonneg_of_nonpos h1 h2.le, (div_le_one_of_neg h2).mpr (by linarith)⟩
    have hr'_eq : (1 - t') * gridRad mA + t' * gridRad mB = r' := by
      dsimp [t']; have hne : gridRad mB - gridRad mA ≠ 0 := sub_ne_zero.mpr hAB_ne.symm
      field_simp; ring
    let z' := annulusMap r₁ r₂ (scale ((1 - t') • intGridPt pA + t' • intGridPt pB))
    have hmem_z' : z' ∈ edge i :=
      ⟨scale ((1 - t') • intGridPt pA + t' • intGridPt pB),
        ⟨(1 - t') • intGridPt pA + t' • intGridPt pB,
          segment_eq_image (𝕜 := ℝ) (intGridPt pA) (intGridPt pB) ▸
            ⟨t', ht', rfl⟩, rfl⟩, rfl⟩
    refine ⟨z', hmem_z', ?_⟩
    have h' := (hseg t' ht').2
    rw [hr'_eq] at h'
    rw [hz1]; change torusPlaneCover z' = (u₀, Circle.exp θ')
    rw [show z' = expCyl (u₀, Real.log r') from h', torusPlaneCover_expCyl]
    simp only [torusCover, r', Real.log_exp, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  let F : Set Circle := {u : Circle | (u, Circle.exp θ₁) ∈ torusPlaneCover '' Γ}
  have hF_sub : F ⊆ Set.range (fun i : Fin (Lℤ.length - 1) ↦
      Circle.exp (2 * π * (((Lℤ[i.val]'(by omega)).1 : ℝ) / (2 * (N : ℝ))))) := by
    intro u hu
    obtain ⟨z, hzΓ, hzx⟩ := hu
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hΓ_union ▸ hzΓ)
    have h1 := (hedge_collar i z θ₁ hzi ⟨by linarith, by linarith⟩ (congrArg Prod.snd hzx)).1
    exact ⟨i, h1.symm.trans (congrArg Prod.fst hzx)⟩
  refine ⟨θ₁, F, (Set.finite_range _).subset hF_sub, η, hη_pos, hη_lt, ?_⟩
  ext ⟨u, v⟩; simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, hzΓ, hzx⟩, θ, hθ, rfl⟩
    refine ⟨?_, θ, hθ, rfl⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hΓ_union ▸ hzΓ)
    obtain ⟨z', hz'i, hz'x⟩ :=
      (hedge_collar i z θ hzi hθ (congrArg Prod.snd hzx)).2 θ₁ ⟨by linarith, by linarith⟩
    exact ⟨z', hΓ_union ▸ mem_iUnion.mpr ⟨i, hz'i⟩, by rw [hz'x, congrArg Prod.fst hzx]⟩
  · rintro ⟨⟨z, hzΓ, hzx⟩, θ, hθ, rfl⟩
    refine ⟨?_, θ, hθ, rfl⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hΓ_union ▸ hzΓ)
    obtain ⟨z', hz'i, hz'x⟩ :=
      (hedge_collar i z θ₁ hzi ⟨by linarith, by linarith⟩ (congrArg Prod.snd hzx)).2 θ hθ
    exact ⟨z', hΓ_union ▸ mem_iUnion.mpr ⟨i, hz'i⟩, by rw [hz'x, congrArg Prod.fst hzx]⟩

/-- Brick-wall taming: given `C₁` with nonzero horizontal degree and zero vertical degree,
finds an ambiently isotopic curve `C₁'`, a meridian angle `θ₁`, and a finite set `F` with
`HasUniformCollar C₁' θ₁ F`. -/
theorem exists_tamed_brick_curve {C₁ : Set (Circle × Circle)}
    (e₁ : Circle ≃ₜ C₁)
    (hg₁ : (⟨fun u ↦ (e₁ u).1.1,
      continuous_fst.comp (continuous_subtype_val.comp e₁.continuous)⟩ :
      C(Circle, Circle)).circleDegree ≠ 0)
    (hg₂ : (⟨fun u ↦ (e₁ u).1.2,
      continuous_snd.comp (continuous_subtype_val.comp e₁.continuous)⟩ :
      C(Circle, Circle)).circleDegree = 0) :
    ∃ (C₁' : Set (Circle × Circle)) (θ₁ : ℝ) (F : Set Circle),
      IsAmbientlyIsotopicSet C₁ C₁' ∧ HasUniformCollar C₁' θ₁ F := by
  classical
  let g₁ : C(Circle, Circle) :=
    ⟨fun u ↦ (e₁ u).1.1, continuous_fst.comp (continuous_subtype_val.comp e₁.continuous)⟩
  let g₂ : C(Circle, Circle) :=
    ⟨fun u ↦ (e₁ u).1.2, continuous_snd.comp (continuous_subtype_val.comp e₁.continuous)⟩
  obtain ⟨ψ, hψ⟩ := exists_lift_of_circleDegree_eq_zero g₂ hg₂
  let liftEmb : Circle → Circle × ℝ := fun u ↦ (g₁ u, ψ u)
  have hlift_cont : Continuous liftEmb := g₁.continuous.prodMk ψ.continuous
  have hlift_cov : ∀ u : Circle, torusCover (liftEmb u) = (e₁ u).1 :=
    fun u ↦ Prod.ext rfl (hψ u)
  have hlift_inj : Function.Injective liftEmb := fun u w h ↦
    e₁.injective (Subtype.ext (by rw [← hlift_cov, ← hlift_cov, h]))
  let C_tilde : Set (Circle × ℝ) := Set.range liftEmb
  have hC_tilde_inj : Set.InjOn torusCover C_tilde := by
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩ heq
    rw [hlift_cov, hlift_cov] at heq
    exact congrArg liftEmb (e₁.injective (Subtype.ext heq))
  let Γ₀ : Set ℂ := expCyl '' C_tilde
  have hΓ₀_J : IsJordanCurve Γ₀ := by
    let f : Circle → Γ₀ := fun u ↦
      ⟨expCyl (liftEmb u), ⟨liftEmb u, ⟨u, rfl⟩, rfl⟩⟩
    have hf_cont : Continuous f := (continuous_expCyl.comp hlift_cont).subtype_mk _
    have hf_bij : Function.Bijective f :=
      ⟨fun u w h ↦ hlift_inj (expCyl_injective (congrArg Subtype.val h)),
       fun ⟨_, _, ⟨u, rfl⟩, rfl⟩ ↦ ⟨u, rfl⟩⟩
    exact isJordanCurve_iff.mpr
      ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont).symm⟩
  have h0_in_Γ₀ : (0 : ℂ) ∈ jordanInside Γ₀ := by
    let γ₀ : Path (expCyl (liftEmb 1)) (expCyl (liftEmb 1)) :=
      { toFun := fun t ↦ expCyl (liftEmb (Circle.expLoop t))
        continuous_toFun := continuous_expCyl.comp (hlift_cont.comp Circle.expLoop.continuous)
        source' := by simp
        target' := by simp }
    have hγ₀_rng : Set.range γ₀ = Γ₀ := by
      ext z; simp only [mem_range, Γ₀, C_tilde, mem_image, exists_exists_eq_and]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨Circle.expLoop t, ht⟩, fun ⟨u, hu⟩ ↦ by
        obtain ⟨t, rfl⟩ := unitToCircle_surjective u
        refine ⟨t, ?_⟩
        change expCyl (liftEmb (Circle.expLoop t)) = z
        rw [Circle.expLoop_apply, ← unitToCircle_apply]; exact hu⟩
    let u₀ : Path (g₁ 1) (g₁ 1) := Circle.expLoop.map g₁.continuous
    rw [← hγ₀_rng]
    exact mem_jordanInside_of_degree_ne_zero γ₀ (hγ₀_rng.symm ▸ hΓ₀_J)
      (fun t ↦ expCyl_ne_zero _) u₀
      (fun t ↦ by
        change (g₁ (Circle.expLoop t) : ℂ) =
          expCyl (liftEmb (Circle.expLoop t)) / (‖expCyl (liftEmb (Circle.expLoop t))‖ : ℂ)
        exact (expCyl_div_norm (liftEmb (Circle.expLoop t))).symm)
      (by simpa [u₀, ← ContinuousMap.circleDegree_def] using hg₁)
  obtain ⟨W, hW_open, hC_tilde_W, hW_inj⟩ :=
    exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
      isLocalHomeomorph_torusCover (isCompact_range hlift_cont) hC_tilde_inj
  let U : Set ℂ := expCyl '' W
  have hU_open : IsOpen U := isOpen_image_expCyl hW_open
  have hΓ₀_U : Γ₀ ⊆ U := Set.image_mono hC_tilde_W
  have hEmb : IsOpenEmbedding (U.domRestrict torusPlaneCover) :=
    isOpenEmbedding_torusPlaneCover_of_injOn hW_open hW_inj
  obtain ⟨δ, hδ_pos, hthick_iso⟩ :=
    exists_thickening_ambientIsotopy_complex_of_jordan hU_open hΓ₀_J hΓ₀_U h0_in_Γ₀
  obtain ⟨r₁, hr₁_pos, hball_r₁⟩ :=
    Metric.isOpen_iff.mp hΓ₀_J.isOpen_jordanInside (0 : ℂ) h0_in_Γ₀
  let r₁' : ℝ := r₁ / 2
  have hr₁'_pos : 0 < r₁' := half_pos hr₁_pos
  have hcl_r₁' : closedBall (0 : ℂ) r₁' ⊆ jordanInside Γ₀ :=
    (closedBall_subset_ball (by dsimp [r₁']; linarith)).trans hball_r₁
  obtain ⟨zMin, hzMin, hMin⟩ :=
    hΓ₀_J.isCompact.exists_isMinOn hΓ₀_J.nonempty continuous_norm.continuousOn
  obtain ⟨zMax, hzMax, hMax⟩ :=
    hΓ₀_J.isCompact.exists_isMaxOn hΓ₀_J.nonempty continuous_norm.continuousOn
  let r₂ : ℝ := max (‖zMax‖ + 1) (r₁' + 1)
  have hr₁₂ : r₁' < r₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hMin_gt : r₁' < ‖zMin‖ := by
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp (disjoint_jordanInside_self Γ₀)
      (hcl_r₁' (mem_closedBall_zero_iff.mpr hle)) hzMin
  have hMax_lt : ‖zMax‖ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let δ' : ℝ := min δ (min (‖zMin‖ - r₁') (r₂ - ‖zMax‖)) / 2
  have hδ'_pos : 0 < δ' :=
    half_pos (lt_min hδ_pos (lt_min (sub_pos.mpr hMin_gt) (sub_pos.mpr hMax_lt)))
  have hδ'_le_δ : δ' ≤ δ := by
    have := min_le_left δ (min (‖zMin‖ - r₁') (r₂ - ‖zMax‖)); dsimp [δ']; linarith
  have hδ'_lt_min : δ' < ‖zMin‖ - r₁' := by
    have := (min_le_right δ _).trans (min_le_left (‖zMin‖ - r₁') (r₂ - ‖zMax‖))
    dsimp [δ']; linarith
  have hδ'_lt_max : δ' < r₂ - ‖zMax‖ := by
    have := (min_le_right δ _).trans (min_le_right (‖zMin‖ - r₁') (r₂ - ‖zMax‖))
    dsimp [δ']; linarith
  have hfill_sub_r₂ : filledHull Γ₀ ⊆ ball (0 : ℂ) r₂ := by
    have hEnc : JordanStrictlyEncloses Γ₀ (sphere 0 r₂) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (hr₁'_pos.trans hr₁₂).le]
      intro z hz; exact mem_ball_zero_iff.mpr ((hMax hz).trans_lt hMax_lt)
    rw [← jordanInside_sphere 0 (hr₁'_pos.trans hr₁₂).le]
    exact hEnc.filledHull_subset_jordanInside hΓ₀_J
      (isJordanCurve_sphere 0 (hr₁'_pos.trans hr₁₂))
  let B : Set ℂ := filledHull Γ₀ \ Metric.thickening δ' Γ₀
  let T : Set ℂ := (closedBall (0 : ℂ) r₂ \ jordanInside Γ₀) \ Metric.thickening δ' Γ₀
  have hB_comp : IsCompact B := hΓ₀_J.isCompact_filledHull.diff Metric.isOpen_thickening
  have hT_comp : IsCompact T :=
    ((isCompact_closedBall (0 : ℂ) r₂).diff hΓ₀_J.isOpen_jordanInside).diff
      Metric.isOpen_thickening
  have hB_in : B ⊆ jordanInside Γ₀ := fun z ⟨hzF, hzT⟩ ↦
    mem_jordanInside_iff.mpr
      ⟨hzF, fun hzΓ ↦ hzT (Metric.self_subset_thickening hδ'_pos Γ₀ hzΓ)⟩
  have hinner_B : sphere (0 : ℂ) r₁' ⊆ B := fun z hz ↦
    ⟨jordanInside_subset_filledHull Γ₀
      (hcl_r₁' (sphere_subset_closedBall hz)), fun hth ↦ by
      obtain ⟨w, hwΓ, hwdist⟩ := Metric.mem_thickening_iff.mp hth
      have h1 : ‖zMin‖ ≤ ‖w‖ := hMin hwΓ
      have h2 : ‖w‖ - ‖z‖ ≤ dist z w := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le w z
      linarith [mem_sphere_zero_iff_norm.mp hz]⟩
  have houter_T : sphere (0 : ℂ) r₂ ⊆ T := fun z hz ↦
    ⟨⟨sphere_subset_closedBall hz, fun hin ↦ by
        linarith [mem_ball_zero_iff.mp (hfill_sub_r₂ (jordanInside_subset_filledHull Γ₀ hin)),
          mem_sphere_zero_iff_norm.mp hz]⟩,
      fun hth ↦ by
        obtain ⟨w, hwΓ, hwdist⟩ := Metric.mem_thickening_iff.mp hth
        have h1 : ‖w‖ ≤ ‖zMax‖ := hMax hwΓ
        have h2 : ‖z‖ - ‖w‖ ≤ dist z w := by rw [dist_eq_norm]; exact norm_sub_norm_le z w
        linarith [mem_sphere_zero_iff_norm.mp hz]⟩
  obtain ⟨N, Lℤ, Γ, hN2, -, -, hLch, hLim, hΓ_J, hΓ_open,
      hΓ_ball, hΓ_disj, hΓ_union, -⟩ :=
    exists_jordanCurve_annulus_grid_disjoint hr₁'_pos hr₁₂ hB_comp hT_comp isCompact_empty
      hinner_B houter_T
      (by rw [union_empty, Set.disjoint_left]; intro z hzB hzT; exact hzT.1.2 (hB_in hzB))
  have h0_in_Γ : (0 : ℂ) ∈ jordanInside Γ := hΓ_ball (mem_closedBall_self hr₁'_pos.le)
  have hΓ_sub_th : Γ ⊆ Metric.thickening δ Γ₀ := fun z hz ↦ by
    have hz_cl : z ∈ closedBall (0 : ℂ) r₂ :=
      mem_closedBall_zero_iff.mpr (mem_openAnnulus_iff.mp (hΓ_open hz)).2.le
    refine Metric.thickening_mono hδ'_le_δ Γ₀ ?_
    by_contra hnot
    by_cases hin : z ∈ jordanInside Γ₀
    · exact Set.disjoint_left.mp hΓ_disj hz
        (Or.inl (Or.inl ⟨jordanInside_subset_filledHull Γ₀ hin, hnot⟩))
    · exact Set.disjoint_left.mp hΓ_disj hz (Or.inl (Or.inr ⟨⟨hz_cl, hin⟩, hnot⟩))
  obtain ⟨K, Φ, hK_comp, hKU, hΦ_supp, hΦ_fin⟩ := hthick_iso Γ hΓ_J hΓ_sub_th h0_in_Γ
  let Ψ := pushAmbientIsotopyOn hU_open hEmb hK_comp hKU Φ hΦ_supp
  let C₁' : Set (Circle × Circle) := Ψ.finalHomeomorph '' C₁
  have hC₁_eq : C₁ = torusPlaneCover '' Γ₀ := by
    ext x; constructor
    · intro hx; let u := e₁.symm ⟨x, hx⟩
      refine ⟨expCyl (liftEmb u), ⟨liftEmb u, ⟨u, rfl⟩, rfl⟩, ?_⟩
      rw [torusPlaneCover_expCyl, hlift_cov]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      rw [torusPlaneCover_expCyl, hlift_cov]; exact (e₁ u).2
  have hC₁'_eq : C₁' = torusPlaneCover '' Γ := by
    change Ψ.finalHomeomorph '' C₁ = torusPlaneCover '' Γ
    rw [hC₁_eq, ← hΦ_fin]
    ext x; simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨Φ.finalHomeomorph z, ⟨z, hz, rfl⟩, ?_⟩
      simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact (pushAmbientIsotopyOn_apply_of_mem hU_open hEmb hK_comp hKU Φ hΦ_supp 1
        (hΓ₀_U hz)).symm
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨torusPlaneCover z, ⟨z, hz, rfl⟩, ?_⟩
      simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact pushAmbientIsotopyOn_apply_of_mem hU_open hEmb hK_comp hKU Φ hΦ_supp 1 (hΓ₀_U hz)
  obtain ⟨θ₁, F, hcol⟩ :=
    exists_uniformCollar_of_brick_grid hr₁'_pos hr₁₂ hN2 hLch hLim hΓ_open hΓ_union
  exact ⟨C₁', θ₁, F, ⟨Ψ, rfl⟩, hC₁'_eq.symm ▸ hcol⟩

end SlopeAndTaming

/-! ### Section 3: Radial Winding Trichotomy and Circular Arc Paths -/

section WindingAndArcs

/-- Radial projection of a loop `γ : Path x x` in `ℂ \ {0}` onto `Circle`. -/
def radialLoop {x : ℂ} (γ : Path x x) (h0 : ∀ t : I, γ t ≠ 0) :
    Path (⟨x / (‖x‖ : ℂ), norm_div_norm_mem_unitSphere (γ.source ▸ h0 0)⟩ : Circle)
      ⟨x / (‖x‖ : ℂ), norm_div_norm_mem_unitSphere (γ.source ▸ h0 0)⟩ where
  toFun t := ⟨γ t / (‖γ t‖ : ℂ), norm_div_norm_mem_unitSphere (h0 t)⟩
  continuous_toFun :=
    (γ.continuous.div (Complex.continuous_ofReal.comp (continuous_norm.comp γ.continuous))
      fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h0 t))).subtype_mk _
  source' := Subtype.ext (by simp [γ.source])
  target' := Subtype.ext (by simp [γ.target])

/-- Pointwise value of `radialLoop`. -/
@[simp] theorem coe_radialLoop_apply {x : ℂ} (γ : Path x x)
    (h0 : ∀ t : I, γ t ≠ 0) (t : I) :
    (radialLoop γ h0 t : ℂ) = γ t / (‖γ t‖ : ℂ) := by rfl

/-- For any simple closed path `γ : Path x x` in `ℂ \ {0}`, its radial winding degree lies in
`{-1, 0, 1}` and vanishes if and only if `0 ∉ jordanInside (range γ)`. -/
theorem radialLoop_degree_trichotomy {x : ℂ} (γ : Path x x)
    (hγ : ∀ ⦃s t : I⦄, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (h0 : ∀ t : I, γ t ≠ 0) :
    (Circle.degree (radialLoop γ h0) = -1 ∨ Circle.degree (radialLoop γ h0) = 0 ∨
      Circle.degree (radialLoop γ h0) = 1) ∧
    ((0 : ℂ) ∉ jordanInside (Set.range γ) ↔ Circle.degree (radialLoop γ h0) = 0) := by
  have hJ : IsJordanCurve (Set.range γ) := isJordanCurve_range_of_eq_or_eq_endpoints γ hγ
  have hpm_of_in : (0 : ℂ) ∈ jordanInside (Set.range γ) →
      Circle.degree (radialLoop γ h0) = 1 ∨ Circle.degree (radialLoop γ h0) = -1 := by
    intro hin
    have htoC_inj : Function.Injective γ.toCircle := by
      intro u₁ u₂ hu
      obtain ⟨t₁, rfl⟩ := unitToCircle_surjective u₁
      obtain ⟨t₂, rfl⟩ := unitToCircle_surjective u₂
      rw [γ.toCircle_unitToCircle, γ.toCircle_unitToCircle] at hu
      rcases hγ hu with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [unitToCircle_zero, unitToCircle_one]
      · rw [unitToCircle_one, unitToCircle_zero]
    have htoC_rng : ∀ u : Circle, γ.toCircle u ∈ Set.range γ := fun u ↦ by
      obtain ⟨t, rfl⟩ := unitToCircle_surjective u
      exact ⟨t, (γ.toCircle_unitToCircle t).symm⟩
    let f : Circle → Set.range γ := fun u ↦ ⟨γ.toCircle u, htoC_rng u⟩
    have hf_bij : Function.Bijective f :=
      ⟨fun a b hab ↦ htoC_inj (congrArg Subtype.val hab),
       fun ⟨_, t, rfl⟩ ↦ ⟨unitToCircle t, Subtype.ext (γ.toCircle_unitToCircle t)⟩⟩
    let φ : Circle ≃ₜ Set.range γ :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
        (γ.toCircle.continuous.subtype_mk htoC_rng)
    have hφ_ne0 : ∀ u : Circle, (φ u : ℂ) ≠ 0 := fun u h ↦
      Set.disjoint_left.mp (disjoint_jordanInside_self (Set.range γ)) hin (h ▸ (φ u).2)
    have hdeg1 := circleDegree_eq_one_or_neg_one_of_isJordanCurve_zero_mem_inside hJ hin φ
    have hEq : (⟨fun u : Circle ↦ ⟨(φ u : ℂ) / (‖(φ u : ℂ)‖ : ℂ),
          norm_div_norm_mem_unitSphere (hφ_ne0 u)⟩,
          ((continuous_subtype_val.comp φ.continuous).div
            (Complex.continuous_ofReal.comp (continuous_norm.comp
              (continuous_subtype_val.comp φ.continuous)))
            fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ_ne0 u))).subtype_mk
            _⟩ : C(Circle, Circle)) = (radialLoop γ h0).toCircle := by
      ext u; obtain ⟨t, rfl⟩ := unitToCircle_surjective u
      change (γ.toCircle (unitToCircle t) / (‖γ.toCircle (unitToCircle t)‖ : ℂ)) =
        ((radialLoop γ h0).toCircle (unitToCircle t) : ℂ)
      rw [γ.toCircle_unitToCircle, (radialLoop γ h0).toCircle_unitToCircle]; rfl
    have hdeg_eq : (radialLoop γ h0).toCircle.circleDegree = Circle.degree (radialLoop γ h0) :=
      ContinuousMap.circleDegree_toCircle (radialLoop γ h0)
    rcases hdeg1 with h1 | h1
    · exact Or.inl (by rw [← hdeg_eq, ← hEq]; exact h1)
    · exact Or.inr (by rw [← hdeg_eq, ← hEq]; exact h1)
  have hzero_of_not : (0 : ℂ) ∉ jordanInside (Set.range γ) →
      Circle.degree (radialLoop γ h0) = 0 := by
    intro hnot
    have h0_fill : (0 : ℂ) ∉ filledHull (Set.range γ) := fun h ↦
      hnot (mem_jordanInside_iff.mpr ⟨h, fun ⟨t, ht⟩ ↦ h0 t ht⟩)
    obtain ⟨φ, hφ_sph, -, hφ_ball⟩ := hJ.exists_homeomorph_image_sphere
    have hφ_ne : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ≠ 0 := fun z hz h0' ↦
      h0_fill (hφ_ball ▸ ⟨z, hz, h0'⟩)
    have hmem_ball :
        ∀ (s t : I), ((1 - (s : ℝ)) • φ.symm (γ t)) ∈ closedBall (0 : ℂ) 1 := by
      intro s t
      obtain ⟨w, hw, hweq⟩ : γ t ∈ φ '' sphere (0 : ℂ) 1 := hφ_sph.symm ▸ ⟨t, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2),
        show φ.symm (γ t) = w by rw [← hweq, φ.symm_apply_apply],
        mem_sphere_zero_iff_norm.mp hw, mul_one]
      linarith [s.2.1]
    let G : I × I → ℂ := fun p ↦ φ ((1 - (p.1 : ℝ)) • φ.symm (γ p.2))
    have hG_cont : Continuous G := φ.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (φ.symm.continuous.comp (γ.continuous.comp continuous_snd)))
    have hG_ne : ∀ p : I × I, G p ≠ 0 := fun p ↦ hφ_ne _ (hmem_ball p.1 p.2)
    let F : C(I × I, Circle) :=
      ⟨fun p ↦ ⟨G p / (‖G p‖ : ℂ), norm_div_norm_mem_unitSphere (hG_ne p)⟩,
       (hG_cont.div (Complex.continuous_ofReal.comp (continuous_norm.comp hG_cont))
         fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hG_ne p))).subtype_mk _⟩
    let c₀ : Circle := ⟨φ 0 / (‖φ 0‖ : ℂ),
      norm_div_norm_mem_unitSphere (hφ_ne 0 (mem_closedBall_self zero_le_one))⟩
    have hdeg := Circle.degree_eq_of_homotopy (radialLoop γ h0) (Path.refl c₀) F
      (fun t ↦ Subtype.ext (by
        change G (0, t) / (‖G (0, t)‖ : ℂ) = γ t / (‖γ t‖ : ℂ)
        rw [show G (0, t) = γ t by simp [G]]))
      (fun t ↦ Subtype.ext (by
        change G (1, t) / (‖G (1, t)‖ : ℂ) = φ 0 / (‖φ 0‖ : ℂ)
        rw [show G (1, t) = φ 0 by simp [G]]))
      (fun s ↦ Subtype.ext (by
        change G (s, 0) / (‖G (s, 0)‖ : ℂ) = G (s, 1) / (‖G (s, 1)‖ : ℂ)
        rw [show G (s, 0) = G (s, 1) by simp [G, γ.source, γ.target]]))
    rw [hdeg, Circle.degree_refl]
  by_cases hin : (0 : ℂ) ∈ jordanInside (Set.range γ)
  · rcases hpm_of_in hin with h1 | h1
    · exact ⟨Or.inr (Or.inr h1), ⟨fun h ↦ (h hin).elim, fun h0' ↦ by omega⟩⟩
    · exact ⟨Or.inl h1, ⟨fun h ↦ (h hin).elim, fun h0' ↦ by omega⟩⟩
  · have h0' := hzero_of_not hin
    exact ⟨Or.inr (Or.inl h0'), ⟨fun _ ↦ h0', fun _ ↦ hin⟩⟩

/-- Circular arc path of radius `r₀` sweeping linearly from angle `a` to angle `b`. -/
def circArcPath (r₀ a b : ℝ) :
    Path (r₀ • (Circle.exp a : ℂ)) (r₀ • (Circle.exp b : ℂ)) where
  toFun t := r₀ • (Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Pointwise formula for `circArcPath`. -/
@[simp] theorem circArcPath_apply (r₀ a b : ℝ) (t : I) :
    circArcPath r₀ a b t =
      r₀ • (Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) : ℂ) := by rfl

/-- Injectivity of `circArcPath r₀ a b` whenever `0 < r₀`, `a ≠ b`, and `|b - a| < 2 * π`. -/
theorem circArcPath_injective {r₀ a b : ℝ} (hr₀ : 0 < r₀) (hne : a ≠ b)
    (hlt : |b - a| < 2 * π) : Function.Injective (circArcPath r₀ a b) := by
  intro s t hst
  have h1 : Circle.exp ((1 - (s : ℝ)) * a + (s : ℝ) * b) =
      Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) :=
    Subtype.ext (smul_right_injective ℂ hr₀.ne' hst)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  have hdiff : ((s : ℝ) - (t : ℝ)) * (b - a) = (m : ℝ) * (2 * π) := by linarith
  have habs_st : |(s : ℝ) - (t : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
  have hm0 : m = 0 := by
    by_contra hne_m
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne_m
    have h1' : |(m : ℝ)| * (2 * π) = |(s : ℝ) - (t : ℝ)| * |b - a| := by
      have := congrArg abs hdiff
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
      exact this.symm
    have h2 : |(s : ℝ) - (t : ℝ)| * |b - a| ≤ |b - a| := by nlinarith [abs_nonneg (b - a)]
    nlinarith [Real.pi_pos]
  rw [hm0, Int.cast_zero, zero_mul] at hdiff
  exact Subtype.ext (by linarith [(mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne.symm)])

/-- Range of `circArcPath r₀ a b` for `a < b`. -/
theorem circArcPath_range {r₀ a b : ℝ} (hab : a < b) :
    Set.range (circArcPath r₀ a b) =
      (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(1 - (t : ℝ)) * a + (t : ℝ) * b,
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    let t : ℝ := (θ - a) / (b - a)
    refine ⟨⟨t, div_nonneg (by linarith [hθ.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [hθ.2])⟩, ?_⟩
    have hlin : (1 - t) * a + t * b = θ := by dsimp [t]; field_simp; ring
    change r₀ • (Circle.exp ((1 - t) * a + t * b) : ℂ) = r₀ • (Circle.exp θ : ℂ)
    rw [hlin]

end WindingAndArcs

end TopologicalSpace

end
