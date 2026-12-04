module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_1.RiemannSurface
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Vertical Strips, Contragredient Involution, and Number-Field Specialization

This module completes the foundational toolkit for the Riemann surface `IdelicZeta.QuasiCharacter G`
of continuous quasi-characters on a modulated topological group `(G, m)`. All declarations in this
module are proved under standard Lean axioms:

* **Abscissas of unitary twists**: `IdelicZeta.abscissa_toQuasiCharacter_mul_normChar`.
* **Relative vertical strips**: `IdelicZeta.strip`, `IdelicZeta.rightHalfPlane`,
  `IdelicZeta.componentStrip`, together with openness, closedness, nonemptiness, convexity-induced
  path-connectedness, and compactness of bounded vertical strips in the discretely modulated case.
* **Contragredient involution**: `IdelicZeta.contragredient` (`c ↦ |·|_G c⁻¹`), realized as an
  involutive homeomorphism and `C^ω` biholomorphic automorphism exchanging `strip hm I` with
  `strip hm ((fun x ↦ 1 - x) '' I)` and `component hm ω` with `component hm ω⁻¹`.
* **Number-field specialization**: identification of `TauCeti.GlobalNumberFields.ideleClassNorm` as
  an `ℝ>0`-modulated homomorphism on `IdeleClassGroup (𝓞 K) K` with kernel `normOne K`, linking
  `normChar`, `abscissa`, and `unitaryPart` to `HeckeCharacter.normPow`, `HeckeCharacter.shift`,
  and `HeckeCharacter.unitaryPart`, equipping `HeckeCharacter K` with a `C^ω` Riemann surface
  structure, and providing pre-specialized surjectivity, unitary-lift, and connected-component
  corollaries on `IdeleClassGroup (𝓞 K) K`.
* **Concrete non-vacuity witnesses**: `ℝ≥0ˣ` (`IsRealModulated`), `Subgroup.zpowers (2 : ℝ≥0ˣ)`
  (`IsDiscreteModulated`), `IdeleClassGroup (𝓞 ℚ) ℚ` (`IsRealModulated`), and
  `ℝ≥0ˣ × (ℝ → Circle)` (`IsRealModulated` with uncountably many connected components).

## Main declarations

* `IdelicZeta.abscissa_toQuasiCharacter_mul_normChar`
* `IdelicZeta.strip`, `IdelicZeta.rightHalfPlane`, `IdelicZeta.componentStrip`,
  `IdelicZeta.isPathConnected_componentStrip`, `IdelicZeta.isConnected_componentStrip`,
  `IdelicZeta.isCompact_componentStrip_of_isDiscreteModulated`
* `IdelicZeta.contragredient`, `IdelicZeta.contragredientHomeomorph`,
  `IdelicZeta.contragredientDiffeomorph`, `IdelicZeta.abscissa_contragredient`,
  `IdelicZeta.image_contragredient_strip`, `IdelicZeta.image_contragredient_component`,
  `IdelicZeta.image_contragredient_componentStrip`
* `IdelicZeta.ideleClassNormHom`, `IdelicZeta.isModuleHom_ideleClassNorm`,
  `IdelicZeta.isRealModulated_ideleClassNorm`, `IdelicZeta.abscissa_ideleClassNorm_eq_shift`,
  `IdelicZeta.isManifold_heckeCharacter`,
  `IdelicZeta.restrictToKernelDual_ideleClassNorm_surjective`,
  `IdelicZeta.exists_unitary_heckeCharacter_restrictToKernelDual_eq`,
  `IdelicZeta.connectedComponentsHeckeCharacterEquiv`
* `IdelicZeta.isRealModulated_id_nnrealUnits`, `IdelicZeta.isDiscreteModulated_zpowers_two`,
  `IdelicZeta.isRealModulated_ideleClassNorm_rat`,
  `IdelicZeta.uncountable_connectedComponents_prod_realFunCircle`

## Source correspondence

* Companion blueprint: `def:idelic-zeta-strips`, `thm:idelic-zeta-strips`,
  `def:idelic-zeta-contragredient`, `thm:idelic-zeta-contragredient`, and
  `thm:idelic-zeta-idele-examples`.
* Literature: J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Academic Press
  (1967), Ch. XV, §4.4; D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*,
  Springer (1999), Ch. 7, §7.3.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold NNReal

namespace IdelicZeta

section AbscissaTwists

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Twisting a unitary character `χ : PontryaginDual G` by `normChar m s` has abscissa `s.re`. -/
theorem abscissa_toQuasiCharacter_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (χ : PontryaginDual G) (s : ℂ) :
    abscissa hm (χ.toQuasiCharacter * normChar m s) = s.re := by
  rw [abscissa_mul, abscissa_toQuasiCharacter, zero_add, abscissa_normChar]

end AbscissaTwists

section VerticalStrips

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The relative vertical strip `Ω(G)_I = {c ∈ Ω(G) | abscissa hm c ∈ I}` associated to a
module homomorphism `m` and a set `I : Set ℝ`. -/
def strip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I : Set ℝ) : Set (QuasiCharacter G) :=
  {c : QuasiCharacter G | abscissa hm c ∈ I}

/-- Definitional characterization of `IdelicZeta.strip`. -/
theorem strip_def {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I : Set ℝ) :
    strip hm I = {c : QuasiCharacter G | abscissa hm c ∈ I} := by
  unfold strip
  rfl

/-- Membership in `IdelicZeta.strip`. -/
@[simp, grind =]
theorem mem_strip_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I : Set ℝ) (c : QuasiCharacter G) :
    c ∈ strip hm I ↔ abscissa hm c ∈ I := by
  rw [strip_def]
  rfl

/-- `IdelicZeta.strip hm I` is the preimage of `I` under `abscissa hm`. -/
theorem strip_eq_preimage {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I : Set ℝ) :
    strip hm I = abscissa hm ⁻¹' I := by
  ext c
  simp

/-- Monotonicity of `IdelicZeta.strip` in `I`. -/
theorem strip_mono {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) {I J : Set ℝ} (hIJ : I ⊆ J) :
    strip hm I ⊆ strip hm J :=
  fun _ hc ↦ hIJ hc

/-- Intersection compatibility for `IdelicZeta.strip`. -/
theorem strip_inter {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I J : Set ℝ) :
    strip hm (I ∩ J) = strip hm I ∩ strip hm J := by
  ext c
  simp

/-- Union compatibility for `IdelicZeta.strip`. -/
theorem strip_union {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I J : Set ℝ) :
    strip hm (I ∪ J) = strip hm I ∪ strip hm J := by
  ext c
  simp

/-- If `I : Set ℝ` is open, then `IdelicZeta.strip hm I` is open in `QuasiCharacter G`. -/
theorem isOpen_strip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (strip hm I) := by
  rw [strip_eq_preimage]
  exact hI.preimage (continuous_abscissa hm)

/-- If `I : Set ℝ` is closed, then `IdelicZeta.strip hm I` is closed in `QuasiCharacter G`. -/
theorem isClosed_strip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) {I : Set ℝ} (hI : IsClosed I) :
    IsClosed (strip hm I) := by
  rw [strip_eq_preimage]
  exact hI.preimage (continuous_abscissa hm)

/-- `IdelicZeta.strip hm I` is nonempty if and only if `I` is nonempty. -/
theorem strip_nonempty_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) {I : Set ℝ} :
    (strip hm I).Nonempty ↔ I.Nonempty := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨abscissa hm c, hc⟩, fun ⟨σ, hσ⟩ ↦ ⟨normChar m σ, ?_⟩⟩
  simp [hσ]

/-- The open right half-plane `Ω(G)_{>a} = {c ∈ Ω(G) | a < abscissa hm c}`. -/
def rightHalfPlane {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (a : ℝ) : Set (QuasiCharacter G) :=
  strip hm (Set.Ioi a)

/-- Definitional characterization of `IdelicZeta.rightHalfPlane`. -/
theorem rightHalfPlane_def {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (a : ℝ) :
    rightHalfPlane hm a = strip hm (Set.Ioi a) := by
  unfold rightHalfPlane
  rfl

/-- Membership in `IdelicZeta.rightHalfPlane`. -/
@[simp, grind =]
theorem mem_rightHalfPlane_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (a : ℝ)
    (c : QuasiCharacter G) : c ∈ rightHalfPlane hm a ↔ a < abscissa hm c := by
  rw [rightHalfPlane_def, mem_strip_iff, Set.mem_Ioi]

/-- `IdelicZeta.rightHalfPlane hm a` is open in `QuasiCharacter G`. -/
theorem isOpen_rightHalfPlane {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (a : ℝ) :
    IsOpen (rightHalfPlane hm a) := by
  rw [rightHalfPlane_def]
  exact isOpen_strip hm isOpen_Ioi

/-- `IdelicZeta.rightHalfPlane hm a` is nonempty for every `a : ℝ`. -/
theorem rightHalfPlane_nonempty {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (a : ℝ) :
    (rightHalfPlane hm a).Nonempty := by
  rw [rightHalfPlane_def]
  exact (strip_nonempty_iff hm).mpr Set.nonempty_Ioi

/-- The component-relative vertical strip `Ω(G)(ω)_I = Ω(G)_I ∩ Ω(G)(ω)`. -/
def componentStrip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) (I : Set ℝ) : Set (QuasiCharacter G) :=
  strip hm I ∩ component hm ω

/-- Definitional characterization of `IdelicZeta.componentStrip`. -/
theorem componentStrip_def {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) (I : Set ℝ) :
    componentStrip hm ω I = strip hm I ∩ component hm ω := by
  unfold componentStrip
  rfl

/-- Membership in `IdelicZeta.componentStrip`. -/
@[simp, grind =]
theorem mem_componentStrip_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) (I : Set ℝ) (c : QuasiCharacter G) :
    c ∈ componentStrip hm ω I ↔ abscissa hm c ∈ I ∧ restrictToKernelDual hm c = ω := by
  rw [componentStrip_def, Set.mem_inter_iff, mem_strip_iff, mem_component_iff]

/-- If `I : Set ℝ` is open, then `IdelicZeta.componentStrip hm ω I` is open. -/
theorem isOpen_componentStrip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (componentStrip hm ω I) := by
  rw [componentStrip_def]
  exact (isOpen_strip hm hI).inter (isOpen_component hm ω)

/-- If `I : Set ℝ` is closed, then `IdelicZeta.componentStrip hm ω I` is closed. -/
theorem isClosed_componentStrip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) {I : Set ℝ} (hI : IsClosed I) :
    IsClosed (componentStrip hm ω I) := by
  rw [componentStrip_def]
  exact (isClosed_strip hm hI).inter (isClosed_component hm ω)

end Group

section LCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- For a locally compact abelian modulated group `(G, m)`, `IdelicZeta.componentStrip hm ω I` is
nonempty if and only if `I` is nonempty. -/
theorem componentStrip_nonempty_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) {I : Set ℝ} :
    (componentStrip hm ω I).Nonempty ↔ I.Nonempty := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨abscissa hm c, (mem_componentStrip_iff hm ω I c).mp hc |>.1⟩,
    fun ⟨σ, hσ⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := component_nonempty hm ω
  refine ⟨unitaryPart hm c * normChar m σ, ?_⟩
  rw [mem_componentStrip_iff]
  refine ⟨?_, ?_⟩
  · rw [abscissa_mul, abscissa_unitaryPart, zero_add, abscissa_normChar, Complex.ofReal_re]
    exact hσ
  · rw [unitaryPart_def, map_mul, map_mul, restrictToKernelDual_normChar,
      restrictToKernelDual_normChar, mul_one, mul_one]
    exact (mem_component_iff hm ω c).mp hc

/-- If `I : Set ℝ` is convex and nonempty, then `IdelicZeta.componentStrip hm ω I` is
path-connected. -/
theorem isPathConnected_componentStrip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) {I : Set ℝ} (hI : Convex ℝ I) (hIne : I.Nonempty) :
    IsPathConnected (componentStrip hm ω I) := by
  obtain ⟨c, hc⟩ := component_nonempty hm ω
  let u₀ : QuasiCharacter G := unitaryPart hm c
  have hu₀_comp : u₀ ∈ component hm ω := by
    dsimp only [u₀]
    rw [mem_component_iff, unitaryPart_def, map_mul, restrictToKernelDual_normChar, mul_one]
    exact (mem_component_iff hm ω c).mp hc
  have hu₀_abs : abscissa hm u₀ = 0 := abscissa_unitaryPart hm c
  let S : Set ℂ := {s : ℂ | s.re ∈ I}
  have hS_conv : Convex ℝ S := hI.linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)
  have hS_ne : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hIne
    exact ⟨σ, by simp [S, hσ]⟩
  have hS_pc : IsPathConnected S := hS_conv.isPathConnected hS_ne
  let f : ℂ → QuasiCharacter G := fun s ↦ u₀ * normChar m s
  have hf_cont : Continuous f := by
    refine continuous_const.mul ?_
    have hfun : normChar m = fun s : ℂ ↦ normCharHom m (Multiplicative.ofAdd s) := by
      funext s
      rw [normCharHom_apply, toAdd_ofAdd]
    rw [hfun]
    exact (normCharHom m).continuous.comp continuous_ofAdd
  have him : componentStrip hm ω I = f '' S := by
    ext c'
    rw [mem_componentStrip_iff]
    constructor
    · rintro ⟨hc'_I, hc'_ω⟩
      have hfib : c' ∈ componentOf m u₀ := by
        rw [← component_eq_componentOf hm hu₀_comp, mem_component_iff]
        exact hc'_ω
      obtain ⟨s, rfl⟩ := (mem_componentOf_iff_exists_normChar hm).mp hfib
      refine ⟨s, ?_, rfl⟩
      rw [abscissa_mul, hu₀_abs, zero_add, abscissa_normChar] at hc'_I
      exact hc'_I
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [abscissa_mul, hu₀_abs, zero_add, abscissa_normChar]
        exact hs
      · rw [map_mul, restrictToKernelDual_normChar, mul_one]
        exact (mem_component_iff hm ω u₀).mp hu₀_comp
  rw [him]
  exact hS_pc.image hf_cont

/-- If `I : Set ℝ` is convex and nonempty, then `IdelicZeta.componentStrip hm ω I` is connected. -/
theorem isConnected_componentStrip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) {I : Set ℝ} (hI : Convex ℝ I) (hIne : I.Nonempty) :
    IsConnected (componentStrip hm ω I) :=
  (isPathConnected_componentStrip hm ω hI hIne).isConnected

/-- In the discretely modulated case, every closed bounded vertical strip
`componentStrip hd.isModuleHom ω (Set.Icc a b)` is compact. -/
theorem isCompact_componentStrip_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) (ω : PontryaginDual (moduleKernel m)) (a b : ℝ) :
    IsCompact (componentStrip hd.isModuleHom ω (Set.Icc a b)) := by
  have hm := hd.isModuleHom
  obtain ⟨c, hc⟩ := component_nonempty hm ω
  let u₀ : QuasiCharacter G := unitaryPart hm c
  have hu₀_comp : u₀ ∈ component hm ω := by
    dsimp only [u₀]
    rw [mem_component_iff, unitaryPart_def, map_mul, restrictToKernelDual_normChar, mul_one]
    exact (mem_component_iff hm ω c).mp hc
  have hu₀_norm (g : G) : ‖(u₀ g : ℂ)‖ = 1 := norm_unitaryPart hm c g
  have hmem : discreteBase hd ∈ (m : G →* ℝ≥0ˣ).range := by
    rw [range_eq_zpowers_discreteBase hd]
    exact Subgroup.mem_zpowers _
  obtain ⟨g₀, hg₀⟩ := hmem
  change m g₀ = discreteBase hd at hg₀
  have hγ_gt : (1 : ℝ) < ((discreteBase hd : ℝ≥0) : ℝ) := one_lt_coe_discreteBase hd
  have hγ_pos : (0 : ℝ) < ((discreteBase hd : ℝ≥0) : ℝ) := zero_lt_one.trans hγ_gt
  have hℓ_pos : 0 < Real.log ((discreteBase hd : ℝ≥0) : ℝ) := log_coe_discreteBase_pos hd
  have hm_g₀ : 1 < m g₀ := by
    rw [hg₀]
    exact one_lt_discreteBase hd
  let γ : ℝ := ((discreteBase hd : ℝ≥0) : ℝ)
  let S : Set ℂ := {z : ℂ | γ ^ a ≤ ‖z‖ ∧ ‖z‖ ≤ γ ^ b}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.2
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hz_ne : ∀ {z : ℂ}, z ∈ S → z ≠ 0 := fun hz ↦
    norm_pos_iff.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hγ_pos a) hz.1)
  let mkU : S → ℂˣ := fun z ↦ Units.mk0 z.1 (hz_ne z.2)
  have hmkU_cont : Continuous mkU :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val,
      continuous_subtype_val.inv₀ fun z ↦ hz_ne z.2⟩
  let e := componentHomeomorphUnitsOfIsDiscreteModulated hd hg₀ u₀
  let φ : S → QuasiCharacter G := fun z ↦ (e (mkU z) : QuasiCharacter G)
  have hφ_cont : Continuous φ := continuous_subtype_val.comp (e.continuous.comp hmkU_cont)
  have hφ_norm (w : ℂˣ) : ‖((e w : QuasiCharacter G) g₀ : ℂ)‖ = ‖(w : ℂ)‖ := by
    have hsymm : e.symm (e w) = w := e.symm_apply_apply w
    rw [componentHomeomorphUnitsOfIsDiscreteModulated_symm_apply] at hsymm
    have hval : ((e w : QuasiCharacter G) g₀) = u₀ g₀ * w := by
      calc ((e w : QuasiCharacter G) g₀)
          = u₀ g₀ * ((u₀ g₀)⁻¹ * ((e w : QuasiCharacter G) g₀)) := (mul_inv_cancel_left _ _).symm
        _ = u₀ g₀ * w := by rw [hsymm]
    rw [hval, Units.val_mul, norm_mul, hu₀_norm, one_mul]
  have him : componentStrip hm ω (Set.Icc a b) = Set.range φ := by
    ext c'
    rw [mem_componentStrip_iff, Set.mem_range]
    constructor
    · rintro ⟨hc'_I, hc'_ω⟩
      have hfib : c' ∈ componentOf m u₀ := by
        rw [← component_eq_componentOf hm hu₀_comp, mem_component_iff]
        exact hc'_ω
      let w : ℂˣ := e.symm ⟨c', hfib⟩
      have hcw : (e w : QuasiCharacter G) = c' :=
        congrArg Subtype.val (e.apply_symm_apply ⟨c', hfib⟩)
      have hnorm_w : ‖(w : ℂ)‖ = γ ^ abscissa hm c' := by
        rw [← hφ_norm w, hcw, norm_apply_eq_rpow_abscissa hm c' g₀, hg₀]
      have hwS : (w : ℂ) ∈ S := by
        rw [Set.mem_ofPred_eq, hnorm_w]
        exact ⟨Real.rpow_le_rpow_of_exponent_le hγ_gt.le hc'_I.1,
          Real.rpow_le_rpow_of_exponent_le hγ_gt.le hc'_I.2⟩
      refine ⟨⟨(w : ℂ), hwS⟩, ?_⟩
      change (e (mkU ⟨(w : ℂ), hwS⟩) : QuasiCharacter G) = c'
      have hmk : mkU ⟨(w : ℂ), hwS⟩ = w := Units.ext rfl
      rw [hmk, hcw]
    · rintro ⟨z, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [abscissa_eq_div_log_of_one_lt hm (φ z) hm_g₀, hg₀]
        change Real.log ‖((e (mkU z) : QuasiCharacter G) g₀ : ℂ)‖ / Real.log γ ∈ Set.Icc a b
        rw [hφ_norm (mkU z)]
        have hz_pos : 0 < ‖z.1‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hγ_pos a) z.2.1
        change Real.log ‖z.1‖ / Real.log γ ∈ Set.Icc a b
        rw [Set.mem_Icc, le_div_iff₀ hℓ_pos, div_le_iff₀ hℓ_pos]
        have ha_log : a * Real.log γ ≤ Real.log ‖z.1‖ := by
          dsimp only [γ]
          rw [← Real.exp_le_exp, mul_comm, ← Real.rpow_def_of_pos hγ_pos, Real.exp_log hz_pos]
          exact z.2.1
        have hb_log : Real.log ‖z.1‖ ≤ b * Real.log γ := by
          dsimp only [γ]
          rw [← Real.exp_le_exp, mul_comm, ← Real.rpow_def_of_pos hγ_pos, Real.exp_log hz_pos]
          exact z.2.2
        exact ⟨ha_log, hb_log⟩
      · have hfib : φ z ∈ componentOf m u₀ := (e (mkU z)).2
        rw [← component_eq_componentOf hm hu₀_comp, mem_component_iff] at hfib
        exact hfib
  rw [him]
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact isCompact_range hφ_cont

end LCA

end VerticalStrips

section Contragredient

open scoped ContDiff

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The contragredient quasi-character involution `c ↦ |·|_G * c⁻¹`. -/
def contragredient (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) : QuasiCharacter G :=
  normChar m 1 * c⁻¹

/-- Definitional characterization of `IdelicZeta.contragredient`. -/
theorem contragredient_def (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    contragredient m c = normChar m 1 * c⁻¹ := by
  unfold contragredient
  rfl

/-- Pointwise evaluation of `IdelicZeta.contragredient`. -/
@[simp, grind =]
theorem contragredient_apply (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) (g : G) :
    contragredient m c g = normChar m 1 g * (c g)⁻¹ := by
  rw [contragredient_def]
  rfl

/-- Complex value of `IdelicZeta.contragredient m c` at `g : G`. -/
theorem coe_contragredient_apply (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) (g : G) :
    (contragredient m c g : ℂ) = (((m g : ℝ≥0) : ℝ) : ℂ) * (c g : ℂ)⁻¹ := by
  rw [contragredient_apply, Units.val_mul, coe_normChar_one_apply, Units.val_inv_eq_inv_val]

/-- The contragredient map evaluates to `normChar m 1` at the trivial quasi-character `1`. -/
@[simp]
theorem contragredient_one (m : G →ₜ* ℝ≥0ˣ) : contragredient m 1 = normChar m 1 := by
  rw [contragredient_def, inv_one, mul_one]

/-- `IdelicZeta.contragredient m` is involutive. -/
@[simp]
theorem contragredient_contragredient (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    contragredient m (contragredient m c) = c := by
  rw [contragredient_def, contragredient_def, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel,
    one_mul]

/-- `IdelicZeta.contragredient m` as a `Function.Involutive` statement. -/
theorem contragredient_involutive (m : G →ₜ* ℝ≥0ˣ) :
    Function.Involutive (contragredient m) :=
  contragredient_contragredient m

/-- Interaction of `IdelicZeta.contragredient` with norm-character twists. -/
theorem contragredient_mul_normChar (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) (s : ℂ) :
    contragredient m (c * normChar m s) = contragredient m c * normChar m (-s) := by
  rw [contragredient_def, contragredient_def, mul_inv, mul_comm c⁻¹ _, ← mul_assoc,
    mul_right_comm, normChar_neg]

/-- Continuity of `IdelicZeta.contragredient m`. -/
theorem continuous_contragredient (m : G →ₜ* ℝ≥0ˣ) : Continuous (contragredient m) :=
  continuous_const.mul continuous_inv

/-- The contragredient involution `c ↦ |·|_G * c⁻¹` packaged as an involutive homeomorphism
`QuasiCharacter G ≃ₜ QuasiCharacter G`. -/
def contragredientHomeomorph (m : G →ₜ* ℝ≥0ˣ) : QuasiCharacter G ≃ₜ QuasiCharacter G where
  toFun := contragredient m
  invFun := contragredient m
  left_inv := contragredient_contragredient m
  right_inv := contragredient_contragredient m
  continuous_toFun := continuous_contragredient m
  continuous_invFun := continuous_contragredient m

/-- Forward evaluation of `IdelicZeta.contragredientHomeomorph`. -/
@[simp]
theorem contragredientHomeomorph_apply (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    contragredientHomeomorph m c = contragredient m c := by
  unfold contragredientHomeomorph
  rfl

/-- `IdelicZeta.contragredientHomeomorph m` is its own inverse. -/
@[simp]
theorem contragredientHomeomorph_symm (m : G →ₜ* ℝ≥0ˣ) :
    (contragredientHomeomorph m).symm = contragredientHomeomorph m := by
  ext c
  rfl

/-- The contragredient involution `c ↦ |·|_G * c⁻¹` is `C^ω` holomorphic on the Riemann surface
`QuasiCharacter G`. -/
theorem contMDiff_contragredient {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (contragredient m) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (contragredient m)
  intro c₀
  set c₁ := contragredient m c₀
  refine contMDiffAt_iff.mpr ⟨(continuous_contragredient m).continuousAt, ?_⟩
  have h0 : (-0 : ℂ) ∈ (chartAt ℂ c₁).target := by
    rw [neg_zero, chartAt_quasiCharacter]
    exact zero_mem_quasiCharacterChart_target hm c₁
  have hnhds : (fun s : ℂ ↦ -s) ⁻¹' (chartAt ℂ c₁).target ∈ nhds (0 : ℂ) :=
    continuous_neg.continuousAt.preimage_mem_nhds ((chartAt ℂ c₁).open_target.mem_nhds h0)
  have hpt : extChartAt 𝓘(ℂ) c₀ c₀ = 0 := by
    rw [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
      chartAt_quasiCharacter]
    exact quasiCharacterChart_self hm c₀
  have heq : (extChartAt 𝓘(ℂ) c₁ ∘ contragredient m ∘ (extChartAt 𝓘(ℂ) c₀).symm) =ᶠ[nhds (0 : ℂ)]
      (fun s : ℂ ↦ -s) := by
    filter_upwards [hnhds] with s hs
    have hsymm0 : (extChartAt 𝓘(ℂ) c₀).symm s = c₀ * normChar m s := by
      rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq,
        chartAt_quasiCharacter]
      exact quasiCharacterChart_symm_apply hm c₀ s
    have hmul : contragredient m (c₀ * normChar m s) = (chartAt ℂ c₁).symm (-s) := by
      rw [contragredient_mul_normChar, chartAt_quasiCharacter]
      exact (quasiCharacterChart_symm_apply hm c₁ (-s)).symm
    rw [Function.comp_apply, Function.comp_apply, hsymm0, hmul, extChartAt_coe,
      Function.comp_apply, modelWithCornersSelf_coe, id_eq]
    exact (chartAt ℂ c₁).right_inv hs
  have heq' : (extChartAt 𝓘(ℂ) c₁ ∘ contragredient m ∘ (extChartAt 𝓘(ℂ) c₀).symm)
      =ᶠ[nhdsWithin (extChartAt 𝓘(ℂ) c₀ c₀) (Set.range 𝓘(ℂ))] (fun s : ℂ ↦ -s) := by
    rw [hpt]
    exact heq.filter_mono nhdsWithin_le_nhds
  refine contDiffAt_id.neg.contDiffWithinAt.congr_of_eventuallyEq heq' ?_
  rw [hpt, Function.comp_apply, Function.comp_apply, extChartAt_coe_symm, Function.comp_apply,
    modelWithCornersSelf_coe_symm, id_eq, chartAt_quasiCharacter, quasiCharacterChart_symm_apply,
    normChar_zero, mul_one, extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
    chartAt_quasiCharacter, neg_zero]
  exact quasiCharacterChart_self hm c₁

/-- The contragredient involution `c ↦ |·|_G * c⁻¹` is complex manifold differentiable on
`QuasiCharacter G`. -/
theorem mdifferentiable_contragredient {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (contragredient m) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (contragredient m) := contMDiff_contragredient hm
  exact h.mdifferentiable (by simp)

/-- The contragredient involution `c ↦ |·|_G * c⁻¹` packaged as a `C^ω` complex analytic
automorphism `QuasiCharacter G ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ QuasiCharacter G`. -/
def contragredientDiffeomorph {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (QuasiCharacter G) (QuasiCharacter G) ω :=
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  { toEquiv := (contragredientHomeomorph m).toEquiv
    contMDiff_toFun := contMDiff_contragredient hm
    contMDiff_invFun := contMDiff_contragredient hm }

/-- Forward evaluation of `IdelicZeta.contragredientDiffeomorph`. -/
@[simp]
theorem coe_contragredientDiffeomorph_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    contragredientDiffeomorph hm c = contragredient m c := by
  unfold contragredientDiffeomorph
  rfl

/-- Inverse evaluation of `IdelicZeta.contragredientDiffeomorph`. -/
@[simp]
theorem coe_contragredientDiffeomorph_symm_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    (contragredientDiffeomorph hm).symm c = contragredient m c := by
  unfold contragredientDiffeomorph
  rfl

/-- The contragredient involution transforms abscissa `σ` to `1 - σ`. -/
@[simp]
theorem abscissa_contragredient {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    abscissa hm (contragredient m c) = 1 - abscissa hm c := by
  rw [contragredient_def, abscissa_mul, abscissa_normChar, Complex.one_re, abscissa_inv,
    ← sub_eq_add_neg]

/-- Membership of `contragredient m c` in `IdelicZeta.strip hm I`. -/
theorem mem_strip_contragredient_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I : Set ℝ)
    (c : QuasiCharacter G) : contragredient m c ∈ strip hm I ↔ 1 - abscissa hm c ∈ I := by
  simp

/-- `IdelicZeta.contragredient m` maps `strip hm I` onto `strip hm ((fun x ↦ 1 - x) '' I)`. -/
theorem image_contragredient_strip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (I : Set ℝ) :
    contragredient m '' strip hm I = strip hm ((fun x : ℝ ↦ 1 - x) '' I) := by
  ext c
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact ⟨abscissa hm c', hc', (abscissa_contragredient hm c').symm⟩
  · rintro ⟨σ, hσ, hcs⟩
    refine ⟨contragredient m c, ?_, contragredient_contragredient m c⟩
    rw [mem_strip_iff, abscissa_contragredient, ← hcs, sub_sub_cancel]
    exact hσ

/-- `IdelicZeta.contragredient m` maps `strip hm (Set.Icc a b)` onto
`strip hm (Set.Icc (1 - b) (1 - a))`. -/
theorem image_contragredient_strip_Icc {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (a b : ℝ) :
    contragredient m '' strip hm (Set.Icc a b) = strip hm (Set.Icc (1 - b) (1 - a)) := by
  rw [image_contragredient_strip]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    exact ⟨sub_le_sub_left hyb 1, sub_le_sub_left hay 1⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨1 - x, ⟨by linarith, by linarith⟩, sub_sub_cancel 1 x⟩

/-- The critical strip `strip hm (Set.Icc 0 1)` is invariant under `IdelicZeta.contragredient m`.
-/
theorem image_contragredient_strip_Icc_zero_one {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    contragredient m '' strip hm (Set.Icc 0 1) = strip hm (Set.Icc 0 1) := by
  simpa using image_contragredient_strip_Icc hm 0 1

/-- Restricting `contragredient m c` to `moduleKernel m` inverts `restrictToKernel m c`. -/
@[simp]
theorem restrictToKernel_contragredient (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    restrictToKernel m (contragredient m c) = (restrictToKernel m c)⁻¹ := by
  rw [contragredient_def, map_mul, map_inv, restrictToKernel_normChar, one_mul]

/-- Restricting `contragredient m c` to `PontryaginDual (moduleKernel m)` inverts
`restrictToKernelDual hm c`. -/
@[simp]
theorem restrictToKernelDual_contragredient {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    restrictToKernelDual hm (contragredient m c) = (restrictToKernelDual hm c)⁻¹ := by
  rw [contragredient_def, map_mul, map_inv, restrictToKernelDual_normChar, one_mul]

/-- `IdelicZeta.contragredient m` exchanges the fibers `component hm χ` and `component hm χ⁻¹`.
-/
theorem image_contragredient_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (χ : PontryaginDual (moduleKernel m)) :
    contragredient m '' component hm χ = component hm χ⁻¹ := by
  ext c
  constructor
  · rintro ⟨c', hc', rfl⟩
    rw [mem_component_iff, restrictToKernelDual_contragredient]
    rw [mem_component_iff] at hc'
    rw [hc']
  · intro hc
    refine ⟨contragredient m c, ?_, contragredient_contragredient m c⟩
    rw [mem_component_iff, restrictToKernelDual_contragredient]
    rw [mem_component_iff] at hc
    rw [hc, inv_inv]

/-- `IdelicZeta.contragredient m` maps `componentStrip hm χ I` onto
`componentStrip hm χ⁻¹ ((fun x ↦ 1 - x) '' I)`. -/
theorem image_contragredient_componentStrip {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (χ : PontryaginDual (moduleKernel m)) (I : Set ℝ) :
    contragredient m '' componentStrip hm χ I =
      componentStrip hm χ⁻¹ ((fun x : ℝ ↦ 1 - x) '' I) := by
  rw [componentStrip_def, Set.image_inter (contragredient_involutive m).injective,
    image_contragredient_strip, image_contragredient_component, componentStrip_def]

/-- `IdelicZeta.contragredient m` exchanges the critical component strips
`componentStrip hm χ (Set.Icc 0 1)` and `componentStrip hm χ⁻¹ (Set.Icc 0 1)`. -/
theorem image_contragredient_componentStrip_Icc_zero_one {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (χ : PontryaginDual (moduleKernel m)) :
    contragredient m '' componentStrip hm χ (Set.Icc 0 1) =
      componentStrip hm χ⁻¹ (Set.Icc 0 1) := by
  rw [componentStrip_def, Set.image_inter (contragredient_involutive m).injective,
    image_contragredient_strip_Icc_zero_one, image_contragredient_component, componentStrip_def]

end Group

end Contragredient

section IdeleClassBridge

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped ContDiff

/-- The continuous idele class norm `ideleClassNorm : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ`
packaged as a `ContinuousMonoidHom`. -/
def ideleClassNormHom (K : Type*) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ where
  toMonoidHom := ideleClassNorm
  continuous_toFun := continuous_ideleClassNorm

/-- Definitional characterization of `IdelicZeta.ideleClassNormHom`. -/
theorem ideleClassNormHom_def (K : Type*) [Field K] [NumberField K] :
    (ideleClassNormHom K : IdeleClassGroup (𝓞 K) K →* ℝ≥0ˣ) = ideleClassNorm := by
  unfold ideleClassNormHom
  rfl

/-- Evaluation of `IdelicZeta.ideleClassNormHom`. -/
@[simp, grind =]
theorem ideleClassNormHom_apply (K : Type*) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormHom K c = ideleClassNorm c := by
  unfold ideleClassNormHom
  rfl

/-- For every number field `K`, `IdelicZeta.ideleClassNormHom K` is a module homomorphism on the
idele class group `IdeleClassGroup (𝓞 K) K`. -/
theorem isModuleHom_ideleClassNorm (K : Type*) [Field K] [NumberField K] :
    IsModuleHom (ideleClassNormHom K) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  let e : IdeleClassGroup (𝓞 K) K ≃ₜ* IdeleClassGroup.normOne K × ℝ≥0ˣ :=
    normOneProdEquiv w
  have _ : CompactSpace (IdeleClassGroup.normOne K) := IdeleClassGroup.compactSpace_normOne K
  have hprop_snd : IsProperMap (Prod.snd ∘ e.toHomeomorph) :=
    isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap
  have heq : (Prod.snd ∘ e.toHomeomorph) = (ideleClassNormHom K : IdeleClassGroup (𝓞 K) K → ℝ≥0ˣ) :=
    funext fun c ↦ normOneProdEquiv_snd w c
  have hprop : IsProperMap (ideleClassNormHom K) := heq ▸ hprop_snd
  have hne : ideleClassNormHom K ≠ 1 := by
    intro h
    obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := K) (Units.mk0 2 two_ne_zero)
    have hc' := DFunLike.congr_fun h c
    rw [ideleClassNormHom_apply, hc, ContinuousMonoidHom.coe_one, Pi.one_apply] at hc'
    have h2 : (2 : ℝ≥0) = 1 := congrArg (fun u : ℝ≥0ˣ ↦ (u : ℝ≥0)) hc'
    norm_num at h2
  exact (isModuleHom_def (ideleClassNormHom K)).mpr ⟨hprop, hne⟩

/-- For every number field `K`, the idele class group `(IdeleClassGroup (𝓞 K) K, ideleClassNorm)`
is `ℝ>0`-modulated. -/
theorem isRealModulated_ideleClassNorm (K : Type*) [Field K] [NumberField K] :
    IsRealModulated (ideleClassNormHom K) :=
  (isRealModulated_iff (ideleClassNormHom K)).mpr
    ⟨isModuleHom_ideleClassNorm K, ideleClassNorm_surjective⟩

/-- The module kernel of `ideleClassNormHom K` is the norm-one idele class group `normOne K`. -/
theorem moduleKernel_ideleClassNorm (K : Type*) [Field K] [NumberField K] :
    moduleKernel (ideleClassNormHom K) = IdeleClassGroup.normOne K := by
  ext c
  rw [mem_moduleKernel_iff, ideleClassNormHom_apply, IdeleClassGroup.mem_normOne_iff]

/-- Under `ideleClassNormHom K`, `normChar` agrees with `HeckeCharacter.normPow K`. -/
theorem normChar_ideleClassNorm_eq_normPow (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    normChar (ideleClassNormHom K) s = HeckeCharacter.normPow K s := by
  refine ContinuousMonoidHom.ext fun c ↦ Units.ext ?_
  rw [coe_normChar_apply, ideleClassNormHom_apply, HeckeCharacter.normPow_apply]

/-- For every Hecke character `χ : HeckeCharacter K`, the modulated abscissa agrees with
`χ.shift`. -/
theorem abscissa_ideleClassNorm_eq_shift {K : Type*} [Field K] [NumberField K]
    (χ : HeckeCharacter K) :
    abscissa (isModuleHom_ideleClassNorm K) χ = χ.shift :=
  abscissa_eq_of_norm_apply_eq_rpow (isModuleHom_ideleClassNorm K) fun c ↦
    HeckeCharacter.norm_apply_eq_rpow_shift χ c

/-- For every Hecke character `χ : HeckeCharacter K`, the modulated unitary part agrees with
`χ.unitaryPart`. -/
theorem unitaryPart_ideleClassNorm_eq {K : Type*} [Field K] [NumberField K]
    (χ : HeckeCharacter K) :
    unitaryPart (isModuleHom_ideleClassNorm K) χ = χ.unitaryPart := by
  rw [unitaryPart_def, HeckeCharacter.unitaryPart_def, abscissa_ideleClassNorm_eq_shift,
    normChar_ideleClassNorm_eq_normPow]

/-- For every number field `K`, the space `HeckeCharacter K` of continuous Hecke characters is a
`C^ω` Riemann surface under `quasiCharacterChartedSpace (isModuleHom_ideleClassNorm K)`. -/
theorem isManifold_heckeCharacter (K : Type*) [Field K] [NumberField K] :
    let _ : ChartedSpace ℂ (HeckeCharacter K) :=
      quasiCharacterChartedSpace (isModuleHom_ideleClassNorm K)
    IsManifold 𝓘(ℂ) ω (HeckeCharacter K) :=
  isManifold_quasiCharacter (isModuleHom_ideleClassNorm K)

/-- For every number field `K`, restricting Hecke characters to the norm-one idele class group is
surjective onto `PontryaginDual (moduleKernel (ideleClassNormHom K))`. -/
theorem restrictToKernelDual_ideleClassNorm_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (restrictToKernelDual (isModuleHom_ideleClassNorm K)) :=
  @restrictToKernelDual_surjective (IdeleClassGroup (𝓞 K) K)
    inferInstance inferInstance inferInstance inferInstance (ideleClassNormHom K)
    (isModuleHom_ideleClassNorm K)

/-- Every continuous unitary character on `moduleKernel (ideleClassNormHom K)` extends to a
unitary character in `PontryaginDual (IdeleClassGroup (𝓞 K) K)`. -/
theorem exists_unitary_heckeCharacter_restrictToKernelDual_eq
    {K : Type*} [Field K] [NumberField K]
    (χ : PontryaginDual (moduleKernel (ideleClassNormHom K))) :
    ∃ ψ : PontryaginDual (IdeleClassGroup (𝓞 K) K),
      restrictToKernelDual (isModuleHom_ideleClassNorm K) ψ.toQuasiCharacter = χ :=
  @exists_unitary_restrictToKernelDual_eq (IdeleClassGroup (𝓞 K) K)
    inferInstance inferInstance inferInstance inferInstance (ideleClassNormHom K)
    (isModuleHom_ideleClassNorm K) χ

/-- Homeomorphism between the connected components of `HeckeCharacter K` and the discrete
Pontryagin dual of the norm-one idele class group `moduleKernel (ideleClassNormHom K)`. -/
def connectedComponentsHeckeCharacterEquiv (K : Type*) [Field K] [NumberField K] :
    ConnectedComponents (HeckeCharacter K) ≃ₜ
      PontryaginDual (moduleKernel (ideleClassNormHom K)) :=
  @connectedComponentsEquivPontryaginDual (IdeleClassGroup (𝓞 K) K)
    inferInstance inferInstance inferInstance inferInstance (ideleClassNormHom K)
    (isModuleHom_ideleClassNorm K)

end IdeleClassBridge

section ConcreteWitnesses

/-- The identity homomorphism on `ℝ≥0ˣ` is `ℝ>0`-modulated. -/
theorem isRealModulated_id_nnrealUnits :
    IsRealModulated (ContinuousMonoidHom.id ℝ≥0ˣ) := by
  refine (isRealModulated_iff (ContinuousMonoidHom.id ℝ≥0ˣ)).mpr
    ⟨(isModuleHom_def (ContinuousMonoidHom.id ℝ≥0ˣ)).mpr ⟨isProperMap_id, ?_⟩,
      Function.surjective_id⟩
  intro h
  have h2 := DFunLike.congr_fun h (Units.mk0 (2 : ℝ≥0) two_ne_zero)
  have h2' : (2 : ℝ≥0) = 1 := congrArg (fun u : ℝ≥0ˣ ↦ (u : ℝ≥0)) h2
  norm_num at h2'

/-- The subtype inclusion `Subgroup.zpowers (Units.mk0 2 _) →ₜ* ℝ≥0ˣ` as a concrete discretely
modulated group homomorphism. -/
def discreteTwoHom :
    Subgroup.zpowers (Units.mk0 (2 : ℝ≥0) two_ne_zero) →ₜ* ℝ≥0ˣ :=
  TauCeti.ContinuousMonoidHom.subgroupSubtype
    (Subgroup.zpowers (Units.mk0 (2 : ℝ≥0) two_ne_zero))

/-- Definitional characterization of `IdelicZeta.discreteTwoHom`. -/
theorem discreteTwoHom_def :
    discreteTwoHom =
      TauCeti.ContinuousMonoidHom.subgroupSubtype
        (Subgroup.zpowers (Units.mk0 (2 : ℝ≥0) two_ne_zero)) := by
  unfold discreteTwoHom
  rfl

/-- `(Subgroup.zpowers 2, discreteTwoHom)` is a concrete discretely modulated group. -/
theorem isDiscreteModulated_zpowers_two : IsDiscreteModulated discreteTwoHom := by
  let γ : ℝ≥0ˣ := Units.mk0 (2 : ℝ≥0) two_ne_zero
  have hγ : 1 < γ := by
    change (1 : ℝ≥0) < 2
    norm_num
  have _ : DiscreteTopology (Subgroup.zpowers γ) := discreteTopology_zpowers hγ
  have hclosed : IsClosed (Subgroup.zpowers γ : Set ℝ≥0ˣ) :=
    Subgroup.isClosed_of_discreteTopology
  have hprop : IsProperMap discreteTwoHom := by
    have heq : (discreteTwoHom : Subgroup.zpowers γ → ℝ≥0ˣ) = Subtype.val := rfl
    rw [heq]
    exact hclosed.isProperMap_subtypeVal
  have hne : discreteTwoHom ≠ 1 := by
    intro h
    have hγ' := DFunLike.congr_fun h ⟨γ, Subgroup.mem_zpowers γ⟩
    have h2 : (2 : ℝ≥0) = 1 := congrArg (fun u : ℝ≥0ˣ ↦ (u : ℝ≥0)) hγ'
    norm_num at h2
  refine (isDiscreteModulated_iff discreteTwoHom).mpr ⟨(isModuleHom_def discreteTwoHom).mpr
    ⟨hprop, hne⟩, γ, hγ, ?_⟩
  ext x
  dsimp only [γ]
  simp [discreteTwoHom_def]

/-- The rational idele class group `(IdeleClassGroup (𝓞 ℚ) ℚ, ideleClassNormHom ℚ)` is a
concrete `ℝ>0`-modulated locally compact abelian group. -/
theorem isRealModulated_ideleClassNorm_rat :
    IsRealModulated (ideleClassNormHom ℚ) :=
  isRealModulated_ideleClassNorm ℚ

/-- The modulated locally compact abelian group `(ℝ≥0ˣ × (ℝ → Circle), fst)` is `ℝ>0`-modulated
and its Riemann surface of continuous quasi-characters has uncountably many connected components.
-/
theorem uncountable_connectedComponents_prod_realFunCircle :
    IsRealModulated (ContinuousMonoidHom.fst ℝ≥0ˣ (ℝ → Circle)) ∧
      Uncountable
        (ConnectedComponents (QuasiCharacter (ℝ≥0ˣ × (ℝ → Circle)))) := by
  let m : ℝ≥0ˣ × (ℝ → Circle) →ₜ* ℝ≥0ˣ := ContinuousMonoidHom.fst ℝ≥0ˣ (ℝ → Circle)
  have hprop : IsProperMap m := isProperMap_fst_of_compactSpace
  have hsurj : Function.Surjective m := fun t ↦ ⟨(t, 1), rfl⟩
  have hne : m ≠ 1 := by
    intro h
    have h2 := DFunLike.congr_fun h (Units.mk0 (2 : ℝ≥0) two_ne_zero, 1)
    have h2' : (2 : ℝ≥0) = 1 := congrArg (fun u : ℝ≥0ˣ ↦ (u : ℝ≥0)) h2
    norm_num at h2'
  have hr : IsRealModulated m :=
    (isRealModulated_iff m).mpr ⟨(isModuleHom_def m).mpr ⟨hprop, hne⟩, hsurj⟩
  refine ⟨hr, ?_⟩
  let e := connectedComponentsEquivPontryaginDual hr.isModuleHom
  let ψ : ℝ → PontryaginDual (moduleKernel m) := fun r ↦
    { toFun := fun k ↦ k.1.2 r
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_apply r).comp (continuous_snd.comp continuous_subtype_val) }
  have hψ_inj : Function.Injective ψ := by
    intro r₁ r₂ hr12
    by_contra hne_r
    classical
    let f : ℝ → Circle := Function.update 1 r₁ (-1)
    have hf_mem : ((1 : ℝ≥0ˣ), f) ∈ moduleKernel m :=
      (mem_moduleKernel_iff m ((1 : ℝ≥0ˣ), f)).mpr rfl
    have heval := DFunLike.congr_fun hr12 ⟨((1 : ℝ≥0ˣ), f), hf_mem⟩
    change f r₁ = f r₂ at heval
    simp only [f, Function.update_self, Function.update_of_ne (Ne.symm hne_r), Pi.one_apply]
      at heval
    have hneg1 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val heval
    norm_num at hneg1
  have _ : Uncountable (PontryaginDual (moduleKernel m)) := hψ_inj.uncountable
  exact e.symm.injective.uncountable

end ConcreteWitnesses

end IdelicZeta
