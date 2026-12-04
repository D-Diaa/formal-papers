module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_1.Abscissa
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

import PaperLib.NumberTheory.IdelicZeta.Sec3_1_1.CharacterLift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Riemann Surface Structure on the Space of Continuous Quasi-Characters

This module constructs the fiber decomposition, connected components, torsor structures, and
one-dimensional complex manifold (Riemann surface) structure on `IdelicZeta.QuasiCharacter G`
for any modulated topological group `(G, m)` (`IdelicZeta.IsModuleHom m`), together with local
coordinate characterizations of holomorphy and smoothness. All declarations are proved under
standard Lean axioms.

## Main declarations

* `IdelicZeta.restrictToKernel`, `IdelicZeta.restrictToKernelDual`,
  `IdelicZeta.restrictToKernel_surjective`, `IdelicZeta.restrictToKernelDual_surjective`:
  the continuous surjective restriction homomorphism `π : Ω(G) → Ω(G¹) ≃ widehat{G¹}` onto the
  discrete dual of the compact kernel `G¹ = moduleKernel m`.
* `IdelicZeta.kernelComponent`, `IdelicZeta.componentOf`, `IdelicZeta.component`,
  `IdelicZeta.mem_kernelComponent_iff_exists_normChar`,
  `IdelicZeta.mem_componentOf_iff_exists_normChar`: clopen fibers of `π` and their torsor
  parameterizations by `normChar m`.
* `IdelicZeta.kerEquivRealOfIsRealModulated`, `IdelicZeta.componentHomeomorphOfIsRealModulated`,
  `IdelicZeta.kerEquivUnitsOfIsDiscreteModulated`,
  `IdelicZeta.kerEquivQuotientOfIsDiscreteModulated`,
  `IdelicZeta.componentHomeomorphUnitsOfIsDiscreteModulated`,
  `IdelicZeta.componentHomeomorphQuotientOfIsDiscreteModulated`: topological group and homeomorphic
  identifications of `ker π` and every fiber in both modulation regimes.
* `IdelicZeta.isPathConnected_componentOf`, `IdelicZeta.isConnected_componentOf`,
  `IdelicZeta.connectedComponent_eq_componentOf`, `IdelicZeta.connectedComponent_eq_component`,
  `IdelicZeta.connectedComponentsEquivPontryaginDual`: identification of the connected components
  of `Ω(G)` with the fibers of `π` and the discrete space `widehat{G¹}`.
* `IdelicZeta.quasiCharacterChart`, `IdelicZeta.quasiCharacterChartedSpace`,
  `IdelicZeta.isManifold_quasiCharacter`, `IdelicZeta.contMDiff_mul_normChar`,
  `IdelicZeta.mdifferentiable_mul_normChar`, `IdelicZeta.contMDiffAt_quasiCharacter_iff`,
  `IdelicZeta.mdifferentiableAt_quasiCharacter_iff`: the `C^ω` complex manifold (Riemann surface)
  atlas on `QuasiCharacter G` and local-coordinate holomorphy criteria.

## Source correspondence

* Companion blueprint `RiemannSurface`: `def:idelic-zeta-riemann-surface-fibers`,
  `thm:idelic-zeta-riemann-surface-fibers`, `thm:idelic-zeta-riemann-surface-components`, and
  `thm:idelic-zeta-riemann-surface-atlas`.
* Literature: J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory* (1967), Ch. XV,
  §4.4; D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields* (1999), §7.3.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold NNReal

namespace IdelicZeta

section RestrictionAndFibers

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The continuous restriction homomorphism `Ω(G) →ₜ* Ω(G¹)` sending a quasi-character `c` to
its restriction `c|_{G¹}` along `moduleKernel m`. -/
def restrictToKernel (m : G →ₜ* ℝ≥0ˣ) :
    QuasiCharacter G →ₜ* QuasiCharacter (moduleKernel m) :=
  ContinuousMonoidHom.compLeft ℂˣ (TauCeti.ContinuousMonoidHom.subgroupSubtype (moduleKernel m))

/-- Definitional characterization of `IdelicZeta.restrictToKernel`. -/
theorem restrictToKernel_def (m : G →ₜ* ℝ≥0ˣ) :
    restrictToKernel m =
      ContinuousMonoidHom.compLeft ℂˣ
        (TauCeti.ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) := by
  unfold restrictToKernel
  rfl

/-- Evaluation of `IdelicZeta.restrictToKernel` on `c` and `k : moduleKernel m`. -/
@[simp, grind =]
theorem restrictToKernel_apply (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) (k : moduleKernel m) :
    restrictToKernel m c k = c (k : G) := by
  rw [restrictToKernel_def]
  rfl

/-- Every norm character `normChar m s` restricts trivially to `moduleKernel m`. -/
@[simp]
theorem restrictToKernel_normChar (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) :
    restrictToKernel m (normChar m s) = 1 :=
  normChar_comp_subgroupSubtype_moduleKernel m s

/-- The continuous restriction homomorphism `π : Ω(G) →ₜ* widehat{G¹}` into the discrete
Pontryagin dual of `moduleKernel m`. -/
def restrictToKernelDual {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    QuasiCharacter G →ₜ* PontryaginDual (moduleKernel m) :=
  let _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
  ((PontryaginDual.quasiCharacterEquivOfCompact (moduleKernel m)).symm :
      QuasiCharacter (moduleKernel m) →ₜ* PontryaginDual (moduleKernel m)).comp
    (restrictToKernel m)

/-- Definitional characterization of `IdelicZeta.restrictToKernelDual`. -/
theorem restrictToKernelDual_def {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    restrictToKernelDual hm =
      let _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
      ((PontryaginDual.quasiCharacterEquivOfCompact (moduleKernel m)).symm :
          QuasiCharacter (moduleKernel m) →ₜ* PontryaginDual (moduleKernel m)).comp
        (restrictToKernel m) := by
  unfold restrictToKernelDual
  rfl

/-- Embedding `IdelicZeta.restrictToKernelDual hm c` back into `QuasiCharacter (moduleKernel m)`
recovers `IdelicZeta.restrictToKernel m c`. -/
@[simp, grind =]
theorem toQuasiCharacter_restrictToKernelDual {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    (restrictToKernelDual hm c).toQuasiCharacter = restrictToKernel m c := by
  let _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
  rw [restrictToKernelDual_def, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_coe, ← PontryaginDual.quasiCharacterEquivOfCompact_apply]
  exact (PontryaginDual.quasiCharacterEquivOfCompact (moduleKernel m)).apply_symm_apply _

/-- Complex value of `IdelicZeta.restrictToKernelDual hm c` at `k : moduleKernel m`. -/
@[simp]
theorem coe_restrictToKernelDual_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) (k : moduleKernel m) :
    ((restrictToKernelDual hm c k : Circle) : ℂ) = (c (k : G) : ℂ) := by
  rw [← PontryaginDual.coe_toQuasiCharacter_apply, toQuasiCharacter_restrictToKernelDual,
    restrictToKernel_apply]

/-- Two quasi-characters have the same image under `restrictToKernelDual hm` if and only if they
agree on `moduleKernel m`. -/
theorem restrictToKernelDual_eq_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c₁ c₂ : QuasiCharacter G) :
    restrictToKernelDual hm c₁ = restrictToKernelDual hm c₂ ↔
      restrictToKernel m c₁ = restrictToKernel m c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg PontryaginDual.toQuasiCharacter h
    simpa [toQuasiCharacter_restrictToKernelDual] using h'
  · apply PontryaginDual.toQuasiCharacter_injective
    simpa [toQuasiCharacter_restrictToKernelDual] using h

/-- Every norm character `normChar m s` lies in the kernel of `restrictToKernelDual hm`. -/
@[simp]
theorem restrictToKernelDual_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (s : ℂ) :
    restrictToKernelDual hm (normChar m s) = 1 :=
  PontryaginDual.toQuasiCharacter_injective <| by simp

/-- The Pontryagin dual of the compact kernel `moduleKernel m` has the discrete topology. -/
theorem discreteTopology_pontryaginDual_moduleKernel {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    DiscreteTopology (PontryaginDual (moduleKernel m)) := by
  let _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
  have hdisc := discreteTopology_quasiCharacter_of_compactSpace (K := moduleKernel m)
  exact (PontryaginDual.quasiCharacterEquivOfCompact
    (moduleKernel m)).toHomeomorph.isEmbedding.discreteTopology

/-- The quasi-character group of the compact kernel `moduleKernel m` has the discrete topology. -/
theorem discreteTopology_quasiCharacter_moduleKernel {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    DiscreteTopology (QuasiCharacter (moduleKernel m)) :=
  let _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
  discreteTopology_quasiCharacter_of_compactSpace (K := moduleKernel m)

/-- The kernel `ker π = {c ∈ Ω(G) | c|_{G¹} = 1}` of the restriction map. -/
def kernelComponent (m : G →ₜ* ℝ≥0ˣ) : Set (QuasiCharacter G) :=
  {c : QuasiCharacter G | restrictToKernel m c = 1}

/-- Definitional characterization of `IdelicZeta.kernelComponent`. -/
theorem kernelComponent_def (m : G →ₜ* ℝ≥0ˣ) :
    kernelComponent m = {c : QuasiCharacter G | restrictToKernel m c = 1} := by
  unfold kernelComponent
  rfl

/-- Membership in `IdelicZeta.kernelComponent m`. -/
@[simp, grind =]
theorem mem_kernelComponent_iff (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    c ∈ kernelComponent m ↔ restrictToKernel m c = 1 :=
  Iff.rfl

/-- The fiber `π⁻¹(π(c)) = {c' ∈ Ω(G) | c'|_{G¹} = c|_{G¹}}` containing `c`. -/
def componentOf (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) : Set (QuasiCharacter G) :=
  {c' : QuasiCharacter G | restrictToKernel m c' = restrictToKernel m c}

/-- Definitional characterization of `IdelicZeta.componentOf`. -/
theorem componentOf_def (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    componentOf m c = {c' : QuasiCharacter G | restrictToKernel m c' = restrictToKernel m c} := by
  unfold componentOf
  rfl

/-- Membership in `IdelicZeta.componentOf m c`. -/
@[simp, grind =]
theorem mem_componentOf_iff (m : G →ₜ* ℝ≥0ˣ) (c c' : QuasiCharacter G) :
    c' ∈ componentOf m c ↔ restrictToKernel m c' = restrictToKernel m c :=
  Iff.rfl

/-- A quasi-character always belongs to its own fiber `componentOf m c`. -/
theorem self_mem_componentOf (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    c ∈ componentOf m c := by
  simp

/-- The fiber `Ω(G)(ω) = π⁻¹(ω)` over a unitary character `ω : PontryaginDual (moduleKernel m)`. -/
def component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : Set (QuasiCharacter G) :=
  {c : QuasiCharacter G | restrictToKernelDual hm c = ω}

/-- Definitional characterization of `IdelicZeta.component`. -/
theorem component_def {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) :
    component hm ω = {c : QuasiCharacter G | restrictToKernelDual hm c = ω} := by
  unfold component
  rfl

/-- Membership in `IdelicZeta.component hm ω`. -/
@[simp, grind =]
theorem mem_component_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) (c : QuasiCharacter G) :
    c ∈ component hm ω ↔ restrictToKernelDual hm c = ω :=
  Iff.rfl

/-- If `c ∈ component hm ω`, then `component hm ω` coincides with `componentOf m c`. -/
theorem component_eq_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {ω : PontryaginDual (moduleKernel m)} {c : QuasiCharacter G} (hc : c ∈ component hm ω) :
    component hm ω = componentOf m c := by
  ext c'
  simp only [mem_component_iff, mem_componentOf_iff]
  rw [← hc, restrictToKernelDual_eq_iff]

/-- Every fiber `componentOf m c` is open in `QuasiCharacter G`. -/
theorem isOpen_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    IsOpen (componentOf m c) := by
  have hdisc := discreteTopology_quasiCharacter_moduleKernel hm
  have heq : componentOf m c = restrictToKernel m ⁻¹' {restrictToKernel m c} := by
    ext c'
    simp
  rw [heq]
  exact (@isOpen_discrete _ _ hdisc {restrictToKernel m c}).preimage
    (restrictToKernel m).continuous

/-- Every fiber `componentOf m c` is closed in `QuasiCharacter G`. -/
theorem isClosed_componentOf (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    IsClosed (componentOf m c) := by
  have heq : componentOf m c = restrictToKernel m ⁻¹' {restrictToKernel m c} := by
    ext c'
    simp
  rw [heq]
  exact isClosed_singleton.preimage (restrictToKernel m).continuous

/-- Every fiber `componentOf m c` is clopen in `QuasiCharacter G`. -/
theorem isClopen_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    IsClopen (componentOf m c) :=
  ⟨isClosed_componentOf m c, isOpen_componentOf hm c⟩

/-- Every fiber `component hm ω` is open in `QuasiCharacter G`. -/
theorem isOpen_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : IsOpen (component hm ω) := by
  have hdisc := discreteTopology_pontryaginDual_moduleKernel hm
  have heq : component hm ω = restrictToKernelDual hm ⁻¹' {ω} := by
    ext c
    simp
  rw [heq]
  exact (@isOpen_discrete _ _ hdisc {ω}).preimage (restrictToKernelDual hm).continuous

/-- Every fiber `component hm ω` is closed in `QuasiCharacter G`. -/
theorem isClosed_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : IsClosed (component hm ω) := by
  have heq : component hm ω = restrictToKernelDual hm ⁻¹' {ω} := by
    ext c
    simp
  rw [heq]
  exact isClosed_singleton.preimage (restrictToKernelDual hm).continuous

/-- Every fiber `component hm ω` is clopen in `QuasiCharacter G`. -/
theorem isClopen_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : IsClopen (component hm ω) :=
  ⟨isClosed_component hm ω, isOpen_component hm ω⟩

/-- `kernelComponent m` is open in `QuasiCharacter G`. -/
theorem isOpen_kernelComponent {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    IsOpen (kernelComponent m) := by
  simpa [kernelComponent, componentOf] using isOpen_componentOf hm (1 : QuasiCharacter G)

/-- `kernelComponent m` is closed in `QuasiCharacter G`. -/
theorem isClosed_kernelComponent (m : G →ₜ* ℝ≥0ˣ) :
    IsClosed (kernelComponent m) := by
  simpa [kernelComponent, componentOf] using isClosed_componentOf m (1 : QuasiCharacter G)

private lemma coe_nnrealUnits_pos (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

/-- Membership of `c` in `kernelComponent m` means `c` vanishes on `moduleKernel m`. -/
theorem moduleKernel_le_ker_of_mem_kernelComponent {m : G →ₜ* ℝ≥0ˣ} {c : QuasiCharacter G}
    (hc : c ∈ kernelComponent m) : moduleKernel m ≤ (c : G →* ℂˣ).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  have h := DFunLike.congr_fun hc ⟨g, hg⟩
  simpa [restrictToKernel_apply] using h

private lemma exists_normChar_of_isRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    {c : QuasiCharacter G} (hc : c ∈ kernelComponent m) :
    ∃ s : ℂ, c = normChar m s := by
  have hker := moduleKernel_le_ker_of_mem_kernelComponent hc
  let q : (G ⧸ moduleKernel m) →ₜ* ℂˣ := c.quotientLift (moduleKernel m) hker
  let φ : QuasiCharacter ℝ≥0ˣ :=
    q.comp ((quotientModuleKernelEquivReal hr).symm : ℝ≥0ˣ →ₜ* (G ⧸ moduleKernel m))
  obtain ⟨s, hs, -⟩ := existsUnique_eq_nnrealUnitsCpow φ
  refine ⟨s, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  have hφ : φ (m g) = c g := by
    simp [φ, q]
  rw [normChar_apply, ← hφ, hs]

private lemma exists_normChar_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {c : QuasiCharacter G} (hc : c ∈ kernelComponent m) :
    ∃ s : ℂ, c = normChar m s := by
  set γ := discreteBase hd
  have hγ : 1 < γ := one_lt_discreteBase hd
  have hmem : γ ∈ (m : G →* ℝ≥0ˣ).range := by
    rw [range_eq_zpowers_discreteBase hd]
    exact Subgroup.mem_zpowers γ
  obtain ⟨g₀, hg₀⟩ := hmem
  change m g₀ = γ at hg₀
  let ℓ : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  have hℓ_pos : 0 < ℓ := log_coe_discreteBase_pos hd
  have hℓc_ne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ_pos.ne'
  let s : ℂ := Complex.log (c g₀ : ℂ) / (ℓ : ℂ)
  have hs_exp : Complex.exp (s * (ℓ : ℂ)) = (c g₀ : ℂ) := by
    dsimp only [s]
    rw [div_mul_cancel₀ _ hℓc_ne, Complex.exp_log (c g₀).ne_zero]
  have hker := moduleKernel_le_ker_of_mem_kernelComponent hc
  refine ⟨s, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  set k : ℤ := (discreteValuationHom hd g).toAdd
  have hmg : m g = γ ^ k := (discreteBase_zpow_discreteValuationHom hd g).symm
  have hg_ker : g * (g₀ ^ k)⁻¹ ∈ moduleKernel m := by
    rw [mem_moduleKernel_iff, map_mul, map_inv, map_zpow, hg₀, hmg, mul_inv_cancel]
  have hc_pow : c g = c g₀ ^ k := by
    have h1 : c (g * (g₀ ^ k)⁻¹) = 1 := hker hg_ker
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at h1
    exact h1
  apply Units.ext
  rw [hc_pow, Units.val_zpow_eq_zpow_val, coe_normChar_apply, hmg]
  have hγ_pos : 0 < ((γ : ℝ≥0) : ℝ) := coe_nnrealUnits_pos γ
  have hcoe_pow : (((γ ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((γ : ℝ≥0) : ℝ) ^ k := by
    simp [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
  rw [hcoe_pow, ← Real.rpow_intCast, Real.rpow_def_of_pos hγ_pos,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have hmul : (((ℓ * (k : ℝ) : ℝ) : ℂ) * s) = (k : ℂ) * (s * (ℓ : ℂ)) := by
    push_cast
    ring
  rw [hmul, Complex.exp_int_mul, hs_exp]

/-- **Characterization of `ker π`**: a continuous quasi-character `c` is trivial on
`moduleKernel m` if and only if `c = normChar m s` for some `s : ℂ`. -/
theorem mem_kernelComponent_iff_exists_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {c : QuasiCharacter G} : c ∈ kernelComponent m ↔ ∃ s : ℂ, c = normChar m s := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rcases (modulated_dichotomy hm).or with hr | hd
    · exact exists_normChar_of_isRealModulated hr hc
    · exact exists_normChar_of_isDiscreteModulated hd hc
  · rintro ⟨s, rfl⟩
    simp

/-- **Fiber characterization**: `c'` lies in the fiber `componentOf m c` if and only if
`c' = c * normChar m s` for some `s : ℂ`. -/
theorem mem_componentOf_iff_exists_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {c c' : QuasiCharacter G} : c' ∈ componentOf m c ↔ ∃ s : ℂ, c' = c * normChar m s := by
  have hker : c' ∈ componentOf m c ↔ c⁻¹ * c' ∈ kernelComponent m := by
    rw [mem_componentOf_iff, mem_kernelComponent_iff, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  rw [hker, mem_kernelComponent_iff_exists_normChar hm]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    calc c' = c * (c⁻¹ * c') := (mul_inv_cancel_left c c').symm
      _ = c * normChar m s := by rw [hs]
  · rintro ⟨s, rfl⟩
    exact ⟨s, by simp⟩

/-- Every fiber `componentOf m c` is the orbit `{c * normChar m s | s : ℂ}`. -/
theorem componentOf_eq_range_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : componentOf m c = Set.range fun s : ℂ ↦ c * normChar m s := by
  ext c'
  rw [mem_componentOf_iff_exists_normChar hm]
  simp [eq_comm]

/-- In the `ℝ>0`-modulated case, each fiber `componentOf m c` is a torsor under `ℂ` via
`s ↦ c * normChar m s`. -/
theorem existsUnique_mul_normChar_eq_of_isRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    {c c' : QuasiCharacter G} (h : c' ∈ componentOf m c) :
    ∃! s : ℂ, c * normChar m s = c' := by
  obtain ⟨s, hs⟩ := (mem_componentOf_iff_exists_normChar hr.isModuleHom).mp h
  refine ⟨s, hs.symm, fun t ht ↦ ?_⟩
  have hnorm : normChar m t = normChar m s :=
    mul_left_cancel (ht.trans hs)
  exact normChar_injective_of_isRealModulated hr hnorm

/-- In the `ℝ>0`-modulated case, each fiber `componentOf m c` is a torsor under
`QuasiCharacter ℝ≥0ˣ` via `φ ↦ c * φ.comp m`. -/
theorem existsUnique_comp_eq_of_isRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    {c c' : QuasiCharacter G} (h : c' ∈ componentOf m c) :
    ∃! φ : QuasiCharacter ℝ≥0ˣ, c * φ.comp m = c' := by
  obtain ⟨s, hs, hs_uniq⟩ := existsUnique_mul_normChar_eq_of_isRealModulated hr h
  refine ⟨nnrealUnitsCpow s, ?_, fun φ hφ ↦ ?_⟩
  · have hcomp : (nnrealUnitsCpow s).comp m = normChar m s :=
      ContinuousMonoidHom.ext fun g ↦ (normChar_apply m s g).symm
    dsimp only
    rwa [hcomp]
  · obtain ⟨t, rfl, -⟩ := existsUnique_eq_nnrealUnitsCpow φ
    have hcomp : (nnrealUnitsCpow t).comp m = normChar m t :=
      ContinuousMonoidHom.ext fun g ↦ (normChar_apply m t g).symm
    rw [hcomp] at hφ
    rw [hs_uniq t hφ]

/-- Continuous group homomorphism `G →ₜ* Subgroup.zpowers (discreteBase hd)` in the discretely
modulated case. -/
private def moduleToZPowers {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    G →ₜ* Subgroup.zpowers (discreteBase hd) where
  toFun g := ⟨m g, Eq.mp (congrArg (m g ∈ ·) (range_eq_zpowers_discreteBase hd)) ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one m)
  map_mul' x y := Subtype.ext (map_mul m x y)
  continuous_toFun := m.continuous.subtype_mk _

@[simp]
private theorem coe_moduleToZPowers_apply {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) (g : G) :
    (moduleToZPowers hd g : ℝ≥0ˣ) = m g :=
  rfl

/-- In the discretely modulated case, `normChar m` descends to a continuous homomorphism
`Multiplicative (ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) →ₜ* QuasiCharacter G`. -/
def normCharQuotientHom {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    Multiplicative (ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) →ₜ* QuasiCharacter G :=
  (ContinuousMonoidHom.compLeft ℂˣ (moduleToZPowers hd)).comp
    ((quasiCharacterZPowersEquivQuotient (one_lt_discreteBase hd)).symm :
      Multiplicative (ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) →ₜ*
        QuasiCharacter (Subgroup.zpowers (discreteBase hd)))

/-- Evaluating `IdelicZeta.normCharQuotientHom` at `Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup _)`
recovers `IdelicZeta.normChar m s`. -/
@[simp]
theorem normCharQuotientHom_ofAdd_mk {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) (s : ℂ) :
    normCharQuotientHom hd
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd))) = normChar m s := by
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  rw [normCharQuotientHom, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_coe]
  change ((quasiCharacterZPowersEquivQuotient (one_lt_discreteBase hd)).symm
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)))
      (moduleToZPowers hd g) : ℂ) = (normChar m s g : ℂ)
  rw [quasiCharacterZPowersEquivQuotient_symm_ofAdd_mk, MonoidHom.coe_cpowCharacter_apply]
  simp

/-- Evaluating `IdelicZeta.normCharQuotientHom` on an element `q` represented by `s : ℂ` gives
`normChar m s`. -/
theorem normCharQuotientHom_injective {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    Function.Injective (normCharQuotientHom hd) := by
  intro q₁ q₂ hq
  obtain ⟨s₁, rfl⟩ := Multiplicative.ofAdd.surjective q₁
  obtain ⟨s₂, rfl⟩ := Multiplicative.ofAdd.surjective q₂
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective s₁
  obtain ⟨z₂, rfl⟩ := QuotientAddGroup.mk_surjective s₂
  rw [normCharQuotientHom_ofAdd_mk, normCharQuotientHom_ofAdd_mk] at hq
  have hmk : (z₁ : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) = z₂ := by
    rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
    exact (normChar_eq_normChar_iff_of_isDiscreteModulated hd).mp hq
  rw [hmk]

/-- In the discretely modulated case, each fiber `componentOf m c` is a torsor under
`ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)`. -/
theorem existsUnique_mul_normCharQuotient_eq_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {c c' : QuasiCharacter G} (h : c' ∈ componentOf m c) :
    ∃! q : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd),
      c * normCharQuotientHom hd (Multiplicative.ofAdd q) = c' := by
  obtain ⟨s, rfl⟩ := (mem_componentOf_iff_exists_normChar hd.isModuleHom).mp h
  refine ⟨(s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)), by simp, fun q hq ↦ ?_⟩
  have hnorm : normCharQuotientHom hd (Multiplicative.ofAdd q) =
      normCharQuotientHom hd
        (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd))) := by
    rw [normCharQuotientHom_ofAdd_mk]
    exact mul_left_cancel hq
  exact Multiplicative.ofAdd.injective (normCharQuotientHom_injective hd hnorm)

/-- In the discretely modulated case, each fiber `componentOf m c` is a torsor under
`QuasiCharacter (Subgroup.zpowers (discreteBase hd))`. -/
theorem existsUnique_comp_range_eq_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {c c' : QuasiCharacter G} (h : c' ∈ componentOf m c) :
    ∃! φ : QuasiCharacter (Subgroup.zpowers (discreteBase hd)),
      c * φ.comp
        ({ toMonoidHom := (m : G →* ℝ≥0ˣ).codRestrict (Subgroup.zpowers (discreteBase hd))
             fun g ↦ Eq.mp (congrArg (m g ∈ ·) (range_eq_zpowers_discreteBase hd)) ⟨g, rfl⟩
           continuous_toFun := m.continuous.subtype_mk _ } :
          G →ₜ* Subgroup.zpowers (discreteBase hd)) = c' := by
  obtain ⟨q, hq, hq_uniq⟩ := existsUnique_mul_normCharQuotient_eq_of_isDiscreteModulated hd h
  let mZ : G →ₜ* Subgroup.zpowers (discreteBase hd) := moduleToZPowers hd
  let e := quasiCharacterZPowersEquivQuotient (one_lt_discreteBase hd)
  have hleft (φ : QuasiCharacter (Subgroup.zpowers (discreteBase hd))) :
      φ.comp mZ = normCharQuotientHom hd (e φ) := by
    rw [normCharQuotientHom, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMonoidHom.coe_coe]
    change φ.comp mZ = (e.symm (e φ)).comp mZ
    rw [e.symm_apply_apply]
  refine ⟨e.symm (Multiplicative.ofAdd q), ?_, fun φ hφ ↦ ?_⟩
  · change c * (e.symm (Multiplicative.ofAdd q)).comp mZ = c'
    rw [hleft, e.apply_symm_apply]
    exact hq
  · change c * φ.comp mZ = c' at hφ
    rw [hleft] at hφ
    have heq : normCharQuotientHom hd (e φ) = normCharQuotientHom hd (Multiplicative.ofAdd q) :=
      mul_left_cancel (hφ.trans hq.symm)
    have hq' := hq_uniq (e φ).toAdd (by dsimp only; rw [ofAdd_toAdd, heq, hq])
    apply e.injective
    rw [e.apply_symm_apply]
    exact Multiplicative.toAdd.injective (hq'.trans (toAdd_ofAdd q).symm)

/-- Given a unitary basepoint `χ : PontryaginDual G` restricting to `ω`, the fiber
`component hm ω` equals `{χ.toQuasiCharacter * normChar m s | s : ℂ}`. -/
theorem component_eq_range_unitary_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {ω : PontryaginDual (moduleKernel m)} {χ : PontryaginDual G}
    (hχ : restrictToKernelDual hm χ.toQuasiCharacter = ω) :
    component hm ω = Set.range fun s : ℂ ↦ χ.toQuasiCharacter * normChar m s := by
  rw [component_eq_componentOf hm hχ, componentOf_eq_range_mul_normChar hm]

end RestrictionAndFibers

section SurjectivityLCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- For a locally compact abelian modulated group `(G, m)`, the restriction map
`IdelicZeta.restrictToKernel m : Ω(G) → Ω(G¹)` is surjective. -/
theorem restrictToKernel_surjective {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Function.Surjective (restrictToKernel m) := by
  intro c₁
  obtain ⟨c, hc, -⟩ := exists_quasiChar_res_eq_of_quasiChar hm c₁
  exact ⟨c, hc⟩

/-- For a locally compact abelian modulated group `(G, m)`, the restriction map
`π : Ω(G) → widehat{G¹}` is surjective. -/
theorem restrictToKernelDual_surjective {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Function.Surjective (restrictToKernelDual hm) := by
  intro ω
  obtain ⟨c, hc, -⟩ := exists_quasiChar_res_eq hm ω
  refine ⟨c, PontryaginDual.toQuasiCharacter_injective ?_⟩
  rw [toQuasiCharacter_restrictToKernelDual]
  exact hc

/-- Every unitary character `ω ∈ widehat{G¹}` admits a unitary extension `χ ∈ widehat{G}`. -/
theorem exists_unitary_restrictToKernelDual_eq {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) :
    ∃ χ : PontryaginDual G, restrictToKernelDual hm χ.toQuasiCharacter = ω := by
  obtain ⟨χ, hχ⟩ := exists_pontryaginDual_res_eq hm ω
  refine ⟨χ, PontryaginDual.toQuasiCharacter_injective ?_⟩
  rw [toQuasiCharacter_restrictToKernelDual]
  ext k
  rw [restrictToKernel_apply, PontryaginDual.coe_toQuasiCharacter_apply,
    PontryaginDual.coe_toQuasiCharacter_apply]
  exact congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun hχ k)

/-- Every fiber `component hm ω` is nonempty when `G` is locally compact abelian. -/
theorem component_nonempty {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : (component hm ω).Nonempty :=
  restrictToKernelDual_surjective hm ω

end SurjectivityLCA

section FiberHomeomorphisms

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma norm_exp_mul_sub_one_lt_of_nhds {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    {c : QuasiCharacter G} {s : ℂ} (hc : c = normChar m s)
    (hnear : ∀ g ∈ m ⁻¹' (nnrealUnitsHomeomorphReal.symm '' Set.Icc (0 : ℝ) 1),
      ‖(c g : ℂ) - 1‖ < 1) :
    |s.im| < Real.pi := by
  by_contra hpi
  rw [not_lt] at hpi
  have him_pos : 0 < |s.im| := lt_of_lt_of_le Real.pi_pos hpi
  let u₀ : ℝ := Real.pi / |s.im|
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg Real.pi_pos.le him_pos.le,
    (div_le_one him_pos).mpr hpi⟩
  obtain ⟨g, hg⟩ := hr.surjective (nnrealUnitsHomeomorphReal.symm u₀)
  have hg_mem : g ∈ m ⁻¹' (nnrealUnitsHomeomorphReal.symm '' Set.Icc (0 : ℝ) 1) :=
    ⟨u₀, hu₀, hg.symm⟩
  have hlt := hnear g hg_mem
  have hcg : (c g : ℂ) = Complex.exp ((u₀ : ℂ) * s) := by
    rw [hc, coe_normChar_apply, hg, coe_nnrealUnitsHomeomorphReal_symm_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u₀).ne'),
      ← Complex.ofReal_log (Real.exp_pos u₀).le, Real.log_exp]
  rw [hcg] at hlt
  have him_ne : s.im ≠ 0 := abs_pos.mp him_pos
  have hexp : Complex.exp ((u₀ : ℂ) * s) = -((Real.exp (u₀ * s.re) : ℝ) : ℂ) := by
    have hdecomp : (u₀ : ℂ) * s = (u₀ * s.re : ℝ) + (u₀ * s.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]
    have him_eq : Complex.exp ((u₀ * s.im : ℝ) * Complex.I) = -1 := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have hu_im : u₀ * s.im = -Real.pi := by
          simp only [u₀, abs_of_neg hneg]
          field_simp [hneg.ne]
        rw [hu_im, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
      · have hu_im : u₀ * s.im = Real.pi := by
          simp only [u₀, abs_of_pos hpos]
          field_simp [hpos.ne']
        rw [hu_im, Complex.exp_pi_mul_I]
    rw [him_eq, mul_neg_one]
  rw [hexp] at hlt
  have hnorm : ‖-((Real.exp (u₀ * s.re) : ℝ) : ℂ) - 1‖ = Real.exp (u₀ * s.re) + 1 := by
    have heq : -((Real.exp (u₀ * s.re) : ℝ) : ℂ) - 1 =
        -((Real.exp (u₀ * s.re) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm] at hlt
  linarith [Real.exp_pos (u₀ * s.re)]

/-- In the `ℝ>0`-modulated case, `normCharHom m` induces a topological group isomorphism
`Multiplicative ℂ ≃ₜ* (restrictToKernel m).ker`. -/
def kerEquivRealOfIsRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) :
    (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker ≃ₜ*
      Multiplicative ℂ :=
  let Kker := (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker
  let toKer : Multiplicative ℂ →ₜ* Kker :=
    { toFun := fun s ↦ ⟨normCharHom m s, by
        rw [MonoidHom.mem_ker, normCharHom_apply]
        exact restrictToKernel_normChar m s.toAdd⟩
      map_one' := Subtype.ext (map_one (normCharHom m))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (normCharHom m) a b)
      continuous_toFun := continuous_induced_rng.mpr (normCharHom m).continuous }
  have hbij : Function.Bijective toKer := by
    constructor
    · intro a b hab
      apply Multiplicative.toAdd.injective
      apply normChar_injective_of_isRealModulated hr
      simpa [toKer, normCharHom_apply] using congrArg Subtype.val hab
    · rintro ⟨c, hc⟩
      have hc' : c ∈ kernelComponent m := hc
      obtain ⟨s, rfl⟩ := (mem_kernelComponent_iff_exists_normChar hr.isModuleHom).mp hc'
      exact ⟨Multiplicative.ofAdd s, Subtype.ext (by simp [toKer])⟩
  let e : Kker ≃* Multiplicative ℂ := (MulEquiv.ofBijective toKer hbij).symm
  have hcont_inv : Continuous e := by
    refine continuous_of_continuousAt_one e ?_
    obtain ⟨g₁, hg₁⟩ := hr.surjective (nnrealUnitsHomeomorphReal.symm 1)
    let logEval : Kker → Multiplicative ℂ :=
      fun c ↦ Multiplicative.ofAdd (Complex.log ((c.1 g₁ : ℂ)))
    have hcont_eval : ContinuousAt logEval 1 := by
      have h1 : (((1 : Kker).1 g₁ : ℂˣ) : ℂ) ∈ Complex.slitPlane := by
        simp [Complex.one_mem_slitPlane]
      have hclog : ContinuousAt (fun c : Kker ↦ Complex.log (c.1 g₁ : ℂ)) 1 :=
        ContinuousAt.clog
          (Units.continuous_val.comp ((continuous_eval_const g₁).comp
            continuous_subtype_val)).continuousAt h1
      exact continuous_ofAdd.continuousAt.comp hclog
    let K_G : Set G := m ⁻¹' (nnrealUnitsHomeomorphReal.symm '' Set.Icc (0 : ℝ) 1)
    have hK₀ : IsCompact (nnrealUnitsHomeomorphReal.symm '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image nnrealUnitsHomeomorphReal.symm.continuous
    have hK_G : IsCompact K_G := hr.isModuleHom.isProperMap.isCompact_preimage hK₀
    let U : Set ℂˣ := {u : ℂˣ | ‖(u : ℂ) - 1‖ < 1}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const)) continuous_const
    have hmaps : Set.MapsTo ((1 : QuasiCharacter G) : G → ℂˣ) K_G U := by
      intro _ _
      simp [U]
    have htend : Filter.Tendsto
        (fun c : Kker ↦ (c.1 : C(G, ℂˣ))) (nhds 1) (nhds 1) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap G ℂˣ).continuous.comp
        continuous_subtype_val |>.tendsto 1
    have hnear := (ContinuousMap.tendsto_nhds_compactOpen.mp htend) _ hK_G U hU_open hmaps
    refine hcont_eval.congr ?_
    filter_upwards [hnear] with c hc
    have hc_eq : toKer (e c) = c := (MulEquiv.ofBijective toKer hbij).apply_symm_apply c
    set s : ℂ := (e c).toAdd
    have hcs : c.1 = normChar m s := by
      have := congrArg Subtype.val hc_eq
      simpa [toKer, s] using this.symm
    have him : |s.im| < Real.pi :=
      norm_exp_mul_sub_one_lt_of_nhds hr hcs fun g hg ↦ hc hg
    have hcg₁ : (c.1 g₁ : ℂ) = Complex.exp s := by
      rw [hcs, coe_normChar_apply, hg₁, coe_nnrealUnitsHomeomorphReal_symm_apply,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'),
        ← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp]
      simp
    have hlog : Complex.log (c.1 g₁ : ℂ) = s := by
      rw [hcg₁]
      have h_abs := abs_lt.mp him
      exact Complex.log_exp h_abs.1 h_abs.2.le
    change Multiplicative.ofAdd (Complex.log (c.1 g₁ : ℂ)) = e c
    rw [hlog]
    exact ofAdd_toAdd (e c)
  { toMulEquiv := e
    continuous_toFun := hcont_inv
    continuous_invFun := toKer.continuous }

/-- Inverse evaluation of `IdelicZeta.kerEquivRealOfIsRealModulated`. -/
@[simp]
theorem coe_kerEquivRealOfIsRealModulated_symm_apply {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (s : Multiplicative ℂ) :
    ((kerEquivRealOfIsRealModulated hr).symm s : QuasiCharacter G) = normChar m s.toAdd := by
  unfold kerEquivRealOfIsRealModulated
  exact normCharHom_apply m s

/-- Forward evaluation of `IdelicZeta.kerEquivRealOfIsRealModulated` on `normChar m s`. -/
@[simp]
theorem kerEquivRealOfIsRealModulated_normChar {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) (s : ℂ) :
    kerEquivRealOfIsRealModulated hr ⟨normChar m s, by
      rw [MonoidHom.mem_ker]
      exact restrictToKernel_normChar m s⟩ = Multiplicative.ofAdd s := by
  apply (kerEquivRealOfIsRealModulated hr).symm.injective
  ext1
  simp

private def fiberShiftHomeomorph (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G) :
    (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker ≃ₜ
      componentOf m c where
  toFun k := ⟨c * k.1, by
    rw [mem_componentOf_iff, map_mul, show restrictToKernel m k.1 = 1 from k.2, mul_one]⟩
  invFun c' := ⟨c⁻¹ * c'.1, by
    have hc' : restrictToKernel m c'.1 = restrictToKernel m c := c'.2
    rw [MonoidHom.mem_ker]
    change restrictToKernel m (c⁻¹ * c'.1) = 1
    rw [map_mul, map_inv, hc', inv_mul_cancel]⟩
  left_inv k := Subtype.ext (inv_mul_cancel_left c k.1)
  right_inv c' := Subtype.ext (mul_inv_cancel_left c c'.1)
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)

@[simp]
private theorem coe_fiberShiftHomeomorph_apply (m : G →ₜ* ℝ≥0ˣ) (c : QuasiCharacter G)
    (k : (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker) :
    (fiberShiftHomeomorph m c k : QuasiCharacter G) = c * k.1 :=
  rfl

/-- In the `ℝ>0`-modulated case, each fiber `componentOf m c` is homeomorphic to `ℂ` via
`s ↦ c * normChar m s`. -/
def componentHomeomorphOfIsRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (c : QuasiCharacter G) : ℂ ≃ₜ componentOf m c :=
  Homeomorph.ofAdd.trans <|
    (kerEquivRealOfIsRealModulated hr).symm.toHomeomorph.trans (fiberShiftHomeomorph m c)

/-- Forward evaluation of `IdelicZeta.componentHomeomorphOfIsRealModulated`. -/
@[simp]
theorem coe_componentHomeomorphOfIsRealModulated_apply {m : G →ₜ* ℝ≥0ˣ}
    (hr : IsRealModulated m) (c : QuasiCharacter G) (s : ℂ) :
    (componentHomeomorphOfIsRealModulated hr c s : QuasiCharacter G) = c * normChar m s := by
  change (fiberShiftHomeomorph m c
    ((kerEquivRealOfIsRealModulated hr).symm (Homeomorph.ofAdd s)) : QuasiCharacter G) =
    c * normChar m s
  rw [coe_fiberShiftHomeomorph_apply, coe_kerEquivRealOfIsRealModulated_symm_apply]
  rfl

/-- In the `ℝ>0`-modulated case, evaluating `componentHomeomorphOfIsRealModulated hr c` at `0`
yields `c`. -/
@[simp]
theorem componentHomeomorphOfIsRealModulated_zero {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (c : QuasiCharacter G) :
    componentHomeomorphOfIsRealModulated hr c 0 = ⟨c, self_mem_componentOf m c⟩ :=
  Subtype.ext (by simp)

/-- Applying `c * normChar m (·)` to the inverse of `componentHomeomorphOfIsRealModulated hr c`
recovers the point in `componentOf m c`. -/
@[simp]
theorem mul_normChar_componentHomeomorphOfIsRealModulated_symm {m : G →ₜ* ℝ≥0ˣ}
    (hr : IsRealModulated m) (c : QuasiCharacter G) (c' : componentOf m c) :
    c * normChar m ((componentHomeomorphOfIsRealModulated hr c).symm c') = c'.1 := by
  rw [← coe_componentHomeomorphOfIsRealModulated_apply hr c]
  exact congrArg Subtype.val ((componentHomeomorphOfIsRealModulated hr c).apply_symm_apply c')

/-- Evaluating `(componentHomeomorphOfIsRealModulated hr c).symm` on `c * normChar m s`. -/
@[simp]
theorem componentHomeomorphOfIsRealModulated_symm_mul_normChar {m : G →ₜ* ℝ≥0ˣ}
    (hr : IsRealModulated m) (c : QuasiCharacter G) (s : ℂ) :
    (componentHomeomorphOfIsRealModulated hr c).symm
      ⟨c * normChar m s, by simp [componentOf]⟩ = s := by
  apply (componentHomeomorphOfIsRealModulated hr c).injective
  ext1
  simp

private lemma discreteBase_mem_range {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    discreteBase hd ∈ (m : G →* ℝ≥0ˣ).range := by
  rw [range_eq_zpowers_discreteBase hd]
  exact Subgroup.mem_zpowers (discreteBase hd)

private noncomputable def discreteGen {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) : G :=
  Classical.choose (discreteBase_mem_range hd)

private theorem m_discreteGen {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    m (discreteGen hd) = discreteBase hd :=
  Classical.choose_spec (discreteBase_mem_range hd)

private lemma zpow_inj_of_one_lt {γ : ℝ≥0ˣ} (hγ : 1 < γ) {a b : ℤ}
    (h : γ ^ a = γ ^ b) : a = b := by
  have hcoe : ((γ : ℝ≥0) : ℝ) ^ a = ((γ : ℝ≥0) : ℝ) ^ b := by
    have := congrArg (fun x : ℝ≥0ˣ ↦ ((x : ℝ≥0) : ℝ)) h
    simpa [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow] using this
  have h1 : (1 : ℝ) < ((γ : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hγ
  exact zpow_right_injective₀ (zero_lt_one.trans h1) h1.ne' hcoe

/-- In the discretely modulated case, two quasi-characters in the same fiber `componentOf m c`
that agree at an element `g₀` with `m g₀ = discreteBase hd` are equal everywhere. -/
theorem eq_of_mem_componentOf_of_apply_eq {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {c c₁ c₂ : QuasiCharacter G} (h₁ : c₁ ∈ componentOf m c) (h₂ : c₂ ∈ componentOf m c)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (heq : c₁ g₀ = c₂ g₀) : c₁ = c₂ := by
  have hker : c₁⁻¹ * c₂ ∈ kernelComponent m := by
    rw [mem_kernelComponent_iff, map_mul, map_inv, h₁, h₂, inv_mul_cancel]
  have hsub := moduleKernel_le_ker_of_mem_kernelComponent hker
  refine ContinuousMonoidHom.ext fun g ↦ ?_
  set k : ℤ := (discreteValuationHom hd g).toAdd
  have hmg : m g = discreteBase hd ^ k := (discreteBase_zpow_discreteValuationHom hd g).symm
  have hg_ker : g * (g₀ ^ k)⁻¹ ∈ moduleKernel m := by
    rw [mem_moduleKernel_iff, map_mul, map_inv, map_zpow, hg₀, hmg, mul_inv_cancel]
  have hratio : (c₁⁻¹ * c₂) (g * (g₀ ^ k)⁻¹) = 1 := hsub hg_ker
  have hratio_g₀ : (c₁⁻¹ * c₂) g₀ = 1 := by
    change (c₁ g₀)⁻¹ * c₂ g₀ = 1
    rw [heq, inv_mul_cancel]
  have hk_val : (c₁⁻¹ * c₂) (g₀ ^ k) = 1 := by
    rw [map_zpow, hratio_g₀, one_zpow]
  rw [map_mul, map_inv, hk_val, inv_one, mul_one] at hratio
  change (c₁ g)⁻¹ * c₂ g = 1 at hratio
  rw [inv_mul_eq_one] at hratio
  exact hratio

/-- In the discretely modulated case, evaluation at a generator lifting `discreteBase hd`
identifies `(restrictToKernel m).ker ≃ₜ* ℂˣ`. -/
def kerEquivUnitsOfIsDiscreteModulated {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) :
    (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker ≃ₜ* ℂˣ :=
  let Kker := (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker
  let γ := discreteBase hd
  let hγ := one_lt_discreteBase hd
  let ev : Kker →ₜ* ℂˣ :=
    { toFun := fun c ↦ c.1 g₀
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_eval_const g₀).comp continuous_subtype_val }
  let liftHom : ℂˣ →ₜ* Kker :=
    { toFun := fun z ↦
        ⟨(ContinuousMonoidHom.compLeft ℂˣ (moduleToZPowers hd))
          ((quasiCharacterZPowersEquiv hγ).symm z), by
          rw [MonoidHom.mem_ker]
          change restrictToKernel m
            (((quasiCharacterZPowersEquiv hγ).symm z).comp (moduleToZPowers hd)) = 1
          refine ContinuousMonoidHom.ext fun ⟨k, hk⟩ ↦ ?_
          rw [restrictToKernel_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
            quasiCharacterZPowersEquiv_symm_apply_apply, ContinuousMonoidHom.coe_one, Pi.one_apply]
          have hpow : (zpowersEquivInt hγ (moduleToZPowers hd k)).toAdd = 0 := by
            apply zpow_inj_of_one_lt hγ
            have hcoe := coe_zpowersEquivInt_symm_apply hγ
              (zpowersEquivInt hγ (moduleToZPowers hd k))
            rw [ContinuousMulEquiv.symm_apply_apply] at hcoe
            rw [← hcoe, coe_moduleToZPowers_apply, (mem_moduleKernel_iff m k).mp hk, zpow_zero]
          rw [hpow, zpow_zero]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp)
      continuous_toFun := continuous_induced_rng.mpr
        ((ContinuousMonoidHom.compLeft ℂˣ (moduleToZPowers hd)).continuous.comp
          (quasiCharacterZPowersEquiv hγ).symm.continuous) }
  have h1 : (zpowersEquivInt hγ (moduleToZPowers hd g₀)).toAdd = 1 := by
    apply zpow_inj_of_one_lt hγ
    have hcoe := coe_zpowersEquivInt_symm_apply hγ
      (zpowersEquivInt hγ (moduleToZPowers hd g₀))
    rw [ContinuousMulEquiv.symm_apply_apply] at hcoe
    rw [← hcoe, coe_moduleToZPowers_apply, hg₀, zpow_one]
  have hleft : Function.LeftInverse liftHom ev := fun c ↦ by
    apply Subtype.ext
    refine eq_of_mem_componentOf_of_apply_eq hd (c := 1) ?_ ?_ hg₀ ?_
    · change restrictToKernel m (liftHom (ev c)).1 = restrictToKernel m 1
      rw [map_one]
      exact (liftHom (ev c)).2
    · change restrictToKernel m c.1 = restrictToKernel m 1
      rw [map_one]
      exact c.2
    · change ((quasiCharacterZPowersEquiv hγ).symm (c.1 g₀)) (moduleToZPowers hd g₀) = c.1 g₀
      rw [quasiCharacterZPowersEquiv_symm_apply_apply, h1, zpow_one]
  have hright : Function.RightInverse liftHom ev := fun z ↦ by
    change ((quasiCharacterZPowersEquiv hγ).symm z) (moduleToZPowers hd g₀) = z
    rw [quasiCharacterZPowersEquiv_symm_apply_apply, h1, zpow_one]
  { toFun := ev
    invFun := liftHom
    left_inv := hleft
    right_inv := hright
    map_mul' := ev.map_mul'
    continuous_toFun := ev.continuous
    continuous_invFun := liftHom.continuous }

/-- Forward evaluation of `IdelicZeta.kerEquivUnitsOfIsDiscreteModulated`. -/
@[simp]
theorem kerEquivUnitsOfIsDiscreteModulated_apply {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd)
    (c : (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker) :
    kerEquivUnitsOfIsDiscreteModulated hd hg₀ c = c.1 g₀ := by
  unfold kerEquivUnitsOfIsDiscreteModulated
  rfl

/-- Inverse evaluation of `IdelicZeta.kerEquivUnitsOfIsDiscreteModulated` at `g₀`. -/
@[simp]
theorem kerEquivUnitsOfIsDiscreteModulated_symm_apply_gen {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (z : ℂˣ) :
    ((kerEquivUnitsOfIsDiscreteModulated hd hg₀).symm z).1 g₀ = z := by
  have h := (kerEquivUnitsOfIsDiscreteModulated hd hg₀).apply_symm_apply z
  rw [kerEquivUnitsOfIsDiscreteModulated_apply] at h
  exact h

/-- In the discretely modulated case, `IdelicZeta.normCharQuotientHom` induces a topological group
isomorphism `(restrictToKernel m).ker ≃ₜ* Multiplicative (ℂ ⧸ periodSubgroup _)`. -/
def kerEquivQuotientOfIsDiscreteModulated {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    (restrictToKernel m : QuasiCharacter G →* QuasiCharacter (moduleKernel m)).ker ≃ₜ*
      Multiplicative (ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) :=
  (kerEquivUnitsOfIsDiscreteModulated hd (m_discreteGen hd)).trans
    (quotientPeriodSubgroupEquivUnits (one_lt_discreteBase hd)).symm

/-- Inverse evaluation of `IdelicZeta.kerEquivQuotientOfIsDiscreteModulated` on
`Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup _)`. -/
@[simp]
theorem coe_kerEquivQuotientOfIsDiscreteModulated_symm_ofAdd_mk {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) (s : ℂ) :
    ((kerEquivQuotientOfIsDiscreteModulated hd).symm
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd))) :
      QuasiCharacter G) = normChar m s := by
  refine eq_of_mem_componentOf_of_apply_eq hd (c := 1) ?_ (by simp) (m_discreteGen hd) ?_
  · have h := ((kerEquivQuotientOfIsDiscreteModulated hd).symm
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)))).2
    rw [mem_componentOf_iff, map_one]
    exact h
  · unfold kerEquivQuotientOfIsDiscreteModulated
    rw [ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm]
    rw [kerEquivUnitsOfIsDiscreteModulated_symm_apply_gen]
    apply Units.ext
    rw [coe_quotientPeriodSubgroupEquivUnits_ofAdd_mk, coe_normChar_apply, m_discreteGen]
    have hγ_pos : 0 < ((discreteBase hd : ℝ≥0) : ℝ) :=
      coe_nnrealUnits_pos (discreteBase hd)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hγ_pos.ne'),
      ← Complex.ofReal_log hγ_pos.le, mul_comm]

/-- Forward evaluation of `IdelicZeta.kerEquivQuotientOfIsDiscreteModulated` on `normChar m s`. -/
@[simp]
theorem kerEquivQuotientOfIsDiscreteModulated_normChar {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) (s : ℂ) :
    kerEquivQuotientOfIsDiscreteModulated hd ⟨normChar m s, by
      rw [MonoidHom.mem_ker]
      exact restrictToKernel_normChar m s⟩ =
      Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) := by
  apply (kerEquivQuotientOfIsDiscreteModulated hd).symm.injective
  ext1
  simp

/-- In the discretely modulated case, each fiber `componentOf m c` is homeomorphic to `ℂˣ`. -/
def componentHomeomorphUnitsOfIsDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd)
    (c : QuasiCharacter G) : ℂˣ ≃ₜ componentOf m c :=
  (kerEquivUnitsOfIsDiscreteModulated hd hg₀).symm.toHomeomorph.trans (fiberShiftHomeomorph m c)

/-- Inverse evaluation of `IdelicZeta.componentHomeomorphUnitsOfIsDiscreteModulated`. -/
@[simp]
theorem componentHomeomorphUnitsOfIsDiscreteModulated_symm_apply {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd)
    (c : QuasiCharacter G) (c' : componentOf m c) :
    (componentHomeomorphUnitsOfIsDiscreteModulated hd hg₀ c).symm c' = (c g₀)⁻¹ * c'.1 g₀ := by
  unfold componentHomeomorphUnitsOfIsDiscreteModulated
  rfl

/-- In the discretely modulated case, each fiber `componentOf m c` is homeomorphic to
`ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)`. -/
def componentHomeomorphQuotientOfIsDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) (c : QuasiCharacter G) :
    (ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) ≃ₜ componentOf m c :=
  Homeomorph.ofAdd.trans <|
    (kerEquivQuotientOfIsDiscreteModulated hd).symm.toHomeomorph.trans (fiberShiftHomeomorph m c)

/-- Forward evaluation of `IdelicZeta.componentHomeomorphQuotientOfIsDiscreteModulated` at `[s]`. -/
@[simp]
theorem coe_componentHomeomorphQuotientOfIsDiscreteModulated_mk {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) (c : QuasiCharacter G) (s : ℂ) :
    (componentHomeomorphQuotientOfIsDiscreteModulated hd c
      (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)) : QuasiCharacter G) = c * normChar m s := by
  change (fiberShiftHomeomorph m c ((kerEquivQuotientOfIsDiscreteModulated hd).symm
    (Homeomorph.ofAdd (s : ℂ ⧸ periodSubgroup (one_lt_discreteBase hd)))) : QuasiCharacter G) =
    c * normChar m s
  rw [coe_fiberShiftHomeomorph_apply]
  exact congrArg (c * ·) (coe_kerEquivQuotientOfIsDiscreteModulated_symm_ofAdd_mk hd s)

end FiberHomeomorphisms

section ConnectedComponents

variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem continuous_normChar (m : G →ₜ* ℝ≥0ˣ) : Continuous (normChar m) := by
  rw [show normChar m = fun s : ℂ ↦ normCharHom m (Multiplicative.ofAdd s) from
    funext fun s ↦ (normCharHom_apply m (Multiplicative.ofAdd s)).symm]
  exact (normCharHom m).continuous.comp continuous_ofAdd

/-- Every fiber `componentOf m c` is path-connected. -/
theorem isPathConnected_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : IsPathConnected (componentOf m c) := by
  rw [componentOf_eq_range_mul_normChar hm c]
  exact isPathConnected_range (continuous_const.mul (continuous_normChar m))

/-- Every fiber `componentOf m c` is connected. -/
theorem isConnected_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : IsConnected (componentOf m c) :=
  (isPathConnected_componentOf hm c).isConnected

/-- The connected component of `c : QuasiCharacter G` is precisely the fiber `componentOf m c`. -/
theorem connectedComponent_eq_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : connectedComponent c = componentOf m c := by
  refine le_antisymm ?_ ?_
  · exact (isClopen_componentOf hm c).connectedComponent_subset (self_mem_componentOf m c)
  · exact (isConnected_componentOf hm c).isPreconnected.subset_connectedComponent
      (self_mem_componentOf m c)

/-- For any `c ∈ component hm ω`, the connected component of `c` equals `component hm ω`. -/
theorem connectedComponent_eq_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {ω : PontryaginDual (moduleKernel m)} {c : QuasiCharacter G} (hc : c ∈ component hm ω) :
    connectedComponent c = component hm ω := by
  rw [connectedComponent_eq_componentOf hm c, component_eq_componentOf hm hc]

/-- Each fiber `componentOf m c` is second-countable, being homeomorphic to `ℂ` or `ℂˣ`. -/
theorem secondCountableTopology_componentOf {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : SecondCountableTopology (componentOf m c) := by
  let _ : SecondCountableTopology ℂˣ := (Units.isEmbedding_val₀ (G₀ := ℂ)).secondCountableTopology
  rcases (modulated_dichotomy hm).or with hr | hd
  · exact (componentHomeomorphOfIsRealModulated hr c).symm.secondCountableTopology
  · exact (componentHomeomorphUnitsOfIsDiscreteModulated hd (m_discreteGen hd)
      c).symm.secondCountableTopology

end ConnectedComponents

section ConnectedComponentsLCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Every fiber `component hm ω` is path-connected for locally compact abelian modulated
groups. -/
theorem isPathConnected_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : IsPathConnected (component hm ω) := by
  obtain ⟨c, hc⟩ := component_nonempty hm ω
  rw [component_eq_componentOf hm hc]
  exact isPathConnected_componentOf hm c

/-- Every fiber `component hm ω` is connected for locally compact abelian modulated groups. -/
theorem isConnected_component {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) : IsConnected (component hm ω) :=
  (isPathConnected_component hm ω).isConnected

/-- The space of connected components of `QuasiCharacter G` is homeomorphic to the discrete
Pontryagin dual `PontryaginDual (moduleKernel m)`. -/
def connectedComponentsEquivPontryaginDual {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    ConnectedComponents (QuasiCharacter G) ≃ₜ PontryaginDual (moduleKernel m) :=
  let _ : DiscreteTopology (PontryaginDual (moduleKernel m)) :=
    discreteTopology_pontryaginDual_moduleKernel hm
  have hcompat : ∀ c₁ c₂ : QuasiCharacter G, connectedComponent c₁ = connectedComponent c₂ →
      restrictToKernelDual hm c₁ = restrictToKernelDual hm c₂ := fun c₁ c₂ h ↦ by
    have hmem : c₁ ∈ connectedComponent c₂ := h ▸ mem_connectedComponent
    rw [connectedComponent_eq_componentOf hm c₂, mem_componentOf_iff] at hmem
    exact (restrictToKernelDual_eq_iff hm c₁ c₂).mpr hmem
  let toFun : ConnectedComponents (QuasiCharacter G) → PontryaginDual (moduleKernel m) :=
    Quotient.lift (restrictToKernelDual hm) hcompat
  have hcont_to : Continuous toFun :=
    Continuous.quotient_lift (restrictToKernelDual hm).continuous hcompat
  have hbij : Function.Bijective toFun := by
    constructor
    · intro x y hxy
      obtain ⟨c₁, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨c₂, rfl⟩ := Quotient.mk_surjective y
      apply Quotient.sound
      change connectedComponent c₁ = connectedComponent c₂
      rw [connectedComponent_eq_componentOf hm c₁, connectedComponent_eq_componentOf hm c₂]
      ext c
      simp only [mem_componentOf_iff]
      have h12 : restrictToKernel m c₁ = restrictToKernel m c₂ :=
        (restrictToKernelDual_eq_iff hm c₁ c₂).mp hxy
      rw [h12]
    · intro ω
      obtain ⟨c, hc⟩ := restrictToKernelDual_surjective hm ω
      exact ⟨ConnectedComponents.mk c, hc⟩
  let e := Equiv.ofBijective toFun hbij
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    continuous_toFun := hcont_to
    continuous_invFun := continuous_of_discreteTopology }

/-- The space of connected components of `QuasiCharacter G` is discrete. -/
theorem discreteTopology_connectedComponents {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    DiscreteTopology (ConnectedComponents (QuasiCharacter G)) := by
  let _ : DiscreteTopology (PontryaginDual (moduleKernel m)) :=
    discreteTopology_pontryaginDual_moduleKernel hm
  exact (connectedComponentsEquivPontryaginDual hm).isEmbedding.discreteTopology

end ConnectedComponentsLCA

section ComplexManifold

open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

private def realChart {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) (c : QuasiCharacter G) :
    OpenPartialHomeomorph (QuasiCharacter G) ℂ := by
  classical
  exact
    { toFun := fun c' ↦ (componentHomeomorphOfIsRealModulated hr c).symm
        (if h : c' ∈ componentOf m c then ⟨c', h⟩ else ⟨c, self_mem_componentOf m c⟩)
      invFun := fun s ↦ c * normChar m s
      source := componentOf m c
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := fun s _ ↦ by simp [componentOf]
      left_inv' := fun c' hc' ↦ by
        split_ifs
        exact mul_normChar_componentHomeomorphOfIsRealModulated_symm hr c ⟨c', hc'⟩
      right_inv' := fun s _ ↦ by
        have hmem : c * normChar m s ∈ componentOf m c := by simp [componentOf]
        split_ifs
        exact componentHomeomorphOfIsRealModulated_symm_mul_normChar hr c s
      open_source := isOpen_componentOf hr.isModuleHom c
      open_target := isOpen_univ
      continuousOn_toFun := by
        let j : componentOf m c → ℂ := (componentHomeomorphOfIsRealModulated hr c).symm
        have hj : Continuous j := (componentHomeomorphOfIsRealModulated hr c).symm.continuous
        rw [continuousOn_iff_continuous_domRestrict]
        exact hj.congr fun ⟨c', hc'⟩ ↦ by
          rw [Set.domRestrict_apply]
          dsimp only [j]
          split_ifs
          rfl
      continuousOn_invFun := (continuous_const.mul (continuous_normChar m)).continuousOn }

private lemma realChart_symm_apply {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (c : QuasiCharacter G) (s : ℂ) : (realChart hr c).symm s = c * normChar m s :=
  rfl

private lemma realChart_apply_self {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (c : QuasiCharacter G) : realChart hr c c = 0 := by
  calc
    realChart hr c c = realChart hr c ((realChart hr c).symm 0) := by simp [realChart_symm_apply]
    _ = 0 := (realChart hr c).right_inv (Set.mem_univ 0)

private lemma realChart_trans_mem_contDiffGroupoid {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (c₁ c₂ : QuasiCharacter G) :
    (realChart hr c₁).symm.trans (realChart hr c₂) ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  classical
  by_cases hsame : restrictToKernel m c₁ = restrictToKernel m c₂
  · have hmem : c₁ ∈ componentOf m c₂ := hsame
    obtain ⟨s₀, hs₀⟩ := (mem_componentOf_iff_exists_normChar hr.isModuleHom).mp hmem
    have htrans (a b : QuasiCharacter G) (t : ℂ) (ht : a = b * normChar m t) (s : ℂ) :
        ((realChart hr a).symm.trans (realChart hr b)) s = s + t := by
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, realChart_symm_apply]
      have hmul : a * normChar m s = b * normChar m (s + t) := by
        rw [ht, normChar_add, mul_assoc, mul_comm (normChar m s) (normChar m t), ← mul_assoc]
      have hmem2 : b * normChar m (s + t) ∈ componentOf m b := by simp [componentOf]
      simp only [realChart, OpenPartialHomeomorph.coe_mk, hmul]
      split_ifs
      exact componentHomeomorphOfIsRealModulated_symm_mul_normChar hr b (s + t)
    have hs₀' : c₂ = c₁ * normChar m (-s₀) := by
      rw [hs₀, mul_assoc, ← normChar_add, add_neg_cancel, normChar_zero, mul_one]
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor <;> simp only [contDiffPregroupoid, modelWithCornersSelf_coe, Set.range_id,
      Function.id_comp, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, Set.inter_univ,
      Function.comp_id]
    · exact (contDiff_id.add contDiff_const).contDiffOn.congr fun s _ ↦ htrans c₁ c₂ s₀ hs₀ s
    · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      exact (contDiff_id.add contDiff_const).contDiffOn.congr fun s _ ↦ htrans c₂ c₁ (-s₀) hs₀' s
  · refine ContDiffGroupoid.mem_of_source_eq_empty _ (Set.eq_empty_of_forall_notMem fun s hs ↦ ?_)
    have hs1 : (realChart hr c₁).symm s ∈ componentOf m c₁ := by simp [realChart, componentOf]
    exact hsame (hs1.symm.trans hs.2)

private lemma discreteChart_im_mem {ℓ : ℝ} (hℓ : 0 < ℓ) {s : ℂ}
    (hs : s.im ∈ Set.Ioo (-Real.pi / ℓ) (Real.pi / ℓ)) :
    (s * (ℓ : ℂ)).im ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  exact ⟨(div_lt_iff₀ hℓ).mp hs.1, (lt_div_iff₀ hℓ).mp hs.2⟩

private lemma discreteChart_ratio {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c₁ c₂ : QuasiCharacter G) (s : ℂ) :
    (((c₁ * normChar m s) g₀ : ℂˣ) : ℂ) / (c₂ g₀ : ℂ) =
      ((c₁ g₀ : ℂ) / (c₂ g₀ : ℂ)) *
        Complex.exp (s * (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ)) := by
  have hγ_pos : 0 < ((discreteBase hd : ℝ≥0) : ℝ) := coe_nnrealUnits_pos (discreteBase hd)
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, coe_normChar_apply, hg₀,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hγ_pos.ne'),
    ← Complex.ofReal_log hγ_pos.le, mul_comm (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ) s]
  ring

private def discreteChart {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c : QuasiCharacter G) :
    OpenPartialHomeomorph (QuasiCharacter G) ℂ where
  toFun c' := Complex.log ((c' g₀ : ℂ) / (c g₀ : ℂ)) /
    (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ)
  invFun s := c * normChar m s
  source := componentOf m c ∩
    {c' : QuasiCharacter G | ((c' g₀ : ℂ) / (c g₀ : ℂ)) ∈ Complex.slitPlane}
  target := {s : ℂ | s.im ∈ Set.Ioo (-Real.pi / Real.log ((discreteBase hd : ℝ≥0) : ℝ))
    (Real.pi / Real.log ((discreteBase hd : ℝ≥0) : ℝ))}
  map_source' c' hc' := by
    have hℓ : 0 < Real.log ((discreteBase hd : ℝ≥0) : ℝ) := log_coe_discreteBase_pos hd
    have hmt := Complex.expOpenPartialHomeomorph.map_target' hc'.2
    change (Complex.log ((c' g₀ : ℂ) / (c g₀ : ℂ))).im ∈ Set.Ioo (-Real.pi) Real.pi at hmt
    have him : (Complex.log ((c' g₀ : ℂ) / (c g₀ : ℂ)) /
        (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ)).im =
        (Complex.log ((c' g₀ : ℂ) / (c g₀ : ℂ))).im / Real.log ((discreteBase hd : ℝ≥0) : ℝ) := by
      rw [Complex.div_ofReal_im]
    rw [Set.mem_ofPred_eq, him, Set.mem_Ioo]
    exact ⟨div_lt_div_of_pos_right hmt.1 hℓ, div_lt_div_of_pos_right hmt.2 hℓ⟩
  map_target' s hs := by
    have him := discreteChart_im_mem (log_coe_discreteBase_pos hd) hs
    have hval := discreteChart_ratio hd hg₀ c c s
    rw [div_self (c g₀).ne_zero, one_mul] at hval
    refine ⟨by simp [componentOf], ?_⟩
    rw [Set.mem_ofPred_eq, hval]
    exact Complex.expOpenPartialHomeomorph.map_source' him
  left_inv' c' hc' := by
    have hℓ : 0 < Real.log ((discreteBase hd : ℝ≥0) : ℝ) := log_coe_discreteBase_pos hd
    have hℓc : (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hℓ.ne'
    have hmem : c * normChar m (Complex.log ((c' g₀ : ℂ) / (c g₀ : ℂ)) /
        (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ)) ∈ componentOf m c := by
      simp [componentOf]
    refine eq_of_mem_componentOf_of_apply_eq hd hmem hc'.1 hg₀ ?_
    apply Units.ext
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, coe_normChar_apply, hg₀]
    have hγ_pos : 0 < ((discreteBase hd : ℝ≥0) : ℝ) := coe_nnrealUnits_pos (discreteBase hd)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hγ_pos.ne'),
      ← Complex.ofReal_log hγ_pos.le, mul_div_cancel₀ _ hℓc,
      Complex.exp_log (Complex.slitPlane_ne_zero hc'.2),
      mul_div_cancel₀ _ (c g₀).ne_zero]
  right_inv' s hs := by
    have hℓ : 0 < Real.log ((discreteBase hd : ℝ≥0) : ℝ) := log_coe_discreteBase_pos hd
    have hℓc : (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hℓ.ne'
    have him := discreteChart_im_mem hℓ hs
    have hval := discreteChart_ratio hd hg₀ c c s
    rw [div_self (c g₀).ne_zero, one_mul] at hval
    rw [hval, Complex.log_exp him.1 him.2.le, mul_div_cancel_right₀ s hℓc]
  open_source := (isOpen_componentOf hd.isModuleHom c).inter <|
    Complex.isOpen_slitPlane.preimage
      ((Units.continuous_val.comp (continuous_eval_const g₀)).div_const _)
  open_target := isOpen_Ioo.preimage Complex.continuous_im
  continuousOn_toFun := by
    refine ContinuousOn.div_const ?_ _
    exact ((Units.continuous_val.comp (continuous_eval_const g₀)).div_const _).continuousOn.clog
      fun _ hc' ↦ hc'.2
  continuousOn_invFun := (continuous_const.mul (continuous_normChar m)).continuousOn

private lemma discreteChart_symm_apply {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c : QuasiCharacter G) (s : ℂ) :
    (discreteChart hd hg₀ c).symm s = c * normChar m s :=
  rfl

private lemma discreteChart_apply_self {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c : QuasiCharacter G) :
    discreteChart hd hg₀ c c = 0 := by simp [discreteChart]

private lemma discreteChart_source_self {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c : QuasiCharacter G) :
    c ∈ (discreteChart hd hg₀ c).source := by simp [discreteChart, Complex.one_mem_slitPlane]

private lemma discreteChart_trans_contDiffOn {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c₁ c₂ : QuasiCharacter G) :
    ContDiffOn ℂ ω ((discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂))
      ((discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂)).source := by
  intro s hs
  let ℓc : ℂ := (Real.log ((discreteBase hd : ℝ≥0) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ ((c₁ g₀ : ℂ) / (c₂ g₀ : ℂ)) * Complex.exp (z * ℓc)
  have hval (z : ℂ) : g z = (((c₁ * normChar m z) g₀ : ℂˣ) : ℂ) / (c₂ g₀ : ℂ) :=
    (discreteChart_ratio hd hg₀ c₁ c₂ z).symm
  have hslit : g s ∈ Complex.slitPlane := by
    have hs2 : (((c₁ * normChar m s) g₀ : ℂˣ) : ℂ) / (c₂ g₀ : ℂ) ∈ Complex.slitPlane := hs.2.2
    rwa [hval s]
  have hcomp : ContDiffAt ℂ ω (fun z ↦ Complex.log (g z) / ℓc) s :=
    ((Complex.contDiffAt_log hslit).comp s
      (contDiffAt_const.mul (contDiffAt_id.mul contDiffAt_const).cexp)).div_const ℓc
  have hEq (z : ℂ) : ((discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂)) z =
      Complex.log (g z) / ℓc := by
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, discreteChart_symm_apply]
    change Complex.log ((((c₁ * normChar m z) g₀ : ℂˣ) : ℂ) / (c₂ g₀ : ℂ)) / ℓc =
      Complex.log (g z) / ℓc
    rw [hval z]
  refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ (hEq s)
  have hopen := ((discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂)).open_source
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs)] with z _
  exact hEq z

private lemma discreteChart_trans_mem_contDiffGroupoid {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (c₁ c₂ : QuasiCharacter G) :
    (discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂) ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor <;> simp only [contDiffPregroupoid, modelWithCornersSelf_coe, Set.range_id,
    Function.id_comp, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, Set.inter_univ,
    Function.comp_id]
  · exact discreteChart_trans_contDiffOn hd hg₀ c₁ c₂
  · have hsymm : ((discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂)).symm =
        (discreteChart hd hg₀ c₂).symm.trans (discreteChart hd hg₀ c₁) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    have htarget : ((discreteChart hd hg₀ c₁).symm.trans (discreteChart hd hg₀ c₂)).target =
        ((discreteChart hd hg₀ c₂).symm.trans (discreteChart hd hg₀ c₁)).source := by
      rw [← OpenPartialHomeomorph.symm_source, hsymm]
    rw [hsymm, htarget]
    exact discreteChart_trans_contDiffOn hd hg₀ c₂ c₁

/-- Canonical holomorphic chart on `QuasiCharacter G` centered at `c`, sending `c` to `0` and
having inverse `s ↦ c * normChar m s`. -/
def quasiCharacterChart {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    OpenPartialHomeomorph (QuasiCharacter G) ℂ := by
  classical
  exact if h : IsRealModulated m then realChart h c
  else
    let hd : IsDiscreteModulated m := ((modulated_dichotomy hm).or).resolve_left h
    discreteChart hd (m_discreteGen hd) c

/-- The inverse of `IdelicZeta.quasiCharacterChart hm c` is `s ↦ c * normChar m s`. -/
@[simp]
theorem quasiCharacterChart_symm_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) (s : ℂ) :
    (quasiCharacterChart hm c).symm s = c * normChar m s := by
  classical
  unfold quasiCharacterChart
  split_ifs <;> rfl

/-- The center `c` lies in the source of `IdelicZeta.quasiCharacterChart hm c`. -/
@[simp]
theorem mem_quasiCharacterChart_source {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : c ∈ (quasiCharacterChart hm c).source := by
  classical
  unfold quasiCharacterChart
  split_ifs with h
  · exact self_mem_componentOf m c
  · exact discreteChart_source_self _ _ c

/-- `IdelicZeta.quasiCharacterChart hm c` maps `c` to `0`. -/
@[simp]
theorem quasiCharacterChart_self {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : quasiCharacterChart hm c c = 0 := by
  classical
  unfold quasiCharacterChart
  split_ifs with h
  · exact realChart_apply_self h c
  · exact discreteChart_apply_self _ _ c

/-- `0` lies in the target of `IdelicZeta.quasiCharacterChart hm c`. -/
@[simp]
theorem zero_mem_quasiCharacterChart_target {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : (0 : ℂ) ∈ (quasiCharacterChart hm c).target := by
  rw [← quasiCharacterChart_self hm c]
  exact (quasiCharacterChart hm c).map_source (mem_quasiCharacterChart_source hm c)

/-- Canonical `ChartedSpace ℂ (QuasiCharacter G)` induced by a module homomorphism `m`. -/
@[expose, instance_reducible]
def quasiCharacterChartedSpace {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    ChartedSpace ℂ (QuasiCharacter G) where
  atlas := Set.range (quasiCharacterChart hm)
  chartAt := quasiCharacterChart hm
  mem_chart_source c := mem_quasiCharacterChart_source hm c
  chart_mem_atlas c := ⟨c, rfl⟩

/-- Under `quasiCharacterChartedSpace hm`, `chartAt ℂ c` is `quasiCharacterChart hm c`. -/
@[simp]
theorem chartAt_quasiCharacter {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    chartAt ℂ c = quasiCharacterChart hm c :=
  rfl

private lemma extChartAt_quasiCharacter_self {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    extChartAt 𝓘(ℂ) c c = 0 := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change extChartAt 𝓘(ℂ) c c = 0
  rw [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq]
  exact quasiCharacterChart_self hm c

private lemma extChartAt_quasiCharacter_symm_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) (s : ℂ) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    (extChartAt 𝓘(ℂ) c).symm s = c * normChar m s := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change (extChartAt 𝓘(ℂ) c).symm s = c * normChar m s
  rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq]
  exact quasiCharacterChart_symm_apply hm c s

/-- **Riemann surface structure on `Ω(G)`**: for every modulated group `(G, m)`, the space
`QuasiCharacter G` is a `C^ω` complex manifold modelled on `ℂ` under `quasiCharacterChartedSpace`.
-/
theorem isManifold_quasiCharacter {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change IsManifold 𝓘(ℂ) ω (QuasiCharacter G)
  refine { compatible := fun {e₁ e₂} he₁ he₂ ↦ ?_ }
  obtain ⟨c₁, rfl⟩ := he₁
  obtain ⟨c₂, rfl⟩ := he₂
  classical
  change (quasiCharacterChart hm c₁).symm.trans (quasiCharacterChart hm c₂) ∈
    contDiffGroupoid ω 𝓘(ℂ)
  unfold quasiCharacterChart
  split_ifs with h
  · exact realChart_trans_mem_contDiffGroupoid h c₁ c₂
  · exact discreteChart_trans_mem_contDiffGroupoid _ (m_discreteGen _) c₁ c₂

/-- For any `c : QuasiCharacter G`, the orbit parameterization `s ↦ c * normChar m s` is
`C^ω` holomorphic from `ℂ` into the Riemann surface `QuasiCharacter G`. -/
theorem contMDiff_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ c * normChar m s) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ c * normChar m s)
  intro s₀
  set c₀ := c * normChar m s₀
  have hcont : ContinuousAt (fun s : ℂ ↦ c * normChar m s) s₀ :=
    (continuous_const.mul (continuous_normChar m)).continuousAt
  refine contMDiffAt_iff.mpr ⟨hcont, ?_⟩
  have h0 : s₀ - s₀ ∈ (chartAt ℂ c₀).target := by
    rw [sub_self]
    exact zero_mem_quasiCharacterChart_target hm c₀
  have hnhds : (fun s : ℂ ↦ s - s₀) ⁻¹' (chartAt ℂ c₀).target ∈ nhds s₀ :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      ((chartAt ℂ c₀).open_target.mem_nhds h0)
  have heq : (fun s : ℂ ↦ extChartAt 𝓘(ℂ) c₀ (c * normChar m s)) =ᶠ[nhds s₀]
      (fun s : ℂ ↦ s - s₀) := by
    filter_upwards [hnhds] with s hs
    have hmul : c * normChar m s = (chartAt ℂ c₀).symm (s - s₀) := by
      rw [show (chartAt ℂ c₀).symm (s - s₀) = c₀ * normChar m (s - s₀) from
        quasiCharacterChart_symm_apply hm c₀ (s - s₀)]
      simp only [c₀, mul_assoc, ← normChar_add, add_sub_cancel]
    rw [hmul, extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq]
    exact (chartAt ℂ c₀).right_inv hs
  have heq' : (extChartAt 𝓘(ℂ) c₀ ∘ (fun s : ℂ ↦ c * normChar m s) ∘
      (extChartAt 𝓘(ℂ) s₀).symm) =ᶠ[nhdsWithin (extChartAt 𝓘(ℂ) s₀ s₀) (Set.range 𝓘(ℂ))]
      (fun s : ℂ ↦ s - s₀) := by
    rw [extChartAt_model_space_eq_id]
    exact heq.filter_mono nhdsWithin_le_nhds
  refine (contDiffAt_id.sub contDiffAt_const).contDiffWithinAt.congr_of_eventuallyEq heq' ?_
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, sub_self,
    extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe]
  exact quasiCharacterChart_self hm c₀

/-- For any `c : QuasiCharacter G`, the orbit parameterization `s ↦ c * normChar m s` is complex
manifold differentiable into `QuasiCharacter G`. -/
theorem mdifferentiable_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun s : ℂ ↦ c * normChar m s) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ c * normChar m s) := contMDiff_mul_normChar hm c
  exact h.mdifferentiable (by simp)

/-- A map `f : QuasiCharacter G → E` into a complex normed space is `C^n` at `c` with respect
to the Riemann surface atlas if and only if `s ↦ f (c * normChar m s)` is `C^n` at `0 : ℂ`. -/
theorem contMDiffAt_quasiCharacter_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : WithTop ℕ∞}
    {f : QuasiCharacter G → E} {c : QuasiCharacter G} :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) n f c ↔ ContDiffAt ℂ n (fun s : ℂ ↦ f (c * normChar m s)) 0 := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) n f c ↔ _
  rw [TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm,
    extChartAt_quasiCharacter_self hm c,
    show f ∘ (extChartAt 𝓘(ℂ) c).symm = fun s : ℂ ↦ f (c * normChar m s) from
      funext fun s ↦ congrArg f (extChartAt_quasiCharacter_symm_apply hm c s)]

/-- A map `f : QuasiCharacter G → E` into a complex normed space is complex differentiable at
`c` if and only if `s ↦ f (c * normChar m s)` is complex differentiable at `0 : ℂ`. -/
theorem mdifferentiableAt_quasiCharacter_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : QuasiCharacter G → E} {c : QuasiCharacter G} :
    let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f c ↔
      DifferentiableAt ℂ (fun s : ℂ ↦ f (c * normChar m s)) 0 := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := quasiCharacterChartedSpace hm
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f c ↔ _
  rw [TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm,
    extChartAt_quasiCharacter_self hm c,
    show f ∘ (extChartAt 𝓘(ℂ) c).symm = fun s : ℂ ↦ f (c * normChar m s) from
      funext fun s ↦ congrArg f (extChartAt_quasiCharacter_symm_apply hm c s)]

end ComplexManifold

end IdelicZeta
