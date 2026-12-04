module

public import PaperLib.Geometry.Complex.AlmostComplexHermitian
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Hom

/-!
# Intrinsic Levi Pairing, Strongly Pseudoconvex Domains, and Parametric Stability

This module develops the intrinsic `dd^c_J ρ(v, J v)` Levi pairing for `C²` functions `ρ : X → ℝ`
and `C¹` almost complex fields `J` on smooth manifolds, defines `J`-plurisubharmonic and strongly
`J`-plurisubharmonic functions, exhaustion functions, and strongly `J`-pseudoconvex domains with
`C^k` boundary, and proves the parametric openness of strong `J_t`-plurisubharmonicity on compact
and relatively compact subsets for `C^{0,1}` families `{J_t}_{t ∈ T}`.

## Main declarations

* `AlmostComplexGeometry.IsRelativelyCompact`, `AlmostComplexGeometry.IsExhaustionFunction`:
  relative compactness `U Subset V` and continuous exhaustion functions.
* `AlmostComplexGeometry.dcOneFormModel`, `AlmostComplexGeometry.extDerivOneForm`,
  `AlmostComplexGeometry.leviModelPairing`, `AlmostComplexGeometry.leviPairing`: intrinsic Levi
  pairing `(dd^c_J ρ)_y(v, J_y v)` and its chart-invariance theorem
  `AlmostComplexGeometry.leviPairing_eq_inChart`.
* `AlmostComplexGeometry.IsJPlurisubharmonicOn`,
  `AlmostComplexGeometry.IsStronglyJPlurisubharmonicOn`,
  `AlmostComplexGeometry.HasCkBoundary`, `AlmostComplexGeometry.IsStronglyJPseudoconvexDomain`:
  weak/strong `J`-plurisubharmonicity and strongly `J`-pseudoconvex domains.
* `AlmostComplexGeometry.exists_nhds_stronglyJPlurisubharmonic_of_isCompact`,
  `AlmostComplexGeometry.exists_nhds_stronglyJPlurisubharmonic_of_relCompact`: parametric stability
  of strong `J_t`-plurisubharmonicity under `C^{0,1}` deformations of `J_{t₀}`.
-/

@[expose] public section

namespace AlmostComplexGeometry

open Bundle Filter Function IsManifold Metric Set Topology
open scoped Bundle ContDiff Manifold

section LeviFormAndParametricPositivity

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Relative compactness `U Subset V`: `closure U ⊆ V` and `IsCompact (closure U)`. -/
def IsRelativelyCompact {Y : Type*} [TopologicalSpace Y] (U V : Set Y) : Prop :=
  closure U ⊆ V ∧ IsCompact (closure U)

/-- Definitional unfolding of `IsRelativelyCompact`. -/
theorem isRelativelyCompact_def {Y : Type*} [TopologicalSpace Y] (U V : Set Y) :
    IsRelativelyCompact U V ↔ closure U ⊆ V ∧ IsCompact (closure U) :=
  Iff.rfl

/-- Continuous exhaustion function `ρ : Y → ℝ`: `ρ` is continuous and every sublevel set
`{y | ρ y ≤ c}` is compact. -/
def IsExhaustionFunction {Y : Type*} [TopologicalSpace Y] (ρ : Y → ℝ) : Prop :=
  Continuous ρ ∧ ∀ c : ℝ, IsCompact {y : Y | ρ y ≤ c}

/-- Definitional unfolding of `IsExhaustionFunction`. -/
theorem isExhaustionFunction_def {Y : Type*} [TopologicalSpace Y] (ρ : Y → ℝ) :
    IsExhaustionFunction ρ ↔ Continuous ρ ∧ ∀ c : ℝ, IsCompact {y : Y | ρ y ≤ c} :=
  Iff.rfl

/-- A domain `D ⊆ X` has *boundary of class `C^k`* (`k ≥ 1`) if there exists an open neighborhood
`U` of `closure D` and a `C^k` defining function `ρ : X → ℝ` on `U` such that `D = {x ∈ U | ρ x <
0}`, `frontier D = {x ∈ U | ρ x = 0}`, and `mfderiv ρ x ≠ 0` along `frontier D`. -/
def HasCkBoundary (k : ℕ∞) (D : Set X) : Prop :=
  IsOpen D ∧ ∃ (U : Set X) (ρ : X → ℝ),
    IsOpen U ∧ closure D ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (k : ℕ∞ω) ρ U ∧
      D = {x ∈ U | ρ x < 0} ∧ frontier D = {x ∈ U | ρ x = 0} ∧
      ∀ x ∈ frontier D, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ρ x ≠ 0

/-- Definitional unfolding of `HasCkBoundary`. -/
theorem hasCkBoundary_def (k : ℕ∞) (D : Set X) :
    HasCkBoundary (E := E) k D ↔
      IsOpen D ∧ ∃ (U : Set X) (ρ : X → ℝ),
        IsOpen U ∧ closure D ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (k : ℕ∞ω) ρ U ∧
          D = {x ∈ U | ρ x < 0} ∧ frontier D = {x ∈ U | ρ x = 0} ∧
          ∀ x ∈ frontier D, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ρ x ≠ 0 :=
  Iff.rfl

/-- Model-space `d^c_A f` 1-form `- (df_z) ∘ A(z)` on `E`. -/
noncomputable def dcOneFormModel (A : E → (E →L[ℝ] E)) (f : E → ℝ) (z : E) : E →L[ℝ] ℝ :=
  -(fderiv ℝ f z).comp (A z)

/-- Pointwise evaluation of `dcOneFormModel`. -/
@[simp]
theorem dcOneFormModel_apply (A : E → (E →L[ℝ] E)) (f : E → ℝ) (z v : E) :
    dcOneFormModel A f z v = -fderiv ℝ f z (A z v) :=
  rfl

/-- Exterior derivative `(dβ)_z(ξ, η) = D(w ↦ β(w)(η))_z(ξ) - D(w ↦ β(w)(ξ))_z(η)` of a 1-form
`β : E → (E →L[ℝ] ℝ)` on `E`. -/
noncomputable def extDerivOneForm (β : E → (E →L[ℝ] ℝ)) (z ξ η : E) : ℝ :=
  fderiv ℝ (fun w ↦ β w η) z ξ - fderiv ℝ (fun w ↦ β w ξ) z η

/-- Pointwise evaluation of `extDerivOneForm`. -/
@[simp]
theorem extDerivOneForm_apply (β : E → (E →L[ℝ] ℝ)) (z ξ η : E) :
    extDerivOneForm β z ξ η = fderiv ℝ (fun w ↦ β w η) z ξ - fderiv ℝ (fun w ↦ β w ξ) z η :=
  rfl

/-- Model-space Levi pairing `(dd^c_A f)_z(ξ, A(z) ξ)` on `E`. -/
noncomputable def leviModelPairing (A : E → (E →L[ℝ] E)) (f : E → ℝ) (z ξ : E) : ℝ :=
  extDerivOneForm (dcOneFormModel A f) z ξ (A z ξ)

/-- Explicit second-derivative formula for the model Levi pairing. -/
private noncomputable def leviExplicit (A : E → (E →L[ℝ] E)) (f : E → ℝ) (z ξ : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) z ξ ξ + fderiv ℝ (fderiv ℝ f) z (A z ξ) (A z ξ) +
    fderiv ℝ f z (fderiv ℝ A z (A z ξ) ξ - fderiv ℝ A z ξ (A z ξ))

/-- Explicit second-derivative formula for `leviModelPairing` when `f` is `C²` at `z`, `A` is
differentiable at `z`, and `A z (A z ξ) = -ξ`. -/
theorem leviModelPairing_eq {A : E → (E →L[ℝ] E)} {f : E → ℝ} {z ξ : E}
    (hf : ContDiffAt ℝ 2 f z) (hA : DifferentiableAt ℝ A z) (hsq : A z (A z ξ) = -ξ) :
    leviModelPairing A f z ξ =
      fderiv ℝ (fderiv ℝ f) z ξ ξ + fderiv ℝ (fderiv ℝ f) z (A z ξ) (A z ξ) +
        fderiv ℝ f z (fderiv ℝ A z (A z ξ) ξ - fderiv ℝ A z ξ (A z ξ)) := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm : ∀ u v : E,
      fderiv ℝ (fun w ↦ dcOneFormModel A f w v) z u =
        -(fderiv ℝ f z (fderiv ℝ A z u v) + fderiv ℝ (fderiv ℝ f) z u (A z v)) := by
    intro u v
    have hAv : HasFDerivAt (fun w ↦ A w v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ A z)) z :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hA.hasFDerivAt
    have happ := hf1.hasFDerivAt.clm_apply hAv
    have hfun : (fun w ↦ dcOneFormModel A f w v) = -(fun w ↦ fderiv ℝ f w (A w v)) := by
      ext w
      simp [dcOneFormModel]
    rw [hfun, fderiv_neg, happ.fderiv]
    simp [add_comm]
  have h1 := hterm ξ (A z ξ)
  rw [hsq] at h1
  have h2 := hterm (A z ξ) ξ
  rw [leviModelPairing, extDerivOneForm, h1, h2, map_neg, map_sub]
  ring

private lemma leviModelPairing_eq_leviExplicit {A : E → (E →L[ℝ] E)} {f : E → ℝ} {z ξ : E}
    (hf : ContDiffAt ℝ 2 f z) (hA : DifferentiableAt ℝ A z) (hsq : A z (A z ξ) = -ξ) :
    leviModelPairing A f z ξ = leviExplicit A f z ξ :=
  leviModelPairing_eq hf hA hsq

private lemma continuousOn_leviExplicit {T : Type*} [TopologicalSpace T]
    {W₀ : Set E} {A : T → E → (E →L[ℝ] E)} {f : E → ℝ}
    (hA : ContinuousOn (fun p : T × E ↦ A p.1 p.2) (Set.univ ×ˢ W₀))
    (hdA : ContinuousOn (fun p : T × E ↦ fderiv ℝ (A p.1) p.2) (Set.univ ×ˢ W₀))
    (hdf : ContinuousOn (fderiv ℝ f) W₀)
    (hd2f : ContinuousOn (fderiv ℝ (fderiv ℝ f)) W₀) :
    ContinuousOn (fun q : T × (E × E) ↦ leviExplicit (A q.1) f q.2.1 q.2.2)
      (Set.univ ×ˢ (W₀ ×ˢ Set.univ)) := by
  let dom : Set (T × (E × E)) := Set.univ ×ˢ (W₀ ×ˢ Set.univ)
  have hz : ContinuousOn (fun q : T × (E × E) ↦ q.2.1) dom :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hξ : ContinuousOn (fun q : T × (E × E) ↦ q.2.2) dom :=
    continuous_snd.comp_continuousOn continuousOn_snd
  have htz : ContinuousOn (fun q : T × (E × E) ↦ (q.1, q.2.1)) dom :=
    continuousOn_fst.prodMk hz
  have hmaps_tz : MapsTo (fun q : T × (E × E) ↦ (q.1, q.2.1)) dom (Set.univ ×ˢ W₀) :=
    fun _ hq ↦ ⟨trivial, hq.2.1⟩
  have hmaps_z : MapsTo (fun q : T × (E × E) ↦ q.2.1) dom W₀ := fun _ hq ↦ hq.2.1
  have hAq : ContinuousOn (fun q : T × (E × E) ↦ A q.1 q.2.1) dom :=
    hA.comp htz hmaps_tz
  have hdAq : ContinuousOn (fun q : T × (E × E) ↦ fderiv ℝ (A q.1) q.2.1) dom :=
    hdA.comp htz hmaps_tz
  have hdfq : ContinuousOn (fun q : T × (E × E) ↦ fderiv ℝ f q.2.1) dom :=
    hdf.comp hz hmaps_z
  have hd2fq : ContinuousOn (fun q : T × (E × E) ↦ fderiv ℝ (fderiv ℝ f) q.2.1) dom :=
    hd2f.comp hz hmaps_z
  have hAξ : ContinuousOn (fun q : T × (E × E) ↦ A q.1 q.2.1 q.2.2) dom :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hAq.prodMk hξ)
  have ht1 : ContinuousOn (fun q : T × (E × E) ↦ fderiv ℝ (fderiv ℝ f) q.2.1 q.2.2 q.2.2) dom :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((isBoundedBilinearMap_apply.continuous.comp_continuousOn (hd2fq.prodMk hξ)).prodMk hξ)
  have ht2 : ContinuousOn
      (fun q : T × (E × E) ↦ fderiv ℝ (fderiv ℝ f) q.2.1 (A q.1 q.2.1 q.2.2) (A q.1 q.2.1 q.2.2))
      dom :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((isBoundedBilinearMap_apply.continuous.comp_continuousOn (hd2fq.prodMk hAξ)).prodMk hAξ)
  have hdA1 : ContinuousOn
      (fun q : T × (E × E) ↦ fderiv ℝ (A q.1) q.2.1 (A q.1 q.2.1 q.2.2) q.2.2) dom :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((isBoundedBilinearMap_apply.continuous.comp_continuousOn (hdAq.prodMk hAξ)).prodMk hξ)
  have hdA2 : ContinuousOn
      (fun q : T × (E × E) ↦ fderiv ℝ (A q.1) q.2.1 q.2.2 (A q.1 q.2.1 q.2.2)) dom :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((isBoundedBilinearMap_apply.continuous.comp_continuousOn (hdAq.prodMk hξ)).prodMk hAξ)
  have ht3 : ContinuousOn
      (fun q : T × (E × E) ↦
        fderiv ℝ f q.2.1
          (fderiv ℝ (A q.1) q.2.1 (A q.1 q.2.1 q.2.2) q.2.2 -
            fderiv ℝ (A q.1) q.2.1 q.2.2 (A q.1 q.2.1 q.2.2)))
      dom :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hdfq.prodMk (hdA1.sub hdA2))
  exact (ht1.add ht2).add ht3

/-- Pullback invariance of `extDerivOneForm` along a `C²` map `φ : E → E`. -/
theorem extDerivOneForm_pullback {β₁ β₂ : E → (E →L[ℝ] ℝ)} {φ : E → E} {z : E}
    (hφ : ContDiffAt ℝ 2 φ z) (hβ₂ : DifferentiableAt ℝ β₂ (φ z))
    (hpull : β₁ =ᶠ[𝓝 z] fun w ↦ (β₂ (φ w)).comp (fderiv ℝ φ w)) (ξ η : E) :
    extDerivOneForm β₁ z ξ η =
      extDerivOneForm β₂ (φ z) (fderiv ℝ φ z ξ) (fderiv ℝ φ z η) := by
  have hφ0 : DifferentiableAt ℝ φ z := hφ.differentiableAt (by simp)
  have hφ1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm₁ : ∀ u v : E,
      fderiv ℝ (fun w ↦ β₁ w v) z u =
        (fderiv ℝ β₂ (φ z) (fderiv ℝ φ z u)) (fderiv ℝ φ z v) +
          β₂ (φ z) (fderiv ℝ (fderiv ℝ φ) z u v) := by
    intro u v
    have hev : (fun w ↦ β₁ w v) =ᶠ[𝓝 z] fun w ↦ β₂ (φ w) (fderiv ℝ φ w v) :=
      hpull.mono fun w hw ↦ by simp [hw]
    have hcompβ : HasFDerivAt (fun w ↦ β₂ (φ w)) ((fderiv ℝ β₂ (φ z)).comp (fderiv ℝ φ z)) z :=
      hβ₂.hasFDerivAt.comp z hφ0.hasFDerivAt
    have hcompφ : HasFDerivAt (fun w ↦ fderiv ℝ φ w v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ φ) z)) z :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hφ1.hasFDerivAt
    rw [hev.fderiv_eq, (hcompβ.clm_apply hcompφ).fderiv]
    simp [add_comm]
  have hterm₂ : ∀ u v : E,
      fderiv ℝ (fun w ↦ β₂ w v) (φ z) u = (fderiv ℝ β₂ (φ z) u) v := by
    intro u v
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (φ z) hβ₂.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h u
  rw [extDerivOneForm, extDerivOneForm, hterm₁ ξ η, hterm₁ η ξ, hterm₂, hterm₂,
    (hφ.isSymmSndFDerivAt (by simp)).eq ξ η]
  ring

/-- Quadratic scaling of `leviModelPairing`: `leviModelPairing A f z (r • ξ) = r² *
leviModelPairing A f z ξ`. -/
theorem leviModelPairing_smul {A : E → (E →L[ℝ] E)} {f : E → ℝ} {z ξ : E}
    (hf : ContDiffAt ℝ 2 f z) (hA : DifferentiableAt ℝ A z) (hsq : A z (A z ξ) = -ξ) (r : ℝ) :
    leviModelPairing A f z (r • ξ) = r ^ 2 * leviModelPairing A f z ξ := by
  have hsq_r : A z (A z (r • ξ)) = -(r • ξ) := by
    rw [map_smul, map_smul, hsq, smul_neg]
  rw [leviModelPairing_eq hf hA hsq_r, leviModelPairing_eq hf hA hsq]
  simp only [map_smul, smul_apply, smul_smul, ← sq, ← smul_sub, smul_eq_mul]
  ring

variable [IsManifold 𝓘(ℝ, E) ∞ X]

private lemma contDiffOn_inChart_of_isCrOn {V : Set X} (hV : IsOpen V)
    {J : AlmostComplexField 𝓘(ℝ, E) X} {r : ℕ∞} (hJ : IsCrOn 𝓘(ℝ, E) r V J) (x₀ : X) :
    ContDiffOn ℝ (r : ℕ∞ω) (J.inChart x₀)
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' V) := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hdom_open : IsOpen (e.baseSet ∩ V) := e.open_baseSet.inter hV
  have hsec := (e.continuousLinearMap (RingHom.id ℝ) e).contMDiffOn_section_iff
    (IB := 𝓘(ℝ, E)) (n := (r : ℕ∞ω)) (s := fun x ↦ J.toEnd x) hdom_open
    (fun _ hx ↦ ⟨hx.1, hx.1⟩)
  have hcoord : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (r : ℕ∞ω)
      (fun q : X ↦ ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E
        (TangentSpace 𝓘(ℝ, E)) x₀ q x₀ q (J.toEnd q)) (e.baseSet ∩ V) := by
    refine (hsec.mp (hJ.mono inter_subset_right)).congr fun q _ ↦ ?_
    ext w
    rw [ContinuousLinearMap.inCoordinates]
    rfl
  have he₀_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) (r : ℕ∞ω) (chartAt E x₀).symm
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' V) :=
    ContMDiffOn.of_le ((contMDiffOn_chart_symm (x := x₀)).mono inter_subset_left)
      (WithTop.coe_le_coe.mpr (le_top : r ≤ ⊤))
  have hmaps : MapsTo (chartAt E x₀).symm
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' V) (e.baseSet ∩ V) := by
    intro z hz
    refine ⟨?_, hz.2⟩
    exact TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := 𝓘(ℝ, E))
      (by simpa using hz.1)
  refine (contMDiffOn_iff_contDiffOn.mp (hcoord.comp he₀_symm hmaps)).congr fun z _ ↦ ?_
  rw [AlmostComplexField.inChart_def]
  rfl

/-- Intrinsic Levi pairing `⟨dd^c_J ρ(y), v ∧ J_y v⟩` of a function `ρ : X → ℝ` at `y : X` along a
tangent vector `v : TangentSpace 𝓘(ℝ, E) y` on a smooth manifold `X`. -/
noncomputable def leviPairing (J : AlmostComplexField 𝓘(ℝ, E) X) (ρ : X → ℝ) (y : X)
    (v : TangentSpace 𝓘(ℝ, E) y) : ℝ :=
  leviModelPairing (J.inChart y) (ρ ∘ (chartAt E y).symm) (chartAt E y y)
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearMapAt ℝ y v)

/-- Definitional unfolding of `leviPairing`. -/
theorem leviPairing_def (J : AlmostComplexField 𝓘(ℝ, E) X) (ρ : X → ℝ) (y : X)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    leviPairing J ρ y v =
      leviModelPairing (J.inChart y) (ρ ∘ (chartAt E y).symm) (chartAt E y y)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearMapAt ℝ y v) :=
  rfl

private lemma fderiv_chart_transition_apply {x₀ y : X} {w : E}
    (hw_tgt : w ∈ (chartAt E x₀).target)
    (hq_e₁ : (chartAt E x₀).symm w ∈ (chartAt E y).source) (u : E) :
    fderiv ℝ (chartAt E y ∘ (chartAt E x₀).symm) w u =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearMapAt ℝ
        ((chartAt E x₀).symm w)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
          ((chartAt E x₀).symm w) u) := by
  set q : X := (chartAt E x₀).symm w
  have hq_e₀ : q ∈ (chartAt E x₀).source := (chartAt E x₀).map_target hw_tgt
  have _ : IsManifold 𝓘(ℝ, E) 1 X :=
    .of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hin := DFunLike.congr_fun
    (VectorBundleCore.inCoordinates_eq (tangentBundleCore 𝓘(ℝ, E) X)
      (tangentBundleCore 𝓘(ℝ, E) X) (ContinuousLinearMap.id ℝ E) hq_e₀ hq_e₁) u
  have hlhs : ContinuousLinearMap.inCoordinates E (tangentBundleCore 𝓘(ℝ, E) X).Fiber E
      (tangentBundleCore 𝓘(ℝ, E) X).Fiber x₀ q y q (ContinuousLinearMap.id ℝ E) u =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearMapAt ℝ q
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ q u) :=
    rfl
  rw [← hlhs, hin]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    tangentBundleCore_indexAt]
  rw [(tangentBundleCore 𝓘(ℝ, E) X).coordChange_comp (achart E x₀) (achart E q) (achart E y) q
    ⟨⟨hq_e₀, mem_chart_source E q⟩, hq_e₁⟩ u, tangentBundleCore_coordChange_achart]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ,
    Function.comp_id, Function.id_comp]
  rw [(chartAt E x₀).right_inv hw_tgt]

/-- Chart-invariance of `leviPairing`: for any chart center `x₀ : X` whose chart domain contains
`y`, `leviPairing J ρ y v` agrees with `leviModelPairing (J.inChart x₀) (ρ ∘ (chartAt E x₀).symm)`
evaluated at `chartAt E x₀ y` and the `x₀`-trivialization coordinate of `v`. -/
theorem leviPairing_eq_inChart {J : AlmostComplexField 𝓘(ℝ, E) X} {ρ : X → ℝ} {x₀ y : X}
    (hy : y ∈ (chartAt E x₀).source) (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ y)
    (hJ : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) 1 J.totalSection y)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    leviPairing J ρ y v =
      leviModelPairing (J.inChart x₀) (ρ ∘ (chartAt E x₀).symm)
        (chartAt E x₀ y)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ y v) := by
  have _ : IsManifold 𝓘(ℝ, E) 1 X :=
    .of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  set e₀ := chartAt E x₀
  set e₁ := chartAt E y
  set tr₀ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  set tr₁ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y
  set z₀ : E := e₀ y
  have hz₀_tgt : z₀ ∈ e₀.target := e₀.map_source hy
  have hy_e₁ : y ∈ e₁.source := mem_chart_source E y
  have he₀_symm_z₀ : e₀.symm z₀ = y := e₀.left_inv hy
  set φ : E → E := e₁ ∘ e₀.symm
  have hφ_z₀ : φ z₀ = e₁ y := by simp [φ, he₀_symm_z₀]
  have hφ_smooth : ContDiffAt ℝ ∞ φ z₀ := by
    have he₀s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₀.symm z₀ :=
      (contMDiffOn_chart_symm (x := x₀)).contMDiffAt (e₀.open_target.mem_nhds hz₀_tgt)
    have he₁c : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁ (e₀.symm z₀) := by
      rw [he₀_symm_z₀]
      exact (contMDiffOn_chart (x := y)).contMDiffAt (e₁.open_source.mem_nhds hy_e₁)
    exact contMDiffAt_iff_contDiffAt.mp (he₁c.comp z₀ he₀s)
  have hφ_c2 : ContDiffAt ℝ 2 φ z₀ :=
    hφ_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hρ₁_c2 : ContDiffAt ℝ 2 (ρ ∘ e₁.symm) (e₁ y) := by
    have he₁_symm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e₁.symm (e₁ y) :=
      ((contMDiffOn_chart_symm (x := y)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hy_e₁))).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hρ' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ (e₁.symm (e₁ y)) := by
      rwa [e₁.left_inv hy_e₁]
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (ρ ∘ e₁.symm) (e₁ y) := hρ'.comp (e₁ y) he₁_symm
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hJ₁_c1 : ContDiffAt ℝ 1 (J.inChart y) (e₁ y) := by
    rcases (contMDiffAt_iff_contMDiffOn_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp hJ with
      ⟨UJ, hUJ_nhds, hUJ_on⟩
    rcases _root_.mem_nhds_iff.mp hUJ_nhds with ⟨VJ, hVJ_sub, hVJ_open, hyVJ⟩
    have hc1_on := contDiffOn_inChart_of_isCrOn hVJ_open (r := 1) (hUJ_on.mono hVJ_sub) y
    have hmem_nhds : e₁.target ∩ e₁.symm ⁻¹' VJ ∈ 𝓝 (e₁ y) :=
      (e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hVJ_open).mem_nhds
        ⟨e₁.map_source hy_e₁, by simpa [e₁.left_inv hy_e₁] using hyVJ⟩
    exact hc1_on.contDiffAt hmem_nhds
  have hβ₂_diff : DifferentiableAt ℝ (dcOneFormModel (J.inChart y) (ρ ∘ e₁.symm)) (φ z₀) := by
    rw [hφ_z₀]
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (ρ ∘ e₁.symm)) (e₁ y) :=
      (hρ₁_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hJ1 : DifferentiableAt ℝ (J.inChart y) (e₁ y) := hJ₁_c1.differentiableAt one_ne_zero
    exact (hf1.clm_comp hJ1).neg
  have hconj : ∀ w, w ∈ e₀.target → e₀.symm w ∈ e₁.source → ∀ u : E,
      fderiv ℝ φ w (J.inChart x₀ w u) = J.inChart y (φ w) (fderiv ℝ φ w u) := by
    intro w hw_tgt hq_e₁ u
    set q : X := e₀.symm w
    have hq_e₀ : q ∈ tr₀.baseSet := e₀.map_target hw_tgt
    have hq_tr₁ : q ∈ tr₁.baseSet := hq_e₁
    have he₁_symm_fw : e₁.symm (φ w) = q := e₁.left_inv hq_e₁
    have hin₀ : J.inChart x₀ w u = tr₀.continuousLinearMapAt ℝ q (J q (tr₀.symmL ℝ q u)) := by
      rw [AlmostComplexField.inChart_def, ContinuousLinearMap.inCoordinates]
      rfl
    have hin₁ : ∀ a : E,
        J.inChart y (φ w) a = tr₁.continuousLinearMapAt ℝ q (J q (tr₁.symmL ℝ q a)) := by
      intro a
      rw [AlmostComplexField.inChart_def, ContinuousLinearMap.inCoordinates]
      change tr₁.continuousLinearMapAt ℝ (e₁.symm (φ w))
          (J (e₁.symm (φ w)) (tr₁.symmL ℝ (e₁.symm (φ w)) a)) =
        tr₁.continuousLinearMapAt ℝ q (J q (tr₁.symmL ℝ q a))
      rw [he₁_symm_fw]
    rw [fderiv_chart_transition_apply hw_tgt hq_e₁ (J.inChart x₀ w u), hin₀,
      tr₀.symmL_continuousLinearMapAt hq_e₀,
      fderiv_chart_transition_apply hw_tgt hq_e₁ u, hin₁,
      tr₁.symmL_continuousLinearMapAt hq_tr₁]
  have hρ₁_diff_nhds : ∀ᶠ z₁ in 𝓝 (e₁ y), DifferentiableAt ℝ (ρ ∘ e₁.symm) z₁ := by
    rcases hρ₁_c2.contDiffOn (m := 2) le_rfl (by simp) with ⟨U₁, hU₁_nhds, hU₁_c2⟩
    rcases _root_.mem_nhds_iff.mp hU₁_nhds with ⟨V₁, hV₁_sub, hV₁_open, hyV₁⟩
    filter_upwards [hV₁_open.mem_nhds hyV₁] with z₁ hz₁
    exact ((hU₁_c2.mono hV₁_sub).contDiffAt (hV₁_open.mem_nhds hz₁)).differentiableAt two_ne_zero
  have hφ_diff_nhds : ∀ᶠ w in 𝓝 z₀, DifferentiableAt ℝ φ w := by
    rcases hφ_c2.contDiffOn (m := 2) le_rfl (by simp) with ⟨Uφ, hUφ_nhds, hUφ_c2⟩
    rcases _root_.mem_nhds_iff.mp hUφ_nhds with ⟨Vφ, hVφ_sub, hVφ_open, hzVφ⟩
    filter_upwards [hVφ_open.mem_nhds hzVφ] with w hw
    exact ((hUφ_c2.mono hVφ_sub).contDiffAt (hVφ_open.mem_nhds hw)).differentiableAt two_ne_zero
  have hdom_open : IsOpen (e₀.target ∩ e₀.symm ⁻¹' e₁.source) :=
    e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e₁.open_source
  have hz₀_e₁ : (chartAt E x₀).symm z₀ ∈ (chartAt E y).source := by
    change e₀.symm z₀ ∈ e₁.source
    rw [he₀_symm_z₀]
    exact hy_e₁
  have hz₀_dom : z₀ ∈ e₀.target ∩ e₀.symm ⁻¹' e₁.source := ⟨hz₀_tgt, hz₀_e₁⟩
  have hφ_ρ₁_nhds : ∀ᶠ w in 𝓝 z₀, DifferentiableAt ℝ (ρ ∘ e₁.symm) (φ w) :=
    hφ_c2.continuousAt.eventually (by simpa [hφ_z₀] using hρ₁_diff_nhds)
  have hpull : dcOneFormModel (J.inChart x₀) (ρ ∘ e₀.symm) =ᶠ[𝓝 z₀]
      fun w ↦ (dcOneFormModel (J.inChart y) (ρ ∘ e₁.symm) (φ w)).comp (fderiv ℝ φ w) := by
    filter_upwards [hdom_open.mem_nhds hz₀_dom, hφ_diff_nhds, hφ_ρ₁_nhds] with
      w ⟨hw_tgt, hq_e₁⟩ hφ_w hρ₁_fw
    have hev_ρ : (ρ ∘ e₀.symm) =ᶠ[𝓝 w] (ρ ∘ e₁.symm) ∘ φ := by
      filter_upwards [hdom_open.mem_nhds ⟨hw_tgt, hq_e₁⟩] with w' ⟨_, hq'_e₁⟩
      simp [φ, e₁.left_inv hq'_e₁]
    have hdf₀ : fderiv ℝ (ρ ∘ e₀.symm) w = (fderiv ℝ (ρ ∘ e₁.symm) (φ w)).comp (fderiv ℝ φ w) := by
      rw [hev_ρ.fderiv_eq]
      exact fderiv_comp w hρ₁_fw hφ_w
    ext u
    simp only [dcOneFormModel, neg_apply, ContinuousLinearMap.comp_apply, hdf₀,
      hconj w hw_tgt hq_e₁ u]
  let ξ₀ : E := tr₀.continuousLinearMapAt ℝ y v
  have hcomp_ξ : fderiv ℝ φ z₀ ξ₀ = tr₁.continuousLinearMapAt ℝ y v := by
    rw [fderiv_chart_transition_apply hz₀_tgt hz₀_e₁ ξ₀]
    change tr₁.continuousLinearMapAt ℝ (e₀.symm z₀) (tr₀.symmL ℝ (e₀.symm z₀) ξ₀) =
      tr₁.continuousLinearMapAt ℝ y v
    rw [he₀_symm_z₀, tr₀.symmL_continuousLinearMapAt hy]
  have hcomp_η : fderiv ℝ φ z₀ (J.inChart x₀ z₀ ξ₀) =
      J.inChart y (e₁ y) (tr₁.continuousLinearMapAt ℝ y v) := by
    rw [hconj z₀ hz₀_tgt hz₀_e₁ ξ₀, hφ_z₀, hcomp_ξ]
  have hmain := extDerivOneForm_pullback hφ_c2 hβ₂_diff hpull ξ₀ (J.inChart x₀ z₀ ξ₀)
  rw [leviPairing_def, leviModelPairing, leviModelPairing, ← hcomp_η, ← hcomp_ξ, ← hφ_z₀]
  exact hmain.symm

/-- A function `ρ : X → ℝ` is *`J$-plurisubharmonic* on `S ⊆ X` if `leviPairing J ρ y v ≥ 0` for all
`y ∈ S` and `v : TangentSpace 𝓘(ℝ, E) y`. -/
def IsJPlurisubharmonicOn (J : AlmostComplexField 𝓘(ℝ, E) X) (ρ : X → ℝ) (S : Set X) : Prop :=
  ∀ y ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) y, 0 ≤ leviPairing J ρ y v

/-- Definitional unfolding of `IsJPlurisubharmonicOn`. -/
theorem isJPlurisubharmonicOn_def (J : AlmostComplexField 𝓘(ℝ, E) X) (ρ : X → ℝ) (S : Set X) :
    IsJPlurisubharmonicOn J ρ S ↔
      ∀ y ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) y, 0 ≤ leviPairing J ρ y v :=
  Iff.rfl

/-- A function `ρ : X → ℝ` is *strongly `J$-plurisubharmonic* on `S ⊆ X` if `leviPairing J ρ y v >
0` for all `y ∈ S` and all nonzero `v : TangentSpace 𝓘(ℝ, E) y`. -/
def IsStronglyJPlurisubharmonicOn (J : AlmostComplexField 𝓘(ℝ, E) X) (ρ : X → ℝ)
    (S : Set X) : Prop :=
  ∀ y ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 → 0 < leviPairing J ρ y v

/-- Definitional unfolding of `IsStronglyJPlurisubharmonicOn`. -/
theorem isStronglyJPlurisubharmonicOn_def (J : AlmostComplexField 𝓘(ℝ, E) X) (ρ : X → ℝ)
    (S : Set X) :
    IsStronglyJPlurisubharmonicOn J ρ S ↔
      ∀ y ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 → 0 < leviPairing J ρ y v :=
  Iff.rfl

theorem IsStronglyJPlurisubharmonicOn.mono {J : AlmostComplexField 𝓘(ℝ, E) X} {ρ : X → ℝ}
    {S₁ S₂ : Set X} (h : IsStronglyJPlurisubharmonicOn J ρ S₂) (hS : S₁ ⊆ S₂) :
    IsStronglyJPlurisubharmonicOn J ρ S₁ :=
  fun y hy v hv ↦ h y (hS hy) v hv

/-- A domain `D ⊆ X` is a *relatively compact strongly `J`-pseudoconvex domain with `C^k` boundary*
(`2 ≤ k`) if `D Subset X` is open and relatively compact and admits a `C^k` defining function `ρ` on
an open neighborhood `U` of `closure D` with nonvanishing differential and positive Levi form along
`frontier D`. -/
def IsStronglyJPseudoconvexDomain (J : AlmostComplexField 𝓘(ℝ, E) X) (k : ℕ∞) (D : Set X) :
    Prop :=
  IsOpen D ∧ IsCompact (closure D) ∧ (2 : ℕ∞) ≤ k ∧
    ∃ (U : Set X) (ρ : X → ℝ),
      IsOpen U ∧ closure D ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (k : ℕ∞ω) ρ U ∧
        D = {x ∈ U | ρ x < 0} ∧ frontier D = {x ∈ U | ρ x = 0} ∧
        (∀ x ∈ frontier D, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ρ x ≠ 0) ∧
        IsStronglyJPlurisubharmonicOn J ρ (frontier D)

/-- Definitional unfolding of `IsStronglyJPseudoconvexDomain`. -/
theorem isStronglyJPseudoconvexDomain_def (J : AlmostComplexField 𝓘(ℝ, E) X) (k : ℕ∞)
    (D : Set X) :
    IsStronglyJPseudoconvexDomain J k D ↔
      IsOpen D ∧ IsCompact (closure D) ∧ (2 : ℕ∞) ≤ k ∧
        ∃ (U : Set X) (ρ : X → ℝ),
          IsOpen U ∧ closure D ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (k : ℕ∞ω) ρ U ∧
            D = {x ∈ U | ρ x < 0} ∧ frontier D = {x ∈ U | ρ x = 0} ∧
            (∀ x ∈ frontier D, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ρ x ≠ 0) ∧
            IsStronglyJPlurisubharmonicOn J ρ (frontier D) :=
  Iff.rfl

private lemma tube_open_of_compact_prod {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    {C : Set Z} (hC : IsCompact C) {t₀ : T} {Ω : Set (T × Z)} (hΩ : IsOpen Ω)
    (hsub : ∀ z ∈ C, (t₀, z) ∈ Ω) :
    ∃ W : Set T, IsOpen W ∧ t₀ ∈ W ∧ ∀ t ∈ W, ∀ z ∈ C, (t, z) ∈ Ω := by
  have hpt : ∀ z ∈ C, ∃ (W : Set T) (B : Set Z),
      IsOpen W ∧ t₀ ∈ W ∧ IsOpen B ∧ z ∈ B ∧ W ×ˢ B ⊆ Ω := by
    intro z hz
    rcases isOpen_prod_iff.mp hΩ t₀ z (hsub z hz) with ⟨W, B, hW, hB, htW, hzB, hWB⟩
    exact ⟨W, B, hW, htW, hB, hzB, hWB⟩
  choose! W B hW htW hB hzB hWB using hpt
  rcases hC.elim_nhds_subcover B (fun z hz ↦ (hB z hz).mem_nhds (hzB z hz)) with ⟨s, hsC, hcov⟩
  refine ⟨⋂ z ∈ s, W z, isOpen_biInter_finset fun z hz ↦ hW z (hsC z hz),
    mem_iInter₂.mpr fun z hz ↦ htW z (hsC z hz), fun t ht z hz ↦ ?_⟩
  rcases mem_iUnion₂.mp (hcov hz) with ⟨z₁, hz₁s, hzz₁⟩
  exact hWB z₁ (hsC z₁ hz₁s) ⟨mem_iInter₂.mp ht z₁ hz₁s, hzz₁⟩

/-- **Parametric stability of strong `J_t$-plurisubharmonicity on compact sets**: if `{J_t}_{t ∈ T}`
is a family of almost complex structures of class `C^{0,1}` on an open subset `V` of a
finite-dimensional smooth manifold `X`, and `ρ : X → ℝ` is a `C²` function on `V` that is strongly
`J_{t₀}`-plurisubharmonic on `V`, then for every compact `K ⊆ V` there exist an open neighborhood
`T₀ ⊆ T` of `t₀` and an open set `W` with `K ⊆ W ⊆ V` such that `ρ` is strongly
`J_t`-plurisubharmonic on `W` (and hence on `K`) for all `t ∈ T₀`. -/
theorem exists_nhds_stronglyJPlurisubharmonic_of_isCompact {T : Type*} [TopologicalSpace T]
    [FiniteDimensional ℝ E]
    {V : Set X} (hV : IsOpen V) {J : T → AlmostComplexField 𝓘(ℝ, E) X}
    (hJ : IsFamilyCrOn 𝓘(ℝ, E) 1 (Set.univ ×ˢ V) J)
    {ρ : X → ℝ} (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ V)
    {t₀ : T} (hspsh : IsStronglyJPlurisubharmonicOn (J t₀) ρ V)
    {K : Set X} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (T₀ : Set T) (W : Set X),
      IsOpen T₀ ∧ t₀ ∈ T₀ ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧
        ∀ t ∈ T₀, IsStronglyJPlurisubharmonicOn (J t) ρ W := by
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hloc : ∀ x₀ ∈ K, ∃ (Tx : Set T) (Ux : Set X),
      IsOpen Tx ∧ t₀ ∈ Tx ∧ IsOpen Ux ∧ x₀ ∈ Ux ∧ Ux ⊆ V ∧
        ∀ t ∈ Tx, IsStronglyJPlurisubharmonicOn (J t) ρ Ux := by
    intro x₀ hx₀K
    set e₀ := chartAt E x₀
    set tr₀ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let W₀ : Set E := e₀.target ∩ e₀.symm ⁻¹' V
    have hW₀_open : IsOpen W₀ :=
      e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hV
    have hz₀_W₀ : e₀ x₀ ∈ W₀ :=
      ⟨e₀.map_source (mem_chart_source E x₀),
        by simpa [e₀.left_inv (mem_chart_source E x₀)] using hKV hx₀K⟩
    rcases Metric.isOpen_iff.mp hW₀_open (e₀ x₀) hz₀_W₀ with ⟨ε, hε_pos, hball_sub⟩
    let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε_pos
    have hcb_sub : Metric.closedBall (e₀ x₀) r ⊆ W₀ :=
      (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball_sub
    let Ux : Set X := e₀.source ∩ e₀ ⁻¹' Metric.ball (e₀ x₀) r
    have hUx_open : IsOpen Ux :=
      e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball
    have hx₀_Ux : x₀ ∈ Ux := ⟨mem_chart_source E x₀, Metric.mem_ball_self hr_pos⟩
    have hUx_sub_V : Ux ⊆ V := by
      intro y ⟨hy_src, hy_ball⟩
      have hz_W₀ : e₀ y ∈ W₀ := hcb_sub (Metric.ball_subset_closedBall hy_ball)
      simpa [e₀.left_inv hy_src] using hz_W₀.2
    let f₀ : E → ℝ := ρ ∘ e₀.symm
    have hf₀_c2 : ContDiffOn ℝ 2 f₀ W₀ := by
      have he₀_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e₀.symm W₀ :=
        ContMDiffOn.of_le ((contMDiffOn_chart_symm (x := x₀)).mono inter_subset_left)
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hmaps : MapsTo e₀.symm W₀ V := fun _ hz ↦ hz.2
      exact contMDiffOn_iff_contDiffOn.mp (hρ.comp he₀_symm hmaps)
    have hdf₀_cont : ContinuousOn (fderiv ℝ f₀) W₀ :=
      hf₀_c2.continuousOn_fderiv_of_isOpen hW₀_open (by norm_num)
    have hd2f₀_cont : ContinuousOn (fderiv ℝ (fderiv ℝ f₀)) W₀ := by
      have hf₀' : ContDiffOn ℝ 1 (fderiv ℝ f₀) W₀ :=
        hf₀_c2.fderiv_of_isOpen hW₀_open (m := 1) (by norm_num)
      exact hf₀'.continuousOn_fderiv_of_isOpen hW₀_open le_rfl
    have hA_cont : ContinuousOn (fun p : T × E ↦ (J p.1).inChart x₀ p.2) (Set.univ ×ˢ W₀) := by
      have hj0 := hJ.2 x₀ 0 (show ((0 : ℕ) : ℕ∞) ≤ 1 from zero_le)
      have hdom : {p : T × E | p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target ∧
          (p.1, (extChartAt 𝓘(ℝ, E) x₀).symm p.2) ∈ (Set.univ : Set T) ×ˢ V} =
          Set.univ ×ˢ W₀ := by
        ext ⟨t, z⟩
        simp [W₀, extChartAt, e₀]
      rw [hdom] at hj0
      have heval : Continuous
          (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) (E →L[ℝ] E) ↦ M 0) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) (E →L[ℝ] E) 0).continuous
      refine (heval.comp_continuousOn hj0).congr fun ⟨t, z⟩ hp ↦ ?_
      have hslice : {w ∈ (extChartAt 𝓘(ℝ, E) x₀).target |
          (t, (extChartAt 𝓘(ℝ, E) x₀).symm w) ∈ (Set.univ : Set T) ×ˢ V} = W₀ := by
        ext w
        simp [W₀, extChartAt, e₀]
      rw [Function.comp_apply, hslice, iteratedFDerivWithin_of_isOpen 0 hW₀_open hp.2,
        iteratedFDeriv_zero_apply]
    have hdA_cont : ContinuousOn (fun p : T × E ↦ fderiv ℝ ((J p.1).inChart x₀) p.2)
        (Set.univ ×ˢ W₀) := by
      have hj1 := hJ.2 x₀ 1 le_rfl
      have hdom : {p : T × E | p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target ∧
          (p.1, (extChartAt 𝓘(ℝ, E) x₀).symm p.2) ∈ (Set.univ : Set T) ×ˢ V} =
          Set.univ ×ˢ W₀ := by
        ext ⟨t, z⟩
        simp [W₀, extChartAt, e₀]
      rw [hdom] at hj1
      have hcurry : Continuous (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] E)) :=
        (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] E)).continuous
      refine (hcurry.comp_continuousOn hj1).congr fun ⟨t, z⟩ hp ↦ ?_
      have hslice : {w ∈ (extChartAt 𝓘(ℝ, E) x₀).target |
          (t, (extChartAt 𝓘(ℝ, E) x₀).symm w) ∈ (Set.univ : Set T) ×ˢ V} = W₀ := by
        ext w
        simp [W₀, extChartAt, e₀]
      ext u w
      rw [Function.comp_apply, hslice, iteratedFDerivWithin_of_isOpen 1 hW₀_open hp.2,
        continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
      simp
    let domΦ : Set (T × (E × E)) := Set.univ ×ˢ (W₀ ×ˢ Set.univ)
    have hdomΦ_open : IsOpen domΦ := isOpen_univ.prod (hW₀_open.prod isOpen_univ)
    have hΦ_cont : ContinuousOn
        (fun q : T × (E × E) ↦ leviExplicit ((J q.1).inChart x₀) f₀ q.2.1 q.2.2) domΦ :=
      continuousOn_leviExplicit (W₀ := W₀) (A := fun t ↦ (J t).inChart x₀) (f := f₀)
        hA_cont hdA_cont hdf₀_cont hd2f₀_cont
    let Ωpos : Set (T × (E × E)) :=
      {q ∈ domΦ | 0 < leviExplicit ((J q.1).inChart x₀) f₀ q.2.1 q.2.2}
    have hΩpos_open : IsOpen Ωpos := hΦ_cont.isOpen_inter_preimage hdomΦ_open isOpen_Ioi
    let C_chart : Set (E × E) := Metric.closedBall (e₀ x₀) r ×ˢ Metric.sphere (0 : E) 1
    have hC_chart_comp : IsCompact C_chart :=
      (isCompact_closedBall (e₀ x₀) r).prod (isCompact_sphere (0 : E) 1)
    have hΦ_eq_levi : ∀ (t : T), ∀ z ∈ W₀, ∀ ξ : E,
        leviExplicit ((J t).inChart x₀) f₀ z ξ =
          leviPairing (J t) ρ (e₀.symm z) (tr₀.symmL ℝ (e₀.symm z) ξ) := by
      intro t z hz ξ
      set y : X := e₀.symm z
      have hy_src : y ∈ e₀.source := e₀.map_target hz.1
      have hy_V : y ∈ V := hz.2
      have hρ_y : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ y := hρ.contMDiffAt (hV.mem_nhds hy_V)
      have hJt_V : IsCrOn 𝓘(ℝ, E) 1 V (J t) := by
        simpa [ProperFiber.fiberSlice_prod_of_mem (Set.mem_univ t)] using hJ.1 t
      have hJt_y := (isCrOn_def 𝓘(ℝ, E) 1 V (J t) |>.mp hJt_V).contMDiffAt (hV.mem_nhds hy_V)
      have hf₀_z : ContDiffAt ℝ 2 f₀ z := hf₀_c2.contDiffAt (hW₀_open.mem_nhds hz)
      have hJ_inChart_diff : DifferentiableAt ℝ ((J t).inChart x₀) z :=
        ((contDiffOn_inChart_of_isCrOn hV hJt_V x₀).contDiffAt
          (hW₀_open.mem_nhds hz)).differentiableAt one_ne_zero
      have hsq : (J t).inChart x₀ z ((J t).inChart x₀ z ξ) = -ξ :=
        (J t).inChart_inChart_boundaryless x₀ (by simpa [e₀] using hz.1) ξ
      have hmodel := (leviModelPairing_eq_leviExplicit hf₀_z hJ_inChart_diff hsq).symm
      have hchart := leviPairing_eq_inChart hy_src hρ_y hJt_y (tr₀.symmL ℝ y ξ)
      have hinv : tr₀.continuousLinearMapAt ℝ y (tr₀.symmL ℝ y ξ) = ξ :=
        tr₀.continuousLinearMapAt_symmL hy_src ξ
      have hz_eq : e₀ y = z := e₀.right_inv hz.1
      rw [hmodel, hchart, hz_eq, hinv]
    have hC_in_Ωpos : ∀ p ∈ C_chart, (t₀, p) ∈ Ωpos := by
      rintro ⟨z, ξ⟩ ⟨hz_cb, hξ_sph⟩
      have hz_W₀ : z ∈ W₀ := hcb_sub hz_cb
      refine ⟨⟨trivial, hz_W₀, trivial⟩, ?_⟩
      dsimp only
      rw [hΦ_eq_levi t₀ z hz_W₀ ξ]
      have hy_src : e₀.symm z ∈ e₀.source := e₀.map_target hz_W₀.1
      have hy_V : e₀.symm z ∈ V := hz_W₀.2
      have hξ_ne : ξ ≠ 0 := by
        intro h0
        have hn : ‖ξ‖ = 1 := by simpa using hξ_sph
        simp [h0] at hn
      have hv_ne : tr₀.symmL ℝ (e₀.symm z) ξ ≠ 0 := by
        intro hv0
        apply hξ_ne
        have hinv := tr₀.continuousLinearMapAt_symmL (R := ℝ) hy_src ξ
        rw [hv0, map_zero] at hinv
        exact hinv.symm
      exact hspsh (e₀.symm z) hy_V _ hv_ne
    rcases tube_open_of_compact_prod hC_chart_comp hΩpos_open hC_in_Ωpos with
      ⟨Tx, hTx_open, ht₀_Tx, hTx_pos⟩
    refine ⟨Tx, Ux, hTx_open, ht₀_Tx, hUx_open, hx₀_Ux, hUx_sub_V, fun t ht y hy v hv ↦ ?_⟩
    rcases hy with ⟨hy_src, hy_ball⟩
    set z : E := e₀ y
    have hz_cb : z ∈ Metric.closedBall (e₀ x₀) r := Metric.ball_subset_closedBall hy_ball
    have hz_W₀ : z ∈ W₀ := hcb_sub hz_cb
    set ξ : E := tr₀.continuousLinearMapAt ℝ y v
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      apply hv
      have hinv := tr₀.symmL_continuousLinearMapAt (R := ℝ) hy_src v
      change tr₀.symmL ℝ y ξ = v at hinv
      rw [h0, map_zero] at hinv
      exact hinv.symm
    have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let ξ_u : E := ‖ξ‖⁻¹ • ξ
    have hξ_u_sph : ξ_u ∈ Metric.sphere (0 : E) 1 := by
      simp [ξ_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hpos_u : 0 < leviExplicit ((J t).inChart x₀) f₀ z ξ_u :=
      (hTx_pos t ht (z, ξ_u) ⟨hz_cb, hξ_u_sph⟩).2
    have hf₀_z : ContDiffAt ℝ 2 f₀ z := hf₀_c2.contDiffAt (hW₀_open.mem_nhds hz_W₀)
    have hJt_V : IsCrOn 𝓘(ℝ, E) 1 V (J t) := by
      simpa [ProperFiber.fiberSlice_prod_of_mem (Set.mem_univ t)] using hJ.1 t
    have hJ_inChart_diff : DifferentiableAt ℝ ((J t).inChart x₀) z :=
      ((contDiffOn_inChart_of_isCrOn hV hJt_V x₀).contDiffAt
        (hW₀_open.mem_nhds hz_W₀)).differentiableAt one_ne_zero
    have hsq_u : (J t).inChart x₀ z ((J t).inChart x₀ z ξ_u) = -ξ_u :=
      (J t).inChart_inChart_boundaryless x₀ (by simpa [e₀] using hz_W₀.1) ξ_u
    have hξ_resc : ‖ξ‖ • ξ_u = ξ := smul_inv_smul₀ hnorm_pos.ne' ξ
    have hchart := leviPairing_eq_inChart hy_src
      (hρ.contMDiffAt (hV.mem_nhds (hUx_sub_V ⟨hy_src, hy_ball⟩)))
      ((isCrOn_def 𝓘(ℝ, E) 1 V (J t) |>.mp hJt_V).contMDiffAt
        (hV.mem_nhds (hUx_sub_V ⟨hy_src, hy_ball⟩))) v
    have hscale := leviModelPairing_smul hf₀_z hJ_inChart_diff hsq_u ‖ξ‖
    have hmodel_u := leviModelPairing_eq_leviExplicit hf₀_z hJ_inChart_diff hsq_u
    have hlevi_eq : leviPairing (J t) ρ y v =
        ‖ξ‖ ^ 2 * leviExplicit ((J t).inChart x₀) f₀ z ξ_u := by
      calc
        leviPairing (J t) ρ y v
            = leviModelPairing ((J t).inChart x₀) f₀ z ξ := hchart
        _ = leviModelPairing ((J t).inChart x₀) f₀ z (‖ξ‖ • ξ_u) := by rw [hξ_resc]
        _ = ‖ξ‖ ^ 2 * leviModelPairing ((J t).inChart x₀) f₀ z ξ_u := hscale
        _ = ‖ξ‖ ^ 2 * leviExplicit ((J t).inChart x₀) f₀ z ξ_u := by rw [hmodel_u]
    rw [hlevi_eq]
    exact mul_pos (sq_pos_of_pos hnorm_pos) hpos_u
  choose! Tx Ux hTx_open ht₀_Tx hUx_open hx₀_Ux hUx_sub_V hUx_spsh using hloc
  rcases hK.elim_nhds_subcover Ux (fun x hx ↦ (hUx_open x hx).mem_nhds (hx₀_Ux x hx)) with
    ⟨s, hsK, hcov⟩
  refine ⟨⋂ x ∈ s, Tx x, ⋃ x ∈ s, Ux x,
    isOpen_biInter_finset fun x hx ↦ hTx_open x (hsK x hx),
    mem_iInter₂.mpr fun x hx ↦ ht₀_Tx x (hsK x hx),
    isOpen_biUnion fun x hx ↦ hUx_open x (hsK x hx), hcov,
    iUnion₂_subset fun x hx ↦ hUx_sub_V x (hsK x hx),
    fun t ht y hy v hv ↦ ?_⟩
  rcases mem_iUnion₂.mp hy with ⟨x, hxs, hyUx⟩
  exact hUx_spsh x (hsK x hxs) t (mem_iInter₂.mp ht x hxs) y hyUx v hv

/-- **Parametric stability of strong `J_t$-plurisubharmonicity on relatively compact domains**: if
`{J_t}_{t ∈ T}` is of class `C^{0,1}` on an open set `V ⊆ X`, `ρ : X → ℝ` is `C²` and strongly
`J_{t₀}`-plurisubharmonic on `V`, and `U Subset V` is relatively compact in `V`, then there exists
an open neighborhood `T₀` of `t₀` in `T` such that `ρ` is strongly `J_t`-plurisubharmonic on
`closure U` (and on `U`) for every `t ∈ T₀`. -/
theorem exists_nhds_stronglyJPlurisubharmonic_of_relCompact {T : Type*} [TopologicalSpace T]
    [FiniteDimensional ℝ E]
    {V : Set X} (hV : IsOpen V) {J : T → AlmostComplexField 𝓘(ℝ, E) X}
    (hJ : IsFamilyCrOn 𝓘(ℝ, E) 1 (Set.univ ×ˢ V) J)
    {ρ : X → ℝ} (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ V)
    {t₀ : T} (hspsh : IsStronglyJPlurisubharmonicOn (J t₀) ρ V)
    {U : Set X} (hUV : IsRelativelyCompact U V) :
    ∃ T₀ : Set T, IsOpen T₀ ∧ t₀ ∈ T₀ ∧
      ∀ t ∈ T₀, IsStronglyJPlurisubharmonicOn (J t) ρ (closure U) ∧
        IsStronglyJPlurisubharmonicOn (J t) ρ U := by
  rcases exists_nhds_stronglyJPlurisubharmonic_of_isCompact hV hJ hρ hspsh hUV.2 hUV.1 with
    ⟨T₀, W, hT₀, ht₀, _, hclW, _, hW_spsh⟩
  exact ⟨T₀, hT₀, ht₀, fun t ht ↦
    ⟨(hW_spsh t ht).mono hclW, (hW_spsh t ht).mono (subset_closure.trans hclW)⟩⟩

end LeviFormAndParametricPositivity

end AlmostComplexGeometry
