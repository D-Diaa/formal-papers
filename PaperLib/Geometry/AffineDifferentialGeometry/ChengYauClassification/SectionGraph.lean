module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Hyperplane Section Graphs and Calculus for Hyperbolic Affine Spheres

For a hyperbolic affine sphere `(f, ν, lam)` on a smooth Riemannian `n`-manifold `M` with
basepoint `p₀ : M`, we decompose `V = H ⊕ ℝ (lam • f p₀)` along `H = ker (ν p₀)` and
study the projection `proj : M → H`, the connected sublevel components
`U_C = connectedComponentIn {p | ν p₀ (f p) < C} p₀`, and the calculus of local and global
section graphs `ψ : W → M`.

## Main declarations

- `TauCeti.IsHyperbolicAffineSphere.sectionProj`, `TauCeti.IsHyperbolicAffineSphere.sectionMap`,
  `TauCeti.sectionSublevel`.
- Local diffeomorphism and elementary section-graph calculus:
  `TauCeti.IsHyperbolicAffineSphere.exists_local_sectionGraph`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_conormal_eval`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_legendre_id`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_norm_sq_curveVelocity`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_convexOn`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_radial_speed_sq`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_radial_div_strictAntiOn`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_radial_strictMono_deriv`.
- Section inversion and extension helpers:
  `TauCeti.IsHyperbolicAffineSphere.exists_smooth_inverse_on_image`,
  `TauCeti.IsHyperbolicAffineSphere.sectionGraph_bounds_on_convex`,
  `TauCeti.IsHyperbolicAffineSphere.sectionSublevel_eq_image_of_convex_nbhd`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff Manifold Submodule

namespace TauCeti

section Definitions

variable {n : ℕ} {M V : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- Linear projection from `V` onto `ker (ν p₀)` parallel to `lam • f p₀`. -/
noncomputable def IsHyperbolicAffineSphere.sectionProj
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) :
    V →L[ℝ] LinearMap.ker (ν p₀).toLinearMap :=
  (ContinuousLinearMap.id ℝ V - (ν p₀).smulRight (lam • f p₀)).codRestrict
    (LinearMap.ker (ν p₀).toLinearMap) fun v ↦ by
      change ν p₀ (v - ν p₀ v • (lam • f p₀)) = 0
      rw [map_sub, map_smul, hS.conormal_affineNormal p₀, smul_eq_mul, mul_one, sub_self]

/-- The section projection `proj : M → ker (ν p₀)` given by `sectionProj p₀ (f p)`. -/
noncomputable def IsHyperbolicAffineSphere.sectionMap
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) (p : M) :
    LinearMap.ker (ν p₀).toLinearMap :=
  hS.sectionProj p₀ (f p)

lemma IsHyperbolicAffineSphere.sectionProj_add_smul
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) (v : V) :
    (hS.sectionProj p₀ v : V) + ν p₀ v • (lam • f p₀) = v := by
  change (v - ν p₀ v • (lam • f p₀)) + ν p₀ v • (lam • f p₀) = v
  exact sub_add_cancel v _

lemma IsHyperbolicAffineSphere.sectionMap_add_smul
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ p : M) :
    (hS.sectionMap p₀ p : V) + ν p₀ (f p) • (lam • f p₀) = f p :=
  hS.sectionProj_add_smul p₀ (f p)

@[simp]
lemma IsHyperbolicAffineSphere.sectionMap_self
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) :
    hS.sectionMap p₀ p₀ = 0 := by
  ext
  change f p₀ - ν p₀ (f p₀) • (lam • f p₀) = 0
  rw [hS.conormal_imm p₀, smul_smul, inv_mul_cancel₀ hS.lam_pos.ne', one_smul, sub_self]

lemma IsHyperbolicAffineSphere.contMDiff_sectionMap
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) :
    ContMDiff (𝓡 n) 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) ∞ (hS.sectionMap p₀) :=
  ((hS.sectionProj p₀).contDiff.contMDiff (n := ∞)).comp hS.contMDiff_imm

lemma IsHyperbolicAffineSphere.mvfderiv_sectionMap
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ p : M) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (hS.sectionMap p₀) p X =
      hS.sectionProj p₀ (mvfderiv (𝓡 n) f p X) :=
  (hS.sectionProj p₀).mvfderiv_comp_apply
    ((hS.contMDiff_imm.contMDiffAt (x := p)).mdifferentiableAt (by simp)) X

/-- The hyperplane `ker (ν p₀)` coincides with `df_{p₀}(T_{p₀} M)` and has dimension `n`. -/
lemma IsHyperbolicAffineSphere.finrank_ker_conormal
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) :
    Module.finrank ℝ (LinearMap.ker (ν p₀).toLinearMap) = n := by
  let L : TangentSpace (𝓡 n) p₀ →ₗ[ℝ] LinearMap.ker (ν p₀).toLinearMap :=
    (mvfderiv (𝓡 n) f p₀).toLinearMap.codRestrict
      (LinearMap.ker (ν p₀).toLinearMap) fun X ↦
      hS.conormal_mvfderiv p₀ X
  have hbij : Function.Bijective L := by
    refine ⟨fun X₁ X₂ h ↦ hS.injective_mvfderiv p₀ (congrArg Subtype.val h),
      fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨X, hX, -⟩ := hS.existsUnique_decomp p₀ w
    have hw0 : ν p₀ w = 0 := hw
    rw [hw0, zero_smul, add_zero] at hX
    exact ⟨X, Subtype.ext hX⟩
  have h1 := (LinearEquiv.ofBijective L hbij).finrank_eq
  have h2 : Module.finrank ℝ (TangentSpace (𝓡 n) p₀) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  exact h1.symm.trans h2

/-- The connected sublevel component `U_C = connectedComponentIn {p | ν p₀ (f p) < C} p₀`. -/
noncomputable def sectionSublevel (f : M → V) (ν : M → StrongDual ℝ V) (p₀ : M) (C : ℝ) :
    Set M :=
  connectedComponentIn {p : M | ν p₀ (f p) < C} p₀

lemma sectionSublevel_lt (p₀ : M) {C : ℝ} {p : M} (hp : p ∈ sectionSublevel f ν p₀ C) :
    ν p₀ (f p) < C :=
  connectedComponentIn_subset _ _ hp

lemma IsHyperbolicAffineSphere.mem_sectionSublevel_self
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) {C : ℝ} (hC : lam⁻¹ < C) :
    p₀ ∈ sectionSublevel f ν p₀ C :=
  mem_connectedComponentIn (show ν p₀ (f p₀) < C by rw [hS.conormal_imm p₀]; exact hC)

lemma IsHyperbolicAffineSphere.isOpen_sectionSublevel
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) (C : ℝ) :
    IsOpen (sectionSublevel f ν p₀ C) := by
  let _ : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin n)) (M := M)
  have hu_cont : Continuous (fun p ↦ ν p₀ (f p)) :=
    (ν p₀).continuous.comp hS.contMDiff_imm.continuous
  exact (isOpen_lt hu_cont continuous_const).connectedComponentIn

lemma IsHyperbolicAffineSphere.sectionSublevel_mono
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) {C₁ C₂ : ℝ} (h12 : C₁ ≤ C₂) :
    sectionSublevel f ν p₀ C₁ ⊆ sectionSublevel f ν p₀ C₂ := by
  by_cases h1 : lam⁻¹ < C₁
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (hS.mem_sectionSublevel_self p₀ h1) fun p hp ↦
        (sectionSublevel_lt p₀ hp).trans_le h12
  · rw [sectionSublevel, connectedComponentIn_eq_empty]
    · exact empty_subset _
    · change ¬ ν p₀ (f p₀) < C₁
      rw [hS.conormal_imm p₀]; exact h1

lemma IsHyperbolicAffineSphere.closure_sectionSublevel_le
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) {C : ℝ}
    {p : M} (hp : p ∈ closure (sectionSublevel f ν p₀ C)) :
    ν p₀ (f p) ≤ C := by
  have hu_cont : Continuous (fun q ↦ ν p₀ (f q)) :=
    (ν p₀).continuous.comp hS.contMDiff_imm.continuous
  have hcl : IsClosed {q : M | ν p₀ (f q) ≤ C} := isClosed_le hu_cont continuous_const
  exact closure_minimal (fun _ hq ↦ (sectionSublevel_lt p₀ hq).le) hcl hp

lemma IsHyperbolicAffineSphere.eq_of_mem_closure_diff_sectionSublevel
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) {C : ℝ}
    {p : M} (hp_cl : p ∈ closure (sectionSublevel f ν p₀ C))
    (hp_not : p ∉ sectionSublevel f ν p₀ C) :
    ν p₀ (f p) = C := by
  refine le_antisymm (hS.closure_sectionSublevel_le p₀ hp_cl) (le_of_not_gt fun hlt ↦ hp_not ?_)
  let _ : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin n)) (M := M)
  have hu_cont : Continuous (fun q ↦ ν p₀ (f q)) :=
    (ν p₀).continuous.comp hS.contMDiff_imm.continuous
  have hW_open : IsOpen (connectedComponentIn {q : M | ν p₀ (f q) < C} p) :=
    (isOpen_lt hu_cont continuous_const).connectedComponentIn
  have hpW : p ∈ connectedComponentIn {q : M | ν p₀ (f q) < C} p :=
    mem_connectedComponentIn hlt
  obtain ⟨q, hqW, hqU⟩ := mem_closure_iff.mp hp_cl _ hW_open hpW
  have heq : connectedComponentIn {q : M | ν p₀ (f q) < C} p = sectionSublevel f ν p₀ C :=
    (connectedComponentIn_eq hqW).trans (connectedComponentIn_eq hqU).symm
  exact heq ▸ hpW

lemma IsHyperbolicAffineSphere.closure_sectionSublevel_subset
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M) {C₁ C₂ : ℝ}
    (h1 : lam⁻¹ < C₁) (h12 : C₁ < C₂) :
    closure (sectionSublevel f ν p₀ C₁) ⊆ sectionSublevel f ν p₀ C₂ :=
  isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (hS.mem_sectionSublevel_self p₀ h1))
    fun _ hp ↦ (hS.closure_sectionSublevel_le p₀ hp).trans_lt h12

end Definitions

/-! ### Elementary section-graph calculus and local diffeomorphism -/

section GraphCalculus

variable {n : ℕ} {M V : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- Whenever `ν p (f p₀) ≠ 0`, the differential `dproj_p` of `sectionMap p₀` is injective. -/
lemma IsHyperbolicAffineSphere.injective_mvfderiv_sectionMap
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ p : M) (hw : ν p (f p₀) ≠ 0) :
    Injective (mvfderiv (𝓡 n) (hS.sectionMap p₀) p) := by
  intro X₁ X₂ hX
  have h0 : mvfderiv (𝓡 n) (hS.sectionMap p₀) p (X₁ - X₂) = 0 := by
    rw [map_sub, hX, sub_self]
  rw [hS.mvfderiv_sectionMap p₀ p (X₁ - X₂)] at h0
  have hval : (hS.sectionProj p₀ (mvfderiv (𝓡 n) f p (X₁ - X₂)) : V) = 0 :=
    congrArg Subtype.val h0
  have hdec := hS.sectionProj_add_smul p₀ (mvfderiv (𝓡 n) f p (X₁ - X₂))
  rw [hval, zero_add] at hdec
  have hpair := congrArg (ν p) hdec
  rw [hS.conormal_mvfderiv p (X₁ - X₂), map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hpair
  have hcoeff : ν p₀ (mvfderiv (𝓡 n) f p (X₁ - X₂)) = 0 := by
    have hprod : lam * ν p (f p₀) ≠ 0 := mul_ne_zero hS.lam_pos.ne' hw
    rcases mul_eq_zero.mp hpair with h | h
    · exact h
    · exact absurd h hprod
  rw [hcoeff, zero_smul] at hdec
  exact sub_eq_zero.mp (hS.injective_mvfderiv p (by rw [map_zero]; exact hdec.symm))

/-- Local smooth inverse of `sectionMap p₀` around any point `p` with `ν p (f p₀) ≠ 0`. -/
lemma IsHyperbolicAffineSphere.exists_local_sectionGraph [FiniteDimensional ℝ V]
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ p : M) (hw : ν p (f p₀) ≠ 0) :
    ∃ (V_p : Set M) (W_p : Set (LinearMap.ker (ν p₀).toLinearMap))
      (ψ : LinearMap.ker (ν p₀).toLinearMap → M),
      IsOpen V_p ∧ p ∈ V_p ∧ IsOpen W_p ∧ hS.sectionMap p₀ p ∈ W_p ∧
      ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W_p ∧
      (∀ q ∈ V_p, hS.sectionMap p₀ q ∈ W_p ∧
        ψ (hS.sectionMap p₀ q) = q ∧ ν q (f p₀) ≠ 0) ∧
      (∀ y ∈ W_p, ψ y ∈ V_p ∧ hS.sectionMap p₀ (ψ y) = y) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let φ := extChartAt (𝓡 n) p
  let g : EuclideanSpace ℝ (Fin n) → H := proj ∘ φ.symm
  have hfinH : Module.finrank ℝ H = n := hS.finrank_ker_conormal p₀
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  have hφ_target_open : IsOpen φ.target := isOpen_extChartAt_target p
  have hg_sm_on : ContDiffOn ℝ ∞ g φ.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, H) ∞ g φ.target :=
      (hS.contMDiff_sectionMap p₀).comp_contMDiffOn (contMDiffOn_extChartAt_symm p)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hcle_at : ∀ x ∈ φ.target, ν (φ.symm x) (f p₀) ≠ 0 →
      ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] H,
        HasFDerivAt g (e : _ →L[ℝ] H) x := fun x hx hwx ↦ by
    have hg_at : ContDiffAt ℝ ∞ g x := hg_sm_on.contDiffAt (hφ_target_open.mem_nhds hx)
    have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
      (hg_at.differentiableAt (by simp)).hasFDerivAt
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm x :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        (hφ_target_open.mem_nhds hx)).mdifferentiableAt (by simp)
    have hproj_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, H) proj (φ.symm x) :=
      ((hS.contMDiff_sectionMap p₀).contMDiffAt).mdifferentiableAt (by simp)
    have hcomp : fderiv ℝ g x =
        (mvfderiv (𝓡 n) proj (φ.symm x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm x) := by
      have hmf := hproj_md.hasMFDerivAt.comp x hsymm_md.hasMFDerivAt
      exact hgd.unique hmf.hasFDerivAt
    have hsymm_inj :
        Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm x) := by
      have hφ_md :
          MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (φ.symm x) :=
        (contMDiffAt_extChartAt' (n := ∞)
          (by simpa [φ, extChartAt_source] using φ.map_target hx)).mdifferentiableAt (by simp)
      have hid : (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (φ.symm x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        have h1 := hφ_md.hasMFDerivAt.comp x hsymm_md.hasMFDerivAt
        have heq : (id : EuclideanSpace ℝ (Fin n) → _) =ᶠ[𝓝 x] (φ ∘ φ.symm) :=
          Filter.eventually_of_mem (hφ_target_open.mem_nhds hx) fun z hz ↦ (φ.right_inv hz).symm
        exact (h1.congr_of_eventuallyEq_abuse heq).mfderiv.symm.trans
          (hasMFDerivAt_id x).mfderiv
      intro v₁ v₂ hv
      have h := congrArg
        (fun u ↦ mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (φ.symm x) u) hv
      change ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (φ.symm x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm x)) v₁ =
        ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (φ.symm x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm x)) v₂ at h
      rw [hid] at h
      exact h
    have hinj : Injective (fderiv ℝ g x) := by
      rw [hcomp]
      exact (hS.injective_mvfderiv_sectionMap p₀ (φ.symm x) hwx).comp hsymm_inj
    have hbij : Bijective (fderiv ℝ g x).toLinearMap :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hfinE.trans hfinH.symm)).mp hinj⟩
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap hbij).toContinuousLinearEquiv,
      ?_⟩
    convert hgd using 1
    ext v; rfl
  have ha_mem : φ p ∈ φ.target := mem_extChartAt_target p
  have ha_symm : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  obtain ⟨e₀, he₀⟩ := hcle_at (φ p) ha_mem (by rwa [ha_symm])
  have hg_at0 : ContDiffAt ℝ ∞ g (φ p) := hg_sm_on.contDiffAt (hφ_target_open.mem_nhds ha_mem)
  let hph := hg_at0.toOpenPartialHomeomorph g he₀ (by simp)
  have hw_cont : Continuous (fun q ↦ ν q (f p₀)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (f p₀)).continuous).comp hS.contMDiff_conormal.continuous
  let U_nz : Set M := {q : M | ν q (f p₀) ≠ 0}
  have hU_nz_open : IsOpen U_nz := isOpen_ne.preimage hw_cont
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    hph.source ∩ φ.target ∩ φ.symm ⁻¹' U_nz
  have hS₀_open : IsOpen S₀ := by
    have h2 : ContinuousOn φ.symm φ.target :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).continuousOn
    have h3 : IsOpen (φ.target ∩ φ.symm ⁻¹' U_nz) :=
      h2.isOpen_inter_preimage hφ_target_open hU_nz_open
    have heq : S₀ = hph.source ∩ (φ.target ∩ φ.symm ⁻¹' U_nz) := by
      ext x; simp [S₀, and_assoc]
    rw [heq]; exact hph.open_source.inter h3
  have ha_S₀ : φ p ∈ S₀ :=
    ⟨⟨hg_at0.mem_toOpenPartialHomeomorph_source he₀ (by simp), ha_mem⟩, by
      change ν (φ.symm (φ p)) (f p₀) ≠ 0; rwa [ha_symm]⟩
  let V_p : Set M := φ.source ∩ φ ⁻¹' S₀
  let W_p : Set H := hph.target ∩ hph.symm ⁻¹' S₀
  let ψ : H → M := φ.symm ∘ hph.symm
  have hV_open : IsOpen V_p :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hS₀_open
  have hW_open : IsOpen W_p := hph.isOpen_inter_preimage_symm hS₀_open
  have hp_V : p ∈ V_p := ⟨mem_extChartAt_source p, ha_S₀⟩
  have hprojp_W : proj p ∈ W_p := by
    have hgp : g (φ p) = proj p := by dsimp only [g]; rw [Function.comp_apply, ha_symm]
    refine ⟨hgp ▸ hg_at0.image_mem_toOpenPartialHomeomorph_target he₀ (by simp), ?_⟩
    have hinv : hph.symm (proj p) = φ p := by
      rw [← hgp]
      exact hph.left_inv (hg_at0.mem_toOpenPartialHomeomorph_source he₀ (by simp))
    change hph.symm (proj p) ∈ S₀
    rw [hinv]; exact ha_S₀
  have hψ_sm : ContMDiffOn 𝓘(ℝ, H) (𝓡 n) ∞ ψ W_p := fun y hy ↦ by
    have hx_S₀ : hph.symm y ∈ S₀ := hy.2
    obtain ⟨ex, hex⟩ := hcle_at (hph.symm y) hx_S₀.1.2 hx_S₀.2
    have hsymm_cd : ContDiffAt ℝ ∞ hph.symm y :=
      hph.contDiffAt_symm hy.1 hex (hg_sm_on.contDiffAt (hφ_target_open.mem_nhds hx_S₀.1.2))
    have hφs_at :
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ φ.symm (hph.symm y) :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (hφ_target_open.mem_nhds hx_S₀.1.2)
    exact (hφs_at.comp y hsymm_cd.contMDiffAt).contMDiffWithinAt
  refine ⟨V_p, W_p, ψ, hV_open, hp_V, hW_open, hprojp_W, hψ_sm,
    fun q hq ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_S₀ : φ q ∈ S₀ := hq.2
    have hprojq_eq : proj q = hph (φ q) := by
      change proj q = proj (φ.symm (φ q)); rw [φ.left_inv hq.1]
    have hprojq_W : proj q ∈ W_p := by
      rw [hprojq_eq]
      exact ⟨hph.map_source hx_S₀.1.1, by
        change hph.symm (hph (φ q)) ∈ S₀; rw [hph.left_inv hx_S₀.1.1]; exact hx_S₀⟩
    have hψproj : ψ (proj q) = q := by
      dsimp only [ψ]
      rw [Function.comp_apply, hprojq_eq, hph.left_inv hx_S₀.1.1, φ.left_inv hq.1]
    have hnq : ν q (f p₀) ≠ 0 := by
      have h := hx_S₀.2
      change ν (φ.symm (φ q)) (f p₀) ≠ 0 at h
      rwa [φ.left_inv hq.1] at h
    exact ⟨hprojq_W, hψproj, hnq⟩
  · have hx_S₀ : hph.symm y ∈ S₀ := hy.2
    have hψy_V : ψ y ∈ V_p := by
      refine ⟨φ.map_target hx_S₀.1.2, ?_⟩
      change φ (φ.symm (hph.symm y)) ∈ S₀
      rw [φ.right_inv hx_S₀.1.2]; exact hx_S₀
    have hprojψ : proj (ψ y) = y := by
      change g (hph.symm y) = y
      exact hph.right_inv hy.1
    exact ⟨hψy_V, hprojψ⟩

/-- **First-order graph identity**: along a smooth section `ψ` of `sectionMap p₀` on an open
set `W ⊆ ker (ν p₀)`, `ν (ψ x) (v : V) = -(lam * ν (ψ x) (f p₀)) * dF_x(v)` where
`F y = ν p₀ (f (ψ y))`. -/
theorem IsHyperbolicAffineSphere.sectionGraph_conormal_eval
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    {x : LinearMap.ker (ν p₀).toLinearMap} (hx : x ∈ W)
    (v : LinearMap.ker (ν p₀).toLinearMap) :
    ν (ψ x) (v : V) =
      -(lam * ν (ψ x) (f p₀)) * fderiv ℝ (fun y ↦ ν p₀ (f (ψ y))) x v := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  let γ : ℝ → M := fun t ↦ ψ (x + t • v)
  let φ : ℝ → ℝ := fun t ↦ F (x + t • v)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hψ_at : ContMDiffAt 𝓘(ℝ, H) (𝓡 n) ∞ ψ x := hψ_sm.contMDiffAt (hW.mem_nhds hx)
  have hline_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ (fun t : ℝ ↦ x + t • v) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ 0 := by
    have h0 : x + (0 : ℝ) • v = x := by simp
    exact (h0 ▸ hψ_at).comp 0 hline_sm.contMDiffAt
  have hγ0 : γ 0 = ψ x := by simp [γ]
  have hF_at : ContDiffAt ℝ ∞ F x := by
    have h1 : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ F x :=
      ((ν p₀).contDiff.contMDiff (n := ∞)).contMDiffAt.comp x
        ((hS.contMDiff_imm.contMDiffAt).comp x hψ_at)
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hφ_deriv : HasDerivAt φ (fderiv ℝ F x v) 0 := by
    have hfd : HasFDerivAt F (fderiv ℝ F (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hF_at.differentiableAt (by simp)).hasFDerivAt
    simpa only [φ, Function.comp_def, zero_smul, add_zero] using hfd.comp_hasDerivAt 0 hline
  have hf_eq :
      (fun t ↦ ((x + t • v : H) : V) + φ t • (lam • f p₀)) =ᶠ[𝓝 (0 : ℝ)]
        (f ∘ γ) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W :=
      hline.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hx)
    filter_upwards [hmem] with t ht
    have hdec := hS.sectionMap_add_smul p₀ (γ t)
    dsimp only [γ, φ, F]
    rw [hψ_sec (x + t • v) ht] at hdec
    exact hdec
  have hLHS : HasDerivAt (f ∘ γ)
      (mvfderiv (𝓡 n) f (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0)) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve
      ((hS.contMDiff_imm.contMDiffAt).mdifferentiableAt (by simp))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt (by simp)))
  have hRHS : HasDerivAt (fun t : ℝ ↦ ((x + t • v : H) : V) + φ t • (lam • f p₀))
      ((v : V) + (fderiv ℝ F x v) • (lam • f p₀)) 0 := by
    have hval : HasDerivAt (fun t : ℝ ↦ ((x + t • v : H) : V)) (v : V) 0 :=
      (H.subtypeL.hasFDerivAt).comp_hasDerivAt 0 hline
    exact hval.add (hφ_deriv.smul_const (lam • f p₀))
  have hdf_eq : mvfderiv (𝓡 n) f (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0) =
      (v : V) + (fderiv ℝ F x v) • (lam • f p₀) :=
    (hLHS.congr_of_eventuallyEq hf_eq).unique hRHS
  have hpair := congrArg (ν (γ 0)) hdf_eq
  rw [hS.conormal_mvfderiv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hγ0] at hpair
  linarith

/-- **Legendre identity**: along a smooth section `ψ` of `sectionMap p₀`,
`lam² * ν(ψ x)(f p₀) * (F x - dF_x(x)) = 1`. -/
theorem IsHyperbolicAffineSphere.sectionGraph_legendre_id
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    {x : LinearMap.ker (ν p₀).toLinearMap} (hx : x ∈ W) :
    lam ^ 2 * ν (ψ x) (f p₀) *
      (ν p₀ (f (ψ x)) - fderiv ℝ (fun y ↦ ν p₀ (f (ψ y))) x x) = 1 := by
  have hdec := hS.sectionMap_add_smul p₀ (ψ x)
  rw [hψ_sec x hx] at hdec
  have hpair := congrArg (ν (ψ x)) hdec
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hS.conormal_imm (ψ x),
    hS.sectionGraph_conormal_eval p₀ hW hψ_sm hψ_sec hx x] at hpair
  have hmul := congrArg (lam * ·) hpair
  rw [mul_inv_cancel₀ hS.lam_pos.ne'] at hmul
  linarith

private lemma IsHyperbolicAffineSphere.contDiffOn_sectionHeight
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)}
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W) :
    ContDiffOn ℝ ∞ (fun y ↦ ν p₀ (f (ψ y))) W :=
  contMDiffOn_iff_contDiffOn.mp <|
    ((ν p₀).contDiff.contMDiff (n := ∞)).comp_contMDiffOn
      (hS.contMDiff_imm.comp_contMDiffOn hψ_sm)

/-- **Second-derivative Blaschke metric formula**: along a line `x + t • v` in the domain `W` of a
smooth section `ψ`, the squared Riemannian speed equals `lam * ν(ψ x)(f p₀) * φ''(0)`. -/
theorem IsHyperbolicAffineSphere.sectionGraph_norm_sq_curveVelocity
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    {x : LinearMap.ker (ν p₀).toLinearMap} (hx : x ∈ W)
    (v : LinearMap.ker (ν p₀).toLinearMap) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun t : ℝ ↦ ψ (x + t • v)) 0‖ ^ 2 =
      lam * ν (ψ x) (f p₀) *
        deriv (deriv (fun t : ℝ ↦ ν p₀ (f (ψ (x + t • v))))) 0 := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  let γ : ℝ → M := fun t ↦ ψ (x + t • v)
  let φ : ℝ → ℝ := fun t ↦ F (x + t • v)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hline_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ x + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ (fun t : ℝ ↦ x + t • v) :=
    contMDiff_iff_contDiff.mpr hline_cd
  have hγ0 : γ 0 = ψ x := by simp [γ]
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ 0 := by
    have h0 : x + (0 : ℝ) • v = x := by simp
    exact (h0 ▸ hψ_sm.contMDiffAt (hW.mem_nhds hx)).comp 0 hline_sm.contMDiffAt
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hφ_at : ContDiffAt ℝ ∞ φ 0 := by
    have hFat0 : ContDiffAt ℝ ∞ F (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hF_on.contDiffAt (hW.mem_nhds hx)
    exact ContDiffAt.comp (g := F) 0 hFat0 hline_cd.contDiffAt
  have hφ_deriv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv φ t = fderiv ℝ F (x + t • v) v := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W :=
      (hline 0).continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hx)
    filter_upwards [hmem] with t ht
    have h1 := ((hF_on.contDiffAt (hW.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp_hasDerivAt t (hline t)).deriv
  have hf_eq :
      (fun t ↦ ((x + t • v : H) : V) + φ t • (lam • f p₀)) =ᶠ[𝓝 (0 : ℝ)]
        (f ∘ γ) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W :=
      (hline 0).continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hx)
    filter_upwards [hmem] with t ht
    have hdec := hS.sectionMap_add_smul p₀ (γ t)
    dsimp only [γ, φ, F]; rw [hψ_sec (x + t • v) ht] at hdec; exact hdec
  have hLHS_f : HasDerivAt (f ∘ γ)
      (mvfderiv (𝓡 n) f (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0)) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve
      ((hS.contMDiff_imm.contMDiffAt).mdifferentiableAt (by simp))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt (by simp)))
  have hRHS_f : HasDerivAt (fun t : ℝ ↦ ((x + t • v : H) : V) + φ t • (lam • f p₀))
      ((v : V) + deriv φ 0 • (lam • f p₀)) 0 := by
    have hval : HasDerivAt (fun t : ℝ ↦ ((x + t • v : H) : V)) (v : V) 0 :=
      (H.subtypeL.hasFDerivAt).comp_hasDerivAt 0 (hline 0)
    exact hval.add ((hφ_at.differentiableAt (by simp)).hasDerivAt.smul_const (lam • f p₀))
  have hdf_eq : mvfderiv (𝓡 n) f (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0) =
      (v : V) + deriv φ 0 • (lam • f p₀) :=
    (hLHS_f.congr_of_eventuallyEq hf_eq).unique hRHS_f
  have hν_curve : HasDerivAt (ν ∘ γ)
      (mvfderiv (𝓡 n) ν (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0)) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve
      ((hS.contMDiff_conormal.contMDiffAt).mdifferentiableAt (by simp))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt (by simp)))
  have hway1 : HasDerivAt (fun t : ℝ ↦ ν (γ t) (v : V))
      ((mvfderiv (𝓡 n) ν (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0)) (v : V)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (v : V)).hasFDerivAt).comp_hasDerivAt 0 hν_curve
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ ν (γ t) (f p₀))
      ((mvfderiv (𝓡 n) ν (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0)) (f p₀)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (f p₀)).hasFDerivAt).comp_hasDerivAt 0 hν_curve
  have hφ'_deriv : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
    ((hφ_at.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hνv_eq : (fun t : ℝ ↦ -(lam * ν (γ t) (f p₀)) * deriv φ t) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ν (γ t) (v : V) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W :=
      (hline 0).continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hx)
    filter_upwards [hmem, hφ_deriv_near] with t ht hd
    rw [hd]; exact (hS.sectionGraph_conormal_eval p₀ hW hψ_sm hψ_sec ht v).symm
  have hway2 : HasDerivAt (fun t : ℝ ↦ -(lam * ν (γ t) (f p₀)) * deriv φ t)
      (-(lam * (mvfderiv (𝓡 n) ν (γ 0)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0)) (f p₀)) *
          deriv φ 0 +
        -(lam * ν (γ 0) (f p₀)) * deriv (deriv φ) 0) 0 :=
    ((hw_deriv.const_mul lam).neg).mul hφ'_deriv
  have heq_d := (hway1.congr_of_eventuallyEq hνv_eq).unique hway2
  have hv_sub : (v : V) =
      mvfderiv (𝓡 n) f (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0) -
        deriv φ 0 • (lam • f p₀) := eq_sub_of_add_eq hdf_eq.symm
  rw [hv_sub, map_sub, hS.dconormal_df, real_inner_self_eq_norm_sq, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at heq_d
  have hres : ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ 0‖ ^ 2 =
      lam * ν (γ 0) (f p₀) * deriv (deriv φ) 0 := by
    ring_nf at heq_d ⊢
    linarith
  have hν0 : ν (γ 0) (f p₀) = ν (ψ x) (f p₀) := congrArg (fun p ↦ ν p (f p₀)) hγ0
  rw [hν0] at hres
  exact hres

omit [IsManifold (𝓡 n) ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma norm_curveVelocity_congr {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ t‖ =
      ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ t‖ := by
  subst h; rfl

/-- Second derivative along a line `x + s • v` shifted to parameter `t`. -/
lemma IsHyperbolicAffineSphere.sectionGraph_deriv2_at
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    {x v : LinearMap.ker (ν p₀).toLinearMap} {t : ℝ} (ht : x + t • v ∈ W) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (x + s • v)) t‖ ^ 2 =
      lam * ν (ψ (x + t • v)) (f p₀) *
        deriv (deriv (fun s : ℝ ↦ ν p₀ (f (ψ (x + s • v))))) t := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  let φ : ℝ → ℝ := fun s ↦ F (x + s • v)
  have hline_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ x + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hφ_cd : ∀ s : ℝ, x + s • v ∈ W → ContDiffAt ℝ ∞ φ s := fun s hs ↦
    ContDiffAt.comp (g := F) s (hF_on.contDiffAt (hW.mem_nhds hs)) hline_cd.contDiffAt
  have hshift_eq :
      (fun r : ℝ ↦ ν p₀ (f (ψ ((x + t • v) + r • v)))) = fun r ↦ φ (r + t) :=
    funext fun r ↦ by
      dsimp only [φ, F]
      rw [add_assoc, ← add_smul, add_comm t r]
  have hd1_near :
      deriv (fun r : ℝ ↦ ν p₀ (f (ψ ((x + t • v) + r • v)))) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ ↦ deriv φ (r + t) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ x + (r + t) • v) 0 :=
      (continuous_const.add
        ((continuous_id.add continuous_const).smul continuous_const)).continuousAt
    have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), x + (r + t) • v ∈ W :=
      hcont.preimage_mem_nhds (by simpa only [zero_add] using hW.mem_nhds ht)
    filter_upwards [hmem] with r hr
    rw [hshift_eq]
    have h1 := ((hφ_cd (r + t) hr).differentiableAt (by simp)).hasDerivAt.comp r
      ((hasDerivAt_id' r).add_const t)
    simpa only [Function.comp_def, mul_one] using h1.deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ ν p₀ (f (ψ ((x + t • v) + s • v))))) 0 =
      deriv (deriv φ) t := by
    rw [hd1_near.deriv_eq]
    have hder : HasDerivAt (deriv φ) (deriv (deriv φ) (0 + t)) (0 + t) := by
      simpa only [zero_add] using
        (((hφ_cd t ht).derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
    have h1 := hder.comp 0 ((hasDerivAt_id' (0 : ℝ)).add_const t)
    simpa only [Function.comp_def, zero_add, mul_one] using h1.deriv
  have hvel_eq :
      ‖TauCeti.Manifold.curveVelocity (𝓡 n)
        (fun s : ℝ ↦ ψ ((x + t • v) + s • v)) 0‖ =
      ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (x + s • v)) t‖ := by
    have hcomp : (fun s : ℝ ↦ ψ ((x + t • v) + s • v)) =
        (fun s : ℝ ↦ ψ (x + s • v)) ∘ (fun s : ℝ ↦ s + t) := funext fun s ↦ by
      dsimp only [Function.comp_apply]
      congr 1
      module
    have hγ_md :
        MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ ↦ ψ (x + s • v)) t := by
      have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ (fun s : ℝ ↦ x + s • v) :=
        contMDiff_iff_contDiff.mpr hline_cd
      exact ((hψ_sm.contMDiffAt (hW.mem_nhds ht)).comp t hline.contMDiffAt).mdifferentiableAt
        (by simp)
    have hadd : HasDerivAt (fun s : ℝ ↦ s + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).add_const t
    have hcv := TauCeti.Manifold.curveVelocity_comp
      (I := 𝓡 n) (γ := fun s : ℝ ↦ ψ (x + s • v)) (t := 0) hadd
      (by simpa only [zero_add] using hγ_md)
    have hcongr : ∀ γ₁ γ₂ : ℝ → M, γ₁ = γ₂ →
        ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ 0‖ =
          ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ 0‖ := fun _ _ h ↦ by subst h; rfl
    have hcongr_t : ∀ t₁ t₂ : ℝ, t₁ = t₂ →
        ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (x + s • v)) t₁‖ =
          ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (x + s • v)) t₂‖ :=
      fun _ _ h ↦ by subst h; rfl
    have hcv_norm :
        ‖TauCeti.Manifold.curveVelocity (𝓡 n)
          ((fun s : ℝ ↦ ψ (x + s • v)) ∘ fun s : ℝ ↦ s + t) 0‖ =
        ‖TauCeti.Manifold.curveVelocity (𝓡 n)
          (fun s : ℝ ↦ ψ (x + s • v)) (0 + t)‖ := by
      simpa only [one_smul] using congrArg norm hcv
    exact (hcongr _ _ hcomp).trans (hcv_norm.trans (hcongr_t (0 + t) t (zero_add t)))
  have hform := hS.sectionGraph_norm_sq_curveVelocity p₀ hW hψ_sm hψ_sec ht v
  rw [hvel_eq, hd2] at hform
  exact hform

/-- Along a nonconstant radial ray `s ↦ s • y` at `t • y ∈ W` with
`0 < ν (ψ (t • y)) (f p₀)`,
the second derivative of `s ↦ ν p₀ (f (ψ (s • y)))` is strictly positive. -/
lemma IsHyperbolicAffineSphere.sectionGraph_radial_deriv2_pos
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ z ∈ W, hS.sectionMap p₀ (ψ z) = z)
    {y : LinearMap.ker (ν p₀).toLinearMap} (hy : y ≠ 0) {t : ℝ}
    (htW : t • y ∈ W) (hw : 0 < ν (ψ (t • y)) (f p₀)) :
    0 < deriv (deriv (fun s : ℝ ↦ ν p₀ (f (ψ (s • y))))) t := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let γ : ℝ → M := fun s ↦ ψ (s • y)
  have hvel_ne : TauCeti.Manifold.curveVelocity (𝓡 n) γ t ≠ 0 := by
    intro h0
    have hline : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    have hline_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ (fun s : ℝ ↦ s • y) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ t :=
      (hψ_sm.contMDiffAt (hW.mem_nhds htW)).comp t hline_sm.contMDiffAt
    have hLHS : HasDerivAt (hS.sectionMap p₀ ∘ γ)
        (mvfderiv (𝓡 n) (hS.sectionMap p₀) (γ t)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t)) t :=
      TauCeti.Manifold.hasDerivAt_comp_curve
        ((hS.contMDiff_sectionMap p₀).contMDiffAt.mdifferentiableAt (by simp))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt (by simp)))
    have heq : (fun s : ℝ ↦ s • y) =ᶠ[𝓝 t] (hS.sectionMap p₀ ∘ γ) := by
      have hmem : ∀ᶠ s in 𝓝 t, s • y ∈ W :=
        hline.continuousAt.preimage_mem_nhds (hW.mem_nhds htW)
      filter_upwards [hmem] with s hs
      exact (hψ_sec (s • y) hs).symm
    have hv0 := (hLHS.congr_of_eventuallyEq heq).unique hline
    rw [h0, map_zero] at hv0
    exact hy hv0.symm
  have hform := hS.sectionGraph_deriv2_at p₀ hW hψ_sm hψ_sec (x := (0 : H)) (v := y)
    (by simpa only [zero_add] using htW)
  have hzero : (fun s : ℝ ↦ ψ ((0 : H) + s • y)) = γ :=
    funext fun s ↦ by dsimp only [γ]; rw [zero_add]
  have hcongr : ∀ γ₁ γ₂ : ℝ → M, γ₁ = γ₂ →
      ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ t‖ =
        ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ t‖ := fun _ _ h ↦ by subst h; rfl
  rw [hcongr _ _ hzero] at hform
  simp only [zero_add] at hform
  have hsq_pos : 0 < ‖TauCeti.Manifold.curveVelocity (𝓡 n) γ t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hvel_ne)
  have hlw_pos : 0 < lam * ν (ψ (t • y)) (f p₀) := mul_pos hS.lam_pos hw
  nlinarith

/-- Along a radial segment `[0, 1] • y ⊆ W` with `y ≠ 0` and `0 < w`, the radial derivative
`deriv (fun s ↦ F (s • y))` is strictly increasing on `[0, 1]`. -/
lemma IsHyperbolicAffineSphere.sectionGraph_radial_strictMono_deriv
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ z ∈ W, hS.sectionMap p₀ (ψ z) = z)
    {y : LinearMap.ker (ν p₀).toLinearMap} (hy : y ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • y ∈ W)
    (hw_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ν (ψ (s • y)) (f p₀)) :
    StrictMonoOn (deriv (fun s : ℝ ↦ ν p₀ (f (ψ (s • y))))) (Icc 0 1) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun z ↦ ν p₀ (f (ψ z))
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hray_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ s • y) := contDiff_id.smul contDiff_const
  have hφ_cd :
      ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun t : ℝ ↦ F (t • y)) s := fun s hs ↦
    ContDiffAt.comp (g := F) s (hF_on.contDiffAt (hW.mem_nhds (hseg s hs))) hray_cd.contDiffAt
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun s hs ↦ ((hφ_cd s hs).derivWithin (m := 1) (by simp)).continuousAt.continuousWithinAt)
    fun s hs ↦ hS.sectionGraph_radial_deriv2_pos p₀ hW hψ_sm hψ_sec hy
      (hseg s (interior_subset hs)) (hw_pos s (interior_subset hs))

/-- Along a radial segment `[0, 1] • y ⊆ W` from `ψ 0 = p₀` with `y ≠ 0` and `0 < w`,
strict convexity yields `lam⁻¹ < ν p₀ (f (ψ y))`. -/
lemma IsHyperbolicAffineSphere.sectionGraph_radial_gt_inv_lam
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ z ∈ W, hS.sectionMap p₀ (ψ z) = z)
    (hψ0 : ψ 0 = p₀)
    {y : LinearMap.ker (ν p₀).toLinearMap} (hy : y ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • y ∈ W)
    (hw_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ν (ψ (s • y)) (f p₀)) :
    lam⁻¹ < ν p₀ (f (ψ y)) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun z ↦ ν p₀ (f (ψ z))
  let φ : ℝ → ℝ := fun s ↦ F (s • y)
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hray_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ s • y) := contDiff_id.smul contDiff_const
  have hφ_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ s := fun s hs ↦
    ContDiffAt.comp (g := F) s (hF_on.contDiffAt (hW.mem_nhds (hseg s hs))) hray_cd.contDiffAt
  have hstrict := hS.sectionGraph_radial_strictMono_deriv p₀ hW hψ_sm hψ_sec hy hseg hw_pos
  have h0W : (0 : H) ∈ W := by simpa only [zero_smul] using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hd0 : deriv φ 0 = 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • y) y 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const y
    have hfd : HasFDerivAt F (fderiv ℝ F ((0 : ℝ) • y)) ((0 : ℝ) • y) := by
      simpa only [zero_smul] using ((hF_on.contDiffAt (hW.mem_nhds h0W)).differentiableAt
        (by simp)).hasFDerivAt
    have h1 : deriv φ 0 = fderiv ℝ F 0 y := by
      simpa only [φ, Function.comp_def, zero_smul] using (hfd.comp_hasDerivAt 0 hline).deriv
    have h2 := hS.sectionGraph_conormal_eval p₀ hW hψ_sm hψ_sec h0W y
    rw [hψ0, hS.conormal_imm p₀, mul_inv_cancel₀ hS.lam_pos.ne'] at h2
    have hy0 : ν p₀ (y : V) = 0 := y.2
    rw [hy0] at h2
    linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ (zero_lt_one : (0 : ℝ) < 1)
    (fun t ht ↦ (hφ_cd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hφ_cd t (Ioo_subset_Icc_self ht)).differentiableAt
      (by simp)).differentiableWithinAt)
  have hpos : 0 < deriv φ c := by
    have := hstrict ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hc_mem) hc_mem.1
    rwa [hd0] at this
  have hφ0 : φ 0 = lam⁻¹ := by simp [φ, F, hψ0, hS.conormal_imm p₀]
  have hφ1 : φ 1 = F y := by simp [φ]
  rw [hc_eq, hφ1, hφ0, sub_zero, div_one] at hpos
  linarith

/-- **Convexity of the height function**: on any open convex set `W ⊆ ker (ν p₀)` where
`0 < ν (ψ y) (f p₀)`, `F y = ν p₀ (f (ψ y))` is convex on `W`. -/
theorem IsHyperbolicAffineSphere.sectionGraph_convexOn
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W) (hW_conv : Convex ℝ W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    (hw_pos : ∀ y ∈ W, 0 < ν (ψ y) (f p₀)) :
    ConvexOn ℝ W (fun y ↦ ν p₀ (f (ψ y))) := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  refine ⟨hW_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x))
  have hline_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ x + t • (y - x)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ W := fun t ht ↦ by
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [heq]; exact hW_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hφ_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ t := fun t ht ↦
    ContDiffAt.comp (g := F) t (hF_on.contDiffAt (hW.mem_nhds (hseg t ht))) hline_cd.contDiffAt
  have hφ_conv : ConvexOn ℝ (Icc 0 1) φ :=
    convexOn_of_deriv2_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ_cd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hφ_cd t (interior_subset ht)).differentiableAt
        (by simp)).differentiableWithinAt)
      (fun t ht ↦ (((hφ_cd t (interior_subset ht)).derivWithin (m := 1)
        (by simp)).differentiableAt (by simp)).differentiableWithinAt)
      fun t ht ↦ by
        have htW := hseg t (interior_subset ht)
        have hform := hS.sectionGraph_deriv2_at p₀ hW hψ_sm hψ_sec (x := x) (v := y - x) htW
        have hlw : 0 < lam * ν (ψ (x + t • (y - x))) (f p₀) :=
          mul_pos hS.lam_pos (hw_pos _ htW)
        change 0 ≤ deriv (deriv φ) t
        nlinarith [sq_nonneg
          ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (x + s • (y - x))) t‖]
  have hpt := hφ_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
  have hcomb : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have h0 : φ 0 = F x := by simp [φ]
  have h1 : φ 1 = F y := by simp [φ]
  have hb_eq : x + b • (y - x) = a • x + b • y := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]; module
  rw [hcomb, h0, h1] at hpt
  simpa only [φ, hb_eq] using hpt

/-- **Radial Blaschke speed identity**: along a ray `s ↦ ψ (s • x)` in `W` where `w > 0`,
the squared Blaschke speed equals `-(lam * t)⁻¹ * d/dt log (φ t - t * φ' t)`. -/
theorem IsHyperbolicAffineSphere.sectionGraph_radial_speed_sq
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    {x : LinearMap.ker (ν p₀).toLinearMap} {t : ℝ} (ht_pos : 0 < t)
    (htW : t • x ∈ W) (hw : 0 < ν (ψ (t • x)) (f p₀)) :
    let φ : ℝ → ℝ := fun s ↦ ν p₀ (f (ψ (s • x)))
    ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (s • x)) t‖ ^ 2 =
      -(lam * t)⁻¹ * deriv (fun s ↦ Real.log (φ s - s * deriv φ s)) t := by
  intro φ
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hray_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ s • x) := contDiff_id.smul contDiff_const
  have hφ_at : ContDiffAt ℝ ∞ φ t :=
    ContDiffAt.comp (g := F) t (hF_on.contDiffAt (hW.mem_nhds htW)) hray_cd.contDiffAt
  have hφ_deriv : deriv φ t = fderiv ℝ F (t • x) x := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
    exact (((hF_on.contDiffAt (hW.mem_nhds htW)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hψ_rad_val : φ t - t * deriv φ t = (lam ^ 2 * ν (ψ (t • x)) (f p₀))⁻¹ := by
    have hleg := hS.sectionGraph_legendre_id p₀ hW hψ_sm hψ_sec htW
    have hsm : fderiv ℝ F (t • x) (t • x) = t * deriv φ t := by
      rw [map_smul, smul_eq_mul, hφ_deriv]
    rw [hsm] at hleg
    exact eq_inv_of_mul_eq_one_right hleg
  have hψ_rad_pos : 0 < φ t - t * deriv φ t := by
    rw [hψ_rad_val]; exact inv_pos.mpr (mul_pos (sq_pos_of_pos hS.lam_pos) hw)
  have hφ1 : HasDerivAt φ (deriv φ t) t := (hφ_at.differentiableAt (by simp)).hasDerivAt
  have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((hφ_at.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hψ_rad_deriv :
      HasDerivAt (fun s ↦ φ s - s * deriv φ s) (-(t * deriv (deriv φ) t)) t := by
    have hmul := (hasDerivAt_id' t).mul hφ2
    exact (hφ1.sub hmul).congr_deriv (by ring)
  have hlog_deriv : HasDerivAt (fun s ↦ Real.log (φ s - s * deriv φ s))
      (-(t * deriv (deriv φ) t) / (φ t - t * deriv φ t)) t :=
    hψ_rad_deriv.log hψ_rad_pos.ne'
  have hform := hS.sectionGraph_deriv2_at p₀ hW hψ_sm hψ_sec (x := (0 : H)) (v := x)
    (by simpa only [zero_add] using htW)
  have hzero : (fun s : ℝ ↦ ψ ((0 : H) + s • x)) = (fun s : ℝ ↦ ψ (s • x)) :=
    funext fun s ↦ by rw [zero_add]
  rw [norm_curveVelocity_congr hzero t] at hform
  simp only [zero_add] at hform
  rw [hlog_deriv.deriv, hψ_rad_val, hform]
  have hlam : lam ≠ 0 := hS.lam_pos.ne'
  have htn : t ≠ 0 := ht_pos.ne'
  have hwn : ν (ψ (t • x)) (f p₀) ≠ 0 := hw.ne'
  field_simp [hlam, htn, hwn]
  ring

/-- Along a ray in `W` with `0 < ν (ψ (t • y)) (f p₀)`, the quotient `t ↦ F (t • y) / t`
is strictly decreasing. -/
theorem IsHyperbolicAffineSphere.sectionGraph_radial_div_strictAntiOn
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW : IsOpen W)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W)
    (hψ_sec : ∀ y ∈ W, hS.sectionMap p₀ (ψ y) = y)
    {y : LinearMap.ker (ν p₀).toLinearMap} {s : Set ℝ} (hs_conv : Convex ℝ s)
    (hs_pos : ∀ t ∈ s, 0 < t)
    (hs_W : ∀ t ∈ s, t • y ∈ W)
    (hs_w : ∀ t ∈ s, 0 < ν (ψ (t • y)) (f p₀)) :
    StrictAntiOn (fun t : ℝ ↦ ν p₀ (f (ψ (t • y))) / t) s := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun z ↦ ν p₀ (f (ψ z))
  let φ : ℝ → ℝ := fun t ↦ F (t • y)
  have hF_on : ContDiffOn ℝ ∞ F W := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hray_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t • y) := contDiff_id.smul contDiff_const
  have hφ_at : ∀ t ∈ s, ContDiffAt ℝ ∞ φ t := fun t ht ↦
    ContDiffAt.comp (g := F) t (hF_on.contDiffAt (hW.mem_nhds (hs_W t ht))) hray_cd.contDiffAt
  have hcont : ContinuousOn (fun t : ℝ ↦ φ t / t) s := fun t ht ↦
    ((hφ_at t ht).continuousAt.div continuousAt_id (hs_pos t ht).ne').continuousWithinAt
  refine strictAntiOn_of_deriv_neg hs_conv hcont fun t ht ↦ ?_
  have hts : t ∈ s := interior_subset ht
  have ht_pos : 0 < t := hs_pos t hts
  have hdφ : HasDerivAt φ (fderiv ℝ F (t • y) y) t := by
    have hline : HasDerivAt (fun r : ℝ ↦ r • y) y t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    exact ((hF_on.contDiffAt (hW.mem_nhds (hs_W t hts))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hline
  have hd : HasDerivAt (fun r : ℝ ↦ φ r / r)
      ((fderiv ℝ F (t • y) y * t - φ t * 1) / t ^ 2) t :=
    hdφ.div (hasDerivAt_id' t) ht_pos.ne'
  rw [hd.deriv]
  have hleg := hS.sectionGraph_legendre_id p₀ hW hψ_sm hψ_sec (hs_W t hts)
  have hsm : fderiv ℝ F (t • y) (t • y) = fderiv ℝ F (t • y) y * t := by
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsm] at hleg
  have hdiff_pos : 0 < φ t - fderiv ℝ F (t • y) y * t := by
    have hlw : 0 < lam ^ 2 * ν (ψ (t • y)) (f p₀) :=
      mul_pos (sq_pos_of_pos hS.lam_pos) (hs_w t hts)
    nlinarith
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos ht_pos)

/-- Given an open set `U` on which `proj = sectionMap p₀` is injective and `ν p (f p₀) ≠ 0`,
`proj '' U` is open and admits a smooth inverse `ψ` mapping `proj '' U` back onto `U`. -/
lemma IsHyperbolicAffineSphere.exists_smooth_inverse_on_image [FiniteDimensional ℝ V]
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {U : Set M} (hU_open : IsOpen U) (hinj : Set.InjOn (hS.sectionMap p₀) U)
    (hw : ∀ p ∈ U, ν p (f p₀) ≠ 0) :
    IsOpen (hS.sectionMap p₀ '' U) ∧
      ∃ ψ : LinearMap.ker (ν p₀).toLinearMap → M,
        ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ
          (hS.sectionMap p₀ '' U) ∧
        (∀ p ∈ U, ψ (hS.sectionMap p₀ p) = p) ∧
        (∀ y ∈ hS.sectionMap p₀ '' U, ψ y ∈ U ∧ hS.sectionMap p₀ (ψ y) = y) := by
  let _ : Nonempty M := ⟨p₀⟩
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let ψ : H → M := Function.invFunOn proj U
  have hopen : IsOpen (proj '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hpU, rfl⟩
    obtain ⟨V_p, W_p, ψ_p, _, hpV, hW_o, hprojpW, hψ_sm, hV_prop, hW_prop⟩ :=
      hS.exists_local_sectionGraph p₀ p (hw p hpU)
    let W' : Set H := W_p ∩ ψ_p ⁻¹' U
    have hW'_open : IsOpen W' := hψ_sm.continuousOn.isOpen_inter_preimage hW_o hU_open
    have hprojpW' : proj p ∈ W' :=
      ⟨hprojpW, by change ψ_p (proj p) ∈ U; rw [(hV_prop p hpV).2.1]; exact hpU⟩
    refine Filter.mem_of_superset (hW'_open.mem_nhds hprojpW') fun y hy ↦ ?_
    exact ⟨ψ_p y, hy.2, (hW_prop y hy.1).2⟩
  have hright : ∀ y ∈ proj '' U, ψ y ∈ U ∧ proj (ψ y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hleft : ∀ p ∈ U, ψ (proj p) = p := fun p hp ↦
    hinj (hright (proj p) ⟨p, hp, rfl⟩).1 hp (hright (proj p) ⟨p, hp, rfl⟩).2
  have hsm : ContMDiffOn 𝓘(ℝ, H) (𝓡 n) ∞ ψ (proj '' U) := fun y hy ↦ by
    obtain ⟨p, hpU, rfl⟩ := hy
    obtain ⟨V_p, W_p, ψ_p, _, hpV, hW_o, hprojpW, hψ_sm, hV_prop, hW_prop⟩ :=
      hS.exists_local_sectionGraph p₀ p (hw p hpU)
    let W' : Set H := W_p ∩ ψ_p ⁻¹' U
    have hW'_open : IsOpen W' := hψ_sm.continuousOn.isOpen_inter_preimage hW_o hU_open
    have hprojpW' : proj p ∈ W' :=
      ⟨hprojpW, by change ψ_p (proj p) ∈ U; rw [(hV_prop p hpV).2.1]; exact hpU⟩
    have heq : ψ =ᶠ[𝓝 (proj p)] ψ_p := by
      filter_upwards [hW'_open.mem_nhds hprojpW'] with z hz
      have hψp_U : ψ_p z ∈ U := hz.2
      have hprojz : proj (ψ_p z) = z := (hW_prop z hz.1).2
      calc ψ z = ψ (proj (ψ_p z)) := by rw [hprojz]
        _ = ψ_p z := hleft (ψ_p z) hψp_U
    exact ((hψ_sm.contMDiffAt (hW_o.mem_nhds hprojpW)).congr_of_eventuallyEq heq).contMDiffWithinAt
  exact ⟨hopen, ψ, hsm, hleft, hright⟩

/-- Uniform lower bounds `lam⁻¹ ≤ w p` and `lam⁻¹ ≤ u p` and radial slope bound
`dF_x(x) ≥ F(x) - lam⁻¹` on any convex open domain `Ω` containing `0` with smooth section `ψ`
satisfying `ψ 0 = p₀` and `0 < w (ψ y)`. -/
lemma IsHyperbolicAffineSphere.sectionGraph_bounds_on_convex
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {Ω : Set (LinearMap.ker (ν p₀).toLinearMap)} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω)
    (h0 : (0 : LinearMap.ker (ν p₀).toLinearMap) ∈ Ω)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ Ω)
    (hψ_sec : ∀ y ∈ Ω, hS.sectionMap p₀ (ψ y) = y)
    (hψ0 : ψ 0 = p₀)
    (hw_pos : ∀ y ∈ Ω, 0 < ν (ψ y) (f p₀)) :
    ∀ x ∈ Ω,
      lam⁻¹ ≤ ν (ψ x) (f p₀) ∧
      lam⁻¹ ≤ ν p₀ (f (ψ x)) ∧
      ν p₀ (f (ψ x)) - lam⁻¹ ≤ fderiv ℝ (fun y ↦ ν p₀ (f (ψ y))) x x := by
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have hF_on : ContDiffOn ℝ ∞ F Ω := hS.contDiffOn_sectionHeight p₀ hψ_sm
  have hF0 : F 0 = lam⁻¹ := by dsimp only [F]; rw [hψ0, hS.conormal_imm p₀]
  have hdF0 : ∀ v : H, fderiv ℝ F 0 v = 0 := fun v ↦ by
    have h1 := hS.sectionGraph_conormal_eval p₀ hΩ_open hψ_sm hψ_sec h0 v
    rw [hψ0, hS.conormal_imm p₀, mul_inv_cancel₀ hS.lam_pos.ne'] at h1
    have hv0 : ν p₀ (v : V) = 0 := v.2
    rw [hv0] at h1
    linarith
  intro x hx
  let φ : ℝ → ℝ := fun t ↦ F (t • x)
  have hray_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t • x) := contDiff_id.smul contDiff_const
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ Ω := fun t ht ↦ by
    have h1 := hΩ_conv h0 hx (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    simpa only [smul_zero, zero_add] using h1
  have hφ_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ t := fun t ht ↦
    ContDiffAt.comp (g := F) t (hF_on.contDiffAt (hΩ_open.mem_nhds (hseg t ht))) hray_cd.contDiffAt
  have hφ_deriv :
      ∀ t ∈ Icc (0 : ℝ) 1, deriv φ t = fderiv ℝ F (t • x) x := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
    exact (((hF_on.contDiffAt (hΩ_open.mem_nhds (hseg t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hmono : MonotoneOn (deriv φ) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hφ_cd t ht).derivWithin (m := 1) (by simp)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (((hφ_cd t (interior_subset ht)).derivWithin (m := 1)
        (by simp)).differentiableAt (by simp)).differentiableWithinAt)
      fun t ht ↦ by
        have htΩ := hseg t (interior_subset ht)
        have hform := hS.sectionGraph_deriv2_at p₀ hΩ_open hψ_sm hψ_sec
          (x := (0 : H)) (v := x) (by simpa only [zero_add] using htΩ)
        have hzero : (fun s : ℝ ↦ ψ ((0 : H) + s • x)) = (fun s : ℝ ↦ ψ (s • x)) :=
          funext fun s ↦ by rw [zero_add]
        rw [norm_curveVelocity_congr hzero t] at hform
        simp only [zero_add] at hform
        have hlw : 0 < lam * ν (ψ (t • x)) (f p₀) := mul_pos hS.lam_pos (hw_pos _ htΩ)
        nlinarith [sq_nonneg
          ‖TauCeti.Manifold.curveVelocity (𝓡 n) (fun s : ℝ ↦ ψ (s • x)) t‖]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ (zero_lt_one : (0 : ℝ) < 1)
    (fun t ht ↦ (hφ_cd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hφ_cd t (Ioo_subset_Icc_self ht)).differentiableAt
      (by simp)).differentiableWithinAt)
  have hφ0 : φ 0 = lam⁻¹ := by simp [φ, hF0]
  have hφ1 : φ 1 = F x := by simp [φ]
  have hderiv0 : deriv φ 0 = 0 := by
    rw [hφ_deriv 0 ⟨le_rfl, zero_le_one⟩, zero_smul, hdF0]
  have hderiv1 : deriv φ 1 = fderiv ℝ F x x := by
    rw [hφ_deriv 1 ⟨zero_le_one, le_rfl⟩, one_smul]
  have hslope_le : F x - lam⁻¹ ≤ fderiv ℝ F x x := by
    have h1 := hmono (Ioo_subset_Icc_self hc_mem) ⟨zero_le_one, le_rfl⟩ hc_mem.2.le
    rw [hc_eq, hφ1, hφ0, sub_zero, div_one, hderiv1] at h1
    exact h1
  have hFx_ge : lam⁻¹ ≤ F x := by
    have h1 := hmono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hc_mem) hc_mem.1.le
    rw [hderiv0, hc_eq, hφ1, hφ0, sub_zero, div_one] at h1
    linarith
  have hw_ge : lam⁻¹ ≤ ν (ψ x) (f p₀) := by
    have hleg := hS.sectionGraph_legendre_id p₀ hΩ_open hψ_sm hψ_sec hx
    have hdiff_le : F x - fderiv ℝ F x x ≤ lam⁻¹ := by linarith
    have hdiff_pos : 0 < F x - fderiv ℝ F x x := by
      have hlw : 0 < lam ^ 2 * ν (ψ x) (f p₀) :=
        mul_pos (sq_pos_of_pos hS.lam_pos) (hw_pos x hx)
      nlinarith
    have h1 : lam * (F x - fderiv ℝ F x x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hdiff_le hS.lam_pos.le
      rwa [mul_inv_cancel₀ hS.lam_pos.ne'] at this
    have h2 : 0 < lam * (F x - fderiv ℝ F x x) := mul_pos hS.lam_pos hdiff_pos
    have h3 : (lam * (F x - fderiv ℝ F x x)) * (lam * ν (ψ x) (f p₀)) = 1 := by
      dsimp only [F] at hleg ⊢; linarith
    have h4 : 1 ≤ lam * ν (ψ x) (f p₀) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hS.lam_pos).le
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hS.lam_pos.ne', one_mul] at h5
  exact ⟨hw_ge, hFx_ge, hslope_le⟩

/-- **Unified extension lemma**: given a diffeomorphism `proj : N ≃ W_N` with `0 < w` on `N`,
a bounded open convex `W` with `0 ∈ W` and `closure W ⊆ W_N`, and a threshold `t₁ > lam⁻¹`
strictly below `F` on `frontier W`, the connected sublevel `U_{t₁}` equals
`ψ '' {y ∈ W | F y < t₁}` (hence is convex in `H`, injective under `proj`, and has compact
closure). -/
lemma IsHyperbolicAffineSphere.sectionSublevel_eq_image_of_convex_nbhd
    [T2Space M] [FiniteDimensional ℝ V]
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {N : Set M} (hN_open : IsOpen N)
    {W_N : Set (LinearMap.ker (ν p₀).toLinearMap)} (_hWN_open : IsOpen W_N)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ W_N)
    (hN_prop : ∀ q ∈ N, hS.sectionMap p₀ q ∈ W_N ∧
      ψ (hS.sectionMap p₀ q) = q ∧ 0 < ν q (f p₀))
    (hWN_prop : ∀ y ∈ W_N, ψ y ∈ N ∧ hS.sectionMap p₀ (ψ y) = y)
    (hψ0 : ψ 0 = p₀)
    {W : Set (LinearMap.ker (ν p₀).toLinearMap)} (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hW_bdd : Bornology.IsBounded W) (h0W : (0 : LinearMap.ker (ν p₀).toLinearMap) ∈ W)
    (hW_cl_sub : closure W ⊆ W_N)
    {t₁ : ℝ} (ht₁ : lam⁻¹ < t₁)
    (hfr : ∀ y ∈ frontier W, t₁ < ν p₀ (f (ψ y))) :
    let S := {y ∈ W | ν p₀ (f (ψ y)) < t₁}
    sectionSublevel f ν p₀ t₁ = ψ '' S ∧
      hS.sectionMap p₀ '' sectionSublevel f ν p₀ t₁ = S ∧
      Convex ℝ S ∧
      Set.InjOn (hS.sectionMap p₀) (sectionSublevel f ν p₀ t₁) ∧
      (∀ p ∈ sectionSublevel f ν p₀ t₁, 0 < ν p (f p₀)) ∧
      IsCompact (closure (sectionSublevel f ν p₀ t₁)) := by
  intro S
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have hF_conv : ConvexOn ℝ W F :=
    hS.sectionGraph_convexOn p₀ hW_open hW_conv
      (hψ_sm.mono (subset_closure.trans hW_cl_sub))
      (fun y hy ↦ (hWN_prop y (hW_cl_sub (subset_closure hy))).2)
      fun y hy ↦ (hN_prop (ψ y) (hWN_prop y (hW_cl_sub (subset_closure hy))).1).2.2
  have hS_conv : Convex ℝ S := hF_conv.convex_lt t₁
  have hF_cont : ContinuousOn F W_N :=
    ((ν p₀).continuous.comp hS.contMDiff_imm.continuous).comp_continuousOn hψ_sm.continuousOn
  have hS_open : IsOpen S := by
    have h1 : S = W ∩ F ⁻¹' Iio t₁ := rfl
    rw [h1]
    exact (hF_cont.mono (subset_closure.trans hW_cl_sub)).isOpen_inter_preimage hW_open isOpen_Iio
  have h0S : (0 : H) ∈ S :=
    ⟨h0W, by change ν p₀ (f (ψ 0)) < t₁; rw [hψ0, hS.conormal_imm p₀]; exact ht₁⟩
  have hψS_eq : ψ '' S = N ∩ proj ⁻¹' S := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨y, hyS, rfl⟩
      have hyWN : y ∈ W_N := hW_cl_sub (subset_closure hyS.1)
      exact ⟨(hWN_prop y hyWN).1, by
        change hS.sectionMap p₀ (ψ y) ∈ S; rw [(hWN_prop y hyWN).2]; exact hyS⟩
    · rintro ⟨hqN, hqS⟩
      exact ⟨proj q, hqS, (hN_prop q hqN).2.1⟩
  have hψS_open : IsOpen (ψ '' S) := by
    rw [hψS_eq]
    exact hN_open.inter (hS_open.preimage (hS.contMDiff_sectionMap p₀).continuous)
  have hψS_sub : ψ '' S ⊆ sectionSublevel f ν p₀ t₁ :=
    (hS_conv.isPreconnected.image ψ
      (hψ_sm.continuousOn.mono fun y hy ↦
        hW_cl_sub (subset_closure hy.1))).subset_connectedComponentIn
      ⟨0, h0S, hψ0⟩ (by rintro _ ⟨y, hyS, rfl⟩; exact hyS.2)
  have hclW_comp : IsCompact (closure W) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hW_bdd.closure
  have hψclW_comp : IsCompact (ψ '' closure W) :=
    hclW_comp.image_of_continuousOn (hψ_sm.continuousOn.mono hW_cl_sub)
  have hS_sub_clW : S ⊆ closure W := fun y hy ↦ subset_closure hy.1
  have hψS_closed_in : sectionSublevel f ν p₀ t₁ ∩ closure (ψ '' S) ⊆ ψ '' S := by
    rintro q ⟨hqU, hq_cl⟩
    have hq_im : q ∈ ψ '' closure W :=
      hψclW_comp.isClosed.closure_subset_iff.mpr (image_mono hS_sub_clW) hq_cl
    obtain ⟨y, hy_clW, rfl⟩ := hq_im
    have hFy_lt : F y < t₁ := sectionSublevel_lt p₀ hqU
    have hyW : y ∈ W := by
      by_contra hnotW
      have hy_fr : y ∈ frontier W := ⟨hy_clW, by rwa [hW_open.interior_eq]⟩
      linarith [hfr y hy_fr]
    exact ⟨y, ⟨hyW, hFy_lt⟩, rfl⟩
  have hU_eq : sectionSublevel f ν p₀ t₁ = ψ '' S := by
    have hconn : IsPreconnected (sectionSublevel f ν p₀ t₁) :=
      isPreconnected_connectedComponentIn
    have hU_sub : sectionSublevel f ν p₀ t₁ ⊆ ψ '' S ∪ (closure (ψ '' S))ᶜ := by
      intro q hqU
      by_cases hq : q ∈ closure (ψ '' S)
      · exact Or.inl (hψS_closed_in ⟨hqU, hq⟩)
      · exact Or.inr hq
    have hdisj :
        (sectionSublevel f ν p₀ t₁ ∩ (ψ '' S ∩ (closure (ψ '' S))ᶜ)).Nonempty →
          False := by
      rintro ⟨q, -, h1, h2⟩; exact h2 (subset_closure h1)
    by_contra hne
    have hdiff : (sectionSublevel f ν p₀ t₁ ∩ (closure (ψ '' S))ᶜ).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      refine hne (Subset.antisymm (fun q hqU ↦ ?_) hψS_sub)
      rcases hU_sub hqU with h | h
      · exact h
      · have hqmem : q ∈ sectionSublevel f ν p₀ t₁ ∩ (closure (ψ '' S))ᶜ :=
          ⟨hqU, h⟩
        rw [hempty] at hqmem
        exact False.elim hqmem
    exact hdisj (hconn (ψ '' S) (closure (ψ '' S))ᶜ hψS_open
      isClosed_closure.isOpen_compl hU_sub
      ⟨p₀, hS.mem_sectionSublevel_self p₀ ht₁, ⟨0, h0S, hψ0⟩⟩ hdiff)
  have him_eq : proj '' sectionSublevel f ν p₀ t₁ = S := by
    rw [hU_eq]; ext y; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
      dsimp only [proj]
      rwa [(hWN_prop z (hW_cl_sub (subset_closure hzS.1))).2]
    · intro hyS
      exact ⟨ψ y, ⟨y, hyS, rfl⟩, (hWN_prop y (hW_cl_sub (subset_closure hyS.1))).2⟩
  have hinj : Set.InjOn proj (sectionSublevel f ν p₀ t₁) := by
    rw [hU_eq]
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
    dsimp only [proj] at heq
    rw [(hWN_prop y₁ (hW_cl_sub (subset_closure hy₁.1))).2,
      (hWN_prop y₂ (hW_cl_sub (subset_closure hy₂.1))).2] at heq
    rw [heq]
  have hw_pos : ∀ p ∈ sectionSublevel f ν p₀ t₁, 0 < ν p (f p₀) := by
    rw [hU_eq]
    rintro _ ⟨y, hyS, rfl⟩
    exact (hN_prop (ψ y) (hWN_prop y (hW_cl_sub (subset_closure hyS.1))).1).2.2
  have hcl_comp : IsCompact (closure (sectionSublevel f ν p₀ t₁)) := by
    rw [hU_eq]
    exact hψclW_comp.of_isClosed_subset isClosed_closure
      (hψclW_comp.isClosed.closure_subset_iff.mpr (image_mono hS_sub_clW))
  exact ⟨hU_eq, him_eq, hS_conv, hinj, hw_pos, hcl_comp⟩

end GraphCalculus

end TauCeti

end
