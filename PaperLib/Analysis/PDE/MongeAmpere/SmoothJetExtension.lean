module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Smooth Jet Extension, Hestenes Extension, and `W^{k+1,q}` Boundary Regularity

standard Lean axioms Layer-3 analysis infrastructure connecting interior `C^k` regularity,
continuous derivative
jets up to the boundary, Hestenes global `C^k(\mathbb{R}^n)` extensions on bounded uniformly convex
`C^{\max(k,2)}` domains, and supercritical Sobolev `W^{k+1,q}(\Omega)` (`n < q < \infty`) boundary
regularity including Hessian positive-definiteness up to the boundary:

1. **Convex-domain jet extension to `closure Ω`**
   (`uniqueDiffOn_closure_of_isOpen_convex`, `hasFTaylorSeriesUpToOn_closure_of_contDiffOn`,
   `contDiffOn_closure_of_continuous_iteratedFDeriv`,
   `iteratedFDerivWithin_closure_eq_of_continuous_jet`):
   On any nonempty open convex set `Ω ⊆ E` in a real normed space `E`, `UniqueDiffOn ℝ (closure Ω)`
   holds, and any `u ∈ C^k(Ω)` whose iterated Fréchet derivatives `iteratedFDeriv ℝ m u` (`m ≤ k`)
   admit continuous extensions `J m` to `closure Ω` satisfies `HasFTaylorSeriesUpToOn k u J`
   and `ContDiffOn ℝ k u (closure Ω)`.
2. **Global `C^k(ℝⁿ)` Hestenes extension from `closure Ω`**
   (`exists_contDiff_extension_of_contDiffOn_closure`):
   On any uniformly convex domain `Ω ⊆ ℝⁿ` of class `C^{\max(k, 2)}` (`n ≥ 1`), every function
   `u` with `ContDiffOn ℝ k u (closure Ω)` extends to a compactly supported `u_ext : ℝⁿ → ℝ`
   with `ContDiff ℝ k u_ext`, `HasCompactSupport u_ext`, `Set.EqOn u_ext u (closure Ω)`, and
   matching iterated derivatives
   `iteratedFDeriv ℝ m u_ext x = iteratedFDerivWithin ℝ m u (closure Ω) x` for all `m ≤ k` and
   `x ∈ closure Ω`.
3. **Supercritical Sobolev `W^{k+1,q}(Ω)` (`n < q < ∞`) to global `C^k(ℝⁿ)` representative and
   boundary Hessian positivity**
   (`exists_contDiff_extension_of_wkp_supercritical`,
   `mongeAmpereHessian_posDef_on_closure_of_wkp_supercritical`):
   If `Ω ⊆ ℝⁿ` is a uniformly convex domain of class `C^{\max(k, 2)}`, `n < q < ∞`, and
   `u ∈ C(closure Ω) ∩ W^{k+1,q}(Ω)`, then `u` is `C^k` on `closure Ω` and admits a compactly
   supported `C^k(ℝⁿ)` extension `u_ext` agreeing with `u` on `closure Ω`, whose gradient,
   Hessian, and Monge–Ampère determinant agree with those of `u` on `Ω` and are the interior
   limits of those of `u` at every point of `closure Ω`. Moreover, when `2 ≤ k`,
   `ConvexOn ℝ Ω u`, and `c ≤ mongeAmpereDet u` on `Ω` (`c > 0`), the extended Hessian satisfies
   `(mongeAmpereHessian u_ext x).PosDef` and `c ≤ mongeAmpereDet u_ext x` at every
   `x ∈ closure Ω`.
4. **Under standard Lean axioms, positive and negative witnesses on `ball 0 1 ⊆ ℝ²`**
   (`smoothJetExtension_unitBall_witness`, `smoothJetExtension_boundary_blowup_counterexample`).

## Main declarations

* `TauCeti.PDE.uniqueDiffOn_closure_of_isOpen_convex`
* `TauCeti.PDE.hasFTaylorSeriesUpToOn_closure_of_contDiffOn`
* `TauCeti.PDE.contDiffOn_closure_of_continuous_iteratedFDeriv`
* `TauCeti.PDE.iteratedFDerivWithin_closure_eq_of_continuous_jet`
* `TauCeti.PDE.exists_contDiff_extension_of_contDiffOn_closure`
* `TauCeti.PDE.exists_contDiff_extension_of_wkp_supercritical`
* `TauCeti.PDE.mongeAmpereHessian_posDef_on_closure_of_wkp_supercritical`
* `TauCeti.PDE.smoothJetExtension_unitBall_witness`
* `TauCeti.PDE.smoothJetExtension_boundary_blowup_counterexample`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  isUniformlyConvexDomainOfClass_ball isUniformlyConvexDomainOfClass_iff mongeAmpereDet
  mongeAmpereDet_mongeAmpereParaboloid mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Bornology Filter InnerProductSpace Matrix MeasureTheory Metric Module Set
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace

/-! ### Section 1: Convex-domain jet extension to `closure Ω` -/

section ConvexJetExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closure of any nonempty open convex set in a real normed space has unique derivatives. -/
theorem uniqueDiffOn_closure_of_isOpen_convex {Ω : Set E}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩc : Convex ℝ Ω) :
    UniqueDiffOn ℝ (closure Ω) :=
  uniqueDiffOn_convex hΩc.closure (hΩne.mono (interior_maximal subset_closure hΩo))

/-- **Convex-domain jet extension to `closure Ω`.**
If `Ω ⊆ E` is open and convex, `u : E → F` is `C^k` on `Ω` and continuous on `closure Ω`, and its
iterated Fréchet derivatives `iteratedFDeriv ℝ m u` (`m ≤ k`) admit continuous extensions
`J · m` to `closure Ω`, then `J` is a `C^k` formal Taylor series of `u` on `closure Ω`. -/
theorem hasFTaylorSeriesUpToOn_closure_of_contDiffOn {Ω : Set E} {k : ℕ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {u : E → F} {J : E → FormalMultilinearSeries ℝ E F}
    (hu_cd : ContDiffOn ℝ k u Ω) (hu_c : ContinuousOn u (closure Ω))
    (hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (closure Ω))
    (hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u) Ω) :
    HasFTaylorSeriesUpToOn (k : ℕ∞ω) u J (closure Ω) := by
  have hzero : ∀ x ∈ closure Ω, (J x 0).curry0 = u x := by
    intro x hx
    have h1 : ContinuousOn (fun y ↦ (J y 0).curry0) (closure Ω) :=
      (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hJ_c 0 (Nat.zero_le k))
    have heq_Ω : Set.EqOn (fun y ↦ (J y 0).curry0) u Ω := fun y hy ↦ by
      have h0 : J y 0 = iteratedFDeriv ℝ 0 u y := hJ_eq 0 (Nat.zero_le k) hy
      change (J y 0).curry0 = u y
      rw [h0]
      simp [iteratedFDeriv_zero_eq_comp]
    have hlim1 : Tendsto (fun y ↦ (J y 0).curry0) (𝓝[Ω] x) (𝓝 ((J x 0).curry0)) :=
      (h1 x hx).mono_left (nhdsWithin_mono x subset_closure)
    have hlim2 : Tendsto u (𝓝[Ω] x) (𝓝 (u x)) :=
      (hu_c x hx).mono_left (nhdsWithin_mono x subset_closure)
    have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact tendsto_nhds_unique hlim1 (hlim2.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
      (heq_Ω hy).symm))
  refine ⟨hzero, fun m hm x hx ↦ ?_, fun m hm ↦ hJ_c m (by exact_mod_cast hm)⟩
  have hmk : m < k := by exact_mod_cast hm
  have hdiff_Ω : DifferentiableOn ℝ (fun y ↦ J y m) Ω := by
    refine ((hu_cd.differentiableOn_iteratedFDerivWithin
      (m := m) (by exact_mod_cast hmk) hΩo.uniqueDiffOn).congr fun y hy ↦ ?_)
    have hJm : J y m = iteratedFDeriv ℝ m u y := hJ_eq m hmk.le hy
    rw [hJm, iteratedFDerivWithin_of_isOpen m hΩo hy]
  have hfderiv_eq : Set.EqOn (fderiv ℝ (fun y ↦ J y m))
      (fun y ↦ (J y (m + 1)).curryLeft) Ω := by
    intro y hy
    have hcongr : (fun z ↦ J z m) =ᶠ[𝓝 y] iteratedFDeriv ℝ m u :=
      Filter.eventuallyEq_of_mem (hΩo.mem_nhds hy) fun z hz ↦ hJ_eq m hmk.le hz
    have hJm1 : J y (m + 1) = iteratedFDeriv ℝ (m + 1) u y := hJ_eq (m + 1) hmk hy
    rw [hcongr.fderiv_eq, fderiv_iteratedFDeriv]
    change (iteratedFDeriv ℝ (m + 1) u y).curryLeft = (J y (m + 1)).curryLeft
    rw [hJm1]
  have htend : Tendsto (fderiv ℝ (fun y ↦ J y m)) (𝓝[Ω] x) (𝓝 ((J x (m + 1)).curryLeft)) := by
    have hcont_cur : ContinuousOn (fun y ↦ (J y (m + 1)).curryLeft) (closure Ω) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
        ).continuous.comp_continuousOn (hJ_c (m + 1) hmk)
    refine ((hcont_cur x hx).mono_left (nhdsWithin_mono x subset_closure)).congr' ?_
    exact eventually_nhdsWithin_of_forall fun y hy ↦ (hfderiv_eq hy).symm
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff_Ω hΩc hΩo
    (fun y hy ↦ (hJ_c m hmk.le y hy).mono subset_closure) htend

/-- **Convex-domain `C^k(closure Ω)` regularity from continuous derivative extensions.**
If `Ω ⊆ E` is open and convex, `u : E → F` is `C^k` on `Ω` and continuous on `closure Ω`, and each
`iteratedFDeriv ℝ m u` (`m ≤ k`) admits a continuous extension to `closure Ω`, then
`ContDiffOn ℝ k u (closure Ω)`. -/
theorem contDiffOn_closure_of_continuous_iteratedFDeriv {Ω : Set E} {k : ℕ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {u : E → F} (hu_cd : ContDiffOn ℝ k u Ω) (hu_c : ContinuousOn u (closure Ω))
    (h_ext : ∀ m ≤ k, ∃ Jm : E → (E [×m]→L[ℝ] F),
      ContinuousOn Jm (closure Ω) ∧ Set.EqOn Jm (iteratedFDeriv ℝ m u) Ω) :
    ContDiffOn ℝ k u (closure Ω) := by
  classical
  let J : E → FormalMultilinearSeries ℝ E F := fun x m ↦
    if hm : m ≤ k then (h_ext m hm).choose x else 0
  have hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (closure Ω) := fun m hm ↦ by
    simpa only [J, hm, ↓reduceDIte] using (h_ext m hm).choose_spec.1
  have hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u) Ω := fun m hm ↦ by
    simpa only [J, hm, ↓reduceDIte] using (h_ext m hm).choose_spec.2
  exact (hasFTaylorSeriesUpToOn_closure_of_contDiffOn hΩo hΩc hu_cd hu_c hJ_c hJ_eq).contDiffOn

/-- On a nonempty open convex set `Ω ⊆ E`, the within-`closure Ω` iterated derivatives of `u`
coincide pointwise on `closure Ω` with any continuous extension `J` of the interior derivatives. -/
theorem iteratedFDerivWithin_closure_eq_of_continuous_jet {Ω : Set E} {k : ℕ}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩc : Convex ℝ Ω)
    {u : E → F} {J : E → FormalMultilinearSeries ℝ E F}
    (hu_cd : ContDiffOn ℝ k u Ω) (hu_c : ContinuousOn u (closure Ω))
    (hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (closure Ω))
    (hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u) Ω)
    {m : ℕ} (hm : m ≤ k) {x : E} (hx : x ∈ closure Ω) :
    iteratedFDerivWithin ℝ m u (closure Ω) x = J x m :=
  ((hasFTaylorSeriesUpToOn_closure_of_contDiffOn hΩo hΩc hu_cd hu_c hJ_c hJ_eq
      ).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm)
      (uniqueDiffOn_closure_of_isOpen_convex hΩo hΩne hΩc) hx).symm

end ConvexJetExtension

/-! ### Section 2: Global `C^k(ℝⁿ)` Hestenes extension from `closure Ω` -/

section HestenesGlobalExtension

/-- Householder orthogonal reflection sending a unit vector `u` to a unit vector `w`. -/
private lemma exists_lie_map_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, R u = w := by
  by_cases huw : u = w
  · exact ⟨LinearIsometryEquiv.refl ℝ E, huw⟩
  let a : E := u - w
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huw)
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring }
  have hinv : ∀ x : E, f (f x) = x := fun x ↦ by
    have hinner : ⟪a, f x⟫_ℝ = -⟪a, x⟫_ℝ := by
      change ⟪a, x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ = -⟪a, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_ne]; ring
    change f x - (2 * ⟪a, f x⟫_ℝ / ‖a‖ ^ 2) • a = x
    rw [hinner, show 2 * -⟪a, x⟫_ℝ / ‖a‖ ^ 2 = -(2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x a, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ha_ne]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  refine ⟨LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm, ?_⟩
  change u - (2 * ⟪a, u⟫_ℝ / ‖a‖ ^ 2) • a = w
  have hnum : 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  rw [hnum, div_self (pow_ne_zero 2 ha_ne), one_smul]; dsimp only [a]; abel

/-- Helper: points in the closed half-space side of a local defining-function flattening chart
map into `closure Ω`. -/
private lemma mapsTo_closure_of_flattening {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (Esplit : EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - 1)))
    (hΦ_fst : ∀ x, (Esplit (Φ x)).1 = -(c * ρ x))
    (ph : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hph_toFun : (ph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = Φ)
    {V₀ : Set (EuclideanSpace ℝ (Fin n))} (hV₀_open : IsOpen V₀)
    (hV₀_tgt : ∀ y ∈ V₀, y ∈ ph.target)
    (hV₀_W : ∀ y ∈ V₀, ph.symm y ∈ W) :
    Set.MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦ ph.symm (Esplit.symm z))
      (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin (n - 1))) ∩
        (Esplit.symm ⁻¹' V₀)) (closure Ω) := by
  intro z ⟨hz_up, hz_V⟩
  have hV_open : IsOpen (Esplit.symm ⁻¹' V₀) := hV₀_open.preimage Esplit.symm.continuous
  have htgt : Esplit.symm z ∈ ph.target := hV₀_tgt _ hz_V
  have hΦ_val : Φ (ph.symm (Esplit.symm z)) = Esplit.symm z := by
    rw [← hph_toFun]; exact ph.right_inv htgt
  have hz1_nonneg : 0 ≤ z.1 := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz_up
  have hρ_nonpos : ρ (ph.symm (Esplit.symm z)) ≤ 0 := by
    have h1 : -(c * ρ (ph.symm (Esplit.symm z))) = z.1 := by
      rw [← hΦ_fst, hΦ_val, Esplit.apply_symm_apply]
    nlinarith
  rcases lt_or_eq_of_le hρ_nonpos with hlt | _
  · exact subset_closure ((hsign _ (hV₀_W _ hz_V)).mpr hlt)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin (n - 1)) := fun t ↦ (t, z.2)
    have hγ_cont : Continuous γ := continuous_id.prodMk continuous_const
    have hγ_z1 : γ z.1 = z := Prod.ext rfl rfl
    have hcont : ContinuousAt (fun t : ℝ ↦ ph.symm (Esplit.symm (γ t))) z.1 := by
      have h1 : ContinuousAt (fun w ↦ ph.symm (Esplit.symm w)) (γ z.1) := by
        rw [hγ_z1]
        exact (ph.symm.continuousAt htgt).comp Esplit.symm.continuous.continuousAt
      exact h1.comp hγ_cont.continuousAt
    have hball_ev : ∀ᶠ t in 𝓝 z.1,
        dist (ph.symm (Esplit.symm (γ t))) (ph.symm (Esplit.symm z)) < ε := by
      have hev := hcont.eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [hev] with t ht
      rw [hγ_z1] at ht
      exact Metric.mem_ball.mp ht
    have hV_ev : ∀ᶠ t in 𝓝 z.1, Esplit.symm (γ t) ∈ V₀ := by
      have h1 : γ ⁻¹' (Esplit.symm ⁻¹' V₀) ∈ 𝓝 z.1 :=
        hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ_z1]; exact hV_open.mem_nhds hz_V)
      exact h1
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hball_ev.and hV_ev)
    set t₁ : ℝ := z.1 + δ / 2
    have ht₁_dist : dist t₁ z.1 < δ := by
      rw [Real.dist_eq, show t₁ - z.1 = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    obtain ⟨hdist_lt, ht₁_V⟩ := hδ_prop ht₁_dist
    have ht₁_Φ : Φ (ph.symm (Esplit.symm (γ t₁))) = Esplit.symm (γ t₁) := by
      rw [← hph_toFun]; exact ph.right_inv (hV₀_tgt _ ht₁_V)
    have ht₁_ρ : ρ (ph.symm (Esplit.symm (γ t₁))) < 0 := by
      have h1 : -(c * ρ (ph.symm (Esplit.symm (γ t₁)))) = t₁ := by
        rw [← hΦ_fst, ht₁_Φ, Esplit.apply_symm_apply]
      have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [half_pos hδ]
      nlinarith
    exact ⟨ph.symm (Esplit.symm (γ t₁)), (hsign _ (hV₀_W _ ht₁_V)).mpr ht₁_ρ, by
      rwa [dist_comm]⟩

/-- Local `C^k` diffeomorphic flattening of `closure Ω` near a boundary point `x₀ ∈ frontier Ω`
onto the closed upper half-space `upperHalfSpace (EuclideanSpace ℝ (Fin (n - 1)))`, valid for
every dimension `n ≥ 1` and every `k : ℕ`. -/
private lemma exists_local_flattening_extension {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass ((max k 2 : ℕ) : WithTop ℕ∞) Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ k u (closure Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiff ℝ k g ∧
      ∀ x ∈ U, x ∈ closure Ω → g x = u x := by
  obtain ⟨hn, -, -, -, -, W, ρ, -, hW, hcl, hρ2, hρk, -, hsign, hfr, -⟩ :=
    (isUniformlyConvexDomainOfClass_iff _ Ω).mp hΩ
  have hx₀W : x₀ ∈ W := hcl (frontier_subset_closure hx₀)
  let r_reg : ℕ := max k 2
  have hr_ge_k : k ≤ r_reg := le_max_left k 2
  have hr_ne_zero : (r_reg : WithTop ℕ∞) ≠ 0 := by
    have : 0 < r_reg := by omega
    exact_mod_cast this.ne'
  have hρr : ContDiffOn ℝ r_reg ρ W := hρk
  let gvec : EuclideanSpace ℝ (Fin n) := ∇ ρ x₀
  have hg_pos : 0 < ‖gvec‖ := norm_pos_iff.mpr (hfr x₀ hx₀).2
  let S := euclideanSplitEquiv hn
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    S.symm (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))))
  have hu_norm : ‖-(‖gvec‖⁻¹ • gvec)‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [S.symm.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    simp
  obtain ⟨R, hR⟩ := exists_lie_map_unit hu_norm he₀_norm
  have hS_e₀ : S e₀ = WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))) :=
    S.apply_symm_apply _
  have hR_fst : ∀ v : EuclideanSpace ℝ (Fin n),
      (S (R v)).fst = -(‖gvec‖⁻¹ * ⟪gvec, v⟫_ℝ) := fun v ↦ by
    have hsymm : R.symm e₀ = -(‖gvec‖⁻¹ • gvec) := R.injective (by rw [R.apply_symm_apply, hR])
    have h1 : ⟪R v, e₀⟫_ℝ = ⟪v, R.symm e₀⟫_ℝ := by
      simpa [R.apply_symm_apply] using R.inner_map_map v (R.symm e₀)
    have h2 : ⟪R v, e₀⟫_ℝ = (S (R v)).fst := by
      rw [← S.inner_map_map, hS_e₀, WithLp.prod_inner_apply]
      simp
    rw [← h2, h1, hsymm, inner_neg_right, real_inner_smul_right, real_inner_comm]
  let p₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp S.toContinuousLinearMap
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ R (x - x₀) + (-(‖gvec‖⁻¹ * ρ x) - p₀ (R (x - x₀))) • e₀
  have hΦ_cd : ContDiffOn ℝ r_reg Φ W := by
    have hlin : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ R (x - x₀)) :=
      R.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hsc : ContDiffOn ℝ r_reg (fun x ↦ -(‖gvec‖⁻¹ * ρ x) - p₀ (R (x - x₀))) W :=
      ((contDiffOn_const.mul hρr).neg).sub ((p₀.contDiff.comp hlin).of_le le_top).contDiffOn
    exact (hlin.of_le le_top).contDiffOn.add (hsc.smul contDiffOn_const)
  have hΦ_at : ContDiffAt ℝ r_reg Φ x₀ := hΦ_cd.contDiffAt (hW.mem_nhds hx₀W)
  have hΦ_fderiv : HasFDerivAt Φ R.toContinuousLinearEquiv.toContinuousLinearMap x₀ := by
    have h1 : HasFDerivAt (fun x ↦ R (x - x₀)) R.toContinuousLinearMap x₀ :=
      (R.toContinuousLinearMap.hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).sub_const x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h2 : HasFDerivAt (fun x ↦ -(‖gvec‖⁻¹ * ρ x))
        (-(‖gvec‖⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gvec))) x₀ := by
      have hρd := (hρ2.contDiffAt (hW.mem_nhds hx₀W)).differentiableAt (by norm_num)
      exact ((hasGradientAt_iff_hasFDerivAt.mp hρd.hasGradientAt).const_mul ‖gvec‖⁻¹).neg
    have hdiff0 : -(‖gvec‖⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gvec)) -
        p₀.comp R.toContinuousLinearMap = 0 := by
      ext v
      simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        zero_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, p₀, WithLp.fstL_apply]
      change -(‖gvec‖⁻¹ * ⟪gvec, v⟫_ℝ) - (S (R v)).fst = 0
      rw [hR_fst v, sub_self]
    refine (h1.add ((h2.sub (p₀.hasFDerivAt.comp x₀ h1)).smul_const e₀)).congr_fderiv ?_
    ext v; simp [hdiff0]
  have hΦ_x₀ : Φ x₀ = 0 := by simp [Φ, (hfr x₀ hx₀).1]
  let Esplit : EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
    S.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _)
  have hΦ_fst : ∀ x, (Esplit (Φ x)).1 = -(‖gvec‖⁻¹ * ρ x) := fun x ↦ by
    change (S (Φ x)).fst = -(‖gvec‖⁻¹ * ρ x)
    dsimp only [Φ, p₀]
    rw [map_add, map_smul, hS_e₀]
    change (S (R (x - x₀))).fst + (-(‖gvec‖⁻¹ * ρ x) - (S (R (x - x₀))).fst) * 1 =
      -(‖gvec‖⁻¹ * ρ x)
    ring
  let ph := hΦ_at.toOpenPartialHomeomorph Φ hΦ_fderiv hr_ne_zero
  have hx₀_src : x₀ ∈ ph.source := hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fderiv hr_ne_zero
  have h0_tgt : (0 : EuclideanSpace ℝ (Fin n)) ∈ ph.target := by
    rw [← hΦ_x₀]
    exact hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv hr_ne_zero
  have hsymm_cd_at : ContDiffAt ℝ r_reg ph.symm 0 := by
    rw [← hΦ_x₀]
    exact hΦ_at.to_localInverse hΦ_fderiv hr_ne_zero
  have hsymm_ev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ContDiffAt ℝ r_reg ph.symm y :=
    hsymm_cd_at.eventually (by simp)
  have hsymm0 : ph.symm 0 = x₀ := by
    rw [← hΦ_x₀]
    exact hΦ_at.localInverse_apply_image hΦ_fderiv hr_ne_zero
  have hmem_V : ph.target ∩ {y | ContDiffAt ℝ r_reg ph.symm y} ∩
      (ph.symm ⁻¹' (W ∩ ph.source)) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    refine Filter.inter_mem (Filter.inter_mem (ph.open_target.mem_nhds h0_tgt) hsymm_ev) ?_
    exact (ph.symm.continuousAt h0_tgt).preimage_mem_nhds
      (by rw [hsymm0]; exact (hW.inter ph.open_source).mem_nhds ⟨hx₀W, hx₀_src⟩)
  obtain ⟨V₀, hV₀_sub, hV₀_open, h0_V₀⟩ := _root_.mem_nhds_iff.mp hmem_V
  let V : Set (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := Esplit.symm ⁻¹' V₀
  have hV_open : IsOpen V := hV₀_open.preimage Esplit.symm.continuous
  have h0_V : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))) ∈ V := by
    change Esplit.symm (0 : ℝ × EuclideanSpace ℝ (Fin (n - 1))) ∈ V₀
    rw [map_zero]
    exact h0_V₀
  let f : ℝ × EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun z ↦ u (ph.symm (Esplit.symm z))
  have hmaps : Set.MapsTo (fun z ↦ ph.symm (Esplit.symm z))
      (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin (n - 1))) ∩ V)
      (closure Ω) :=
    mapsTo_closure_of_flattening (inv_pos.mpr hg_pos) hsign Esplit hΦ_fst ph
      (ContDiffAt.toOpenPartialHomeomorph_coe hΦ_at hΦ_fderiv hr_ne_zero)
      hV₀_open (fun y hy ↦ (hV₀_sub hy).1.1) (fun y hy ↦ (hV₀_sub hy).2.1)
  have hf_cd : ContDiffOn ℝ k f
      (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin (n - 1))) ∩ V) := by
    have hψ_cd : ContDiffOn ℝ k (fun z ↦ ph.symm (Esplit.symm z))
        (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin (n - 1))) ∩ V) := by
      intro z hz
      have h1 : ContDiffAt ℝ k ph.symm (Esplit.symm z) :=
        ((show ContDiffAt ℝ r_reg ph.symm (Esplit.symm z) from (hV₀_sub hz.2).1.2)).of_le
          (by exact_mod_cast hr_ge_k)
      exact (h1.comp z Esplit.symm.contDiff.contDiffAt).contDiffWithinAt
    exact hu.comp hψ_cd hmaps
  obtain ⟨g_half, hg_half_cd, hg_half_ev⟩ :=
    TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace k f hV_open hf_cd 0 h0_V
  obtain ⟨V₁, hV₁_sub, hV₁_open, h0_V₁⟩ := _root_.mem_nhds_iff.mp hg_half_ev
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    W ∩ ph.source ∩ (Φ ⁻¹' (Esplit ⁻¹' V₁))
  have hU₀_open : IsOpen U₀ :=
    (hΦ_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hW.inter ph.open_source) (hV₁_open.preimage Esplit.continuous)
  have hx₀_U₀ : x₀ ∈ U₀ := by
    refine ⟨⟨hx₀W, hx₀_src⟩, ?_⟩
    change Esplit (Φ x₀) ∈ V₁
    rw [hΦ_x₀, map_zero]
    exact h0_V₁
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU₀_open x₀ hx₀_U₀
  let β : ContDiffBump x₀ :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hβ_sub : tsupport β ⊆ U₀ := by
    rw [β.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [β]; linarith)).trans hδ_sub
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ β x * g_half (Esplit (Φ x))
  have hg_cd : ContDiff ℝ k g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport β
    · have hxU₀ : x ∈ U₀ := hβ_sub hx
      have hΦ_at_x : ContDiffAt ℝ k Φ x :=
        (hΦ_cd.of_le (by exact_mod_cast hr_ge_k)).contDiffAt (hW.mem_nhds hxU₀.1.1)
      have hcomp : ContDiffAt ℝ k (fun y ↦ g_half (Esplit (Φ y))) x :=
        hg_half_cd.contDiffAt.comp x (Esplit.contDiff.contDiffAt.comp x hΦ_at_x)
      exact (β.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul hcomp
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [g, hy, Pi.zero_apply, zero_mul]
  refine ⟨ball x₀ (δ / 4), g, isOpen_ball, mem_ball_self (by positivity), hg_cd, fun x hx hxcl ↦ ?_⟩
  have hxU₀ : x ∈ U₀ := hδ_sub (ball_subset_ball (by linarith) hx)
  have hβ1 : β x = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hρ_nonpos : ρ x ≤ 0 := by
    have hcont : ContinuousOn ρ (closure Ω) := hρ2.continuousOn.mono hcl
    have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
    exact le_of_tendsto ((hcont x hxcl).mono_left (nhdsWithin_mono x subset_closure))
      (eventually_nhdsWithin_of_forall fun y hy ↦ ((hsign y (hcl (subset_closure hy))).mp hy).le)
  have hfst_nonneg : 0 ≤ (Esplit (Φ x)).1 := by
    rw [hΦ_fst]
    nlinarith [inv_pos.mpr hg_pos]
  have hgeq := hV₁_sub hxU₀.2 hfst_nonneg
  have hinv_x : ph.symm (Φ x) = x := by
    have hcoe : (ph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = Φ :=
      ContDiffAt.toOpenPartialHomeomorph_coe hΦ_at hΦ_fderiv hr_ne_zero
    rw [← hcoe]
    exact ph.left_inv hxU₀.1.2
  simp only [g, hβ1, one_mul, hgeq, f, Esplit.symm_apply_apply, hinv_x]

/-- **Global `C^k(ℝⁿ)` Hestenes extension from `closure Ω`.**
On any bounded uniformly convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) of class `C^{\max(k, 2)}`, every function
`u : ℝⁿ → ℝ` with `ContDiffOn ℝ k u (closure Ω)` admits a compactly supported global extension
`u_ext : ℝⁿ → ℝ` with `ContDiff ℝ k u_ext`, `HasCompactSupport u_ext`,
`Set.EqOn u_ext u (closure Ω)`, and matching iterated derivatives
`iteratedFDeriv ℝ m u_ext x = iteratedFDerivWithin ℝ m u (closure Ω) x` for all `m ≤ k` and
`x ∈ closure Ω`. -/
theorem exists_contDiff_extension_of_contDiffOn_closure {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass ((max k 2 : ℕ) : WithTop ℕ∞) Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ k u (closure Ω)) :
    ∃ u_ext : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ k u_ext ∧ HasCompactSupport u_ext ∧
      Set.EqOn u_ext u (closure Ω) ∧
      ∀ m ≤ k, ∀ x ∈ closure Ω,
        iteratedFDeriv ℝ m u_ext x = iteratedFDerivWithin ℝ m u (closure Ω) x := by
  classical
  have hcl_compact : IsCompact (closure Ω) := hΩ.isCompact_closure
  have hloc : ∀ x ∈ closure Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
      (g : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiff ℝ k g ∧ ∀ y ∈ U, y ∈ closure Ω → g y = u y := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hxΩ
      let β : ContDiffBump x :=
        { rIn := δ / 4
          rOut := δ / 2
          rIn_pos := by positivity
          rIn_lt_rOut := by linarith }
      have hβ_sub : tsupport β ⊆ Ω := by
        rw [β.tsupport_eq]
        exact (closedBall_subset_ball (by dsimp [β]; linarith)).trans hδ_sub
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ β y * u y
      have hg_cd : ContDiff ℝ k g := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ tsupport β
        · have hu_at : ContDiffAt ℝ k u y :=
            (hu.mono subset_closure).contDiffAt (hΩ.isOpen.mem_nhds (hβ_sub hy))
          exact (β.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul hu_at
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
          simp only [g, hz, Pi.zero_apply, zero_mul]
      refine ⟨ball x (δ / 4), g, isOpen_ball, mem_ball_self (by positivity), hg_cd,
        fun y hy _ ↦ ?_⟩
      simp only [g, β.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      exact exists_local_flattening_extension hΩ hu hxfr
  choose U g hU_open hxU hg_cd hgu using fun x : closure Ω ↦ hloc x.1 x.2
  obtain ⟨F, hF_cover⟩ := hcl_compact.elim_finite_subcover (fun x : closure Ω ↦ U x)
    hU_open (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_closure
    (fun i : F ↦ U i.1) (fun i ↦ hU_open i.1)
    (by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp (hF_cover hx)
      exact mem_iUnion.mpr ⟨⟨i, hiF⟩, hxi⟩)
  obtain ⟨R, hR_sub⟩ := hΩ.isBounded.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := max R 0 + 1
      rOut := max R 0 + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let u_ext : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    χ x * ∑ i : F, ρ i x * g i.1 x
  have hu_ext_cd : ContDiff ℝ k u_ext := by
    refine (χ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).mul (ContDiff.sum fun i _ ↦ ?_)
    have hρi : ContDiff ℝ k (ρ i) :=
      (contMDiff_iff_contDiff.mp (ρ i).contMDiff).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hρi.mul (hg_cd i.1)
  have hu_ext_cs : HasCompactSupport u_ext := χ.hasCompactSupport.mul_right
  have hu_ext_eq : Set.EqOn u_ext u (closure Ω) := by
    intro x hx
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by
      have h1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR_sub hx
      exact closedBall_subset_closedBall (by linarith [le_max_left R 0]) h1)
    have hsum : ∑ i : F, ρ i x * g i.1 x = (∑ i : F, ρ i x) * u x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hρ0 : ρ i x = 0
      · simp [hρ0]
      · have hxUi : x ∈ U i.1 := hρ_sub i (subset_tsupport _ (Function.mem_support.mpr hρ0))
        rw [hgu i.1 x hxUi hx]
    have hρ_sum : ∑ i : F, ρ i x = 1 := by
      simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
    simp only [u_ext, hχ1, one_mul, hsum, hρ_sum]
  refine ⟨u_ext, hu_ext_cd, hu_ext_cs, hu_ext_eq, fun m hm x hx ↦ ?_⟩
  have hud : UniqueDiffOn ℝ (closure Ω) :=
    uniqueDiffOn_closure_of_isOpen_convex hΩ.isOpen hΩ.nonempty hΩ.convex
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hud
    (hu_ext_cd.contDiffAt.of_le (by exact_mod_cast hm)) hx]
  exact iteratedFDerivWithin_congr hu_ext_eq hx m

end HestenesGlobalExtension

/-! ### Section 3: Supercritical `W^{k+1,q}(Ω)` (`n < q < ∞`) extension and boundary Hessian -/

section SupercriticalSobolevExtension

/-- Bounded linear Morrey embedding `W^{1,q}(Ω) →L[ℝ] C^{0,α}(closure Ω)` on a bounded open
convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`, `n < q < ∞`). -/
private lemma exists_w1p_morrey_of_convex {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : (n : ℝ≥0∞) < q) (hq_top : q ≠ ⊤) :
    ∃ (α : ℝ≥0) (T : W1p volume ⟨Ω, hΩo⟩ q →L[ℝ] HolderSpace α (closure Ω) ℝ),
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ≥0, (p : ℝ≥0∞) = q := ⟨q.toNNReal, ENNReal.coe_toNNReal hq_top⟩
  let e := euclideanSplitEquiv hn
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := e '' Ω
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap Ω hΩo
  have hΩ'b : Bornology.IsBounded Ω' := e.isometry.lipschitzWith.isBounded_image hΩb
  obtain ⟨L, hΩ'L⟩ := hΩc.exists_isLipschitzDomainWith_image_of_isBounded hΩo hΩb
    e.toAffineIsometryEquiv
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let Omega' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := ⟨Ω', hΩ'o⟩
  have hpre : (Omega : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Omega' : Set _) := by
    ext x; simp [Omega, Omega', Ω', e]
  have hfin : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
    rw [e.toLinearEquiv.finrank_eq.symm, finrank_euclideanSpace_fin]
  have hp_gt : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < p := by
    rw [hfin]; exact ENNReal.coe_lt_coe.mp (by simpa using hq)
  obtain ⟨M', hM'⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (Ω := Omega')
    (p := p) hp_gt hΩ'L hΩ'b
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] W1p volume Omega' (p : ℝ≥0∞) :=
    (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm.toLinearIsometry.toContinuousLinearMap
  let T : W1p volume Omega (p : ℝ≥0∞) →L[ℝ]
      HolderSpace (1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p)
        (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (M'.comp trCLM)
  refine ⟨_, T, fun u ↦ ?_⟩
  have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hM' (trCLM u))
  have h2 := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
    (value_wkpCompLIE_symm_ae (p := (p : ℝ≥0∞)) e hpre 1 u)
  filter_upwards [h1, (ae_restrict_iff' hΩo.measurableSet).mp h2] with x hx1 hx2 hxΩ
  have hx2' : W1p.value (trCLM u) (e x) = W1p.value u x := by
    have hval := hx2 hxΩ
    simp only [Function.comp_apply, e.symm_apply_apply] at hval
    have hv1 : Wkp.value 1 ((wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u) =
        W1p.value (trCLM u) := Wkp.value_one _
    have hv2 : Wkp.value 1 (u : Wkp volume Omega (p : ℝ≥0∞) 1) = W1p.value u :=
      Wkp.value_one (u : Wkp volume Omega (p : ℝ≥0∞) 1)
    rwa [hv1, hv2] at hval
  simpa only [T, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply, ι] using
    (hx1 (mem_image_of_mem e hxΩ)).trans hx2'

/-- **Supercritical `W^{k+1,q}(Ω)` (`n < q < ∞`) yields `ContDiffOn ℝ k g (closure Ω)`
representative.**
Inductive directional-derivative proof: every `w ∈ W^{k+1,q}(Ω)` on a bounded open convex domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`, `n < q < ∞`) agrees a.e. on `Ω` with a function `g : ℝⁿ → ℝ` satisfying
`ContDiffOn ℝ k g (closure Ω)`. -/
private theorem exists_contDiffOn_closure_ae_eq_of_wkp_supercritical
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : (n : ℝ≥0∞) < q) (hq_top : q ≠ ⊤) :
    ∀ (k : ℕ) (w : Wkp volume ⟨Ω, hΩo⟩ q (k + 1)),
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ k g (closure Ω) ∧
        (Wkp.value (k + 1) w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g := by
  classical
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  obtain ⟨α, M₁, hM₁⟩ := exists_w1p_morrey_of_convex hn hΩo hΩb hΩc hq hq_top
  intro k
  induction k with
  | zero =>
    intro w
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if hx : x ∈ closure Ω then M₁ w ⟨x, hx⟩ else 0
    have hg_cont : ContinuousOn g (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert (M₁ w).continuous using 1
      ext x; simp only [Set.domRestrict_apply, g, x.2, ↓reduceDIte]
    refine ⟨g, contDiffOn_zero.mpr hg_cont, ?_⟩
    filter_upwards [(ae_restrict_iff' hΩo.measurableSet).mpr ((hM₁ w).mono fun x hx hxΩ ↦
      show g x = W1p.value w x by
        simp only [g, subset_closure hxΩ, ↓reduceDIte]; exact hx hxΩ)] with x hx
    have hv : (Wkp.value 1 w : EuclideanSpace ℝ (Fin n) → ℝ) = W1p.value w := by
      rw [Wkp.value_one]
    rw [hv, hx]
  | succ k ih =>
    intro w
    obtain ⟨g, hg_cl, hgw⟩ := ih (Wkp.lowerOrder (k + 1) w)
    have hgw' : (Wkp.value (k + 2) w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g := by
      simpa only [Wkp.value_succ] using hgw
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
    have hd : ∀ i, ∃ gi : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ k gi (closure Ω) ∧
        HasWeakLineDerivOn volume Omega g gi (b i) := by
      intro i
      obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) w (b i)
      obtain ⟨gi, hgi_cl, hdgi⟩ := ih d
      exact ⟨gi, hgi_cl, (hd.congr_ae hgw').congr_ae_deriv hdgi⟩
    choose G hG_cl hdG using hd
    have hg_cont_Ω : ContinuousOn g Ω := hg_cl.continuousOn.mono subset_closure
    obtain ⟨hD_cd_Ω, hgD⟩ := contDiffOn_sum_innerSL_and_hasWeakFDerivOn
      (fun i ↦ (hG_cl i).mono subset_closure) (hg_cont_Ω.locallyIntegrableOn hΩo.measurableSet) hdG
    let D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun x ↦ ∑ i, G i x • innerSL ℝ (b i)
    have hg_cd_Ω : ContDiffOn ℝ (k + 1 : ℕ) g Ω := by
      have := hgD.contDiffOn_succ hg_cont_Ω hD_cd_Ω
      exact_mod_cast this
    have hfderiv_eq : Set.EqOn (fderiv ℝ g) D Ω := fun x hx ↦
      hgD.fderiv_eq_of_continuousOn hg_cont_Ω hD_cd_Ω.continuousOn hx
    have hD_cl : ContDiffOn ℝ k D (closure Ω) :=
      ContDiffOn.sum fun i _ ↦ (hG_cl i).smul contDiffOn_const
    have h_ext : ∀ m ≤ k + 1, ∃ Jm : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ),
        ContinuousOn Jm (closure Ω) ∧ Set.EqOn Jm (iteratedFDeriv ℝ m g) Ω := by
      intro m hm
      cases m with
      | zero =>
        refine ⟨fun x ↦ (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm (g x),
          (continuousMultilinearCurryFin0 ℝ _ ℝ).symm.continuous.comp_continuousOn
            hg_cl.continuousOn,
          fun x _ ↦ by simp [iteratedFDeriv_zero_eq_comp]⟩
      | succ m' =>
        have hm' : m' ≤ k := Nat.le_of_succ_le_succ hm
        rcases Ω.eq_empty_or_nonempty with rfl | hΩne
        · refine ⟨0, continuousOn_const, fun x hx ↦ False.elim hx⟩
        · have hud : UniqueDiffOn ℝ (closure Ω) :=
            uniqueDiffOn_closure_of_isOpen_convex hΩo hΩne hΩc
          let cur := (continuousMultilinearCurryRightEquiv' ℝ m'
            (EuclideanSpace ℝ (Fin n)) ℝ).symm
          let Jm : EuclideanSpace ℝ (Fin n) →
              (EuclideanSpace ℝ (Fin n) [×(m' + 1)]→L[ℝ] ℝ) :=
            fun x ↦ cur (iteratedFDerivWithin ℝ m' D (closure Ω) x)
          refine ⟨Jm, cur.continuous.comp_continuousOn
              (hD_cl.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm') hud), fun x hx ↦ ?_⟩
          have hD_at : ContDiffAt ℝ m' D x :=
            (hD_cl.of_le (by exact_mod_cast hm')).contDiffAt
              (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩo, hx⟩)
          have h1 : iteratedFDerivWithin ℝ m' D (closure Ω) x = iteratedFDeriv ℝ m' D x :=
            iteratedFDerivWithin_eq_iteratedFDeriv hud hD_at (subset_closure hx)
          have h2 : iteratedFDeriv ℝ m' D x = iteratedFDeriv ℝ m' (fderiv ℝ g) x := by
            have heq : D =ᶠ[𝓝 x] fderiv ℝ g :=
              Filter.eventuallyEq_of_mem (hΩo.mem_nhds hx) fun y hy ↦ (hfderiv_eq hy).symm
            exact (heq.iteratedFDeriv ℝ m').eq_of_nhds
          change cur (iteratedFDerivWithin ℝ m' D (closure Ω) x) = iteratedFDeriv ℝ (m' + 1) g x
          rw [h1, h2, iteratedFDeriv_succ_eq_comp_right]
          rfl
    exact ⟨g, contDiffOn_closure_of_continuous_iteratedFDeriv hΩo hΩc hg_cd_Ω hg_cl.continuousOn
      h_ext, hgw'⟩

/-- **Supercritical Sobolev `W^{k+1,q}(Ω)` (`n < q < ∞`) global `C^k(ℝⁿ)` extension.**
On any bounded uniformly convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) of class `C^{\max(k, 2)}`, if
`n < q < ∞` and `u ∈ C(closure Ω)` represents an element of `W^{k+1,q}(Ω)`, then `u` is `C^k` on
`closure Ω` and admits a compactly supported `C^k(ℝⁿ)` extension `u_ext` such that:
1. `Set.EqOn u_ext u (closure Ω)` and
   `iteratedFDeriv ℝ m u_ext x = iteratedFDerivWithin ℝ m u (closure Ω) x` for all `m ≤ k` and
   `x ∈ closure Ω`;
2. for `1 ≤ k`, `Set.EqOn (∇ u) (∇ u_ext) Ω` and at every `x ∈ closure Ω`, `∇ u` converges to
   `∇ u_ext x` along `𝓝[Ω] x`;
3. for `2 ≤ k`, `Set.EqOn (mongeAmpereHessian u) (mongeAmpereHessian u_ext) Ω`,
   `Set.EqOn (mongeAmpereDet u) (mongeAmpereDet u_ext) Ω`, and at every `x ∈ closure Ω`,
   `mongeAmpereHessian u` converges to `mongeAmpereHessian u_ext x` and `mongeAmpereDet u`
   converges to `mongeAmpereDet u_ext x` along `𝓝[Ω] x`. -/
theorem exists_contDiff_extension_of_wkp_supercritical {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass ((max k 2 : ℕ) : WithTop ℕ∞) Ω)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : (n : ℝ≥0∞) < q) (hq_top : q ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c : ContinuousOn u (closure Ω))
    (hu_wkp : ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q (k + 1),
      (Wkp.value (k + 1) uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) :
    ContDiffOn ℝ k u (closure Ω) ∧
      ∃ u_ext : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ k u_ext ∧ HasCompactSupport u_ext ∧
        Set.EqOn u_ext u (closure Ω) ∧
        (∀ m ≤ k, ∀ x ∈ closure Ω,
          iteratedFDeriv ℝ m u_ext x = iteratedFDerivWithin ℝ m u (closure Ω) x) ∧
        (1 ≤ k → Set.EqOn (∇ u) (∇ u_ext) Ω ∧
          ∀ x ∈ closure Ω, Tendsto (∇ u) (𝓝[Ω] x) (𝓝 (∇ u_ext x))) ∧
        (2 ≤ k → Set.EqOn (mongeAmpereHessian u) (mongeAmpereHessian u_ext) Ω ∧
          Set.EqOn (mongeAmpereDet u) (mongeAmpereDet u_ext) Ω ∧
          ∀ x ∈ closure Ω,
            Tendsto (mongeAmpereHessian u) (𝓝[Ω] x) (𝓝 (mongeAmpereHessian u_ext x)) ∧
            Tendsto (mongeAmpereDet u) (𝓝[Ω] x) (𝓝 (mongeAmpereDet u_ext x))) := by
  obtain ⟨uW, huW_ae⟩ := hu_wkp
  obtain ⟨g, hg_cl, hgw_ae⟩ := exists_contDiffOn_closure_ae_eq_of_wkp_supercritical
    hΩ.dim_pos hΩ.isOpen hΩ.isBounded hΩ.convex hq hq_top k uW
  have hgu_ae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, g x = u x := by
    have h1 := (ae_restrict_iff' hΩ.isOpen.measurableSet).mp (hgw_ae.symm.trans huW_ae)
    filter_upwards [h1] with x hx hxΩ using hx hxΩ
  have hgu_cl : Set.EqOn g u (closure Ω) := by
    have hdom := hΩ.isOpen.ext_closure_of_ae_eq (μ := volume)
      (continuousOn_iff_continuous_domRestrict.mp hg_cl.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp hu_c) hgu_ae
    intro x hx
    exact congrFun hdom ⟨x, hx⟩
  have hu_cl : ContDiffOn ℝ k u (closure Ω) := hg_cl.congr hgu_cl.symm
  obtain ⟨u_ext, hu_ext_cd, hu_ext_cs, hu_ext_eq, hu_ext_deriv⟩ :=
    exists_contDiff_extension_of_contDiffOn_closure hΩ hu_cl
  have hgrad_eq_Ω : Set.EqOn (∇ u) (∇ u_ext) Ω := fun y hy ↦ by
    have heq : u =ᶠ[𝓝 y] u_ext :=
      Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hy) fun z hz ↦
        (hu_ext_eq (subset_closure hz)).symm
    exact heq.gradient_eq
  have hhess_eq_Ω : Set.EqOn (mongeAmpereHessian u) (mongeAmpereHessian u_ext) Ω := fun y hy ↦ by
    have hfd2 : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u_ext) y := by
      have hfd1 : fderiv ℝ u =ᶠ[𝓝 y] fderiv ℝ u_ext :=
        Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hy) fun z hz ↦
          (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hz) fun w hw ↦
            (hu_ext_eq (subset_closure hw)).symm).fderiv_eq
      exact hfd1.fderiv_eq
    ext i j
    simp only [mongeAmpereHessian_apply, hfd2]
  have hdet_eq_Ω : Set.EqOn (mongeAmpereDet u) (mongeAmpereDet u_ext) Ω := fun y hy ↦ by
    rw [← det_mongeAmpereHessian u y, ← det_mongeAmpereHessian u_ext y, hhess_eq_Ω hy]
  refine ⟨hu_cl, u_ext, hu_ext_cd, hu_ext_cs, hu_ext_eq, hu_ext_deriv, fun hk1 ↦ ⟨hgrad_eq_Ω,
    fun x _ ↦ ?_⟩, fun hk2 ↦ ⟨hhess_eq_Ω, hdet_eq_Ω, fun x _ ↦ ?_⟩⟩
  · have hk_ne : (k : WithTop ℕ∞) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    have hcont_g : Continuous (∇ u_ext) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hu_ext_cd.continuous_fderiv hk_ne)
    refine (hcont_g.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_nhdsWithin_of_forall fun y hy ↦ (hgrad_eq_Ω hy).symm
  · have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ u_ext)) :=
      ((hu_ext_cd.fderiv_right (m := 1) (by exact_mod_cast hk2)).continuous_fderiv (by norm_num))
    have hcont_hess : Continuous (mongeAmpereHessian u_ext) :=
      continuous_matrix fun i j ↦ by
        have hev : Continuous (fun y ↦ fderiv ℝ (fderiv ℝ u_ext) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) :=
          (hcont_f2.clm_apply continuous_const).clm_apply continuous_const
        simpa only [mongeAmpereHessian_apply] using hev
    have hlim_hess : Tendsto (mongeAmpereHessian u) (𝓝[Ω] x)
        (𝓝 (mongeAmpereHessian u_ext x)) := by
      refine (hcont_hess.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      exact eventually_nhdsWithin_of_forall fun y hy ↦ (hhess_eq_Ω hy).symm
    have hlim_det : Tendsto (mongeAmpereDet u) (𝓝[Ω] x) (𝓝 (mongeAmpereDet u_ext x)) := by
      have hdet_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) :=
        continuous_id.matrix_det
      have hcomp := (hdet_cont.continuousAt.tendsto.comp hlim_hess)
      rw [det_mongeAmpereHessian u_ext x] at hcomp
      exact hcomp.congr fun y ↦ det_mongeAmpereHessian u y
    exact ⟨hlim_hess, hlim_det⟩

/-- **Boundary Hessian positive-definiteness for convex supercritical `W^{k+1,q}(Ω)` solutions.**
Under the hypotheses of `exists_contDiff_extension_of_wkp_supercritical` with `2 ≤ k`, if `u` is
convex on `Ω` and satisfies `c ≤ mongeAmpereDet u x` on `Ω` (`c > 0`), then the global `C^k(ℝⁿ)`
extension `u_ext` satisfies `c ≤ mongeAmpereDet u_ext x` and `(mongeAmpereHessian u_ext x).PosDef`
at every point `x ∈ closure Ω`. -/
theorem mongeAmpereHessian_posDef_on_closure_of_wkp_supercritical {n k : ℕ} (hk2 : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass ((max k 2 : ℕ) : WithTop ℕ∞) Ω)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : (n : ℝ≥0∞) < q) (hq_top : q ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c : ContinuousOn u (closure Ω))
    (hu_conv : ConvexOn ℝ Ω u)
    {c : ℝ} (hc : 0 < c) (hdet : ∀ x ∈ Ω, c ≤ mongeAmpereDet u x)
    (hu_wkp : ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q (k + 1),
      (Wkp.value (k + 1) uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) :
    ∃ u_ext : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ k u_ext ∧ HasCompactSupport u_ext ∧
      Set.EqOn u_ext u (closure Ω) ∧
      (∀ m ≤ k, ∀ x ∈ closure Ω,
        iteratedFDeriv ℝ m u_ext x = iteratedFDerivWithin ℝ m u (closure Ω) x) ∧
      Set.EqOn (∇ u) (∇ u_ext) Ω ∧
      (∀ x ∈ closure Ω, Tendsto (∇ u) (𝓝[Ω] x) (𝓝 (∇ u_ext x))) ∧
      Set.EqOn (mongeAmpereHessian u) (mongeAmpereHessian u_ext) Ω ∧
      Set.EqOn (mongeAmpereDet u) (mongeAmpereDet u_ext) Ω ∧
      (∀ x ∈ closure Ω,
        Tendsto (mongeAmpereHessian u) (𝓝[Ω] x) (𝓝 (mongeAmpereHessian u_ext x)) ∧
        Tendsto (mongeAmpereDet u) (𝓝[Ω] x) (𝓝 (mongeAmpereDet u_ext x))) ∧
      (∀ x ∈ closure Ω,
        c ≤ mongeAmpereDet u_ext x ∧ (mongeAmpereHessian u_ext x).PosDef) := by
  obtain ⟨hu_cl, u_ext, hu_ext_cd, hu_ext_cs, hu_ext_eq, hu_ext_deriv, hgrad_all, hhess_all⟩ :=
    exists_contDiff_extension_of_wkp_supercritical hΩ hq hq_top hu_c hu_wkp
  obtain ⟨hgrad_eq, hgrad_lim⟩ := hgrad_all (by omega)
  obtain ⟨hhess_eq, hdet_eq, hhess_lim⟩ := hhess_all hk2
  refine ⟨u_ext, hu_ext_cd, hu_ext_cs, hu_ext_eq, hu_ext_deriv, hgrad_eq, hgrad_lim,
    hhess_eq, hdet_eq, hhess_lim, fun x hx ↦ ?_⟩
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨hH_lim, hD_lim⟩ := hhess_lim x hx
  have hc_le : c ≤ mongeAmpereDet u_ext x :=
    ge_of_tendsto hD_lim (eventually_nhdsWithin_of_forall hdet)
  have hu_cd2 : ContDiffOn ℝ 2 u Ω :=
    (hu_cl.mono subset_closure).of_le (by exact_mod_cast hk2)
  have hpsd_Ω : ∀ y ∈ Ω, (mongeAmpereHessian u y).PosSemidef := fun y hy ↦
    mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hu_conv hu_cd2 hy
  have hpsd_x : (mongeAmpereHessian u_ext x).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hH_lim (eventually_nhdsWithin_of_forall hpsd_Ω)
  have hdet_ne : (mongeAmpereHessian u_ext x).det ≠ 0 := by
    have hpos : 0 < mongeAmpereDet u_ext x := hc.trans_le hc_le
    rw [det_mongeAmpereHessian]
    exact hpos.ne'
  exact ⟨hc_le, hpsd_x.posDef_iff_det_ne_zero.mpr hdet_ne⟩

end SupercriticalSobolevExtension

/-! ### Section 4: Under standard Lean axioms, positive and negative witnesses on `ball 0 1 ⊆ ℝ²`
-/

section Witnesses

/-- Positive witness under standard Lean axioms on `Ω = ball 0 1 ⊆ ℝ²`: the standard unit-ball
paraboloid
`u(x) = (‖x‖² - 1) / 2` satisfies all hypotheses of
`mongeAmpereHessian_posDef_on_closure_of_wkp_supercritical` for `k = 3`, `q = 3`, and admits a
compactly supported `C³(ℝ²)` extension `u_ext` with `mongeAmpereHessian u_ext x = 1` (hence
positive definite with `mongeAmpereDet u_ext x = 1`) at every `x ∈ closedBall 0 1`. -/
theorem smoothJetExtension_unitBall_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := mongeAmpereBowl 1 0 1
    ∃ u_ext : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 3 u_ext ∧ HasCompactSupport u_ext ∧
      Set.EqOn u_ext u (closure Ω) ∧
      ∀ x ∈ closure Ω,
        1 ≤ mongeAmpereDet u_ext x ∧ (mongeAmpereHessian u_ext x).PosDef := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := mongeAmpereBowl 1 0 1
  have hΩ : IsUniformlyConvexDomainOfClass ((max 3 2 : ℕ) : WithTop ℕ∞) Ω :=
    isUniformlyConvexDomainOfClass_ball (by norm_num) _ 0 zero_lt_one
  have hu_eq : u = mongeAmpereParaboloid 1 (0 : EuclideanSpace ℝ (Fin 2)) 0 (-(1 / 2 * 1 ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid 1 0 1
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid 1 0 0 _
  have hu_c : ContinuousOn u (closure Ω) := hu_cd.continuous.continuousOn
  have hu_conv : ConvexOn ℝ Ω u := by
    rw [hu_eq]
    exact (convexOn_mongeAmpereParaboloid (by norm_num : (0 : ℝ) ≤ 1) 0 0 _).subset
      (subset_univ Ω) (convex_ball 0 1)
  have hdet : ∀ x ∈ Ω, (1 : ℝ) ≤ mongeAmpereDet u x := fun x _ ↦ by
    rw [hu_eq, mongeAmpereDet_mongeAmpereParaboloid]; norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hu_wkp : ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ 3 (3 + 1),
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] u := by
    refine Wkp.exists_value_ae_eq_of_contDiffOn (k := 4)
      ((hu_cd.of_le le_top).contDiffOn) ?_
    intro j hj
    have hcont : Continuous (iteratedFDeriv ℝ j u) :=
      (hu_cd.of_le le_top).continuous_iteratedFDeriv (m := j) (mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      ).exists_bound_of_continuousOn hcont.continuousOn
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
    exact MemLp.of_bound (hcont.aestronglyMeasurable) C
      ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ hC x (ball_subset_closedBall hx)))
  obtain ⟨u_ext, h1, h2, h3, -, -, -, -, -, -, h10⟩ :=
    mongeAmpereHessian_posDef_on_closure_of_wkp_supercritical (k := 3) (by norm_num) hΩ
      (q := 3) (by norm_num) (by norm_num) hu_c hu_conv zero_lt_one hdet hu_wkp
  exact ⟨u_ext, h1, h2, h3, h10⟩

/-- Negative sharpness witness on `Ω = ball 0 1 ⊆ ℝ²`: the function `u(x) = -√(1 - ‖x‖²)` is
continuous on `closure (ball 0 1)` and smooth on `ball 0 1`, yet admits no `C¹(ℝ²)` extension
agreeing with `u` on `closure (ball 0 1)` because its radial slope blows up at
`frontier (ball 0 1)`. -/
theorem smoothJetExtension_boundary_blowup_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.sqrt (1 - ‖x‖ ^ 2)
    ContinuousOn u (closure Ω) ∧
      ¬ ∃ u_ext : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 1 u_ext ∧ Set.EqOn u_ext u (closure Ω) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.sqrt (1 - ‖x‖ ^ 2)
  have hu_c : ContinuousOn u (closure Ω) :=
    ((continuous_const.sub (continuous_norm.pow 2)).sqrt.neg).continuousOn
  refine ⟨hu_c, ?_⟩
  rintro ⟨u_ext, hu_ext_cd, hu_ext_eq⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let φ : ℝ → ℝ := fun t ↦ u_ext (t • e₀)
  have hφ_cd : ContDiff ℝ 1 φ :=
    hu_ext_cd.comp (contDiff_id.smul contDiff_const)
  have hφ_cont : Continuous (fun t ↦ ‖deriv φ t‖) :=
    (hφ_cd.continuous_deriv (by norm_num)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t ↦ ‖deriv φ t‖) hφ_cont.continuousOn
  have hM_nn : 0 ≤ M := by
    have := hM 0 ⟨le_rfl, zero_le_one⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact (norm_nonneg _).trans this
  have hlip : LipschitzOnWith M.toNNReal φ (Icc 0 1) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun t _ ↦ hφ_cd.differentiable (by norm_num) t)
      (fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM t ht)
      (convex_Icc 0 1)
  set ε : ℝ := min (1 / 2) (1 / (2 * (M + 1) ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mem : 1 - ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcl_t : (1 - ε) • e₀ ∈ closure Ω := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_closedBall, dist_zero_right,
      norm_smul, he₀, mul_one, Real.norm_of_nonneg ht_mem.1]
    exact ht_mem.2
  have hcl_1 : (1 : ℝ) • e₀ ∈ closure Ω := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_closedBall, dist_zero_right,
      one_smul, he₀]
  have hdist : dist (φ (1 - ε)) (φ 1) ≤ M * dist (1 - ε) 1 := by
    simpa [Real.coe_toNNReal M hM_nn] using hlip.dist_le_mul (1 - ε) ht_mem 1 h1_mem
  have hφ1 : φ 1 = 0 := by
    change u_ext ((1 : ℝ) • e₀) = 0
    rw [hu_ext_eq hcl_1]
    simp [one_smul, he₀]
  have hφt : φ (1 - ε) = -Real.sqrt (1 - (1 - ε) ^ 2) := by
    change u_ext ((1 - ε) • e₀) = _
    rw [hu_ext_eq hcl_t]
    simp [norm_smul, he₀, Real.norm_of_nonneg ht_mem.1]
  rw [hφt, hφ1, Real.dist_eq, Real.dist_eq, sub_zero, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), show (1 - ε) - 1 = -ε by ring, abs_neg,
    abs_of_pos hε_pos] at hdist
  have hsq_le : 1 - (1 - ε) ^ 2 ≤ (M * ε) ^ 2 := by
    have hnonneg : 0 ≤ 1 - (1 - ε) ^ 2 := by nlinarith
    calc 1 - (1 - ε) ^ 2 = (Real.sqrt (1 - (1 - ε) ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ (M * ε) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
  have hε_le : ε ≤ 1 / (2 * (M + 1) ^ 2) := min_le_right _ _
  have h1 : ε * (2 - ε) ≤ M ^ 2 * ε ^ 2 := by nlinarith
  have h2 : 2 - ε ≤ M ^ 2 * ε := by nlinarith
  have h3 : 1 ≤ M ^ 2 * ε := by linarith
  have h4 : M ^ 2 * ε ≤ M ^ 2 / (2 * (M + 1) ^ 2) := by
    calc M ^ 2 * ε ≤ M ^ 2 * (1 / (2 * (M + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hε_le (sq_nonneg M)
      _ = M ^ 2 / (2 * (M + 1) ^ 2) := by ring
  have h5 : M ^ 2 / (2 * (M + 1) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  linarith

end Witnesses

end TauCeti.PDE
