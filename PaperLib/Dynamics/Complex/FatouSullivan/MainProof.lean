module

public import PaperLib.Dynamics.Complex.ClassK.Connectivity

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiSmooth
import PaperLib.Dynamics.Complex.ClassKClassification.MobiusSphere
import PaperLib.Dynamics.Complex.FatouSullivan.BeltramiConjugacy
import PaperLib.Dynamics.Complex.FatouSullivan.BeltramiDependence
import PaperLib.Dynamics.Complex.FatouSullivan.BeltramiHolomorphy
import PaperLib.Dynamics.Complex.FatouSullivan.BoundaryRigidity
import PaperLib.Dynamics.Complex.FatouSullivan.ConstantRank
import PaperLib.Dynamics.Complex.FatouSullivan.DiskDeformation
import PaperLib.Dynamics.Complex.FatouSullivan.SimpleConnectivity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Sullivan's No-Wandering-Domains Theorem: Main Proof Assembly

Assembles the complete proof of Sullivan's No-Wandering-Domains Theorem for globally holomorphic
non-Möbius class-$\mathbb{K}$ maps (`IsClassK ∅ f`, `¬ IsMobiusSphere f`):

1. **Normalization**: reduce a wandering Fatou component to a simply connected unramified tail
   (`SimpleConnectivity`), conjugate by a Möbius transformation so `∞ ∈ U₀` and `0 ∈ f(U₀)`, and
   uniformize `U₀` via the Riemann mapping theorem (`TauCeti.exists_isNormalizedRiemannMapOn`) into
   a bounded injective holomorphic map `u : ball 0 1 → ℂ` with `h w = ι⁻¹(u w)` and `h 0 = ∞`.
2. **Beltrami deformation family**: build an $M$-parameter smooth disk-deformation family
   (`DiskDeformation`) with $M = 4d + 3 > 4d + 2$ ($d = \deg f \ge 2$), pull back its Beltrami
   coefficients to the grand orbit (`BeltramiConjugacy`), and solve the global Beltrami equation
   with $C^1$ parameter dependence (`BeltramiDependence`).
3. **Finite-dimensional parameter collapse**: evaluate the conjugated rational maps
   `g t = Φ t ∘ f ∘ (Φ t)⁻¹` at $2d + 1$ points inside `h '' ball 0 (1 / 4)` where `ρ` is jointly
   $C^1$ (using the Inverse Function Theorem to control `(ρ t)⁻¹`). By the constant-rank lemma
   (`ConstantRank`), there is a nonconstant injective continuous curve `γ : (-δ, δ) → ℝ^M` on which
   `g (γ τ) = g t₀` identically.
4. **Julia-set and boundary rigidity**: the commuting isotopy `Ψ τ = (Φ t₀)⁻¹ ∘ Φ (γ τ)` fixes
   `sphereJuliaSet ∅ f` pointwise (`BeltramiConjugacy`), preserves `U₀`, and induces a rotation
   `u_rot` intertwining `ψ (γ τ₁)` and `ψ t₀` via a radial-limit-preserving diffeomorphism
   `φ = (ψ t₀)⁻¹ ∘ (u_rot · ψ (γ τ₁))`. By Carathéodory/Fatou boundary rigidity
   (`BoundaryRigidity`), `φ` fixes `sphere 0 1` pointwise, contradicting the Möbius boundary
   rigidity of the disk deformation family (`DiskDeformation`).

## Main declarations

* `PaperLib.Dynamics.not_disjoint_iterate_of_isFatouComponent`
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped ComplexConjugate ContDiff Manifold OnePoint

/-! ### Section 1: Fatou-set invariance under commuting homeomorphisms -/

private lemma isFatouComponent_iterate_image {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    ∀ n : ℕ, ∀ {U : Set (OnePoint ℂ)}, IsFatouComponent ∅ f U →
      IsFatouComponent ∅ f (f^[n] '' U)
  | 0, _, hU => by simpa using hU
  | n + 1, _, hU => by
    rw [Function.iterate_succ', Set.image_comp]
    exact hf.isFatouComponent_image (isFatouComponent_iterate_image hf n hU)

private lemma iterate_commute_homeomorph {f : OnePoint ℂ → OnePoint ℂ}
    {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hcomm : ∀ z, Ψ (f z) = f (Ψ z)) :
    ∀ n : ℕ, ∀ z : OnePoint ℂ, Ψ (f^[n] z) = f^[n] (Ψ z)
  | 0, _ => rfl
  | n + 1, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm,
      iterate_commute_homeomorph hcomm n z]

private lemma image_sphereFatouSet_subset_of_commute {f : OnePoint ℂ → OnePoint ℂ}
    {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hcomm : ∀ z, Ψ (f z) = f (Ψ z)) :
    Ψ '' sphereFatouSet ∅ f ⊆ sphereFatouSet ∅ f := by
  let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let ψ : M ≃ₜ M := riemannSphereEquiv.symm.trans (Ψ.trans riemannSphereEquiv)
  rintro _ ⟨z, hzF, rfl⟩
  obtain ⟨W, hWo, hNW, hzW⟩ := mem_sphereFatouSet_iff.mp hzF
  obtain ⟨_, _, heq_norm⟩ := isNormalIterateOn_iff.mp hNW
  refine mem_sphereFatouSet_iff.mpr
    ⟨Ψ '' W, Ψ.isOpenMap _ hWo, isNormalIterateOn_iff.mpr
      ⟨by simp, fun _ ↦ by simp, ?_⟩, ⟨z, hzW, rfl⟩⟩
  rintro _ ⟨x₀, hx₀W, rfl⟩ W₀ hW₀
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_uniformity_dist.mp hW₀
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ψ.continuous) ε hε
  have heq := heq_norm x₀ hx₀W _ (Metric.dist_mem_uniformity hδ)
  have htend : Tendsto Ψ.symm (𝓝[Ψ '' W] (Ψ x₀)) (𝓝[W] x₀) := by
    have him : Ψ.symm '' (Ψ '' W) = W := by
      ext u
      refine ⟨?_, fun h ↦ ⟨Ψ u, ⟨u, h, rfl⟩, Ψ.symm_apply_apply u⟩⟩
      rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
      rw [← h, Ψ.symm_apply_apply]; exact hv
    simpa only [Ψ.symm_apply_apply, him] using
      (Ψ.symm.continuous.continuousWithinAt (s := Ψ '' W) (x := Ψ x₀)).tendsto_nhdsWithin
        (mapsTo_image Ψ.symm (Ψ '' W))
  filter_upwards [htend.eventually heq] with x hx n
  have hfn : ∀ u : OnePoint ℂ, riemannSphereEquiv (f^[n] u) =
      ψ (riemannSphereEquiv (f^[n] (Ψ.symm u))) := fun u ↦ by
    have h1 : f^[n] u = Ψ (f^[n] (Ψ.symm u)) := by
      rw [iterate_commute_homeomorph hcomm n (Ψ.symm u), Ψ.apply_symm_apply]
    simp [ψ, h1]
  dsimp only [Function.comp_apply]
  rw [hfn (Ψ x₀), hfn x, Ψ.symm_apply_apply]
  exact hε_sub (hδ_sub (hx n))

private lemma image_sphereFatouSet_eq_of_commute {f : OnePoint ℂ → OnePoint ℂ}
    {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hcomm : ∀ z, Ψ (f z) = f (Ψ z)) :
    Ψ '' sphereFatouSet ∅ f = sphereFatouSet ∅ f := by
  have hcomm_symm : ∀ z, Ψ.symm (f z) = f (Ψ.symm z) := fun z ↦
    Ψ.injective (by rw [Ψ.apply_symm_apply, hcomm, Ψ.apply_symm_apply])
  refine Subset.antisymm (image_sphereFatouSet_subset_of_commute hcomm) fun y hy ↦ ?_
  exact ⟨Ψ.symm y, image_sphereFatouSet_subset_of_commute hcomm_symm ⟨y, hy, rfl⟩,
    Ψ.apply_symm_apply y⟩

private lemma eq_connectedComponentIn_of_mem {f : OnePoint ℂ → OnePoint ℂ}
    {U₀ : Set (OnePoint ℂ)} (hU₀ : IsFatouComponent ∅ f U₀) {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ U₀) :
    U₀ = connectedComponentIn (sphereFatouSet ∅ f) z₀ := by
  obtain ⟨z, _, rfl⟩ := hU₀
  exact connectedComponentIn_eq hz₀

private lemma image_fatouComponent_eq_self_of_commute {f : OnePoint ℂ → OnePoint ℂ}
    {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hcomm : ∀ z, Ψ (f z) = f (Ψ z))
    {U₀ : Set (OnePoint ℂ)} (hU₀ : IsFatouComponent ∅ f U₀)
    {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ U₀) (hΨz₀ : Ψ z₀ ∈ U₀) :
    Ψ '' U₀ = U₀ := by
  have hF_eq : Ψ '' sphereFatouSet ∅ f = sphereFatouSet ∅ f :=
    image_sphereFatouSet_eq_of_commute hcomm
  have hU₀_cc : U₀ = connectedComponentIn (sphereFatouSet ∅ f) z₀ :=
    eq_connectedComponentIn_of_mem hU₀ hz₀
  have hU₀_cc' : U₀ = connectedComponentIn (sphereFatouSet ∅ f) (Ψ z₀) :=
    eq_connectedComponentIn_of_mem hU₀ hΨz₀
  have hsub1 : Ψ '' U₀ ⊆ U₀ := by
    have h1 : Ψ '' U₀ ⊆ connectedComponentIn (sphereFatouSet ∅ f) (Ψ z₀) := by
      refine IsPreconnected.subset_connectedComponentIn
        (hU₀.isConnected.isPreconnected.image Ψ Ψ.continuous.continuousOn) ⟨z₀, hz₀, rfl⟩ ?_
      rw [← hF_eq]
      exact Set.image_mono hU₀.subset_sphereFatouSet
    rwa [← hU₀_cc'] at h1
  have hcomm_symm : ∀ z, Ψ.symm (f z) = f (Ψ.symm z) := fun z ↦
    Ψ.injective (by rw [Ψ.apply_symm_apply, hcomm, Ψ.apply_symm_apply])
  have hsub2 : Ψ.symm '' U₀ ⊆ U₀ := by
    have h1 : Ψ.symm '' U₀ ⊆ connectedComponentIn (sphereFatouSet ∅ f) z₀ := by
      refine IsPreconnected.subset_connectedComponentIn
        (hU₀.isConnected.isPreconnected.image Ψ.symm Ψ.symm.continuous.continuousOn)
        ⟨Ψ z₀, hΨz₀, Ψ.symm_apply_apply z₀⟩ ?_
      rw [← image_sphereFatouSet_eq_of_commute hcomm_symm]
      exact Set.image_mono hU₀.subset_sphereFatouSet
    rwa [← hU₀_cc] at h1
  refine Subset.antisymm hsub1 fun y hy ↦ ?_
  exact ⟨Ψ.symm y, hsub2 ⟨y, hy, rfl⟩, Ψ.apply_symm_apply y⟩

/-! ### Section 2: Normalization and Riemann uniformization of a wandering Fatou component -/

private lemma exists_normalized_wandering_domain
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) (hnm : ¬ IsMobiusSphere f)
    {U : Set (OnePoint ℂ)} (hU : IsFatouComponent ∅ f U)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U)) :
    ∃ (f' : OnePoint ℂ → OnePoint ℂ) (U₀ : Set (OnePoint ℂ)) (h : ℂ → OnePoint ℂ)
      (u : ℂ → ℂ) (ι : OnePoint ℂ ≃ₜ OnePoint ℂ),
      IsClassK ∅ f' ∧ ¬ IsMobiusSphere f' ∧ IsFatouComponent ∅ f' U₀ ∧
      (OnePoint.infty : OnePoint ℂ) ∈ U₀ ∧
      Pairwise (fun m n : ℕ ↦ Disjoint (f'^[m] '' U₀) (f'^[n] '' U₀)) ∧
      (∀ k : ℕ, Set.BijOn f' (f'^[k] '' U₀) (f'^[k + 1] '' U₀)) ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) u ∧
      InjOn u (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, h w = ι.symm (u w : OnePoint ℂ)) ∧
      h 0 = (OnePoint.infty : OnePoint ℂ) ∧
      Set.BijOn h (ball (0 : ℂ) 1) U₀ ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (ball (0 : ℂ) 1) := by
  -- Step 1: Pass to a simply connected unramified tail `U₁ := f^[N₀] '' U`.
  obtain ⟨N₀, hN₀⟩ := exists_eventually_isSimplyConnected_and_bijOn hf hnm hU hdisj
  let U₁ : Set (OnePoint ℂ) := f^[N₀] '' U
  have hU₁_fc : IsFatouComponent ∅ f U₁ := isFatouComponent_iterate_image hf N₀ hU
  have hU₁_sc : IsSimplyConnected U₁ := (hN₀ N₀ le_rfl).1
  have hU₁_disj : Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' U₁) (f^[n] '' U₁) := by
    intro m n hmn
    have hm : f^[m] '' U₁ = f^[m + N₀] '' U := by
      simp only [U₁, ← Set.image_comp, ← Function.iterate_add]
    have hn : f^[n] '' U₁ = f^[n + N₀] '' U := by
      simp only [U₁, ← Set.image_comp, ← Function.iterate_add]
    rw [hm, hn]
    exact hdisj (m + N₀) (n + N₀) (by omega)
  have hU₁_bij : ∀ k : ℕ, Set.BijOn f (f^[k] '' U₁) (f^[k + 1] '' U₁) := fun k ↦ by
    have hk : f^[k] '' U₁ = f^[k + N₀] '' U := by
      simp only [U₁, ← Set.image_comp, ← Function.iterate_add]
    have hk1 : f^[k + 1] '' U₁ = f^[k + N₀ + 1] '' U := by
      simp only [U₁, ← Set.image_comp, ← Function.iterate_add, Nat.add_right_comm]
    rw [hk, hk1]
    exact (hN₀ (k + N₀) (by omega)).2
  -- Step 2: Möbius conjugate sending `p₀ ∈ U₁` to `∞` and `f p₀ ∈ f '' U₁` to `0`.
  obtain ⟨p₀, hp₀⟩ := hU₁_fc.nonempty
  have hp₀_ne : p₀ ≠ f p₀ := by
    intro heq
    have hmem0 : p₀ ∈ f^[0] '' U₁ := by simpa using hp₀
    have hmem1 : p₀ ∈ f^[1] '' U₁ := ⟨p₀, hp₀, by simpa using heq.symm⟩
    exact Set.disjoint_left.mp (hU₁_disj (by decide : (0 : ℕ) ≠ 1)) hmem0 hmem1
  have hinf_ne_zero : (OnePoint.infty : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) :=
    (OnePoint.coe_ne_infty (0 : ℂ)).symm
  obtain ⟨m_gl, hm_p0, hm_p1⟩ := MulAction.is_two_pretransitive_iff.mp
    (OnePoint.instIsMultiplyPretransitiveGL (K := ℂ)) hp₀_ne hinf_ne_zero
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m_gl
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  let U₀ : Set (OnePoint ℂ) := hm '' U₁
  have hf'_K : IsClassK ∅ f' := by
    have := hf.conj_smul m_gl; simpa using this
  have hf'_nm : ¬ IsMobiusSphere f' := by
    rwa [isMobiusSphere_conj_smul_iff]
  have hU₀_fc : IsFatouComponent ∅ f' U₀ := by
    obtain ⟨z₁, hz₁F, hz₁_eq⟩ := isFatouComponent_iff.mp hU₁_fc
    refine isFatouComponent_iff.mpr ⟨hm z₁, ?_, ?_⟩
    · have hF := sphereFatouSet_conj_smul (∅ : Set (OnePoint ℂ)) f m_gl
      rw [Set.image_empty] at hF
      rw [hF]; exact ⟨z₁, hz₁F, rfl⟩
    · have hF := sphereFatouSet_conj_smul (∅ : Set (OnePoint ℂ)) f m_gl
      rw [Set.image_empty] at hF
      rw [hF, ← hm.image_connectedComponentIn hz₁F]
      exact congrArg (hm '' ·) hz₁_eq
  have hinf_U₀ : (OnePoint.infty : OnePoint ℂ) ∈ U₀ := ⟨p₀, hp₀, hm_p0⟩
  have hzero_fU₀ : ((0 : ℂ) : OnePoint ℂ) ∈ f' '' U₀ :=
    ⟨hm p₀, ⟨p₀, hp₀, rfl⟩, by simp [f', hm, hm_p1]⟩
  have hiter_f' : ∀ n : ℕ, f'^[n] '' U₀ = hm '' (f^[n] '' U₁) := fun n ↦ by
    have hpt : ∀ x, f'^[n] (hm x) = hm (f^[n] x) := fun x ↦ by
      change (hm ∘ f ∘ hm.symm)^[n] (hm x) = hm (f^[n] x)
      rw [iterate_conj_smul f m_gl n]; simp [hm]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f^[n] x, ⟨x, hx, rfl⟩, (hpt x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨hm x, ⟨x, hx, rfl⟩, hpt x⟩
  have hU₀_disj : Pairwise fun m n : ℕ ↦ Disjoint (f'^[m] '' U₀) (f'^[n] '' U₀) := by
    intro m n hmn
    rw [hiter_f' m, hiter_f' n]
    exact Set.disjoint_image_of_injective hm.injective (hU₁_disj hmn)
  have hU₀_bij : ∀ k : ℕ, Set.BijOn f' (f'^[k] '' U₀) (f'^[k + 1] '' U₀) := fun k ↦ by
    rw [hiter_f' k, hiter_f' (k + 1)]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨f x, (hU₁_bij k).mapsTo hx, ?_⟩
      simp [f']
    · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
      have h1 : f x₁ = f x₂ := hm.injective (by simpa [f'] using hEq)
      exact congrArg hm ((hU₁_bij k).injOn hx₁ hx₂ h1)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hU₁_bij k).surjOn hy
      exact ⟨hm x, ⟨x, hx, rfl⟩, by simp [f']⟩
  -- Step 3: Invert `U₀` via `J = !![0, 1; 1, 0]` to a bounded simply connected planar domain `V₀`.
  let J : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℂ), 1; 1, 0] (by norm_num)
  let ι : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul J
  have hι_inf : ι (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change J • (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_infty_eq_ite]
    simp [J, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hι_zero : ι ((0 : ℂ) : OnePoint ℂ) = (OnePoint.infty : OnePoint ℂ) := by
    change J • ((0 : ℂ) : OnePoint ℂ) = (OnePoint.infty : OnePoint ℂ)
    rw [OnePoint.smul_some_eq_ite]
    simp [J, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hι_coe : ∀ z : ℂ, z ≠ 0 → ι (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := fun z hz ↦ by
    change J • (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_some_eq_ite]
    simp [J, Matrix.GeneralLinearGroup.mkOfDetNeZero, hz]
  have hι_inv : ∀ x : OnePoint ℂ, ι (ι x) = x := fun x ↦ by
    induction x using OnePoint.rec with
    | infty => rw [hι_inf, hι_zero]
    | coe z =>
      by_cases hz : z = 0
      · subst hz; rw [hι_zero, hι_inf]
      · rw [hι_coe z hz, hι_coe z⁻¹ (inv_ne_zero hz), inv_inv]
  have hι_symm_eq : ∀ x : OnePoint ℂ, ι.symm x = ι x := fun x ↦
    ι.injective (by rw [ι.apply_symm_apply, hι_inv])
  have hzero_not_U₀ : ((0 : ℂ) : OnePoint ℂ) ∉ U₀ := fun h0 ↦
    Set.disjoint_left.mp (hU₀_disj (by decide : (0 : ℕ) ≠ 1))
      (by simpa using h0) (by simpa using hzero_fU₀)
  have hinf_not_ιU₀ : (OnePoint.infty : OnePoint ℂ) ∉ ι '' U₀ := by
    rintro ⟨x, hx, hx_eq⟩
    have hx0 : x = ((0 : ℂ) : OnePoint ℂ) := ι.injective (hx_eq.trans hι_zero.symm)
    exact hzero_not_U₀ (hx0 ▸ hx)
  let V₀ : Set ℂ := OnePoint.some ⁻¹' (ι '' U₀)
  have hV₀_open : IsOpen V₀ := (ι.isOpenMap _ hU₀_fc.isOpen).preimage OnePoint.continuous_coe
  have h0_V₀ : (0 : ℂ) ∈ V₀ := by
    change ((0 : ℂ) : OnePoint ℂ) ∈ ι '' U₀
    exact ⟨OnePoint.infty, hinf_U₀, hι_inf⟩
  -- Boundedness of `V₀`: `f' '' U₀` is open and contains `0`, disjoint from `U₀`.
  have hfU₀_open : IsOpen (f' '' U₀) := (hf'_K.isFatouComponent_image hU₀_fc).isOpen
  have hpre0_open : IsOpen (OnePoint.some ⁻¹' (f' '' U₀)) :=
    hfU₀_open.preimage OnePoint.continuous_coe
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre0_open 0 hzero_fU₀
  have hV₀_bdd : ∀ w ∈ V₀, ‖w‖ ≤ r₀⁻¹ := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [inv_nonneg.mpr hr₀_pos.le]
    · have hinv_U₀ : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈ U₀ := by
        rcases hw with ⟨x, hx, hxe⟩
        have hx_eq : x = ι (w : OnePoint ℂ) := by rw [← hxe, hι_inv]
        rw [hx_eq, hι_coe w hw0] at hx
        exact hx
      have hnot_ball : w⁻¹ ∉ ball (0 : ℂ) r₀ := fun hb ↦
        Set.disjoint_left.mp (hU₀_disj (by decide : (0 : ℕ) ≠ 1))
          (by simpa using hinv_U₀) (by simpa using hr₀_sub hb)
      have hge : r₀ ≤ ‖w⁻¹‖ := by
        simpa [mem_ball_zero_iff, not_lt] using hnot_ball
      rw [norm_inv] at hge
      exact (le_inv_comm₀ hr₀_pos (norm_pos_iff.mpr hw0)).mp hge
  have hV₀_ne_univ : V₀ ≠ Set.univ := fun huniv ↦ by
    have hmem : ((r₀⁻¹ + 1 : ℝ) : ℂ) ∈ V₀ := huniv.symm ▸ mem_univ _
    have hle := hV₀_bdd _ hmem
    have hnorm : ‖((r₀⁻¹ + 1 : ℝ) : ℂ)‖ = r₀⁻¹ + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  -- Simple connectivity of `V₀` transferred via `V₀ ≃ₜ ι '' U₀ ≃ₜ U₀ ≃ₜ U₁`.
  have hV₀_sc : IsSimplyConnected V₀ := by
    let e₁ : ↥U₁ ≃ₜ ↥U₀ :=
      { toFun := fun x ↦ ⟨hm x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨hm.symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy, hm.symm_apply_apply]; exact hx⟩
        left_inv := fun x ↦ Subtype.ext (hm.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (hm.apply_symm_apply y.1)
        continuous_toFun := continuous_induced_rng.mpr (hm.continuous.comp continuous_subtype_val)
        continuous_invFun :=
          continuous_induced_rng.mpr (hm.symm.continuous.comp continuous_subtype_val) }
    let e₂ : ↥U₀ ≃ₜ ↥V₀ :=
      { toFun := fun y ↦ ⟨OnePoint.affineChart (ι y.1), by
          have hne : ι y.1 ≠ OnePoint.infty := fun h ↦ hinf_not_ιU₀ ⟨y.1, y.2, h⟩
          have hsrc : ι y.1 ∈ OnePoint.affineChart.source := by
            simpa [OnePoint.affineChart_source] using hne
          change ((OnePoint.affineChart (ι y.1) : ℂ) : OnePoint ℂ) ∈ ι '' U₀
          have hcoe : ((OnePoint.affineChart (ι y.1) : ℂ) : OnePoint ℂ) = ι y.1 := by
            simpa [OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hsrc
          rw [hcoe]
          exact ⟨y.1, y.2, rfl⟩⟩
        invFun := fun w ↦ ⟨ι.symm (w.1 : OnePoint ℂ), by
          rcases w.2 with ⟨x, hx, hxe⟩
          rw [← hxe, ι.symm_apply_apply]; exact hx⟩
        left_inv := fun y ↦ Subtype.ext (by
          have hne : ι y.1 ≠ OnePoint.infty := fun h ↦ hinf_not_ιU₀ ⟨y.1, y.2, h⟩
          have hsrc : ι y.1 ∈ OnePoint.affineChart.source := by
            simpa [OnePoint.affineChart_source] using hne
          change ι.symm ((OnePoint.affineChart (ι y.1) : ℂ) : OnePoint ℂ) = y.1
          have hcoe : ((OnePoint.affineChart (ι y.1) : ℂ) : OnePoint ℂ) = ι y.1 := by
            simpa [OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hsrc
          rw [hcoe, ι.symm_apply_apply])
        right_inv := fun w ↦ Subtype.ext (by
          change OnePoint.affineChart (ι (ι.symm (w.1 : OnePoint ℂ))) = w.1
          rw [ι.apply_symm_apply]; exact OnePoint.affineChart_coe w.1)
        continuous_toFun := continuous_induced_rng.mpr (by
          refine OnePoint.affineChart.continuousOn.comp_continuous
            (ι.continuous.comp continuous_subtype_val) fun y ↦ ?_
          have hne : ι y.1 ≠ OnePoint.infty := fun h ↦ hinf_not_ιU₀ ⟨y.1, y.2, h⟩
          simpa [OnePoint.affineChart_source] using hne)
        continuous_invFun := continuous_induced_rng.mpr
          (ι.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)) }
    have : SimplyConnectedSpace ↥U₁ := hU₁_sc
    exact (e₁.trans e₂).symm.toHomotopyEquiv.simplyConnectedSpace
  -- Step 4: Normalized Riemann map `φ_R : V₀ → ball 0 1`, inverse `u : ball 0 1 → V₀`.
  obtain ⟨φ_R, hφ_R⟩ := TauCeti.exists_isNormalizedRiemannMapOn hV₀_open hV₀_sc hV₀_ne_univ h0_V₀
  let u : ℂ → ℂ := Function.invFunOn φ_R V₀
  have hu_bij : Set.BijOn u (ball (0 : ℂ) 1) V₀ :=
    ⟨hφ_R.surjOn.mapsTo_invFunOn, hφ_R.surjOn.rightInvOn_invFunOn.injOn,
      fun c hc ↦ ⟨φ_R c, hφ_R.mapsTo hc, hφ_R.injOn.leftInvOn_invFunOn hc⟩⟩
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := by
    rw [← hφ_R.image_eq]
    exact DifferentiableOn.invFunOn hφ_R.differentiableOn hV₀_open hφ_R.injOn
  have hu_bdd : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) u :=
    ⟨hu_diff, r₀⁻¹, inv_nonneg.mpr hr₀_pos.le, fun w hw ↦ hV₀_bdd (u w) (hu_bij.mapsTo hw)⟩
  have hu0 : u 0 = 0 := by
    change Function.invFunOn φ_R V₀ 0 = 0
    conv_lhs => rw [← hφ_R.map_base]
    exact hφ_R.injOn.leftInvOn_invFunOn h0_V₀
  let h : ℂ → OnePoint ℂ := fun w ↦ ι.symm (u w : OnePoint ℂ)
  have hh0 : h 0 = (OnePoint.infty : OnePoint ℂ) := by
    simp [h, hu0, hι_symm_eq, hι_zero]
  have hh_bij : Set.BijOn h (ball (0 : ℂ) 1) U₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hmem : (u w : OnePoint ℂ) ∈ ι '' U₀ := hu_bij.mapsTo hw
      rcases hmem with ⟨x, hx, hxe⟩
      change ι.symm (u w : OnePoint ℂ) ∈ U₀
      rw [← hxe, ι.symm_apply_apply]; exact hx
    · intro w₁ hw₁ w₂ hw₂ hEq
      exact hu_bij.injOn hw₁ hw₂ (OnePoint.coe_injective (ι.symm.injective hEq))
    · intro x hx
      have hne : ι x ≠ OnePoint.infty := fun h ↦ hinf_not_ιU₀ ⟨x, hx, h⟩
      induction hix : ι x using OnePoint.rec with
      | infty => exact absurd hix hne
      | coe c =>
        have hcV : c ∈ V₀ := by
          change (c : OnePoint ℂ) ∈ ι '' U₀
          rw [← hix]; exact ⟨x, hx, rfl⟩
        obtain ⟨w, hw, hwc⟩ := hu_bij.surjOn hcV
        refine ⟨w, hw, ?_⟩
        change ι.symm (u w : OnePoint ℂ) = x
        rw [hwc, ← hix, ι.symm_apply_apply]
  have hh_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (ball (0 : ℂ) 1) := by
    have hιs_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ι.symm : OnePoint ℂ → OnePoint ℂ) := by
      have h1 : (ι.symm : OnePoint ℂ → OnePoint ℂ) = fun x ↦ J⁻¹ • x := rfl
      rw [h1]
      exact (contMDiff_const_smul (I := 𝓘(ℂ)) (M := OnePoint ℂ) (n := ω) J⁻¹).mdifferentiable
        (by simp)
    intro w hw
    have hu_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ (u z : OnePoint ℂ)) w :=
      OnePoint.mdifferentiableAt_coe_comp_iff.mpr
        (mdifferentiableAt_iff_differentiableAt.mpr
          (hu_diff.differentiableAt (isOpen_ball.mem_nhds hw)))
    exact ((hιs_md (u w : OnePoint ℂ)).comp w hu_at).mdifferentiableWithinAt
  exact ⟨f', U₀, h, u, ι, hf'_K, hf'_nm, hU₀_fc, hinf_U₀, hU₀_disj, hU₀_bij, hu_bdd, hu_bij.injOn,
    fun _ _ ↦ rfl, hh0, hh_bij, hh_md⟩

/-! ### Section 3: Local `C¹` dependence of conjugated evaluations via IFT -/

private lemma contDiffAt_beltrami_conj_eval {M : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {ρ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ)} (hρ0 : ρ 0 = Homeomorph.refl ℂ)
    {W : Set ℂ} (hW_open : IsOpen W)
    (hρ_cd : ContDiffOn ℝ 1 (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2) (ball (0 : Fin M → ℝ) ε₀ ×ˢ W))
    {f' : OnePoint ℂ → OnePoint ℂ} (hf'_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f')
    {x y : ℂ} (hxW : x ∈ W) (hyW : y ∈ W) (hfx : f' (x : OnePoint ℂ) = (y : OnePoint ℂ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε,
        onePointHomeomorphOfHomeomorph (ρ t)
          (f' ((onePointHomeomorphOfHomeomorph (ρ t)).symm (x : OnePoint ℂ))) ≠
          (OnePoint.infty : OnePoint ℂ)) ∧
      ContDiffOn ℝ 1 (fun t : Fin M → ℝ ↦
        OnePoint.affineChart (onePointHomeomorphOfHomeomorph (ρ t)
          (f' ((onePointHomeomorphOfHomeomorph (ρ t)).symm (x : OnePoint ℂ)))))
        (ball (0 : Fin M → ℝ) ε) := by
  let P : (Fin M → ℝ) × ℂ → (Fin M → ℝ) × ℂ := fun p ↦ (p.1, ρ p.1 p.2)
  have hmem0x : ((0 : Fin M → ℝ), x) ∈ ball (0 : Fin M → ℝ) ε₀ ×ˢ W :=
    ⟨mem_ball_self hε₀, hxW⟩
  have hρ_at_x : ContDiffAt ℝ 1 (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2) (0, x) :=
    hρ_cd.contDiffAt ((isOpen_ball.prod hW_open).mem_nhds hmem0x)
  have hP_cd : ContDiffAt ℝ 1 P (0, x) := contDiffAt_fst.prodMk hρ_at_x
  -- Compute the invertible derivative `L` of `P` at `(0, x)`.
  let A : (Fin M → ℝ) →L[ℝ] ℂ := fderiv ℝ (fun t ↦ ρ t x) 0
  let L : ((Fin M → ℝ) × ℂ) ≃L[ℝ] ((Fin M → ℝ) × ℂ) :=
    { toFun := fun p ↦ (p.1, A p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - A p.1)
      map_add' := fun p q ↦ by ext <;> simp [map_add]; abel
      map_smul' := fun r p ↦ by ext <;> simp [_root_.map_smul, smul_add]
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      continuous_toFun :=
        continuous_fst.prodMk ((A.continuous.comp continuous_fst).add continuous_snd)
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.sub (A.continuous.comp continuous_fst)) }
  have hP_fd : HasFDerivAt P (L : ((Fin M → ℝ) × ℂ) →L[ℝ] ((Fin M → ℝ) × ℂ)) (0, x) := by
    have hρ_diff : DifferentiableAt ℝ (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2) (0, x) :=
      hρ_at_x.differentiableAt one_ne_zero
    let D := fderiv ℝ (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2) (0, x)
    have hD_eq : D = A.comp (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℂ) +
        ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℂ := by
      ext v
      · have h1 : HasFDerivAt (fun t : Fin M → ℝ ↦ ρ t x)
            (D.comp (ContinuousLinearMap.inl ℝ (Fin M → ℝ) ℂ)) 0 := by
          have hinl : HasFDerivAt (fun t : Fin M → ℝ ↦ (t, x))
              (ContinuousLinearMap.inl ℝ (Fin M → ℝ) ℂ) 0 :=
            (hasFDerivAt_id 0).prodMk (hasFDerivAt_const x 0)
          exact hρ_diff.hasFDerivAt.comp 0 hinl
        have h1' : A = D.comp (ContinuousLinearMap.inl ℝ (Fin M → ℝ) ℂ) := h1.fderiv
        simp [h1']
      · have h2 : HasFDerivAt (fun z : ℂ ↦ ρ 0 z)
            (D.comp (ContinuousLinearMap.inr ℝ (Fin M → ℝ) ℂ)) x := by
          have hinr : HasFDerivAt (fun z : ℂ ↦ ((0 : Fin M → ℝ), z))
              (ContinuousLinearMap.inr ℝ (Fin M → ℝ) ℂ) x :=
            (hasFDerivAt_const (0 : Fin M → ℝ) x).prodMk (hasFDerivAt_id x)
          exact hρ_diff.hasFDerivAt.comp x hinr
        have h2' : HasFDerivAt (fun z : ℂ ↦ ρ 0 z) (ContinuousLinearMap.id ℝ ℂ) x := by
          have : (fun z : ℂ ↦ ρ 0 z) = id := by ext z; simp [hρ0]
          rw [this]; exact hasFDerivAt_id x
        have heq := h2.unique h2'
        simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) heq
    have hL_eq : (L : ((Fin M → ℝ) × ℂ) →L[ℝ] ((Fin M → ℝ) × ℂ)) =
        (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℂ).prod D := by
      ext v <;> simp [L, hD_eq]
    rw [hL_eq]
    exact hasFDerivAt_fst.prodMk hρ_diff.hasFDerivAt
  -- Apply the `C¹` Inverse Function Theorem to `P` at `(0, x)`.
  have hP0x : P (0, x) = (0, x) := by simp [P, hρ0]
  let Q := hP_cd.localInverse hP_fd one_ne_zero
  have hQ_cd : ContDiffAt ℝ 1 Q (0, x) := by
    rw [← hP0x]; exact hP_cd.to_localInverse hP_fd one_ne_zero
  have hQ_right : ∀ᶠ q in 𝓝 ((0 : Fin M → ℝ), x), P (Q q) = q := by
    rw [← hP0x]; exact (hP_cd.hasStrictFDerivAt hP_fd one_ne_zero).eventually_right_inverse
  have hsx_eq : (fun t : Fin M → ℝ ↦ (ρ t).symm x) =ᶠ[𝓝 0] (fun t ↦ (Q (t, x)).2) := by
    have htend : Tendsto (fun t : Fin M → ℝ ↦ (t, x)) (𝓝 0) (𝓝 ((0 : Fin M → ℝ), x)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [htend.eventually hQ_right] with t ht
    have h1 : (Q (t, x)).1 = t := congrArg Prod.fst ht
    have h2 : ρ (Q (t, x)).1 (Q (t, x)).2 = x := congrArg Prod.snd ht
    rw [h1] at h2
    exact (ρ t).injective (by rw [(ρ t).apply_symm_apply, h2])
  have hsx_cd : ContDiffAt ℝ 1 (fun t : Fin M → ℝ ↦ (ρ t).symm x) 0 :=
    (contDiffAt_snd.comp _
      (hQ_cd.comp 0 (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq hsx_eq
  -- Local holomorphic finite chart `F_loc` for `f'` near `x`.
  let V_x : Set ℂ := OnePoint.some ⁻¹' (f' ⁻¹' (OnePoint.some '' W))
  have hVx_open : IsOpen V_x :=
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hW_open).preimage hf'_md.continuous).preimage
      OnePoint.continuous_coe
  have hx_Vx : x ∈ V_x := by
    change f' (x : OnePoint ℂ) ∈ OnePoint.some '' W
    rw [hfx]; exact ⟨y, hyW, rfl⟩
  let F_loc : ℂ → ℂ := fun z ↦ OnePoint.affineChart (f' (z : OnePoint ℂ))
  have hF_loc_eq : ∀ z ∈ V_x, f' (z : OnePoint ℂ) = (F_loc z : OnePoint ℂ) := by
    intro z hz
    rcases hz with ⟨w, _, hfw⟩
    simp only [F_loc, ← hfw, OnePoint.affineChart_coe]
  have hF_loc_maps : ∀ z ∈ V_x, F_loc z ∈ W := by
    intro z hz
    rcases hz with ⟨w, hwW, hfw⟩
    have : F_loc z = w := by simp only [F_loc, ← hfw, OnePoint.affineChart_coe]
    rwa [this]
  have hF_loc_diff : DifferentiableOn ℂ F_loc V_x := by
    intro z hz
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ (F_loc u : OnePoint ℂ)) z := by
      have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
      have hcomp := (hf'_md (z : OnePoint ℂ)).comp z hcoe_md
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hVx_open.mem_nhds hz] with u hu
      exact (hF_loc_eq u hu).symm
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (OnePoint.mdifferentiableAt_coe_comp_iff.mp hmd)).differentiableWithinAt
  have hF_loc_cd : ContDiffAt ℝ 1 F_loc x :=
    ((hF_loc_diff.analyticAt (hVx_open.mem_nhds hx_Vx)).contDiffAt (n := 1)).restrict_scalars ℝ
  -- Compose `(t, F_loc ((ρ t).symm x))` into `(t, w) ↦ ρ t w` near `(0, y)`.
  have hρ_at_y : ContDiffAt ℝ 1 (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2) (0, y) :=
    hρ_cd.contDiffAt ((isOpen_ball.prod hW_open).mem_nhds ⟨mem_ball_self hε₀, hyW⟩)
  have hsx0 : (ρ 0).symm x = x := by simp [hρ0]
  have hFx : F_loc ((ρ 0).symm x) = y := by
    rw [hsx0]; simp only [F_loc, hfx, OnePoint.affineChart_coe]
  have hcomp_cd : ContDiffAt ℝ 1 (fun t : Fin M → ℝ ↦ ρ t (F_loc ((ρ t).symm x))) 0 := by
    have hF_loc_cd' : ContDiffAt ℝ 1 F_loc ((ρ 0).symm x) := by rwa [hsx0]
    have h1 : ContDiffAt ℝ 1 (fun t : Fin M → ℝ ↦ F_loc ((ρ t).symm x)) 0 :=
      ContDiffAt.comp (g := F_loc) 0 hF_loc_cd' hsx_cd
    have h2 : ContDiffAt ℝ 1 (fun t : Fin M → ℝ ↦ (t, F_loc ((ρ t).symm x))) 0 :=
      contDiffAt_id.prodMk h1
    have hρ_at_y' : ContDiffAt ℝ 1 (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2)
        (0, F_loc ((ρ 0).symm x)) := by rwa [hFx]
    exact hρ_at_y'.comp 0 h2
  -- Extract a small ball `ball 0 ε` where `(ρ t).symm x ∈ V_x` and `hcomp_cd` is `ContDiffOn ℝ 1`.
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hcomp_cd.contDiffOn le_rfl (by simp)
  have hsx_cont : ContinuousAt (fun t : Fin M → ℝ ↦ (ρ t).symm x) 0 := hsx_cd.continuousAt
  have hnhds : (U₁ ∩ ball (0 : Fin M → ℝ) ε₀ ∩
      (fun t : Fin M → ℝ ↦ (ρ t).symm x) ⁻¹' V_x) ∈ 𝓝 (0 : Fin M → ℝ) :=
    inter_mem (inter_mem hU₁_nhds (isOpen_ball.mem_nhds (mem_ball_self hε₀)))
      (hsx_cont.preimage_mem_nhds (hsx0.symm ▸ hVx_open.mem_nhds hx_Vx))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min ε ε₀, lt_min hε_pos hε₀, min_le_right _ _, ?_, ?_⟩
  · intro t ht
    have ht_in : (ρ t).symm x ∈ V_x := (hε_sub (ball_subset_ball (min_le_left _ _) ht)).2
    have hval : onePointHomeomorphOfHomeomorph (ρ t)
        (f' ((onePointHomeomorphOfHomeomorph (ρ t)).symm (x : OnePoint ℂ))) =
        ((ρ t (F_loc ((ρ t).symm x)) : ℂ) : OnePoint ℂ) := by
      simp only [onePointHomeomorphOfHomeomorph_symm, onePointHomeomorphOfHomeomorph_coe,
        hF_loc_eq _ ht_in]
    rw [hval]
    exact OnePoint.coe_ne_infty _
  · refine (hU₁_cd.mono fun t ht ↦ (hε_sub (ball_subset_ball (min_le_left _ _) ht)).1.1).congr
      fun t ht ↦ ?_
    have ht_in : (ρ t).symm x ∈ V_x := (hε_sub (ball_subset_ball (min_le_left _ _) ht)).2
    have hval : onePointHomeomorphOfHomeomorph (ρ t)
        (f' ((onePointHomeomorphOfHomeomorph (ρ t)).symm (x : OnePoint ℂ))) =
        ((ρ t (F_loc ((ρ t).symm x)) : ℂ) : OnePoint ℂ) := by
      simp only [onePointHomeomorphOfHomeomorph_symm, onePointHomeomorphOfHomeomorph_coe,
        hF_loc_eq _ ht_in]
    rw [hval, OnePoint.affineChart_coe]

/-! ### Section 4: Positive Jacobian determinant for disk deformation conjugacy -/

private lemma pos_det_fderiv_disk_comp {ψ_s ψ_t : ℂ ≃ₜ ℂ} (u_rot : Circle)
    (hψs_cd : ContDiff ℝ 1 (ψ_s : ℂ → ℂ))
    (hψt_cd : ContDiff ℝ 1 (ψ_t : ℂ → ℂ))
    (hψt_symm_cd : ContDiff ℝ 1 (ψ_t.symm : ℂ → ℂ))
    (hψs_jac : ∀ z : ℂ, 0 < complexJacobian (ψ_s : ℂ → ℂ) z)
    (hψt_jac : ∀ z : ℂ, 0 < complexJacobian (ψ_t : ℂ → ℂ) z) :
    ContDiff ℝ 1 (fun z : ℂ ↦ ψ_t.symm ((u_rot : ℂ) * ψ_s z)) ∧
    ∀ z : ℂ, 0 < (fderiv ℝ (fun w : ℂ ↦ ψ_t.symm ((u_rot : ℂ) * ψ_s w)) z).det := by
  have hrot_eq : (fun w : ℂ ↦ (u_rot : ℂ) * w) =
      ⇑(ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1) := by
    ext w; simp
  have hrot_cd : ContDiff ℝ 1 (fun w : ℂ ↦ (u_rot : ℂ) * w) := by
    rw [hrot_eq]
    exact (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1).contDiff
  have hφ_cd : ContDiff ℝ 1 (fun z : ℂ ↦ ψ_t.symm ((u_rot : ℂ) * ψ_s z)) :=
    hψt_symm_cd.comp (hrot_cd.comp hψs_cd)
  refine ⟨hφ_cd, fun z ↦ ?_⟩
  let g₁ : ℂ → ℂ := fun w ↦ (u_rot : ℂ) * ψ_s w
  have hg₁_fd : fderiv ℝ g₁ z =
      (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1).comp (fderiv ℝ (ψ_s : ℂ → ℂ) z) := by
    have h1 : HasFDerivAt (fun w : ℂ ↦ (u_rot : ℂ) * w)
        (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1) (ψ_s z) := by
      rw [hrot_eq]; exact (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1).hasFDerivAt
    have h2 : HasFDerivAt (ψ_s : ℂ → ℂ) (fderiv ℝ (ψ_s : ℂ → ℂ) z) z :=
      (hψs_cd.differentiable one_ne_zero z).hasFDerivAt
    exact (h1.comp z h2).fderiv
  have hφ_fd : fderiv ℝ (fun w : ℂ ↦ ψ_t.symm ((u_rot : ℂ) * ψ_s w)) z =
      (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z)).comp (fderiv ℝ g₁ z) :=
    fderiv_comp z (hψt_symm_cd.differentiable one_ne_zero (g₁ z))
      ((hrot_cd.comp hψs_cd).differentiable one_ne_zero z)
  have hdet_rot : (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1).det = 1 := by
    have h1 : (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1) =
        fderiv ℝ (fun w : ℂ ↦ (u_rot : ℂ) * w) 0 := by
      rw [hrot_eq]
      exact (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1).hasFDerivAt.fderiv.symm
    rw [h1, det_fderiv_eq_complexJacobian_sb, complexJacobian_apply]
    have hd : HasDerivAt (fun w : ℂ ↦ (u_rot : ℂ) * w) (u_rot : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (u_rot : ℂ)
    have hpart : planarWirtingerDeriv (fun w : ℂ ↦ (u_rot : ℂ) * w) 0 = (u_rot : ℂ) := by
      rw [planarWirtingerDeriv_eq_fderiv]
      have hfd := hd.hasFDerivAt.restrictScalars ℝ |>.fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have hbar : planarWirtingerDerivBar (fun w : ℂ ↦ (u_rot : ℂ) * w) 0 = 0 := by
      rw [planarWirtingerDerivBar_eq_fderiv]
      have hfd := hd.hasFDerivAt.restrictScalars ℝ |>.fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [hpart, hbar]
    simp [Circle.norm_coe]
  have hdet_symm : 0 < (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z)).det := by
    have hcomp_id : (fderiv ℝ (ψ_t : ℂ → ℂ) (ψ_t.symm (g₁ z))).comp
        (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z)) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 : ((ψ_t : ℂ → ℂ) ∘ (ψ_t.symm : ℂ → ℂ)) = id := funext ψ_t.apply_symm_apply
      have h2 := fderiv_comp (g₁ z) (hψt_cd.differentiable one_ne_zero (ψ_t.symm (g₁ z)))
        (hψt_symm_cd.differentiable one_ne_zero (g₁ z))
      rw [h1, fderiv_id] at h2
      exact h2.symm
    have hmul : (fderiv ℝ (ψ_t : ℂ → ℂ) (ψ_t.symm (g₁ z))).det *
        (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z)).det = 1 := by
      calc (fderiv ℝ (ψ_t : ℂ → ℂ) (ψ_t.symm (g₁ z))).det *
            (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z)).det
          = ((fderiv ℝ (ψ_t : ℂ → ℂ) (ψ_t.symm (g₁ z))).comp
              (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z))).det := by
            simp [ContinuousLinearMap.det, LinearMap.det_comp]
        _ = (ContinuousLinearMap.id ℝ ℂ).det := by rw [hcomp_id]
        _ = 1 := by simp [ContinuousLinearMap.det]
    have hpos_t : 0 < (fderiv ℝ (ψ_t : ℂ → ℂ) (ψ_t.symm (g₁ z))).det := by
      rw [det_fderiv_eq_complexJacobian_sb]; exact hψt_jac _
    nlinarith
  have hdet_s : 0 < (fderiv ℝ (ψ_s : ℂ → ℂ) z).det := by
    rw [det_fderiv_eq_complexJacobian_sb]; exact hψs_jac z
  have hdet_eq : (fderiv ℝ (fun w : ℂ ↦ ψ_t.symm ((u_rot : ℂ) * ψ_s w)) z).det =
      (fderiv ℝ (ψ_t.symm : ℂ → ℂ) (g₁ z)).det *
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rot : ℂ) 1).det *
          (fderiv ℝ (ψ_s : ℂ → ℂ) z).det) := by
    rw [hφ_fd, hg₁_fd]
    simp [ContinuousLinearMap.det, LinearMap.det_comp]
  rw [hdet_eq, hdet_rot, one_mul]
  exact mul_pos hdet_symm hdet_s

/-! ### Section 5: Main Theorem — No Wandering Fatou Components -/

/-- **Sullivan's No-Wandering-Domains Theorem** (assembly): a globally holomorphic non-Möbius
class-$\mathbb{K}$ map (`IsClassK ∅ f`, `¬ IsMobiusSphere f`) has no Fatou component whose forward
iterates are pairwise disjoint. -/
theorem not_disjoint_iterate_of_isFatouComponent
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) (hnm : ¬ IsMobiusSphere f)
    {U : Set (OnePoint ℂ)} (hU : IsFatouComponent ∅ f U)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U)) :
    False := by
  classical
  -- Step 1: Normalize to `(f', U₀, h, u, ι)` with `∞ ∈ U₀`, `h 0 = ∞`, `h = ι.symm ∘ u`.
  obtain ⟨f', U₀, h, u, ι, hf'_K, hf'_nm, hU₀_fc, hinf_U₀, hU₀_disj, hU₀_bij, hu_bdd, hu_inj,
    hh_eq, hh0, hh_bij, hh_md⟩ := exists_normalized_wandering_domain hf hnm hU hdisj
  have hf'_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f' := fun z ↦ hf'_K.mdifferentiableAt (by simp)
  have hf'_nc : ∃ x y, f' x ≠ f' y := by
    by_contra hnc; push Not at hnc
    exact hf'_K.not_eventuallyConst (z := (OnePoint.infty : OnePoint ℂ)) (by simp)
      (eventuallyConst_iff_exists_eventuallyEq.mpr
        ⟨f' OnePoint.infty, Eventually.of_forall fun z ↦ hnc z OnePoint.infty⟩)
  -- Step 2: Set dimension `M = 4d + 3 > N = 4d + 2` where `d = degree f' ≥ 2`.
  let d : ℕ := TauCeti.RiemannSurface.degree f'
  have hd2 : 2 ≤ d := two_le_degree_of_isClassK_empty hf'_K hf'_nm
  let N : ℕ := 4 * d + 2
  let M : ℕ := 4 * d + 3
  have hNM : N < M := by omega
  have hM_pos : 0 < M := by omega
  -- Step 3: Build smooth disk deformation family `(ψ, ν, dν)`.
  obtain ⟨ε₀, C₁, ψ, ν, dν, hε₀, hC₁, hψ0, hψ_props, hψ_diff, hψ_rigid⟩ :=
    exists_diskDeform_family M hM_pos
  -- Step 4: Pull back to an `f'`-invariant grand-orbit Beltrami family `(K, R, μ, dμ)`.
  obtain ⟨K, R, μ, dμ, hK_cl, hK_sub, hK_disj, hμ0, hμ_meas, hμ_supp, hμ_bound, hdμ_meas,
    hdμ_supp, hdμ_bound, hdμ_lip, hμ_taylor, hμ_inv, hμ_match⟩ :=
    exists_grandOrbit_beltrami_family hf'_K hU₀_fc.isOpen hU₀_disj hU₀_bij hh0 hh_bij hh_md
      hε₀ hC₁ hψ0
      (fun t ht ↦
        let p := hψ_props t ht
        ⟨p.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1,
          p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2⟩)
      hψ_diff
  -- Step 5: Solve the global Beltrami family `(μ, dμ)` to get `ρ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ)`.
  obtain ⟨ρ, hρ0, hρ_sol, ⟨C_lip, hC_lip0, hρ_lip⟩, hρ_cd_all⟩ :=
    exists_beltrami_family_solution hε₀ hC₁.le hμ0 hμ_meas
      (fun t ht ↦ (hμ_supp t ht).trans hK_sub) hμ_bound hdμ_meas
      (fun t ht v ↦ (hdμ_supp t ht v).trans hK_sub) hdμ_bound hdμ_lip hμ_taylor
  let Φ : (Fin M → ℝ) → (OnePoint ℂ ≃ₜ OnePoint ℂ) := fun t ↦
    onePointHomeomorphOfHomeomorph (ρ t)
  let g : (Fin M → ℝ) → OnePoint ℂ → OnePoint ℂ := fun t ↦ Φ t ∘ f' ∘ (Φ t).symm
  -- Step 6: Choose `2 * d + 1` distinct points `x : Fin (2 * d + 1) → ℂ` in
  -- `h '' ball 0 (1 / 4) \ {∞}` with finite `f' (x i) ∈ f' '' (h '' ball 0 (1 / 4))`.
  let W_big : Set ℂ := OnePoint.some ⁻¹'
    (h '' ball (0 : ℂ) (1 / 2) ∪ f' '' (h '' ball (0 : ℂ) (1 / 2)))
  have hW_big_disj : Disjoint W_big K := hK_disj
  have hK_compl_open : IsOpen Kᶜ := hK_cl.isOpen_compl
  have hx_exists : ∃ x : Fin (2 * d + 1) → ℂ,
      Function.Injective x ∧
      ∀ i : Fin (2 * d + 1), x i ∈ Kᶜ ∧
        ∃ y : ℂ, y ∈ Kᶜ ∧ f' (x i : OnePoint ℂ) = (y : OnePoint ℂ) := by
    let w : Fin (2 * d + 1) → ℂ := fun i ↦ ((((i.1 : ℝ) + 1) / (4 * (2 * d + 1 : ℝ)) : ℝ) : ℂ)
    have hw_half : ∀ i, w i ∈ ball (0 : ℂ) (1 / 2) := fun i ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hi : (i.1 : ℝ) + 1 ≤ 2 * d + 1 := by exact_mod_cast Nat.succ_le_of_lt i.2
      have hpos : (0 : ℝ) < 4 * (2 * d + 1 : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]; linarith
    have hw_ball : ∀ i, w i ∈ ball (0 : ℂ) 1 := fun i ↦
      ball_subset_ball (by norm_num) (hw_half i)
    have hne_inf : ∀ i : Fin (2 * d + 1), h (w i) ≠ (OnePoint.infty : OnePoint ℂ) := by
      intro i heq
      have h0eq : w i = 0 :=
        hh_bij.injOn (hw_ball i) (mem_ball_self zero_lt_one) (heq.trans hh0.symm)
      have hreal : ((i.1 : ℝ) + 1) / (4 * (2 * d + 1 : ℝ)) = 0 :=
        Complex.ofReal_eq_zero.mp h0eq
      have hpos : (0 : ℝ) < ((i.1 : ℝ) + 1) / (4 * (2 * d + 1 : ℝ)) := by positivity
      linarith
    have hf_ne_inf : ∀ i : Fin (2 * d + 1), f' (h (w i)) ≠ (OnePoint.infty : OnePoint ℂ) := by
      intro i heq
      have hmem1 : (OnePoint.infty : OnePoint ℂ) ∈ f'^[1] '' U₀ :=
        ⟨h (w i), hh_bij.mapsTo (hw_ball i), by simpa using heq⟩
      have hmem0 : (OnePoint.infty : OnePoint ℂ) ∈ f'^[0] '' U₀ := by simpa using hinf_U₀
      exact Set.disjoint_left.mp (hU₀_disj (by decide : (0 : ℕ) ≠ 1)) hmem0 hmem1
    let x : Fin (2 * d + 1) → ℂ := fun i ↦ OnePoint.affineChart (h (w i))
    have hx_coe : ∀ i, (x i : OnePoint ℂ) = h (w i) := fun i ↦ by
      have hsrc : h (w i) ∈ OnePoint.affineChart.source := by
        simpa [OnePoint.affineChart_source] using hne_inf i
      simpa [x, OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hsrc
    refine ⟨x, ?_, fun i ↦ ?_⟩
    · intro i j hij
      have h1 : h (w i) = h (w j) := by rw [← hx_coe i, ← hx_coe j, hij]
      have h2 : w i = w j := hh_bij.injOn (hw_ball i) (hw_ball j) h1
      have h3 : ((i.1 : ℝ) + 1) / (4 * (2 * d + 1 : ℝ)) =
          ((j.1 : ℝ) + 1) / (4 * (2 * d + 1 : ℝ)) := Complex.ofReal_injective h2
      have hpos : (4 * (2 * d + 1 : ℝ)) ≠ 0 := by positivity
      have h4 : (i.1 : ℝ) = (j.1 : ℝ) := by
        have := (div_left_inj₀ hpos).mp h3; linarith
      exact Fin.ext (Nat.cast_injective h4)
    · have hx_in_W : x i ∈ W_big := by
        change (x i : OnePoint ℂ) ∈ h '' ball 0 (1 / 2) ∪ f' '' (h '' ball 0 (1 / 2))
        rw [hx_coe i]
        exact Or.inl ⟨w i, hw_half i, rfl⟩
      let y : ℂ := OnePoint.affineChart (f' (h (w i)))
      have hy_coe : (y : OnePoint ℂ) = f' (h (w i)) := by
        have hsrc : f' (h (w i)) ∈ OnePoint.affineChart.source := by
          simpa [OnePoint.affineChart_source] using hf_ne_inf i
        simpa [y, OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hsrc
      have hy_in_W : y ∈ W_big := by
        change (y : OnePoint ℂ) ∈ h '' ball 0 (1 / 2) ∪ f' '' (h '' ball 0 (1 / 2))
        rw [hy_coe]
        exact Or.inr ⟨h (w i), ⟨w i, hw_half i, rfl⟩, rfl⟩
      exact ⟨Set.disjoint_left.mp hW_big_disj hx_in_W, y,
        Set.disjoint_left.mp hW_big_disj hy_in_W, by rw [hx_coe i, hy_coe]⟩
  obtain ⟨x, hx_inj, hx_props⟩ := hx_exists
  -- Step 7: Around each `x i` and `y i` in `Kᶜ`, construct a positive-distance open ball in `Kᶜ`
  -- and apply `contDiffAt_beltrami_conj_eval` to get a uniform `ε₁ ∈ (0, ε₀]` where every
  -- `t ↦ OnePoint.affineChart (g t (x i))` is `ContDiffOn ℝ 1` on `ball 0 ε₁`.
  have hcd_i : ∀ i : Fin (2 * d + 1), ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε, g t (x i : OnePoint ℂ) ≠ (OnePoint.infty : OnePoint ℂ)) ∧
      ContDiffOn ℝ 1 (fun t : Fin M → ℝ ↦ OnePoint.affineChart (g t (x i : OnePoint ℂ)))
        (ball (0 : Fin M → ℝ) ε) := by
    intro i
    obtain ⟨hxK, y, hyK, hfx⟩ := hx_props i
    obtain ⟨rx, hrx_pos, hrx_sub⟩ := Metric.isOpen_iff.mp hK_compl_open (x i) hxK
    obtain ⟨ry, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hK_compl_open y hyK
    let δ_i : ℝ := min (rx / 2) (ry / 2)
    have hδ_pos : 0 < δ_i := lt_min (by positivity) (by positivity)
    let W_i : Set ℂ := ball (x i) (rx / 2) ∪ ball y (ry / 2)
    have hWi_open : IsOpen W_i := isOpen_ball.union isOpen_ball
    have hWi_dist : ∀ w ∈ W_i, ∀ z ∈ K, δ_i ≤ ‖z - w‖ := by
      intro w hw z hzK
      rcases hw with hwx | hwy
      · have hzx : rx ≤ ‖z - x i‖ := by
          by_contra hlt; push Not at hlt
          exact hrx_sub (show z ∈ ball (x i) rx by simpa [dist_eq_norm] using hlt) hzK
        have hwx' : ‖w - x i‖ < rx / 2 := by simpa [dist_eq_norm] using hwx
        have htri : ‖z - x i‖ ≤ ‖z - w‖ + ‖w - x i‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - x i)
        exact le_trans (min_le_left _ _) (by linarith)
      · have hzy : ry ≤ ‖z - y‖ := by
          by_contra hlt; push Not at hlt
          exact hry_sub (show z ∈ ball y ry by simpa [dist_eq_norm] using hlt) hzK
        have hwy' : ‖w - y‖ < ry / 2 := by simpa [dist_eq_norm] using hwy
        have htri : ‖z - y‖ ≤ ‖z - w‖ + ‖w - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - y)
        exact le_trans (min_le_right _ _) (by linarith)
    have hρ_cd_i := hρ_cd_all K W_i δ_i hK_cl hK_sub hμ_supp hWi_open hδ_pos hWi_dist
    exact contDiffAt_beltrami_conj_eval hε₀ hρ0 hWi_open hρ_cd_i hf'_md
      (Or.inl (mem_ball_self (by positivity))) (Or.inr (mem_ball_self (by positivity))) hfx
  choose ε_i hε_i_pos hε_i_le hε_i_fin hε_i_cd using hcd_i
  let ε₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_i
  have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hε_i_pos i
  have hε₁_le : ∀ i, ε₁ ≤ ε_i i := fun i ↦ Finset.inf'_le ε_i (Finset.mem_univ i)
  have hε₁_le_ε₀ : ε₁ ≤ ε₀ := le_trans (hε₁_le ⟨0, by omega⟩) (hε_i_le ⟨0, by omega⟩)
  -- Step 8: Assemble the `C¹` evaluation map `E : (Fin M → ℝ) → (Fin N → ℝ)`.
  let E : (Fin M → ℝ) → (Fin N → ℝ) := fun t j ↦
    let i : Fin (2 * d + 1) := ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then (OnePoint.affineChart (g t (x i : OnePoint ℂ))).re
    else (OnePoint.affineChart (g t (x i : OnePoint ℂ))).im
  have hE_cd : ContDiffOn ℝ 1 E (ball (0 : Fin M → ℝ) ε₁) := by
    rw [contDiffOn_pi]
    intro j
    let i : Fin (2 * d + 1) := ⟨j.1 / 2, by omega⟩
    have hci := (hε_i_cd i).mono (ball_subset_ball (hε₁_le i))
    by_cases hmod : j.1 % 2 = 0
    · have hfun : (fun t ↦ E t j) = fun t ↦ (OnePoint.affineChart (g t (x i : OnePoint ℂ))).re := by
        ext t; simp [E, i, hmod]
      rw [hfun]
      exact Complex.reCLM.contDiff.comp_contDiffOn hci
    · have hfun : (fun t ↦ E t j) = fun t ↦ (OnePoint.affineChart (g t (x i : OnePoint ℂ))).im := by
        ext t; simp [E, i, hmod]
      rw [hfun]
      exact Complex.imCLM.contDiff.comp_contDiffOn hci
  -- Step 9: Constant-rank theorem yields a nonconstant injective curve `γ` on which `E ∘ γ` is
  -- constant, hence `g (γ τ) = g t₀` for all `τ ∈ ball 0 δ`.
  obtain ⟨t₀, δ, γ, ht₀_ball, hδ_pos, hγ0, hγ_cont, hγ_maps, hγ_const, hγ_inj⟩ :=
    exists_const_curve_of_contDiffOn_lt hNM isOpen_ball ⟨0, mem_ball_self hε₁_pos⟩ hE_cd
  have ht₀_ε₀ : t₀ ∈ ball (0 : Fin M → ℝ) ε₀ := ball_subset_ball hε₁_le_ε₀ ht₀_ball
  have hgt_K : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, IsClassK ∅ (g t) := fun t ht ↦
    isClassK_empty_conj_of_beltrami_invariant hf'_K (hρ_sol t ht) (hμ_inv t ht)
  have hg_eq : ∀ τ ∈ ball (0 : ℝ) δ, g (γ τ) = g t₀ := by
    intro τ hτ
    have hγτ_ball : γ τ ∈ ball (0 : Fin M → ℝ) ε₁ := hγ_maps τ hτ
    have hγτ_ε₀ : γ τ ∈ ball (0 : Fin M → ℝ) ε₀ := ball_subset_ball hε₁_le_ε₀ hγτ_ball
    have hgt_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g (γ τ)) := fun z ↦
      (hgt_K (γ τ) hγτ_ε₀).mdifferentiableAt (by simp)
    have hgt₀_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g t₀) := fun z ↦
      (hgt_K t₀ ht₀_ε₀).mdifferentiableAt (by simp)
    have hgt_nc : ∃ a b, g (γ τ) a ≠ g (γ τ) b := by
      obtain ⟨a, b, hab⟩ := hf'_nc
      exact ⟨Φ (γ τ) a, Φ (γ τ) b, fun hEq ↦ hab ((Φ (γ τ)).injective (by simpa [g] using hEq))⟩
    have hgt₀_nc : ∃ a b, g t₀ a ≠ g t₀ b := by
      obtain ⟨a, b, hab⟩ := hf'_nc
      exact ⟨Φ t₀ a, Φ t₀ b, fun hEq ↦ hab ((Φ t₀).injective (by simpa [g] using hEq))⟩
    have hdeg_τ : TauCeti.RiemannSurface.degree (g (γ τ)) ≤ d :=
      (degree_conj_homeomorph_eq hf'_md hf'_nc (Φ (γ τ)) hgt_md).le
    have hdeg_0 : TauCeti.RiemannSurface.degree (g t₀) ≤ d :=
      (degree_conj_homeomorph_eq hf'_md hf'_nc (Φ t₀) hgt₀_md).le
    let S : Finset (OnePoint ℂ) := Finset.univ.image (fun i : Fin (2 * d + 1) ↦ (x i : OnePoint ℂ))
    have hScard : 2 * d + 1 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (fun i j h ↦ hx_inj (OnePoint.coe_injective h))]
      simp
    refine eq_of_eqOn_finset_of_degree_le hgt_md hgt_nc hdeg_τ hgt₀_md hgt₀_nc hdeg_0 hScard ?_
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    have hfin_τ : g (γ τ) (x i : OnePoint ℂ) ≠ (OnePoint.infty : OnePoint ℂ) :=
      hε_i_fin i (γ τ) (ball_subset_ball (hε₁_le i) hγτ_ball)
    have hfin_0 : g t₀ (x i : OnePoint ℂ) ≠ (OnePoint.infty : OnePoint ℂ) :=
      hε_i_fin i t₀ (ball_subset_ball (hε₁_le i) ht₀_ball)
    have hre : (OnePoint.affineChart (g (γ τ) (x i : OnePoint ℂ))).re =
        (OnePoint.affineChart (g t₀ (x i : OnePoint ℂ))).re := by
      have h := congrFun (hγ_const τ hτ) ⟨2 * i.1, by omega⟩
      have hdiv : (2 * i.1) / 2 = i.1 := by omega
      have hmod : (2 * i.1) % 2 = 0 := by omega
      simpa [E, hdiv, hmod] using h
    have him : (OnePoint.affineChart (g (γ τ) (x i : OnePoint ℂ))).im =
        (OnePoint.affineChart (g t₀ (x i : OnePoint ℂ))).im := by
      have h := congrFun (hγ_const τ hτ) ⟨2 * i.1 + 1, by omega⟩
      have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
      have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      simpa [E, hdiv, hmod] using h
    have hchart : OnePoint.affineChart (g (γ τ) (x i : OnePoint ℂ)) =
        OnePoint.affineChart (g t₀ (x i : OnePoint ℂ)) := Complex.ext hre him
    have hsrc_τ : g (γ τ) (x i : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      simpa [OnePoint.affineChart_source] using hfin_τ
    have hsrc_0 : g t₀ (x i : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      simpa [OnePoint.affineChart_source] using hfin_0
    refine ⟨?_, hfin_τ⟩
    rw [← OnePoint.affineChart.left_inv hsrc_τ, ← OnePoint.affineChart.left_inv hsrc_0, hchart]
  -- Step 10: Build commuting path `Ψ τ := (Φ (γ τ)).trans (Φ t₀).symm` and fix `sphereJuliaSet`.
  let Ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ) := fun τ ↦ (Φ (γ τ)).trans (Φ t₀).symm
  have hΨ0 : Ψ 0 = Homeomorph.refl (OnePoint ℂ) := by
    ext z; simp [Ψ, hγ0]
  have hΨ_comm : ∀ τ ∈ ball (0 : ℝ) δ, ∀ z : OnePoint ℂ, Ψ τ (f' z) = f' (Ψ τ z) := by
    intro τ hτ z
    have h1 := congrFun (hg_eq τ hτ) (Φ (γ τ) z)
    simp only [g, Function.comp_apply, Homeomorph.symm_apply_apply] at h1
    change (Φ t₀).symm (Φ (γ τ) (f' z)) = f' ((Φ t₀).symm (Φ (γ τ) z))
    rw [h1, (Φ t₀).symm_apply_apply]
  have hΨ_cont : ∀ z : OnePoint ℂ, ContinuousOn (fun τ ↦ Ψ τ z) (ball (0 : ℝ) δ) := by
    intro z
    induction z using OnePoint.rec with
    | infty =>
      have hconst : (fun τ ↦ Ψ τ OnePoint.infty) = fun _ ↦ OnePoint.infty := by
        ext τ; simp [Ψ, Φ]
      rw [hconst]; exact continuousOn_const
    | coe w =>
      have hρ_cont : ContinuousOn (fun τ ↦ ρ (γ τ) w) (ball (0 : ℝ) δ) := by
        rw [Metric.continuousOn_iff]
        intro τ₀ hτ₀ ε hε
        have hC_pos : 0 < C_lip + 1 := by linarith
        obtain ⟨η, hη_pos, hη_sub⟩ :=
          Metric.continuousOn_iff.mp hγ_cont τ₀ hτ₀ (ε / (C_lip + 1)) (by positivity)
        refine ⟨η, hη_pos, fun τ hτ hdist ↦ ?_⟩
        have hlip := hρ_lip (γ τ₀) (ball_subset_ball hε₁_le_ε₀ (hγ_maps τ₀ hτ₀))
          (γ τ) (ball_subset_ball hε₁_le_ε₀ (hγ_maps τ hτ)) w
        have hlt := hη_sub τ hτ hdist
        rw [dist_eq_norm] at hlt ⊢
        calc ‖ρ (γ τ) w - ρ (γ τ₀) w‖ ≤ C_lip * ‖γ τ - γ τ₀‖ := hlip
          _ ≤ (C_lip + 1) * ‖γ τ - γ τ₀‖ := by
            have : 0 ≤ ‖γ τ - γ τ₀‖ := norm_nonneg _
            nlinarith
          _ < (C_lip + 1) * (ε / (C_lip + 1)) := mul_lt_mul_of_pos_left hlt hC_pos
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
      have hfun : (fun τ ↦ Ψ τ (w : OnePoint ℂ)) =
          fun τ ↦ (Φ t₀).symm ((ρ (γ τ) w : ℂ) : OnePoint ℂ) := by
        ext τ; simp [Ψ, Φ]
      rw [hfun]
      exact (Φ t₀).symm.continuous.comp_continuousOn
        (OnePoint.continuous_coe.comp_continuousOn hρ_cont)
  have hΨ_fix_J : ∀ τ ∈ ball (0 : ℝ) δ, ∀ q ∈ sphereJuliaSet ∅ f', Ψ τ q = q :=
    eqOn_sphereJuliaSet_of_commute_path hf'_K hf'_nm (convex_ball (0 : ℝ) δ).isPreconnected
      (mem_ball_self hδ_pos) hΨ0 hΨ_cont hΨ_comm
  -- Step 11: Evaluate at `τ₁ := δ / 2`, get `s₁ := γ τ₁ ≠ t₀`, and match Beltrami structures.
  let τ₁ : ℝ := δ / 2
  have hτ₁_ball : τ₁ ∈ ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
    dsimp only [τ₁]; linarith
  let s₁ : Fin M → ℝ := γ τ₁
  have hs₁_ε₀ : s₁ ∈ ball (0 : Fin M → ℝ) ε₀ :=
    ball_subset_ball hε₁_le_ε₀ (hγ_maps τ₁ hτ₁_ball)
  have hs₁_ne : s₁ ≠ t₀ := fun hEq ↦ by
    have h0 : τ₁ = 0 := hγ_inj hτ₁_ball (mem_ball_self hδ_pos) (hEq.trans hγ0.symm)
    dsimp only [τ₁] at h0; linarith
  have hΨτ₁_U₀ : Ψ τ₁ '' U₀ = U₀ :=
    image_fatouComponent_eq_self_of_commute (hΨ_comm τ₁ hτ₁_ball) hU₀_fc hinf_U₀
      (by simpa [Ψ, Φ] using hinf_U₀)
  have hΦ_img_eq : Φ s₁ '' U₀ = Φ t₀ '' U₀ := by
    have h1 : (Φ t₀).symm '' (Φ s₁ '' U₀) = U₀ := by
      rw [← Set.image_comp]; exact hΨτ₁_U₀
    calc Φ s₁ '' U₀ = Φ t₀ '' ((Φ t₀).symm '' (Φ s₁ '' U₀)) := by
          ext y; simp only [Set.mem_image]
          refine ⟨fun hy ↦ ⟨(Φ t₀).symm y, ⟨y, hy, rfl⟩, (Φ t₀).apply_symm_apply y⟩, ?_⟩
          rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [(Φ t₀).apply_symm_apply]
      _ = Φ t₀ '' U₀ := by rw [h1]
  obtain ⟨u_rot, hu_rot⟩ := exists_disk_rotation_of_beltrami_match hU₀_fc.isOpen hh0 hh_bij hh_md
    (hρ_sol s₁ hs₁_ε₀) (hρ_sol t₀ ht₀_ε₀) (hψ_props s₁ hs₁_ε₀).1 (hψ_props t₀ ht₀_ε₀).1
    (hψ_props s₁ hs₁_ε₀).2.2.2.1 (hψ_props t₀ ht₀_ε₀).2.2.2.1
    (hμ_match s₁ hs₁_ε₀) (hμ_match t₀ ht₀_ε₀) hΦ_img_eq
  -- Step 12: Apply `eqOn_sphere_id_of_boundary_fixing` to `(u, φ)`.
  let φ : ℂ → ℂ := fun w ↦ (ψ t₀).symm ((u_rot : ℂ) * ψ s₁ w)
  have hφ_cd_jac := pos_det_fderiv_disk_comp u_rot (hψ_props s₁ hs₁_ε₀).1
    (hψ_props t₀ ht₀_ε₀).1 (hψ_props t₀ ht₀_ε₀).2.1
    (hψ_props s₁ hs₁_ε₀).2.2.1 (hψ_props t₀ ht₀_ε₀).2.2.1
  have hφ_norm : ∀ w : ℂ, ‖φ w‖ = ‖w‖ := fun w ↦ by
    have ht_norm := (hψ_props t₀ ht₀_ε₀).2.2.2.1
    have hs_norm := (hψ_props s₁ hs₁_ε₀).2.2.2.1
    calc ‖φ w‖ = ‖ψ t₀ (φ w)‖ := (ht_norm _).symm
      _ = ‖(u_rot : ℂ) * ψ s₁ w‖ := by simp [φ]
      _ = ‖(u_rot : ℂ)‖ * ‖ψ s₁ w‖ := norm_mul _ _
      _ = ‖w‖ := by rw [Circle.norm_coe, one_mul, hs_norm]
  have hφ_ball : ∀ w ∈ ball (0 : ℂ) 1, φ w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
    simpa [mem_ball_zero_iff, hφ_norm] using hw
  have hφ_sphere : Set.BijOn φ (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    refine ⟨fun w hw ↦ by simpa [mem_sphere_zero_iff_norm, hφ_norm] using hw,
      fun w₁ _ w₂ _ hEq ↦ (ψ s₁).injective (mul_left_cancel₀ (Circle.coe_ne_zero u_rot)
        ((ψ t₀).symm.injective hEq)),
      fun w hw ↦ ?_⟩
    let w' : ℂ := (ψ s₁).symm ((u_rot : ℂ)⁻¹ * ψ t₀ w)
    have hw'_sph : w' ∈ sphere (0 : ℂ) 1 := by
      have h1 : ‖w'‖ = ‖w‖ := by
        calc ‖w'‖ = ‖ψ s₁ w'‖ := ((hψ_props s₁ hs₁_ε₀).2.2.2.1 _).symm
          _ = ‖(u_rot : ℂ)⁻¹ * ψ t₀ w‖ := by simp [w']
          _ = ‖(u_rot : ℂ)‖⁻¹ * ‖ψ t₀ w‖ := by rw [norm_mul, norm_inv]
          _ = ‖w‖ := by rw [Circle.norm_coe, inv_one, one_mul, (hψ_props t₀ ht₀_ε₀).2.2.2.1]
      simpa [mem_sphere_zero_iff_norm, h1] using hw
    refine ⟨w', hw'_sph, ?_⟩
    simp [φ, w']
  have hfix : ∀ (ζ q : ℂ), ζ ∈ sphere (0 : ℂ) 1 →
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 q) →
      Tendsto (fun r : ℝ ↦ u (φ ((r : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 q) := by
    intro ζ q hζ_sph hlim
    have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ_sph
    have hrad_ball : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ((r : ℂ) * ζ) ∈ ball (0 : ℂ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ_norm,
        mul_one]
      exact hr1
    -- `h (r * ζ) → ι.symm q` as `r → 1⁻`.
    have hh_lim : Tendsto (fun r : ℝ ↦ h ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ))
        (𝓝 (ι.symm (q : OnePoint ℂ))) := by
      have h1 : Tendsto (fun r : ℝ ↦ ι.symm ((u ((r : ℂ) * ζ) : ℂ) : OnePoint ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 (ι.symm (q : OnePoint ℂ))) :=
        (ι.symm.continuous.comp OnePoint.continuous_coe).continuousAt.tendsto.comp hlim
      refine h1.congr' ?_
      filter_upwards [hrad_ball] with r hr
      exact (hh_eq _ hr).symm
    -- `ι.symm q ∈ closure U₀ \ U₀ ⊆ sphereJuliaSet ∅ f'`.
    have hq_cl : ι.symm (q : OnePoint ℂ) ∈ closure U₀ := by
      refine mem_closure_of_tendsto hh_lim ?_
      filter_upwards [hrad_ball] with r hr
      exact hh_bij.mapsTo hr
    have hq_not_U₀ : ι.symm (q : OnePoint ℂ) ∉ U₀ := by
      intro hmem
      let h_inv : OnePoint ℂ → ℂ := Function.invFunOn h (ball (0 : ℂ) 1)
      have hh_inv_cont : ContinuousAt h_inv (ι.symm (q : OnePoint ℂ)) := by
        have hh_inv_md := mdifferentiableOn_invFunOn_ball hh_bij hh_md
        exact hh_inv_md.continuousOn.continuousAt (hU₀_fc.isOpen.mem_nhds hmem)
      have hlim1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] (1 : ℝ))
          (𝓝 (h_inv (ι.symm (q : OnePoint ℂ)))) := by
        refine (hh_inv_cont.tendsto.comp hh_lim).congr' ?_
        filter_upwards [hrad_ball] with r hr
        exact hh_bij.injOn.leftInvOn_invFunOn hr
      have hlim2 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝 ζ) := by
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℂ) * ζ)) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hζ_eq : ζ = h_inv (ι.symm (q : OnePoint ℂ)) := tendsto_nhds_unique hlim2 hlim1
      have hlt1 : ‖ζ‖ < 1 := by
        rw [hζ_eq]; exact mem_ball_zero_iff.mp (hh_bij.surjOn.mapsTo_invFunOn hmem)
      linarith
    have hq_J : ι.symm (q : OnePoint ℂ) ∈ sphereJuliaSet ∅ f' := by
      intro hq_F
      have hU₀_cc : U₀ = connectedComponentIn (sphereFatouSet ∅ f') OnePoint.infty :=
        eq_connectedComponentIn_of_mem hU₀_fc hinf_U₀
      have hsub : U₀ ∪ {ι.symm (q : OnePoint ℂ)} ⊆ sphereFatouSet ∅ f' :=
        Set.union_subset hU₀_fc.subset_sphereFatouSet (Set.singleton_subset_iff.mpr hq_F)
      have hconn : IsPreconnected (U₀ ∪ {ι.symm (q : OnePoint ℂ)}) :=
        hU₀_fc.isConnected.isPreconnected.subset_closure Set.subset_union_left
          (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hq_cl))
      have hin : ι.symm (q : OnePoint ℂ) ∈ U₀ := by
        rw [hU₀_cc]
        exact hconn.subset_connectedComponentIn (Or.inl hinf_U₀) hsub (Or.inr rfl)
      exact hq_not_U₀ hin
    have hΨ_q : Ψ τ₁ (ι.symm (q : OnePoint ℂ)) = ι.symm (q : OnePoint ℂ) :=
      hΨ_fix_J τ₁ hτ₁_ball _ hq_J
    have hcoe_lim : Tendsto (fun r : ℝ ↦ (u (φ ((r : ℂ) * ζ)) : OnePoint ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 (q : OnePoint ℂ)) := by
      have h1 : Tendsto (fun r : ℝ ↦ ι (Ψ τ₁ (h ((r : ℂ) * ζ))))
          (𝓝[<] (1 : ℝ)) (𝓝 (ι (Ψ τ₁ (ι.symm (q : OnePoint ℂ))))) :=
        (ι.continuous.comp (Ψ τ₁).continuous).continuousAt.tendsto.comp hh_lim
      rw [hΨ_q, ι.apply_symm_apply] at h1
      refine h1.congr' ?_
      filter_upwards [hrad_ball] with r hr
      have hrot' : h (φ ((r : ℂ) * ζ)) = Ψ τ₁ (h ((r : ℂ) * ζ)) := hu_rot ((r : ℂ) * ζ) hr
      have hφr : φ ((r : ℂ) * ζ) ∈ ball (0 : ℂ) 1 := hφ_ball _ hr
      rw [← hrot', hh_eq _ hφr, ι.apply_symm_apply]
    exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr hcoe_lim
  have hφ_id : ∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ = ζ :=
    eqOn_sphere_id_of_boundary_fixing hu_bdd hu_inj
      (fun z _ ↦ hφ_cd_jac.1.contDiffAt) (fun z _ ↦ hφ_cd_jac.2 z) hφ_ball hφ_sphere hfix
  -- Step 13: Contradict Möbius boundary rigidity of `ψ` (`s₁ = t₀` vs `s₁ ≠ t₀`).
  have hs₁_eq : s₁ = t₀ := by
    refine hψ_rigid s₁ hs₁_ε₀ t₀ ht₀_ε₀ u_rot 0 fun ζ hζ ↦ ?_
    have h1 := congrArg (ψ t₀) (hφ_id ζ hζ)
    simp only [φ, (ψ t₀).apply_symm_apply] at h1
    simpa using h1
  exact hs₁_ne hs₁_eq

end PaperLib.Dynamics
