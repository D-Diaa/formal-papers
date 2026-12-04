module

public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Correspondence
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
public import TauCeti.Geometry.Symplectic.Liouville.Radial
public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Symplectic.StandardCompatible

import PaperLib.Geometry.Symplectic.PresymplecticSubmanifold
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic

/-!
# Coisotropic Reduction and the Lagrangian Reduction Correspondence

Global symplectic reduction for coisotropic immersions and embeddings, isotropic/Lagrangian/exact
Lagrangian submanifold characterizations, and explicit $\mathbb{R}^4 \to \mathbb{R}^2$ coisotropic
hyperplane reduction witnesses under standard Lean axioms.

Given a smooth submersion $p \colon C \to M_{\mathrm{red}}$ from a boundaryless manifold $C$ with
kernel equal to $\ker(\iota^* \sigma)$, closedness and preconnectedness of the fibers force
$\iota^* \sigma$ to be basic, yielding the unique symplectic descent $\sigma_{\mathrm{red}}$ on
$M_{\mathrm{red}}$ with $p^* \sigma_{\mathrm{red}} = \iota^* \sigma$, the dimension law
$\dim M + \dim M_{\mathrm{red}} = 2 \dim C$, and the Lagrangian reduction correspondence
$(\iota, p) \colon C \to M \times M_{\mathrm{red}}$.

## Main declarations

- `Symplectic.isIsotropicEmbedding_iff_mpullback_eq_zero`,
  `Symplectic.isLagrangianEmbedding_iff_mpullback_eq_zero_and_finrank`: pullback and dimension
  characterizations of smooth isotropic and Lagrangian embeddings.
- `Symplectic.IsExactLagrangianEmbedding`, `Symplectic.isExactLagrangianEmbedding_iff`,
  `Symplectic.isExactLagrangianEmbedding_iff_of_finrank`: smooth exact Lagrangian embeddings with a
  chosen primitive $h \in C^\infty(N)$ satisfying $f^* \theta = dh$.
- `Symplectic.coisotropicCorrespondence`: the correspondence map $c \mapsto (\iota(c), p(c))$.
- `Symplectic.isBasic_of_isClosed_of_isPreconnected_fiber`: closed vertical-annihilating
  two-forms on the boundaryless source of a smooth submersion with preconnected fibers are basic.
- `TauCeti.SmoothTwoForm.IsSymplectic.existsUnique_coisotropic_reduction`,
  `TauCeti.SmoothTwoForm.IsSymplectic.existsUnique_coisotropic_reduction_of_isPreconnected_fiber`:
  unique symplectic reduction $\sigma_{\mathrm{red}}$ and $\dim M + \dim M_{\mathrm{red}} =
  2 \dim C$.
- `TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianMap_coisotropicCorrespondence`,
  `TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianImmersion_coisotropicCorrespondence`,
  `TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianEmbedding_coisotropicCorrespondence`:
  $(\iota, p)$ is a Lagrangian immersion / embedding for $(-\sigma) \oplus \sigma_{\mathrm{red}}$
  and $\sigma \ominus \sigma_{\mathrm{red}}$.
- `Symplectic.realAxisR2`, `Symplectic.isExactLagrangianEmbedding_realAxisR2`,
  `Symplectic.coisotropicHyperplaneR4`, `Symplectic.isCoisotropicEmbedding_coisotropicHyperplaneR4`,
  `Symplectic.not_isLagrangianEmbedding_coisotropicHyperplaneR4`,
  `Symplectic.coisotropicReduction_coisotropicHyperplaneR4`: concrete exact-Lagrangian and
  non-Lagrangian coisotropic hyperplane reduction witnesses in $\mathbb{R}^4 \to \mathbb{R}^2$.
-/

@[expose] public section

noncomputable section

open Bundle Function Manifold Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

/-! ### 1. Isotropic, Lagrangian, and exact Lagrangian submanifold characterizations -/

namespace Symplectic

section SubmanifoldCharacterizations

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I_mod : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I_mod ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth embedding $f \colon N \hookrightarrow M$ into a manifold equipped with a fiberwise
nondegenerate two-form $\sigma$ is isotropic if and only if $f^* \sigma = 0$. -/
theorem isIsotropicEmbedding_iff_mpullback_eq_zero
    [IsManifold J ∞ N] {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate) {f : N → M}
    (hf : IsSmoothEmbedding J I_mod ∞ f) :
    hσ.IsIsotropicEmbedding J f ↔ SmoothForm.mpullback f hf.contMDiff σ = 0 :=
  (hσ.isIsotropicEmbedding_iff_of_isSmoothEmbedding hf).trans
    (hσ.isIsotropicMap_iff_mpullback_eq_zero hf.contMDiff)

/-- A smooth embedding $f \colon N \hookrightarrow M$ of a nonempty manifold into a
finite-dimensional manifold with fiberwise nondegenerate two-form $\sigma$ is Lagrangian if and
only if $f^* \sigma = 0$ and $2 \dim N = \dim M$. -/
theorem isLagrangianEmbedding_iff_mpullback_eq_zero_and_finrank
    [IsManifold J ∞ N] [FiniteDimensional ℝ E] [Nonempty N]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate) {f : N → M}
    (hf : IsSmoothEmbedding J I_mod ∞ f) :
    hσ.IsLagrangianEmbedding J f ↔
      SmoothForm.mpullback f hf.contMDiff σ = 0 ∧ 2 * finrank ℝ F = finrank ℝ E := by
  refine ⟨fun hL ↦ ⟨(isIsotropicEmbedding_iff_mpullback_eq_zero hσ hf).mp hL.isIsotropicEmbedding,
    hL.isLagrangianMap.two_mul_finrank
      (hL.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary N))⟩, fun ⟨h0, hdim⟩ ↦ ?_⟩
  exact ((isIsotropicEmbedding_iff_mpullback_eq_zero hσ hf).mpr h0).isLagrangianEmbedding_of_finrank
    hdim

/-- A map $f \colon N \to M$ is an **exact Lagrangian embedding** for a fiberwise nondegenerate
two-form $\sigma$ and ambient one-form $\theta$, with smooth primitive $h \colon N \to \mathbb{R}$,
when $f$ is a smooth Lagrangian embedding and pulls $\theta$ back to $dh$. -/
structure IsExactLagrangianEmbedding
    (J : ModelWithCorners ℝ F H') {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate)
    (θ : SmoothForm I_mod M ℝ 1) (f : N → M) (h : N → ℝ) : Prop where
  /-- The parametrization is a smooth Lagrangian embedding. -/
  isLagrangianEmbedding : hσ.IsLagrangianEmbedding J f
  /-- The primitive function on the submanifold is smooth. -/
  contMDiff_primitive : ContMDiff J 𝓘(ℝ) ∞ h
  /-- Pulling back the ambient one-form yields the exterior derivative of the primitive. -/
  mpullback_eq : mpullback J I_mod f θ.1 = mextDeriv (RoughForm.ofFunction J h)

/-- Characterization of `Symplectic.IsExactLagrangianEmbedding` in terms of its three defining
conditions. -/
@[simp, grind =]
theorem isExactLagrangianEmbedding_iff
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ} :
    IsExactLagrangianEmbedding J hσ θ f h ↔
      hσ.IsLagrangianEmbedding J f ∧ ContMDiff J 𝓘(ℝ) ∞ h ∧
        mpullback J I_mod f θ.1 = mextDeriv (RoughForm.ofFunction J h) :=
  ⟨fun hL ↦ ⟨hL.1, hL.2, hL.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every exact Lagrangian embedding is in particular an exact Lagrangian map. -/
theorem IsExactLagrangianEmbedding.isExactLagrangianMap
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ}
    (hL : IsExactLagrangianEmbedding J hσ θ f h) :
    hσ.IsExactLagrangianMap J θ f h :=
  ⟨hL.isLagrangianEmbedding.isLagrangianMap, hL.contMDiff_primitive, hL.mpullback_eq⟩

/-- For a smooth embedding, being an exact Lagrangian embedding is equivalent to being an exact
Lagrangian map. -/
theorem isExactLagrangianEmbedding_iff_of_isSmoothEmbedding
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ}
    (hf : IsSmoothEmbedding J I_mod ∞ f) :
    IsExactLagrangianEmbedding J hσ θ f h ↔ hσ.IsExactLagrangianMap J θ f h := by
  rw [isExactLagrangianEmbedding_iff, hσ.isExactLagrangianMap_iff,
    hσ.isLagrangianEmbedding_iff_of_isSmoothEmbedding hf]

/-- **Exact Lagrangian embeddings from half-dimensional manifolds.** When $\sigma = -d\theta$, a
smooth embedding $f \colon N \hookrightarrow M$ with $2 \dim N = \dim M$ is an exact Lagrangian
embedding with primitive $h$ if and only if $h$ is smooth and $f^* \theta = dh$. -/
theorem isExactLagrangianEmbedding_iff_of_finrank
    [IsManifold J ∞ N] [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ}
    (hθ : σ = -mextDerivₗ I_mod 1 θ) (hf : IsSmoothEmbedding J I_mod ∞ f)
    (hdim : 2 * finrank ℝ F = finrank ℝ E) :
    IsExactLagrangianEmbedding J hσ θ f h ↔
      ContMDiff J 𝓘(ℝ) ∞ h ∧ mpullback J I_mod f θ.1 = mextDeriv (RoughForm.ofFunction J h) :=
  (isExactLagrangianEmbedding_iff_of_isSmoothEmbedding hf).trans
    (hσ.isExactLagrangianMap_iff_of_finrank hθ hf.contMDiff
      (hf.isImmersion.mfderiv_injective (by simp)) hdim)

end SubmanifoldCharacterizations

/-- The **coisotropic reduction correspondence map**
$(\iota, p) \colon C \to M \times M_{\mathrm{red}}$ associated to a map $\iota \colon C \to M$ and a
quotient projection $p \colon C \to M_{\mathrm{red}}$. -/
def coisotropicCorrespondence {C M M_red : Type*} (ι : C → M) (p : C → M_red) (c : C) :
    M × M_red :=
  (ι c, p c)

/-- Definitional formula for `Symplectic.coisotropicCorrespondence`. -/
theorem coisotropicCorrespondence_def {C M M_red : Type*} (ι : C → M) (p : C → M_red) :
    coisotropicCorrespondence ι p = fun c ↦ (ι c, p c) := rfl

/-- Pointwise evaluation of `Symplectic.coisotropicCorrespondence`. -/
@[simp, grind =]
theorem coisotropicCorrespondence_apply {C M M_red : Type*} (ι : C → M) (p : C → M_red) (c : C) :
    coisotropicCorrespondence ι p c = (ι c, p c) := rfl

/-! ### 2. Coisotropic reduction and the Lagrangian reduction correspondence -/

section BasicOfPreconnectedFiber

/-- On an open subset $s \subseteq E_1 \times E_2$, a $C^1$ closed two-form $\eta$ annihilating
all vertical vectors $(0, \xi)$ takes the same value at $(u, v_0)$ and $(u, v_1)$ along any segment
in $s$ on pairs of vectors with identical horizontal components. -/
private theorem closedTwoForm_eq_across_convex_fiber
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {η : E₁ × E₂ → (E₁ × E₂) [⋀^Fin 2]→L[ℝ] ℝ} {s : Set (E₁ × E₂)}
    (hs : IsOpen s) (hη : ContDiffOn ℝ 1 η s) (hdη : ∀ z ∈ s, extDeriv η z = 0)
    (hvert : ∀ z ∈ s, ∀ (ξ : E₂) (w : E₁ × E₂), η z ![(0, ξ), w] = 0)
    {u : E₁} {v₀ v₁ : E₂}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (u, (1 - t) • v₀ + t • v₁) ∈ s)
    {a₀ b₀ : E₁ × E₂} {a₁ b₁ : E₁ × E₂} (ha : a₀.1 = a₁.1) (hb : b₀.1 = b₁.1) :
    η (u, v₀) ![a₀, b₀] = η (u, v₁) ![a₁, b₁] := by
  have hstrip : ∀ z ∈ s, ∀ p q : E₁ × E₂, η z ![p, q] = η z ![(p.1, 0), (q.1, 0)] := by
    intro z hz p q
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    have hq : q = (q.1, 0) + (0, q.2) := by ext <;> simp
    have hvr : ∀ (ξ : E₂) (w : E₁ × E₂), η z ![w, (0, ξ)] = 0 := fun ξ w ↦ by
      have hswap := (η z).map_swap ![(0, ξ), w] (by decide : (0 : Fin 2) ≠ 1)
      have hswap_eq : ![(0, ξ), w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, (0, ξ)] := by
        funext i; fin_cases i <;> rfl
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hswap
      rw [hswap_eq, hvert z hz ξ w, neg_zero] at hswap
      exact hswap
    calc η z ![p, q]
        = η z ![(p.1, 0) + (0, p.2), q] := by rw [← hp]
      _ = η z ![(p.1, 0), q] + η z ![(0, p.2), q] := by
        have hadd := (η z).toAlternatingMap.toMultilinearMap.map_update_add ![p, q] 0 (p.1, 0)
          (0, p.2)
        have hu : ∀ r, Function.update ![p, q] 0 r = ![r, q] := fun _ ↦ by
          funext i; fin_cases i <;> rfl
        rw [hu, hu, hu] at hadd; exact hadd
      _ = η z ![(p.1, 0), (q.1, 0) + (0, q.2)] := by rw [hvert z hz, add_zero, ← hq]
      _ = η z ![(p.1, 0), (q.1, 0)] + η z ![(p.1, 0), (0, q.2)] := by
        have hadd := (η z).toAlternatingMap.toMultilinearMap.map_update_add ![(p.1, 0), q] 1
          (q.1, 0) (0, q.2)
        have hu : ∀ r, Function.update ![(p.1, 0), q] 1 r = ![(p.1, 0), r] := fun _ ↦ by
          funext i; fin_cases i <;> rfl
        rw [hu, hu, hu] at hadd; exact hadd
      _ = η z ![(p.1, 0), (q.1, 0)] := by rw [hvr, add_zero]
  have hseg0 : (u, v₀) ∈ s := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hseg1 : (u, v₁) ∈ s := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  rw [hstrip (u, v₀) hseg0, hstrip (u, v₁) hseg1, ← ha, ← hb]
  set p : E₁ × E₂ := (a₀.1, 0)
  set q : E₁ × E₂ := (b₀.1, 0)
  set δ : E₁ × E₂ := (0, v₁ - v₀)
  have hfderiv_vert : ∀ z ∈ s, (fderiv ℝ η z δ) ![p, q] = 0 := by
    intro z hz
    have hd : DifferentiableAt ℝ η z :=
      (hη.contDiffAt (hs.mem_nhds hz)).differentiableAt one_ne_zero
    have h3 : extDeriv η z ![δ, p, q] =
        (fderiv ℝ η z δ) ![p, q] - (fderiv ℝ η z p) ![δ, q] + (fderiv ℝ η z q) ![δ, p] := by
      have hr0 : Fin.removeNth (0 : Fin 3) ![δ, p, q] = ![p, q] := by funext i; fin_cases i <;> rfl
      have hr1 : Fin.removeNth (1 : Fin 3) ![δ, p, q] = ![δ, q] := by funext i; fin_cases i <;> rfl
      have hr2 : Fin.removeNth (2 : Fin 3) ![δ, p, q] = ![δ, p] := by funext i; fin_cases i <;> rfl
      rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, Fin.val_two,
        even_two.neg_one_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        hr0, hr1, hr2]
      abel
    have hz1 : (fderiv ℝ η z p) ![δ, q] = 0 := by
      let ev1 : ((E₁ × E₂) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousAlternatingMap.apply ℝ (E₁ × E₂) ℝ ![δ, q]
      have hfd1 : fderiv ℝ (ev1 ∘ η) z p = (fderiv ℝ η z p) ![δ, q] := by
        simpa [ev1] using DFunLike.congr_fun (ev1.hasFDerivAt.comp z hd.hasFDerivAt).fderiv p
      have hev : (ev1 ∘ η) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hs.mem_nhds hz] with y hy
        exact hvert y hy (v₁ - v₀) q
      rw [← hfd1, hev.fderiv_eq, fderiv_zero]; simp
    have hz2 : (fderiv ℝ η z q) ![δ, p] = 0 := by
      let ev2 : ((E₁ × E₂) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousAlternatingMap.apply ℝ (E₁ × E₂) ℝ ![δ, p]
      have hfd2 : fderiv ℝ (ev2 ∘ η) z q = (fderiv ℝ η z q) ![δ, p] := by
        simpa [ev2] using DFunLike.congr_fun (ev2.hasFDerivAt.comp z hd.hasFDerivAt).fderiv q
      have hev : (ev2 ∘ η) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hs.mem_nhds hz] with y hy
        exact hvert y hy (v₁ - v₀) p
      rw [← hfd2, hev.fderiv_eq, fderiv_zero]; simp
    have h0 : extDeriv η z ![δ, p, q] = 0 := by rw [hdη z hz]; rfl
    linarith
  let γ : ℝ → E₁ × E₂ := fun t ↦ (u, (1 - t) • v₀ + t • v₁)
  have hγ_eq : γ = fun t ↦ (u, v₀) + t • δ := funext fun t ↦ by
    ext <;> simp [γ, δ, sub_smul, smul_sub]
    abel
  have hcont : ContinuousOn (fun t ↦ η (γ t) ![p, q]) (Set.Icc 0 1) := by
    have hγc : Continuous γ := by fun_prop
    exact (ContinuousAlternatingMap.apply ℝ (E₁ × E₂) ℝ ![p, q]).continuous.comp_continuousOn
      (hη.continuousOn.comp hγc.continuousOn hseg)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun r ↦ η (γ r) ![p, q]) 0 t := by
    intro t ht
    have hzt : γ t ∈ s := hseg t ⟨ht.1.le, ht.2.le⟩
    have hd : DifferentiableAt ℝ η (γ t) :=
      (hη.contDiffAt (hs.mem_nhds hzt)).differentiableAt one_ne_zero
    have hγd : HasDerivAt γ δ t := by
      rw [hγ_eq]
      exact (((hasDerivAt_id t).smul_const δ).const_add (u, v₀)).congr_deriv (one_smul ℝ δ)
    let evL : ((E₁ × E₂) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (E₁ × E₂) ℝ ![p, q]
    have hcomp : HasDerivAt (evL ∘ η ∘ γ) (evL (fderiv ℝ η (γ t) δ)) t :=
      evL.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hγd)
    change HasDerivAt (fun r ↦ η (γ r) ![p, q]) (evL (fderiv ℝ η (γ t) δ)) t at hcomp
    rwa [show evL (fderiv ℝ η (γ t) δ) = 0 from hfderiv_vert (γ t) hzt] at hcomp
  have hconst_oo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      η (γ t) ![p, q] = η (γ (1 / 2)) ![p, q] := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hderiv r hr).deriv) ht ⟨by norm_num, by norm_num⟩
  have h0_eq : η (γ 0) ![p, q] = η (γ (1 / 2)) ![p, q] := by
    have h0w : ContinuousWithinAt (fun r ↦ η (γ r) ![p, q]) (Set.Ioo (0 : ℝ) 1) 0 :=
      (hcont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h0w
    refine tendsto_nhds_unique h0w ?_
    exact (tendsto_const_nhds (x := η (γ (1 / 2)) ![p, q])).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦ (hconst_oo r hr).symm)
  have h1_eq : η (γ 1) ![p, q] = η (γ (1 / 2)) ![p, q] := by
    have h1w : ContinuousWithinAt (fun r ↦ η (γ r) ![p, q]) (Set.Ioo (0 : ℝ) 1) 1 :=
      (hcont 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h1w
    refine tendsto_nhds_unique h1w ?_
    exact (tendsto_const_nhds (x := η (γ (1 / 2)) ![p, q])).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ (hconst_oo r hr).symm)
  have hγ0 : γ 0 = (u, v₀) := by simp [γ]
  have hγ1 : γ 1 = (u, v₁) := by simp [γ]
  rw [← hγ0, ← hγ1]
  exact h0_eq.trans h1_eq.symm

private theorem mfderiv_apply_tangentSpaceCast
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I_mod : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I_mod q₂) :
    mfderiv I_mod 𝓘(ℝ, F) f q₁ (tangentSpaceCast I_mod q₂ q₁ u) = mfderiv I_mod 𝓘(ℝ, F) f q₂ u := by
  cases hq; rfl

private theorem tangentSpaceCast_self_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I_mod : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (q : M) (u : TangentSpace I_mod q) :
    tangentSpaceCast I_mod q q u = u := rfl

private theorem tangentSpaceCast_comp_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I_mod : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {q₁ q₂ q₃ : M} (h₁₂ : q₁ = q₂) (h₂₃ : q₂ = q₃) (u : TangentSpace I_mod q₃) :
    tangentSpaceCast I_mod q₁ q₂ (tangentSpaceCast I_mod q₃ q₁ u) =
      tangentSpaceCast I_mod q₃ q₂ u := by
  cases h₁₂; cases h₂₃; rfl

private theorem tangentSpaceCast_symm_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I_mod : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {q₁ q₂ : M} (h : q₁ = q₂) (u : TangentSpace I_mod q₁) :
    tangentSpaceCast I_mod q₂ q₁ (tangentSpaceCast I_mod q₁ q₂ u) = u := by
  cases h; rfl

/-- **Preconnected fibers force basicness of closed vertical-annihilating two-forms.**
Let $p \colon C \to M_{\mathrm{red}}$ be a smooth submersion from a boundaryless smooth manifold
$C$ whose fibers $p^{-1}(y)$ are preconnected, and let $\alpha \in \Omega^2(C)$ be a closed smooth
two-form such that $\ker(dp_c) \subseteq \ker(\alpha_c)$ for all $c \in C$. Then $\alpha$ is basic
for $p$. -/
theorem isBasic_of_isClosed_of_isPreconnected_fiber
    {EC HC C E_red H_red M_red : Type*}
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [IC.Boundaryless]
    [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [NormedAddCommGroup E_red] [NormedSpace ℝ E_red] [TopologicalSpace H_red]
    {I_red : ModelWithCorners ℝ E_red H_red}
    [TopologicalSpace M_red] [ChartedSpace H_red M_red]
    {p : C → M_red} (hp : IsSubmersion IC I_red ∞ p)
    (hconn : ∀ y : M_red, IsPreconnected (p ⁻¹' {y}))
    {α : SmoothTwoForm IC C} (hα : α.IsClosed)
    (hker : ∀ c : C, (mfderiv IC I_red p c).ker ≤ LinearMap.ker (α.bilinFormAt c)) :
    RoughForm.IsBasic I_red p α.1 := by
  let R : C → C → Prop := fun x y ↦ p x = p y ∧
    ∀ (v : Fin 2 → TangentSpace IC x) (w : Fin 2 → TangentSpace IC y),
      (∀ i, mfderiv IC I_red p x (v i) =
        tangentSpaceCast I_red (p y) (p x) (mfderiv IC I_red p y (w i))) →
      α.1 x v = α.1 y w
  have hR_refl : ∀ x : C, R x x := fun x ↦ ⟨rfl, fun v w hvw ↦ by
    have hd0 : v 0 - w 0 ∈ LinearMap.ker (α.bilinFormAt x) :=
      hker x (by
        change (mfderiv IC I_red p x) (v 0 - w 0) = 0
        rw [map_sub, hvw 0, tangentSpaceCast_self_eq I_red (p x), sub_self])
    have hd1 : v 1 - w 1 ∈ LinearMap.ker (α.bilinFormAt x) :=
      hker x (by
        change (mfderiv IC I_red p x) (v 1 - w 1) = 0
        rw [map_sub, hvw 1, tangentSpaceCast_self_eq I_red (p x), sub_self])
    have hv_eq : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have hw_eq : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
    rw [hv_eq, hw_eq]
    have h1 : α.1 x ![v 0 - w 0, v 1] = 0 := by
      simpa [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using
        LinearMap.congr_fun hd0 (v 1)
    have h2 : α.1 x ![w 0, v 1 - w 1] = 0 := by
      have hswap := (α.1 x).map_swap ![v 1 - w 1, w 0] (by decide : (0 : Fin 2) ≠ 1)
      have hswap_eq : ![v 1 - w 1, w 0] ∘ Equiv.swap (0 : Fin 2) 1 = ![w 0, v 1 - w 1] := by
        funext i; fin_cases i <;> rfl
      have h0 : α.1 x ![v 1 - w 1, w 0] = 0 := by
        simpa [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using
          LinearMap.congr_fun hd1 (w 0)
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hswap
      rw [hswap_eq, h0, neg_zero] at hswap
      exact hswap
    have hadd0 := (α.1 x).toAlternatingMap.toMultilinearMap.map_update_add ![v 0, v 1] 0
      (v 0 - w 0) (w 0)
    have hadd1 := (α.1 x).toAlternatingMap.toMultilinearMap.map_update_add ![w 0, v 1] 1
      (v 1 - w 1) (w 1)
    have ha : ∀ r, Function.update ![v 0, v 1] 0 r = ![r, v 1] := fun _ ↦ by
      funext i; fin_cases i <;> rfl
    have hb : ∀ r, Function.update ![w 0, v 1] 1 r = ![w 0, r] := fun _ ↦ by
      funext i; fin_cases i <;> rfl
    rw [ha, ha, ha, sub_add_cancel] at hadd0
    rw [hb, hb, hb, sub_add_cancel] at hadd1
    change α.1 x ![v 0, v 1] = α.1 x ![v 0 - w 0, v 1] + α.1 x ![w 0, v 1] at hadd0
    change α.1 x ![w 0, v 1] = α.1 x ![w 0, v 1 - w 1] + α.1 x ![w 0, w 1] at hadd1
    change α.1 x ![v 0, v 1] = α.1 x ![w 0, w 1]
    rw [hadd0, h1, zero_add, hadd1, h2, zero_add]⟩
  have hR_symm : ∀ {x y : C}, R x y → R y x := fun {x y} ⟨hxy, h⟩ ↦
    ⟨hxy.symm, fun v w hvw ↦ (h w v fun i ↦ by
      rw [hvw i, tangentSpaceCast_symm_eq I_red hxy]).symm⟩
  have hR_trans : ∀ {x y z : C}, R x y → R y z → R x z := fun {x y z} ⟨hxy, h1⟩ ⟨hyz, h2⟩ ↦
    ⟨hxy.trans hyz, fun v u hvu ↦ by
      choose w hw using fun i : Fin 2 ↦
        hp.surjective_mfderiv (by simp) y
          (tangentSpaceCast I_red (p x) (p y) (mfderiv IC I_red p x (v i)))
      have h1' : α.1 x v = α.1 y w := h1 v w fun i ↦ by
        rw [hw i, tangentSpaceCast_symm_eq I_red hxy]
      have h2' : α.1 y w = α.1 z u := h2 w u fun i ↦ by
        rw [hw i, hvu i, tangentSpaceCast_comp_eq I_red hxy hyz]
      exact h1'.trans h2'⟩
  have hR_local : ∀ c₀ : C, ∃ U : Set C, IsOpen U ∧ c₀ ∈ U ∧
      ∀ c ∈ U, p c = p c₀ → R c₀ c := by
    intro c₀
    let hsub := (hp.isSubmersionAt c₀).isSubmersionAtOfComplement_complement
    let F := (hp.isSubmersionAt c₀).complement
    let φ := hsub.domChart
    let ψ := hsub.codChart
    let L := hsub.equiv
    let Φ := φ.extend IC
    let s : Set (E_red × F) := L.symm ⁻¹' Φ.target
    have hs_open : IsOpen s := φ.isOpen_extend_target.preimage L.symm.continuous
    have hc₀_dom : c₀ ∈ φ.source := hsub.mem_domChart_source
    have hc₀_src : c₀ ∈ Φ.source := by rwa [φ.extend_source]
    let z₀ := L (Φ c₀)
    have hz₀_mem : z₀ ∈ s := by
      simp only [s, z₀, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
      exact Φ.map_source hc₀_src
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs_open z₀ hz₀_mem
    let g : E_red × F → C := fun z ↦ Φ.symm (L.symm z)
    have hg_smooth : ContMDiffOn 𝓘(ℝ, E_red × F) IC ∞ g s :=
      (contMDiffOn_extend_symm hsub.domChart_mem_maximalAtlas).comp
        L.symm.contDiff.contMDiff.contMDiffOn fun z hz ↦ by
          rw [← OpenPartialHomeomorph.extend_target']
          exact hz
    have hg_src : ∀ z ∈ s, g z ∈ φ.source := fun z hz ↦ by
      have hmem : g z ∈ Φ.source := Φ.map_target hz
      rw [OpenPartialHomeomorph.extend_source] at hmem
      exact hmem
    have hgΦ : ∀ c ∈ φ.source, g (L (Φ c)) = c := fun c hc ↦ by
      have hc' : c ∈ Φ.source := by rwa [φ.extend_source]
      simp only [g, ContinuousLinearEquiv.symm_apply_apply, Φ.left_inv hc']
    let η : E_red × F → (E_red × F) [⋀^Fin 2]→L[ℝ] ℝ :=
      fun z ↦ mpullback 𝓘(ℝ, E_red × F) IC g α.1 z
    have hη_smooth : ContDiffOn ℝ 1 η s := by
      intro z hz
      have hgz : ContMDiffAt 𝓘(ℝ, E_red × F) IC ∞ g z :=
        hg_smooth.contMDiffAt (hs_open.mem_nhds hz)
      have hα_at : ContMDiffAt IC (IC.prod 𝓘(ℝ, EC [⋀^Fin 2]→L[ℝ] ℝ)) (1 : ℕ∞ω)
          (fun y ↦ TotalSpace.mk' (EC [⋀^Fin 2]→L[ℝ] ℝ) y (α.1 y)) (g z) :=
        (α.contMDiff (g z)).of_le (by simp)
      have hform := hα_at.mpullback_form hgz (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)
      exact RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
        (φ := mpullback 𝓘(ℝ, E_red × F) IC g α.1) (s := s) (x := z) hform.contMDiffWithinAt
    have hdη : ∀ z ∈ s, extDeriv η z = 0 := by
      intro z hz
      have hgz : ContMDiffAt 𝓘(ℝ, E_red × F) IC 2 g z :=
        (hg_smooth.contMDiffAt (hs_open.mem_nhds hz)).of_le (by simp)
      have hnat := mpullback_mextDeriv_at hgz ((α.contMDiff (g z)).of_le (by simp))
      rw [(SmoothForm.isClosed_def α).mp hα, TauCeti.mpullback_zero, Pi.zero_apply,
        mextDeriv_eq_extDeriv] at hnat
      exact hnat.symm
    have hdΦ_dg : ∀ z ∈ s, ∀ u : E_red × F, L (mfderiv IC 𝓘(ℝ, EC) Φ (g z)
        (mfderiv 𝓘(ℝ, E_red × F) IC g z u)) = u := by
      intro z hz u
      let u' : TangentSpace 𝓘(ℝ, E_red × F) z := (NormedSpace.fromTangentSpace z).symm u
      have hgz_diff : MDifferentiableAt 𝓘(ℝ, E_red × F) IC g z :=
        (hg_smooth.contMDiffAt (hs_open.mem_nhds hz)).mdifferentiableAt (by simp)
      have hΦ_diff : MDifferentiableAt IC 𝓘(ℝ, EC) Φ (g z) :=
        (φ.contMDiffAt_extend hsub.domChart_mem_maximalAtlas (hg_src z hz)).mdifferentiableAt
          (by simp)
      have hcomp := DFunLike.congr_fun (mfderiv_comp z hΦ_diff hgz_diff) u'
      have hev : Φ ∘ g =ᶠ[𝓝 z] L.symm := by
        filter_upwards [hs_open.mem_nhds hz] with z' hz'
        exact Φ.right_inv hz'
      rw [mfderiv_eq_fderiv, hev.fderiv_eq, L.symm.fderiv] at hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hcomp
      rw [show NormedSpace.fromTangentSpace z u' = u from rfl,
        NormedSpace.fromTangentSpace_symm_apply] at hcomp
      change L.symm u = mfderiv IC 𝓘(ℝ, EC) Φ (g z) (mfderiv 𝓘(ℝ, E_red × F) IC g z u) at hcomp
      exact (congrArg L hcomp.symm).trans (L.apply_symm_apply u)
    have hdg_dΦ : ∀ c ∈ φ.source, L (Φ c) ∈ s → ∀ v : TangentSpace IC c,
        mfderiv 𝓘(ℝ, E_red × F) IC g (L (Φ c))
          (L (mfderiv IC 𝓘(ℝ, EC) Φ c v)) =
          tangentSpaceCast IC c (g (L (Φ c))) v := by
      intro c hc hzc v
      have hΦ_diff : MDifferentiableAt IC 𝓘(ℝ, EC) Φ c :=
        (φ.contMDiffAt_extend hsub.domChart_mem_maximalAtlas hc).mdifferentiableAt (by simp)
      have hLΦ_diff : MDifferentiableAt IC 𝓘(ℝ, E_red × F) (L ∘ Φ) c :=
        L.contDiff.contMDiff.mdifferentiable one_ne_zero (Φ c) |>.comp c hΦ_diff
      have hg_diff : MDifferentiableAt 𝓘(ℝ, E_red × F) IC g (L (Φ c)) :=
        (hg_smooth.contMDiffAt (hs_open.mem_nhds hzc)).mdifferentiableAt (by simp)
      have hcomp := DFunLike.congr_fun (mfderiv_comp c hg_diff hLΦ_diff) v
      have hev : g ∘ (L ∘ Φ) =ᶠ[𝓝 c] id := by
        filter_upwards [φ.open_source.mem_nhds hc] with c' hc'
        exact hgΦ c' hc'
      have hL_d : mfderiv IC 𝓘(ℝ, E_red × F) (L ∘ Φ) c v =
          L (mfderiv IC 𝓘(ℝ, EC) Φ c v) := by
        have hcL := DFunLike.congr_fun (mfderiv_comp c
          (L.contDiff.contMDiff.mdifferentiable one_ne_zero (Φ c)) hΦ_diff) v
        rw [mfderiv_eq_fderiv, L.fderiv] at hcL
        exact hcL
      have hcomp' : mfderiv 𝓘(ℝ, E_red × F) IC g (L (Φ c))
          (mfderiv IC 𝓘(ℝ, E_red × F) (L ∘ Φ) c v) =
          mfderiv IC IC (g ∘ (L ∘ Φ)) c v := hcomp.symm
      rw [hL_d] at hcomp'
      rw [hcomp']
      have hid := hev.mfderiv_eq (I := IC) (I' := IC)
      rw [hid, mfderiv_id]
      rfl
    have hvert : ∀ z ∈ s, ∀ (ξ : F) (w : E_red × F),
        η z ![(0, ξ), w] = 0 := by
      intro z hz ξ w
      have hfst : (L (mfderiv IC 𝓘(ℝ, EC) Φ (g z)
          (mfderiv 𝓘(ℝ, E_red × F) IC g z (0, ξ)))).1 = 0 := by
        rw [hdΦ_dg z hz]
      have hker_mem : mfderiv 𝓘(ℝ, E_red × F) IC g z (0, ξ) ∈
          LinearMap.ker (α.bilinFormAt (g z)) :=
        hker (g z) ((hsub.mfderiv_eq_zero_iff (by simp) (hg_src z hz) _).mpr hfst)
      have h0 : α.1 (g z) ![mfderiv 𝓘(ℝ, E_red × F) IC g z (0, ξ),
          mfderiv 𝓘(ℝ, E_red × F) IC g z w] = 0 := by
        simpa [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using
          LinearMap.congr_fun hker_mem (mfderiv 𝓘(ℝ, E_red × F) IC g z w)
      exact (mpullback_apply_pair (I := 𝓘(ℝ, E_red × F)) (I' := IC) g α.1 z
        ((0 : E_red), ξ) w).trans h0
    let U : Set C := φ.source ∩ (L ∘ Φ) ⁻¹' Metric.ball z₀ r
    have hU_open : IsOpen U := φ.isOpen_extend_preimage
      (Metric.isOpen_ball.preimage L.continuous)
    have hc₀U : c₀ ∈ U := ⟨hc₀_dom, Metric.mem_ball_self hr⟩
    refine ⟨U, hU_open, hc₀U, fun c ⟨hc_dom, hc_ball⟩ hpc ↦ ⟨hpc.symm, fun v w hvw ↦ ?_⟩⟩
    let z₁ := L (Φ c)
    have hz₁_ball : z₁ ∈ Metric.ball z₀ r := hc_ball
    have hz₁_s : z₁ ∈ s := hball hz₁_ball
    have hz₁_fst : z₁.1 = z₀.1 := by
      have h1 := hsub.codChart_extend_apply hc_dom
      have h0 := hsub.codChart_extend_apply hc₀_dom
      simp only [Manifold.IsSubmersionAtOfComplement.projection_apply] at h1 h0
      exact h1.symm.trans ((congrArg (ψ.extend I_red) hpc).trans h0)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (z₀.1, (1 - t) • z₀.2 + t • z₁.2) ∈ s := by
      intro t ht
      have hconv : (1 - t) • z₀ + t • z₁ ∈ Metric.ball z₀ r :=
        convex_ball z₀ r (Metric.mem_ball_self hr) hz₁_ball (sub_nonneg.mpr ht.2) ht.1
          (sub_add_cancel 1 t)
      have hpt : (z₀.1, (1 - t) • z₀.2 + t • z₁.2) = (1 - t) • z₀ + t • z₁ := by
        ext
        · simp [hz₁_fst, sub_smul]
        · simp
      exact hball (hpt ▸ hconv)
    let a₀ := L (mfderiv IC 𝓘(ℝ, EC) Φ c₀ (v 0))
    let b₀ := L (mfderiv IC 𝓘(ℝ, EC) Φ c₀ (v 1))
    let a₁ := L (mfderiv IC 𝓘(ℝ, EC) Φ c (w 0))
    let b₁ := L (mfderiv IC 𝓘(ℝ, EC) Φ c (w 1))
    have hab : ∀ i : Fin 2, (L (mfderiv IC 𝓘(ℝ, EC) Φ c₀ (v i))).1 =
        (L (mfderiv IC 𝓘(ℝ, EC) Φ c (w i))).1 := fun i ↦ by
      let u₀ : EC := NormedSpace.fromTangentSpace (Φ c₀) (mfderiv IC 𝓘(ℝ, EC) Φ c₀ (v i))
      let u₁ : EC := NormedSpace.fromTangentSpace (Φ c) (mfderiv IC 𝓘(ℝ, EC) Φ c (w i))
      have hm₀ := DFunLike.congr_fun (hsub.mfderiv_extend_comp_mfderiv (by simp) hc₀_dom) (v i)
      have hm₁ := DFunLike.congr_fun (hsub.mfderiv_extend_comp_mfderiv (by simp) hc_dom) (w i)
      change mfderiv I_red 𝓘(ℝ, E_red) (ψ.extend I_red) (p c₀) (mfderiv IC I_red p c₀ (v i)) =
        hsub.projection u₀ at hm₀
      change mfderiv I_red 𝓘(ℝ, E_red) (ψ.extend I_red) (p c) (mfderiv IC I_red p c (w i)) =
        hsub.projection u₁ at hm₁
      rw [hsub.projection_apply] at hm₀ hm₁
      change (L u₀).1 = (L u₁).1
      refine hm₀.symm.trans (Eq.trans ?_ hm₁)
      rw [hvw i]
      exact mfderiv_apply_tangentSpaceCast I_red (ψ.extend I_red) hpc.symm _
    have hflat :=
      closedTwoForm_eq_across_convex_fiber hs_open hη_smooth hdη hvert hseg (hab 0) (hab 1)
    have hη₀ : η (z₀.1, z₀.2) ![a₀, b₀] = α.1 c₀ v := by
      have hgz₀ : g z₀ = c₀ := hgΦ c₀ hc₀_dom
      have hmp : η (z₀.1, z₀.2) ![a₀, b₀] =
          α.1 (g z₀) ![mfderiv 𝓘(ℝ, E_red × F) IC g z₀ a₀,
            mfderiv 𝓘(ℝ, E_red × F) IC g z₀ b₀] :=
        mpullback_apply_pair (I := 𝓘(ℝ, E_red × F)) (I' := IC) g α.1 z₀ a₀ b₀
      rw [hmp, hdg_dΦ c₀ hc₀_dom hz₀_mem (v 0), hdg_dΦ c₀ hc₀_dom hz₀_mem (v 1)]
      have hfun : ![tangentSpaceCast IC c₀ (g z₀) (v 0),
          tangentSpaceCast IC c₀ (g z₀) (v 1)] =
          fun i ↦ tangentSpaceCast IC c₀ (g z₀) (v i) := by
        funext i; fin_cases i <;> rfl
      rw [hfun]
      exact RoughForm.apply_tangentSpaceCast hgz₀.symm _
    have hη₁ : η (z₀.1, z₁.2) ![a₁, b₁] = α.1 c w := by
      have hz₁_eq : (z₀.1, z₁.2) = z₁ := Prod.ext hz₁_fst.symm rfl
      have hgz₁ : g z₁ = c := hgΦ c hc_dom
      rw [hz₁_eq]
      have hmp : η z₁ ![a₁, b₁] =
          α.1 (g z₁) ![mfderiv 𝓘(ℝ, E_red × F) IC g z₁ a₁,
            mfderiv 𝓘(ℝ, E_red × F) IC g z₁ b₁] :=
        mpullback_apply_pair (I := 𝓘(ℝ, E_red × F)) (I' := IC) g α.1 z₁ a₁ b₁
      rw [hmp, hdg_dΦ c hc_dom hz₁_s (w 0), hdg_dΦ c hc_dom hz₁_s (w 1)]
      have hfun : ![tangentSpaceCast IC c (g z₁) (w 0),
          tangentSpaceCast IC c (g z₁) (w 1)] =
          fun i ↦ tangentSpaceCast IC c (g z₁) (w i) := by
        funext i; fin_cases i <;> rfl
      rw [hfun]
      exact RoughForm.apply_tangentSpaceCast hgz₁.symm _
    exact hη₀.symm.trans (hflat.trans hη₁)
  rw [RoughForm.isBasic_iff]
  intro x y hxy v w hvw
  suffices hRxy : R x y from hRxy.2 v w hvw
  by_contra hnot
  choose U hUo hcU hUR using hR_local
  let V₁ : Set C := ⋃ c ∈ {z : C | R x z}, U c
  let V₂ : Set C := ⋃ c ∈ {z : C | p z = p x ∧ ¬ R x z}, U c
  have hV₁ : IsOpen V₁ := isOpen_biUnion fun c _ ↦ hUo c
  have hV₂ : IsOpen V₂ := isOpen_biUnion fun c _ ↦ hUo c
  have hcov : p ⁻¹' {p x} ⊆ V₁ ∪ V₂ := fun z hz ↦ by
    by_cases hxz : R x z
    · exact Or.inl (mem_biUnion hxz (hcU z))
    · exact Or.inr (mem_biUnion ⟨hz, hxz⟩ (hcU z))
  have hne₁ : (p ⁻¹' {p x} ∩ V₁).Nonempty :=
    ⟨x, rfl, mem_biUnion (hR_refl x) (hcU x)⟩
  have hne₂ : (p ⁻¹' {p x} ∩ V₂).Nonempty :=
    ⟨y, hxy.symm, mem_biUnion ⟨hxy.symm, hnot⟩ (hcU y)⟩
  obtain ⟨z, hz_fib, hz₁, hz₂⟩ := hconn (p x) V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂
  obtain ⟨c₁, hxc₁, hzc₁⟩ := mem_iUnion₂.mp hz₁
  obtain ⟨c₂, ⟨hpc₂, hnxc₂⟩, hzc₂⟩ := mem_iUnion₂.mp hz₂
  have hR_xz : R x z := hR_trans hxc₁ (hUR c₁ z hzc₁ (hz_fib.trans hxc₁.1))
  have hR_zc₂ : R z c₂ := hR_symm (hUR c₂ z hzc₂ (hz_fib.trans hpc₂.symm))
  exact hnxc₂ (hR_trans hR_xz hR_zc₂)

end BasicOfPreconnectedFiber

end Symplectic

namespace TauCeti.SmoothTwoForm

section ReductionTheorem

variable {E H M EC HC C E_red H_red M_red : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I_mod : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I_mod ∞ M]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  [TopologicalSpace H_red] {I_red : ModelWithCorners ℝ E_red H_red}
  [TopologicalSpace M_red] [ChartedSpace H_red M_red] [IsManifold I_red ∞ M_red]

/-- **Coisotropic reduction (part (a)).** Let $(M, \sigma)$ be a finite-dimensional smooth
symplectic manifold, $\iota \colon C \to M$ a smooth immersion from a boundaryless smooth manifold
$C$, and $p \colon C \to M_{\mathrm{red}}$ a surjective smooth submersion such that
$\ker(dp_c) = \ker((\iota^* \sigma)_c)$ for every $c \in C$ and $\iota^* \sigma$ is basic for $p$.
Then there exists a unique symplectic two-form $\sigma_{\mathrm{red}}$ on $M_{\mathrm{red}}$ with
$p^* \sigma_{\mathrm{red}} = \iota^* \sigma$, and when $\iota$ is coisotropic and $C$ is nonempty,
$\dim M + \dim M_{\mathrm{red}} = 2 \dim C$. -/
theorem IsSymplectic.existsUnique_coisotropic_reduction
    [IC.Boundaryless]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsSymplectic)
    {ι : C → M} (hι_imm : IsImmersion IC I_mod ∞ ι)
    {p : C → M_red} (hp : IsSubmersion IC I_red ∞ p) (hsurj : Surjective p)
    (hker : ∀ c : C,
      (mfderiv IC I_red p c).ker =
        LinearMap.ker ((SmoothForm.mpullback ι hι_imm.contMDiff σ).bilinFormAt c))
    (hbasic : RoughForm.IsBasic I_red p (SmoothForm.mpullback ι hι_imm.contMDiff σ).1) :
    (∃! σ_red : SmoothTwoForm I_red M_red,
      σ_red.IsSymplectic ∧
        SmoothForm.mpullback p hp.contMDiff σ_red =
          SmoothForm.mpullback ι hι_imm.contMDiff σ) ∧
      (hσ.isNondegenerate.IsCoisotropicMap IC ι → Nonempty C →
        finrank ℝ E + finrank ℝ E_red = 2 * finrank ℝ EC) := by
  refine ⟨existsUnique_isSymplectic_mpullback_eq hp hsurj
    (hσ.isClosed.mpullback ι hι_imm.contMDiff) hbasic fun c ↦ (hker c).symm, fun hcoiso ⟨c₀⟩ ↦ ?_⟩
  have h1 := (hσ.isNondegenerate.isCoisotropicMap_iff_finrank_ker_mpullback_add
    hι_imm.contMDiff (hι_imm.mfderiv_injective (by simp))).mp hcoiso c₀
  have hdp_surj : Surjective (mfderiv IC I_red p c₀) := hp.surjective_mfderiv (by simp) c₀
  have h2 := LinearMap.finrank_range_add_finrank_ker (mfderiv IC I_red p c₀).toLinearMap
  rw [LinearMap.range_eq_top.mpr hdp_surj, finrank_top, finrank_tangentSpace,
    finrank_tangentSpace] at h2
  have hk_eq : finrank ℝ (LinearMap.ker (mfderiv IC I_red p c₀).toLinearMap) =
      finrank ℝ (LinearMap.ker ((SmoothForm.mpullback ι hι_imm.contMDiff σ).bilinFormAt c₀)) := by
    rw [← hker c₀]
  omega

/-- **Coisotropic reduction under preconnected fibers.** When all fibers $p^{-1}(y)$ are
preconnected, basicness of $\iota^* \sigma$ holds automatically, so $\iota^* \sigma$ descends to a
unique symplectic two-form $\sigma_{\mathrm{red}}$ on $M_{\mathrm{red}}$ satisfying
$p^* \sigma_{\mathrm{red}} = \iota^* \sigma$. -/
theorem IsSymplectic.existsUnique_coisotropic_reduction_of_isPreconnected_fiber
    [IC.Boundaryless]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsSymplectic)
    {ι : C → M} (hι_imm : IsImmersion IC I_mod ∞ ι)
    {p : C → M_red} (hp : IsSubmersion IC I_red ∞ p) (hsurj : Surjective p)
    (hker : ∀ c : C,
      (mfderiv IC I_red p c).ker =
        LinearMap.ker ((SmoothForm.mpullback ι hι_imm.contMDiff σ).bilinFormAt c))
    (hconn : ∀ y : M_red, IsPreconnected (p ⁻¹' {y})) :
    ∃! σ_red : SmoothTwoForm I_red M_red,
      σ_red.IsSymplectic ∧
        SmoothForm.mpullback p hp.contMDiff σ_red =
          SmoothForm.mpullback ι hι_imm.contMDiff σ :=
  (hσ.existsUnique_coisotropic_reduction hι_imm hp hsurj hker
    (Symplectic.isBasic_of_isClosed_of_isPreconnected_fiber hp hconn
      (hσ.isClosed.mpullback ι hι_imm.contMDiff) fun c ↦ (hker c).le)).1

/-- **Lagrangian tangent-image property of the coisotropic reduction correspondence.**
Under the hypotheses of coisotropic reduction with $p^* \sigma_{\mathrm{red}} = \iota^* \sigma$,
$(\iota, p) \colon C \to M \times M_{\mathrm{red}}$ has Lagrangian tangent images with respect to
$(-\sigma) \oplus \sigma_{\mathrm{red}} = \mathrm{pr}_2^* \sigma_{\mathrm{red}} -
\mathrm{pr}_1^* \sigma$ (even when $C$ is empty). -/
theorem IsSymplectic.isLagrangianMap_coisotropicCorrespondence
    [FiniteDimensional ℝ E_red]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsSymplectic)
    {σ_red : SmoothTwoForm I_red M_red} (hσ_red : σ_red.IsSymplectic)
    {ι : C → M} (hι_imm : IsImmersion IC I_mod ∞ ι)
    (hcoiso : hσ.isNondegenerate.IsCoisotropicMap IC ι)
    {p : C → M_red} (hp : IsSubmersion IC I_red ∞ p)
    (hpull : SmoothForm.mpullback p hp.contMDiff σ_red =
      SmoothForm.mpullback ι hι_imm.contMDiff σ) :
    (hσ.isNondegenerate.neg.prod hσ_red.isNondegenerate).IsLagrangianMap IC
      (Symplectic.coisotropicCorrespondence ι p) := by
  have hcorr_smooth : ContMDiff IC (I_mod.prod I_red) ∞
      (Symplectic.coisotropicCorrespondence ι p) :=
    hι_imm.contMDiff.prodMk hp.contMDiff
  have hiso : (hσ.isNondegenerate.neg.prod hσ_red.isNondegenerate).IsIsotropicMap IC
      (Symplectic.coisotropicCorrespondence ι p) := by
    rw [IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hcorr_smooth]
    have hfst : Prod.fst ∘ Symplectic.coisotropicCorrespondence ι p = ι := rfl
    have hsnd : Prod.snd ∘ Symplectic.coisotropicCorrespondence ι p = p := rfl
    rw [prod_def, map_add, map_neg]
    have hneg_pull : SmoothForm.mpullback (Symplectic.coisotropicCorrespondence ι p) hcorr_smooth
        (SmoothForm.mpullback Prod.fst contMDiff_fst (-σ)) =
        -(SmoothForm.mpullback ι hι_imm.contMDiff σ) := by
      rw [map_neg, map_neg]
      congr 1
      simpa [hfst] using SmoothForm.mpullback_mpullback
        (f := Symplectic.coisotropicCorrespondence ι p) (hf := hcorr_smooth)
        (g := (Prod.fst : M × M_red → M)) (hg := contMDiff_fst) σ
    have hsnd_pull : SmoothForm.mpullback (Symplectic.coisotropicCorrespondence ι p) hcorr_smooth
        (SmoothForm.mpullback Prod.snd contMDiff_snd σ_red) =
        SmoothForm.mpullback p hp.contMDiff σ_red := by
      simpa [hsnd] using SmoothForm.mpullback_mpullback
        (f := Symplectic.coisotropicCorrespondence ι p) (hf := hcorr_smooth)
        (g := (Prod.snd : M × M_red → M_red)) (hg := contMDiff_snd) σ_red
    have hadd : (SmoothForm.mpullback (Symplectic.coisotropicCorrespondence ι p) hcorr_smooth)
          (SmoothForm.mpullback Prod.fst contMDiff_fst (-σ)) +
        (SmoothForm.mpullback (Symplectic.coisotropicCorrespondence ι p) hcorr_smooth)
          (SmoothForm.mpullback Prod.snd contMDiff_snd σ_red) = 0 := by
      rw [hneg_pull, hsnd_pull, hpull, neg_add_cancel]
    simpa [map_neg] using hadd
  rw [IsNondegenerate.isLagrangianMap_iff_forall]
  intro c
  have hiso_c := IsNondegenerate.isIsotropicMap_iff_forall.mp hiso c
  have hinj_c : Injective (mfderiv IC (I_mod.prod I_red)
      (Symplectic.coisotropicCorrespondence ι p) c) := by
    intro u v huv
    have hfst_d : mfderiv IC I_mod (Prod.fst ∘ Symplectic.coisotropicCorrespondence ι p) c =
        (mfderiv (I_mod.prod I_red) I_mod Prod.fst
          (Symplectic.coisotropicCorrespondence ι p c)).comp
          (mfderiv IC (I_mod.prod I_red) (Symplectic.coisotropicCorrespondence ι p) c) :=
      mfderiv_comp c (contMDiff_fst.mdifferentiable one_ne_zero _)
        (hcorr_smooth.mdifferentiable (by simp) c)
    apply hι_imm.mfderiv_injective (by simp) c
    change (mfderiv IC I_mod (Prod.fst ∘ Symplectic.coisotropicCorrespondence ι p) c) u =
      (mfderiv IC I_mod (Prod.fst ∘ Symplectic.coisotropicCorrespondence ι p) c) v
    rw [hfst_d, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv]
  have hker_c : (mfderiv IC I_red p c).ker =
      LinearMap.ker ((SmoothForm.mpullback ι hι_imm.contMDiff σ).bilinFormAt c) := by
    rw [← hpull, ker_bilinFormAt_mpullback hp.contMDiff σ_red
      (hp.surjective_mfderiv (by simp) c),
      (hσ_red.isNondegenerate.nondegenerate_bilinFormAt (p c)).ker_eq_bot, Submodule.comap_bot]
  have h1 := (hσ.isNondegenerate.isCoisotropicMap_iff_finrank_ker_mpullback_add
    hι_imm.contMDiff (hι_imm.mfderiv_injective (by simp))).mp hcoiso c
  have hdp_surj : Surjective (mfderiv IC I_red p c) := hp.surjective_mfderiv (by simp) c
  have h2 := LinearMap.finrank_range_add_finrank_ker (mfderiv IC I_red p c).toLinearMap
  rw [LinearMap.range_eq_top.mpr hdp_surj, finrank_top, finrank_tangentSpace,
    finrank_tangentSpace] at h2
  have hk_eq : finrank ℝ (LinearMap.ker (mfderiv IC I_red p c).toLinearMap) =
      finrank ℝ (LinearMap.ker ((SmoothForm.mpullback ι hι_imm.contMDiff σ).bilinFormAt c)) := by
    rw [← hker_c]
  have hdim_range : finrank ℝ
      (LinearMap.range (mfderiv IC (I_mod.prod I_red)
        (Symplectic.coisotropicCorrespondence ι p) c).toLinearMap) =
      finrank ℝ EC :=
    (LinearMap.finrank_range_of_inj hinj_c).trans (finrank_tangentSpace (I := IC) c)
  refine hiso_c.isLagrangian_of_finrank ?_
  rw [hdim_range, finrank_tangentSpace, Module.finrank_prod]
  omega

/-- **Coisotropic reduction correspondence (part (b), immersion form).**
When $C$ is nonempty, $(\iota, p) \colon C \to M \times M_{\mathrm{red}}$ is a Lagrangian immersion
for $(-\sigma) \oplus \sigma_{\mathrm{red}}$. -/
theorem IsSymplectic.isLagrangianImmersion_coisotropicCorrespondence
    [FiniteDimensional ℝ E_red] [I_mod.Boundaryless] [IC.Boundaryless] [I_red.Boundaryless]
    [Nonempty C]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsSymplectic)
    {σ_red : SmoothTwoForm I_red M_red} (hσ_red : σ_red.IsSymplectic)
    {ι : C → M} (hι_imm : IsImmersion IC I_mod ∞ ι)
    (hcoiso : hσ.isNondegenerate.IsCoisotropicMap IC ι)
    {p : C → M_red} (hp : IsSubmersion IC I_red ∞ p)
    (hpull : SmoothForm.mpullback p hp.contMDiff σ_red =
      SmoothForm.mpullback ι hι_imm.contMDiff σ) :
    (hσ.isNondegenerate.neg.prod hσ_red.isNondegenerate).IsLagrangianImmersion IC
      (Symplectic.coisotropicCorrespondence ι p) := by
  have himm : IsImmersion IC (I_mod.prod I_red) ∞ (Symplectic.coisotropicCorrespondence ι p) := by
    change IsImmersion IC (I_mod.prod I_red) ∞ (fun c ↦ (ι c, p c))
    exact hι_imm.prodMk hp.contMDiff (by simp)
  exact IsNondegenerate.isLagrangianImmersion_iff.mpr
    ⟨himm, hσ.isLagrangianMap_coisotropicCorrespondence hσ_red hι_imm hcoiso hp hpull⟩

/-- **Coisotropic reduction correspondence (embedding form).**
When $\iota \colon C \hookrightarrow M$ is a smooth coisotropic embedding, $(\iota, p) \colon C
\hookrightarrow M \times M_{\mathrm{red}}$ is a smooth Lagrangian embedding both for
$(-\sigma) \oplus \sigma_{\mathrm{red}}$ and for the twisted product
$\sigma \ominus \sigma_{\mathrm{red}} = \mathrm{pr}_1^* \sigma -
\mathrm{pr}_2^* \sigma_{\mathrm{red}}$. -/
theorem IsSymplectic.isLagrangianEmbedding_coisotropicCorrespondence
    [FiniteDimensional ℝ E_red] [I_mod.Boundaryless] [IC.Boundaryless] [I_red.Boundaryless]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsSymplectic)
    {σ_red : SmoothTwoForm I_red M_red} (hσ_red : σ_red.IsSymplectic)
    {ι : C → M} (hC : hσ.isNondegenerate.IsCoisotropicEmbedding IC ι)
    {p : C → M_red} (hp : IsSubmersion IC I_red ∞ p)
    (hpull : SmoothForm.mpullback p hp.contMDiff σ_red =
      SmoothForm.mpullback ι hC.isImmersion.contMDiff σ) :
    (hσ.isNondegenerate.neg.prod hσ_red.isNondegenerate).IsLagrangianEmbedding IC
        (Symplectic.coisotropicCorrespondence ι p) ∧
      (hσ.isNondegenerate.twistedProd hσ_red.isNondegenerate).IsLagrangianEmbedding IC
        (Symplectic.coisotropicCorrespondence ι p) := by
  have himm : IsImmersion IC (I_mod.prod I_red) ∞ (Symplectic.coisotropicCorrespondence ι p) := by
    change IsImmersion IC (I_mod.prod I_red) ∞ (fun c ↦ (ι c, p c))
    exact hC.isImmersion.prodMk hp.contMDiff (by simp)
  have hemb : Topology.IsEmbedding (Symplectic.coisotropicCorrespondence ι p) :=
    Topology.IsEmbedding.of_comp
      (hC.isImmersion.contMDiff.continuous.prodMk hp.contMDiff.continuous)
      continuous_fst hC.isEmbedding
  have hse : IsSmoothEmbedding IC (I_mod.prod I_red) ∞
      (Symplectic.coisotropicCorrespondence ι p) :=
    ⟨himm, hemb⟩
  have hlag := hσ.isLagrangianMap_coisotropicCorrespondence hσ_red hC.isImmersion
    hC.isCoisotropicMap hp hpull
  have h₁ : (hσ.isNondegenerate.neg.prod hσ_red.isNondegenerate).IsLagrangianEmbedding IC
      (Symplectic.coisotropicCorrespondence ι p) :=
    (IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding hse).mpr hlag
  refine ⟨h₁, (IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding hse).mpr ?_⟩
  have hsign : SmoothTwoForm.twistedProd σ σ_red = (-1 : ℝ) • SmoothTwoForm.prod (-σ) σ_red := by
    rw [neg_one_smul, SmoothTwoForm.twistedProd_def, SmoothTwoForm.prod_def, map_neg, neg_add,
      neg_neg, sub_eq_add_neg]
  have hlag' := ((hσ.isNondegenerate.neg.prod hσ_red.isNondegenerate).isLagrangianMap_smul_iff
    (-1) (by norm_num)).mpr hlag
  rw [IsNondegenerate.isLagrangianMap_iff_forall] at hlag' ⊢
  intro c
  convert hlag' c using 2

end ReductionTheorem

end TauCeti.SmoothTwoForm

/-! ### 3. Concrete exact-Lagrangian and $\mathbb{R}^4 \to \mathbb{R}^2$ reduction witnesses -/

namespace Symplectic

/-- The real axis embedding $q \mapsto (q, 0)$ into the standard symplectic plane
$\mathbb{R} \times \mathbb{R}$. -/
def realAxisR2 (q : ℝ) : ℝ × ℝ :=
  (q, 0)

/-- Definitional formula for `Symplectic.realAxisR2`. -/
theorem realAxisR2_def : realAxisR2 = fun q : ℝ ↦ (q, (0 : ℝ)) := rfl

/-- Pointwise evaluation of `Symplectic.realAxisR2`. -/
@[simp, grind =]
theorem realAxisR2_apply (q : ℝ) : realAxisR2 q = (q, 0) := rfl

/-- **The real axis $q \mapsto (q, 0)$ is an exact Lagrangian embedding in
$(\mathbb{R}^2, dq \wedge dp)$** relative to the negative radial Liouville primitive
$-\lambda_{\mathrm{rad}}$, with zero primitive function. -/
theorem isExactLagrangianEmbedding_realAxisR2 :
    IsExactLagrangianEmbedding 𝓘(ℝ, ℝ)
      (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth
      (-(stdSymplecticForm (V := ℝ)).radialPrimitive) realAxisR2 (fun _ ↦ 0) := by
  have hdiff : ContDiff ℝ ∞ realAxisR2 := (ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff
  have hmdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realAxisR2 := hdiff.contMDiff
  have hleft : LeftInverse (ContinuousLinearMap.fst ℝ ℝ ℝ) realAxisR2 := fun _ ↦ rfl
  have himm : IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realAxisR2 :=
    hmdiff.isImmersion_of_leftInverse (by simp)
      (fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.mdifferentiable one_ne_zero _)
      hleft
  have hemb : Topology.IsEmbedding realAxisR2 :=
    Topology.IsEmbedding.of_leftInverse hleft (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous
      hdiff.continuous
  have hse : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realAxisR2 := ⟨himm, hemb⟩
  have hθ : (stdSymplecticForm (V := ℝ)).constSmooth =
      -mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 (-(stdSymplecticForm (V := ℝ)).radialPrimitive) := by
    rw [map_neg, neg_neg]
    apply Subtype.ext
    rw [mextDerivₗ_apply]
    exact (stdSymplecticForm (V := ℝ)).mextDeriv_radialPrimitive.symm
  have hdim : 2 * finrank ℝ ℝ = finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self]
  refine (isExactLagrangianEmbedding_iff_of_finrank hθ hse hdim).mpr ⟨contMDiff_const, ?_⟩
  have hrhs : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ))) = 0 :=
    (mextDeriv_ofFunction_eq_zero_iff (I := 𝓘(ℝ, ℝ))
      (contMDiff_const.mdifferentiable one_ne_zero)).mpr (IsLocallyConstant.const 0)
  rw [hrhs]
  funext q
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  change (-(stdSymplecticForm (V := ℝ)).radialPrimitive).1 (realAxisR2 q)
      (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v i)) = 0
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v i)) =
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v 0)] := by
    funext i; fin_cases i; rfl
  rw [hvec, Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    SymplecticForm.radialPrimitive_apply]
  change -(2⁻¹ * (stdSymplecticForm (V := ℝ)) (q, 0)
    (NormedSpace.fromTangentSpace (realAxisR2 q)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v 0)))) = 0
  let u : ℝ := NormedSpace.fromTangentSpace q (v 0)
  have hmv : NormedSpace.fromTangentSpace (realAxisR2 q)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v 0)) = (u, 0) := by
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    exact DFunLike.congr_fun (ContinuousLinearMap.inl ℝ ℝ ℝ).fderiv u
  rw [hmv, stdSymplecticForm_apply]
  simp

/-- The $3$-dimensional coisotropic hyperplane embedding
$((q_1, p_1), q_2) \mapsto ((q_1, p_1), (q_2, 0))$ into
$\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$. -/
def coisotropicHyperplaneR4 (c : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  Prod.map id realAxisR2 c

/-- Definitional formula for `Symplectic.coisotropicHyperplaneR4`. -/
theorem coisotropicHyperplaneR4_def :
    coisotropicHyperplaneR4 = Prod.map (id : ℝ × ℝ → ℝ × ℝ) realAxisR2 := rfl

/-- Pointwise evaluation of `Symplectic.coisotropicHyperplaneR4`. -/
@[simp, grind =]
theorem coisotropicHyperplaneR4_apply (c : (ℝ × ℝ) × ℝ) :
    coisotropicHyperplaneR4 c = (c.1, (c.2, 0)) := rfl

/-- **The hyperplane $\{p_2 = 0\} \subset \mathbb{R}^4$ is a smooth coisotropic embedding** for the
standard product symplectic form $\sigma_2 \oplus \sigma_2$. -/
theorem isCoisotropicEmbedding_coisotropicHyperplaneR4 :
    ((stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.prod
      (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth).IsCoisotropicEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) coisotropicHyperplaneR4 := by
  have himm_id : IsImmersion 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : ℝ × ℝ → ℝ × ℝ) :=
    contMDiff_id.isImmersion_of_leftInverse (by simp)
      (fun _ ↦ contMDiff_id.mdifferentiable one_ne_zero _) fun _ ↦ rfl
  have hse_id : IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : ℝ × ℝ → ℝ × ℝ) :=
    ⟨himm_id, Topology.IsEmbedding.id⟩
  have hcoiso_id : (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.IsCoisotropicEmbedding
      𝓘(ℝ, ℝ × ℝ) (id : ℝ × ℝ → ℝ × ℝ) := by
    rw [SmoothTwoForm.IsNondegenerate.isCoisotropicEmbedding_iff_of_isSmoothEmbedding hse_id,
      SmoothTwoForm.IsNondegenerate.isCoisotropicMap_iff]
    intro x
    rw [mfderiv_id]
    have htop : LinearMap.range (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x)).toLinearMap
        = ⊤ := LinearMap.range_id
    rw [htop, SymplecticForm.isCoisotropic_iff_le]
    exact le_top
  exact hcoiso_id.prodMap
    isExactLagrangianEmbedding_realAxisR2.isLagrangianEmbedding.isCoisotropicEmbedding

/-- **Strict separation of coisotropic and Lagrangian embeddings:** the $3$-dimensional hyperplane
$\{p_2 = 0\} \subset \mathbb{R}^4$ is coisotropic, whereas it is not Lagrangian. -/
theorem not_isLagrangianEmbedding_coisotropicHyperplaneR4 :
    ¬ ((stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.prod
      (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth).IsLagrangianEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) coisotropicHyperplaneR4 := by
  intro hL
  have hdim := hL.isLagrangianMap.two_mul_finrank
    (hL.isImmersion.mfderiv_injective (by simp) ((0, 0), 0))
  simp only [Module.finrank_prod, Module.finrank_self] at hdim
  omega

/-- **Concrete $\mathbb{R}^4 \to \mathbb{R}^2$ coisotropic hyperplane reduction and Lagrangian
correspondence witness.** Along the coisotropic hyperplane $C = (\mathbb{R} \times \mathbb{R})
\times \mathbb{R} \hookrightarrow \mathbb{R}^4$ and quotient projection $\mathrm{pr}_1 \colon C \to
\mathbb{R} \times \mathbb{R}$, the standard symplectic form $\sigma_2$ on $\mathbb{R}^2$ is the
unique symplectic reduction of $\sigma_2 \oplus \sigma_2$, and the $3$-dimensional correspondence
$(\iota, \mathrm{pr}_1) \colon C \hookrightarrow \mathbb{R}^4 \times \mathbb{R}^2$ is a smooth
Lagrangian embedding for both $(-\sigma_4) \oplus \sigma_2$ and $\sigma_4 \ominus \sigma_2$. -/
theorem coisotropicReduction_coisotropicHyperplaneR4 :
    let σ₂ := (stdSymplecticForm (V := ℝ)).constSmooth
    let hσ₂ := (stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth
    let hσ₄ := hσ₂.prod hσ₂
    let hp : IsSubmersion (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (@Prod.fst (ℝ × ℝ) ℝ) :=
      Manifold.isSubmersion_fst
    (SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp.contMDiff σ₂ =
        SmoothForm.mpullback coisotropicHyperplaneR4
          isCoisotropicEmbedding_coisotropicHyperplaneR4.isImmersion.contMDiff
          (SmoothTwoForm.prod σ₂ σ₂)) ∧
      (∀ τ : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
        τ.IsSymplectic →
          SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp.contMDiff τ =
            SmoothForm.mpullback coisotropicHyperplaneR4
              isCoisotropicEmbedding_coisotropicHyperplaneR4.isImmersion.contMDiff
              (SmoothTwoForm.prod σ₂ σ₂) →
          τ = σ₂) ∧
      (hσ₄.isNondegenerate.neg.prod hσ₂.isNondegenerate).IsLagrangianEmbedding
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (coisotropicCorrespondence coisotropicHyperplaneR4 (@Prod.fst (ℝ × ℝ) ℝ)) ∧
      (hσ₄.isNondegenerate.twistedProd hσ₂.isNondegenerate).IsLagrangianEmbedding
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (coisotropicCorrespondence coisotropicHyperplaneR4 (@Prod.fst (ℝ × ℝ) ℝ)) := by
  intro σ₂ hσ₂ hσ₄ hp
  let hC := isCoisotropicEmbedding_coisotropicHyperplaneR4
  have hC_smooth : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞ coisotropicHyperplaneR4 := hC.isImmersion.contMDiff
  have hfst_M4 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) := contMDiff_fst
  have hsnd_M4 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) := contMDiff_snd
  have hsnd_C : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (@Prod.snd (ℝ × ℝ) ℝ) := contMDiff_snd
  have hpull : SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp.contMDiff σ₂ =
      SmoothForm.mpullback coisotropicHyperplaneR4 hC.isImmersion.contMDiff
        (SmoothTwoForm.prod σ₂ σ₂) := by
    change SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp.contMDiff σ₂ =
      SmoothForm.mpullback coisotropicHyperplaneR4 hC_smooth (SmoothTwoForm.prod σ₂ σ₂)
    rw [SmoothTwoForm.prod_def, map_add]
    have hfst : SmoothForm.mpullback coisotropicHyperplaneR4 hC_smooth
        (SmoothForm.mpullback Prod.fst hfst_M4 σ₂) =
        SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp.contMDiff σ₂ := by
      have hc : (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ coisotropicHyperplaneR4 =
          @Prod.fst (ℝ × ℝ) ℝ := rfl
      simpa [hc] using SmoothForm.mpullback_mpullback
        (f := coisotropicHyperplaneR4) (hf := hC_smooth)
        (g := (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)) (hg := hfst_M4) σ₂
    have hsnd : SmoothForm.mpullback coisotropicHyperplaneR4 hC_smooth
        (SmoothForm.mpullback Prod.snd hsnd_M4 σ₂) = 0 := by
      have hc : (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ coisotropicHyperplaneR4 =
          realAxisR2 ∘ (@Prod.snd (ℝ × ℝ) ℝ) := rfl
      have hcomp₁ := SmoothForm.mpullback_mpullback
        (f := coisotropicHyperplaneR4) (hf := hC_smooth)
        (g := (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)) (hg := hsnd_M4) σ₂
      let hL_ax := isExactLagrangianEmbedding_realAxisR2.isLagrangianEmbedding
      have hreal_smooth := hL_ax.isImmersion.contMDiff
      have hcomp₂ := SmoothForm.mpullback_mpullback
        (f := (@Prod.snd (ℝ × ℝ) ℝ)) (hf := hsnd_C)
        (g := realAxisR2) (hg := hreal_smooth) σ₂
      have hiso0 : SmoothForm.mpullback realAxisR2 hreal_smooth σ₂ = 0 :=
        (hσ₂.isNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hreal_smooth).mp
          hL_ax.isIsotropicEmbedding.isIsotropicMap
      rw [hiso0, map_zero] at hcomp₂
      exact hcomp₁.trans (by simpa [hc] using hcomp₂.symm)
    rw [hfst, hsnd, add_zero]
  have hsurj : Surjective (@Prod.fst (ℝ × ℝ) ℝ) := fun y ↦ ⟨(y, 0), rfl⟩
  have hker : ∀ c : (ℝ × ℝ) × ℝ,
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (@Prod.fst (ℝ × ℝ) ℝ) c).ker =
        LinearMap.ker
          ((SmoothForm.mpullback coisotropicHyperplaneR4 hC.isImmersion.contMDiff
            (SmoothTwoForm.prod σ₂ σ₂)).bilinFormAt c) := by
    intro c
    rw [← hpull, SmoothTwoForm.ker_bilinFormAt_mpullback hp.contMDiff σ₂
      (hp.surjective_mfderiv (by simp) c),
      (hσ₂.isNondegenerate.nondegenerate_bilinFormAt c.1).ker_eq_bot, Submodule.comap_bot]
  have hconn : ∀ y : ℝ × ℝ, IsPreconnected ((@Prod.fst (ℝ × ℝ) ℝ) ⁻¹' {y}) := by
    intro y
    have hfib : (@Prod.fst (ℝ × ℝ) ℝ) ⁻¹' {y} = (fun t : ℝ ↦ (y, t)) '' univ := by
      ext ⟨z, t⟩
      simp [eq_comm]
    rw [hfib]
    exact isPreconnected_univ.image _ (Continuous.prodMk_right y).continuousOn
  obtain ⟨σ_red, ⟨hσ_red, hσ_red_pull⟩, huniq⟩ :=
    hσ₄.existsUnique_coisotropic_reduction_of_isPreconnected_fiber hC.isImmersion hp hsurj hker
      hconn
  have hσ₂_eq : σ₂ = σ_red := huniq σ₂ ⟨hσ₂, hpull⟩
  have hcorr := hσ₄.isLagrangianEmbedding_coisotropicCorrespondence hσ₂ hC hp hpull
  exact ⟨hpull, fun τ hτ hτ_pull ↦ (huniq τ ⟨hτ, hτ_pull⟩).trans hσ₂_eq.symm, hcorr.1, hcorr.2⟩

end Symplectic
