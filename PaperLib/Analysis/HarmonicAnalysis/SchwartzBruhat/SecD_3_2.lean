/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.L2Seminorms
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.MellinIsomorphism
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.SchwartzBruhatBridge
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.SpecialSpaces

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.NuclearMontel

/-!
# Fourier--Mellin Transform and Structure of $\mathcal{S}_I(\mathbb{R}_{>0})$

This module synthesizes the theory of the exponentially decaying Schwartz spaces
$\mathcal{S}_I(\mathbb{R}_{>0})$ (`ExpDecaySchwartz I`, `SchwartzBruhat.ExpSchwartzPos I`) and
the Fourier--Mellin isomorphism onto Schwartz--Bergman spaces `Complex.SchwartzBergmanSpace I` on
vertical strips:

1. **Unified carriers and projective topology**: canonical topological `ℂ`-linear equivalences
   across `ExpDecaySchwartz`, `ExpSchwartz`, `ExpSchwartzPos`, `StripSchwartzFun`,
   `AnalyticRapidDecay`, and `Complex.SchwartzBergmanSpace`, together with the projective (initial)
   topology characterization via exponential and multiplicative twists.
2. **Fréchet, nuclear, Montel, strong-dual, and reflexivity properties**: for every nonempty subset
   $I \subseteq \mathbb{R}$, nuclearity and the Montel property; for every nonempty interval
   (`I.OrdConnected`), complete Fréchet structure, barrelledness, nuclear Montel strong duals, and
   canonical bidual reflexivity (`doubleDualCLE`).
3. **Weighted $L^2(\mathbb{R}_{>0}, dt/t)$ seminorms on
   $\mathcal{S}_{\mathbb{R}}(\mathbb{R}_{>0})$**: Euler operators $(t \partial_t)^m$
   (`eulerDerivCLM`), weighted $L^2$ seminorms `l2DecaySeminorm` and `l2LogDecaySeminorm`,
   equivalence via the 1D $L^\infty$--$L^2$ Sobolev inequality, and topological generation by any
   cofinal sequence.
4. **Translation action, inversion symmetry, and special spaces**: joint continuity and compact
   equicontinuity of multiplicative translation on $\mathcal{S}(\mathbb{R}_{>0})$ and
   $\mathcal{S}_I(\mathbb{R}_{>0})$, inversion symmetry $t \mapsto t^{-1}$ interchanging $I$ and
   $-I$, intrinsic subspace realization inside $\mathcal{S}(\mathbb{R}_{>0})$ for $0 \in I$, and
   the strict chain $\{0\} \subsetneq \mathcal{S}_E \subsetneq \mathcal{S}_{SE},
   \check{\mathcal{S}}_{SE} \subsetneq \mathcal{S}(\mathbb{R}_{>0})$.
5. **Mellin isomorphism onto `Complex.SchwartzBergmanSpace I`**: topological `ℂ`-linear
   equivalences `mellinSchwartzBergmanCLE` and `expSchwartzPosMellinCLE` for nonempty open convex
   $I$, agreement with `MeasureTheory.mellin` and `mellinInv`, dilation equivariance with
   `mulCpowCLM`, vertical-line Fourier identities, nested-strip compatibility, nuclear/Montel
   reflexivity on `SchwartzBergmanSpace I`, and exact Gaussian evaluation $\sqrt{\pi} e^{s^2 / 4}$.

All declarations in this module and its submodules are proved under standard Lean axioms.

## Main results

* `PaperLib.HarmonicAnalysis.SchwartzBruhat.expDecaySchwartz_projectiveBridges_summary`: unified
  bridges, `{0}` identifications, and projective initial topology characterization.
* `PaperLib.HarmonicAnalysis.SchwartzBruhat.expDecaySchwartz_frechetNuclearMontel_interval`:
  Fréchet, nuclear, Montel, strong-dual, and bidual reflexivity synthesis for arbitrary nonempty
  intervals.
* `PaperLib.HarmonicAnalysis.SchwartzBruhat.expDecaySchwartz_entire_l2Seminorms_equivalence`: Euler
  operator composition, weight inequalities, cofinal $L^2(dt/t)$ topology generation, and Gaussian
  seminorm positivity on `ExpDecaySchwartz Set.univ`.
* `PaperLib.HarmonicAnalysis.SchwartzBruhat.expDecaySchwartz_subspace_hierarchy`: translation
  equivariance, compact equicontinuity, inversion symmetry, $\mathcal{S}_E = \mathcal{S}_{SE} \cap
  \check{\mathcal{S}}_{SE}$, and strict-inclusion hierarchy.
* `PaperLib.HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergman_openInterval_synthesis`: Mellin
  equivalence onto `Complex.SchwartzBergmanSpace I`, classical `mellin`/`mellinInv` agreement,
  and nuclear/Montel/barrelled strong-dual reflexivity.
* `PaperLib.HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergman_equivariance_and_slices`:
  multiplicative-dilation equivariance, vertical-line Fourier identities, nested-strip
  compatibility, and restriction injectivity.
* `PaperLib.HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergman_nonvacuity_and_sharpness`: joint
  positive Gaussian evaluation and negative constant-function sharpness on arbitrary nonempty open
  convex strips.

## References

* P. L. Butzer and S. Jansche, *A direct approach to the Mellin transform*, J. Fourier Anal. Appl.
  **3** (1997), no. 4, 325--376, doi:10.1007/bf02649101.
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin--Barnes Integrals*, Cambridge University
  Press (2001), doi:10.1017/cbo9780511546662.
* A. Pietsch, *Nuclear Locally Convex Spaces*, Springer, Berlin--Heidelberg (1972),
  doi:10.1007/978-3-642-87665-3.

## Tags

Mellin transform, Schwartz--Bruhat space, exponential decay, Schwartz--Bergman space, nuclear
Fréchet space, Montel space, Euler operator
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology HarmonicAnalysis.SchwartzBruhat
open scoped FourierTransform NNReal Real SchwartzMap

namespace PaperLib.HarmonicAnalysis.SchwartzBruhat

/-! ### 1. Unified bridges and projective twist topology -/

/-- Unified bridge and projective-topology synthesis for `ExpDecaySchwartz I`: for every subset
`I : Set ℝ`, `ExpDecaySchwartz I` is canonically topologically `ℂ`-linearly equivalent to
`ExpSchwartz I`, `ExpSchwartzPos I`, and `StripSchwartzFun ModulatedGroup.nnrealUnits I`, its
topology is the initial topology generated by both exponential and multiplicative twists, and for
`I = {0}` it identifies canonically with `SchwartzPos` and `𝓢(ℝ, ℂ)`. -/
theorem expDecaySchwartz_projectiveBridges_summary (I : Set ℝ) :
    Nonempty (ExpDecaySchwartz I ≃L[ℂ] _root_.SchwartzBruhat.ExpSchwartz I) ∧
      Nonempty (ExpDecaySchwartz I ≃L[ℂ] _root_.SchwartzBruhat.ExpSchwartzPos I) ∧
      Nonempty (ExpDecaySchwartz I ≃L[ℂ]
        _root_.SchwartzBruhat.StripSchwartzFun
          PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I) ∧
      Nonempty (ExpDecaySchwartz ({0} : Set ℝ) ≃L[ℂ] _root_.SchwartzBruhat.SchwartzPos) ∧
      Nonempty (ExpDecaySchwartz ({0} : Set ℝ) ≃L[ℂ] 𝓢(ℝ, ℂ)) ∧
      (inferInstance : TopologicalSpace (ExpDecaySchwartz I)) =
        ⨅ a : I, TopologicalSpace.induced (ExpDecaySchwartz.weightSchwartzCLM a) inferInstance ∧
      (inferInstance : TopologicalSpace (ExpDecaySchwartz I)) =
        ⨅ a : I, TopologicalSpace.induced (ExpDecaySchwartz.twistPosCLM a) inferInstance ∧
      Nonempty (AnalyticRapidDecay I ≃L[ℂ] Complex.SchwartzBergmanSpace I) :=
  ⟨⟨expDecaySchwartzEquivExpSchwartz I⟩,
    ⟨expDecaySchwartzEquivExpSchwartzPos I⟩,
    ⟨expDecaySchwartzEquivStripSchwartzFun I⟩,
    ⟨expDecaySchwartzSingletonZeroEquivSchwartzPos⟩,
    ⟨expDecaySchwartzSingletonZeroEquivSchwartzReal⟩,
    ExpDecaySchwartz.topologicalSpace_eq_iInf_induced_weightSchwartz,
    ExpDecaySchwartz.topologicalSpace_eq_iInf_induced_twistPos,
    ⟨analyticRapidDecayEquivSchwartzBergman I⟩⟩

/-! ### 2. Fréchet, nuclear, Montel, strong-dual, and reflexivity synthesis -/

/-- Functional-analytic synthesis on arbitrary nonempty intervals `I ⊆ ℝ` (`I.OrdConnected`,
`I.Nonempty`): both `ExpDecaySchwartz I` and `SchwartzBruhat.ExpSchwartzPos I` (as well as
`SchwartzBruhat.SchwartzPos`) are barrelled, nuclear, Montel `ℂ`-Fréchet spaces canonically
isomorphic to their strong biduals, with complete, nuclear, Montel strong duals. -/
theorem expDecaySchwartz_frechetNuclearMontel_interval {I : Set ℝ} (hI_ord : I.OrdConnected)
    (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (ExpDecaySchwartz I) ∧
      IsNuclearSpace ℂ (ExpDecaySchwartz I) ∧
      MontelSpace ℂ (ExpDecaySchwartz I) ∧
      BarrelledSpace ℂ (ExpDecaySchwartz I) ∧
      CompleteSpace (StrongDual ℂ (ExpDecaySchwartz I)) ∧
      IsNuclearSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) ∧
      MontelSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) ∧
      Nonempty (ExpDecaySchwartz I ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ExpDecaySchwartz I))) ∧
      IsFrechetSpace ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I) ∧
      IsNuclearSpace ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I) ∧
      MontelSpace ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I) ∧
      BarrelledSpace ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I) ∧
      CompleteSpace (StrongDual ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I)) ∧
      IsNuclearSpace ℂ (StrongDual ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I)) ∧
      MontelSpace ℂ (StrongDual ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I)) ∧
      Nonempty (_root_.SchwartzBruhat.ExpSchwartzPos I ≃L[ℂ]
        StrongDual ℂ (StrongDual ℂ (_root_.SchwartzBruhat.ExpSchwartzPos I))) ∧
      IsFrechetSpace ℂ _root_.SchwartzBruhat.SchwartzPos ∧
      IsNuclearSpace ℂ _root_.SchwartzBruhat.SchwartzPos ∧
      MontelSpace ℂ _root_.SchwartzBruhat.SchwartzPos ∧
      BarrelledSpace ℂ _root_.SchwartzBruhat.SchwartzPos ∧
      CompleteSpace (StrongDual ℂ _root_.SchwartzBruhat.SchwartzPos) ∧
      IsNuclearSpace ℂ (StrongDual ℂ _root_.SchwartzBruhat.SchwartzPos) ∧
      MontelSpace ℂ (StrongDual ℂ _root_.SchwartzBruhat.SchwartzPos) ∧
      Nonempty (_root_.SchwartzBruhat.SchwartzPos ≃L[ℂ]
        StrongDual ℂ (StrongDual ℂ _root_.SchwartzBruhat.SchwartzPos)) := by
  have : Nonempty I := hI_ne.to_subtype
  exact ⟨ExpDecaySchwartz.isFrechetSpace_of_ordConnected hI_ord hI_ne,
    ExpDecaySchwartz.isNuclearSpace,
    ExpDecaySchwartz.montelSpace,
    ExpDecaySchwartz.barrelledSpace_of_ordConnected hI_ord hI_ne,
    ExpDecaySchwartz.strongDual_completeSpace_of_ordConnected hI_ord hI_ne,
    ExpDecaySchwartz.strongDual_isNuclearSpace_of_ordConnected hI_ord hI_ne,
    ExpDecaySchwartz.strongDual_montelSpace_of_ordConnected hI_ord hI_ne,
    ⟨ExpDecaySchwartz.doubleDualCLE hI_ord hI_ne⟩,
    _root_.SchwartzBruhat.ExpSchwartzPos.isFrechetSpace_of_ordConnected hI_ord hI_ne,
    _root_.SchwartzBruhat.ExpSchwartzPos.isNuclearSpace,
    _root_.SchwartzBruhat.ExpSchwartzPos.montelSpace,
    _root_.SchwartzBruhat.ExpSchwartzPos.barrelledSpace_of_ordConnected hI_ord hI_ne,
    _root_.SchwartzBruhat.ExpSchwartzPos.strongDual_completeSpace_of_ordConnected hI_ord hI_ne,
    _root_.SchwartzBruhat.ExpSchwartzPos.strongDual_isNuclearSpace_of_ordConnected hI_ord hI_ne,
    _root_.SchwartzBruhat.ExpSchwartzPos.strongDual_montelSpace_of_ordConnected hI_ord hI_ne,
    ⟨_root_.SchwartzBruhat.ExpSchwartzPos.doubleDualCLE hI_ord hI_ne⟩,
    _root_.SchwartzBruhat.SchwartzPos.isFrechetSpace,
    _root_.SchwartzBruhat.SchwartzPos.isNuclearSpace,
    _root_.SchwartzBruhat.SchwartzPos.montelSpace,
    _root_.SchwartzBruhat.SchwartzPos.barrelledSpace,
    _root_.SchwartzBruhat.SchwartzPos.strongDual_completeSpace,
    _root_.SchwartzBruhat.SchwartzPos.strongDual_isNuclearSpace,
    _root_.SchwartzBruhat.SchwartzPos.strongDual_montelSpace,
    ⟨_root_.SchwartzBruhat.SchwartzPos.doubleDualCLE⟩⟩

/-! ### 3. Euler operators and weighted $L^2(dt/t)$ seminorms on $\mathcal{S}_{\mathbb{R}}$ -/

/-- Synthesis of Euler operators `(t ∂_t)^m` and weighted $L^2(\mathbb{R}_{>0}, dt/t)$
seminorms on `ExpDecaySchwartz Set.univ`: topological generation by any cofinal sequence
`a : ℕ → ℝ` and the full family, weight inequalities between `l2DecaySeminorm` and
`l2LogDecaySeminorm`, positivity on `gaussianExpDecay`, and Euler operator composition. -/
theorem expDecaySchwartz_entire_l2Seminorms_equivalence (a : ℕ → ℝ)
    (ha : ∀ M : ℝ, ∃ k : ℕ, M ≤ a k) :
    WithSeminorms (fun p : ℕ × ℕ ↦ ExpDecaySchwartz.l2DecaySeminorm (a p.1) p.2) ∧
      WithSeminorms ExpDecaySchwartz.l2DecaySeminormFamily ∧
      (∀ (x : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ),
        ExpDecaySchwartz.l2DecaySeminorm x m φ ≤
          ExpDecaySchwartz.l2LogDecaySeminorm x (-x) m φ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ (m : ℕ) (φ : ExpDecaySchwartz Set.univ),
        ExpDecaySchwartz.l2LogDecaySeminorm x (-x) m φ ≤
          Real.sqrt 2 * ExpDecaySchwartz.l2DecaySeminorm x m φ) ∧
      (∀ (x : ℝ) (m : ℕ), 0 < ExpDecaySchwartz.l2DecaySeminorm x m
        ExpDecaySchwartz.gaussianExpDecay) ∧
      (∀ (m₁ m₂ : ℕ) (φ : ExpDecaySchwartz Set.univ),
        ExpDecaySchwartz.eulerDerivCLM m₁ (ExpDecaySchwartz.eulerDerivCLM m₂ φ) =
          ExpDecaySchwartz.eulerDerivCLM (m₁ + m₂) φ) :=
  ⟨ExpDecaySchwartz.withSeminorms_l2DecaySeminorm_of_cofinal a ha,
    ExpDecaySchwartz.withSeminorms_l2DecaySeminormFamily,
    fun x m φ ↦ ExpDecaySchwartz.l2DecaySeminorm_le_l2LogDecaySeminorm x m φ,
    fun hx m φ ↦ ExpDecaySchwartz.l2LogDecaySeminorm_le_sqrt_two_mul_l2DecaySeminorm hx m φ,
    fun x m ↦ ExpDecaySchwartz.l2DecaySeminorm_gaussianExpDecay_pos x m,
    fun m₁ m₂ φ ↦ ExpDecaySchwartz.eulerDerivCLM_comp_apply m₁ m₂ φ⟩

/-! ### 4. Translation action, inversion symmetry, and special spaces -/

/-- Synthesis of multiplicative translation, inversion symmetry, and the special subspace
hierarchy inside `SchwartzBruhat.SchwartzPos`: joint continuity and compact equicontinuity of left
translation, the topological isomorphism `S_{SE} ≃L[ℂ] S_{SE}^∨`, the intersection identity
$\mathcal{S}_E = \mathcal{S}_{SE} \cap \check{\mathcal{S}}_{SE}$, density in
`SchwartzPos`, and strict inclusions `{0} ⊊ S_E ⊊ S_{SE}, Š_{SE} ⊊ S(ℝ_{>0})`. -/
theorem expDecaySchwartz_subspace_hierarchy :
    Continuous (fun p : ℝ≥0ˣ × _root_.SchwartzBruhat.SchwartzPos ↦
      _root_.SchwartzBruhat.SchwartzPos.leftTranslateCLM p.1 p.2) ∧
      (∀ {K : Set ℝ≥0ˣ}, IsCompact K →
        Equicontinuous (fun (t : K) (f : ExpDecaySchwartz Set.univ) ↦
          ExpDecaySchwartz.leftTranslateCLM t.1 f)) ∧
      ExpDecaySchwartz.subspaceEntire =
        ExpDecaySchwartz.subspaceSE ⊓ ExpDecaySchwartz.subspaceCheckSE ∧
      Submodule.map _root_.SchwartzBruhat.SchwartzPos.invSymmCLE.toLinearMap
        ExpDecaySchwartz.subspaceSE = ExpDecaySchwartz.subspaceCheckSE ∧
      Nonempty (ExpDecaySchwartz (Set.Ici (0 : ℝ)) ≃L[ℂ]
        ExpDecaySchwartz (Set.Iic (0 : ℝ))) ∧
      ExpDecaySchwartz.subspaceEntire ≠ ⊥ ∧
      ExpDecaySchwartz.subspaceEntire < ExpDecaySchwartz.subspaceSE ∧
      ExpDecaySchwartz.subspaceEntire < ExpDecaySchwartz.subspaceCheckSE ∧
      ExpDecaySchwartz.subspaceSE < ⊤ ∧
      ExpDecaySchwartz.subspaceCheckSE < ⊤ ∧
      Dense (ExpDecaySchwartz.subspaceEntire : Set _root_.SchwartzBruhat.SchwartzPos) := by
  refine ⟨_root_.SchwartzBruhat.SchwartzPos.continuous_leftTranslate,
    fun hK ↦ ExpDecaySchwartz.equicontinuous_leftTranslateCLM_compact hK,
    ExpDecaySchwartz.subspaceEntire_eq_inf,
    ExpDecaySchwartz.subspaceSE_map_invSymmCLE,
    ⟨ExpDecaySchwartz.invSymmSEEquivCheckSE⟩,
    ExpDecaySchwartz.subspaceEntire_ne_bot,
    ExpDecaySchwartz.subspaceEntire_lt_subspaceSE,
    ExpDecaySchwartz.subspaceEntire_lt_subspaceCheckSE,
    ExpDecaySchwartz.subspaceSE_lt_top,
    ExpDecaySchwartz.subspaceCheckSE_lt_top, ?_⟩
  rw [ExpDecaySchwartz.subspaceEntire_def]
  exact ExpDecaySchwartz.dense_subspaceInSchwartzPos (Set.mem_univ (0 : ℝ))

/-! ### 5. Mellin isomorphism, equivariance, and non-vacuity on vertical strips -/

/-- Complete Mellin isomorphism synthesis on every nonempty open convex strip `I ⊆ ℝ`:
topological `ℂ`-linear equivalences `mellinSchwartzBergmanCLE` and `expSchwartzPosMellinCLE` onto
`Complex.SchwartzBergmanSpace I`, exact integral agreement with `MeasureTheory.mellin` and
`MeasureTheory.mellinInv`, and nuclear/Montel/barrelled strong-dual reflexivity of
`Complex.SchwartzBergmanSpace I`. -/
theorem mellinSchwartzBergman_openInterval_synthesis {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    let e := mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne
    let ePos := expSchwartzPosMellinCLE I hI_open hI_conv hI_ne
    (∀ (f : ExpDecaySchwartz I) {s : ℂ}, s ∈ Complex.verticalStripSet I →
      e f s = _root_.mellin (rPosExtendZero f) s) ∧
      (∀ (ϕ : Complex.SchwartzBergmanSpace I) {a : ℝ}, a ∈ I → ∀ (t : ℝ≥0ˣ),
        e.symm ϕ t = _root_.mellinInv a ϕ ((t : ℝ≥0) : ℝ)) ∧
      (∀ (g : _root_.SchwartzBruhat.ExpSchwartzPos I) {s : ℂ},
        s ∈ Complex.verticalStripSet I → ePos g s = _root_.mellin (rPosExtendZero g) s) ∧
      (∀ (ϕ : Complex.SchwartzBergmanSpace I) {a : ℝ}, a ∈ I → ∀ (t : ℝ≥0ˣ),
        ePos.symm ϕ t = _root_.mellinInv a ϕ ((t : ℝ≥0) : ℝ)) ∧
      IsNuclearSpace ℂ (Complex.SchwartzBergmanSpace I) ∧
      MontelSpace ℂ (Complex.SchwartzBergmanSpace I) ∧
      BarrelledSpace ℂ (Complex.SchwartzBergmanSpace I) ∧
      CompleteSpace (StrongDual ℂ (Complex.SchwartzBergmanSpace I)) ∧
      IsNuclearSpace ℂ (StrongDual ℂ (Complex.SchwartzBergmanSpace I)) ∧
      MontelSpace ℂ (StrongDual ℂ (Complex.SchwartzBergmanSpace I)) ∧
      Nonempty (Complex.SchwartzBergmanSpace I ≃L[ℂ]
        StrongDual ℂ (StrongDual ℂ (Complex.SchwartzBergmanSpace I))) :=
  ⟨fun f _ hs ↦ mellinSchwartzBergmanCLE_eq_mellin hI_open hI_conv hI_ne f hs,
    fun ϕ _ ha t ↦ mellinSchwartzBergmanCLE_symm_eq_mellinInv hI_open hI_conv hI_ne ϕ ha t,
    fun g _ hs ↦ expSchwartzPosMellinCLE_apply_eq_mellin hI_open hI_conv hI_ne g hs,
    fun ϕ _ ha t ↦ expSchwartzPosMellinCLE_symm_apply hI_open hI_conv hI_ne ϕ ha t,
    Complex.SchwartzBergmanSpace.isNuclearSpace hI_open hI_conv hI_ne,
    Complex.SchwartzBergmanSpace.montelSpace hI_open hI_conv hI_ne,
    Complex.SchwartzBergmanSpace.barrelledSpace hI_open,
    Complex.SchwartzBergmanSpace.strongDual_completeSpace hI_open,
    Complex.SchwartzBergmanSpace.strongDual_isNuclearSpace hI_open hI_conv hI_ne,
    Complex.SchwartzBergmanSpace.strongDual_montelSpace hI_open hI_conv hI_ne,
    ⟨Complex.SchwartzBergmanSpace.doubleDualCLE hI_open hI_conv hI_ne⟩⟩

/-- Equivariance, vertical-slice Fourier, and nested-strip restriction compatibility for
`mellinSchwartzBergmanCLE`: left translation intertwines with `mulCpowCLM`, vertical lines equal
Fourier transforms of `weightSchwartz`, and restrictions commute with injective strip
restrictions. -/
theorem mellinSchwartzBergman_equivariance_and_slices {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conv : Convex ℝ I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conv : Convex ℝ I₂) (hI₂_ne : I₂.Nonempty)
    (hsub : I₁ ⊆ I₂) :
    (∀ (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I₂),
      mellinSchwartzBergmanCLE I₂ hI₂_open hI₂_conv hI₂_ne
          (ExpDecaySchwartz.leftTranslateCLM t₀ f) =
        Complex.SchwartzBergmanSpace.mulCpowCLM I₂ t₀
          (mellinSchwartzBergmanCLE I₂ hI₂_open hI₂_conv hI₂_ne f)) ∧
      (∀ (a : I₂) (f : ExpDecaySchwartz I₂) (y : ℝ),
        Complex.SchwartzBergmanSpace.verticalSliceCLM hI₂_open a.2
            (mellinSchwartzBergmanCLE I₂ hI₂_open hI₂_conv hI₂_ne f) y =
          𝓕 (ExpDecaySchwartz.weightSchwartz a f) (-y / (2 * Real.pi))) ∧
      (∀ (f : ExpDecaySchwartz I₂),
        mellinSchwartzBergmanCLE I₁ hI₁_open hI₁_conv hI₁_ne
            (ExpDecaySchwartz.restrictCLM hsub f) =
          Complex.SchwartzBergmanSpace.restrictCLM hsub
            (mellinSchwartzBergmanCLE I₂ hI₂_open hI₂_conv hI₂_ne f)) ∧
      Function.Injective (Complex.SchwartzBergmanSpace.restrictCLM hsub) :=
  ⟨fun t₀ f ↦ mellinSchwartzBergmanCLE_leftTranslate hI₂_open hI₂_conv hI₂_ne t₀ f,
    fun a f y ↦ verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourier
      hI₂_open hI₂_conv hI₂_ne a f y,
    fun f ↦ mellinSchwartzBergmanCLE_comp_restrictCLM
      hI₁_open hI₁_conv hI₁_ne hI₂_open hI₂_conv hI₂_ne hsub f,
    restrictCLM_schwartzBergman_injective_of_mellin
      hI₁_open hI₁_conv hI₁_ne hI₂_open hI₂_conv hI₂_ne hsub⟩

/-- Joint intended-domain non-vacuity and sharpness on any nonempty open convex strip `I ⊆ ℝ`:
the logarithmic Gaussian `logGaussian I` maps explicitly and nonvanishingly onto
`s ↦ √π * exp (s^2 / 4)` throughout `Complex.verticalStripSet I`, while the constant function `1`
fails membership in `ExpDecaySchwartz I`, `AnalyticRapidDecay I`, and
`Complex.SchwartzBergmanSpace I`. -/
theorem mellinSchwartzBergman_nonvacuity_and_sharpness {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    (∀ {s : ℂ}, s ∈ Complex.verticalStripSet I →
      mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (logGaussian I) s =
        (√Real.pi : ℂ) * Complex.exp (s ^ 2 / 4)) ∧
      mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (logGaussian I) ≠ 0 ∧
      (¬ ∃ f : ExpDecaySchwartz I, ∀ t : ℝ≥0ˣ, f t = 1) ∧
      (¬ ∃ F : AnalyticRapidDecay I, ∀ s : verticalStrip I, F s = 1) ∧
      ¬ Complex.SchwartzBergmanSpace.IsUniformlySchwartzOnStrip I (fun _ : ℂ ↦ (1 : ℂ)) := by
  have hne_mellin : mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (logGaussian I) ≠ 0 := by
    let a : ℝ := hI_ne.some
    have ha : a ∈ I := hI_ne.some_mem
    have ha_mem : (a : ℂ) ∈ Complex.verticalStripSet I := by simpa using ha
    intro h0
    have hpt := congrArg (fun ϕ : Complex.SchwartzBergmanSpace I ↦ ϕ (a : ℂ)) h0
    rw [mellinSchwartzBergmanCLE_logGaussian_apply (I := I) hI_open hI_conv hI_ne ha_mem,
      Complex.SchwartzBergmanSpace.zero_apply] at hpt
    have hpi : (√Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    exact (mul_ne_zero hpi (Complex.exp_ne_zero _)) hpt
  exact ⟨fun {s} hs ↦ mellinSchwartzBergmanCLE_logGaussian_apply hI_open hI_conv hI_ne hs,
    hne_mellin,
    not_exists_const_one_mem_expDecaySchwartz hI_ne,
    not_exists_const_one_mem_analyticRapidDecay hI_ne,
    Complex.SchwartzBergmanSpace.not_isUniformlySchwartzOnStrip_const_one hI_ne⟩

end PaperLib.HarmonicAnalysis.SchwartzBruhat
