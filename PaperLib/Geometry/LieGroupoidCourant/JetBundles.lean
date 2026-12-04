module

public import PaperLib.Geometry.Manifold.JetBundle.FirstOrder
public import PaperLib.Geometry.Manifold.WhitneyTopology.JetSpace
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Distribution.Levi
public import TauCeti.Topology.VectorBundle.Pullback

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Smooth First-Jet Manifolds, Cartan Contact Forms, Jet Actions, and Differential Invariants

Covariant post-composition functoriality on the higher-order total jet space $J^r(M, N)$
(`Manifold.JetSpace`), smooth first-order jet manifolds $J^1(M, N)$ between smooth real
manifolds, the Cartan contact operator and Cartan contact distribution, the holonomicity
characterization of prolonged sections, non-integrability of the Cartan distribution on
$J^1(\mathbb{R}, \mathbb{R})$, prolonged diffeomorphism actions on `Manifold.JetSpace`, and
differential invariants of prolonged group and pseudogroup actions exemplified by Euclidean
curvature on second-order jets of planar graphs. All declarations are proved under standard Lean
axioms.

## Main declarations

- `Manifold.JetSpace.postcomp`, `Manifold.jetSource_postcomp`, `Manifold.jetTarget_postcomp`,
  `Manifold.postcomp_jetExt`, `Manifold.postcomp_id`, `Manifold.postcomp_comp`,
  `Manifold.jetTrunc_postcomp`.
- `Manifold.firstJetModel`, `Manifold.FirstJetFiber`, `Manifold.FirstJetManifold`,
  `Manifold.firstJetMk`, `Manifold.firstJetSrc`, `Manifold.firstJetTgt`, `Manifold.firstJetLin`,
  `Manifold.contMDiff_firstJetSrc`, `Manifold.contMDiff_firstJetTgt`,
  `Manifold.isSubmersion_firstJetSrc`, `Manifold.isSubmersion_firstJetTgt`,
  `Manifold.firstJetProlong`, `Manifold.firstJetManifoldVectorSpaceDiffeomorph`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_apply`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_proj`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_val`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_deriv`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_symm_apply`,
  `Manifold.firstJetSrc_firstJetManifoldVectorSpaceDiffeomorph_symm`,
  `Manifold.firstJetTgt_firstJetManifoldVectorSpaceDiffeomorph_symm`,
  `Manifold.firstJetLin_firstJetManifoldVectorSpaceDiffeomorph_symm`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_firstJetProlong`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_symm_firstJetExt`,
  `Manifold.firstJetEquivJetSpaceOne`, `Manifold.jetSource_firstJetEquivJetSpaceOne`,
  `Manifold.jetTarget_firstJetEquivJetSpaceOne`, `Manifold.firstJetEquivJetSpaceOne_symm_jetExt`,
  `Manifold.firstJetEquivJetSpaceOne_firstJetProlong`.
- `Manifold.cartanContactAt`, `Manifold.cartanDistribution`, `Manifold.mem_cartanDistribution_iff`,
  `Manifold.mfderiv_firstJetProlong_mem_cartanDistribution`,
  `Manifold.isHolonomicSection_iff_eq_firstJetProlong`, `Manifold.cartanOneForm`,
  `Manifold.ker_cartanOneForm`, `Manifold.firstJetRealDiffeomorph`,
  `Manifold.firstJetRealDiffeomorph_apply`, `Manifold.firstJetRealDiffeomorph_fst`,
  `Manifold.firstJetRealDiffeomorph_snd_fst`, `Manifold.firstJetRealDiffeomorph_snd_snd`,
  `Manifold.firstJetRealDiffeomorph_symm_apply`,
  `Manifold.firstJetSrc_firstJetRealDiffeomorph_symm`,
  `Manifold.firstJetTgt_firstJetRealDiffeomorph_symm`,
  `Manifold.firstJetLin_firstJetRealDiffeomorph_symm`,
  `Manifold.isContMDiffDistribution_cartanDistribution_real`,
  `Manifold.distributionLeviForm_cartanDistribution_real_ne_zero`,
  `Manifold.not_isInvolutiveDistribution_cartanDistribution_real`.
- `Manifold.JetSpace.diffeomorphAction`, `Manifold.jetSource_diffeomorphAction`,
  `Manifold.jetTarget_diffeomorphAction`, `Manifold.diffeomorphAction_refl`,
  `Manifold.diffeomorphAction_trans`, `Manifold.diffeomorphAction_symm`,
  `Manifold.diffeomorphAction_jetExt`, `Manifold.jetTrunc_diffeomorphAction`,
  `Manifold.IsDifferentialInvariant`, `Manifold.IsLocalDifferentialInvariantOn`,
  `Manifold.planarGraphCurvature`, `Manifold.PlanarTranslation`, `Manifold.PlanarJet2`,
  `Manifold.isDifferentialInvariant_planarJet2Curvature`,
  `Manifold.planarGraphCurvature_translate_graph`, `Manifold.planarRotationDom`,
  `Manifold.planarRotationJet2`, `Manifold.isLocalDifferentialInvariantOn_planarGraphCurvature`,
  `Manifold.planarGraphCurvature_rotated_graph`, `Manifold.planarGraphCurvature_zero`,
  `Manifold.planarGraphCurvature_unit_parabola`,
  `Manifold.not_isLocalDifferentialInvariantOn_secondDeriv`.

## Source correspondence

- `\label{sec:lgc-jet-bundles}`: module overview.
- `\label{prop:lgc-jet-postcomp}`: `Manifold.JetSpace.postcomp`,
  `Manifold.jetSource_postcomp`, `Manifold.jetTarget_postcomp`, `Manifold.postcomp_jetExt`,
  `Manifold.postcomp_id`, `Manifold.postcomp_comp`, `Manifold.jetTrunc_postcomp`.
- `\label{def:lgc-first-jet-manifold}`: `Manifold.FirstJetManifold`, `Manifold.firstJetSrc`,
  `Manifold.firstJetTgt`, `Manifold.firstJetLin`.
- `\label{thm:lgc-first-jet-manifold-submersions}`: `Manifold.contMDiff_firstJetSrc`,
  `Manifold.contMDiff_firstJetTgt`, `Manifold.isSubmersion_firstJetSrc`,
  `Manifold.isSubmersion_firstJetTgt`, `Manifold.firstJetManifoldVectorSpaceDiffeomorph`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_apply`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_proj`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_val`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_deriv`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_symm_apply`,
  `Manifold.firstJetSrc_firstJetManifoldVectorSpaceDiffeomorph_symm`,
  `Manifold.firstJetTgt_firstJetManifoldVectorSpaceDiffeomorph_symm`,
  `Manifold.firstJetLin_firstJetManifoldVectorSpaceDiffeomorph_symm`.
- `\label{thm:lgc-first-jet-prolongation}`: `Manifold.firstJetProlong`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_firstJetProlong`,
  `Manifold.firstJetManifoldVectorSpaceDiffeomorph_symm_firstJetExt`.
- `\label{thm:lgc-first-jet-total-jet-equiv}`: `Manifold.exists_contMDiff_eq_and_mfderiv_eq`,
  `Manifold.hasSameJetAt_one_iff_firstJetProlong_eq`, `Manifold.firstJetEquivJetSpaceOne`,
  `Manifold.jetSource_firstJetEquivJetSpaceOne`, `Manifold.jetTarget_firstJetEquivJetSpaceOne`,
  `Manifold.firstJetEquivJetSpaceOne_symm_jetExt`,
  `Manifold.firstJetEquivJetSpaceOne_firstJetProlong`.
- `\label{def:lgc-cartan-contact}`: `Manifold.cartanContactAt`, `Manifold.cartanDistribution`,
  `Manifold.cartanOneForm`, `Manifold.ker_cartanOneForm`.
- `\label{thm:lgc-holonomicity}`: `Manifold.mfderiv_firstJetProlong_mem_cartanDistribution`,
  `Manifold.isHolonomicSection_iff_eq_firstJetProlong`.
- `\label{thm:lgc-cartan-non-involutive}`: `Manifold.firstJetRealDiffeomorph`,
  `Manifold.firstJetRealDiffeomorph_apply`, `Manifold.firstJetRealDiffeomorph_fst`,
  `Manifold.firstJetRealDiffeomorph_snd_fst`, `Manifold.firstJetRealDiffeomorph_snd_snd`,
  `Manifold.firstJetRealDiffeomorph_symm_apply`,
  `Manifold.firstJetSrc_firstJetRealDiffeomorph_symm`,
  `Manifold.firstJetTgt_firstJetRealDiffeomorph_symm`,
  `Manifold.firstJetLin_firstJetRealDiffeomorph_symm`,
  `Manifold.isContMDiffDistribution_cartanDistribution_real`,
  `Manifold.distributionLeviForm_cartanDistribution_real_ne_zero`,
  `Manifold.not_isInvolutiveDistribution_cartanDistribution_real`.
- `\label{def:lgc-diffeomorph-prolongation}`: `Manifold.JetSpace.diffeomorphAction`,
  `Manifold.jetSource_diffeomorphAction`, `Manifold.jetTarget_diffeomorphAction`,
  `Manifold.diffeomorphAction_refl`, `Manifold.diffeomorphAction_trans`,
  `Manifold.diffeomorphAction_symm`, `Manifold.diffeomorphAction_jetExt`,
  `Manifold.jetTrunc_diffeomorphAction`.
- `\label{def:lgc-differential-invariant}`: `Manifold.IsDifferentialInvariant`,
  `Manifold.IsLocalDifferentialInvariantOn`.
- `\label{thm:lgc-planar-curvature-invariant}`: `Manifold.planarGraphCurvature`,
  `Manifold.isDifferentialInvariant_planarJet2Curvature`,
  `Manifold.planarGraphCurvature_translate_graph`,
  `Manifold.isLocalDifferentialInvariantOn_planarGraphCurvature`,
  `Manifold.planarGraphCurvature_rotated_graph`,
  `Manifold.not_isLocalDifferentialInvariantOn_secondDeriv`.
-/

public section

open Bundle Filter Function Module Set Topology
open scoped Bundle ContDiff Manifold Topology

namespace Manifold

/-! ### Post-composition functoriality on higher-order jet spaces -/

section JetPostcomposition

variable {EM HM EN HN EP HP : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]

namespace JetSpace

variable {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {IP : ModelWithCorners ℝ EP HP} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]
  [TopologicalSpace P] [ChartedSpace HP P]

/-- Post-composition functoriality $J^r(M, g) : J^r(M, N) \to J^r(M, P)$ induced by a smooth map
`g : C^∞⟮IN, N; IP, P⟯`, sending $j_x^r f$ to $j_x^r (g \circ f)$. -/
noncomputable def postcomp {r : ℕ} (g : C^∞⟮IN, N; IP, P⟯)
    (q : JetSpace IM IN M N r) : JetSpace IM IP M P r :=
  ⟨q.1, Quotient.lift (fun f : C^∞⟮IM, M; IN, N⟯ ↦ jetAt IM IP r q.1 (g.comp f))
    (fun f₁ f₂ hf ↦ jetAt_eq_iff.mpr <| by
      rw [show (g.comp f₁ : M → P) = g ∘ f₁ from funext (g.comp_apply f₁),
        show (g.comp f₂ : M → P) = g ∘ f₂ from funext (g.comp_apply f₂)]
      exact HasSameJetAt.comp (I₁ := IM) (I₂ := IN) (I₃ := IP)
        f₁.contMDiff f₂.contMDiff g.contMDiff g.contMDiff hf
        (hasSameJetAt_refl (IM := IN) (IN := IP) r (f₁ q.1) g)) q.2⟩

end JetSpace

section PostcompLemmas

variable {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {IP : ModelWithCorners ℝ EP HP} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]
  [TopologicalSpace P] [ChartedSpace HP P]

@[simp, grind =]
theorem jetSource_postcomp {r : ℕ} (g : C^∞⟮IN, N; IP, P⟯) (q : JetSpace IM IN M N r) :
    jetSource (JetSpace.postcomp g q) = jetSource q := by rfl

@[simp, grind =]
theorem jetTarget_postcomp [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
    [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [T2Space P]
    {r : ℕ} (g : C^∞⟮IN, N; IP, P⟯) (q : JetSpace IM IN M N r) :
    jetTarget (JetSpace.postcomp g q) = g (jetTarget q) := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  rfl

@[simp, grind =]
theorem postcomp_jetExt (r : ℕ) (g : C^∞⟮IN, N; IP, P⟯) (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    JetSpace.postcomp g (jetExt IM IN r f x) = jetExt IM IP r (g.comp f) x := by rfl

@[simp, grind =]
theorem postcomp_id {r : ℕ} (q : JetSpace IM IN M N r) :
    JetSpace.postcomp (ContMDiffMap.id : C^∞⟮IN, N; IN, N⟯) q = q := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  exact congrArg (fun φ ↦ jetExt IM IN r φ x) (ContMDiffMap.ext fun _ ↦ rfl)

theorem postcomp_comp {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {r : ℕ} (h : C^∞⟮IP, P; IQ, Q⟯) (g : C^∞⟮IN, N; IP, P⟯) (q : JetSpace IM IN M N r) :
    JetSpace.postcomp h (JetSpace.postcomp g q) = JetSpace.postcomp (h.comp g) q := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  rfl

@[simp, grind =]
theorem jetTrunc_postcomp {r s : ℕ} (hrs : s ≤ r) (g : C^∞⟮IN, N; IP, P⟯)
    (q : JetSpace IM IN M N r) :
    jetTrunc hrs (JetSpace.postcomp g q) = JetSpace.postcomp g (jetTrunc hrs q) := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  rfl

end PostcompLemmas

end JetPostcomposition

/-! ### Smooth first-jet manifold $J^1(M, N)$ and canonical equivalences -/

section FirstJetManifold

variable {EM HM EN HN : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]

/-- Model with corners `(IM.prod IN).prod 𝓘(ℝ, EM →L[ℝ] EN)` of `FirstJetManifold IM IN M N`. -/
noncomputable abbrev firstJetModel (IM : ModelWithCorners ℝ EM HM) (IN : ModelWithCorners ℝ EN HN) :
    ModelWithCorners ℝ ((EM × EN) × (EM →L[ℝ] EN))
      (ModelProd (ModelProd HM HN) (EM →L[ℝ] EN)) :=
  (IM.prod IN).prod 𝓘(ℝ, EM →L[ℝ] EN)

/-- Fibre over `(x, y) ∈ M × N` of $\mathrm{Hom}(\mathrm{pr}_1^* TM, \mathrm{pr}_2^* TN)$. -/
abbrev FirstJetFiber (IM : ModelWithCorners ℝ EM HM) (IN : ModelWithCorners ℝ EN HN)
    (M N : Type*) [TopologicalSpace M] [ChartedSpace HM M]
    [TopologicalSpace N] [ChartedSpace HN N] (p : M × N) : Type _ :=
  (((ContMDiffMap.fst : C^∞⟮IM.prod IN, M × N; IM, M⟯) : M × N → M) *ᵖ
      (TangentSpace IM)) p →L[ℝ]
    (((ContMDiffMap.snd : C^∞⟮IM.prod IN, M × N; IN, N⟯) : M × N → N) *ᵖ
      (TangentSpace IN)) p

/-- The smooth 1-jet manifold $J^1(M, N)$, realized as the total space of the smooth homomorphism
vector bundle $\mathrm{Hom}(\mathrm{pr}_1^* TM, \mathrm{pr}_2^* TN)$ over $M \times N$. -/
abbrev FirstJetManifold (IM : ModelWithCorners ℝ EM HM) (IN : ModelWithCorners ℝ EN HN)
    (M N : Type*) [TopologicalSpace M] [ChartedSpace HM M]
    [TopologicalSpace N] [ChartedSpace HN N] : Type _ :=
  Bundle.TotalSpace (EM →L[ℝ] EN) (FirstJetFiber IM IN M N)

section AccessorsAndSubmersions

variable {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]

/-- Construct a point of `FirstJetManifold IM IN M N` from `(x, y, L)`. -/
@[expose] def firstJetMk (x : M) (y : N) (L : TangentSpace IM x →L[ℝ] TangentSpace IN y) :
    FirstJetManifold IM IN M N :=
  Bundle.TotalSpace.mk' (EM →L[ℝ] EN) (E := FirstJetFiber IM IN M N) (x, y) L

/-- Smooth source projection $\alpha : J^1(M, N) \to M$. -/
@[expose] def firstJetSrc (q : FirstJetManifold IM IN M N) : M := q.proj.1

theorem firstJetSrc_def (q : FirstJetManifold IM IN M N) : firstJetSrc q = q.proj.1 := rfl

/-- Smooth target projection $\beta : J^1(M, N) \to N$. -/
@[expose] def firstJetTgt (q : FirstJetManifold IM IN M N) : N := q.proj.2

theorem firstJetTgt_def (q : FirstJetManifold IM IN M N) : firstJetTgt q = q.proj.2 := rfl

/-- Continuous linear map component $L \in \mathrm{Hom}(T_{\alpha(q)} M, T_{\beta(q)} N)$ of a
1-jet $q \in J^1(M, N)$. -/
@[expose] def firstJetLin (q : FirstJetManifold IM IN M N) :
    TangentSpace IM (firstJetSrc q) →L[ℝ] TangentSpace IN (firstJetTgt q) := q.2

theorem firstJetLin_def (q : FirstJetManifold IM IN M N) : firstJetLin q = q.2 := rfl

@[simp, grind =] theorem firstJetSrc_mk (x : M) (y : N)
    (L : TangentSpace IM x →L[ℝ] TangentSpace IN y) :
    firstJetSrc (firstJetMk x y L) = x := rfl

@[simp, grind =] theorem firstJetTgt_mk (x : M) (y : N)
    (L : TangentSpace IM x →L[ℝ] TangentSpace IN y) :
    firstJetTgt (firstJetMk x y L) = y := rfl

@[simp, grind =] theorem firstJetLin_mk (x : M) (y : N)
    (L : TangentSpace IM x →L[ℝ] TangentSpace IN y) :
    firstJetLin (firstJetMk x y L) = L := rfl

/-- Extensionality for points of `FirstJetManifold` sharing the same source and target points. -/
theorem firstJetManifold_ext {q₁ q₂ : FirstJetManifold IM IN M N}
    (hsrc : firstJetSrc q₁ = firstJetSrc q₂) (htgt : firstJetTgt q₁ = firstJetTgt q₂)
    (hlin : (firstJetLin q₁ : EM →L[ℝ] EN) = (firstJetLin q₂ : EM →L[ℝ] EN)) :
    q₁ = q₂ := by
  rcases q₁ with ⟨⟨x₁, y₁⟩, L₁⟩; rcases q₂ with ⟨⟨x₂, y₂⟩, L₂⟩
  change x₁ = x₂ at hsrc; change y₁ = y₂ at htgt; subst hsrc htgt
  exact congrArg (Bundle.TotalSpace.mk' (EM →L[ℝ] EN) (x₁, y₁)) hlin

/-- The source projection `firstJetSrc : FirstJetManifold IM IN M N → M` is `C^∞`. -/
theorem contMDiff_firstJetSrc [IsManifold IM ∞ M] [IsManifold IN ∞ N] :
    ContMDiff (firstJetModel IM IN) IM ∞ (firstJetSrc : FirstJetManifold IM IN M N → M) :=
  contMDiff_fst.comp (Bundle.contMDiff_proj (FirstJetFiber IM IN M N))

/-- The target projection `firstJetTgt : FirstJetManifold IM IN M N → N` is `C^∞`. -/
theorem contMDiff_firstJetTgt [IsManifold IM ∞ M] [IsManifold IN ∞ N] :
    ContMDiff (firstJetModel IM IN) IN ∞ (firstJetTgt : FirstJetManifold IM IN M N → N) :=
  contMDiff_snd.comp (Bundle.contMDiff_proj (FirstJetFiber IM IN M N))

private def srcModelEquiv :
    ((EM × EN) × (EM →L[ℝ] EN)) ≃L[ℝ] EM × (EN × (EM →L[ℝ] EN)) where
  toFun p := (p.1.1, (p.1.2, p.2)); invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def tgtModelEquiv :
    ((EM × EN) × (EM →L[ℝ] EN)) ≃L[ℝ] EN × (EM × (EM →L[ℝ] EN)) where
  toFun p := (p.1.2, (p.1.1, p.2)); invFun p := ((p.2.1, p.1), p.2.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The source projection $\alpha : J^1(M, N) \to M$ is a smooth submersion. -/
theorem isSubmersion_firstJetSrc [IsManifold IM ∞ M] [IsManifold IN ∞ N] :
    IsSubmersion (firstJetModel IM IN) IM ∞ (firstJetSrc : FirstJetManifold IM IN M N → M) := by
  have hcomp : IsSubmersionOfComplement (EN × (EM →L[ℝ] EN)) (firstJetModel IM IN) IM ∞
      (firstJetSrc : FirstJetManifold IM IN M N → M) :=
    isSubmersionOfComplement_iff.mpr fun q ↦ .mk_of_continuousAt
      contMDiff_firstJetSrc.continuous.continuousAt srcModelEquiv (chartAt _ q)
      (chartAt HM (firstJetSrc q)) (mem_chart_source _ q) (mem_chart_source HM (firstJetSrc q))
      (IsManifold.chart_mem_maximalAtlas q) (IsManifold.chart_mem_maximalAtlas (firstJetSrc q))
      fun y hy ↦ by
        rw [← extChartAt, ← extChartAt] at *
        have hy_base := Bundle.fst_mem_extChartAt_target q hy
        have hproj := Bundle.proj_extChartAt_symm (IB := IM.prod IN) q hy
        rw [extChartAt_prod] at hy_base hproj
        simp only [Function.comp_apply, firstJetSrc, hproj, PartialEquiv.prod_symm,
          PartialEquiv.prod_coe, srcModelEquiv]
        exact (extChartAt IM q.proj.1).right_inv hy_base.1
  exact hcomp.isSubmersion

/-- The target projection $\beta : J^1(M, N) \to N$ is a smooth submersion. -/
theorem isSubmersion_firstJetTgt [IsManifold IM ∞ M] [IsManifold IN ∞ N] :
    IsSubmersion (firstJetModel IM IN) IN ∞ (firstJetTgt : FirstJetManifold IM IN M N → N) := by
  have hcomp : IsSubmersionOfComplement (EM × (EM →L[ℝ] EN)) (firstJetModel IM IN) IN ∞
      (firstJetTgt : FirstJetManifold IM IN M N → N) :=
    isSubmersionOfComplement_iff.mpr fun q ↦ .mk_of_continuousAt
      contMDiff_firstJetTgt.continuous.continuousAt tgtModelEquiv (chartAt _ q)
      (chartAt HN (firstJetTgt q)) (mem_chart_source _ q) (mem_chart_source HN (firstJetTgt q))
      (IsManifold.chart_mem_maximalAtlas q) (IsManifold.chart_mem_maximalAtlas (firstJetTgt q))
      fun y hy ↦ by
        rw [← extChartAt, ← extChartAt] at *
        have hy_base := Bundle.fst_mem_extChartAt_target q hy
        have hproj := Bundle.proj_extChartAt_symm (IB := IM.prod IN) q hy
        rw [extChartAt_prod] at hy_base hproj
        simp only [Function.comp_apply, firstJetTgt, hproj, PartialEquiv.prod_symm,
          PartialEquiv.prod_coe, tgtModelEquiv]
        exact (extChartAt IN q.proj.2).right_inv hy_base.2
  exact hcomp.isSubmersion

/-- Smooth 1-jet prolongation $j^1 f : C^\infty(M, N)$ sending $x \mapsto (x, f(x), df_x)$. -/
@[expose] noncomputable def firstJetProlong [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    (f : C^∞⟮IM, M; IN, N⟯) : C^∞⟮IM, M; firstJetModel IM IN, FirstJetManifold IM IN M N⟯ :=
  ⟨fun x ↦ firstJetMk x (f x) (mfderiv IM IN f x), fun x₀ ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id.prodMk (f.contMDiff x₀),
      (ContMDiffAt.mfderiv_const (f.contMDiff x₀) (by simp)).congr_of_eventuallyEq ?_⟩
    have hU := (trivializationAt EM (TangentSpace IM) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EM (TangentSpace IM) x₀)
    have hV := (f.contMDiff x₀).continuousAt.preimage_mem_nhds
      ((trivializationAt EN (TangentSpace IN) (f x₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt EN (TangentSpace IN) (f x₀)))
    filter_upwards [hU, hV] with x hxU hxV
    exact ContinuousLinearMap.inCoordinates_pullback_of_mem
      (ContMDiffMap.fst : C^∞⟮IM.prod IN, M × N; IM, M⟯)
      (ContMDiffMap.snd : C^∞⟮IM.prod IN, M × N; IN, N⟯)
      (x₀, f x₀) (x, f x) (mfderiv IM IN f x) hxU hxV⟩

@[grind =] theorem firstJetProlong_apply [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    firstJetProlong f x = firstJetMk x (f x) (mfderiv IM IN f x) := rfl

@[simp, grind =] theorem firstJetSrc_firstJetProlong [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) : firstJetSrc (firstJetProlong f x) = x := rfl

@[simp, grind =] theorem firstJetTgt_firstJetProlong [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) : firstJetTgt (firstJetProlong f x) = f x := rfl

@[simp, grind =] theorem firstJetLin_firstJetProlong [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    firstJetLin (firstJetProlong f x) = mfderiv IM IN f x := rfl

end AccessorsAndSubmersions

/-! ### Compatibility with `Manifold.FirstJetSpace` and `Manifold.JetSpace` at order 1 -/

section VectorTargetAndJetSpaceEquiv

variable {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]

private theorem firstJetBundle_trivial_coordChange_apply [IsManifold IM ∞ M]
    {i j y : M} (hy : y ∈ (chartAt HM j).source) (v : EN × (EM →L[ℝ] EN)) :
    TauCeti.FirstJetBundle.coordChange IM EN (Bundle.Trivial M EN) i j y v =
      (v.1, v.2.comp (tangentCoordChange IM j i y)) := by
  have hy' : y ∈ (extChartAt IM j).source := by rwa [extChartAt_source]
  have hfib : TauCeti.FirstJetBundle.fiberCoordChange IM EN (Bundle.Trivial M EN) i j =
      fun _ ↦ ContinuousLinearMap.id ℝ EN :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp [TauCeti.FirstJetBundle.fiberCoordChange_apply]
  have hder : fderivWithin ℝ
      (TauCeti.FirstJetBundle.fiberCoordChange IM EN (Bundle.Trivial M EN) i j)
      (Set.range IM) (extChartAt IM j y) = 0 := by
    rw [hfib]
    exact (hasFDerivWithinAt_const (ContinuousLinearMap.id ℝ EN) _ _).fderivWithin
      (IM.uniqueDiffOn _ (extChartAt_target_subset_range j ((extChartAt IM j).map_source hy')))
  rw [TauCeti.FirstJetBundle.coordChange_apply, hder]
  exact Prod.ext (by simp) (ContinuousLinearMap.ext fun _ ↦ by simp)

/-- When the target manifold is a normed vector space `(EN, 𝓘(ℝ, EN))`, `FirstJetManifold` is
smoothly diffeomorphic to `Manifold.FirstJetSpace IM EN M` (`TauCeti.FirstJetBundle` of the trivial
bundle). -/
noncomputable def firstJetManifoldVectorSpaceDiffeomorph [IsManifold IM ∞ M] :
    FirstJetManifold IM 𝓘(ℝ, EN) M EN ≃ₘ^∞⟮firstJetModel IM 𝓘(ℝ, EN),
      IM.prod 𝓘(ℝ, EN × (EM →L[ℝ] EN))⟯ FirstJetSpace IM EN M where
  toFun q := Bundle.TotalSpace.mk' (EN × (EM →L[ℝ] EN)) (firstJetSrc q)
    (firstJetTgt q, @id (EM →L[ℝ] EN) (firstJetLin q))
  invFun j := firstJetMk j.proj j.2.1 j.2.2
  left_inv _ := firstJetManifold_ext rfl rfl rfl
  right_inv _ := rfl
  contMDiff_toFun q₀ := by
    have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    rw [Bundle.contMDiffAt_totalSpace_iff]
    have hid := (contMDiffAt_hom_bundle _).mp
      (contMDiffAt_id (I := firstJetModel IM 𝓘(ℝ, EN)) (n := ∞) (x := q₀))
    have htgt : ContMDiffAt (firstJetModel IM 𝓘(ℝ, EN)) 𝓘(ℝ, EN) ∞ firstJetTgt q₀ :=
      contMDiff_firstJetTgt q₀
    refine ⟨contMDiff_firstJetSrc q₀, (htgt.prodMk_space hid.2).congr_of_eventuallyEq ?_⟩
    filter_upwards [(contMDiff_firstJetSrc q₀).continuousAt.preimage_mem_nhds
      ((chartAt HM (firstJetSrc q₀)).open_source.mem_nhds (mem_chart_source HM _))] with q hq
    have hV : firstJetSrc q ∈ (trivializationAt EM (TangentSpace IM) (firstJetSrc q₀)).baseSet :=
      by simpa [TangentBundle.trivializationAt_baseSet] using hq
    have hpull := ContinuousLinearMap.inCoordinates_pullback_of_mem (F := EM) (G := EN)
      (ContMDiffMap.fst : C^∞⟮IM.prod 𝓘(ℝ, EN), M × EN; IM, M⟯)
      (ContMDiffMap.snd : C^∞⟮IM.prod 𝓘(ℝ, EN), M × EN; 𝓘(ℝ, EN), EN⟯)
      q₀.proj q.proj q.2 hV (by simp)
    let Lq : EM →L[ℝ] EN := firstJetLin q
    let jq : FirstJetSpace IM EN M :=
      Bundle.TotalSpace.mk' (EN × (EM →L[ℝ] EN)) (firstJetSrc q) (firstJetTgt q, Lq)
    refine ((TauCeti.FirstJetBundle.trivializationAt_apply_snd IM EN (firstJetSrc q₀) jq).trans
      (firstJetBundle_trivial_coordChange_apply (IM := IM) hq (firstJetTgt q, Lq))).trans
      (Prod.ext rfl (hpull.trans <| ContinuousLinearMap.ext fun v ↦ by
        dsimp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
        exact (congrArg (fun f : EN →L[ℝ] EN ↦ f _)
          (TangentBundle.continuousLinearMapAt_model_space _ _)).trans
          (congrArg Lq (congrArg (fun g : EM →L[ℝ] EM ↦ g v)
            (TangentBundle.symmL_trivializationAt_eq_core hq)))).symm)
  contMDiff_invFun j₀ := by
    have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    rw [contMDiffAt_hom_bundle]
    have hid := (Bundle.contMDiffAt_totalSpace_iff).mp
      (contMDiffAt_id (I := IM.prod 𝓘(ℝ, EN × (EM →L[ℝ] EN))) (n := ∞) (x := j₀))
    have hmem := (FiberBundle.continuous_proj (EN × (EM →L[ℝ] EN))
        (TauCeti.FirstJetBundle IM EN (Bundle.Trivial M EN))).continuousAt.preimage_mem_nhds
      ((chartAt HM j₀.proj).open_source.mem_nhds (mem_chart_source HM j₀.proj))
    have hval : ContMDiffAt (IM.prod 𝓘(ℝ, EN × (EM →L[ℝ] EN))) 𝓘(ℝ, EN) ∞
        (fun j : FirstJetSpace IM EN M ↦ j.2.1) j₀ := by
      refine (contDiff_fst.contMDiff.contMDiffAt.comp j₀ hid.2).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with j hj
      exact (congrArg Prod.fst ((TauCeti.FirstJetBundle.trivializationAt_apply_snd IM EN
        j₀.proj j).trans (firstJetBundle_trivial_coordChange_apply (IM := IM) hj j.2))).symm
    refine ⟨hid.1.prodMk hval,
      (contDiff_snd.contMDiff.contMDiffAt.comp j₀ hid.2).congr_of_eventuallyEq ?_⟩
    filter_upwards [hmem] with j hj
    have hV : j.proj ∈ (trivializationAt EM (TangentSpace IM) j₀.proj).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hj
    let vj₀ : EN × (EM →L[ℝ] EN) := j₀.2
    let vj : EN × (EM →L[ℝ] EN) := j.2
    let Lj : TangentSpace IM j.proj →L[ℝ] TangentSpace 𝓘(ℝ, EN) vj.1 := vj.2
    have hpull := ContinuousLinearMap.inCoordinates_pullback_of_mem (F := EM) (G := EN)
      (ContMDiffMap.fst : C^∞⟮IM.prod 𝓘(ℝ, EN), M × EN; IM, M⟯)
      (ContMDiffMap.snd : C^∞⟮IM.prod 𝓘(ℝ, EN), M × EN; 𝓘(ℝ, EN), EN⟯)
      (j₀.proj, vj₀.1) (j.proj, vj.1) Lj hV (by simp)
    refine hpull.trans ((ContinuousLinearMap.ext fun v ↦ ?_).trans
      (congrArg Prod.snd ((TauCeti.FirstJetBundle.trivializationAt_apply_snd IM EN
        j₀.proj j).trans (firstJetBundle_trivial_coordChange_apply (IM := IM) hj vj))).symm)
    dsimp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    exact (congrArg (fun f : EN →L[ℝ] EN ↦ f _)
      (TangentBundle.continuousLinearMapAt_model_space _ _)).trans
      (congrArg vj.2 (congrArg (fun g : EM →L[ℝ] EM ↦ g v)
        (TangentBundle.symmL_trivializationAt_eq_core hj)))

@[grind =]
theorem firstJetManifoldVectorSpaceDiffeomorph_apply [IsManifold IM ∞ M]
    (q : FirstJetManifold IM 𝓘(ℝ, EN) M EN) :
    firstJetManifoldVectorSpaceDiffeomorph q =
      Bundle.TotalSpace.mk' (EN × (EM →L[ℝ] EN)) (firstJetSrc q)
        (firstJetTgt q, (firstJetLin q : EM →L[ℝ] EN)) := by rfl

@[simp, grind =]
theorem firstJetManifoldVectorSpaceDiffeomorph_proj [IsManifold IM ∞ M]
    (q : FirstJetManifold IM 𝓘(ℝ, EN) M EN) :
    (firstJetManifoldVectorSpaceDiffeomorph q).proj = firstJetSrc q := by rfl

@[simp, grind =]
theorem firstJetManifoldVectorSpaceDiffeomorph_val [IsManifold IM ∞ M]
    (q : FirstJetManifold IM 𝓘(ℝ, EN) M EN) :
    (firstJetManifoldVectorSpaceDiffeomorph q).2.1 = firstJetTgt q := by rfl

@[grind =]
theorem firstJetManifoldVectorSpaceDiffeomorph_deriv [IsManifold IM ∞ M]
    (q : FirstJetManifold IM 𝓘(ℝ, EN) M EN) :
    (firstJetManifoldVectorSpaceDiffeomorph q).2.2 = (firstJetLin q : EM →L[ℝ] EN) := by rfl

@[grind =]
theorem firstJetManifoldVectorSpaceDiffeomorph_symm_apply [IsManifold IM ∞ M]
    (j : FirstJetSpace IM EN M) :
    firstJetManifoldVectorSpaceDiffeomorph.symm j = firstJetMk j.proj j.2.1 j.2.2 := by rfl

@[simp, grind =]
theorem firstJetSrc_firstJetManifoldVectorSpaceDiffeomorph_symm [IsManifold IM ∞ M]
    (j : FirstJetSpace IM EN M) :
    firstJetSrc (firstJetManifoldVectorSpaceDiffeomorph.symm j) = j.proj := by rfl

@[simp, grind =]
theorem firstJetTgt_firstJetManifoldVectorSpaceDiffeomorph_symm [IsManifold IM ∞ M]
    (j : FirstJetSpace IM EN M) :
    firstJetTgt (firstJetManifoldVectorSpaceDiffeomorph.symm j) = j.2.1 := by rfl

@[grind =]
theorem firstJetLin_firstJetManifoldVectorSpaceDiffeomorph_symm [IsManifold IM ∞ M]
    (j : FirstJetSpace IM EN M) :
    (firstJetLin (firstJetManifoldVectorSpaceDiffeomorph.symm j) : EM →L[ℝ] EN) = j.2.2 := by
  rfl

/-- On a boundaryless smooth manifold, `firstJetManifoldVectorSpaceDiffeomorph` intertwines
`firstJetProlong` with `Manifold.firstJetExt`. -/
@[simp]
theorem firstJetManifoldVectorSpaceDiffeomorph_firstJetProlong
    [IM.Boundaryless] [IsManifold IM ∞ M] [IsManifold IM 1 M]
    (f : C^∞⟮IM, M; 𝓘(ℝ, EN), EN⟯) (x : M) :
    firstJetManifoldVectorSpaceDiffeomorph (firstJetProlong f x) = firstJetExt IM EN f x :=
  Bundle.TotalSpace.ext (firstJetExt_proj IM EN f x).symm
    (heq_of_eq (Prod.ext (firstJetExt_val IM EN f x).symm
      (firstJetExt_deriv_eq_mfderiv (f.contMDiff.mdifferentiableAt (by simp))).symm))

/-- On a boundaryless smooth manifold, `firstJetManifoldVectorSpaceDiffeomorph.symm` carries
`Manifold.firstJetExt` back to `firstJetProlong`. -/
@[simp]
theorem firstJetManifoldVectorSpaceDiffeomorph_symm_firstJetExt
    [IM.Boundaryless] [IsManifold IM ∞ M] [IsManifold IM 1 M]
    (f : C^∞⟮IM, M; 𝓘(ℝ, EN), EN⟯) (x : M) :
    firstJetManifoldVectorSpaceDiffeomorph.symm (firstJetExt IM EN f x) =
      firstJetProlong f x := by
  rw [← firstJetManifoldVectorSpaceDiffeomorph_firstJetProlong f x]
  exact firstJetManifoldVectorSpaceDiffeomorph.symm_apply_apply (firstJetProlong f x)

private theorem mfderiv_eq_fderiv_writtenInExtChartAt [IM.Boundaryless]
    {f : M → N} {x : M} (hf : MDifferentiableAt IM IN f x) :
    (mfderiv IM IN f x : EM →L[ℝ] EN) =
      fderiv ℝ (writtenInExtChartAt IM IN x f) (extChartAt IM x x) := by
  have h1 := hf.hasMFDerivAt.2
  rw [IM.range_eq_univ, hasFDerivWithinAt_univ] at h1
  exact h1.fderiv.symm

/-- Every triple `(x, y, L)` on Hausdorff finite-dimensional boundaryless smooth manifolds is
realized as the value and differential at `x` of a globally smooth map `f : C^∞⟮IM, M; IN, N⟯`. -/
theorem exists_contMDiff_eq_and_mfderiv_eq
    [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
    [IN.Boundaryless] [IsManifold IN ∞ N]
    (x : M) (y : N) (L : TangentSpace IM x →L[ℝ] TangentSpace IN y) :
    ∃ f : C^∞⟮IM, M; IN, N⟯, f x = y ∧
      firstJetMk x (f x) (mfderiv IM IN f x) = firstJetMk x y L := by
  let u₀ : EM := extChartAt IM x x
  let v₀ : EN := extChartAt IN y y
  let L₀ : EM →L[ℝ] EN := L
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := IN) y).mem_nhds (mem_extChartAt_target (I := IN) y))
  let g : M → EN := fun z ↦ L₀ (extChartAt IM x z - u₀)
  have hg_contAt : ContinuousAt g x :=
    L₀.continuous.continuousAt.comp ((continuousAt_extChartAt (I := IM) x).sub continuousAt_const)
  have hgx : g x = 0 := by simp [g, u₀]
  let W : Set M := (chartAt HM x).source ∩ g ⁻¹' Metric.ball 0 δ
  have hW_nhds : W ∈ 𝓝 x := Filter.inter_mem
    ((chartAt HM x).open_source.mem_nhds (mem_chart_source HM x))
    (hg_contAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [hgx, hδ0])))
  obtain ⟨b, hb_sub, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := IM) hW_nhds).mem_iff.mp
    hW_nhds
  let γ : M → EN := fun z ↦ v₀ + b z • g z
  have hγ_smooth : ContMDiff IM 𝓘(ℝ, EN) ∞ γ := contMDiff_const.add
    (b.contMDiff_smul (L₀.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.sub contMDiffOn_const)))
  have hγ_mem : ∀ z : M, γ z ∈ (extChartAt IN y).target := fun z ↦ by
    apply hδ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    by_cases hz : z ∈ Function.support b
    · have hgz : ‖g z‖ < δ := by simpa [Metric.mem_ball] using (hb_sub (subset_tsupport b hz)).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hgz
    · simp [Function.notMem_support.mp hz, hδ0]
  let fFun : M → N := fun z ↦ (extChartAt IN y).symm (γ z)
  have hf_smooth : ContMDiff IM IN ∞ fFun := fun z ↦
    ((contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target (I := IN) y).mem_nhds (hγ_mem z))).comp z (hγ_smooth z)
  have hfx : fFun x = y := by
    change (extChartAt IN y).symm (v₀ + b x • g x) = y
    rw [hgx, smul_zero, add_zero]
    exact (extChartAt IN y).left_inv (mem_extChartAt_source (I := IN) y)
  refine ⟨⟨fFun, hf_smooth⟩, hfx, firstJetManifold_ext rfl hfx ?_⟩
  change (mfderiv IM IN fFun x : EM →L[ℝ] EN) = L₀
  rw [mfderiv_eq_fderiv_writtenInExtChartAt (hf_smooth.mdifferentiableAt (by simp))]
  have hhas := (L₀.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).sub_const u₀)).const_add v₀
  rw [ContinuousLinearMap.comp_id] at hhas
  refine (hhas.congr_of_eventuallyEq ?_).fderiv
  have hsymm_u₀ : (extChartAt IM x).symm u₀ = x :=
    (extChartAt IM x).left_inv (mem_extChartAt_source (I := IM) x)
  have hb1 : ∀ᶠ z in 𝓝 x, b z = 1 := b.eventuallyEq_one
  have hbu_ev : ∀ᶠ u in 𝓝 u₀, b ((extChartAt IM x).symm u) = 1 :=
    (hsymm_u₀ ▸ (continuousAt_extChartAt_symm (I := IM) x).tendsto).eventually hb1
  filter_upwards [(isOpen_extChartAt_target (I := IM) x).mem_nhds
      (mem_extChartAt_target (I := IM) x), hbu_ev] with u hu_tgt hbu
  simp only [writtenInExtChartAt, Function.comp_apply, hfx, fFun]
  rw [(extChartAt IN y).right_inv (hγ_mem ((extChartAt IM x).symm u))]
  simp only [γ, g, hbu, one_smul, (extChartAt IM x).right_inv hu_tgt, id_eq]

/-- Two smooth maps between Hausdorff finite-dimensional boundaryless manifolds have the same 1-jet
at `x` if and only if their 1-jet prolongations agree at `x`. -/
theorem hasSameJetAt_one_iff_firstJetProlong_eq
    [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N] [T2Space N]
    {x : M} (f g : C^∞⟮IM, M; IN, N⟯) :
    HasSameJetAt IM IN 1 x f g ↔ firstJetProlong f x = firstJetProlong g x := by
  rw [hasSameJetAt_iff_extChartAt f.contMDiff g.contMDiff]
  constructor
  · rintro ⟨h0, hder⟩
    refine firstJetManifold_ext rfl h0 ?_
    change (mfderiv IM IN f x : EM →L[ℝ] EN) = (mfderiv IM IN g x : EM →L[ℝ] EN)
    rw [mfderiv_eq_fderiv_writtenInExtChartAt (f.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv_writtenInExtChartAt (g.contMDiff.mdifferentiableAt (by simp))]
    ext v
    have hv := congrArg (fun M : EM [×1]→L[ℝ] EN ↦ M (fun _ ↦ v)) (hder 1 le_rfl)
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at hv
    simpa only [writtenInExtChartAt, h0] using hv
  · intro heq
    have h0 : f x = g x := congrArg firstJetTgt heq
    refine ⟨h0, fun k hk ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · ext m; simp [iteratedFDeriv_zero_apply, h0]
    · have hlin : fderiv ℝ (writtenInExtChartAt IM IN x f) (extChartAt IM x x) =
          fderiv ℝ (writtenInExtChartAt IM IN x g) (extChartAt IM x x) := by
        rw [← mfderiv_eq_fderiv_writtenInExtChartAt (f.contMDiff.mdifferentiableAt (by simp)),
          ← mfderiv_eq_fderiv_writtenInExtChartAt (g.contMDiff.mdifferentiableAt (by simp))]
        exact congrArg (fun q ↦ @id (EM →L[ℝ] EN) (firstJetLin q)) heq
      ext m
      rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
      simpa only [writtenInExtChartAt, h0] using DFunLike.congr_fun hlin (m 0)

section EquivJetSpaceOne

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
  [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N] [T2Space N]

/-- Canonical bijection between the smooth 1-jet manifold `FirstJetManifold IM IN M N` and the
quotient-based first-order jet space `JetSpace IM IN M N 1`. -/
noncomputable def firstJetEquivJetSpaceOne :
    FirstJetManifold IM IN M N ≃ JetSpace IM IN M N 1 where
  toFun q :=
    let h := exists_contMDiff_eq_and_mfderiv_eq (firstJetSrc q) (firstJetTgt q) (firstJetLin q)
    jetExt IM IN 1 h.choose (firstJetSrc q)
  invFun p :=
    Quotient.lift (fun f : C^∞⟮IM, M; IN, N⟯ ↦ firstJetProlong f p.1)
      (fun f g hfg ↦ (hasSameJetAt_one_iff_firstJetProlong_eq f g).mp hfg) p.2
  left_inv q := by
    dsimp only
    exact (exists_contMDiff_eq_and_mfderiv_eq (firstJetSrc q) (firstJetTgt q)
      (firstJetLin q)).choose_spec.2.trans (firstJetManifold_ext rfl rfl rfl)
  right_inv := fun ⟨x, j⟩ ↦ Quotient.inductionOn j fun f ↦
    congrArg (Sigma.mk x) <| jetAt_eq_iff.mpr <|
      (hasSameJetAt_one_iff_firstJetProlong_eq _ _).mpr
        (exists_contMDiff_eq_and_mfderiv_eq x (f x) (mfderiv IM IN f x)).choose_spec.2

@[simp, grind =] theorem jetSource_firstJetEquivJetSpaceOne (q : FirstJetManifold IM IN M N) :
    jetSource (firstJetEquivJetSpaceOne q) = firstJetSrc q := by rfl

@[simp, grind =] theorem jetTarget_firstJetEquivJetSpaceOne (q : FirstJetManifold IM IN M N) :
    jetTarget (firstJetEquivJetSpaceOne q) = firstJetTgt q :=
  (exists_contMDiff_eq_and_mfderiv_eq (firstJetSrc q) (firstJetTgt q)
    (firstJetLin q)).choose_spec.1

@[simp, grind =] theorem firstJetEquivJetSpaceOne_symm_jetExt
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    firstJetEquivJetSpaceOne.symm (jetExt IM IN 1 f x) = firstJetProlong f x := by rfl

@[simp, grind =] theorem firstJetEquivJetSpaceOne_firstJetProlong
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    firstJetEquivJetSpaceOne (firstJetProlong f x) = jetExt IM IN 1 f x :=
  firstJetEquivJetSpaceOne.symm.injective (by simp)

end EquivJetSpaceOne
end VectorTargetAndJetSpaceEquiv
end FirstJetManifold

/-! ### Cartan contact form, Cartan distribution, holonomicity, and non-integrability -/

section CartanContact

variable {EM HM EN HN : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]

section GeneralTarget

variable [IsManifold IM ∞ M] [IsManifold IN ∞ N]

/-- Pointwise Cartan contact operator $\theta_q : T_q J^1(M, N) \to T_{\beta(q)} N$ defined by
$\theta_q(\xi) = d\beta_q(\xi) - L_q(d\alpha_q(\xi))$. -/
@[expose] noncomputable def cartanContactAt (q : FirstJetManifold IM IN M N) :
    TangentSpace (firstJetModel IM IN) q →L[ℝ] TangentSpace IN (firstJetTgt q) :=
  mfderiv (firstJetModel IM IN) IN firstJetTgt q -
    (firstJetLin q).comp (mfderiv (firstJetModel IM IN) IM firstJetSrc q)

theorem cartanContactAt_def (q : FirstJetManifold IM IN M N) :
    cartanContactAt q = mfderiv (firstJetModel IM IN) IN firstJetTgt q -
      (firstJetLin q).comp (mfderiv (firstJetModel IM IN) IM firstJetSrc q) := rfl

@[simp, grind =] theorem cartanContactAt_apply (q : FirstJetManifold IM IN M N)
    (ξ : TangentSpace (firstJetModel IM IN) q) :
    cartanContactAt q ξ = mfderiv (firstJetModel IM IN) IN firstJetTgt q ξ -
      firstJetLin q (mfderiv (firstJetModel IM IN) IM firstJetSrc q ξ) := rfl

/-- The Cartan contact distribution $\mathcal{C}_q = \ker \theta_q \subseteq T_q J^1(M, N)$. -/
@[expose] noncomputable def cartanDistribution (q : FirstJetManifold IM IN M N) :
    Submodule ℝ (TangentSpace (firstJetModel IM IN) q) :=
  LinearMap.ker (cartanContactAt q).toLinearMap

theorem cartanDistribution_def (q : FirstJetManifold IM IN M N) :
    cartanDistribution q = LinearMap.ker (cartanContactAt q).toLinearMap := rfl

@[simp, grind =] theorem mem_cartanDistribution_iff {q : FirstJetManifold IM IN M N}
    {ξ : TangentSpace (firstJetModel IM IN) q} :
    ξ ∈ cartanDistribution q ↔ cartanContactAt q ξ = 0 := Iff.rfl

/-- Every 1-jet prolongation `firstJetProlong f` is tangent to the Cartan distribution. -/
theorem mfderiv_firstJetProlong_mem_cartanDistribution
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) (v : TangentSpace IM x) :
    mfderiv IM (firstJetModel IM IN) (firstJetProlong f) x v ∈
      cartanDistribution (firstJetProlong f x) := by
  rw [mem_cartanDistribution_iff, cartanContactAt_apply]
  have hσ : MDifferentiableAt IM (firstJetModel IM IN) (firstJetProlong f) x :=
    (firstJetProlong f).contMDiff.mdifferentiableAt (by simp)
  have htgt : (mfderiv (firstJetModel IM IN) IN firstJetTgt (firstJetProlong f x)
      (mfderiv IM (firstJetModel IM IN) (firstJetProlong f) x v) : EN) =
      (mfderiv IM IN f x v : EN) :=
    (DFunLike.congr_fun
      (mfderiv_comp x (contMDiff_firstJetTgt.mdifferentiableAt (by simp)) hσ) v).symm
  have hsrc : (mfderiv (firstJetModel IM IN) IM firstJetSrc (firstJetProlong f x)
      (mfderiv IM (firstJetModel IM IN) (firstJetProlong f) x v) : EM) = (v : EM) := by
    have hc := (DFunLike.congr_fun
      (mfderiv_comp x (contMDiff_firstJetSrc.mdifferentiableAt (by simp)) hσ) v).symm
    change _ = (mfderiv IM IM (id : M → M) x v : EM) at hc
    rw [mfderiv_id] at hc
    exact hc
  change @id EN (mfderiv (firstJetModel IM IN) IN firstJetTgt (firstJetProlong f x)
      (mfderiv IM (firstJetModel IM IN) (firstJetProlong f) x v)) -
      (@id (EM →L[ℝ] EN) (mfderiv IM IN f x))
        (@id EM (mfderiv (firstJetModel IM IN) IM firstJetSrc (firstJetProlong f x)
          (mfderiv IM (firstJetModel IM IN) (firstJetProlong f) x v))) = (0 : EN)
  rw [htgt, hsrc]
  exact sub_self _

/-- **Holonomicity Theorem.** A smooth section $\sigma : M \to J^1(M, N)$ of `firstJetSrc` equals
the 1-jet prolongation of $\beta \circ \sigma$ if and only if its differential takes values in the
Cartan contact distribution everywhere on $M$. -/
theorem isHolonomicSection_iff_eq_firstJetProlong
    (σ : C^∞⟮IM, M; firstJetModel IM IN, FirstJetManifold IM IN M N⟯)
    (hsrc : ∀ x : M, firstJetSrc (σ x) = x) :
    σ = firstJetProlong ⟨fun x ↦ firstJetTgt (σ x), contMDiff_firstJetTgt.comp σ.contMDiff⟩ ↔
      ∀ (x : M) (v : TangentSpace IM x),
        mfderiv IM (firstJetModel IM IN) σ x v ∈ cartanDistribution (σ x) := by
  let fσ : C^∞⟮IM, M; IN, N⟯ := ⟨fun x ↦ firstJetTgt (σ x),
    contMDiff_firstJetTgt.comp σ.contMDiff⟩
  refine ⟨fun h x v ↦ h ▸ mfderiv_firstJetProlong_mem_cartanDistribution fσ x v, fun hcart ↦ ?_⟩
  ext1 x
  have hσ : MDifferentiableAt IM (firstJetModel IM IN) σ x :=
    σ.contMDiff.mdifferentiableAt (by simp)
  have hsrc_fun : firstJetSrc ∘ σ = (id : M → M) := funext hsrc
  refine firstJetManifold_ext (hsrc x) rfl (ContinuousLinearMap.ext fun (v : EM) ↦ ?_)
  have hv_zero : (cartanContactAt (σ x) (mfderiv IM (firstJetModel IM IN) σ x v) : EN) = 0 :=
    mem_cartanDistribution_iff.mp (hcart x v)
  have htgt_v : (mfderiv (firstJetModel IM IN) IN firstJetTgt (σ x)
      (mfderiv IM (firstJetModel IM IN) σ x v) : EN) = (mfderiv IM IN fσ x v : EN) :=
    (DFunLike.congr_fun
      (mfderiv_comp x (contMDiff_firstJetTgt.mdifferentiableAt (by simp)) hσ) v).symm
  have hsrc_v : (mfderiv (firstJetModel IM IN) IM firstJetSrc (σ x)
      (mfderiv IM (firstJetModel IM IN) σ x v) : EM) = v := by
    have hc := (DFunLike.congr_fun
      (mfderiv_comp x (contMDiff_firstJetSrc.mdifferentiableAt (by simp)) hσ) v).symm
    change _ = (mfderiv IM IM (firstJetSrc ∘ σ) x v : EM) at hc
    rw [hsrc_fun, mfderiv_id] at hc
    exact hc
  change @id EN (mfderiv (firstJetModel IM IN) IN firstJetTgt (σ x)
      (mfderiv IM (firstJetModel IM IN) σ x v)) -
      (@id (EM →L[ℝ] EN) (firstJetLin (σ x)))
        (@id EM (mfderiv (firstJetModel IM IN) IM firstJetSrc (σ x)
          (mfderiv IM (firstJetModel IM IN) σ x v))) = 0 at hv_zero
  rw [htgt_v, hsrc_v, sub_eq_zero] at hv_zero
  exact hv_zero.symm

end GeneralTarget

/-- Scalar Cartan contact 1-form $\theta = du - p\,dx \in \Omega^1(J^1(M, \mathbb{R}))$ on the
smooth scalar 1-jet manifold `FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ`. -/
noncomputable def cartanOneForm [IsManifold IM ∞ M] :
    TauCeti.SmoothForm (firstJetModel IM 𝓘(ℝ, ℝ)) (FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) ℝ 1 := by
  let IJet := firstJetModel IM 𝓘(ℝ, ℝ)
  let EJet := (EM × ℝ) × (EM →L[ℝ] ℝ)
  have : IsManifold IJet 1 (FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) := .of_le (n := ∞) (by simp)
  refine ⟨fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IJet q) ℝ (0 : Fin 1)
      (@id (TangentSpace IJet q →L[ℝ] Bundle.Trivial (FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) ℝ q)
        (cartanContactAt q)),
    TauCeti.mem_smoothBundleForms.mpr
      ((TauCeti.isSmoothBundleForm_ofSubsingleton_iff
        (V := Bundle.Trivial (FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) ℝ)).mpr fun q₀ ↦ ?_)⟩
  rw [contMDiffAt_hom_bundle]
  have hdu : ContMDiffAt IJet 𝓘(ℝ, EJet →L[ℝ] ℝ) ∞
      (inTangentCoordinates IJet 𝓘(ℝ, ℝ) id firstJetTgt
        (mfderiv IJet 𝓘(ℝ, ℝ) firstJetTgt) q₀) q₀ :=
    ContMDiffAt.mfderiv_const (contMDiff_firstJetTgt q₀) (by simp)
  have hdα : ContMDiffAt IJet 𝓘(ℝ, EJet →L[ℝ] EM) ∞
      (inTangentCoordinates IJet IM id firstJetSrc (mfderiv IJet IM firstJetSrc) q₀) q₀ :=
    ContMDiffAt.mfderiv_const (contMDiff_firstJetSrc q₀) (by simp)
  have hid := (contMDiffAt_hom_bundle _).mp (contMDiffAt_id (I := IJet) (n := ∞) (x := q₀))
  have hcomp_smooth : ContMDiffAt IJet 𝓘(ℝ, EJet →L[ℝ] ℝ) ∞
      (fun q ↦ (ContinuousLinearMap.inCoordinates EM
        (((ContMDiffMap.fst : C^∞⟮IM.prod 𝓘(ℝ, ℝ), M × ℝ; IM, M⟯) : M × ℝ → M) *ᵖ
          (TangentSpace IM)) ℝ
        (((ContMDiffMap.snd : C^∞⟮IM.prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) : M × ℝ → ℝ) *ᵖ
          (TangentSpace 𝓘(ℝ, ℝ))) q₀.proj q.proj q₀.proj q.proj q.2).comp
        (inTangentCoordinates IJet IM id firstJetSrc
          (mfderiv IJet IM firstJetSrc) q₀ q)) q₀ :=
    (ContinuousLinearMap.compL ℝ EJet EM ℝ).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt
      |>.comp q₀ (hid.2.prodMk_space hdα)
  refine ⟨contMDiffAt_id, (hdu.sub hcomp_smooth).congr_of_eventuallyEq ?_⟩
  filter_upwards [(contMDiff_firstJetSrc q₀).continuousAt.preimage_mem_nhds
    ((trivializationAt EM (TangentSpace IM) (firstJetSrc q₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EM (TangentSpace IM) (firstJetSrc q₀)))] with q hqU
  have hpull := ContinuousLinearMap.inCoordinates_pullback_of_mem (F := EM) (G := ℝ)
    (ContMDiffMap.fst : C^∞⟮IM.prod 𝓘(ℝ, ℝ), M × ℝ; IM, M⟯)
    (ContMDiffMap.snd : C^∞⟮IM.prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    q₀.proj q.proj q.2 hqU (by simp)
  rw [hpull]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let cq : TangentSpace (firstJetModel IM 𝓘(ℝ, ℝ)) q →L[ℝ]
      Bundle.Trivial (FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) ℝ q := cartanContactAt q
  change (ContinuousLinearMap.inCoordinates EJet (TangentSpace (firstJetModel IM 𝓘(ℝ, ℝ))) ℝ
      (Bundle.Trivial (FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) ℝ) q₀ q q₀ q cq) v = _
  simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, sub_apply, ContinuousLinearMap.comp_apply]
  let w : TangentSpace IJet q := (trivializationAt EJet (TangentSpace IJet) q₀).symmL ℝ q v
  let Lq : EM →L[ℝ] ℝ := firstJetLin q
  change @id ℝ (mfderiv IJet 𝓘(ℝ, ℝ) firstJetTgt q w) - Lq (mfderiv IJet IM firstJetSrc q w) =
    @id ℝ (mfderiv IJet 𝓘(ℝ, ℝ) firstJetTgt q w) -
      Lq ((trivializationAt EM (TangentSpace IM) (firstJetSrc q₀)).symmL ℝ (firstJetSrc q)
        ((trivializationAt EM (TangentSpace IM) (firstJetSrc q₀)).continuousLinearMapAt ℝ
          (firstJetSrc q) (mfderiv IJet IM firstJetSrc q w)))
  rw [(trivializationAt EM (TangentSpace IM) (firstJetSrc q₀)).symmL_continuousLinearMapAt hqU]

@[simp, grind =] theorem cartanOneForm_apply [IsManifold IM ∞ M]
    (q : FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ)
    (v : Fin 1 → TangentSpace (firstJetModel IM 𝓘(ℝ, ℝ)) q) :
    (cartanOneForm (IM := IM) (M := M)).1 q v = cartanContactAt q (v 0) := by
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  conv_lhs => rw [hv]
  simp [cartanOneForm]
  rfl

/-- At every point $q \in J^1(M, \mathbb{R})$, the kernel of `cartanOneForm` equals the Cartan
contact distribution `cartanDistribution q`. -/
@[simp]
theorem ker_cartanOneForm [IsManifold IM ∞ M] (q : FirstJetManifold IM 𝓘(ℝ, ℝ) M ℝ) :
    TauCeti.RoughForm.ker (cartanOneForm (IM := IM) (M := M)).1 q = cartanDistribution q := by
  ext v
  rw [TauCeti.RoughForm.mem_ker, cartanOneForm_apply, Matrix.cons_val_zero,
    mem_cartanDistribution_iff]
  exact Iff.rfl

/-- Explicit global coordinate diffeomorphism $J^1(\mathbb{R}, \mathbb{R}) \simeq_{\mathbb{R}}
\mathbb{R}^3$ sending $q \mapsto (p, x, u) = (L_q(1), \alpha(q), \beta(q))$, identifying the Cartan
contact form $du - p\,dx$ with the standard contact form $dz - a\,db$ on $\mathbb{R}^3$. -/
noncomputable def firstJetRealDiffeomorph :
    FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ≃ₘ^∞⟮firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ),
      𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun q := (@id (ℝ →L[ℝ] ℝ) (firstJetLin q) 1, firstJetSrc q, firstJetTgt q)
  invFun p := firstJetMk p.2.1 p.2.2 (p.1 • ContinuousLinearMap.id ℝ ℝ)
  left_inv q := firstJetManifold_ext rfl rfl <| ContinuousLinearMap.ext fun (v : ℝ) ↦ by
    change (@id (ℝ →L[ℝ] ℝ) (firstJetLin q) 1 • ContinuousLinearMap.id ℝ ℝ) v =
      @id (ℝ →L[ℝ] ℝ) (firstJetLin q) v
    have hv : v = v • (1 : ℝ) := by simp
    conv_rhs => rw [hv]
    rw [(@id (ℝ →L[ℝ] ℝ) (firstJetLin q)).map_smul]
    simp [mul_comm]
  right_inv := fun ⟨a, _, _⟩ ↦ Prod.ext
    (by change ((a • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ) 1 = a; simp) rfl
  contMDiff_toFun q₀ := by
    have hid := (contMDiffAt_hom_bundle _).mp
      (contMDiffAt_id (I := firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (n := ∞) (x := q₀))
    have hp : ContMDiffAt (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ↦
          @id (ℝ →L[ℝ] ℝ) (firstJetLin q) 1) q₀ := by
      refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contMDiff.contMDiffAt.comp q₀
        hid.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
      have hpull := ContinuousLinearMap.inCoordinates_pullback_of_mem (F := ℝ) (G := ℝ)
        (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
        (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
        q₀.proj q.proj q.2 (by simp) (by simp)
      refine ( ?_ : _ = (ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ, ℝ)) ℝ
          (TangentSpace 𝓘(ℝ, ℝ)) q₀.proj.1 q.proj.1 q₀.proj.2 q.proj.2 q.2) 1).trans
        (DFunLike.congr_fun hpull 1).symm
      simp only [ContinuousLinearMap.inCoordinates, TangentBundle.continuousLinearMapAt_model_space,
        TangentBundle.symmL_model_space]
      rfl
    exact hp.prodMk_space ((contMDiff_firstJetSrc q₀).prodMk_space (contMDiff_firstJetTgt q₀))
  contMDiff_invFun p₀ := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt).prodMk
      ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt),
      (contDiff_fst.contMDiff.contMDiffAt.smul
        (contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
    let Lp : TangentSpace 𝓘(ℝ, ℝ) p.2.1 →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) p.2.2 :=
      p.1 • ContinuousLinearMap.id ℝ ℝ
    have hpull := ContinuousLinearMap.inCoordinates_pullback_of_mem (F := ℝ) (G := ℝ)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
      (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
      (p₀.2.1, p₀.2.2) (p.2.1, p.2.2) Lp (by simp) (by simp)
    refine hpull.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.continuousLinearMapAt_model_space,
      TangentBundle.symmL_model_space]
    rfl

@[simp, grind =]
theorem firstJetRealDiffeomorph_apply
    (q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) :
    firstJetRealDiffeomorph q =
      ((firstJetLin q (1 : ℝ) : ℝ), firstJetSrc q, firstJetTgt q) := by rfl

@[grind =]
theorem firstJetRealDiffeomorph_fst (q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) :
    (firstJetRealDiffeomorph q).1 = (firstJetLin q (1 : ℝ) : ℝ) := by rfl

@[grind =]
theorem firstJetRealDiffeomorph_snd_fst (q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) :
    (firstJetRealDiffeomorph q).2.1 = firstJetSrc q := by rfl

@[grind =]
theorem firstJetRealDiffeomorph_snd_snd (q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) :
    (firstJetRealDiffeomorph q).2.2 = firstJetTgt q := by rfl

@[simp, grind =]
theorem firstJetRealDiffeomorph_symm_apply (p : ℝ × ℝ × ℝ) :
    firstJetRealDiffeomorph.symm p =
      firstJetMk p.2.1 p.2.2 (p.1 • ContinuousLinearMap.id ℝ ℝ) := by rfl

@[grind =]
theorem firstJetSrc_firstJetRealDiffeomorph_symm (p : ℝ × ℝ × ℝ) :
    firstJetSrc (firstJetRealDiffeomorph.symm p) = p.2.1 := by rfl

@[grind =]
theorem firstJetTgt_firstJetRealDiffeomorph_symm (p : ℝ × ℝ × ℝ) :
    firstJetTgt (firstJetRealDiffeomorph.symm p) = p.2.2 := by rfl

@[grind =]
theorem firstJetLin_firstJetRealDiffeomorph_symm (p : ℝ × ℝ × ℝ) :
    (firstJetLin (firstJetRealDiffeomorph.symm p) : ℝ →L[ℝ] ℝ) =
      p.1 • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- `firstJetRealDiffeomorph` identifies `cartanDistribution` on $J^1(\mathbb{R}, \mathbb{R})$ with
`TauCeti.standardContactDistribution ℝ` on $\mathbb{R}^3$. -/
theorem mem_cartanDistribution_iff_standardContactDistribution
    (q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ)
    (ξ : TangentSpace (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) q) :
    ξ ∈ cartanDistribution q ↔
      mfderiv (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) firstJetRealDiffeomorph q ξ ∈
        TauCeti.standardContactDistribution ℝ (firstJetRealDiffeomorph q) := by
  let IJet := firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
  have hΦ : MDifferentiableAt IJet 𝓘(ℝ, ℝ × ℝ × ℝ) firstJetRealDiffeomorph q :=
    firstJetRealDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  let dΦ : ℝ × ℝ × ℝ := mfderiv IJet 𝓘(ℝ, ℝ × ℝ × ℝ) firstJetRealDiffeomorph q ξ
  let π₂₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₂₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hmf21 : dΦ.2.1 = (mfderiv IJet 𝓘(ℝ, ℝ) firstJetSrc q ξ : ℝ) := by
    have h := DFunLike.congr_fun (mfderiv_comp q π₂₁.mdifferentiableAt hΦ) ξ
    rw [π₂₁.mfderiv_eq] at h
    exact h.symm
  have hmf22 : dΦ.2.2 = (mfderiv IJet 𝓘(ℝ, ℝ) firstJetTgt q ξ : ℝ) := by
    have h := DFunLike.congr_fun (mfderiv_comp q π₂₂.mdifferentiableAt hΦ) ξ
    rw [π₂₂.mfderiv_eq] at h
    exact h.symm
  change ξ ∈ cartanDistribution q ↔
    dΦ ∈ TauCeti.standardContactDistribution ℝ (firstJetRealDiffeomorph q)
  rw [TauCeti.mem_standardContactDistribution, mem_cartanDistribution_iff, cartanContactAt_apply]
  change @id ℝ (mfderiv IJet 𝓘(ℝ, ℝ) firstJetTgt q ξ) -
    @id (ℝ →L[ℝ] ℝ) (firstJetLin q) (@id ℝ (mfderiv IJet 𝓘(ℝ, ℝ) firstJetSrc q ξ)) = 0 ↔
    dΦ.2.2 = (firstJetRealDiffeomorph q).1 * dΦ.2.1
  rw [hmf22, hmf21, sub_eq_zero]
  let dx : ℝ := mfderiv IJet 𝓘(ℝ, ℝ) firstJetSrc q ξ
  have hdx : dx = dx • (1 : ℝ) := by simp
  have hlin : @id (ℝ →L[ℝ] ℝ) (firstJetLin q) dx = @id (ℝ →L[ℝ] ℝ) (firstJetLin q) 1 * dx := by
    conv_lhs => rw [hdx]
    rw [(@id (ℝ →L[ℝ] ℝ) (firstJetLin q)).map_smul]; simp [mul_comm]
  exact Iff.of_eq (congrArg (_ = ·) hlin)

/-- On $J^1(\mathbb{R}, \mathbb{R})$, `cartanDistribution` is a smooth distribution of rank 2. -/
theorem isContMDiffDistribution_cartanDistribution_real :
    TauCeti.IsContMDiffDistribution (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) ∞ 2
      (cartanDistribution (IM := 𝓘(ℝ, ℝ)) (IN := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ)) := by
  have : IsManifold (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 1
      (FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) := .of_le (n := ∞) (by simp)
  have hpull :=
    (TauCeti.isContMDiffDistribution_standardContactDistribution (𝕜 := ℝ) ∞).comap_mfderiv
      firstJetRealDiffeomorph (by simp)
  have heq : (fun q ↦ (TauCeti.standardContactDistribution ℝ (firstJetRealDiffeomorph q)).comap
      (mfderiv (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        firstJetRealDiffeomorph q).toLinearMap) =
      cartanDistribution (IM := 𝓘(ℝ, ℝ)) (IN := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ) := by
    funext q; ext ξ
    exact (mem_cartanDistribution_iff_standardContactDistribution q ξ).symm
  rwa [heq] at hpull

/-- **Non-integrability of the Cartan distribution.** On $J^1(\mathbb{R}, \mathbb{R})$, the Cartan
contact distribution is not involutive. -/
theorem not_isInvolutiveDistribution_cartanDistribution_real :
    ¬ TauCeti.IsInvolutiveDistribution (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
      (cartanDistribution (IM := 𝓘(ℝ, ℝ)) (IN := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ)) := by
  have : IsManifold (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (minSmoothness ℝ 2)
      (FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) := .of_le (n := ∞) (by simp)
  rw [firstJetRealDiffeomorph.isInvolutiveDistribution_iff (by simp)
    mem_cartanDistribution_iff_standardContactDistribution]
  exact TauCeti.not_isInvolutiveDistribution_standardContactDistribution

/-- The Levi form of the Cartan contact distribution on $J^1(\mathbb{R}, \mathbb{R})$ does not
vanish identically. -/
theorem distributionLeviForm_cartanDistribution_real_ne_zero :
    ∃ q : FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ,
      TauCeti.distributionLeviForm
        (I := firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
        (cartanDistribution (IM := 𝓘(ℝ, ℝ)) (IN := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ)) q ≠ 0 := by
  have : IsManifold (firstJetModel 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 2
      (FirstJetManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ) := .of_le (n := ∞) (by simp)
  by_contra! hall
  exact not_isInvolutiveDistribution_cartanDistribution_real
    ((TauCeti.isInvolutiveDistribution_iff_distributionLeviForm_eq_zero
      isContMDiffDistribution_cartanDistribution_real (by simp)).mpr hall)

end CartanContact

/-! ### Prolonged diffeomorphism actions and differential invariants -/

section DiffeomorphActionsAndInvariants

section ProlongedDiffeomorphisms

variable {EM HM EN HN : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]

namespace JetSpace

/-- Prolonged action of a pair of smooth diffeomorphisms $(\varphi, \psi) \in \mathrm{Diff}(M)
\times \mathrm{Diff}(N)$ on `JetSpace IM IN M N r`, sending
$j_x^r f \mapsto j_{\varphi(x)}^r (\psi \circ f \circ \varphi^{-1})$. -/
noncomputable def diffeomorphAction (r : ℕ)
    (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ : N ≃ₘ^∞⟮IN, IN⟯ N) :
    JetSpace IM IN M N r ≃ JetSpace IM IN M N r :=
  let act (φ' : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ' : N ≃ₘ^∞⟮IN, IN⟯ N)
      (q : JetSpace IM IN M N r) : JetSpace IM IN M N r :=
    ⟨φ' q.1, Quotient.lift
      (fun f : C^∞⟮IM, M; IN, N⟯ ↦
        jetAt IM IN r (φ' q.1) (ψ'.toContMDiffMap.comp (f.comp φ'.symm.toContMDiffMap)))
      (fun f₁ f₂ hf ↦ jetAt_eq_iff.mpr <| by
        have hc₁ : (ψ'.toContMDiffMap.comp (f₁.comp φ'.symm.toContMDiffMap) : M → N) =
            ψ' ∘ (f₁ ∘ φ'.symm) := funext fun x ↦ by simp
        have hc₂ : (ψ'.toContMDiffMap.comp (f₂.comp φ'.symm.toContMDiffMap) : M → N) =
            ψ' ∘ (f₂ ∘ φ'.symm) := funext fun x ↦ by simp
        rw [hc₁, hc₂]
        have hpre : HasSameJetAt IM IN r (φ' q.1) (f₁ ∘ φ'.symm) (f₂ ∘ φ'.symm) :=
          HasSameJetAt.comp (I₁ := IM) (I₂ := IM) (I₃ := IN)
            φ'.symm.contMDiff φ'.symm.contMDiff f₁.contMDiff f₂.contMDiff
            (hasSameJetAt_refl (IM := IM) (IN := IM) r (φ' q.1) φ'.symm)
            ((φ'.symm_apply_apply q.1).symm ▸ hf)
        exact HasSameJetAt.comp (I₁ := IM) (I₂ := IN) (I₃ := IN)
          (f₁.contMDiff.comp φ'.symm.contMDiff) (f₂.contMDiff.comp φ'.symm.contMDiff)
          ψ'.contMDiff ψ'.contMDiff hpre
          (hasSameJetAt_refl (IM := IN) (IN := IN) r (f₁ (φ'.symm (φ' q.1))) ψ'))
      q.2⟩
  have hcomp : ∀ (φ₁ φ₂ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ₁ ψ₂ : N ≃ₘ^∞⟮IN, IN⟯ N)
      (q : JetSpace IM IN M N r),
      act φ₂ ψ₂ (act φ₁ ψ₁ q) = act (φ₁.trans φ₂) (ψ₁.trans ψ₂) q := fun φ₁ φ₂ _ _ ⟨x, j⟩ ↦
    congrArg (Sigma.mk (φ₂ (φ₁ x))) (Quotient.inductionOn j fun _ ↦ rfl)
  have hrefl : ∀ q : JetSpace IM IN M N r,
      act (Diffeomorph.refl IM M ∞) (Diffeomorph.refl IN N ∞) q = q := fun ⟨x, j⟩ ↦
    congrArg (Sigma.mk x) (Quotient.inductionOn j fun _ ↦
      congrArg (jetAt IM IN r x) (ContMDiffMap.ext fun _ ↦ rfl))
  { toFun := act φ ψ
    invFun := act φ.symm ψ.symm
    left_inv q := by
      rw [hcomp, show φ.trans φ.symm = Diffeomorph.refl IM M ∞ from
          Diffeomorph.ext φ.symm_apply_apply,
        show ψ.trans ψ.symm = Diffeomorph.refl IN N ∞ from
          Diffeomorph.ext ψ.symm_apply_apply, hrefl]
    right_inv q := by
      rw [hcomp, show φ.symm.trans φ = Diffeomorph.refl IM M ∞ from
          Diffeomorph.ext φ.apply_symm_apply,
        show ψ.symm.trans ψ = Diffeomorph.refl IN N ∞ from
          Diffeomorph.ext ψ.apply_symm_apply, hrefl] }

end JetSpace

@[simp, grind =]
theorem jetSource_diffeomorphAction (r : ℕ)
    (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ : N ≃ₘ^∞⟮IN, IN⟯ N) (q : JetSpace IM IN M N r) :
    jetSource (JetSpace.diffeomorphAction r φ ψ q) = φ (jetSource q) := by rfl

@[simp, grind =]
theorem jetTarget_diffeomorphAction [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
    (r : ℕ) (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ : N ≃ₘ^∞⟮IN, IN⟯ N)
    (q : JetSpace IM IN M N r) :
    jetTarget (JetSpace.diffeomorphAction r φ ψ q) = ψ (jetTarget q) := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  change ψ (f (φ.symm (φ x))) = ψ (f x)
  rw [φ.symm_apply_apply]

@[simp, grind =]
theorem diffeomorphAction_refl (r : ℕ) :
    JetSpace.diffeomorphAction (IM := IM) (IN := IN) (M := M) (N := N) r
      (Diffeomorph.refl IM M ∞) (Diffeomorph.refl IN N ∞) =
      Equiv.refl (JetSpace IM IN M N r) := by
  ext q : 1
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  exact congrArg (fun χ ↦ jetExt IM IN r χ x) (ContMDiffMap.ext fun _ ↦ rfl)

theorem diffeomorphAction_trans (r : ℕ)
    (φ₁ φ₂ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ₁ ψ₂ : N ≃ₘ^∞⟮IN, IN⟯ N) :
    JetSpace.diffeomorphAction r (φ₁.trans φ₂) (ψ₁.trans ψ₂) =
      (JetSpace.diffeomorphAction r φ₁ ψ₁).trans
        (JetSpace.diffeomorphAction r φ₂ ψ₂) := by
  ext q : 1
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  rfl

@[simp, grind =]
theorem diffeomorphAction_symm (r : ℕ)
    (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ : N ≃ₘ^∞⟮IN, IN⟯ N) :
    (JetSpace.diffeomorphAction r φ ψ).symm =
      JetSpace.diffeomorphAction r φ.symm ψ.symm := by rfl

/-- Equivariance of `jetExt` with respect to `JetSpace.diffeomorphAction`. -/
@[simp, grind =]
theorem diffeomorphAction_jetExt (r : ℕ)
    (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ : N ≃ₘ^∞⟮IN, IN⟯ N)
    (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    JetSpace.diffeomorphAction r φ ψ (jetExt IM IN r f x) =
      jetExt IM IN r (ψ.toContMDiffMap.comp (f.comp φ.symm.toContMDiffMap)) (φ x) := by rfl

@[simp, grind =]
theorem jetTrunc_diffeomorphAction {s r : ℕ} (hsr : s ≤ r)
    (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (ψ : N ≃ₘ^∞⟮IN, IN⟯ N)
    (q : JetSpace IM IN M N r) :
    jetTrunc hsr (JetSpace.diffeomorphAction r φ ψ q) =
      JetSpace.diffeomorphAction s φ ψ (jetTrunc hsr q) := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective q
  rfl

end ProlongedDiffeomorphisms

/-! ### Global and local differential invariants -/

/-- A function `I : J → α` on a jet space `J` carrying a `MulAction G J` is a differential invariant
if `I (g • q) = I q` for all `g : G` and `q : J`. -/
def IsDifferentialInvariant {G J α : Type*} [Monoid G] [MulAction G J] (I : J → α) : Prop :=
  ∀ (g : G) (q : J), I (g • q) = I q

@[simp, grind =]
theorem isDifferentialInvariant_def {G J α : Type*} [Monoid G] [MulAction G J] (I : J → α) :
    IsDifferentialInvariant (G := G) I ↔ ∀ (g : G) (q : J), I (g • q) = I q := Iff.rfl

theorem isDifferentialInvariant_const {G J α : Type*} [Monoid G] [MulAction G J] (c : α) :
    IsDifferentialInvariant (G := G) (fun _ : J ↦ c) := fun _ _ ↦ rfl

theorem IsDifferentialInvariant.comp {G J α β : Type*} [Monoid G] [MulAction G J] {I : J → α}
    (hI : IsDifferentialInvariant (G := G) I) (h : α → β) :
    IsDifferentialInvariant (G := G) (h ∘ I) := fun g q ↦ congrArg h (hI g q)

theorem IsDifferentialInvariant.prodMk {G J α β : Type*} [Monoid G] [MulAction G J]
    {I₁ : J → α} {I₂ : J → β}
    (h₁ : IsDifferentialInvariant (G := G) I₁) (h₂ : IsDifferentialInvariant (G := G) I₂) :
    IsDifferentialInvariant (G := G) (fun q ↦ (I₁ q, I₂ q)) :=
  fun g q ↦ Prod.ext (h₁ g q) (h₂ g q)

/-- Local differential invariant predicate for pseudogroup or chart-domain jet actions
`act : G → J → J` defined on open domains `dom : G → Set J`. -/
def IsLocalDifferentialInvariantOn {G J α : Type*}
    (act : G → J → J) (dom : G → Set J) (I : J → α) : Prop :=
  ∀ (g : G), ∀ q ∈ dom g, I (act g q) = I q

@[simp, grind =]
theorem isLocalDifferentialInvariantOn_def {G J α : Type*}
    (act : G → J → J) (dom : G → Set J) (I : J → α) :
    IsLocalDifferentialInvariantOn act dom I ↔ ∀ (g : G), ∀ q ∈ dom g, I (act g q) = I q :=
  Iff.rfl

theorem IsLocalDifferentialInvariantOn.comp {G J α β : Type*}
    {act : G → J → J} {dom : G → Set J} {I : J → α}
    (hI : IsLocalDifferentialInvariantOn act dom I) (h : α → β) :
    IsLocalDifferentialInvariantOn act dom (h ∘ I) :=
  fun g q hq ↦ congrArg h (hI g q hq)

theorem IsDifferentialInvariant.isLocalDifferentialInvariantOn {G J α : Type*}
    [Monoid G] [MulAction G J] {I : J → α}
    (hI : IsDifferentialInvariant (G := G) I) (dom : G → Set J) :
    IsLocalDifferentialInvariantOn (fun g q ↦ g • q) dom I := fun g q _ ↦ hI g q

/-! ### Euclidean curvature on second-order jets of planar graphs -/

/-- Signed Euclidean curvature $\kappa(x, y, p, q) = q / (\sqrt{1 + p^2})^3$ on coordinate 2-jets
$(x, y, p, q) \in \mathbb{R}^4$ of planar graphs $y = u(x)$ ($p = u'(x)$, $q = u''(x)$). -/
@[expose]
noncomputable def planarGraphCurvature (_x _y p q : ℝ) : ℝ :=
  q / (Real.sqrt (1 + p ^ 2)) ^ 3

theorem planarGraphCurvature_def (x y p q : ℝ) :
    planarGraphCurvature x y p q = q / (Real.sqrt (1 + p ^ 2)) ^ 3 := rfl

/-- Group of planar translations $(a, b) \in \mathbb{R}^2$, written multiplicatively to act via
`MulAction`. -/
@[ext]
structure PlanarTranslation where
  /-- Horizontal translation component. -/
  dx : ℝ
  /-- Vertical translation component. -/
  dy : ℝ

instance instGroupPlanarTranslation : Group PlanarTranslation where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.dx + g₂.dx, g₁.dy + g₂.dy⟩
  inv g := ⟨-g.dx, -g.dy⟩
  mul_assoc _ _ _ := PlanarTranslation.ext (add_assoc _ _ _) (add_assoc _ _ _)
  one_mul _ := PlanarTranslation.ext (zero_add _) (zero_add _)
  mul_one _ := PlanarTranslation.ext (add_zero _) (add_zero _)
  inv_mul_cancel _ := PlanarTranslation.ext (neg_add_cancel _) (neg_add_cancel _)

/-- Coordinate 2-jet $(x, y, p, q)$ of a planar graph $y = u(x)$. -/
@[ext]
structure PlanarJet2 where
  /-- Base abscissa $x \in \mathbb{R}$. -/
  x : ℝ
  /-- Graph ordinate $y = u(x) \in \mathbb{R}$. -/
  y : ℝ
  /-- First-derivative coordinate $p = u'(x) \in \mathbb{R}$. -/
  p : ℝ
  /-- Second-derivative coordinate $q = u''(x) \in \mathbb{R}$. -/
  q : ℝ

/-- Prolonged global action of `PlanarTranslation` on `PlanarJet2`: translations shift $(x, y)$ and
leave $(p, q)$ unchanged. -/
instance instMulActionPlanarTranslationPlanarJet2 : MulAction PlanarTranslation PlanarJet2 where
  smul g j := ⟨j.x + g.dx, j.y + g.dy, j.p, j.q⟩
  one_smul _ := PlanarJet2.ext (add_zero _) (add_zero _) rfl rfl
  mul_smul g₁ g₂ j := PlanarJet2.ext
    (by change j.x + (g₁.dx + g₂.dx) = j.x + g₂.dx + g₁.dx; ring)
    (by change j.y + (g₁.dy + g₂.dy) = j.y + g₂.dy + g₁.dy; ring) rfl rfl

/-- Second-order coordinate jet prolongation $x \mapsto (x, u(x), u'(x), u''(x))$ of `u : ℝ → ℝ`. -/
@[expose]
noncomputable def planarJet2Prolong (u : ℝ → ℝ) (x : ℝ) : PlanarJet2 :=
  ⟨x, u x, deriv u x, deriv (deriv u) x⟩

/-- Signed Euclidean curvature is a global `IsDifferentialInvariant` of the prolonged planar
translation group action on 2-jets. -/
theorem isDifferentialInvariant_planarJet2Curvature :
    IsDifferentialInvariant (G := PlanarTranslation)
      (fun j : PlanarJet2 ↦ planarGraphCurvature j.x j.y j.p j.q) := fun _ _ ↦ rfl

/-- For any `C^2` planar graph `u : ℝ → ℝ` and translation `(a, b) : ℝ × ℝ`, the translated graph
`z ↦ u (z - a) + b` at `x + a` has the exact same signed Euclidean curvature as `u` at `x`. -/
theorem planarGraphCurvature_translate_graph {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (a b x : ℝ) :
    let uTrans : ℝ → ℝ := fun z ↦ u (z - a) + b
    planarGraphCurvature (x + a) (uTrans (x + a)) (deriv uTrans (x + a))
        (deriv (deriv uTrans) (x + a)) =
      planarGraphCurvature x (u x) (deriv u x) (deriv (deriv u) x) := by
  intro uTrans
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hd1 : deriv uTrans = fun z ↦ deriv u (z - a) := funext fun z ↦ by
    have hz := (((hu1 (z - a)).hasDerivAt.scomp z
      ((hasDerivAt_id z).sub_const a)).add_const b).deriv
    exact hz.trans (one_smul ℝ _)
  have hd2 : deriv (deriv uTrans) (x + a) = deriv (deriv u) x := by
    rw [hd1]
    have hx := ((hu2 (x + a - a)).hasDerivAt.scomp (x + a)
      ((hasDerivAt_id (x + a)).sub_const a)).deriv
    change deriv (fun z ↦ deriv u (z - a)) (x + a) = _ at hx
    rw [one_smul, add_sub_cancel_right] at hx
    exact hx
  rw [hd2, hd1]; dsimp only; rw [add_sub_cancel_right]; rfl

/-- Domain of definition $\{ (x, y, p, q) \mid \cos\theta - p\sin\theta > 0 \}$ of the prolonged
planar rotation by angle $\theta$ on graph 2-jets. -/
@[expose]
def planarRotationDom (θ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {j | 0 < Real.cos θ - j.2.2.1 * Real.sin θ}

/-- Prolonged planar rotation by $\theta \in \mathbb{R}$ on coordinate 2-jets
$(x, y, p, q) \in \mathbb{R}^4$. -/
@[expose]
noncomputable def planarRotationJet2 (θ : ℝ) (j : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let d := Real.cos θ - j.2.2.1 * Real.sin θ
  (j.1 * Real.cos θ - j.2.1 * Real.sin θ,
   j.1 * Real.sin θ + j.2.1 * Real.cos θ,
   (Real.sin θ + j.2.2.1 * Real.cos θ) / d,
   j.2.2.2 / d ^ 3)

/-- Core algebraic identity: signed Euclidean curvature is preserved by prolonged planar rotation
wherever $\cos\theta - p\sin\theta > 0$. -/
theorem planarGraphCurvature_planarRotationJet2 (θ x y p q : ℝ)
    (hd : 0 < Real.cos θ - p * Real.sin θ) :
    let j' := planarRotationJet2 θ (x, y, p, q)
    planarGraphCurvature j'.1 j'.2.1 j'.2.2.1 j'.2.2.2 = planarGraphCurvature x y p q := by
  dsimp only [planarRotationJet2, planarGraphCurvature]
  set d : ℝ := Real.cos θ - p * Real.sin θ
  set n : ℝ := Real.sin θ + p * Real.cos θ
  have h1p_pos : 0 < 1 + p ^ 2 := by positivity
  have htrig : d ^ 2 + n ^ 2 = 1 + p ^ 2 := by
    calc d ^ 2 + n ^ 2 = (1 + p ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by dsimp [d, n]; ring
      _ = 1 + p ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsqrt : Real.sqrt (1 + (n / d) ^ 2) = Real.sqrt (1 + p ^ 2) / d := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hd.ne'), htrig, Real.sqrt_div h1p_pos.le,
      Real.sqrt_sq hd.le]
  rw [hsqrt, div_pow]
  have : (Real.sqrt (1 + p ^ 2)) ^ 3 ≠ 0 := by positivity
  have : d ^ 3 ≠ 0 := by positivity
  field_simp

/-- Signed Euclidean curvature is a local differential invariant of prolonged planar rotations on
`planarRotationDom`. -/
theorem isLocalDifferentialInvariantOn_planarGraphCurvature :
    IsLocalDifferentialInvariantOn planarRotationJet2 planarRotationDom
      (fun j : ℝ × ℝ × ℝ × ℝ ↦ planarGraphCurvature j.1 j.2.1 j.2.2.1 j.2.2.2) :=
  fun θ ⟨x, y, p, q⟩ hj ↦ planarGraphCurvature_planarRotationJet2 θ x y p q hj

/-- Chain-rule derivation of rotational invariance on genuine `C^2` planar graphs: if `u` and `uθ`
are `C^2` graphs related near `x₀` by planar rotation by `θ` with
`0 < Real.cos θ - deriv u x₀ * Real.sin θ`, then their signed Euclidean curvatures at `x₀` and at
the rotated abscissa coincide. -/
theorem planarGraphCurvature_rotated_graph {u uθ : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (huθ : ContDiff ℝ 2 uθ) {θ x₀ : ℝ}
    (hd : 0 < Real.cos θ - deriv u x₀ * Real.sin θ)
    (hrot : ∀ᶠ x in 𝓝 x₀, uθ (x * Real.cos θ - u x * Real.sin θ) =
      x * Real.sin θ + u x * Real.cos θ) :
    let x' := x₀ * Real.cos θ - u x₀ * Real.sin θ
    planarGraphCurvature x' (uθ x') (deriv uθ x') (deriv (deriv uθ) x') =
      planarGraphCurvature x₀ (u x₀) (deriv u x₀) (deriv (deriv u) x₀) := by
  intro x'
  let X : ℝ → ℝ := fun x ↦ x * Real.cos θ - u x * Real.sin θ
  let Y : ℝ → ℝ := fun x ↦ x * Real.sin θ + u x * Real.cos θ
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have huθ1 : Differentiable ℝ uθ := huθ.differentiable (by norm_num)
  have huθ2 : Differentiable ℝ (deriv uθ) := huθ.differentiable_deriv_two
  have hX_der : ∀ x, HasDerivAt X (Real.cos θ - deriv u x * Real.sin θ) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).mul_const (Real.cos θ)).fun_sub
      ((hu1 x).hasDerivAt.mul_const (Real.sin θ))
    rwa [one_mul] at h1
  have hY_der : ∀ x, HasDerivAt Y (Real.sin θ + deriv u x * Real.cos θ) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).mul_const (Real.sin θ)).fun_add
      ((hu1 x).hasDerivAt.mul_const (Real.cos θ))
    rwa [one_mul] at h1
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := eventually_nhds_iff.mp hrot
  have h1_on : ∀ x ∈ U,
      deriv uθ (X x) * (Real.cos θ - deriv u x * Real.sin θ) =
        Real.sin θ + deriv u x * Real.cos θ := fun x hxU ↦ by
    have hev : (uθ ∘ X) =ᶠ[𝓝 x] Y := eventually_of_mem (hU_open.mem_nhds hxU) hU_sub
    have heq := (((huθ1 (X x)).hasDerivAt.scomp x (hX_der x)).deriv).symm.trans
      (hev.deriv_eq.trans (hY_der x).deriv)
    rwa [smul_eq_mul, mul_comm] at heq
  set d : ℝ := Real.cos θ - deriv u x₀ * Real.sin θ
  have hd0 : d ≠ 0 := hd.ne'
  have hp' : deriv uθ x' = (Real.sin θ + deriv u x₀ * Real.cos θ) / d :=
    eq_div_of_mul_eq hd0 (h1_on x₀ hx₀U)
  have hd2L := (((huθ2 x').hasDerivAt.scomp x₀ (hX_der x₀)).fun_mul
    ((hasDerivAt_const x₀ (Real.cos θ)).fun_sub
      ((hu2 x₀).hasDerivAt.mul_const (Real.sin θ)))).deriv
  have hd2R := ((hasDerivAt_const x₀ (Real.sin θ)).fun_add
    ((hu2 x₀).hasDerivAt.mul_const (Real.cos θ))).deriv
  have h2_eq := hd2L.symm.trans
    ((Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU_open.mem_nhds hx₀U) h1_on)).trans hd2R)
  rw [smul_eq_mul] at h2_eq
  change d * deriv (deriv uθ) x' * d + deriv uθ x' * (0 - deriv (deriv u) x₀ * Real.sin θ) =
    0 + deriv (deriv u) x₀ * Real.cos θ at h2_eq
  have hq'_mul : deriv (deriv uθ) x' * d ^ 3 = deriv (deriv u) x₀ := by
    have hp'_mul := h1_on x₀ hx₀U
    have hlin : (d * deriv (deriv uθ) x') * d =
        deriv (deriv u) x₀ * Real.cos θ + deriv uθ x' * deriv (deriv u) x₀ * Real.sin θ := by
      linarith
    calc deriv (deriv uθ) x' * d ^ 3 = ((d * deriv (deriv uθ) x') * d) * d := by ring
      _ = deriv (deriv u) x₀ * (d * Real.cos θ + (deriv uθ x' * d) * Real.sin θ) := by
            rw [hlin]; ring
      _ = deriv (deriv u) x₀ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
            rw [hp'_mul]; dsimp [d]; ring
      _ = deriv (deriv u) x₀ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hU_sub x₀ hx₀U, hp', eq_div_of_mul_eq (pow_ne_zero 3 hd0) hq'_mul]
  exact planarGraphCurvature_planarRotationJet2 θ x₀ (u x₀) (deriv u x₀) (deriv (deriv u) x₀) hd

/-- Non-degeneracy witness (zero curvature): a flat horizontal jet has curvature `0`. -/
@[simp, grind =]
theorem planarGraphCurvature_zero : planarGraphCurvature 0 0 0 0 = 0 := by
  simp [planarGraphCurvature]

/-- Non-degeneracy witness (unit curvature): the vertex 2-jet `(0, 0, 0, 1)` of $y = \tfrac{1}{2}
x^2$ has curvature `1 ≠ 0`. -/
theorem planarGraphCurvature_unit_parabola :
    planarGraphCurvature 0 0 0 1 = 1 ∧ planarGraphCurvature 0 0 0 1 ≠ 0 := by
  have h1 : planarGraphCurvature 0 0 0 1 = 1 := by simp [planarGraphCurvature]
  exact ⟨h1, by rw [h1]; exact one_ne_zero⟩

/-- Negative benchmark: the raw second derivative `(x, y, p, q) ↦ q` is not locally invariant under
`planarRotationJet2` on `planarRotationDom` (witnessed at `θ = π / 4`, `p = 0`, `q = 1`). -/
theorem not_isLocalDifferentialInvariantOn_secondDeriv :
    ¬ IsLocalDifferentialInvariantOn planarRotationJet2 planarRotationDom
      (fun j : ℝ × ℝ × ℝ × ℝ ↦ j.2.2.2) := by
  intro hinv
  have hdom : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ planarRotationDom (Real.pi / 4) := by
    simp only [planarRotationDom, Set.mem_ofPred_eq, zero_mul, sub_zero, Real.cos_pi_div_four]
    positivity
  have heq := hinv (Real.pi / 4) (0, 0, 0, 1) hdom
  simp only [planarRotationJet2, zero_mul, sub_zero, Real.cos_pi_div_four] at heq
  have hpow : (Real.sqrt 2 / 2) ^ 3 ≠ 1 := by
    have hlt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hdiv_lt : Real.sqrt 2 / 2 < 1 := by linarith
    have hp3 : (Real.sqrt 2 / 2) ^ 3 < 1 ^ 3 :=
      pow_lt_pow_left₀ hdiv_lt (by positivity) (by decide)
    linarith
  exact hpow (div_eq_one_iff_eq (by positivity) |>.mp heq |>.symm)

end DiffeomorphActionsAndInvariants

end Manifold
