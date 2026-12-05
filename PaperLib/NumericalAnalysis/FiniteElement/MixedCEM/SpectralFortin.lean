/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.RightInverse
public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local Generalized Mixed Spectral Auxiliary Spaces and Fortin Divergence Lifting

Solves the local generalized mixed Darcy spectral problem on each coarse block $K_{I,J}$ for
arbitrary strictly positive permeability `κ` and auxiliary weight `w` (`localBubbleLift`,
`localSchurForm`, `localEigenval`, `localEigenPress`, `localEigenVel`) with the normalized
coarse-block indicator explicitly placed as the zero-eigenvalue ground mode, assembles the global
multiscale auxiliary pressure space (`auxPressureSubmodule`) and $s$-orthogonal projector
(`sProj`), and constructs the local spectral Fortin divergence lifting (`spectralGap`,
`localSpectralLift`, `spectralFortinLift`) with sharp inverse-eigenvalue Darcy stability bounds.
All declarations are proved under standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.rectIndicator`, `FiniteElement.MixedCEM.coarseIndicator`,
  `FiniteElement.MixedCEM.sum_coarseIndicator_eq_one`, `FiniteElement.MixedCEM.localBubbleLift`,
  `FiniteElement.MixedCEM.localSchurForm`: coarse-block indicator partition of unity and local
  Darcy Schur-complement form.
* `FiniteElement.MixedCEM.localEigenval`, `FiniteElement.MixedCEM.localEigenPress`,
  `FiniteElement.MixedCEM.localEigenVel`, `FiniteElement.MixedCEM.localAuxSubmodule`:
  $s_{I,J}$-orthonormal generalized mixed eigenpairs on coarse block $K_{I,J}$ with
  $\lambda_{I,J,0} = 0 < \lambda_{I,J,1} \le \cdots$.
* `FiniteElement.MixedCEM.auxPressureSubmodule`, `FiniteElement.MixedCEM.localSProj`,
  `FiniteElement.MixedCEM.sProj`: global auxiliary pressure space $Q_{\mathrm{ms}}$ and its
  $s$-orthogonal projector $\pi_s$.
* `FiniteElement.MixedCEM.spectralGap`, `FiniteElement.MixedCEM.localSpectralLift`,
  `FiniteElement.MixedCEM.spectralFortinLift`: explicit local spectral Fortin divergence lifting
  on $Q_{\mathrm{ms}}^{\perp_s}$ with sharp Darcy stability estimates.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

open scoped RealInnerProductSpace

/-! ### 1. Coarse-Block Indicators and Local Darcy Schur-Complement Lift -/

/-- Piecewise-constant indicator function $\mathbf{1}_S \in Q_h(S)$ of fine sub-rectangle `S`. -/
def rectIndicator (G : NestedGrid2D) (S : FineSubRect G) : P0Space G.fineN1 G.fineN2 :=
  restrictPressure G S 1

lemma rectIndicator_def (G : NestedGrid2D) (S : FineSubRect G) :
    rectIndicator G S = restrictPressure G S 1 := by rfl

@[simp, grind =] lemma rectIndicator_apply (G : NestedGrid2D) (S : FineSubRect G)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    rectIndicator G S i j = if (i, j) ∈ S.cells then 1 else 0 := by
  simp [rectIndicator_def]

lemma rectIndicator_mem_rectPressure (G : NestedGrid2D) (S : FineSubRect G) :
    rectIndicator G S ∈ rectPressureSubmodule G S := restrictPressure_mem G S 1

@[simp] lemma rectIndicator_fullRect (G : NestedGrid2D) : rectIndicator G G.fullRect = 1 := by
  ext i j; rw [rectIndicator_apply, G.fullRect_cells, G.fullCells_eq_univ]; simp

/-- Piecewise-constant indicator function $\mathbf{1}_{K_{I,J}} \in Q_h(K_{I,J})$ of coarse
block `(I, J)`. -/
def coarseIndicator (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    P0Space G.fineN1 G.fineN2 := rectIndicator G (G.coarseRect I J)

lemma coarseIndicator_def (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    coarseIndicator G I J = rectIndicator G (G.coarseRect I J) := by rfl

@[simp, grind =] lemma coarseIndicator_apply (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    coarseIndicator G I J i j = if (i, j) ∈ (G.coarseRect I J).cells then 1 else 0 := by
  simp [coarseIndicator_def]

lemma coarseIndicator_mem_rectPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) :
    coarseIndicator G I J ∈ rectPressureSubmodule G (G.coarseRect I J) :=
  rectIndicator_mem_rectPressure G (G.coarseRect I J)

private lemma coarseIndicator_eq_ite (G : NestedGrid2D) (p : Fin G.coarseN1 × Fin G.coarseN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    coarseIndicator G p.1 p.2 i j =
      if p = (G.coarseColOfFine i, G.coarseRowOfFine j) then 1 else 0 := by
  classical
  rw [coarseIndicator_apply]; split_ifs with hmem hp hp
  · rfl
  · obtain ⟨h1, h2⟩ := (G.mem_coarseRect_cells_iff p.1 p.2 i j).1 hmem
    exact absurd (Prod.ext h1.symm h2.symm) hp
  · rw [show p = (G.coarseColOfFine i, G.coarseRowOfFine j) from hp] at hmem
    exact absurd (G.mem_coarseRect_coarseOfFine i j) hmem
  · rfl

theorem sum_coarseIndicator_eq_one (G : NestedGrid2D) :
    ∑ p : Fin G.coarseN1 × Fin G.coarseN2, coarseIndicator G p.1 p.2 = 1 := by
  ext i j; rw [Finset.sum_apply, Finset.sum_apply]
  simp_rw [coarseIndicator_eq_ite, Finset.sum_ite_eq']; simp

lemma sFormOn_biUnion_disjoint {ι : Type*} (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (s : Finset ι) (f : ι → Finset (Fin G.fineN1 × Fin G.fineN2))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (s.biUnion f) p q = ∑ a ∈ s, sFormOn G w (f a) p q := by
  classical
  simp only [sFormOn_def, Finset.sum_biUnion hdisj]

lemma sFormOn_fullCells_eq_sum_coarseRect (G : NestedGrid2D) (w p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w G.fullCells p q =
      ∑ x : Fin G.coarseN1 × Fin G.coarseN2, sFormOn G w (G.coarseRect x.1 x.2).cells p q := by
  rw [← G.biUnion_coarseRect_cells]
  exact sFormOn_biUnion_disjoint G w Finset.univ
    (fun x : Fin G.coarseN1 × Fin G.coarseN2 ↦ (G.coarseRect x.1 x.2).cells)
    (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne) p q

@[simp] lemma sFormOn_restrictPressure_left (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (S : FineSubRect G) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w S.cells (restrictPressure G S p) q = sFormOn G w S.cells p q := by
  simp only [sFormOn_def]; exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]

@[simp] lemma sFormOn_restrictPressure_right (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (S : FineSubRect G) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w S.cells p (restrictPressure G S q) = sFormOn G w S.cells p q := by
  simp only [sFormOn_def]; exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]

lemma sFormOn_coarseIndicator_pos (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    0 < sFormOn G w (G.coarseRect I J).cells (coarseIndicator G I J) (coarseIndicator G I J) := by
  rw [sFormOn_def]
  let c₀ := (G.fineColIdx I ⟨0, G.subN1_pos⟩, G.fineRowIdx J ⟨0, G.subN2_pos⟩)
  have hc₀ : c₀ ∈ (G.coarseRect I J).cells := G.mem_coarseRect_fineIdx I J _ _
  refine Finset.sum_pos' (fun c _ ↦ ?_) ⟨c₀, hc₀, ?_⟩
  · have : G.cellArea c.1 c.2 * w c.1 c.2 * coarseIndicator G I J c.1 c.2 *
        coarseIndicator G I J c.1 c.2 =
        G.cellArea c.1 c.2 * w c.1 c.2 * coarseIndicator G I J c.1 c.2 ^ 2 := by ring
    rw [this]; exact mul_nonneg (mul_nonneg (G.cellArea_pos _ _).le (hw _ _).le) (sq_nonneg _)
  · simp only [coarseIndicator_apply, hc₀, ↓reduceIte, mul_one]
    exact mul_pos (G.cellArea_pos _ _) (hw _ _)

lemma sNormOn_coarseIndicator_pos (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    0 < sNormOn G w (G.coarseRect I J).cells (coarseIndicator G I J) := by
  rw [sNormOn_def]; exact Real.sqrt_pos.2 (sFormOn_coarseIndicator_pos G I J hw)

private def darcyBubbleDualMap (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2) :
    ↥(patchBubbleSubmodule G S) →ₗ[ℝ] Module.Dual ℝ ↥(patchBubbleSubmodule G S) where
  toFun u :=
    { toFun := fun v ↦ darcyFormOn G S.cells κ u.1 v.1
      map_add' := fun _ _ ↦ by simp [darcyFormOn_add_right]
      map_smul' := fun _ _ ↦ by simp [darcyFormOn_smul_right] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [darcyFormOn_add_left]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [darcyFormOn_smul_left]

private def darcyBubbleEquiv (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) :
    ↥(patchBubbleSubmodule G S) ≃ₗ[ℝ] Module.Dual ℝ ↥(patchBubbleSubmodule G S) := by
  have hinj : Function.Injective (darcyBubbleDualMap G S κ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have htest : darcyFormOn G S.cells κ u.1 u.1 = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 hu) u
    rw [← darcyNormSqOn_eq] at htest; by_contra hne
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ u.2 (fun h ↦ hne (Subtype.ext h))).ne' htest
  exact LinearEquiv.ofBijective (darcyBubbleDualMap G S κ) ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩

private def bFormBubbleDualRhs (G : NestedGrid2D) (S : FineSubRect G) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] Module.Dual ℝ ↥(patchBubbleSubmodule G S) where
  toFun p :=
    { toFun := fun v ↦ bFormOn G S.cells v.1 p
      map_add' := fun _ _ ↦ by simp [bFormOn_add_left]
      map_smul' := fun _ _ ↦ by simp [bFormOn_smul_left] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [bFormOn_add_right]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [bFormOn_smul_right]

private def localBubbleLiftSub (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ↥(patchBubbleSubmodule G (G.coarseRect I J)) := by
  classical
  exact if hκ : ∀ i j, 0 < κ i j then
    (darcyBubbleEquiv G (G.coarseRect I J) hκ).symm.toLinearMap.comp
      (bFormBubbleDualRhs G (G.coarseRect I J))
  else 0

/-- Local Darcy Riesz lift $T_{I,J} : Q_h \to V_{h,0}(K_{I,J})$ solving
$a_{K_{I,J}}(\kappa; T_{I,J} p, v) = b_{K_{I,J}}(v, p)$ for all $v \in V_{h,0}(K_{I,J})$. -/
def localBubbleLift (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 :=
  (patchBubbleSubmodule G (G.coarseRect I J)).subtype.comp (localBubbleLiftSub G I J κ)

theorem localBubbleLift_mem_patchBubble (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ p : P0Space G.fineN1 G.fineN2) :
    localBubbleLift G I J κ p ∈ patchBubbleSubmodule G (G.coarseRect I J) :=
  (localBubbleLiftSub G I J κ p).2

/-- Defining Riesz equation of `localBubbleLift`:
$a_{K_{I,J}}(\kappa; T_{I,J} p, v) = b_{K_{I,J}}(v, p)$ for all $v \in V_{h,0}(K_{I,J})$. -/
theorem darcyFormOn_localBubbleLift_eq {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (p : P0Space G.fineN1 G.fineN2) {v : RT0Space G.fineN1 G.fineN2}
    (hv : v ∈ patchBubbleSubmodule G (G.coarseRect I J)) :
    darcyFormOn G (G.coarseRect I J).cells κ (localBubbleLift G I J κ p) v =
      bFormOn G (G.coarseRect I J).cells v p := by
  classical
  have hsub : localBubbleLiftSub G I J κ p = (darcyBubbleEquiv G (G.coarseRect I J) hκ).symm
      (bFormBubbleDualRhs G (G.coarseRect I J) p) := by
    dsimp [localBubbleLiftSub]; rw [dite_eq_left_of_eq_true (eq_true hκ)]; rfl
  have hcongr := LinearMap.congr_fun ((darcyBubbleEquiv G (G.coarseRect I J) hκ).apply_symm_apply
    (bFormBubbleDualRhs G (G.coarseRect I J) p)) ⟨v, hv⟩
  change darcyFormOn G (G.coarseRect I J).cells κ ((darcyBubbleEquiv G (G.coarseRect I J) hκ).symm
    (bFormBubbleDualRhs G (G.coarseRect I J) p)).1 v =
    bFormOn G (G.coarseRect I J).cells v p at hcongr
  simpa [localBubbleLift, hsub] using hcongr

theorem eq_localBubbleLift_of_darcyFormOn_eq {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (p : P0Space G.fineN1 G.fineN2) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ patchBubbleSubmodule G (G.coarseRect I J))
    (heq : ∀ v ∈ patchBubbleSubmodule G (G.coarseRect I J),
      darcyFormOn G (G.coarseRect I J).cells κ u v = bFormOn G (G.coarseRect I J).cells v p) :
    u = localBubbleLift G I J κ p := by
  let diff := u - localBubbleLift G I J κ p
  have hmem : diff ∈ patchBubbleSubmodule G (G.coarseRect I J) :=
    (patchBubbleSubmodule G (G.coarseRect I J)).sub_mem hu
      (localBubbleLift_mem_patchBubble G I J κ p)
  have h0 : darcyNormSqOn G (G.coarseRect I J).cells κ diff = 0 := by
    rw [darcyNormSqOn_eq, darcyFormOn_sub_left, heq diff hmem,
      darcyFormOn_localBubbleLift_eq hκ p hmem, sub_self]
  by_contra hne
  exact (darcyNormSqOn_pos_of_mem_patchBubble hκ hmem (sub_ne_zero.2 hne)).ne' h0

@[simp] lemma localBubbleLift_restrictPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ p : P0Space G.fineN1 G.fineN2) :
    localBubbleLift G I J κ (restrictPressure G (G.coarseRect I J) p) =
      localBubbleLift G I J κ p := by
  classical
  by_cases hκ : ∀ i j, 0 < κ i j
  · refine eq_localBubbleLift_of_darcyFormOn_eq hκ p
      (localBubbleLift_mem_patchBubble G I J κ _) fun v hv ↦ ?_
    rw [darcyFormOn_localBubbleLift_eq hκ _ hv, bFormOn_restrictPressure]
  · simp [localBubbleLift, localBubbleLiftSub, hκ]

@[simp] theorem localBubbleLift_const (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ : P0Space G.fineN1 G.fineN2) (c : ℝ) :
    localBubbleLift G I J κ (fun _ _ ↦ c) = 0 := by
  classical
  by_cases hκ : ∀ i j, 0 < κ i j
  · symm; refine eq_localBubbleLift_of_darcyFormOn_eq hκ (fun _ _ ↦ c)
      (patchBubbleSubmodule G (G.coarseRect I J)).zero_mem fun v hv ↦ ?_
    rw [darcyFormOn_zero_left, bFormOn_const_eq_zero_of_mem_patchBubble hv]
  · simp [localBubbleLift, localBubbleLiftSub, hκ]

@[simp] theorem localBubbleLift_coarseIndicator (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ : P0Space G.fineN1 G.fineN2) :
    localBubbleLift G I J κ (coarseIndicator G I J) = 0 := by
  rw [coarseIndicator_def, rectIndicator_def, localBubbleLift_restrictPressure]
  exact localBubbleLift_const G I J κ 1

/-- `localBubbleLift` vanishes on `p` iff `p` has zero mean-free part on `K_{I,J}`. -/
theorem localBubbleLift_eq_zero_iff {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (p : P0Space G.fineN1 G.fineN2) :
    localBubbleLift G I J κ p = 0 ↔ zeroMeanProj G (G.coarseRect I J) p = 0 := by
  constructor
  · intro h0; refine zeroMeanProj_eq_zero_of_forall_bFormOn_eq_zero fun v hv ↦ ?_
    rw [← darcyFormOn_localBubbleLift_eq hκ p hv, h0, darcyFormOn_zero_left]
  · intro hz; symm
    refine eq_localBubbleLift_of_darcyFormOn_eq hκ p
      (patchBubbleSubmodule G (G.coarseRect I J)).zero_mem fun v hv ↦ ?_
    rw [darcyFormOn_zero_left, ← bFormOn_zeroMeanProj_of_mem_patchBubble hv, hz,
      bFormOn_zero_right]

/-- Local Darcy Schur-complement bilinear form
$d_{I,J}(p, q) = b_{K_{I,J}}(T_{I,J} p, q)$ on coarse block `(I, J)`. -/
def localSchurForm (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ p q : P0Space G.fineN1 G.fineN2) : ℝ :=
  bFormOn G (G.coarseRect I J).cells (localBubbleLift G I J κ p) q

lemma localSchurForm_def (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ p q : P0Space G.fineN1 G.fineN2) :
    localSchurForm G I J κ p q =
      bFormOn G (G.coarseRect I J).cells (localBubbleLift G I J κ p) q := by rfl

/-- Symmetry identity $d_{I,J}(p, q) = a_{K_{I,J}}(\kappa; T_{I,J} p, T_{I,J} q)$. -/
theorem localSchurForm_eq_darcyFormOn {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (p q : P0Space G.fineN1 G.fineN2) :
    localSchurForm G I J κ p q =
      darcyFormOn G (G.coarseRect I J).cells κ
        (localBubbleLift G I J κ p) (localBubbleLift G I J κ q) := by
  rw [darcyFormOn_symm,
    darcyFormOn_localBubbleLift_eq hκ q (localBubbleLift_mem_patchBubble G I J κ p),
    localSchurForm_def]

theorem localSchurForm_symm {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (p q : P0Space G.fineN1 G.fineN2) :
    localSchurForm G I J κ p q = localSchurForm G I J κ q p := by
  rw [localSchurForm_eq_darcyFormOn hκ p q, localSchurForm_eq_darcyFormOn hκ q p,
    darcyFormOn_symm]

theorem localSchurForm_self_nonneg {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (p : P0Space G.fineN1 G.fineN2) :
    0 ≤ localSchurForm G I J κ p p := by
  rw [localSchurForm_eq_darcyFormOn hκ p p]; exact darcyFormOn_self_nonneg G _ hκ _

theorem localSchurForm_self_eq_zero_iff {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (p : P0Space G.fineN1 G.fineN2) :
    localSchurForm G I J κ p p = 0 ↔ zeroMeanProj G (G.coarseRect I J) p = 0 := by
  rw [localSchurForm_eq_darcyFormOn hκ p p, ← darcyNormSqOn_eq, ← localBubbleLift_eq_zero_iff hκ]
  constructor
  · intro h0; by_contra hne
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ
      (localBubbleLift_mem_patchBubble G I J κ p) hne).ne' h0
  · intro h0; rw [h0, darcyNormSqOn_eq, darcyFormOn_zero_left]

@[simp] lemma localSchurForm_coarseIndicator_left (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ q : P0Space G.fineN1 G.fineN2) :
    localSchurForm G I J κ (coarseIndicator G I J) q = 0 := by
  rw [localSchurForm_def, localBubbleLift_coarseIndicator, bFormOn_zero_left]

/-! ### 2. Local Generalized Mixed Eigenproblem on Coarse Block $K_{I,J}$ -/

private abbrev LocalIdx (G : NestedGrid2D) : Type := Fin G.subN1 × Fin G.subN2

private abbrev LocalEucl (G : NestedGrid2D) : Type := EuclideanSpace ℝ (LocalIdx G)

private lemma fineColIdx_coarseColOfFine (G : NestedGrid2D) (i : Fin G.fineN1) :
    G.fineColIdx (G.coarseColOfFine i) ⟨i.1 % G.subN1, Nat.mod_lt _ G.subN1_pos⟩ = i := by
  ext; rw [G.fineColIdx_val, G.coarseColOfFine_val]
  dsimp; rw [mul_comm]; exact Nat.div_add_mod _ _

private lemma fineRowIdx_coarseRowOfFine (G : NestedGrid2D) (j : Fin G.fineN2) :
    G.fineRowIdx (G.coarseRowOfFine j) ⟨j.1 % G.subN2, Nat.mod_lt _ G.subN2_pos⟩ = j := by
  ext; rw [G.fineRowIdx_val, G.coarseRowOfFine_val]
  dsimp; rw [mul_comm]; exact Nat.div_add_mod _ _

private lemma sum_coarseRect_cells_eq_localIdx (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (f : Fin G.fineN1 × Fin G.fineN2 → ℝ) :
    ∑ c ∈ (G.coarseRect I J).cells, f c =
      ∑ kl : LocalIdx G, f (G.fineColIdx I kl.1, G.fineRowIdx J kl.2) := by
  symm
  refine Finset.sum_bij (fun (kl : LocalIdx G) _ ↦ (G.fineColIdx I kl.1, G.fineRowIdx J kl.2))
    (fun kl _ ↦ G.mem_coarseRect_fineIdx I J kl.1 kl.2) (fun kl₁ _ kl₂ _ heq ↦ ?_)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    rw [G.fineColIdx_val, G.fineColIdx_val] at hv1
    rw [G.fineRowIdx_val, G.fineRowIdx_val] at hv2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨rfl, rfl⟩ := (G.mem_coarseRect_cells_iff I J c.1 c.2).1 hc
    exact ⟨(⟨c.1.1 % G.subN1, Nat.mod_lt _ G.subN1_pos⟩,
      ⟨c.2.1 % G.subN2, Nat.mod_lt _ G.subN2_pos⟩), Finset.mem_univ _,
      Prod.ext (fineColIdx_coarseColOfFine G c.1) (fineRowIdx_coarseRowOfFine G c.2)⟩

private def cellScale (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (w : P0Space G.fineN1 G.fineN2) (kl : LocalIdx G) : ℝ :=
  Real.sqrt (G.cellArea (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) *
    w (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2))

private lemma cellScale_pos (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) (kl : LocalIdx G) :
    0 < cellScale G I J w kl := Real.sqrt_pos.2 (mul_pos (G.cellArea_pos _ _) (hw _ _))

private lemma sq_cellScale (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) (kl : LocalIdx G) :
    cellScale G I J w kl ^ 2 = G.cellArea (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) *
      w (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) :=
  Real.sq_sqrt (mul_pos (G.cellArea_pos _ _) (hw _ _)).le

private def toLocalEucl (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (w : P0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 →ₗ[ℝ] LocalEucl G where
  toFun q := WithLp.toLp 2 fun kl ↦
    cellScale G I J w kl * q (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2)
  map_add' p q := by ext kl; simp [mul_add]
  map_smul' c q := by ext kl; simp; ring

private def fromLocalEucl (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (w : P0Space G.fineN1 G.fineN2) : LocalEucl G →ₗ[ℝ] P0Space G.fineN1 G.fineN2 where
  toFun x i j := if (i, j) ∈ (G.coarseRect I J).cells then
    let kl : LocalIdx G :=
      (⟨i.1 % G.subN1, Nat.mod_lt _ G.subN1_pos⟩, ⟨j.1 % G.subN2, Nat.mod_lt _ G.subN2_pos⟩)
    (cellScale G I J w kl)⁻¹ * x.ofLp kl else 0
  map_add' x y := by ext i j; dsimp; split_ifs <;> simp [mul_add]
  map_smul' c x := by ext i j; dsimp; split_ifs <;> ring

private lemma fromLocalEucl_mem_rectPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (w : P0Space G.fineN1 G.fineN2) (x : LocalEucl G) :
    fromLocalEucl G I J w x ∈ rectPressureSubmodule G (G.coarseRect I J) := by
  rw [mem_rectPressureSubmodule_iff]; intro i j hij
  change (if (i, j) ∈ (G.coarseRect I J).cells then _ else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hij

private lemma fromLocalEucl_fineIdx (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (w : P0Space G.fineN1 G.fineN2) (x : LocalEucl G) (kl : LocalIdx G) :
    fromLocalEucl G I J w x (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) =
      (cellScale G I J w kl)⁻¹ * x.ofLp kl := by
  dsimp [fromLocalEucl]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (G.mem_coarseRect_fineIdx I J kl.1 kl.2) h]
  have hkl : (⟨(G.fineColIdx I kl.1).1 % G.subN1, Nat.mod_lt _ G.subN1_pos⟩,
      ⟨(G.fineRowIdx J kl.2).1 % G.subN2, Nat.mod_lt _ G.subN2_pos⟩) = kl := by
    ext <;> dsimp
    · rw [G.fineColIdx_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt kl.1.2]
    · rw [G.fineRowIdx_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt kl.2.2]
  rw [hkl]

private lemma toLocalEucl_fromLocalEucl (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    (x : LocalEucl G) : toLocalEucl G I J w (fromLocalEucl G I J w x) = x := by
  ext kl; change cellScale G I J w kl *
      fromLocalEucl G I J w x (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) = x.ofLp kl
  rw [fromLocalEucl_fineIdx, mul_inv_cancel_left₀ (cellScale_pos G I J hw kl).ne']

private lemma fromLocalEucl_toLocalEucl (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    (q : P0Space G.fineN1 G.fineN2) :
    fromLocalEucl G I J w (toLocalEucl G I J w q) = restrictPressure G (G.coarseRect I J) q := by
  ext i j; rw [restrictPressure_apply]; dsimp [fromLocalEucl, toLocalEucl]; split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := (G.mem_coarseRect_cells_iff I J i j).1 hij
    let kl : LocalIdx G :=
      (⟨i.1 % G.subN1, Nat.mod_lt _ G.subN1_pos⟩, ⟨j.1 % G.subN2, Nat.mod_lt _ G.subN2_pos⟩)
    change (cellScale G _ _ w kl)⁻¹ * (cellScale G _ _ w kl * q _ _) = q i j
    rw [inv_mul_cancel_left₀ (cellScale_pos G _ _ hw kl).ne',
      fineColIdx_coarseColOfFine, fineRowIdx_coarseRowOfFine]
  · rfl

private lemma inner_toLocalEucl (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    (p q : P0Space G.fineN1 G.fineN2) :
    ⟪toLocalEucl G I J w p, toLocalEucl G I J w q⟫ =
      sFormOn G w (G.coarseRect I J).cells p q := by
  rw [PiLp.inner_apply, sFormOn_def, sum_coarseRect_cells_eq_localIdx]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_; simp only [RCLike.inner_apply, conj_trivial]
  change (cellScale G I J w kl * q (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2)) *
      (cellScale G I J w kl * p (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2)) = _
  calc _ = cellScale G I J w kl ^ 2 * p (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) *
          q (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) := by ring
    _ = _ := by rw [sq_cellScale G I J hw kl]

private def localSchurEuclOp (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) : LocalEucl G →ₗ[ℝ] LocalEucl G where
  toFun x := WithLp.toLp 2 fun kl ↦
    G.cellArea (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2) * (cellScale G I J w kl)⁻¹ *
      RT0Space.divOp G (localBubbleLift G I J κ (fromLocalEucl G I J w x))
        (G.fineColIdx I kl.1) (G.fineRowIdx J kl.2)
  map_add' x y := by
    ext kl; simp only [PiLp.add_apply]; rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply]
    ring
  map_smul' c x := by
    ext kl; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma inner_localSchurEuclOp (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (x y : LocalEucl G) :
    ⟪localSchurEuclOp G I J κ w x, y⟫ =
      localSchurForm G I J κ (fromLocalEucl G I J w x) (fromLocalEucl G I J w y) := by
  rw [PiLp.inner_apply, localSchurForm_def, bFormOn_def, sum_coarseRect_cells_eq_localIdx]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; rw [fromLocalEucl_fineIdx]
  change y.ofLp kl * (G.cellArea _ _ * (cellScale G I J w kl)⁻¹ *
      RT0Space.divOp G (localBubbleLift G I J κ (fromLocalEucl G I J w x)) _ _) = _
  ring

private lemma isSymmetric_localSchurEuclOp (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (w : P0Space G.fineN1 G.fineN2) : (localSchurEuclOp G I J κ w).IsSymmetric := fun x y ↦ by
  change ⟪localSchurEuclOp G I J κ w x, y⟫ = ⟪x, localSchurEuclOp G I J κ w y⟫
  rw [inner_localSchurEuclOp, real_inner_comm, inner_localSchurEuclOp, localSchurForm_symm hκ]

private def groundEuclVec (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (w : P0Space G.fineN1 G.fineN2) : LocalEucl G :=
  toLocalEucl G I J w
    ((sNormOn G w (G.coarseRect I J).cells (coarseIndicator G I J))⁻¹ • coarseIndicator G I J)

private lemma inner_groundEuclVec_self (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    ⟪groundEuclVec G I J w, groundEuclVec G I J w⟫ = 1 := by
  dsimp [groundEuclVec]
  rw [inner_toLocalEucl G I J hw, sFormOn_smul_left, sFormOn_smul_right,
    ← sq_sNormOn G (fun i j ↦ (hw i j).le)]
  have hpos := (sNormOn_coarseIndicator_pos G I J hw).ne'; field_simp

private lemma groundEuclVec_ne_zero (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    groundEuclVec G I J w ≠ 0 := fun h0 ↦ by
  have h1 := inner_groundEuclVec_self G I J hw
  rw [h0, inner_zero_left] at h1; exact zero_ne_one h1

private lemma localSchurEuclOp_groundEuclVec (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ : P0Space G.fineN1 G.fineN2)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    localSchurEuclOp G I J κ w (groundEuclVec G I J w) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).1
  change ⟪localSchurEuclOp G I J κ w (groundEuclVec G I J w),
    localSchurEuclOp G I J κ w (groundEuclVec G I J w)⟫ = 0
  rw [inner_localSchurEuclOp]
  have hf : fromLocalEucl G I J w (groundEuclVec G I J w) =
      (sNormOn G w (G.coarseRect I J).cells (coarseIndicator G I J))⁻¹ •
        coarseIndicator G I J := by
    dsimp [groundEuclVec]
    rw [fromLocalEucl_toLocalEucl G I J hw, restrictPressure_eq_self
      ((rectPressureSubmodule G _).smul_mem _ (coarseIndicator_mem_rectPressure G I J))]
  rw [hf, localSchurForm_def, map_smul, localBubbleLift_coarseIndicator, smul_zero,
    bFormOn_zero_left]

private abbrev GroundOrthSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (w : P0Space G.fineN1 G.fineN2) : Submodule ℝ (LocalEucl G) :=
  (Submodule.span ℝ {groundEuclVec G I J w})ᗮ

private lemma localSchurEuclOp_mem_groundOrth (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    {u : LocalEucl G} (_hu : u ∈ GroundOrthSubmodule G I J w) :
    localSchurEuclOp G I J κ w u ∈ GroundOrthSubmodule G I J w := by
  rw [Submodule.mem_orthogonal]; intro z hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [inner_smul_left, RCLike.conj_to_real, ← isSymmetric_localSchurEuclOp G I J hκ w,
    localSchurEuclOp_groundEuclVec G I J κ hw, inner_zero_left, mul_zero]

private def localSchurOrthOp (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    ↥(GroundOrthSubmodule G I J w) →ₗ[ℝ] ↥(GroundOrthSubmodule G I J w) :=
  (localSchurEuclOp G I J κ w).restrict fun _ hu ↦ localSchurEuclOp_mem_groundOrth G I J hκ hw hu

private lemma isSymmetric_localSchurOrthOp (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    (localSchurOrthOp G I J hκ hw).IsSymmetric := fun u v ↦
  isSymmetric_localSchurEuclOp G I J hκ w u.1 v.1

private lemma finrank_groundOrthSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j) :
    Module.finrank ℝ ↥(GroundOrthSubmodule G I J w) = G.subN1 * G.subN2 - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {groundEuclVec G I J w})
  have hspan : Module.finrank ℝ ↥(Submodule.span ℝ {groundEuclVec G I J w}) = 1 :=
    finrank_span_singleton (groundEuclVec_ne_zero G I J hw)
  have hE : Module.finrank ℝ (LocalEucl G) = G.subN1 * G.subN2 := by
    rw [finrank_euclideanSpace]; simp [LocalIdx]
  rw [hspan, hE] at hsum; exact Nat.eq_sub_of_add_eq' hsum

private def localEuclEigenvec (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    (m : Fin (G.subN1 * G.subN2)) : LocalEucl G :=
  if hm : m.1 = 0 then groundEuclVec G I J w
  else ((isSymmetric_localSchurOrthOp G I J hκ hw).eigenvectorBasis
    (finrank_groundOrthSubmodule G I J hw) (⟨m.1 - 1, by omega⟩ : Fin _).rev : LocalEucl G)

/-- Nondecreasingly ordered eigenvalue $\lambda_{I,J,m}$ ($0 \le m < m_1 m_2$) of the local
generalized mixed spectral problem on coarse block `K_{I,J}` with weight `w`. -/
def localEigenval (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) : ℝ := by
  classical
  exact if h : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j) then
    if hm : m.1 = 0 then 0
    else (isSymmetric_localSchurOrthOp G I J h.1 h.2).eigenvalues
      (finrank_groundOrthSubmodule G I J h.2) (⟨m.1 - 1, by omega⟩ : Fin _).rev
  else 0

/-- $s_{I,J}$-orthonormal pressure eigenfunction $p_{I,J,m} \in Q_h(K_{I,J})$
($0 \le m < m_1 m_2$) extended by zero outside `K_{I,J}`, with mode `0` along
`coarseIndicator G I J`. -/
def localEigenPress (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) :
    P0Space G.fineN1 G.fineN2 := by
  classical
  exact if h : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j) then
    fromLocalEucl G I J w (localEuclEigenvec G I J h.1 h.2 m)
  else if m.1 = 0 then coarseIndicator G I J else 0

/-- Bubble velocity eigenfunction $\phi_{I,J,m} = T_{I,J} p_{I,J,m} \in V_{h,0}(K_{I,J})$
associated with `localEigenPress G I J κ w m`. -/
def localEigenVel (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) :
    RT0Space G.fineN1 G.fineN2 := localBubbleLift G I J κ (localEigenPress G I J κ w m)

lemma localEigenVel_def (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) :
    localEigenVel G I J κ w m = localBubbleLift G I J κ (localEigenPress G I J κ w m) := by rfl

theorem localEigenPress_mem_rectPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) :
    localEigenPress G I J κ w m ∈ rectPressureSubmodule G (G.coarseRect I J) := by
  classical
  dsimp [localEigenPress]; split_ifs
  · exact fromLocalEucl_mem_rectPressure G I J w _
  · exact coarseIndicator_mem_rectPressure G I J
  · exact (rectPressureSubmodule G (G.coarseRect I J)).zero_mem

theorem localEigenVel_mem_patchBubble (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) :
    localEigenVel G I J κ w m ∈ patchBubbleSubmodule G (G.coarseRect I J) :=
  localBubbleLift_mem_patchBubble G I J κ _

private lemma localEigenPress_eq_fromLocalEucl {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (m : Fin (G.subN1 * G.subN2)) :
    localEigenPress G I J κ w m = fromLocalEucl G I J w (localEuclEigenvec G I J hκ hw m) := by
  classical
  dsimp [localEigenPress]; exact dite_eq_left_of_eq_true (eq_true ⟨hκ, hw⟩)

private lemma toLocalEucl_localEigenPress {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (m : Fin (G.subN1 * G.subN2)) :
    toLocalEucl G I J w (localEigenPress G I J κ w m) = localEuclEigenvec G I J hκ hw m := by
  rw [localEigenPress_eq_fromLocalEucl hκ hw, toLocalEucl_fromLocalEucl G I J hw]

private lemma localSchurEuclOp_localEuclEigenvec {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (m : Fin (G.subN1 * G.subN2)) :
    localSchurEuclOp G I J κ w (localEuclEigenvec G I J hκ hw m) =
      localEigenval G I J κ w m • localEuclEigenvec G I J hκ hw m := by
  classical
  have hval : localEigenval G I J κ w m = if hm : m.1 = 0 then 0
      else (isSymmetric_localSchurOrthOp G I J hκ hw).eigenvalues
        (finrank_groundOrthSubmodule G I J hw) (⟨m.1 - 1, by omega⟩ : Fin _).rev := by
    dsimp [localEigenval]; exact dite_eq_left_of_eq_true (eq_true ⟨hκ, hw⟩)
  rw [hval]; dsimp [localEuclEigenvec]; split_ifs with hm
  · rw [localSchurEuclOp_groundEuclVec G I J κ hw, zero_smul]
  · exact congrArg Subtype.val ((isSymmetric_localSchurOrthOp G I J hκ hw).apply_eigenvectorBasis
      (finrank_groundOrthSubmodule G I J hw) (⟨m.1 - 1, by omega⟩ : Fin _).rev)

/-- Ground mode formula $p_{I,J,0} = \|\mathbf{1}_{K_{I,J}}\|_{s_{I,J}}^{-1}\mathbf{1}_{K_{I,J}}$
when `κ, w > 0`. -/
theorem localEigenPress_zero_eq {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j) :
    localEigenPress G I J κ w ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩ =
      (sNormOn G w (G.coarseRect I J).cells (coarseIndicator G I J))⁻¹ •
        coarseIndicator G I J := by
  rw [localEigenPress_eq_fromLocalEucl hκ hw]; dsimp [localEuclEigenvec, groundEuclVec]
  rw [fromLocalEucl_toLocalEucl G I J hw]
  exact restrictPressure_eq_self ((rectPressureSubmodule G _).smul_mem _
    (coarseIndicator_mem_rectPressure G I J))

/-- Ground eigenvalue $\lambda_{I,J,0} = 0$. -/
@[simp] theorem localEigenval_zero (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) :
    localEigenval G I J κ w ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩ = 0 := by
  classical
  simp [localEigenval]

/-- Ground velocity mode $\phi_{I,J,0} = 0$. -/
@[simp] theorem localEigenVel_zero (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) :
    localEigenVel G I J κ w ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩ = 0 := by
  classical
  by_cases h : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j)
  · rw [localEigenVel_def, localEigenPress_zero_eq h.1 h.2, map_smul,
      localBubbleLift_coarseIndicator, smul_zero]
  · have hp : localEigenPress G I J κ w ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩ =
        coarseIndicator G I J := by
      dsimp [localEigenPress]; rw [dite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    rw [localEigenVel_def, hp, localBubbleLift_coarseIndicator]

/-- First variational equation of the local generalized mixed eigenproblem:
$a_{K_{I,J}}(\kappa; \phi_{I,J,m}, v) - b_{K_{I,J}}(v, p_{I,J,m}) = 0$ for all
$v \in V_{h,0}(K_{I,J})$. -/
theorem darcyFormOn_localEigenVel_sub_bFormOn_eq_zero {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2))
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G (G.coarseRect I J)) :
    darcyFormOn G (G.coarseRect I J).cells κ (localEigenVel G I J κ w m) v -
      bFormOn G (G.coarseRect I J).cells v (localEigenPress G I J κ w m) = 0 := by
  rw [localEigenVel_def, darcyFormOn_localBubbleLift_eq hκ _ hv, sub_self]

/-- Second variational equation of the local generalized mixed eigenproblem:
$b_{K_{I,J}}(\phi_{I,J,m}, q) = \lambda_{I,J,m}\,s_{I,J}(p_{I,J,m}, q)$ for all $q \in Q_h$. -/
theorem bFormOn_localEigenVel_eq {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (m : Fin (G.subN1 * G.subN2)) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G (G.coarseRect I J).cells (localEigenVel G I J κ w m) q =
      localEigenval G I J κ w m *
        sFormOn G w (G.coarseRect I J).cells (localEigenPress G I J κ w m) q := by
  rw [← bFormOn_restrictPressure, ← fromLocalEucl_toLocalEucl G I J hw q, localEigenVel_def,
    ← localSchurForm_def, localEigenPress_eq_fromLocalEucl hκ hw, ← inner_localSchurEuclOp,
    localSchurEuclOp_localEuclEigenvec hκ hw, inner_smul_left, RCLike.conj_to_real,
    ← toLocalEucl_localEigenPress hκ hw, inner_toLocalEucl G I J hw,
    toLocalEucl_localEigenPress hκ hw, ← localEigenPress_eq_fromLocalEucl hκ hw]

/-- $s_{I,J}$-orthonormality of `{localEigenPress G I J κ w m}` on `K_{I,J}`. -/
theorem sFormOn_localEigenPress {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (m n : Fin (G.subN1 * G.subN2)) :
    sFormOn G w (G.coarseRect I J).cells
      (localEigenPress G I J κ w m) (localEigenPress G I J κ w n) =
      if m = n then 1 else 0 := by
  rw [← inner_toLocalEucl G I J hw, toLocalEucl_localEigenPress hκ hw,
    toLocalEucl_localEigenPress hκ hw]; dsimp [localEuclEigenvec]
  by_cases hm : m.1 = 0 <;> by_cases hn : n.1 = 0
  · have hmn : m = n := Fin.ext (hm.trans hn.symm)
    rw [dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true hn),
      ite_eq_left_iff.mpr fun h ↦ absurd hmn h]; exact inner_groundEuclVec_self G I J hw
  · have hmn : m ≠ n := fun h ↦ hn (congrArg Fin.val h ▸ hm)
    rw [dite_eq_left_of_eq_true (eq_true hm), dite_eq_right_of_eq_false (eq_false hn),
      ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
    exact (Submodule.mem_orthogonal _ _ |>.1 ((isSymmetric_localSchurOrthOp G I J hκ hw
      ).eigenvectorBasis (finrank_groundOrthSubmodule G I J hw)
      (⟨n.1 - 1, by omega⟩ : Fin _).rev).2) _ (Submodule.mem_span_singleton_self _)
  · have hmn : m ≠ n := fun h ↦ hm (congrArg Fin.val h.symm ▸ hn)
    rw [dite_eq_right_of_eq_false (eq_false hm), dite_eq_left_of_eq_true (eq_true hn),
      ite_eq_right_iff.mpr fun h ↦ absurd h hmn, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _ |>.1 ((isSymmetric_localSchurOrthOp G I J hκ hw
      ).eigenvectorBasis (finrank_groundOrthSubmodule G I J hw)
      (⟨m.1 - 1, by omega⟩ : Fin _).rev).2) _ (Submodule.mem_span_singleton_self _)
  · rw [dite_eq_right_of_eq_false (eq_false hm), dite_eq_right_of_eq_false (eq_false hn)]
    let b := (isSymmetric_localSchurOrthOp G I J hκ hw).eigenvectorBasis
      (finrank_groundOrthSubmodule G I J hw)
    let im : Fin (G.subN1 * G.subN2 - 1) := (⟨m.1 - 1, by omega⟩ : Fin _).rev
    let in_ : Fin (G.subN1 * G.subN2 - 1) := (⟨n.1 - 1, by omega⟩ : Fin _).rev
    change ⟪(b im : LocalEucl G), (b in_ : LocalEucl G)⟫ = if m = n then 1 else 0
    rw [← Submodule.coe_inner]
    by_cases hmn : m = n
    · subst hmn; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (orthonormal_iff_ite.1 b.orthonormal im im).trans (ite_eq_left rfl)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      exact b.orthonormal.2 fun heq ↦ hmn (Fin.ext
        (by have := congrArg Fin.val (Fin.rev_injective heq); dsimp at this; omega))

/-- Darcy orthogonality
$a_{K_{I,J}}(\kappa; \phi_{I,J,m}, \phi_{I,J,n}) = \lambda_{I,J,m} \delta_{m,n}$. -/
theorem darcyFormOn_localEigenVel {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (m n : Fin (G.subN1 * G.subN2)) :
    darcyFormOn G (G.coarseRect I J).cells κ
      (localEigenVel G I J κ w m) (localEigenVel G I J κ w n) =
      if m = n then localEigenval G I J κ w m else 0 := by
  rw [darcyFormOn_symm, localEigenVel_def G I J κ w n,
    darcyFormOn_localBubbleLift_eq hκ _ (localEigenVel_mem_patchBubble G I J κ w m),
    bFormOn_localEigenVel_eq hκ hw, sFormOn_localEigenPress hκ hw]; split_ifs <;> ring

/-- Strict positivity $\lambda_{I,J,m} > 0$ for every excited mode $m \ge 1$ when `κ, w > 0`. -/
theorem localEigenval_pos_of_pos {G : NestedGrid2D} {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {m : Fin (G.subN1 * G.subN2)} (hm : 0 < m.1) : 0 < localEigenval G I J κ w m := by
  have hnn : 0 ≤ localEigenval G I J κ w m := by
    have hd := darcyFormOn_localEigenVel (I := I) (J := J) hκ hw m m
    simp only [↓reduceIte] at hd; rw [← hd]; exact darcyFormOn_self_nonneg G _ hκ _
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hd := darcyFormOn_localEigenVel (I := I) (J := J) hκ hw m m
  simp only [↓reduceIte, ← hzero, ← darcyNormSqOn_eq] at hd
  have hzm := (localSchurForm_self_eq_zero_iff hκ _).1 (by
    rw [localSchurForm_eq_darcyFormOn hκ, ← darcyNormSqOn_eq, ← localEigenVel_def, hd.symm])
  have hp_eq : localEigenPress G I J κ w m =
      rectMean G (G.coarseRect I J) (localEigenPress G I J κ w m) • coarseIndicator G I J := by
    ext i j; have hzm_ij := congrFun (congrFun hzm i) j; rw [zeroMeanProj_apply] at hzm_ij
    change _ = rectMean G (G.coarseRect I J) (localEigenPress G I J κ w m) *
      coarseIndicator G I J i j
    rw [coarseIndicator_apply]; split_ifs at hzm_ij ⊢ with hij
    · change localEigenPress G I J κ w m i j -
        rectMean G (G.coarseRect I J) (localEigenPress G I J κ w m) = 0 at hzm_ij; linarith
    · rw [mul_zero]
      exact mem_rectPressureSubmodule_iff.1 (localEigenPress_mem_rectPressure G I J κ w m) i j hij
  let c := rectMean G (G.coarseRect I J) (localEigenPress G I J κ w m) *
    sNormOn G w (G.coarseRect I J).cells (coarseIndicator G I J)
  have heucl : localEuclEigenvec G I J hκ hw m = c • groundEuclVec G I J w := by
    rw [← toLocalEucl_localEigenPress hκ hw, hp_eq]; dsimp [groundEuclVec, c]
    rw [map_smul, map_smul, smul_smul]; congr 1
    have hpos := (sNormOn_coarseIndicator_pos G I J hw).ne'; field_simp
  have horth : localEuclEigenvec G I J hκ hw m ∈ GroundOrthSubmodule G I J w := by
    dsimp [localEuclEigenvec]; rw [dite_eq_right_of_eq_false (eq_false hm.ne')]
    exact ((isSymmetric_localSchurOrthOp G I J hκ hw).eigenvectorBasis _ _).2
  have hbot : localEuclEigenvec G I J hκ hw m = 0 := by
    rw [← Submodule.mem_bot ℝ, ← Submodule.inf_orthogonal_eq_bot
      (K := Submodule.span ℝ {groundEuclVec G I J w})]
    exact ⟨by rw [heucl]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _),
      horth⟩
  have h1 := sFormOn_localEigenPress (I := I) (J := J) hκ hw m m
  rw [← inner_toLocalEucl G I J hw, toLocalEucl_localEigenPress hκ hw, hbot,
    inner_zero_left] at h1; simp at h1

/-- Nonnegativity $\lambda_{I,J,m} \ge 0$ for all `m`. -/
theorem localEigenval_nonneg (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (m : Fin (G.subN1 * G.subN2)) :
    0 ≤ localEigenval G I J κ w m := by
  classical
  by_cases h : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j)
  · rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [show m = ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩ from Fin.ext hm0, localEigenval_zero]
    · exact (localEigenval_pos_of_pos h.1 h.2 hm_pos).le
  · simp [localEigenval, h]

/-- Nondecreasing eigenvalue ordering $\lambda_{I,J,m_1} \le \lambda_{I,J,m_2}$ for
$m_1 \le m_2$. -/
theorem localEigenval_monotone (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) : Monotone (localEigenval G I J κ w) := by
  intro m₁ m₂ hm
  classical
  by_cases h : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j)
  · rcases Nat.eq_zero_or_pos m₁.1 with hm₁0 | hm₁_pos
    · rw [show m₁ = ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩ from Fin.ext hm₁0,
        localEigenval_zero]; exact localEigenval_nonneg G I J κ w m₂
    · have hm₂_pos : 0 < m₂.1 := lt_of_lt_of_le hm₁_pos hm
      have hv : ∀ m : Fin (G.subN1 * G.subN2), 0 < m.1 → localEigenval G I J κ w m =
          (isSymmetric_localSchurOrthOp G I J h.1 h.2).eigenvalues
            (finrank_groundOrthSubmodule G I J h.2) (⟨m.1 - 1, by omega⟩ : Fin _).rev := by
        intro m hmp; dsimp [localEigenval]
        rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_right_of_eq_false (eq_false hmp.ne')]
      rw [hv m₁ hm₁_pos, hv m₂ hm₂_pos]
      exact (isSymmetric_localSchurOrthOp G I J h.1 h.2).eigenvalues_antitone _
        (Fin.rev_le_rev.2 (Fin.le_def.2 (by dsimp; have : m₁.1 ≤ m₂.1 := hm; omega)))
  · simp [localEigenval, h]

/-- Completeness of `{localEigenPress G I J κ w m}` on `Q_h(K_{I,J})`: for any $q \in Q_h$,
$\chi_{K_{I,J}} q = \sum_m s_{I,J}(q, p_{I,J,m})\,p_{I,J,m}$. -/
theorem restrictPressure_eq_sum_localEigenPress {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (q : P0Space G.fineN1 G.fineN2) :
    restrictPressure G (G.coarseRect I J) q =
      ∑ m : Fin (G.subN1 * G.subN2),
        sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) •
          localEigenPress G I J κ w m := by
  let v := localEuclEigenvec G I J hκ hw
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n; dsimp [v]
    rw [← toLocalEucl_localEigenPress hκ hw m, ← toLocalEucl_localEigenPress hκ hw n,
      inner_toLocalEucl G I J hw, sFormOn_localEigenPress hκ hw]
  have hcard : Fintype.card (Fin (G.subN1 * G.subN2)) = Module.finrank ℝ (LocalEucl G) := by
    rw [finrank_euclideanSpace]; simp [LocalIdx]
  let bm := basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard
  let b := bm.toOrthonormalBasis
    (by simpa [bm, coe_basisOfLinearIndependentOfCardEqFinrank'] using hv_orth)
  have hb_apply : ∀ m, b m = v m := fun m ↦ by
    simp [b, bm, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [← fromLocalEucl_toLocalEucl G I J hw q, ← b.sum_repr' (toLocalEucl G I J w q), map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_smul, hb_apply]; dsimp [v]
  rw [← localEigenPress_eq_fromLocalEucl hκ hw m, ← toLocalEucl_localEigenPress hκ hw m,
    inner_toLocalEucl G I J hw, sFormOn_symm]

private lemma sFormOn_sum_right {ι : Type*} (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p : P0Space G.fineN1 G.fineN2)
    (s : Finset ι) (f : ι → P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p (∑ x ∈ s, f x) = ∑ x ∈ s, sFormOn G w T p (f x) := by
  classical
  simp only [sFormOn_def, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

private lemma sFormOn_sum_left {ι : Type*} (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (s : Finset ι)
    (f : ι → P0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (∑ x ∈ s, f x) q = ∑ x ∈ s, sFormOn G w T (f x) q := by
  simp_rw [sFormOn_symm G w T _ q]; exact sFormOn_sum_right G w T q s f

/-- Parseval identity on coarse block `K_{I,J}` in the local $s_{I,J}$-orthonormal eigenbasis. -/
theorem sFormOn_eq_sum_localEigenPress {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (G.coarseRect I J).cells p q =
      ∑ m : Fin (G.subN1 * G.subN2),
        sFormOn G w (G.coarseRect I J).cells p (localEigenPress G I J κ w m) *
          sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) := by
  conv_lhs => rw [← sFormOn_restrictPressure_left G w (G.coarseRect I J) p q,
    restrictPressure_eq_sum_localEigenPress hκ hw p]
  rw [sFormOn_sum_left]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sFormOn_smul_left, sFormOn_symm G w _ (localEigenPress G I J κ w m) q]

/-- Local truncated spectral pressure subspace
$Q_{\mathrm{ms}}(K_{I,J}) = \mathrm{span}\{p_{I,J,m} : m < \mathrm{nBasis}\} \subseteq
Q_h(K_{I,J})$. -/
def localAuxSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (nBasis : ℕ) : Submodule ℝ (P0Space G.fineN1 G.fineN2) :=
  Submodule.span ℝ
    {localEigenPress G I J κ w m | (m : Fin (G.subN1 * G.subN2)) (_ : m.1 < nBasis)}

lemma localAuxSubmodule_le_rectPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) (nBasis : ℕ) :
    localAuxSubmodule G I J κ w nBasis ≤ rectPressureSubmodule G (G.coarseRect I J) := by
  rw [localAuxSubmodule, Submodule.span_le]; rintro _ ⟨m, _, rfl⟩
  exact localEigenPress_mem_rectPressure G I J κ w m

lemma localEigenPress_mem_localAuxSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) {nBasis : ℕ}
    {m : Fin (G.subN1 * G.subN2)} (hm : m.1 < nBasis) :
    localEigenPress G I J κ w m ∈ localAuxSubmodule G I J κ w nBasis :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- Whenever `1 ≤ nBasis`, `coarseIndicator G I J ∈ localAuxSubmodule G I J κ w nBasis`. -/
theorem coarseIndicator_mem_localAuxSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) {nBasis : ℕ} (hn : 1 ≤ nBasis) :
    coarseIndicator G I J ∈ localAuxSubmodule G I J κ w nBasis := by
  let m₀ : Fin (G.subN1 * G.subN2) := ⟨0, Nat.mul_pos G.subN1_pos G.subN2_pos⟩
  have hm₀ := localEigenPress_mem_localAuxSubmodule G I J κ w
    (show m₀.1 < nBasis by dsimp [m₀]; omega)
  classical
  by_cases h : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j)
  · have heq : coarseIndicator G I J =
        sNormOn G w (G.coarseRect I J).cells (coarseIndicator G I J) •
          localEigenPress G I J κ w m₀ := by
      rw [localEigenPress_zero_eq h.1 h.2, smul_smul,
        mul_inv_cancel₀ (sNormOn_coarseIndicator_pos G I J h.2).ne', one_smul]
    rw [heq]; exact (localAuxSubmodule G I J κ w nBasis).smul_mem _ hm₀
  · have heq : localEigenPress G I J κ w m₀ = coarseIndicator G I J := by
      dsimp [localEigenPress, m₀]; rw [dite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    rwa [← heq]

/-! ### 3. Global Auxiliary Space $Q_{\mathrm{ms}}$, $s$-Orthogonal Projector $\pi_s$,
and Local Spectral Fortin Lifting -/

/-- Global multiscale auxiliary pressure space
$Q_{\mathrm{ms}} = \bigoplus_{I,J} Q_{\mathrm{ms}}(K_{I,J}) \subseteq Q_h$. -/
def auxPressureSubmodule (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) : Submodule ℝ (P0Space G.fineN1 G.fineN2) :=
  ⨆ p : Fin G.coarseN1 × Fin G.coarseN2, localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2)

lemma localAuxSubmodule_le_auxPressureSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    localAuxSubmodule G I J κ w (Jcount I J) ≤ auxPressureSubmodule G κ w Jcount :=
  le_iSup (fun p : Fin G.coarseN1 × Fin G.coarseN2 ↦
    localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2)) (I, J)

/-- When `1 ≤ Jcount I J`, `coarseIndicator G I J ∈ auxPressureSubmodule G κ w Jcount`. -/
theorem coarseIndicator_mem_auxPressureSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : 1 ≤ Jcount I J) :
    coarseIndicator G I J ∈ auxPressureSubmodule G κ w Jcount :=
  localAuxSubmodule_le_auxPressureSubmodule G I J κ w Jcount
    (coarseIndicator_mem_localAuxSubmodule G I J κ w hJ)

/-- When `∀ I J, 1 ≤ Jcount I J`, `(1 : P0Space G.fineN1 G.fineN2)` belongs to
`auxPressureSubmodule G κ w Jcount`. -/
theorem one_mem_auxPressureSubmodule (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    (1 : P0Space G.fineN1 G.fineN2) ∈ auxPressureSubmodule G κ w Jcount := by
  rw [← sum_coarseIndicator_eq_one G]
  exact Submodule.sum_mem _ fun p _ ↦ coarseIndicator_mem_auxPressureSubmodule G p.1 p.2 κ w
    (hJ p.1 p.2)

private lemma rectIndicator_patchRect_eq_sum (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (ℓ : ℕ) :
    rectIndicator G (G.patchRect I₀ J₀ ℓ) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin G.coarseN1 × Fin G.coarseN2 ↦
          I₀.1 - ℓ ≤ p.1.1 ∧ p.1.1 < min (I₀.1 + ℓ + 1) G.coarseN1 ∧
            J₀.1 - ℓ ≤ p.2.1 ∧ p.2.1 < min (J₀.1 + ℓ + 1) G.coarseN2),
        coarseIndicator G p.1 p.2 := by
  ext i j; rw [Finset.sum_apply, Finset.sum_apply, rectIndicator_apply]
  have hmem_iff : (i, j) ∈ (G.patchRect I₀ J₀ ℓ).cells ↔
      I₀.1 - ℓ ≤ (G.coarseColOfFine i).1 ∧
        (G.coarseColOfFine i).1 < min (I₀.1 + ℓ + 1) G.coarseN1 ∧
        J₀.1 - ℓ ≤ (G.coarseRowOfFine j).1 ∧
        (G.coarseRowOfFine j).1 < min (J₀.1 + ℓ + 1) G.coarseN2 := by
    rw [FineSubRect.mem_cells_iff, G.patchRect_i0, G.patchRect_i1, G.patchRect_j0,
      G.patchRect_j1, G.coarseColOfFine_val, G.coarseRowOfFine_val]
    have h1 := Nat.le_div_iff_mul_le (k := G.subN1) (x := I₀.1 - ℓ) (y := i.1) G.subN1_pos
    have h2 := Nat.div_lt_iff_lt_mul (k := G.subN1) (x := i.1)
      (y := min (I₀.1 + ℓ + 1) G.coarseN1) G.subN1_pos
    have h3 := Nat.le_div_iff_mul_le (k := G.subN2) (x := J₀.1 - ℓ) (y := j.1) G.subN2_pos
    have h4 := Nat.div_lt_iff_lt_mul (k := G.subN2) (x := j.1)
      (y := min (J₀.1 + ℓ + 1) G.coarseN2) G.subN2_pos
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h1.2 a, h2.2 b, h3.2 c, h4.2 d⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨h1.1 a, h2.1 b, h3.1 c, h4.1 d⟩⟩
  simp_rw [coarseIndicator_eq_ite, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (i, j) ∈ (G.patchRect I₀ J₀ ℓ).cells
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hmem_iff.1 h) hn)]
  · rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm h),
      ite_eq_right_iff.mpr (fun hm ↦ absurd (hmem_iff.2 hm) h)]

/-- Any oversampled patch indicator `rectIndicator G (G.patchRect I₀ J₀ ℓ)` belongs to
`auxPressureSubmodule G κ w Jcount` whenever `∀ I J, 1 ≤ Jcount I J`. -/
theorem rectIndicator_patchRect_mem_auxPressureSubmodule (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    rectIndicator G (G.patchRect I₀ J₀ ℓ) ∈ auxPressureSubmodule G κ w Jcount := by
  rw [rectIndicator_patchRect_eq_sum]
  exact Submodule.sum_mem _ fun p _ ↦ coarseIndicator_mem_auxPressureSubmodule G p.1 p.2 κ w
    (hJ p.1 p.2)

/-- Local block $s$-orthogonal projection $\pi_{s,I,J}$ onto `localAuxSubmodule`. -/
def localSProj (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (nBasis : ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 where
  toFun q := ∑ m ∈ Finset.univ.filter (fun m : Fin (G.subN1 * G.subN2) ↦ m.1 < nBasis),
    sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) •
      localEigenPress G I J κ w m
  map_add' p q := by simp only [sFormOn_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' c q := by simp only [sFormOn_smul_left, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- Global $s$-orthogonal projector $\pi_s : Q_h \to Q_{\mathrm{ms}}$ defined blockwise by
$\pi_s q = \sum_{I,J} \sum_{m < J_{I,J}} s_{I,J}(q, p_{I,J,m})\,p_{I,J,m}$. -/
def sProj (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 :=
  ∑ p : Fin G.coarseN1 × Fin G.coarseN2, localSProj G p.1 p.2 κ w (Jcount p.1 p.2)

lemma sProj_eq_sum_localSProj (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sProj G κ w Jcount q =
      ∑ p : Fin G.coarseN1 × Fin G.coarseN2, localSProj G p.1 p.2 κ w (Jcount p.1 p.2) q := by
  simp [sProj, LinearMap.sum_apply]

lemma localSProj_mem_localAuxSubmodule (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) (nBasis : ℕ)
    (q : P0Space G.fineN1 G.fineN2) :
    localSProj G I J κ w nBasis q ∈ localAuxSubmodule G I J κ w nBasis := by
  change (∑ m ∈ Finset.univ.filter (fun m : Fin (G.subN1 * G.subN2) ↦ m.1 < nBasis),
    sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) •
      localEigenPress G I J κ w m) ∈ localAuxSubmodule G I J κ w nBasis
  exact Submodule.sum_mem _ fun m hm ↦ (localAuxSubmodule G I J κ w nBasis).smul_mem _
    (localEigenPress_mem_localAuxSubmodule G I J κ w (Finset.mem_filter.1 hm).2)

lemma localSProj_mem_rectPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2) (nBasis : ℕ)
    (q : P0Space G.fineN1 G.fineN2) :
    localSProj G I J κ w nBasis q ∈ rectPressureSubmodule G (G.coarseRect I J) :=
  localAuxSubmodule_le_rectPressure G I J κ w nBasis
    (localSProj_mem_localAuxSubmodule G I J κ w nBasis q)

/-- Coarse-block locality of `sProj`: restricting `sProj G κ w Jcount q` to `K_{I,J}` agrees with
applying `localSProj` to `restrictPressure G (G.coarseRect I J) q`. -/
theorem restrictPressure_sProj_coarseRect (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    restrictPressure G (G.coarseRect I J) (sProj G κ w Jcount q) =
      localSProj G I J κ w (Jcount I J) (restrictPressure G (G.coarseRect I J) q) := by
  have hloc : localSProj G I J κ w (Jcount I J) (restrictPressure G (G.coarseRect I J) q) =
      localSProj G I J κ w (Jcount I J) q := by
    dsimp [localSProj]; simp_rw [sFormOn_restrictPressure_left]
  rw [hloc, sProj_eq_sum_localSProj, map_sum (restrictPressure G (G.coarseRect I J)),
    ← restrictPressure_eq_self (localSProj_mem_rectPressure G I J κ w (Jcount I J) q)]
  refine Finset.sum_eq_single (I, J) (fun x _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  ext i j; rw [restrictPressure_apply]; split_ifs with hij
  · exact mem_rectPressureSubmodule_iff.1
      (localSProj_mem_rectPressure G x.1 x.2 κ w (Jcount x.1 x.2) q) i j
      (Finset.disjoint_right.1 (G.coarseRect_cells_disjoint hne) hij)
  · rfl

/-- Range inclusion: `sProj G κ w Jcount q ∈ auxPressureSubmodule G κ w Jcount`. -/
theorem sProj_mem_auxPressure (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sProj G κ w Jcount q ∈ auxPressureSubmodule G κ w Jcount := by
  rw [sProj_eq_sum_localSProj]
  exact Submodule.sum_mem _ fun p _ ↦ localAuxSubmodule_le_auxPressureSubmodule G p.1 p.2 κ w
    Jcount (localSProj_mem_localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2) q)

private lemma sFormOn_eq_zero_of_disjoint_rect {G : NestedGrid2D} {S₁ S₂ : FineSubRect G}
    (hdisj : Disjoint S₁.cells S₂.cells) (w : P0Space G.fineN1 G.fineN2)
    {p q : P0Space G.fineN1 G.fineN2} (hq : q ∈ rectPressureSubmodule G S₂) :
    sFormOn G w S₁.cells p q = 0 := by
  rw [sFormOn_def]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [(mem_rectPressureSubmodule_iff.1 hq) c.1 c.2 (Finset.disjoint_left.1 hdisj hc), mul_zero]

private lemma darcyFormOn_sum_left {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2) (s : Finset ι)
    (f : ι → RT0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (∑ x ∈ s, f x) u = ∑ x ∈ s, darcyFormOn G T κ (f x) u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, darcyFormOn_add_left, ih, Finset.sum_insert has]

private lemma darcyFormOn_sum_right {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) (s : Finset ι) (f : ι → RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u (∑ x ∈ s, f x) = ∑ x ∈ s, darcyFormOn G T κ u (f x) := by
  simp_rw [darcyFormOn_symm G T κ u, darcyFormOn_sum_left]

private lemma bFormOn_sum_left {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (s : Finset ι)
    (f : ι → RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T (∑ x ∈ s, f x) q = ∑ x ∈ s, bFormOn G T (f x) q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, bFormOn_add_left, ih, Finset.sum_insert has]

private lemma sFormOn_coarseRect_localSProj_eq (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (G.coarseRect I J).cells (sProj G κ w Jcount p) q =
      sFormOn G w (G.coarseRect I J).cells (localSProj G I J κ w (Jcount I J) p) q := by
  rw [sProj_eq_sum_localSProj, sFormOn_sum_left]
  refine Finset.sum_eq_single (I, J) (fun x _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [sFormOn_symm]
  exact sFormOn_eq_zero_of_disjoint_rect (G.coarseRect_cells_disjoint hne.symm) w
    (localSProj_mem_rectPressure G x.1 x.2 κ w (Jcount x.1 x.2) p)

private lemma sFormOn_coarseRect_localSProj_symm {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (nBasis : ℕ)
    (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (G.coarseRect I J).cells (localSProj G I J κ w nBasis p) q =
      sFormOn G w (G.coarseRect I J).cells p (localSProj G I J κ w nBasis q) := by
  dsimp [localSProj]; rw [sFormOn_sum_left, sFormOn_sum_right]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sFormOn_smul_left, sFormOn_smul_right, sFormOn_symm G w _ (localEigenPress G I J κ w m) q]
  ring

/-- Symmetry $s(\pi_s p, q) = s(p, \pi_s q)$ of the $s$-orthogonal projector `sProj`. -/
theorem sFormOn_symm_sProj (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w G.fullCells (sProj G κ w Jcount p) q =
      sFormOn G w G.fullCells p (sProj G κ w Jcount q) := by
  rw [sFormOn_fullCells_eq_sum_coarseRect, sFormOn_fullCells_eq_sum_coarseRect]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sFormOn_coarseRect_localSProj_eq, sFormOn_symm G w _ p,
    sFormOn_coarseRect_localSProj_eq, sFormOn_symm G w _ (localSProj _ _ _ _ _ _ q),
    sFormOn_coarseRect_localSProj_symm]

private lemma localSProj_localEigenPress {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (nBasis : ℕ) (n : Fin (G.subN1 * G.subN2)) :
    localSProj G I J κ w nBasis (localEigenPress G I J κ w n) =
      if n.1 < nBasis then localEigenPress G I J κ w n else 0 := by
  dsimp [localSProj]
  have hterm : ∀ m ∈ Finset.univ.filter (fun m : Fin (G.subN1 * G.subN2) ↦ m.1 < nBasis),
      sFormOn G w (G.coarseRect I J).cells (localEigenPress G I J κ w n)
        (localEigenPress G I J κ w m) • localEigenPress G I J κ w m =
      if m = n then localEigenPress G I J κ w n else 0 := fun m _ ↦ by
    rw [sFormOn_localEigenPress hκ hw]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [Ne.symm hmn, hmn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

private lemma sProj_localEigenPress {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (n : Fin (G.subN1 * G.subN2)) :
    sProj G κ w Jcount (localEigenPress G I J κ w n) =
      if n.1 < Jcount I J then localEigenPress G I J κ w n else 0 := by
  rw [sProj_eq_sum_localSProj]
  have hterm : ∀ x : Fin G.coarseN1 × Fin G.coarseN2, x ≠ (I, J) →
      localSProj G x.1 x.2 κ w (Jcount x.1 x.2) (localEigenPress G I J κ w n) = 0 := by
    intro x hne; dsimp [localSProj]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hz : sFormOn G w (G.coarseRect x.1 x.2).cells (localEigenPress G I J κ w n)
        (localEigenPress G x.1 x.2 κ w m) = 0 := by
      rw [sFormOn_symm]; exact sFormOn_eq_zero_of_disjoint_rect (G.coarseRect_cells_disjoint hne)
        w (localEigenPress_mem_rectPressure G I J κ w n)
    rw [hz, zero_smul]
  rw [Finset.sum_eq_single (I, J) (fun x _ hne ↦ hterm x hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]; exact localSProj_localEigenPress hκ hw (Jcount I J) n

/-- Fixpoint property: `sProj G κ w Jcount p = p` for every
`p ∈ auxPressureSubmodule G κ w Jcount`. -/
theorem sProj_eq_self_of_mem {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) : sProj G κ w Jcount p = p := by
  rw [auxPressureSubmodule, Submodule.mem_iSup] at hp
  refine hp (LinearMap.eqLocus (sProj G κ w Jcount) LinearMap.id) fun x ↦ ?_
  rw [localAuxSubmodule, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
  change sProj G κ w Jcount (localEigenPress G x.1 x.2 κ w m) = localEigenPress G x.1 x.2 κ w m
  rw [sProj_localEigenPress hκ hw, ite_eq_left_iff.mpr fun hc ↦ absurd hm hc]

/-- Idempotence $\pi_s(\pi_s q) = \pi_s q$ of `sProj`. -/
@[simp] theorem sProj_idem {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sProj G κ w Jcount (sProj G κ w Jcount q) = sProj G κ w Jcount q :=
  sProj_eq_self_of_mem hκ hw (sProj_mem_auxPressure G κ w Jcount q)

/-- $s$-orthogonality $s(q - \pi_s q, p) = 0$ for every $p \in Q_{\mathrm{ms}}$. -/
theorem sFormOn_sub_sProj_eq_zero {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (q : P0Space G.fineN1 G.fineN2)
    {p : P0Space G.fineN1 G.fineN2} (hp : p ∈ auxPressureSubmodule G κ w Jcount) :
    sFormOn G w G.fullCells (q - sProj G κ w Jcount q) p = 0 := by
  rw [sFormOn_sub_left, sFormOn_symm_sProj, sProj_eq_self_of_mem hκ hw hp, sub_self]

/-- Pythagorean decomposition $\|q\|_s^2 = \|\pi_s q\|_s^2 + \|q - \pi_s q\|_s^2$. -/
theorem sFormOn_eq_sProj_add_sub_sProj {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w G.fullCells q q =
      sFormOn G w G.fullCells (sProj G κ w Jcount q) (sProj G κ w Jcount q) +
        sFormOn G w G.fullCells (q - sProj G κ w Jcount q) (q - sProj G κ w Jcount q) := by
  let p := sProj G κ w Jcount q; let r := q - p
  have horth := sFormOn_sub_sProj_eq_zero hκ hw q (sProj_mem_auxPressure G κ w Jcount q)
  conv_lhs => rw [show q = p + r by dsimp [p, r]; abel, sFormOn_add_left, sFormOn_add_right,
    sFormOn_add_right, sFormOn_symm G w _ p r, horth]
  ring

private lemma sFormOn_coarseRect_localEigenPress_eq_zero_of_sProj_eq_zero {G : NestedGrid2D}
    {I : Fin G.coarseN1} {J : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {q : P0Space G.fineN1 G.fineN2}
    (hq : sProj G κ w Jcount q = 0) {m : Fin (G.subN1 * G.subN2)} (hm : m.1 < Jcount I J) :
    sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) = 0 := by
  have hp_mem := localAuxSubmodule_le_auxPressureSubmodule G I J κ w Jcount
    (localEigenPress_mem_localAuxSubmodule G I J κ w hm)
  have h0 := sFormOn_sub_sProj_eq_zero hκ hw q hp_mem
  rw [hq, sub_zero, sFormOn_fullCells_eq_sum_coarseRect] at h0
  rw [Finset.sum_eq_single (I, J) (fun x _ hne ↦ sFormOn_eq_zero_of_disjoint_rect
      (G.coarseRect_cells_disjoint hne) w (localEigenPress_mem_rectPressure G I J κ w m))
    (fun h ↦ absurd (Finset.mem_univ _) h)] at h0; exact h0

/-- Canonical global spectral gap threshold
$\Lambda \coloneqq \min\{\lambda_{I,J,J_{I,J}} : J_{I,J} < m_1 m_2\}$ (defaulting to `1` when
every coarse block keeps all `m_1 * m_2` modes). -/
def spectralGap (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) : ℝ := by
  classical
  let s := (Finset.univ : Finset (Fin G.coarseN1 × Fin G.coarseN2)).filter
    fun p ↦ Jcount p.1 p.2 < G.subN1 * G.subN2
  exact if hs : s.Nonempty then s.inf' hs fun p ↦ if hp : Jcount p.1 p.2 < G.subN1 * G.subN2 then
      localEigenval G p.1 p.2 κ w ⟨Jcount p.1 p.2, hp⟩ else 1
  else 1

theorem spectralGap_pos {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    0 < spectralGap G κ w Jcount := by
  classical
  dsimp [spectralGap]; split_ifs with hs
  · rw [Finset.lt_inf'_iff]; intro p hp
    have hlt : Jcount p.1 p.2 < G.subN1 * G.subN2 := (Finset.mem_filter.1 hp).2
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact localEigenval_pos_of_pos hκ hw (lt_of_lt_of_le Nat.zero_lt_one (hJ p.1 p.2))
  · exact zero_lt_one

theorem spectralGap_le_localEigenval {G : NestedGrid2D} (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {m : Fin (G.subN1 * G.subN2)} (hm : Jcount I J ≤ m.1) :
    spectralGap G κ w Jcount ≤ localEigenval G I J κ w m := by
  classical
  have hlt : Jcount I J < G.subN1 * G.subN2 := lt_of_le_of_lt hm m.2
  have hmem : (I, J) ∈ (Finset.univ : Finset (Fin G.coarseN1 × Fin G.coarseN2)).filter
      fun p ↦ Jcount p.1 p.2 < G.subN1 * G.subN2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
  dsimp [spectralGap]; rw [dite_eq_left_of_eq_true (eq_true ⟨(I, J), hmem⟩)]
  have h1 := Finset.inf'_le (f := fun p : Fin G.coarseN1 × Fin G.coarseN2 ↦
    if hp : Jcount p.1 p.2 < G.subN1 * G.subN2 then
      localEigenval G p.1 p.2 κ w ⟨Jcount p.1 p.2, hp⟩ else 1) hmem
  rw [dite_eq_left_of_eq_true (eq_true hlt)] at h1
  exact h1.trans (localEigenval_monotone G I J κ w (Fin.le_def.2 hm))

/-- Local coarse-block Fortin divergence lifting
$v_{q,I,J} = \sum_{m \ge J_{I,J}} \lambda_{I,J,m}^{-1} s_{I,J}(q, p_{I,J,m})\,\phi_{I,J,m} \in
V_{h,0}(K_{I,J})$. -/
def localSpectralLift (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (q : P0Space G.fineN1 G.fineN2) : RT0Space G.fineN1 G.fineN2 :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (G.subN1 * G.subN2) ↦ Jcount I J ≤ m.1),
    (sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) /
      localEigenval G I J κ w m) • localEigenVel G I J κ w m

/-- Global spectral Fortin divergence lifting
$v_q = \sum_{I,J} v_{q,I,J} \in \bigoplus_{I,J} V_{h,0}(K_{I,J}) \subseteq V_{h,0}$. -/
def spectralFortinLift (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 :=
  ∑ p : Fin G.coarseN1 × Fin G.coarseN2, localSpectralLift G p.1 p.2 κ w Jcount q

theorem localSpectralLift_mem_patchBubble (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    localSpectralLift G I J κ w Jcount q ∈ patchBubbleSubmodule G (G.coarseRect I J) :=
  Submodule.sum_mem _ fun m _ ↦ (patchBubbleSubmodule G (G.coarseRect I J)).smul_mem _
    (localEigenVel_mem_patchBubble G I J κ w m)

theorem spectralFortinLift_mem_globalNoFlow (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    spectralFortinLift G κ w Jcount q ∈ globalNoFlowSubmodule G :=
  Submodule.sum_mem _ fun p _ ↦ patchBubbleSubmodule_le_globalNoFlowSubmodule G
    (G.coarseRect p.1 p.2) (localSpectralLift_mem_patchBubble G p.1 p.2 κ w Jcount q)

/-- Local spectral Fortin identity $b_{K_{I,J}}(v_{q,I,J}, r) = s_{I,J}(q, r)$ for all
$r \in Q_h$ when `sProj G κ w Jcount q = 0`. -/
theorem bFormOn_localSpectralLift_of_sProj_eq_zero {G : NestedGrid2D} (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {q : P0Space G.fineN1 G.fineN2}
    (hq : sProj G κ w Jcount q = 0) (r : P0Space G.fineN1 G.fineN2) :
    bFormOn G (G.coarseRect I J).cells (localSpectralLift G I J κ w Jcount q) r =
      sFormOn G w (G.coarseRect I J).cells q r := by
  rw [localSpectralLift, bFormOn_sum_left]
  have hterm : ∀ m ∈ Finset.univ.filter (fun m : Fin (G.subN1 * G.subN2) ↦ Jcount I J ≤ m.1),
      bFormOn G (G.coarseRect I J).cells
        ((sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) /
          localEigenval G I J κ w m) • localEigenVel G I J κ w m) r =
      sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) *
        sFormOn G w (G.coarseRect I J).cells r (localEigenPress G I J κ w m) := fun m hm ↦ by
    have hlam := (localEigenval_pos_of_pos (I := I) (J := J) hκ hw
      (lt_of_lt_of_le Nat.zero_lt_one ((hJ I J).trans (Finset.mem_filter.1 hm).2))).ne'
    rw [bFormOn_smul_left, bFormOn_localEigenVel_eq hκ hw, sFormOn_symm G w _ _ r]; field_simp
  rw [Finset.sum_congr rfl hterm, sFormOn_eq_sum_localEigenPress hκ hw q r,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (G.subN1 * G.subN2) ↦ Jcount I J ≤ m.1)]
  have hzero : ∑ m ∈ Finset.univ.filter
        (fun m : Fin (G.subN1 * G.subN2) ↦ ¬ (Jcount I J ≤ m.1)),
      sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m) *
        sFormOn G w (G.coarseRect I J).cells r (localEigenPress G I J κ w m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [sFormOn_coarseRect_localEigenPress_eq_zero_of_sProj_eq_zero hκ hw hq
        (Nat.lt_of_not_le (Finset.mem_filter.1 hm).2), zero_mul]
  rw [hzero, add_zero]

/-- Global spectral Fortin identity $b(v_q, r) = s(q, r)$ for all $r \in Q_h$ when
`sProj G κ w Jcount q = 0`. -/
theorem bFormOn_spectralFortinLift_of_sProj_eq_zero {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {q : P0Space G.fineN1 G.fineN2} (hq : sProj G κ w Jcount q = 0)
    (r : P0Space G.fineN1 G.fineN2) :
    bFormOn G G.fullCells (spectralFortinLift G κ w Jcount q) r =
      sFormOn G w G.fullCells q r := by
  rw [spectralFortinLift, bFormOn_sum_left, sFormOn_fullCells_eq_sum_coarseRect]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub : (G.coarseRect x.1 x.2).cells ⊆ G.fullCells := by
    rw [← G.biUnion_coarseRect_cells]
    exact Finset.subset_biUnion_of_mem
      (fun p : Fin G.coarseN1 × Fin G.coarseN2 ↦ (G.coarseRect p.1 p.2).cells) (Finset.mem_univ x)
  rw [bFormOn_eq_of_mem_patchBubble hsub
    (localSpectralLift_mem_patchBubble G x.1 x.2 κ w Jcount q)]
  exact bFormOn_localSpectralLift_of_sProj_eq_zero x.1 x.2 hκ hw hJ hq r

/-- Local Darcy norm-squared bound
$\|v_{q,I,J}\|_{a(K_{I,J})}^2 \le \Lambda^{-1} \|q\|_{s_{I,J}}^2$
for `sProj G κ w Jcount q = 0` and any positive `Λ` below the retained eigenvalues. -/
theorem darcyNormSqOn_localSpectralLift_le {G : NestedGrid2D} (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {Λ : ℝ} (hΛ : 0 < Λ)
    (hgap : ∀ (m : Fin (G.subN1 * G.subN2)), Jcount I J ≤ m.1 → Λ ≤ localEigenval G I J κ w m)
    {q : P0Space G.fineN1 G.fineN2} (hq : sProj G κ w Jcount q = 0) :
    darcyNormSqOn G (G.coarseRect I J).cells κ (localSpectralLift G I J κ w Jcount q) ≤
      Λ⁻¹ * sFormOn G w (G.coarseRect I J).cells q q := by
  rw [darcyNormSqOn_eq]; conv_lhs => dsimp [localSpectralLift]; rw [darcyFormOn_sum_left]
  simp_rw [darcyFormOn_sum_right, darcyFormOn_smul_left, darcyFormOn_smul_right,
    darcyFormOn_localEigenVel hκ hw]
  let S := Finset.univ.filter (fun m : Fin (G.subN1 * G.subN2) ↦ Jcount I J ≤ m.1)
  let c : Fin (G.subN1 * G.subN2) → ℝ :=
    fun m ↦ sFormOn G w (G.coarseRect I J).cells q (localEigenPress G I J κ w m)
  let lam : Fin (G.subN1 * G.subN2) → ℝ := fun m ↦ localEigenval G I J κ w m
  have hdiag : ∀ m ∈ S, ∑ n ∈ S, (c m / lam m) * ((c n / lam n) * (if m = n then lam m else 0)) ≤
      Λ⁻¹ * (c m * c m) := fun m hm ↦ by
    have hge : Jcount I J ≤ m.1 := (Finset.mem_filter.1 hm).2
    have hlam_ne := (localEigenval_pos_of_pos (I := I) (J := J) hκ hw
      (lt_of_lt_of_le Nat.zero_lt_one ((hJ I J).trans hge))).ne'
    have hsingle : ∀ n ∈ S, (c m / lam m) * ((c n / lam n) * (if m = n then lam m else 0)) =
        if n = m then (lam m)⁻¹ * (c m * c m) else 0 := fun n _ ↦ by
      split_ifs with h1 h2 h2
      · subst h2; field_simp
      · exact absurd h1.symm h2
      · subst h2; exact absurd rfl h1
      · ring
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΛ (hgap m hge)) (mul_self_nonneg _)
  have hsum_le := Finset.sum_le_sum hdiag; rw [← Finset.mul_sum] at hsum_le
  have hzero : ∑ m ∈ Finset.univ.filter
        (fun m : Fin (G.subN1 * G.subN2) ↦ ¬ (Jcount I J ≤ m.1)), c m * c m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [show c m = 0 from sFormOn_coarseRect_localEigenPress_eq_zero_of_sProj_eq_zero hκ hw hq
        (Nat.lt_of_not_le (Finset.mem_filter.1 hm).2), zero_mul]
  rw [sFormOn_eq_sum_localEigenPress hκ hw q q, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun m : Fin (G.subN1 * G.subN2) ↦ Jcount I J ≤ m.1)]
  change _ ≤ Λ⁻¹ * ((∑ m ∈ S, c m * c m) + _)
  rw [hzero, add_zero]; exact hsum_le

private lemma darcyFormOn_coarseRect_localSpectralLift_eq_zero {G : NestedGrid2D}
    (p : Fin G.coarseN1 × Fin G.coarseN2) {x : Fin G.coarseN1 × Fin G.coarseN2} (hne : x ≠ p)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (q : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G (G.coarseRect p.1 p.2).cells κ
      (localSpectralLift G x.1 x.2 κ w Jcount q) u = 0 := by
  rw [darcyFormOn_def]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [cellFluxInner_eq_zero_of_not_mem_patchBubble_left
    (localSpectralLift_mem_patchBubble G x.1 x.2 κ w Jcount q) u
    (Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne.symm) hc), mul_zero]

/-- Global Darcy norm-squared bound $\|v_q\|_a^2 \le \Lambda^{-1} \|q\|_s^2$ for
`sProj G κ w Jcount q = 0`. -/
theorem darcyNormSqOn_spectralFortinLift_le {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hgap : ∀ I J (m : Fin (G.subN1 * G.subN2)),
      Jcount I J ≤ m.1 → Λ ≤ localEigenval G I J κ w m)
    {q : P0Space G.fineN1 G.fineN2} (hq : sProj G κ w Jcount q = 0) :
    darcyNormSqOn G G.fullCells κ (spectralFortinLift G κ w Jcount q) ≤
      Λ⁻¹ * sFormOn G w G.fullCells q q := by
  have hsum : darcyNormSqOn G G.fullCells κ (spectralFortinLift G κ w Jcount q) =
      ∑ p : Fin G.coarseN1 × Fin G.coarseN2,
        darcyNormSqOn G (G.coarseRect p.1 p.2).cells κ
          (localSpectralLift G p.1 p.2 κ w Jcount q) := by
    rw [darcyNormSqOn_eq, ← G.biUnion_coarseRect_cells, darcyFormOn_biUnion_disjoint G _ _
      (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp [spectralFortinLift]
    rw [darcyFormOn_sum_left, Finset.sum_eq_single p (fun x _ hne ↦
        darcyFormOn_coarseRect_localSpectralLift_eq_zero p hne κ w Jcount q _)
      (fun h ↦ absurd (Finset.mem_univ _) h), darcyFormOn_sum_right,
      Finset.sum_eq_single p (fun x _ hne ↦ by
        rw [darcyFormOn_symm]
        exact darcyFormOn_coarseRect_localSpectralLift_eq_zero p hne κ w _ q _)
      (fun h ↦ absurd (Finset.mem_univ _) h), darcyNormSqOn_eq]
  rw [hsum, sFormOn_fullCells_eq_sum_coarseRect, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦
    darcyNormSqOn_localSpectralLift_le p.1 p.2 hκ hw hJ hΛ (hgap p.1 p.2) hq

/-- Global Darcy norm bound $\|v_q\|_a \le \Lambda^{-1/2} \|q\|_s$ for
`sProj G κ w Jcount q = 0`. -/
theorem darcyNormOn_spectralFortinLift_le {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hgap : ∀ I J (m : Fin (G.subN1 * G.subN2)),
      Jcount I J ≤ m.1 → Λ ≤ localEigenval G I J κ w m)
    {q : P0Space G.fineN1 G.fineN2} (hq : sProj G κ w Jcount q = 0) :
    darcyNormOn G G.fullCells κ (spectralFortinLift G κ w Jcount q) ≤
      (Real.sqrt Λ)⁻¹ * sNormOn G w G.fullCells q := by
  have hrhs : Λ⁻¹ * sFormOn G w G.fullCells q q =
      ((Real.sqrt Λ)⁻¹ * sNormOn G w G.fullCells q) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hΛ.le, sq_sNormOn G (fun i j ↦ (hw i j).le)]
  rw [darcyNormOn_def, ← Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (sNormOn_nonneg _ _ _ _)), ← hrhs]
  exact Real.sqrt_le_sqrt (darcyNormSqOn_spectralFortinLift_le hκ hw hJ hΛ hgap hq)

end FiniteElement.MixedCEM
