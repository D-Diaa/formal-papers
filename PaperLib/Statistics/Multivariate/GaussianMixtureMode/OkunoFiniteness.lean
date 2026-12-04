module

public import PaperLib.Statistics.Multivariate.GaussianMixtureMode.Defs

import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Reindexing Equivariance, Base-Case Finiteness, and Simplex Modes for Gaussian Mixtures

Coordinate and component reindexing equivariance, finiteness base cases and single-hypothesis
sharpness counterexamples on `Fin m` and `Fin d`, and probability simplex mixture density set
identifications and Weierstrass existence for critical points, local modes, and global maximizers
on `EuclideanSpace ℝ ι`, all proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Statistics.Multivariate.multivariateGaussianPDFReal_reindex_equiv`,
  `PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal_reindex_equiv`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureCriticalSet_reindex_equiv`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureModeSet_reindex_equiv`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureGlobalMaxSet_reindex_equiv`:
  coordinate-isometry and component-bijection equivariance proved under standard Lean axioms.
* `PaperLib.Statistics.Multivariate.finite_gaussianMixtureCriticalSet_fin_zero`,
  `PaperLib.Statistics.Multivariate.finite_gaussianMixtureCriticalSet_fin_one`,
  `PaperLib.Statistics.Multivariate.infinite_gaussianMixtureCriticalSet_fin_zero_comp`,
  `exists_posSemidef_injective_infinite_gaussianMixtureCriticalSet_fin`
  (in `PaperLib.Statistics.Multivariate`),
  `PaperLib.Statistics.Multivariate.exists_posDef_signed_infinite_gaussianMixtureCriticalSet_fin`:
  base-case finiteness and sharpness witnesses on `Fin m` and `Fin d` proved under standard
  Lean axioms.
* `PaperLib.Statistics.Multivariate.criticalPoints_multivariateGaussianMixturePDFReal_eq`,
  `PaperLib.Statistics.Multivariate.modes_multivariateGaussianMixturePDFReal_eq`,
  `PaperLib.Statistics.Multivariate.globalMax_multivariateGaussianMixturePDFReal_eq`,
  `PaperLib.Statistics.Multivariate.globalMax_multivariateGaussianMixturePDFReal_nonempty`,
  `PaperLib.Statistics.Multivariate.modes_multivariateGaussianMixturePDFReal_nonempty`,
  `PaperLib.Statistics.Multivariate.criticalPoints_multivariateGaussianMixturePDFReal_nonempty`:
  simplex mixture density set identifications and Weierstrass existence proved under standard Lean
  axioms.

## References

* M. Á. Carreira-Perpiñán and C. K. I. Williams, *On the Number of Modes of a Gaussian Mixture*,
  Scale Space Methods in Computer Vision, Springer, Berlin, 2003,
  `doi:10.1007/3-540-44935-3_44`.
* S. Ray and B. G. Lindsay, *The topography of multivariate normal mixtures*, Ann. Statist. 33
  (2005), 2042–2065, `doi:10.1214/009053605000000417`.
* A. Okuno, *Unconditional Finiteness of the Number of Critical Points of Gaussian Mixture
  Densities*, `arXiv:2608.30334` (unrefereed preprint, 2026).
* C. Améndola and J. I. Rodriguez, *A ridgeline correspondence criterion: the number of modes of
  a Gaussian mixture is finite*, `arXiv:2608.28558` (unrefereed preprint, 2026).
* H. Wang, *On Finite Gaussian Mixtures: Finiteness of the Number of Modes and an Application to
  NPMLE*, `arXiv:2608.16675` (unrefereed preprint, 2026).
-/

public section

noncomputable section

open Convexity Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics.Multivariate

open TauCeti.Probability

/-! ### 1. Reindexing equivariance and simplex nonemptiness under standard Lean axioms -/

section Reindexing

private lemma inner_inv_reindex_toEuclideanLin_piLpCongrLeft
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e z,
      (Matrix.reindex e e S)⁻¹.toEuclideanLin
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e z)⟫ =
      ⟪z, S⁻¹.toEuclideanLin z⟫ := by
  have hmul :
      (Matrix.reindex e e S⁻¹).mulVec (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e z).ofLp =
        fun i' ↦ (S⁻¹.mulVec z.ofLp) (e.symm i') := by
    ext i'
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [Matrix.inv_reindex, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
    star_trivial, star_trivial, hmul]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Coordinate-bijection invariance of `multivariateGaussianPDFReal` under the Euclidean coordinate
isometry `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e` and `Matrix.reindex e e`. -/
theorem multivariateGaussianPDFReal_reindex_equiv
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e m)
      (Matrix.reindex e e S) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) =
      multivariateGaussianPDFReal m S x := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rw [congrFun (multivariateGaussianPDFReal_def (L m) (Matrix.reindex e e S)) (L x),
    congrFun (multivariateGaussianPDFReal_def m S) x,
    Fintype.card_congr e.symm, Matrix.det_reindex_self, ← L.map_sub,
    inner_inv_reindex_toEuclideanLin_piLpCongrLeft]

/-- Simultaneous component-bijection and coordinate-bijection invariance of
`weightedGaussianMixtureReal`. -/
theorem weightedGaussianMixtureReal_reindex_equiv
    {κ κ' ι ι' : Type*} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (eκ : κ' ≃ κ) (eι : ι ≃ ι')
    (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    weightedGaussianMixtureReal (w ∘ eκ)
      (fun k' ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι (m (eκ k')))
      (fun k' ↦ Matrix.reindex eι eι (S (eκ k')))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι x) =
      weightedGaussianMixtureReal w m S x := by
  rw [weightedGaussianMixtureReal_apply, weightedGaussianMixtureReal_apply]
  refine Fintype.sum_equiv eκ _ _ fun k' ↦ ?_
  simp only [Function.comp_apply, multivariateGaussianPDFReal_reindex_equiv]

/-- Simultaneous component-bijection and coordinate-bijection equivariance of
`gaussianMixtureCriticalSet`. -/
theorem gaussianMixtureCriticalSet_reindex_equiv
    {κ κ' ι ι' : Type*} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (eκ : κ' ≃ κ) (eι : ι ≃ ι')
    (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureCriticalSet w m S =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι) ⁻¹'
        gaussianMixtureCriticalSet (w ∘ eκ)
          (fun k' ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι (m (eκ k')))
          (fun k' ↦ Matrix.reindex eι eι (S (eκ k'))) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι
  let iso : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι' := L.toContinuousLinearEquiv
  let g := weightedGaussianMixtureReal (w ∘ eκ) (fun k' ↦ L (m (eκ k')))
    (fun k' ↦ Matrix.reindex eι eι (S (eκ k')))
  have hcomp : weightedGaussianMixtureReal w m S = g ∘ iso :=
    funext fun x ↦ (weightedGaussianMixtureReal_reindex_equiv eκ eι w m S x).symm
  ext x
  simp only [Set.mem_preimage, mem_gaussianMixtureCriticalSet_iff]
  change fderiv ℝ (weightedGaussianMixtureReal w m S) x = 0 ↔ fderiv ℝ g (iso x) = 0
  rw [hcomp, iso.comp_right_fderiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ContinuousLinearMap.zero_comp]⟩
  have hsymm :=
    congrArg (fun T ↦ T.comp (iso.symm : EuclideanSpace ℝ ι' →L[ℝ] EuclideanSpace ℝ ι)) h
  simpa only [ContinuousLinearMap.comp_assoc, iso.coe_comp_coe_symm, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.zero_comp] using hsymm

/-- Simultaneous component-bijection and coordinate-bijection equivariance of
`gaussianMixtureModeSet`. -/
theorem gaussianMixtureModeSet_reindex_equiv
    {κ κ' ι ι' : Type*} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (eκ : κ' ≃ κ) (eι : ι ≃ ι')
    (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureModeSet w m S =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι) ⁻¹'
        gaussianMixtureModeSet (w ∘ eκ)
          (fun k' ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι (m (eκ k')))
          (fun k' ↦ Matrix.reindex eι eι (S (eκ k'))) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι
  let g := weightedGaussianMixtureReal (w ∘ eκ) (fun k' ↦ L (m (eκ k')))
    (fun k' ↦ Matrix.reindex eι eι (S (eκ k')))
  have hcomp : weightedGaussianMixtureReal w m S = g ∘ L :=
    funext fun x ↦ (weightedGaussianMixtureReal_reindex_equiv eκ eι w m S x).symm
  ext x
  simp only [Set.mem_preimage, mem_gaussianMixtureModeSet_iff, hcomp]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.comp_of_tendsto L.continuous.continuousAt⟩
  have hsymm : IsLocalMax ((g ∘ L) ∘ L.symm) (L x) :=
    (L.symm_apply_apply x ▸ hx).comp_of_tendsto L.symm.continuous.continuousAt
  have hg : (g ∘ L) ∘ L.symm = g := funext fun y ↦ by simp
  rwa [hg] at hsymm

/-- Simultaneous component-bijection and coordinate-bijection equivariance of
`gaussianMixtureGlobalMaxSet`. -/
theorem gaussianMixtureGlobalMaxSet_reindex_equiv
    {κ κ' ι ι' : Type*} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (eκ : κ' ≃ κ) (eι : ι ≃ ι')
    (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureGlobalMaxSet w m S =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι) ⁻¹'
        gaussianMixtureGlobalMaxSet (w ∘ eκ)
          (fun k' ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι (m (eκ k')))
          (fun k' ↦ Matrix.reindex eι eι (S (eκ k'))) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eι
  let g := weightedGaussianMixtureReal (w ∘ eκ) (fun k' ↦ L (m (eκ k')))
    (fun k' ↦ Matrix.reindex eι eι (S (eκ k')))
  have hcomp : weightedGaussianMixtureReal w m S = g ∘ L :=
    funext fun x ↦ (weightedGaussianMixtureReal_reindex_equiv eκ eι w m S x).symm
  ext x
  simp only [Set.mem_preimage, mem_gaussianMixtureGlobalMaxSet_iff, IsMaxOn, IsMaxFilter,
    Filter.eventually_principal, Set.mem_univ, forall_true_left]
  change (∀ y, weightedGaussianMixtureReal w m S y ≤ weightedGaussianMixtureReal w m S x) ↔
    ∀ y', g y' ≤ g (L x)
  rw [hcomp]
  exact ⟨fun h y' ↦ by simpa [Function.comp_apply] using h (L.symm y'), fun h y ↦ h (L y)⟩

end Reindexing

/-! ### 2. Base cases, sharpness on `Fin m` / `Fin d`, and simplex existence -/

section BaseAndSharpness

/-- Zero-dimensional base case on `Fin 0`: for every component count `m`, the critical set of any
weighted Gaussian mixture on `EuclideanSpace ℝ (Fin 0)` is finite. -/
theorem finite_gaussianMixtureCriticalSet_fin_zero {m : ℕ} (w : Fin m → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin 0)) (S : Fin m → Matrix (Fin 0) (Fin 0) ℝ) :
    (gaussianMixtureCriticalSet w μ S).Finite :=
  finite_gaussianMixtureCriticalSet_of_isEmpty w μ S

/-- Single-component base case on `Fin 1`: for every ambient dimension `d`, positive weight
`0 < w 0`, and positive-definite covariance `(S 0).PosDef`, the critical set is finite. -/
theorem finite_gaussianMixtureCriticalSet_fin_one {d : ℕ} {w : Fin 1 → ℝ} (hw : 0 < w 0)
    (μ : Fin 1 → EuclideanSpace ℝ (Fin d)) {S : Fin 1 → Matrix (Fin d) (Fin d) ℝ}
    (hS : (S 0).PosDef) :
    (gaussianMixtureCriticalSet w μ S).Finite :=
  finite_gaussianMixtureCriticalSet_of_subsingleton (fun k ↦ Subsingleton.elim k 0 ▸ hw)
    (fun k ↦ Subsingleton.elim k 0 ▸ hS) ⟨0⟩

/-- Sharpness of `[NeZero m]` on `Fin 0`: in positive dimension `d ≥ 1` (`[NeZero d]`), an empty
mixture vacuously satisfies `∀ k, 0 < w k`, `∀ k, (S k).PosDef`, and injectivity of
`k ↦ (μ k, S k)`, yet has infinitely many critical points. -/
theorem infinite_gaussianMixtureCriticalSet_fin_zero_comp {d : ℕ} [NeZero d]
    (w : Fin 0 → ℝ) (μ : Fin 0 → EuclideanSpace ℝ (Fin d))
    (S : Fin 0 → Matrix (Fin d) (Fin d) ℝ) :
    (∀ k, 0 < w k) ∧ (∀ k, (S k).PosDef) ∧ Function.Injective (fun k ↦ (μ k, S k)) ∧
      (gaussianMixtureCriticalSet w μ S).Infinite :=
  have : Nonempty (Fin d) := ⟨0⟩
  ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
    infinite_gaussianMixtureCriticalSet_of_isEmpty w μ S⟩

/-- Sharpness of covariance positive definiteness on `Fin m` and `Fin d`: for every `m` and
`d ≥ 1`, weakening `(S k).PosDef` to `(S k).PosSemidef` while retaining `0 < w k` and pairwise
distinctness of `(μ k, S k)` permits infinitely many critical points. -/
theorem exists_posSemidef_injective_infinite_gaussianMixtureCriticalSet_fin
    (m d : ℕ) [NeZero d] :
    ∃ (w : Fin m → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
      (S : Fin m → Matrix (Fin d) (Fin d) ℝ),
      (∀ k, 0 < w k) ∧ (∀ k, (S k).PosSemidef) ∧ Function.Injective (fun k ↦ (μ k, S k)) ∧
      (gaussianMixtureCriticalSet w μ S).Infinite := by
  have : Nonempty (Fin d) := ⟨0⟩
  let w : Fin m → ℝ := fun _ ↦ 1
  let μ : Fin m → EuclideanSpace ℝ (Fin d) := fun k ↦ WithLp.toLp 2 (fun _ : Fin d ↦ (k.1 : ℝ))
  let S : Fin m → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 0
  refine ⟨w, μ, S, fun _ ↦ zero_lt_one, fun _ ↦ Matrix.PosSemidef.zero, ?_,
    infinite_gaussianMixtureCriticalSet_zero_cov w μ⟩
  intro k₁ k₂ hk
  have hcoord : (k₁.1 : ℝ) = (k₂.1 : ℝ) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp 0) (congrArg Prod.fst hk)
  exact Fin.ext (Nat.cast_injective hcoord)

/-- Sharpness of weight positivity and parameter distinctness on `Fin 2` and `Fin d`: for every
`d ≥ 1`, allowing signed nonzero weights without parameter distinctness while retaining
`∀ k, (S k).PosDef` permits infinitely many critical points. -/
theorem exists_posDef_signed_infinite_gaussianMixtureCriticalSet_fin (d : ℕ) [NeZero d] :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin d))
      (S : Fin 2 → Matrix (Fin d) (Fin d) ℝ),
      (∀ k, w k ≠ 0) ∧ (∀ k, (S k).PosDef) ∧
      (gaussianMixtureCriticalSet w μ S).Infinite := by
  have : Nonempty (Fin d) := ⟨0⟩
  let w : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -1
  let μ : Fin 2 → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let S : Fin 2 → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
  have hzero : weightedGaussianMixtureReal w μ S = 0 := by
    ext x
    simp [weightedGaussianMixtureReal_apply, Fin.sum_univ_two, w, μ, S]
  refine ⟨w, μ, S, ?_, fun _ ↦ Matrix.PosDef.one, ?_⟩
  · intro k
    fin_cases k <;> simp [w]
  · rw [gaussianMixtureCriticalSet_eq_univ_of_eq_zero hzero]
    have hinj : Function.Injective (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin d ↦ t)) := fun a b hab ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp 0) hab
    have : Infinite (EuclideanSpace ℝ (Fin d)) := Infinite.of_injective _ hinj
    exact Set.infinite_univ

end BaseAndSharpness

private lemma exists_pos_weight_of_stdSimplex {κ : Type*} [Finite κ] (p : StdSimplex ℝ≥0 κ) :
    ∃ k, 0 < (p.weights k : ℝ) := by
  let _ := Fintype.ofFinite κ
  have hsum_ne : ∑ k : κ, p.weights k ≠ 0 := by
    rw [p.total_of_fintype]
    exact one_ne_zero
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact ⟨k, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk)⟩

section SimplexStandardAxioms

variable {κ : Type*} {ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- When every positive-weight component has positive-definite covariance, the critical-point set
of `multivariateGaussianMixturePDFReal p m S` equals `gaussianMixtureCriticalSet` with coerced
simplex weights. -/
theorem criticalPoints_multivariateGaussianMixturePDFReal_eq
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    {x : EuclideanSpace ℝ ι | fderiv ℝ (multivariateGaussianMixturePDFReal p m S) x = 0} =
      gaussianMixtureCriticalSet (fun k ↦ (p.weights k : ℝ)) m S := by
  rw [multivariateGaussianMixturePDFReal_eq_weightedGaussianMixtureReal hS,
    gaussianMixtureCriticalSet_def]

/-- When every positive-weight component has positive-definite covariance, the local-mode set of
`multivariateGaussianMixturePDFReal p m S` equals `gaussianMixtureModeSet` with coerced simplex
weights. -/
theorem modes_multivariateGaussianMixturePDFReal_eq
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    {x : EuclideanSpace ℝ ι | IsLocalMax (multivariateGaussianMixturePDFReal p m S) x} =
      gaussianMixtureModeSet (fun k ↦ (p.weights k : ℝ)) m S := by
  rw [multivariateGaussianMixturePDFReal_eq_weightedGaussianMixtureReal hS,
    gaussianMixtureModeSet_def]

/-- When every positive-weight component has positive-definite covariance, the global-maximizer set
of `multivariateGaussianMixturePDFReal p m S` equals `gaussianMixtureGlobalMaxSet` with coerced
simplex weights. -/
theorem globalMax_multivariateGaussianMixturePDFReal_eq
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    {x : EuclideanSpace ℝ ι | IsMaxOn (multivariateGaussianMixturePDFReal p m S) Set.univ x} =
      gaussianMixtureGlobalMaxSet (fun k ↦ (p.weights k : ℝ)) m S := by
  rw [multivariateGaussianMixturePDFReal_eq_weightedGaussianMixtureReal hS,
    gaussianMixtureGlobalMaxSet_def]

/-- Every probability Gaussian mixture whose positive-weight components have positive-definite
covariance attains a global maximum on `EuclideanSpace ℝ ι`. -/
theorem globalMax_multivariateGaussianMixturePDFReal_nonempty
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    {x : EuclideanSpace ℝ ι |
      IsMaxOn (multivariateGaussianMixturePDFReal p m S) Set.univ x}.Nonempty := by
  rw [globalMax_multivariateGaussianMixturePDFReal_eq p m hS]
  obtain ⟨κ', _, _, w', m', S', hw', hS', heq⟩ :=
    exists_pos_weights_weightedGaussianMixtureReal_eq (fun k ↦ NNReal.coe_nonneg (p.weights k))
      (exists_pos_weight_of_stdSimplex p) m (fun k hk ↦ hS k (NNReal.coe_pos.mp hk))
  rw [gaussianMixtureGlobalMaxSet_congr heq]
  exact gaussianMixtureGlobalMaxSet_nonempty hw' m' hS'

/-- Every probability Gaussian mixture whose positive-weight components have positive-definite
covariance has at least one local mode on `EuclideanSpace ℝ ι`. -/
theorem modes_multivariateGaussianMixturePDFReal_nonempty
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    {x : EuclideanSpace ℝ ι |
      IsLocalMax (multivariateGaussianMixturePDFReal p m S) x}.Nonempty := by
  rw [modes_multivariateGaussianMixturePDFReal_eq p m hS]
  have hmax := globalMax_multivariateGaussianMixturePDFReal_nonempty p m hS
  rw [globalMax_multivariateGaussianMixturePDFReal_eq p m hS] at hmax
  exact hmax.mono (gaussianMixtureGlobalMaxSet_subset_modeSet _ m S)

/-- Every probability Gaussian mixture whose positive-weight components have positive-definite
covariance has at least one critical point on `EuclideanSpace ℝ ι`. -/
theorem criticalPoints_multivariateGaussianMixturePDFReal_nonempty
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    {x : EuclideanSpace ℝ ι |
      fderiv ℝ (multivariateGaussianMixturePDFReal p m S) x = 0}.Nonempty := by
  rw [criticalPoints_multivariateGaussianMixturePDFReal_eq p m hS]
  have hmax := globalMax_multivariateGaussianMixturePDFReal_nonempty p m hS
  rw [globalMax_multivariateGaussianMixturePDFReal_eq p m hS] at hmax
  exact hmax.mono (gaussianMixtureGlobalMaxSet_subset_criticalSet _ m S)

end SimplexStandardAxioms

end PaperLib.Statistics.Multivariate
