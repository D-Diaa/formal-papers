module

public import PaperLib.Analysis.MicrolocalRadialPropagation.LocalBSymbol

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Collar Normal Freezing, Mellin Intertwining, and Global Boundary Mellin Transform

Builds on `LocalBSymbol` to establish the collar-chart local coordinate representation, boundary
normal freezing, and global Mellin Plancherel identity:

1. **Collar representation and normal freezing (`exists_collarCoordDiffOp`)**: represents
   $e^{-\ell x} G e^{\ell x}$ and its frozen boundary normal operator $N$ on logarithmic collar
   charts up to $t = 0$, matching both $\sigma_{\mathrm{b}, k}(G)$ via `collarLift` and
   `mellinNormalOp` via `N.sliceOp ζ`, with an explicit $O(e^R)$ Hadamard left-tail bound.
2. **Global boundary Mellin transform (`boundaryMellin`)**: defines the smooth Mellin transform
   on $\partial X$ via `closedReconSmooth` of chartwise `partialFourierX`, giving exact chart
   intertwining and Plancherel norm disintegration into `closedParamNormSq`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: collar normal freezing,
  indicial Mellin intertwining, and Plancherel disintegration.
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology Bundle
open scoped ContDiff SchwartzMap InnerProductSpace LineDeriv FourierTransform Manifold
  BesselPotentialSpace

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u
/-! ### Section 2B: Collar Local Representation, Normal Freezing, and Mellin Intertwining -/

section CollarLocalSymbol

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [T2Space X] [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma contDiffOn_collar_spatial_cutoff {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {ψ : 𝓢(TauCeti.CoordinateSpace n, ℂ)}
    (hψ_sub : tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    {g : ℝ × TauCeti.CoordinateSpace n → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ico (0 : ℝ) c.eps ×ˢ
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × TauCeti.CoordinateSpace n ↦
        let _ := Classical.propDecidable
          (q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
        if q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target then
          ψ q.2 * g q
        else 0)
      (Ico (0 : ℝ) c.eps ×ˢ univ) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ univ
  let F : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦
    let _ := Classical.propDecidable (q.2 ∈ ei.target)
    if q.2 ∈ ei.target then ψ q.2 * g q else 0
  intro q hq
  by_cases hzt : q.2 ∈ ei.target
  · let S_loc : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ ei.target
    have hloc : ContDiffOn ℝ ∞ F S_loc :=
      ((ψ.smooth'.comp contDiff_snd).contDiffOn.mul hg).congr fun r hr ↦ by
        have h2 : r.2 ∈ ei.target := hr.2
        dsimp only [F]
        simp only [h2, ↓reduceIte]
        rfl
    have hmem : S_loc ∈ 𝓝[S] q := by
      rw [mem_nhdsWithin]
      exact ⟨univ ×ˢ ei.target, isOpen_univ.prod ei.open_target, ⟨trivial, hzt⟩,
        fun r ⟨hr1, hr2⟩ ↦ ⟨hr2.1, hr1.2⟩⟩
    exact (hloc q ⟨hq.1, hzt⟩).mono_of_mem_nhdsWithin hmem
  · have hnz : q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) := fun hm ↦ hzt (hψ_sub hm)
    have hop : IsOpen (univ ×ˢ (tsupport (ψ : TauCeti.CoordinateSpace n → ℂ))ᶜ :
        Set (ℝ × TauCeti.CoordinateSpace n)) :=
      isOpen_univ.prod (isClosed_tsupport _).isOpen_compl
    have hF0 : ∀ r : ℝ × TauCeti.CoordinateSpace n,
        r.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F r = 0 := fun r hr ↦ by
      dsimp only [F]
      split_ifs
      · simp [image_eq_zero_of_notMem_tsupport hr]
      · rfl
    refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ (hF0 q hnz)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ⟨trivial, hnz⟩)] with r hr
    exact hF0 r hr.2

private def collarOpOfF (c : RhoCollar ρ) {K : Set (TauCeti.CoordinateSpace n)} (hK : IsCompact K)
    {k : ℕ} (F : MultiWord (n + 1) k → ℝ × TauCeti.CoordinateSpace n → ℂ)
    (hF_cd : ∀ α, ContDiffOn ℝ ∞ (F α) (Ico (0 : ℝ) c.eps ×ˢ univ))
    (hF_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n), q.2 ∉ K → F α q = 0) :
    CoordDiffOp (n + 1) k where
  coeff α p := collarRadCut c (p 0) * F α (Real.exp (p 0), tailCoord p)
  smooth α :=
    (bounded_derivs_collarPullback_of_contDiffOn c hK
      ((hF_cd α).mono (prod_mono (fun t ht ↦ ⟨ht.1, by linarith [c.eps_pos, ht.2]⟩) Subset.rfl))
      (hF_zero α) (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
      (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)).1

private def normalOpOfF (c : RhoCollar ρ)
    {k : ℕ} (F : MultiWord (n + 1) k → ℝ × TauCeti.CoordinateSpace n → ℂ)
    (hF_cd : ∀ α, ContDiffOn ℝ ∞ (F α) (Ico (0 : ℝ) c.eps ×ˢ univ)) :
    CoordDiffOp (n + 1) k where
  coeff α p := F α (0, tailCoord p)
  smooth α := by
    have h0 : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace n ↦ F α (0, z)) :=
      contDiffOn_univ.mp <| (hF_cd α).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ ↦ ⟨⟨le_rfl, c.eps_pos⟩, trivial⟩
    exact h0.comp (tailCLM n).contDiff

omit [T2Space X] [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma normalOpOfF_bdd (c : RhoCollar ρ) {K : Set (TauCeti.CoordinateSpace n)}
    (hK : IsCompact K) {k : ℕ} (F : MultiWord (n + 1) k → ℝ × TauCeti.CoordinateSpace n → ℂ)
    (hF_cd : ∀ α, ContDiffOn ℝ ∞ (F α) (Ico (0 : ℝ) c.eps ×ˢ univ))
    (hF_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n), q.2 ∉ K → F α q = 0) :
    ∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m ((normalOpOfF c F hF_cd).coeff α) p‖ ≤ C := fun α ↦ by
  have h0_cd : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace n ↦ F α (0, z)) :=
    contDiffOn_univ.mp <| (hF_cd α).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨⟨le_rfl, c.eps_pos⟩, trivial⟩
  have h0_cs : HasCompactSupport (fun z : TauCeti.CoordinateSpace n ↦ F α (0, z)) :=
    HasCompactSupport.intro hK fun z hz ↦ hF_zero α (0, z) hz
  exact (bounded_derivs_comp_tail_of_cs h0_cs h0_cd).2

private lemma sliceOp_add_applySchwartz {k : ℕ} (N₁ N₂ : CoordDiffOp (n + 1) k) (ζ : ℝ)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    ((N₁.add N₂).sliceOp ζ).applySchwartz w z =
      (N₁.sliceOp ζ).applySchwartz w z + (N₂.sliceOp ζ).applySchwartz w z := by
  simp only [CoordDiffOp.sliceOp_applySchwartz, CoordDiffOp.add_coeff, add_mul,
    Finset.sum_add_distrib]

private lemma sliceOp_smul_applySchwartz {k : ℕ} (a : ℂ) (N : CoordDiffOp (n + 1) k) (ζ : ℝ)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    ((N.smul a).sliceOp ζ).applySchwartz w z = a * (N.sliceOp ζ).applySchwartz w z := by
  simp only [CoordDiffOp.sliceOp_applySchwartz, CoordDiffOp.smul_coeff, mul_assoc, Finset.mul_sum]

private lemma sliceOp_succLift_applySchwartz {k : ℕ} (N : CoordDiffOp (n + 1) k) (ζ : ℝ)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    (N.succLift.sliceOp ζ).applySchwartz w z = (N.sliceOp ζ).applySchwartz w z := by
  rw [CoordDiffOp.sliceOp_applySchwartz, CoordDiffOp.sliceOp_applySchwartz, Fintype.sum_sigma,
    Fintype.sum_sigma, Fin.sum_univ_castSucc]
  have hlast : ∑ u : Fin (Fin.last (k + 1)).1 → Fin (n + 1),
      N.succLift.coeff ⟨Fin.last (k + 1), u⟩ (consCoord 0 z) *
        ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord u).1 *
          (∂^{fun i : Fin (splitWord u).2.1 ↦
            EuclideanSpace.single ((splitWord u).2.2 i) (1 : ℝ)} w) z) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by simp [CoordDiffOp.succLift_coeff]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hr : r.castSucc.1 < k + 1 := r.2
  simp only [CoordDiffOp.succLift_coeff, hr, ↓reduceDIte]
  rfl

private lemma sliceOp_mulLeft_applySchwartz {k : ℕ}
    (g : TauCeti.CoordinateSpace (n + 1) → ℂ) (hg : ContDiff ℝ ∞ g)
    (N : CoordDiffOp (n + 1) k) (ζ : ℝ)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    ((N.mulLeft g hg).sliceOp ζ).applySchwartz w z =
      g (consCoord 0 z) * (N.sliceOp ζ).applySchwartz w z := by
  simp only [CoordDiffOp.sliceOp_applySchwartz, CoordDiffOp.mulLeft_coeff, mul_assoc,
    Finset.mul_sum]

private lemma sliceOp_congr_applySchwartz {k : ℕ} (N₁ N₂ : CoordDiffOp (n + 1) k)
    (hcoeff : ∀ α z, N₁.coeff α (consCoord 0 z) = N₂.coeff α (consCoord 0 z))
    (ζ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    (N₁.sliceOp ζ).applySchwartz w z = (N₂.sliceOp ζ).applySchwartz w z := by
  simp only [CoordDiffOp.sliceOp_applySchwartz, hcoeff]

omit [T2Space X] [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma fderiv_comp_exp_tail_eq (c : RhoCollar ρ)
    {F : ℝ × TauCeti.CoordinateSpace n → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Ico (0 : ℝ) c.eps ×ˢ univ))
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p 0 < Real.log (c.eps / 5)) :
    let S : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ univ
    let g : TauCeti.CoordinateSpace (n + 1) → ℂ :=
      fun q ↦ collarRadCut c (q 0) * F (Real.exp (q 0), tailCoord q)
    fderiv ℝ g p (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      (Real.exp (p 0) : ℂ) * fderivWithin ℝ F S (Real.exp (p 0), tailCoord p) (1, 0) ∧
    ∀ j : Fin n,
      fderiv ℝ g p (EuclideanSpace.single j.succ (1 : ℝ)) =
        fderivWithin ℝ F S (Real.exp (p 0), tailCoord p) (0, EuclideanSpace.single j (1 : ℝ)) := by
  intro S g
  let Φ : TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n :=
    fun q ↦ (Real.exp (q 0), tailCoord q)
  have hΦ_open : IsOpen (Ioo (0 : ℝ) c.eps ×ˢ (univ : Set (TauCeti.CoordinateSpace n))) :=
    isOpen_Ioo.prod isOpen_univ
  have hΦ_mem : Φ p ∈ Ioo (0 : ℝ) c.eps ×ˢ (univ : Set (TauCeti.CoordinateSpace n)) := by
    refine ⟨⟨Real.exp_pos (p 0), ?_⟩, trivial⟩
    calc Real.exp (p 0) < Real.exp (Real.log (c.eps / 5)) := Real.exp_lt_exp.mpr hp
      _ = c.eps / 5 := Real.exp_log (by linarith [c.eps_pos])
      _ < c.eps := by linarith [c.eps_pos]
  have hsub : Ioo (0 : ℝ) c.eps ×ˢ (univ : Set (TauCeti.CoordinateSpace n)) ⊆ S :=
    prod_mono (fun t ht ↦ ⟨ht.1.le, ht.2⟩) Subset.rfl
  have hS_nhds : S ∈ 𝓝 (Φ p) := Filter.mem_of_superset (hΦ_open.mem_nhds hΦ_mem) hsub
  have hF_d : DifferentiableAt ℝ F (Φ p) :=
    ((hF (Φ p) (hsub hΦ_mem)).contDiffAt hS_nhds).differentiableAt (by simp)
  have hfd_eq : fderivWithin ℝ F S (Φ p) = fderiv ℝ F (Φ p) := fderivWithin_of_mem_nhds hS_nhds
  let LΦ : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n :=
    ((Real.exp (p 0)) • headCLM n).prod (tailCLM n)
  have hΦ_d : HasFDerivAt Φ LΦ p := by
    have h1 : HasFDerivAt (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0))
        ((Real.exp (p 0)) • headCLM n) p := by
      have h := (Real.hasDerivAt_exp (p 0)).hasFDerivAt.comp p (headCLM n).hasFDerivAt
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (p 0)) ∘L headCLM n =
          (Real.exp (p 0)) • headCLM n := by
        ext v
        simp [smul_eq_mul, mul_comm]
      exact hL ▸ h
    exact h1.prodMk (tailCLM n).hasFDerivAt
  have hev : g =ᶠ[𝓝 p] (F ∘ Φ) := by
    have hop : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | q 0 < Real.log (c.eps / 5)} :=
      isOpen_lt (headCLM n).continuous continuous_const
    filter_upwards [hop.mem_nhds hp] with q hq
    simp only [g, Function.comp_apply, Φ, collarRadCut_eq_one_of_le c hq.le, one_mul]
  have hcomp := (hF_d.hasFDerivAt.comp p hΦ_d).congr_of_eventuallyEq hev
  rw [hcomp.fderiv, hfd_eq]
  constructor
  · have hL0 : LΦ (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
        (Real.exp (p 0)) • ((1 : ℝ), (0 : TauCeti.CoordinateSpace n)) := by
      apply Prod.ext
      · simp [LΦ]
      · ext k; simp [LΦ, tailCoord_apply]
    simp only [ContinuousLinearMap.comp_apply, hL0, map_smul, Complex.real_smul]
  · intro j
    have hLj : LΦ (EuclideanSpace.single j.succ (1 : ℝ)) =
        (0, EuclideanSpace.single j (1 : ℝ)) := by
      apply Prod.ext
      · simp [LΦ, Fin.succ_ne_zero]
      · ext k; simp [LΦ, tailCoord_apply, EuclideanSpace.single, PiLp.single_apply, Fin.succ_inj]
    simp only [ContinuousLinearMap.comp_apply, hLj]

omit [T2Space X] [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma fderiv_comp_zero_tail_eq (c : RhoCollar ρ)
    {F : ℝ × TauCeti.CoordinateSpace n → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Ico (0 : ℝ) c.eps ×ˢ univ))
    (p : TauCeti.CoordinateSpace (n + 1)) :
    let S : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ univ
    let g : TauCeti.CoordinateSpace (n + 1) → ℂ := fun q ↦ F (0, tailCoord q)
    fderiv ℝ g p (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 0 ∧
    ∀ j : Fin n,
      fderiv ℝ g p (EuclideanSpace.single j.succ (1 : ℝ)) =
        fderivWithin ℝ F S (0, tailCoord p) (0, EuclideanSpace.single j (1 : ℝ)) := by
  intro S g
  let Φ0 : TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n :=
    fun q ↦ (0, tailCoord q)
  let L0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n :=
    (0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).prod (tailCLM n)
  have hΦ0_d : HasFDerivWithinAt Φ0 L0 univ p :=
    ((hasFDerivAt_const (0 : ℝ) p).prodMk (tailCLM n).hasFDerivAt).hasFDerivWithinAt
  have hmaps : MapsTo Φ0 univ S := fun _ _ ↦ ⟨⟨le_rfl, c.eps_pos⟩, trivial⟩
  have hF_d : HasFDerivWithinAt F (fderivWithin ℝ F S (Φ0 p)) S (Φ0 p) :=
    ((hF (Φ0 p) (hmaps trivial)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp : HasFDerivAt g ((fderivWithin ℝ F S (Φ0 p)).comp L0) p :=
    (hasFDerivWithinAt_univ).mp (hF_d.comp p hΦ0_d hmaps)
  rw [hcomp.fderiv]
  constructor
  · have hL : L0 (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 0 := by
      apply Prod.ext
      · simp [L0]
      · ext k; simp [L0, tailCoord_apply]
    simp only [ContinuousLinearMap.comp_apply, hL, map_zero]
  · intro j
    have hL : L0 (EuclideanSpace.single j.succ (1 : ℝ)) =
        (0, EuclideanSpace.single j (1 : ℝ)) := by
      apply Prod.ext
      · simp [L0]
      · ext k; simp [L0, tailCoord_apply, EuclideanSpace.single, PiLp.single_apply, Fin.succ_inj]
    simp only [ContinuousLinearMap.comp_apply, hL, Φ0]

omit [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma bdryVecField_chart_apply_of_eventuallyEq (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ)
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    {z : TauCeti.CoordinateSpace n}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    let Wδ : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
      ⟨bdryVectorField c hρ δ, contMDiff_bdryVectorField c hρ δ⟩
    ∑ j : Fin n, ((collarCoordVFTail atlas i δ (0, z) j : ℝ) : ℂ) *
        fderiv ℝ (fun y ↦ g (ei.symm y)) z (EuclideanSpace.single j (1 : ℝ)) =
      vecFieldClosed Wδ g (ei.symm z) := by
  intro ei Wδ
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let y := ei.symm z
  let tr := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    (atlas.bdryCov.center i)
  have hy : y ∈ ei.source := ei.map_target hz
  have hri : ei y = z := ei.right_inv hz
  have htail := collarCoordVFTail_zero hρ atlas i δ hδ z
  let v : TauCeti.CoordinateSpace n := collarCoordVFTail atlas i δ (0, z)
  have hbasis : v = ∑ j : Fin n, (v j) • EuclideanSpace.single j (1 : ℝ) := by
    ext b; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hsum : ∑ j : Fin n, ((v j : ℝ) : ℂ) *
        fderiv ℝ (fun z' ↦ g (ei.symm z')) z (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ (fun z' ↦ g (ei.symm z')) z v := by
    conv_rhs => rw [hbasis, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Complex.real_smul]
  rw [hsum]
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) ei.symm z := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)).contMDiffAt
      (by simpa [extChartAt, ei] using ei.open_target.mem_nhds hz)
    simpa [extChartAt, ei] using h.mdifferentiableAt (by simp)
  have hWv : mfderiv (𝓡 n) (𝓡 n) ei.symm z v = bdryVectorField c hρ δ y := by
    have hbase : y ∈ tr.baseSet := by simpa [tr, ei] using hy
    have htriv : tr.symmL ℝ y v = bdryVectorField c hρ δ y := by
      rw [tr.symmL_apply hbase, show v = (tr ⟨y, bdryVectorField c hρ δ y⟩).2 from htail]
      exact tr.symm_apply_apply_mk hbase (bdryVectorField c hρ δ y)
    rw [← htriv, TangentBundle.symmL_trivializationAt (I := 𝓡 n) hy]
    have hri' : extChartAt (𝓡 n) (atlas.bdryCov.center i) y = z := by
      simpa [extChartAt, ei] using hri
    have hsymm_eq :
        ((extChartAt (𝓡 n) (atlas.bdryCov.center i)).symm : EuclideanSpace ℝ (Fin n) → _) =
          ei.symm := rfl
    rw [hri', hsymm_eq, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    rfl
  have hmv : ∀ f : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯,
      mvfderiv (𝓡 n) f y (bdryVectorField c hρ δ y) =
        fderiv ℝ (fun z' ↦ f (ei.symm z')) z v := fun f ↦ by
    have hcomp := mvfderiv_comp_apply_of_eq (g := f) z
      ((f.contMDiff y).mdifferentiableAt (by simp)) hsymm rfl v
    rw [mvfderiv_eq_fderiv, hWv] at hcomp
    exact hcomp.symm
  have hre : HasFDerivAt (fun z' ↦ g.re (ei.symm z'))
      (fderiv ℝ (fun z' ↦ g.re (ei.symm z')) z) z := by
    have hcd : ContDiffAt ℝ ∞ (fun z' ↦ g.re (ei.symm z')) z :=
      contMDiffAt_iff_contDiffAt.mp <|
        (g.re.contMDiff.comp_contMDiffOn
          (by simpa [extChartAt] using
            contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i))).contMDiffAt
          (ei.open_target.mem_nhds hz)
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have him : HasFDerivAt (fun z' ↦ g.im (ei.symm z'))
      (fderiv ℝ (fun z' ↦ g.im (ei.symm z')) z) z := by
    have hcd : ContDiffAt ℝ ∞ (fun z' ↦ g.im (ei.symm z')) z :=
      contMDiffAt_iff_contDiffAt.mp <|
        (g.im.contMDiff.comp_contMDiffOn
          (by simpa [extChartAt] using
            contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i))).contMDiffAt
          (ei.open_target.mem_nhds hz)
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hg_fd : HasFDerivAt (fun z' ↦ g (ei.symm z'))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun z' ↦ g.re (ei.symm z')) z) +
        Complex.I • Complex.ofRealCLM.comp (fderiv ℝ (fun z' ↦ g.im (ei.symm z')) z)) z := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z him).const_smul Complex.I)
    refine h1.congr_of_eventuallyEq (.of_forall fun z' ↦ ?_)
    simpa [mul_comm] using (Complex.re_add_im (g (ei.symm z'))).symm
  rw [hg_fd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  change (fderiv ℝ (fun z' ↦ g.re (ei.symm z')) z v : ℂ) +
      Complex.I * (fderiv ℝ (fun z' ↦ g.im (ei.symm z')) z v : ℂ) =
    (Derivation.complexify (TauCeti.vectorFieldDerivation Wδ) g) (ei.symm z)
  simp only [Derivation.complexify_apply, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.ofReal_apply, Pi.add_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  change (fderiv ℝ (fun z' ↦ g.re (ei.symm z')) z v : ℂ) +
      Complex.I * (fderiv ℝ (fun z' ↦ g.im (ei.symm z')) z v : ℂ) =
    (mvfderiv (𝓡 n) g.re y (bdryVectorField c hρ δ y) : ℂ) +
      Complex.I * (mvfderiv (𝓡 n) g.im y (bdryVectorField c hρ δ y) : ℂ)
  rw [hmv g.re, hmv g.im]

omit [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma mellinNormalOp_bVectorField_apply_eq (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (σ : ℂ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let WRe : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
      ⟨bdryVectorField c hρ V.re, contMDiff_bdryVectorField c hρ V.re⟩
    let WIm : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
      ⟨bdryVectorField c hρ V.im, contMDiff_bdryVectorField c hρ V.im⟩
    mellinNormalOp c hρ (bVectorFieldOnVanishing ρ V hV) σ g y =
      vecFieldClosed WRe g y + Complex.I * vecFieldClosed WIm g y +
        (Complex.I * σ) * (complexBCoeff V hV y.1 * g y) := by
  intro WRe WIm
  rw [mellinNormalOp_bVectorFieldOnVanishing c hρ V hV σ g]
  have hV_g : restrictBVectorField c hρ V g y =
      vecFieldClosed WRe g y + Complex.I * vecFieldClosed WIm g y := by
    let f := collarExtendBoundary c g
    have hfg : restrictToBoundary f = g := restrictToBoundary_collarExtendBoundary c hρ g
    have hre : restrictToBoundaryReal f.re = g.re := by
      ext z; simpa using congrArg Complex.re (congrArg (fun h ↦ h z) hfg)
    have him : restrictToBoundaryReal f.im = g.im := by
      ext z; simpa using congrArg Complex.im (congrArg (fun h ↦ h z) hfg)
    have h1 : restrictBVectorField c hρ V g y = restrictToBoundary (V f) y := by
      have := restrictBVectorField_restrictToBoundary c hρ V hV f
      rw [hfg] at this
      exact congrArg (fun h ↦ h y) this
    rw [h1, restrictToBoundary_apply]
    have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
      apply Derivation.ext_re_im <;> simp
    have hV_y := congrArg
      (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
          C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦
        D f y.1) hdec
    rw [hV_y]
    have hrr := congrArg (fun h ↦ h y)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.re (isRealBVectorField_re hV) f.re)
    have hri := congrArg (fun h ↦ h y)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.re (isRealBVectorField_re hV) f.im)
    have hir := congrArg (fun h ↦ h y)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.im (isRealBVectorField_im hV) f.re)
    have hii := congrArg (fun h ↦ h y)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.im (isRealBVectorField_im hV) f.im)
    simp only [restrictRealBVectorField_apply, restrictToBoundaryReal_apply, hre, him]
      at hrr hri hir hii
    have hWRe_y : WRe y = bdryVectorField c hρ V.re y := rfl
    have hWIm_y : WIm y = bdryVectorField c hρ V.im y := rfl
    change ((Derivation.complexify V.re + Complex.I • Derivation.complexify V.im) f) y.1 =
      (Derivation.complexify (TauCeti.vectorFieldDerivation WRe) g) y +
        Complex.I * (Derivation.complexify (TauCeti.vectorFieldDerivation WIm) g) y
    simp only [add_apply, smul_apply, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
      Pi.add_apply, Derivation.complexify_apply, ContMDiffMap.ofReal_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply,
      hWRe_y, hWIm_y, ← hrr, ← hri, ← hir, ← hii]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.complex_smul_apply,
    Pi.add_apply, Pi.mul_apply, restrictToBoundary_apply, hV_g]

private lemma exists_collarCoeff_rep (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (ψ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hψ_cs : HasCompactSupport (ψ : TauCeti.CoordinateSpace n → ℂ))
    (hψ_sub : tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    {W : Set (TauCeti.CoordinateSpace n)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    (hψ_one : ∀ z ∈ W, ψ z = 1) :
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    ∀ {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      G ∈ bDiffOpSubmodule ρ k →
      ∃ (F : MultiWord (n + 1) k → ℝ × TauCeti.CoordinateSpace n → ℂ)
        (hF_cd : ∀ α, ContDiffOn ℝ ∞ (F α) (Ico (0 : ℝ) c.eps ×ˢ univ))
        (hF_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n),
          q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F α q = 0),
        let P := collarOpOfF c hψ_cs F hF_cd hF_zero
        let N := normalOpOfF c F hF_cd
        (∀ (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
            {p : TauCeti.CoordinateSpace (n + 1)},
            p 0 < Real.log (c.eps / 5) → tailCoord p ∈ W →
            w =ᶠ[𝓝 p] (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) →
            P.applySchwartz w p =
              ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * (G u).1 (collarRawParam atlas i p)) ∧
        (∀ {p ξ : TauCeti.CoordinateSpace (n + 1)},
            p 0 ≤ Real.log (c.eps / 5) → tailCoord p ∈ W → ξ ≠ 0 →
            P.principalPoly p ξ =
              UnitTangentBundle.homogExt (k : ℝ) (diffPrincipalSymbol c k G)
                (collarLift hρ atlas i (Real.exp (p 0), tailCoord p) ξ)) ∧
        (∀ {p ξ : TauCeti.CoordinateSpace (n + 1)},
            tailCoord p ∈ W → ξ ≠ 0 →
            N.principalPoly p ξ =
              UnitTangentBundle.homogExt (k : ℝ) (diffPrincipalSymbol c k G)
                (collarLift hρ atlas i (0, tailCoord p) ξ)) ∧
        (∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
            (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) {z : TauCeti.CoordinateSpace n},
            z ∈ W → w =ᶠ[𝓝 z] (fun y ↦ g (ei.symm y)) →
            (N.sliceOp ζ).applySchwartz w z =
              mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g (ei.symm z)) := by
  intro ei
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ univ
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico (0 : ℝ) c.eps).prod uniqueDiffOn_univ
  have hlt_eps : Real.log (c.eps / 5) < Real.log c.eps :=
    Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
  intro k
  induction k with
  | zero =>
    intro G hG
    rcases bDiffOpSubmodule_zero_iff.mp hG with ⟨f, rfl⟩
    let F0 : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦
      let _ := Classical.propDecidable (q.2 ∈ ei.target)
      if q.2 ∈ ei.target then ψ q.2 * f (collarChartPt atlas i q).1 else 0
    have hf_cd : ContDiffOn ℝ ∞ (fun q : ℝ × TauCeti.CoordinateSpace n ↦
        f (collarChartPt atlas i q).1) (Ico (0 : ℝ) c.eps ×ˢ ei.target) :=
      contMDiffOn_iff_contDiffOn.mp <|
        (f.contMDiff.comp contMDiff_subtype_val).comp_contMDiffOn
          (contMDiffOn_collarChartPt atlas i)
    have hF0_cd : ContDiffOn ℝ ∞ F0 S := contDiffOn_collar_spatial_cutoff atlas i hψ_sub hf_cd
    have hF0_zero : ∀ q : ℝ × TauCeti.CoordinateSpace n,
        q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F0 q = 0 := fun q hq ↦ by
      dsimp only [F0]
      split_ifs
      · simp [image_eq_zero_of_notMem_tsupport hq]
      · rfl
    have huniq0 : (Finset.univ : Finset (MultiWord (n + 1) 0)) = {⟨0, Fin.elim0⟩} := by
      ext ⟨j, w⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hj : j = 0 := Fin.eq_zero j; subst hj
      have hw : w = Fin.elim0 := funext fun t ↦ Fin.elim0 t; subst hw; rfl
    have huniqW : (Finset.univ : Finset (Fin 0 → Fin (n + 1))) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun t ↦ Fin.elim0 t
    refine ⟨fun _ ↦ F0, fun _ ↦ hF0_cd, fun _ ↦ hF0_zero, ?_, ?_, ?_, ?_⟩
    · intro u w p hp htail hw
      have ht : tailCoord p ∈ ei.target := hW_sub htail
      rw [CoordDiffOp.applySchwartz_def, huniq0, Finset.sum_singleton]
      simp only [collarOpOfF, LineDeriv.iteratedLineDerivOp_fin_zero,
        collarRadCut_eq_one_of_le c hp.le, one_mul, F0, ht, ↓reduceIte,
        hψ_one _ htail, collarChartPt_val_exp_tail atlas i (hp.trans hlt_eps), hw.eq_of_nhds]
      change f (collarRawParam atlas i p) *
          (((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p)) =
        ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) *
          (f (collarRawParam atlas i p) * u.1 (collarRawParam atlas i p))
      ring
    · intro p ξ hp htail _
      have ht : tailCoord p ∈ ei.target := hW_sub htail
      rw [CoordDiffOp.principalPoly_def, huniqW, Finset.sum_singleton]
      simp only [collarOpOfF, Fin.prod_univ_zero, mul_one, collarRadCut_eq_one_of_le c hp, one_mul,
        F0, ht, ↓reduceIte, hψ_one _ htail, Nat.cast_zero,
        diffPrincipalSymbol_mulOnVanishing c hρ, homogExt_zero_comp_baseProj, collarLift_proj]
    · intro p ξ htail _
      have ht : tailCoord p ∈ ei.target := hW_sub htail
      rw [CoordDiffOp.principalPoly_def, huniqW, Finset.sum_singleton]
      simp only [normalOpOfF, Fin.prod_univ_zero, mul_one, F0, ht, ↓reduceIte,
        hψ_one _ htail, one_mul, Nat.cast_zero, diffPrincipalSymbol_mulOnVanishing c hρ,
        homogExt_zero_comp_baseProj, collarLift_proj]
    · intro ζ g w z hz hw
      have ht : z ∈ ei.target := hW_sub hz
      have hsw : splitWord (Fin.elim0 : Fin 0 → Fin (n + 1)) = (0, ⟨0, Fin.elim0⟩) := by
        have h0 : (Fin.elim0 : Fin 0 → Fin (n + 1)) =
            fun t : Fin 0 ↦ Fin.succ (Fin.elim0 t : Fin n) :=
          funext fun t ↦ Fin.elim0 t
        rw [h0, splitWord_comp_succ]
      have hderiv0 : ∀ p : ℕ × (Σ m : ℕ, Fin m → Fin n), p = (0, ⟨0, Fin.elim0⟩) →
          (∂^{fun i : Fin p.2.1 ↦ EuclideanSpace.single (p.2.2 i) (1 : ℝ)} w) z = w z := by
        rintro _ rfl
        exact congrArg (fun u : 𝓢(TauCeti.CoordinateSpace n, ℂ) ↦ u z)
          (LineDeriv.iteratedLineDerivOp_fin_zero _ w)
      rw [CoordDiffOp.sliceOp_applySchwartz, huniq0, Finset.sum_singleton]
      simp only [normalOpOfF, tailCoord_consCoord, hderiv0 _ hsw, hsw, pow_zero, one_mul,
        F0, ht, ↓reduceIte, hψ_one z hz, collarChartPt_val_zero hρ atlas i z, hw.eq_of_nhds,
        mellinNormalOp_mulOnVanishing c hρ]
      rfl
  | succ k ih =>
    intro G hG
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ ∃ (F : MultiWord (n + 1) (k + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ)
        (hF_cd : ∀ α, ContDiffOn ℝ ∞ (F α) S)
        (hF_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n),
          q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F α q = 0),
        let P := collarOpOfF c hψ_cs F hF_cd hF_zero
        let N := normalOpOfF c F hF_cd
        (∀ (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
            {p : TauCeti.CoordinateSpace (n + 1)},
            p 0 < Real.log (c.eps / 5) → tailCoord p ∈ W →
            w =ᶠ[𝓝 p] (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) →
            P.applySchwartz w p =
              ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * (Q u).1 (collarRawParam atlas i p)) ∧
        (∀ {p ξ : TauCeti.CoordinateSpace (n + 1)},
            p 0 ≤ Real.log (c.eps / 5) → tailCoord p ∈ W → ξ ≠ 0 →
            P.principalPoly p ξ =
              UnitTangentBundle.homogExt ((k + 1 : ℕ) : ℝ) (diffPrincipalSymbol c (k + 1) Q)
                (collarLift hρ atlas i (Real.exp (p 0), tailCoord p) ξ)) ∧
        (∀ {p ξ : TauCeti.CoordinateSpace (n + 1)},
            tailCoord p ∈ W → ξ ≠ 0 →
            N.principalPoly p ξ =
              UnitTangentBundle.homogExt ((k + 1 : ℕ) : ℝ) (diffPrincipalSymbol c (k + 1) Q)
                (collarLift hρ atlas i (0, tailCoord p) ξ)) ∧
        (∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
            (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) {z : TauCeti.CoordinateSpace n},
            z ∈ W → w =ᶠ[𝓝 z] (fun y ↦ g (ei.symm y)) →
            (N.sliceOp ζ).applySchwartz w z =
              mellinNormalOp c hρ Q ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g (ei.symm z)))
      ?_ ?_ ?_ ?_ ?_ hG
    · intro Q hQ
      obtain ⟨F, hF_cd, hF_zero, hact, _, _, hmel⟩ := ih hQ
      let F' : MultiWord (n + 1) (k + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ := fun α q ↦
        if h : α.1.1 < k + 1 then F ⟨⟨α.1.1, h⟩, α.2⟩ q else 0
      have hF'_cd : ∀ α, ContDiffOn ℝ ∞ (F' α) S := fun α ↦ by
        dsimp only [F']; split_ifs with h
        · exact hF_cd ⟨⟨α.1.1, h⟩, α.2⟩
        · exact contDiffOn_const
      have hF'_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n),
          q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F' α q = 0 := fun α q hq ↦ by
        dsimp only [F']; split_ifs with h
        · exact hF_zero _ q hq
        · rfl
      have hP_coeff : ∀ α p, (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).coeff α p =
          (collarOpOfF c hψ_cs F hF_cd hF_zero).succLift.coeff α p := fun α p ↦ by
        rw [CoordDiffOp.succLift_coeff]
        dsimp only [collarOpOfF, F']
        split_ifs <;> simp
      have hP_eq : collarOpOfF c hψ_cs F' hF'_cd hF'_zero =
          (collarOpOfF c hψ_cs F hF_cd hF_zero).succLift := by
        generalize collarOpOfF c hψ_cs F' hF'_cd hF'_zero = P1 at hP_coeff
        generalize (collarOpOfF c hψ_cs F hF_cd hF_zero).succLift = P2 at hP_coeff
        cases P1; cases P2; congr 1; funext α p; exact hP_coeff α p
      have hN_coeff : ∀ α p, (normalOpOfF c F' hF'_cd).coeff α p =
          (normalOpOfF c F hF_cd).succLift.coeff α p := fun α p ↦ by
        rw [CoordDiffOp.succLift_coeff]
        rfl
      have hN_eq : normalOpOfF c F' hF'_cd = (normalOpOfF c F hF_cd).succLift := by
        generalize normalOpOfF c F' hF'_cd = N1 at hN_coeff
        generalize (normalOpOfF c F hF_cd).succLift = N2 at hN_coeff
        cases N1; cases N2; congr 1; funext α p; exact hN_coeff α p
      refine ⟨F', hF'_cd, hF'_zero, ?_, ?_, ?_, ?_⟩
      · intro u w p hp htail hw
        rw [hP_eq, CoordDiffOp.succLift_applySchwartz]
        exact hact u w hp htail hw
      · intro p ξ _ _ _
        rw [hP_eq, CoordDiffOp.succLift_principalPoly,
          diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k) hQ, homogExt_zero]
      · intro p ξ _ _
        rw [hN_eq, CoordDiffOp.succLift_principalPoly,
          diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k) hQ, homogExt_zero]
      · intro ζ g w z hz hw
        rw [hN_eq, sliceOp_succLift_applySchwartz]
        exact hmel ζ g w hz hw
    · intro V hV R hR
      obtain ⟨FR, hFR_cd, hFR_zero, hactR, hsymPR, hsymNR, hmelR⟩ := ih hR
      let PR := collarOpOfF c hψ_cs FR hFR_cd hFR_zero
      let NR := normalOpOfF c FR hFR_cd
      let vRe : Fin (n + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ := fun j q ↦
        let _ := Classical.propDecidable (q.2 ∈ ei.target)
        if q.2 ∈ ei.target then
          ψ q.2 * ((collarCoordVF atlas i V.re (isRealBVectorField_re hV) q j : ℝ) : ℂ)
        else 0
      let vIm : Fin (n + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ := fun j q ↦
        let _ := Classical.propDecidable (q.2 ∈ ei.target)
        if q.2 ∈ ei.target then
          ψ q.2 * ((collarCoordVF atlas i V.im (isRealBVectorField_im hV) q j : ℝ) : ℂ)
        else 0
      let v : Fin (n + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ :=
        fun j q ↦ vRe j q + Complex.I * vIm j q
      have hv_cd : ∀ j, ContDiffOn ℝ ∞ (v j) S := fun j ↦ by
        have h1 : ContDiffOn ℝ ∞ (vRe j) S := contDiffOn_collar_spatial_cutoff atlas i hψ_sub <|
          Complex.ofRealCLM.contDiff.comp_contDiffOn <|
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
              (contDiffOn_collarCoordVF atlas i V.re (isRealBVectorField_re hV))
        have h2 : ContDiffOn ℝ ∞ (vIm j) S := contDiffOn_collar_spatial_cutoff atlas i hψ_sub <|
          Complex.ofRealCLM.contDiff.comp_contDiffOn <|
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
              (contDiffOn_collarCoordVF atlas i V.im (isRealBVectorField_im hV))
        exact h1.add (contDiffOn_const.mul h2)
      have hv_zero : ∀ j (q : ℝ × TauCeti.CoordinateSpace n),
          q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → v j q = 0 := fun j q hq ↦ by
        have h1 : vRe j q = 0 := by
          dsimp only [vRe]; split_ifs
          · simp [image_eq_zero_of_notMem_tsupport hq]
          · rfl
        have h2 : vIm j q = 0 := by
          dsimp only [vIm]; split_ifs
          · simp [image_eq_zero_of_notMem_tsupport hq]
          · rfl
        simp [v, h1, h2]
      let F' : MultiWord (n + 1) (k + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ := fun α q ↦
        (if h : α.1.1 < k + 1 then
          v 0 q * ((q.1 : ℂ) *
              fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S q (1, 0) +
              (ℓ : ℂ) * FR ⟨⟨α.1.1, h⟩, α.2⟩ q) +
          ∑ j : Fin n, v j.succ q *
            fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S q (0, EuclideanSpace.single j (1 : ℝ))
        else 0) +
        (if hm : 0 < α.1.1 then
          v (α.2 ⟨0, hm⟩) q *
            FR ⟨⟨α.1.1 - 1, by have := α.1.2; omega⟩,
              fun t ↦ α.2 ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩ q
        else 0)
      have hF'_cd : ∀ α, ContDiffOn ℝ ∞ (F' α) S := fun α ↦ by
        refine ContDiffOn.add ?_ ?_
        · by_cases h : α.1.1 < k + 1
          · simp only [h, ↓reduceDIte]
            have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S) S :=
              (hFR_cd ⟨⟨α.1.1, h⟩, α.2⟩).fderivWithin hS_ud (by simp)
            have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × TauCeti.CoordinateSpace n ↦
                v 0 q * ((q.1 : ℂ) * fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S q (1, 0) +
                  (ℓ : ℂ) * FR ⟨⟨α.1.1, h⟩, α.2⟩ q)) S :=
              (hv_cd 0).mul
                (((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul
                    ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : TauCeti.CoordinateSpace n))
                      ).contDiff.comp_contDiffOn hfd)).add
                  (contDiffOn_const.mul (hFR_cd ⟨⟨α.1.1, h⟩, α.2⟩)))
            have htail : ContDiffOn ℝ ∞ (fun q : ℝ × TauCeti.CoordinateSpace n ↦
                ∑ j : Fin n, v j.succ q *
                  fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S q
                    (0, EuclideanSpace.single j (1 : ℝ))) S :=
              ContDiffOn.sum fun j _ ↦ (hv_cd j.succ).mul
                ((ContinuousLinearMap.apply ℝ ℂ
                  ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd)
            exact h0.add htail
          · simp only [h, ↓reduceDIte]; exact contDiffOn_const
        · by_cases hm : 0 < α.1.1
          · simp only [hm, ↓reduceDIte]; exact (hv_cd _).mul (hFR_cd _)
          · simp only [hm, ↓reduceDIte]; exact contDiffOn_const
      have hF'_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n),
          q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F' α q = 0 := fun α q hq ↦ by
        dsimp only [F']
        have h1 : (if h : α.1.1 < k + 1 then
            v 0 q * ((q.1 : ℂ) * fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S q (1, 0) +
              (ℓ : ℂ) * FR ⟨⟨α.1.1, h⟩, α.2⟩ q) +
            ∑ j : Fin n, v j.succ q *
              fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S q (0, EuclideanSpace.single j (1 : ℝ))
          else 0) = 0 := by
          split_ifs
          · simp [hv_zero _ q hq]
          · rfl
        have h2 : (if hm : 0 < α.1.1 then
            v (α.2 ⟨0, hm⟩) q *
              FR ⟨⟨α.1.1 - 1, by have := α.1.2; omega⟩,
                fun t ↦ α.2 ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩ q
          else 0) = 0 := by
          split_ifs
          · simp [hv_zero _ q hq]
          · rfl
        rw [h1, h2, add_zero]
      let vPull : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ := fun j p ↦
        collarRadCut c (p 0) * v j (Real.exp (p 0), tailCoord p)
      have hvPull_cd : ∀ j, ContDiff ℝ ∞ (vPull j) := fun j ↦
        (bounded_derivs_collarPullback_of_contDiffOn c hψ_cs
          ((hv_cd j).mono (prod_mono (fun t ht ↦ ⟨ht.1, by linarith [c.eps_pos, ht.2]⟩) Subset.rfl))
          (hv_zero j) (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
          (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)).1
      let QP : CoordDiffOp (n + 1) (k + 1) :=
        (PR.vfComp vPull hvPull_cd).add
          (PR.succLift.mulLeft (fun p ↦ (ℓ : ℂ) * vPull 0 p) (contDiff_const.mul (hvPull_cd 0)))
      let v0 : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ :=
        fun j p ↦ v j (0, tailCoord p)
      have hv0_cd : ∀ j, ContDiff ℝ ∞ (v0 j) := fun j ↦
        (contDiffOn_univ.mp <| (hv_cd j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun _ _ ↦ ⟨⟨le_rfl, c.eps_pos⟩, trivial⟩).comp (tailCLM n).contDiff
      let QN : CoordDiffOp (n + 1) (k + 1) :=
        (NR.vfComp v0 hv0_cd).add
          (NR.succLift.mulLeft (fun p ↦ (ℓ : ℂ) * v0 0 p) (contDiff_const.mul (hv0_cd 0)))
      have hQP_coeff : ∀ α {p : TauCeti.CoordinateSpace (n + 1)},
          p 0 < Real.log (c.eps / 5) →
          (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).coeff α p = QP.coeff α p := by
        intro α p hp
        have hcut : collarRadCut c (p 0) = 1 := collarRadCut_eq_one_of_le c hp.le
        dsimp only [QP]
        rw [CoordDiffOp.add_coeff, CoordDiffOp.vfComp_coeff, CoordDiffOp.mulLeft_coeff,
          CoordDiffOp.succLift_coeff]
        dsimp only [collarOpOfF, F', vPull]
        rw [hcut, one_mul]
        have hpart1 : (if h : α.1.1 < k + 1 then
              v 0 (Real.exp (p 0), tailCoord p) *
                  ((Real.exp (p 0) : ℂ) *
                    fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S (Real.exp (p 0), tailCoord p) (1, 0) +
                    (ℓ : ℂ) * FR ⟨⟨α.1.1, h⟩, α.2⟩ (Real.exp (p 0), tailCoord p)) +
                ∑ j : Fin n, v j.succ (Real.exp (p 0), tailCoord p) *
                  fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S (Real.exp (p 0), tailCoord p)
                    (0, EuclideanSpace.single j (1 : ℝ))
            else 0) =
            (if h : α.1.1 < k + 1 then
              ∑ j : Fin (n + 1), (1 * v j (Real.exp (p 0), tailCoord p)) *
                fderiv ℝ (PR.coeff ⟨⟨α.1.1, h⟩, α.2⟩) p (EuclideanSpace.single j (1 : ℝ))
            else 0) +
            ((ℓ : ℂ) * (1 * v 0 (Real.exp (p 0), tailCoord p)) *
              if h : α.1.1 < k + 1 then PR.coeff ⟨⟨α.1.1, h⟩, α.2⟩ p else 0) := by
          by_cases h : α.1.1 < k + 1
          · simp only [h, ↓reduceDIte, one_mul, Fin.sum_univ_succ]
            have hfd := fderiv_comp_exp_tail_eq c (hFR_cd ⟨⟨α.1.1, h⟩, α.2⟩) hp
            change _ = v 0 (Real.exp (p 0), tailCoord p) *
                fderiv ℝ (fun q ↦ collarRadCut c (q 0) *
                  FR ⟨⟨α.1.1, h⟩, α.2⟩ (Real.exp (q 0), tailCoord q)) p
                  (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) +
              (∑ j : Fin n, v j.succ (Real.exp (p 0), tailCoord p) *
                fderiv ℝ (fun q ↦ collarRadCut c (q 0) *
                  FR ⟨⟨α.1.1, h⟩, α.2⟩ (Real.exp (q 0), tailCoord q)) p
                  (EuclideanSpace.single j.succ (1 : ℝ))) +
              (ℓ : ℂ) * v 0 (Real.exp (p 0), tailCoord p) *
                (collarRadCut c (p 0) * FR ⟨⟨α.1.1, h⟩, α.2⟩ (Real.exp (p 0), tailCoord p))
            rw [hfd.1, hcut, one_mul]
            simp_rw [hfd.2]
            ring
          · simp [h]
        have hpart2 : (if hm : 0 < α.1.1 then
              v (α.2 ⟨0, hm⟩) (Real.exp (p 0), tailCoord p) *
                FR ⟨⟨α.1.1 - 1, by have := α.1.2; omega⟩,
                  fun t ↦ α.2 ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩
                  (Real.exp (p 0), tailCoord p)
            else 0) =
            if hm : 0 < α.1.1 then
              (1 * v (α.2 ⟨0, hm⟩) (Real.exp (p 0), tailCoord p)) *
                PR.coeff ⟨⟨α.1.1 - 1, by have := α.1.2; omega⟩,
                  fun t ↦ α.2 ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩ p
            else 0 := by
          split_ifs with hm
          · simp only [PR, collarOpOfF, hcut, one_mul]
          · rfl
        rw [hpart1, hpart2]
        ring
      have hQN_coeff : ∀ α p, (normalOpOfF c F' hF'_cd).coeff α p = QN.coeff α p := by
        intro α p
        dsimp only [QN]
        rw [CoordDiffOp.add_coeff, CoordDiffOp.vfComp_coeff, CoordDiffOp.mulLeft_coeff,
          CoordDiffOp.succLift_coeff]
        dsimp only [NR, normalOpOfF, F', v0]
        have hpart1 : (if h : α.1.1 < k + 1 then
              v 0 (0, tailCoord p) *
                  (((0 : ℝ) : ℂ) * fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S (0, tailCoord p) (1, 0) +
                    (ℓ : ℂ) * FR ⟨⟨α.1.1, h⟩, α.2⟩ (0, tailCoord p)) +
                ∑ j : Fin n, v j.succ (0, tailCoord p) *
                  fderivWithin ℝ (FR ⟨⟨α.1.1, h⟩, α.2⟩) S (0, tailCoord p)
                    (0, EuclideanSpace.single j (1 : ℝ))
            else 0) =
            (if h : α.1.1 < k + 1 then
              ∑ j : Fin (n + 1), v j (0, tailCoord p) *
                fderiv ℝ (fun q ↦ FR ⟨⟨α.1.1, h⟩, α.2⟩ (0, tailCoord q)) p
                  (EuclideanSpace.single j (1 : ℝ))
            else 0) +
            ((ℓ : ℂ) * v 0 (0, tailCoord p) *
              if h : α.1.1 < k + 1 then FR ⟨⟨α.1.1, h⟩, α.2⟩ (0, tailCoord p) else 0) := by
          by_cases h : α.1.1 < k + 1
          · simp only [h, ↓reduceDIte, Fin.sum_univ_succ, Complex.ofReal_zero, zero_mul, zero_add]
            have hfd := fderiv_comp_zero_tail_eq c (hFR_cd ⟨⟨α.1.1, h⟩, α.2⟩) p
            rw [hfd.1, mul_zero, zero_add]
            simp_rw [hfd.2]
            ring
          · simp [h]
        rw [hpart1]
        ring
      have hv_sym : ∀ {q : ℝ × TauCeti.CoordinateSpace n} {ξ : TauCeti.CoordinateSpace (n + 1)},
          q.1 ∈ Ico (0 : ℝ) c.eps → q.2 ∈ W → ξ ≠ 0 →
          (∑ j : Fin (n + 1), v j q * (Complex.I * (ξ j : ℂ))) =
            UnitTangentBundle.homogExt 1 (bVectorFieldSymbol c hρ V hV)
              (collarLift hρ atlas i q ξ) := by
        intro q ξ hq1 hq2 hξ
        have hqt : q.2 ∈ ei.target := hW_sub hq2
        have hq_mem : q ∈ Ico (0 : ℝ) c.eps ×ˢ ei.target := ⟨hq1, hqt⟩
        have hsp : ∑ j : Fin (n + 1), v j q * (Complex.I * (ξ j : ℂ)) =
            (∑ j : Fin (n + 1),
              ((collarCoordVF atlas i V.re (isRealBVectorField_re hV) q j : ℝ) : ℂ) *
                (Complex.I * (ξ j : ℂ))) +
            Complex.I * (∑ j : Fin (n + 1),
              ((collarCoordVF atlas i V.im (isRealBVectorField_im hV) q j : ℝ) : ℂ) *
                (Complex.I * (ξ j : ℂ))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [v, vRe, vIm, hqt, ↓reduceIte, hψ_one _ hq2, one_mul]
          ring
        rw [hsp,
          collarLift_realBVectorFieldSymbol hρ atlas i V.re (isRealBVectorField_re hV) hq_mem hξ,
          collarLift_realBVectorFieldSymbol hρ atlas i V.im (isRealBVectorField_im hV) hq_mem hξ,
          homogExt_bVectorFieldSymbol]
      refine ⟨F', hF'_cd, hF'_zero, ?_, ?_, ?_, ?_⟩
      · intro u w p hp htail hw
        have ht : tailCoord p ∈ ei.target := hW_sub htail
        have hP_app : (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).applySchwartz w p =
            QP.applySchwartz w p := by
          rw [CoordDiffOp.applySchwartz_def, CoordDiffOp.applySchwartz_def]
          refine Finset.sum_congr rfl fun α _ ↦ by rw [hQP_coeff α hp]
        rw [hP_app, CoordDiffOp.add_applySchwartz, CoordDiffOp.vfComp_applySchwartz,
          CoordDiffOp.mulLeft_applySchwartz, CoordDiffOp.succLift_applySchwartz]
        have hev_R : PR.applySchwartz w =ᶠ[𝓝 p]
            fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * (R u).1 (collarRawParam atlas i q) := by
          obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hw
          have hop1 : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | q 0 < Real.log (c.eps / 5)} :=
            isOpen_lt (headCLM n).continuous continuous_const
          have hop2 : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | tailCoord q ∈ W} :=
            hW_open.preimage (tailCLM n).continuous
          filter_upwards [((hop1.inter hop2).inter hUopen).mem_nhds ⟨⟨hp, htail⟩, hpU⟩] with q hq
          exact hactR u w hq.1.1 hq.1.2
            (Filter.eventually_of_mem (hUopen.mem_nhds hq.2) fun y hy ↦ hUsub hy)
        rw [hev_R.fderiv_eq, hev_R.eq_of_nhds]
        have hp_log : p ∈ collarLogOpen c atlas i := ⟨hp.trans hlt_eps, hW_sub htail⟩
        have hRu_cd : ContDiffOn ℝ ∞ (fun q ↦ (R u).1 (collarRawParam atlas i q))
            (collarLogOpen c atlas i) :=
          contMDiffOn_iff_contDiffOn.mp
            ((R u).1.contMDiff.comp_contMDiffOn (contMDiffOn_collarRawParam atlas i))
        have hRu_d : DifferentiableAt ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p :=
          (hRu_cd.contDiffAt ((isOpen_collarLogOpen c atlas i).mem_nhds hp_log)).differentiableAt
            (by simp)
        have hexp_d : HasFDerivAt
            (fun q : TauCeti.CoordinateSpace (n + 1) ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ))
            (((-ℓ * Real.exp (-ℓ * p 0) : ℝ) : ℂ) • (Complex.ofRealCLM.comp (headCLM n))) p := by
          have h1 : HasFDerivAt (fun q : TauCeti.CoordinateSpace (n + 1) ↦ -ℓ * q 0)
              ((-ℓ) • headCLM n) p :=
            ((headCLM n).hasFDerivAt (x := p)).const_mul (-ℓ)
          have h2 : HasFDerivAt (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (-ℓ * q 0))
              ((Real.exp (-ℓ * p 0)) • ((-ℓ) • headCLM n)) p := by
            have h := (Real.hasDerivAt_exp (-ℓ * p 0)).hasFDerivAt.comp p h1
            have hL : ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (-ℓ * p 0)) ∘L
                ((-ℓ) • headCLM n) = (Real.exp (-ℓ * p 0)) • ((-ℓ) • headCLM n) := by
              ext z; simp [smul_eq_mul]; ring
            exact hL ▸ h
          have h3 : HasFDerivAt
              (fun q : TauCeti.CoordinateSpace (n + 1) ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ))
              (Complex.ofRealCLM ∘L ((Real.exp (-ℓ * p 0)) • ((-ℓ) • headCLM n))) p :=
            Complex.ofRealCLM.hasFDerivAt.comp p h2
          have hL3 : Complex.ofRealCLM ∘L ((Real.exp (-ℓ * p 0)) • ((-ℓ) • headCLM n)) =
              (((-ℓ * Real.exp (-ℓ * p 0) : ℝ) : ℂ) • (Complex.ofRealCLM.comp (headCLM n))) := by
            ext z
            simp only [ContinuousLinearMap.comp_apply, smul_apply, headCLM_apply,
              Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
            ring
          exact hL3 ▸ h3
        have hprod := (hexp_d.fun_mul hRu_d.hasFDerivAt).fderiv
        rw [hprod]
        have hcut : collarRadCut c (p 0) = 1 := collarRadCut_eq_one_of_le c hp.le
        have hcancel : ∑ j : Fin (n + 1), vPull j p *
              (fderiv ℝ (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) *
                (R u).1 (collarRawParam atlas i q)) p (EuclideanSpace.single j (1 : ℝ))) +
            (ℓ : ℂ) * vPull 0 p *
              (((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * (R u).1 (collarRawParam atlas i p)) =
            ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) *
              ∑ j : Fin (n + 1), v j (Real.exp (p 0), tailCoord p) *
                fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p
                  (EuclideanSpace.single j (1 : ℝ)) := by
          rw [hprod, Fin.sum_univ_succ, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
          have htail_eq : ∑ j : Fin n, vPull j.succ p *
                ((((Real.exp (-ℓ * p 0) : ℝ) : ℂ) •
                    fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p +
                  (R u).1 (collarRawParam atlas i p) •
                    (((-ℓ * Real.exp (-ℓ * p 0) : ℝ) : ℂ) •
                      (Complex.ofRealCLM.comp (headCLM n))))
                  (EuclideanSpace.single j.succ (1 : ℝ))) =
              ∑ j : Fin n, ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) *
                (v j.succ (Real.exp (p 0), tailCoord p) *
                  fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p
                    (EuclideanSpace.single j.succ (1 : ℝ))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hne0 : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp only [vPull, hcut, one_mul, add_apply,
              smul_apply, ContinuousLinearMap.comp_apply, headCLM_apply,
              EuclideanSpace.single, PiLp.single_apply, hne0, ↓reduceIte,
              Complex.ofRealCLM_apply, Complex.ofReal_zero, smul_eq_mul]
            ring
          rw [htail_eq]
          simp only [vPull, hcut, one_mul, add_apply,
            smul_apply, ContinuousLinearMap.comp_apply, headCLM_apply,
            EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, Complex.ofRealCLM_apply,
            Complex.ofReal_one, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_neg]
          ring
        rw [← hprod, hcancel]
        have hfd_vec : ∀ (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
            (hδ : IsRealBVectorField ρ δ),
            ∑ j : Fin (n + 1),
              ((collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p) j : ℝ) : ℂ) *
                fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p
                  (EuclideanSpace.single j (1 : ℝ)) =
              Derivation.complexify δ (R u).1 (collarRawParam atlas i p) := by
          intro δ hδ
          have hbasis : collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p) =
              ∑ j : Fin (n + 1), (collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p) j) •
                EuclideanSpace.single j (1 : ℝ) := by
            ext b; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
          rw [← fderiv_comp_collarRawParam_collarCoordVF atlas i δ hδ (R u).1 hp_log]
          conv_rhs => rw [hbasis, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Complex.real_smul]
        have hsum : ∑ j : Fin (n + 1), v j (Real.exp (p 0), tailCoord p) *
              fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p
                (EuclideanSpace.single j (1 : ℝ)) =
            (∑ j : Fin (n + 1),
              ((collarCoordVF atlas i V.re (isRealBVectorField_re hV)
                  (Real.exp (p 0), tailCoord p) j : ℝ) : ℂ) *
                fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p
                  (EuclideanSpace.single j (1 : ℝ))) +
            Complex.I * (∑ j : Fin (n + 1),
              ((collarCoordVF atlas i V.im (isRealBVectorField_im hV)
                  (Real.exp (p 0), tailCoord p) j : ℝ) : ℂ) *
                fderiv ℝ (fun q ↦ (R u).1 (collarRawParam atlas i q)) p
                  (EuclideanSpace.single j (1 : ℝ))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [v, vRe, vIm, ht, ↓reduceIte, hψ_one _ htail, one_mul]
          ring
        rw [hsum, hfd_vec V.re (isRealBVectorField_re hV), hfd_vec V.im (isRealBVectorField_im hV)]
        congr 1
        have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
          apply Derivation.ext_re_im <;> simp
        have hval := congrArg
          (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
              C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦
            D (R u).1 (collarRawParam atlas i p)) hdec
        change _ = V (R u).1 (collarRawParam atlas i p)
        rw [hval]
        simp only [add_apply, smul_apply, ContMDiffMap.coe_add,
          Pi.add_apply, ContMDiffMap.complex_smul_apply]
      · intro p ξ hp htail hξ
        have hcut : collarRadCut c (p 0) = 1 := collarRadCut_eq_one_of_le c hp
        have hP_poly : (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).principalPoly p ξ =
            (PR.vfComp vPull hvPull_cd).principalPoly p ξ := by
          rw [CoordDiffOp.principalPoly_def, CoordDiffOp.principalPoly_def]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          congr 1
          rw [CoordDiffOp.vfComp_coeff]
          dsimp only [collarOpOfF, F', vPull, PR]
          have hnot : ¬ (Fin.last (k + 1)).1 < k + 1 := by simp
          have hpos : 0 < (Fin.last (k + 1)).1 := by simp
          simp only [hnot, hpos, ↓reduceDIte, zero_add, hcut, one_mul]
        rw [hP_poly, CoordDiffOp.vfComp_principalPoly, hsymPR hp htail hξ]
        have hq1 : Real.exp (p 0) ∈ Ico (0 : ℝ) c.eps :=
          ⟨(Real.exp_pos _).le, by
            calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 5)) := Real.exp_le_exp.mpr hp
              _ = c.eps / 5 := Real.exp_log (by linarith [c.eps_pos])
              _ < c.eps := by linarith [c.eps_pos]⟩
        have hsum_v : ∑ j : Fin (n + 1), vPull j p * (Complex.I * (ξ j : ℂ)) =
            UnitTangentBundle.homogExt 1 (bVectorFieldSymbol c hρ V hV)
              (collarLift hρ atlas i (Real.exp (p 0), tailCoord p) ξ) := by
          simpa only [vPull, hcut, one_mul] using hv_sym hq1 htail hξ
        have hne := collarLift_snd_ne_zero hρ atlas i (q := (Real.exp (p 0), tailCoord p))
          ⟨hq1, hW_sub htail⟩ hξ
        have hcomp := diffPrincipalSymbol_comp c hρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR
        rw [Nat.add_comm 1 k, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] at hcomp
        rw [hsum_v, hcomp, show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring,
          homogExt_mul 1 (k : ℝ) _ _ hne]
      · intro p ξ htail hξ
        have hN_poly : (normalOpOfF c F' hF'_cd).principalPoly p ξ = QN.principalPoly p ξ := by
          rw [CoordDiffOp.principalPoly_def, CoordDiffOp.principalPoly_def]
          refine Finset.sum_congr rfl fun w _ ↦ by rw [hQN_coeff]
        rw [hN_poly, CoordDiffOp.add_principalPoly, CoordDiffOp.vfComp_principalPoly,
          CoordDiffOp.mulLeft_principalPoly, CoordDiffOp.succLift_principalPoly, mul_zero, add_zero,
          hsymNR htail hξ]
        have hq1 : (0 : ℝ) ∈ Ico (0 : ℝ) c.eps := ⟨le_rfl, c.eps_pos⟩
        have hne := collarLift_snd_ne_zero hρ atlas i (q := (0, tailCoord p))
          ⟨hq1, hW_sub htail⟩ hξ
        have hcomp := diffPrincipalSymbol_comp c hρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR
        rw [Nat.add_comm 1 k, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] at hcomp
        rw [hv_sym hq1 htail hξ, hcomp, show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring,
          homogExt_mul 1 (k : ℝ) _ _ hne]
      · intro ζ g w z hz hw
        have hzt : z ∈ ei.target := hW_sub hz
        have hN_sl : ((normalOpOfF c F' hF'_cd).sliceOp ζ).applySchwartz w z =
            (QN.sliceOp ζ).applySchwartz w z :=
          sliceOp_congr_applySchwartz _ _ (fun α y ↦ hQN_coeff α (consCoord 0 y)) ζ w z
        rw [hN_sl, sliceOp_add_applySchwartz, sliceOp_mulLeft_applySchwartz,
          sliceOp_succLift_applySchwartz,
          NR.sliceOp_vfComp_applySchwartz (fun _ _ _ ↦ by simp [NR, normalOpOfF])
            (normalOpOfF_bdd c hψ_cs FR hFR_cd hFR_zero) v0 hv0_cd
            (fun _ _ _ ↦ by simp [v0])]
        let σ : ℂ := (2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)
        let gR : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
          mellinNormalOp c hρ R σ g
        have hev_R : (NR.sliceOp ζ).applySchwartz w =ᶠ[𝓝 z] fun y ↦ gR (ei.symm y) := by
          obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hw
          filter_upwards [(hW_open.inter hUopen).mem_nhds ⟨hz, hzU⟩] with y hy
          exact hmelR ζ g w hy.1
            (Filter.eventually_of_mem (hUopen.mem_nhds hy.2) fun y' hy' ↦ hUsub hy')
        rw [hev_R.fderiv_eq, hev_R.eq_of_nhds,
          mellinNormalOp_comp_of_mem c hρ (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR,
          LinearMap.comp_apply, mellinNormalOp_bVectorField_apply_eq c hρ V hV σ gR (ei.symm z)]
        have hv0_0 : v0 0 (consCoord 0 z) = complexBCoeff V hV (ei.symm z).1 := by
          simp only [v0, tailCoord_consCoord, v, vRe, vIm, hzt, ↓reduceIte, hψ_one z hz, one_mul]
          change ((consCoord (collarCoordVF0 atlas i V.re (isRealBVectorField_re hV) (0, z))
              (collarCoordVFTail atlas i V.re (0, z)) 0 : ℝ) : ℂ) +
            Complex.I * ((consCoord (collarCoordVF0 atlas i V.im
              (isRealBVectorField_im hV) (0, z))
              (collarCoordVFTail atlas i V.im (0, z)) 0 : ℝ) : ℂ) =
            complexBCoeff V hV (ei.symm z).1
          simp only [consCoord_zero, collarCoordVF0_zero hρ atlas i,
            complexBCoeff_apply_eq_bCoeff hρ V hV]
          rfl
        have hv0_tail : ∑ j : Fin n, v0 j.succ (consCoord 0 z) *
              fderiv ℝ (fun y ↦ gR (ei.symm y)) z (EuclideanSpace.single j (1 : ℝ)) =
            vecFieldClosed ⟨bdryVectorField c hρ V.re, contMDiff_bdryVectorField c hρ V.re⟩
                gR (ei.symm z) +
              Complex.I * vecFieldClosed
                ⟨bdryVectorField c hρ V.im, contMDiff_bdryVectorField c hρ V.im⟩
                gR (ei.symm z) := by
          have hsp : ∑ j : Fin n, v0 j.succ (consCoord 0 z) *
                fderiv ℝ (fun y ↦ gR (ei.symm y)) z (EuclideanSpace.single j (1 : ℝ)) =
              (∑ j : Fin n, ((collarCoordVFTail atlas i V.re (0, z) j : ℝ) : ℂ) *
                fderiv ℝ (fun y ↦ gR (ei.symm y)) z (EuclideanSpace.single j (1 : ℝ))) +
              Complex.I * (∑ j : Fin n, ((collarCoordVFTail atlas i V.im (0, z) j : ℝ) : ℂ) *
                fderiv ℝ (fun y ↦ gR (ei.symm y)) z (EuclideanSpace.single j (1 : ℝ))) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [v0, tailCoord_consCoord, v, vRe, vIm, hzt, ↓reduceIte, hψ_one z hz, one_mul]
            change (((consCoord (collarCoordVF0 atlas i V.re (isRealBVectorField_re hV) (0, z))
                (collarCoordVFTail atlas i V.re (0, z)) j.succ : ℝ) : ℂ) +
              Complex.I * ((consCoord (collarCoordVF0 atlas i V.im
                (isRealBVectorField_im hV) (0, z))
                (collarCoordVFTail atlas i V.im (0, z)) j.succ : ℝ) : ℂ)) * _ = _
            simp only [consCoord_succ]
            ring
          rw [hsp,
            bdryVecField_chart_apply_of_eventuallyEq hρ atlas i V.re (isRealBVectorField_re hV)
              gR hzt,
            bdryVecField_chart_apply_of_eventuallyEq hρ atlas i V.im (isRealBVectorField_im hV)
              gR hzt]
        rw [hv0_tail, hv0_0]
        have hIσ : Complex.I * σ = 2 * π * Complex.I * (ζ : ℂ) + (ℓ : ℂ) := by
          dsimp only [σ]
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hIσ]
        ring
    · refine ⟨fun _ _ ↦ 0, fun _ ↦ contDiffOn_const, fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
      · intro u w p _ _ _
        simp [CoordDiffOp.applySchwartz_def, collarOpOfF]
      · intro p ξ _ _ _
        simp [CoordDiffOp.principalPoly_def, collarOpOfF, diffPrincipalSymbol_zero c hρ,
          homogExt_zero]
      · intro p ξ _ _
        simp [CoordDiffOp.principalPoly_def, normalOpOfF, diffPrincipalSymbol_zero c hρ,
          homogExt_zero]
      · intro ζ g w z _ _
        simp [CoordDiffOp.sliceOp_applySchwartz, normalOpOfF, mellinNormalOp_zero]
    · rintro Q₁ Q₂ hQ₁ hQ₂ ⟨F₁, hF₁_cd, hF₁_zero, hact₁, hsymP₁, hsymN₁, hmel₁⟩
        ⟨F₂, hF₂_cd, hF₂_zero, hact₂, hsymP₂, hsymN₂, hmel₂⟩
      let F' : MultiWord (n + 1) (k + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ :=
        fun α q ↦ F₁ α q + F₂ α q
      have hF'_cd : ∀ α, ContDiffOn ℝ ∞ (F' α) S := fun α ↦ (hF₁_cd α).add (hF₂_cd α)
      have hF'_zero : ∀ α q, q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F' α q = 0 :=
        fun α q hq ↦ by simp [F', hF₁_zero α q hq, hF₂_zero α q hq]
      refine ⟨F', hF'_cd, hF'_zero, ?_, ?_, ?_, ?_⟩
      · intro u w p hp htail hw
        have hadd : (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).applySchwartz w p =
            (collarOpOfF c hψ_cs F₁ hF₁_cd hF₁_zero).applySchwartz w p +
            (collarOpOfF c hψ_cs F₂ hF₂_cd hF₂_zero).applySchwartz w p := by
          simp only [CoordDiffOp.applySchwartz_def, collarOpOfF, F', mul_add, add_mul,
            Finset.sum_add_distrib]
        rw [hadd, hact₁ u w hp htail hw, hact₂ u w hp htail hw]
        simp only [LinearMap.add_apply, Submodule.coe_add, ContMDiffMap.coe_add, Pi.add_apply,
          mul_add]
      · intro p ξ hp htail hξ
        have hadd : (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).principalPoly p ξ =
            (collarOpOfF c hψ_cs F₁ hF₁_cd hF₁_zero).principalPoly p ξ +
            (collarOpOfF c hψ_cs F₂ hF₂_cd hF₂_zero).principalPoly p ξ := by
          simp only [CoordDiffOp.principalPoly_def, collarOpOfF, F', mul_add, add_mul,
            Finset.sum_add_distrib]
        rw [hadd, hsymP₁ hp htail hξ, hsymP₂ hp htail hξ,
          diffPrincipalSymbol_add c hρ hQ₁ hQ₂, homogExt_add]
      · intro p ξ htail hξ
        have hadd : (normalOpOfF c F' hF'_cd).principalPoly p ξ =
            (normalOpOfF c F₁ hF₁_cd).principalPoly p ξ +
            (normalOpOfF c F₂ hF₂_cd).principalPoly p ξ := by
          simp only [CoordDiffOp.principalPoly_def, normalOpOfF, F', add_mul,
            Finset.sum_add_distrib]
        rw [hadd, hsymN₁ htail hξ, hsymN₂ htail hξ,
          diffPrincipalSymbol_add c hρ hQ₁ hQ₂, homogExt_add]
      · intro ζ g w z hz hw
        have hadd : ((normalOpOfF c F' hF'_cd).sliceOp ζ).applySchwartz w z =
            ((normalOpOfF c F₁ hF₁_cd).sliceOp ζ).applySchwartz w z +
            ((normalOpOfF c F₂ hF₂_cd).sliceOp ζ).applySchwartz w z := by
          simp only [CoordDiffOp.sliceOp_applySchwartz, normalOpOfF, F', add_mul,
            Finset.sum_add_distrib]
        rw [hadd, hmel₁ ζ g w hz hw, hmel₂ ζ g w hz hw, mellinNormalOp_add_of_mem c hρ hQ₁ hQ₂]
        rfl
    · rintro a Q hQ ⟨F, hF_cd, hF_zero, hact, hsymP, hsymN, hmel⟩
      let F' : MultiWord (n + 1) (k + 1) → ℝ × TauCeti.CoordinateSpace n → ℂ :=
        fun α q ↦ a * F α q
      have hF'_cd : ∀ α, ContDiffOn ℝ ∞ (F' α) S := fun α ↦ contDiffOn_const.mul (hF_cd α)
      have hF'_zero : ∀ α q, q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) → F' α q = 0 :=
        fun α q hq ↦ by simp [F', hF_zero α q hq]
      refine ⟨F', hF'_cd, hF'_zero, ?_, ?_, ?_, ?_⟩
      · intro u w p hp htail hw
        have hsm : (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).applySchwartz w p =
            a * (collarOpOfF c hψ_cs F hF_cd hF_zero).applySchwartz w p := by
          simp only [CoordDiffOp.applySchwartz_def, collarOpOfF, F', Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ by ring
        rw [hsm, hact u w hp htail hw]
        simp only [LinearMap.smul_apply, SetLike.val_smul, ContMDiffMap.complex_smul_apply]
        ring
      · intro p ξ hp htail hξ
        have hsm : (collarOpOfF c hψ_cs F' hF'_cd hF'_zero).principalPoly p ξ =
            a * (collarOpOfF c hψ_cs F hF_cd hF_zero).principalPoly p ξ := by
          simp only [CoordDiffOp.principalPoly_def, collarOpOfF, F', Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [hsm, hsymP hp htail hξ, diffPrincipalSymbol_smul c hρ a hQ, homogExt_smul]
      · intro p ξ htail hξ
        have hsm : (normalOpOfF c F' hF'_cd).principalPoly p ξ =
            a * (normalOpOfF c F hF_cd).principalPoly p ξ := by
          simp only [CoordDiffOp.principalPoly_def, normalOpOfF, F', Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [hsm, hsymN htail hξ, diffPrincipalSymbol_smul c hρ a hQ, homogExt_smul]
      · intro ζ g w z hz hw
        have hsm : ((normalOpOfF c F' hF'_cd).sliceOp ζ).applySchwartz w z =
            a * ((normalOpOfF c F hF_cd).sliceOp ζ).applySchwartz w z := by
          simp only [CoordDiffOp.sliceOp_applySchwartz, normalOpOfF, F', Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ by ring
        rw [hsm, hmel ζ g w hz hw, mellinNormalOp_smul_of_mem c hρ a hQ]
        simp [LinearMap.smul_apply]

/-- Local collar-chart `CoordDiffOp` representation `P` and frozen boundary normal operator `N`
for $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ with weight $\ell \in \mathbb{R}$, combining:
- globally bounded derivatives of all orders for `P` and `N`,
- $x_0$-independence of `N`,
- exact local action of `P` on $e^{-\ell x} u(e^x, z)$,
- principal symbol match with $\sigma_{\mathrm{b}, k}(G)$ via `collarLift` for both `P` and `N`,
- exact intertwining of `N.sliceOp ζ` with `mellinNormalOp c hρ G (2πζ - iℓ)`, and
- $O(e^R)$ Bessel-potential norm bound on the left-tail Hadamard remainder. -/
theorem exists_collarCoordDiffOp (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (ψ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hψ_cs : HasCompactSupport (ψ : TauCeti.CoordinateSpace n → ℂ))
    (hψ_sub : tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    {W : Set (TauCeti.CoordinateSpace n)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    (hψ_one : ∀ z ∈ W, ψ z = 1) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k) :
    ∃ (P N : CoordDiffOp (n + 1) k),
      (∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
        ‖iteratedFDeriv ℝ m (P.coeff α) p‖ ≤ C) ∧
      (∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
        ‖iteratedFDeriv ℝ m (N.coeff α) p‖ ≤ C) ∧
      (∀ α x z, N.coeff α (consCoord x z) = N.coeff α (consCoord 0 z)) ∧
      (∀ (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
          {p : TauCeti.CoordinateSpace (n + 1)},
          p 0 < Real.log (c.eps / 5) → tailCoord p ∈ W →
          w =ᶠ[𝓝 p] (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) →
          P.applySchwartz w p =
            ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * (G u).1 (collarRawParam atlas i p)) ∧
      (∀ {p ξ : TauCeti.CoordinateSpace (n + 1)},
          p 0 ≤ Real.log (c.eps / 5) → tailCoord p ∈ W → ξ ≠ 0 →
          P.principalPoly p ξ =
            UnitTangentBundle.homogExt (k : ℝ) (diffPrincipalSymbol c k G)
              (collarLift hρ atlas i (Real.exp (p 0), tailCoord p) ξ)) ∧
      (∀ {p ξ : TauCeti.CoordinateSpace (n + 1)},
          tailCoord p ∈ W → ξ ≠ 0 →
          N.principalPoly p ξ =
            UnitTangentBundle.homogExt (k : ℝ) (diffPrincipalSymbol c k G)
              (collarLift hρ atlas i (0, tailCoord p) ξ)) ∧
      (∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
          (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) {z : TauCeti.CoordinateSpace n},
          z ∈ W →
          w =ᶠ[𝓝 z] (fun y ↦
            g ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm y)) →
          (N.sliceOp ζ).applySchwartz w z =
            mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g
              ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z)) ∧
      (∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R ≤ Real.log (c.eps / 5) - 2 →
          ∀ w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
            ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
                (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
                    collarLeftCut R (p 0))
                  (P.applySchwartzMap w - N.applySchwartzMap w))‖ ≤
              C * Real.exp R * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖) := by
  obtain ⟨F, hF_cd, hF_zero, hact, hsymP, hsymN, hmel⟩ :=
    exists_collarCoeff_rep hρ atlas i ℓ ψ hψ_cs hψ_sub hW_open hW_sub hψ_one hG
  let P := collarOpOfF c hψ_cs F hF_cd hF_zero
  let N := normalOpOfF c F hF_cd
  have hP_bdd : ∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (P.coeff α) p‖ ≤ C := fun α ↦
    (bounded_derivs_collarPullback_of_contDiffOn c hψ_cs
      ((hF_cd α).mono (prod_mono (fun t ht ↦ ⟨ht.1, by linarith [c.eps_pos, ht.2]⟩) Subset.rfl))
      (hF_zero α) (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
      (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)).2
  exact ⟨P, N, hP_bdd, normalOpOfF_bdd c hψ_cs F hF_cd hF_zero,
    fun _ _ _ ↦ by simp [N, normalOpOfF], hact, hsymP, hsymN, hmel,
    fun r ↦ exists_hadamard_leftTail_bound c hψ_cs F hF_cd hF_zero P N
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) r⟩

end CollarLocalSymbol

/-! ### Section 3: Global Boundary Mellin Transform and Plancherel Disintegration -/

section GlobalBoundaryMellin

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [T2Space X] [CompactSpace X] [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Radial weighted collar profile of $u \in \dot{C}^\infty(X; \mathbb{C})$ at a boundary point
$y \in \partial X$ and logarithmic radial coordinate $x \in \mathbb{R}$. -/
def collarRadProfile {c : RhoCollar ρ} (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) (x : ℝ) : ℂ :=
  if hx : x < Real.log c.eps then
    ((Real.exp (-ℓ * x) * radCutVal0 c (Real.exp x) : ℝ) : ℂ) *
      u.1 (collarParam c y ⟨(Real.exp_pos x).le, by
        calc Real.exp x < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hx
          _ = c.eps := Real.exp_log c.eps_pos⟩)
  else 0

/-- Smooth global boundary Mellin transform of $u \in \dot{C}^\infty(X; \mathbb{C})$ at weight
$\ell$ and Mellin frequency $\zeta \in \mathbb{R}$, defined via `closedReconSmooth` of the
chartwise partial Fourier transforms `partialFourierX (bCollarLocSchwartz ...) ζ`. -/
def boundaryMellin (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) (ζ : ℝ) :
    C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
  closedReconSmooth atlas.bdryCov
    (fun i ↦ partialFourierX (bCollarLocSchwartz hρ atlas i ℓ u) ζ)

omit [T2Space X] [CompactSpace X] [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma bCollarLocFun_consCoord_eq {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    {z : TauCeti.CoordinateSpace n}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) (x : ℝ) :
    bCollarLocFun atlas i ℓ u (consCoord x z) =
      ((atlas.bdryCov.cutoff i
          ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z) *
        √(closedChartDensity atlas.bdryCov i z) : ℝ) : ℂ) *
        collarRadProfile (c := c) ℓ u
          ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z) x := by
  by_cases hx : x < Real.log c.eps
  · have hmem : consCoord x z ∈ collarLogOpen c atlas i := by
      refine ⟨?_, ?_⟩
      · simpa [consCoord_zero] using hx
      · simpa [tailCoord_consCoord] using hz
    rw [bCollarLocFun_apply_of_mem atlas i ℓ u hmem, collarRawParam_of_lt atlas i
      (by simpa [consCoord_zero] using hx)]
    simp only [collarRadProfile, hx, ↓reduceDIte, consCoord_zero, tailCoord_consCoord,
      Complex.ofReal_mul]
    ring
  · have hnot : consCoord x z ∉ collarLogOpen c atlas i := fun hm ↦
      hx (by simpa [consCoord_zero] using hm.1)
    rw [bCollarLocFun_apply_of_notMem atlas i ℓ u hnot]
    simp [collarRadProfile, hx]

omit [T2Space X] [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)] in
/-- Pointwise integral formula for `boundaryMellin`. -/
lemma boundaryMellin_apply (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) (ζ : ℝ)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    boundaryMellin hρ atlas ℓ u ζ y =
      ∫ x : ℝ, 𝐞 (-(x * ζ)) • collarRadProfile (c := c) ℓ u y x := by
  change (∑ i : Fin atlas.bdryCov.count,
      closedReconFun atlas.bdryCov i
        (partialFourierX (bCollarLocSchwartz hρ atlas i ℓ u) ζ)) y = _
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin atlas.bdryCov.count,
      closedReconFun atlas.bdryCov i
          (partialFourierX (bCollarLocSchwartz hρ atlas i ℓ u) ζ) y =
        (((atlas.bdryCov.cutoff i y) ^ 2 : ℝ) : ℂ) *
          ∫ x : ℝ, 𝐞 (-(x * ζ)) • collarRadProfile (c := c) ℓ u y x := fun i ↦ by
    change closedReconFunVal atlas.bdryCov i
      (partialFourierX (bCollarLocSchwartz hρ atlas i ℓ u) ζ) y = _
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    by_cases hy : y ∈ ei.source
    · have hyt : ei y ∈ ei.target := ei.map_source hy
      have hli : ei.symm (ei y) = y := ei.left_inv hy
      have hpos : 0 < closedChartDensity atlas.bdryCov i (ei y) :=
        closedChartDensity_pos atlas.bdryCov i hyt
      have hsqne : √(closedChartDensity atlas.bdryCov i (ei y)) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      rw [closedReconFunVal_apply_of_mem atlas.bdryCov i _ hy, partialFourierX_apply]
      have hint_eq : (∫ x : ℝ, 𝐞 (-(x * ζ)) •
            bCollarLocSchwartz hρ atlas i ℓ u (consCoord x (ei y))) =
          ((atlas.bdryCov.cutoff i y * √(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ) *
            ∫ x : ℝ, 𝐞 (-(x * ζ)) • collarRadProfile (c := c) ℓ u y x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change 𝐞 (-(x * ζ)) • bCollarLocFun atlas i ℓ u (consCoord x (ei y)) = _
        rw [bCollarLocFun_consCoord_eq atlas i ℓ u hyt x, hli]
        simp only [Circle.smul_def, smul_eq_mul]
        ring
      rw [hint_eq]
      have hinv : ((√(closedChartDensity atlas.bdryCov i (ei y)) : ℂ)⁻¹) *
          (√(closedChartDensity atlas.bdryCov i (ei y)) : ℂ) = 1 :=
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsqne)
      push_cast
      calc ((atlas.bdryCov.cutoff i y : ℂ) *
              (√(closedChartDensity atlas.bdryCov i (ei y)) : ℂ)⁻¹) *
            ((atlas.bdryCov.cutoff i y : ℂ) * (√(closedChartDensity atlas.bdryCov i (ei y)) : ℂ) *
              ∫ x : ℝ, 𝐞 (-(x * ζ)) • collarRadProfile (c := c) ℓ u y x)
          = (atlas.bdryCov.cutoff i y : ℂ) ^ 2 *
              (((√(closedChartDensity atlas.bdryCov i (ei y)) : ℂ)⁻¹) *
                (√(closedChartDensity atlas.bdryCov i (ei y)) : ℂ)) *
              ∫ x : ℝ, 𝐞 (-(x * ζ)) • collarRadProfile (c := c) ℓ u y x := by ring
        _ = (atlas.bdryCov.cutoff i y : ℂ) ^ 2 *
              ∫ x : ℝ, 𝐞 (-(x * ζ)) • collarRadProfile (c := c) ℓ u y x := by rw [hinv, mul_one]
    · have hzero : atlas.bdryCov.cutoff i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy (atlas.bdryCov.tsupport_cutoff_subset i hm)
      rw [closedReconFunVal_apply_of_notMem atlas.bdryCov i _ hy, hzero]
      simp
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, atlas.bdryCov.sum_cutoff_sq y,
    Complex.ofReal_one, one_mul]

omit [T2Space X] in
/-- Exact chartwise intertwining between `boundaryMellin` and `partialFourierX`. -/
lemma closedLocSchwartz_boundaryMellin (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) (ζ : ℝ) :
    closedLocSchwartz atlas.bdryCov i (boundaryMellin hρ atlas ℓ u ζ) =
      partialFourierX (bCollarLocSchwartz hρ atlas i ℓ u) ζ := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  ext z
  rw [closedLocSchwartz_apply, partialFourierX_apply]
  by_cases hz : z ∈ ei.target
  · rw [closedLocFun_apply_of_mem atlas.bdryCov i _ hz, boundaryMellin_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change _ = 𝐞 (-(x * ζ)) • bCollarLocFun atlas i ℓ u (consCoord x z)
    rw [bCollarLocFun_consCoord_eq atlas i ℓ u hz x]
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  · rw [closedLocFun_apply_of_notMem atlas.bdryCov i _ hz]
    symm
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    change 𝐞 (-(x * ζ)) • bCollarLocFun atlas i ℓ u (consCoord x z) = 0
    have hnot : consCoord x z ∉ collarLogOpen c atlas i := fun hm ↦
      hz (by simpa [tailCoord_consCoord] using hm.2)
    rw [bCollarLocFun_apply_of_notMem atlas i ℓ u hnot, smul_zero]

lemma integrable_paramSobolevNormSq_partialFourierX (r : ℝ)
    (v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    Integrable (fun ζ : ℝ ↦ paramSobolevNormSq r ζ (partialFourierX v ζ)) volume := by
  have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r v 2
  have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have h2 : Integrable (fun ξ : TauCeti.CoordinateSpace (n + 1) ↦
      (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 v ξ‖ ^ 2) volume :=
    h1.congr (.of_forall fun ξ ↦ by
      dsimp only
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (r / 2)) 2, ← Real.rpow_mul (by positivity)]
      congr 2; ring)
  have h3 : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
      (1 + ‖consCoordMeasEquiv n p‖ ^ 2) ^ r * ‖𝓕 v (consCoordMeasEquiv n p)‖ ^ 2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
      (consCoordMeasEquiv n).measurableEmbedding |>.mpr h2
  have h4 : Integrable (fun ζ : ℝ ↦ ∫ η : TauCeti.CoordinateSpace n,
      (1 + ‖consCoordMeasEquiv n (ζ, η)‖ ^ 2) ^ r *
        ‖𝓕 v (consCoordMeasEquiv n (ζ, η))‖ ^ 2) volume := h3.integral_prod_left
  refine h4.congr (.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [paramSobolevNormSq_def]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [consCoordMeasEquiv_apply, norm_consCoord_sq, fourier_partialFourierX, ← add_assoc]

omit [T2Space X] in
/-- Exact Plancherel disintegration of the collar $\mathrm{b}$-Sobolev norm into the integral of
`closedParamNormSq` of `boundaryMellin`. -/
theorem integral_closedParamNormSq_boundaryMellin (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (r ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) :
    ∫ ζ : ℝ, closedParamNormSq atlas.bdryCov r ζ (boundaryMellin hρ atlas ℓ u ζ) =
      ∑ i : Fin atlas.bdryCov.count,
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u)‖ ^ 2 := by
  have hfun : (fun ζ : ℝ ↦ closedParamNormSq atlas.bdryCov r ζ (boundaryMellin hρ atlas ℓ u ζ)) =
      fun ζ : ℝ ↦ ∑ i : Fin atlas.bdryCov.count,
        paramSobolevNormSq r ζ (partialFourierX (bCollarLocSchwartz hρ atlas i ℓ u) ζ) := by
    funext ζ
    change ∑ i : Fin atlas.bdryCov.count,
        paramSobolevNormSq r ζ
          (closedLocSchwartz atlas.bdryCov i (boundaryMellin hρ atlas ℓ u ζ)) = _
    simp only [closedLocSchwartz_boundaryMellin]
  rw [hfun, integral_finsetSum _ (fun i _ ↦
    integrable_paramSobolevNormSq_partialFourierX r (bCollarLocSchwartz hρ atlas i ℓ u))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (norm_toBessel_sq_eq_integral_paramSobolevNormSq r (bCollarLocSchwartz hρ atlas i ℓ u)).symm

end GlobalBoundaryMellin

end Microlocal

end
