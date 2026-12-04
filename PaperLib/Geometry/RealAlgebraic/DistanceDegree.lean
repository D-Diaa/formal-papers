module

public import PaperLib.Geometry.RealAlgebraic.SemialgebraicSard
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Normal-Bundle Incidence Bounds and Euclidean Distance Critical Points

This module develops two general real-algebraic and Riemannian-metric pillars underlying Euclidean
distance optimization and Euclidean distance degree theory:

1. **Normal-bundle incidence dimension bound and generic avoidance of lower-dimensional loci**
   (`Semialgebraic.normalFiber`, `Semialgebraic.normalIncidence`,
   `Semialgebraic.isSemialgebraic_normalIncidence`,
   `Semialgebraic.semialgebraicDim_normalFiber`,
   `Semialgebraic.semialgebraicDim_normalIncidence_lt`,
   `Semialgebraic.exists_open_dense_semialgebraic_avoiding_normalBundle`):
   for a `d`-dimensional semialgebraic real-analytic submanifold `M ⊆ Fin N → ℝ` and any
   semialgebraic subset `B ⊆ M` with `TauCeti.semialgebraicDim B < d`, each affine normal fiber has
   dimension `N - d`, the normal incidence locus over `B` has dimension strictly less than `N`, and
   the complement `Ω := (closure (Prod.snd '' normalIncidence M B))ᶜ` is an open, dense,
   semialgebraic subset of `Fin N → ℝ` whose data points have no normal critical points in `B`.
2. **Euclidean distance critical points, isometric equivariance, and connected-stabilizer
   localization** (`Semialgebraic.IsEDCriticalPoint`, `Semialgebraic.edCriticalPoints`,
   `Semialgebraic.edCriticalCount`, `Semialgebraic.hasFDerivAt_dist_sq`,
   `Semialgebraic.fderiv_dist_sq_apply`,
   `Semialgebraic.isEDCriticalPoint_iff_fderiv_dist_sq_eq_zero`,
   `Semialgebraic.isEDCriticalPoint_linearIsometryEquiv`,
   `Semialgebraic.edCriticalPoints_apply_monoidHom`,
   `Semialgebraic.eq_of_mem_edCriticalPoints_of_isPreconnected`,
   `Semialgebraic.IsRealEDCriticalPoint`):
   abstract Euclidean distance critical loci on any real inner product space `(E, ⟪·,·⟫)`,
   their squared-distance Fréchet-derivative and local-extremum characterizations, invariance under
   linear isometries and orthogonal group actions, fixed-point localization under preconnected
   stabilizer families when the critical set is finite (Bik–Draisma, Lemma 16), coordinate
   specialization on `Fin n → ℝ`, and the exact unit-circle benchmark in `Fin 2 → ℝ` (`2` critical
   points for `y ≠ 0` vs infinitely many at the focal center `y = 0`).

## Main declarations

- `Semialgebraic.normalFiber`, `Semialgebraic.normalIncidence`,
  `Semialgebraic.isSemialgebraic_normalIncidence`,
  `Semialgebraic.isSemialgebraic_image_appendEquiv_normalIncidence`,
  `Semialgebraic.semialgebraicDim_normalFiber`, `Semialgebraic.semialgebraicDim_normalIncidence_lt`,
  `Semialgebraic.exists_open_dense_semialgebraic_avoiding_normalBundle`
- `Semialgebraic.IsEDCriticalPoint`, `Semialgebraic.edCriticalPoints`,
  `Semialgebraic.edCriticalCount`, `Semialgebraic.hasFDerivAt_dist_sq`,
  `Semialgebraic.fderiv_dist_sq_apply`,
  `Semialgebraic.isEDCriticalPoint_iff_fderiv_dist_sq_eq_zero`,
  `Semialgebraic.isEDCriticalPoint_of_isLocalExtrOn_norm_sq`,
  `Semialgebraic.isEDCriticalPoint_of_forall_dist_le`
- `Semialgebraic.isEDCriticalPoint_linearIsometryEquiv`,
  `Semialgebraic.edCriticalPoints_linearIsometryEquiv`,
  `Semialgebraic.edCriticalCount_linearIsometryEquiv`,
  `Semialgebraic.edCriticalPoints_apply_monoidHom`,
  `Semialgebraic.edCriticalCount_apply_monoidHom`,
  `Semialgebraic.eq_of_mem_edCriticalPoints_of_isPreconnected`
- `Semialgebraic.IsRealEDCriticalPoint`, `Semialgebraic.realEDCriticalPoints`,
  `Semialgebraic.realEDCriticalCount`, `Semialgebraic.unitCircleFinTwo`,
  `Semialgebraic.realEDCriticalPoints_unitCircleFinTwo_of_ne_zero`,
  `Semialgebraic.realEDCriticalCount_unitCircleFinTwo_of_ne_zero`,
  `Semialgebraic.infinite_realEDCriticalPoints_unitCircleFinTwo_zero`
-/

public section

open Filter Function Module MvPolynomial Set TauCeti Topology
open scoped RealInnerProductSpace

namespace Semialgebraic

/-! ### Normal-bundle incidence dimension bound and generic avoidance -/

section NormalIncidence

variable {N d : ℕ}

/-- The affine Euclidean normal space to `M ⊆ Fin N → ℝ` at `x`, consisting of all `y : Fin N → ℝ`
such that `y - x` is standard-dot-product orthogonal to `smoothTangentSubspace M x`. -/
def normalFiber (M : Set (Fin N → ℝ)) (x : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {y : Fin N → ℝ | ∀ v ∈ smoothTangentSubspace M x, ∑ i, (y i - x i) * v i = 0}

/-- Definitional expansion of `TauCeti.normalFiber`. -/
theorem normalFiber_def (M : Set (Fin N → ℝ)) (x : Fin N → ℝ) :
    normalFiber M x =
      {y : Fin N → ℝ | ∀ v ∈ smoothTangentSubspace M x, ∑ i, (y i - x i) * v i = 0} := by rfl

@[simp, grind =]
theorem mem_normalFiber_iff {M : Set (Fin N → ℝ)} {x y : Fin N → ℝ} :
    y ∈ normalFiber M x ↔ ∀ v ∈ smoothTangentSubspace M x, ∑ i, (y i - x i) * v i = 0 := by rfl

/-- Every basepoint `x` belongs to `normalFiber M x`. -/
theorem self_mem_normalFiber (M : Set (Fin N → ℝ)) (x : Fin N → ℝ) : x ∈ normalFiber M x := by
  simp

/-- The **normal incidence locus** over a subset `B ⊆ Fin N → ℝ` relative to `M ⊆ Fin N → ℝ`:
pairs `(x, y)` with `x ∈ B` and `y - x` orthogonal to `smoothTangentSubspace M x`. -/
def normalIncidence (M B : Set (Fin N → ℝ)) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {p : (Fin N → ℝ) × (Fin N → ℝ) |
    p.1 ∈ B ∧ ∀ v ∈ smoothTangentSubspace M p.1, ∑ i, (p.2 i - p.1 i) * v i = 0}

/-- Definitional expansion of `TauCeti.normalIncidence`. -/
theorem normalIncidence_def (M B : Set (Fin N → ℝ)) :
    normalIncidence M B =
      {p : (Fin N → ℝ) × (Fin N → ℝ) |
        p.1 ∈ B ∧ ∀ v ∈ smoothTangentSubspace M p.1, ∑ i, (p.2 i - p.1 i) * v i = 0} := by rfl

@[simp, grind =]
theorem mem_normalIncidence_iff {M B : Set (Fin N → ℝ)} {p : (Fin N → ℝ) × (Fin N → ℝ)} :
    p ∈ normalIncidence M B ↔
      p.1 ∈ B ∧ ∀ v ∈ smoothTangentSubspace M p.1, ∑ i, (p.2 i - p.1 i) * v i = 0 := by rfl

/-- Fiberwise reformulation of `normalIncidence M B`. -/
theorem mem_normalIncidence_iff_mem_normalFiber {M B : Set (Fin N → ℝ)}
    {p : (Fin N → ℝ) × (Fin N → ℝ)} :
    p ∈ normalIncidence M B ↔ p.1 ∈ B ∧ p.2 ∈ normalFiber M p.1 := by rfl

/-- **Semialgebraicity of `normalIncidence`** (`Fin N ⊕ Fin N → ℝ` coordinates). -/
theorem isSemialgebraic_normalIncidence {M B : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) :
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℝ ⁻¹' normalIncidence M B) := by
  have hTM := isSemialgebraic_tangentBundle hMa hMs
  let ρ : Fin N ⊕ Fin N → (Fin N ⊕ Fin N) ⊕ Fin N := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let q : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) ℝ :=
    ∑ i : Fin N, (X (.inl (.inr i)) - X (.inl (.inl i))) * X (.inr i)
  have hOrth := ((hTM.preimage_comp ρ).compl.union (isSemialgebraic_eval_eq_zero q))
    |>.setOf_forall_sumElim
  convert (hBs.preimage_comp Sum.inl).inter hOrth using 1
  ext z
  simp only [mem_preimage, mem_normalIncidence_iff, mem_inter_iff, mem_ofPred_eq, mem_union,
    mem_compl_iff, ← imp_iff_not_or, ρ, q, Sum.comp_elim, ← comp_assoc, Sum.elim_comp_inl,
    Sum.elim_comp_inr, map_sum, map_mul, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨hzB, h⟩ ↦ ⟨hzB, fun v ⟨_, hv⟩ ↦ h v hv⟩,
    fun ⟨hzB, h⟩ ↦ ⟨hzB, fun v hv ↦ h v ⟨hBM hzB, hv⟩⟩⟩

/-- **Semialgebraicity of `normalIncidence`** (`Fin (N + N) → ℝ` coordinates via
`Fin.appendEquiv`). -/
theorem isSemialgebraic_image_appendEquiv_normalIncidence {M B : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) :
    IsSemialgebraic (Fin.appendEquiv N N '' normalIncidence M B) := by
  convert (isSemialgebraic_normalIncidence hMa hMs hBM hBs).preimage_comp
    (finSumFinEquiv : Fin N ⊕ Fin N ≃ Fin (N + N)) using 1
  ext z
  have hl : (fun i ↦ z (finSumFinEquiv (.inl i))) = z ∘ Fin.castAdd N := by ext i; simp
  have hr : (fun i ↦ z (finSumFinEquiv (.inr i))) = z ∘ Fin.natAdd N := by ext i; simp
  rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_preimage,
    mem_normalIncidence_iff, mem_normalIncidence_iff]
  change (z ∘ Fin.castAdd N ∈ B ∧ _) ↔
    ((fun i ↦ z (finSumFinEquiv (.inl i))) ∈ B ∧
      ∀ v ∈ smoothTangentSubspace M (fun i ↦ z (finSumFinEquiv (.inl i))),
        ∑ i, (z (finSumFinEquiv (.inr i)) - z (finSumFinEquiv (.inl i))) * v i = 0)
  rw [hl]
  simp [comp_def]

/-- **Dimension of the affine normal fiber.** At every point `x` of a `d`-dimensional real-analytic
submanifold `M ⊆ Fin N → ℝ`, `semialgebraicDim (normalFiber M x) = (N - d : ℕ)`. -/
theorem semialgebraicDim_normalFiber {M : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) {x : Fin N → ℝ} (hx : x ∈ M) :
    semialgebraicDim (normalFiber M x) = (N - d : ℕ) := by
  let eL : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ ℝ).symm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    (smoothTangentSubspace M x).map eL.toLinearEquiv.toLinearMap
  have hW_dim : Module.finrank ℝ W = d :=
    (LinearEquiv.finrank_map_eq eL.toLinearEquiv (smoothTangentSubspace M x)).trans
      (finrank_smoothTangentSubspace hMa hx)
  have hW_orth : Module.finrank ℝ Wᗮ = N - d := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hW_dim, finrank_euclideanSpace_fin] at hsum
    omega
  let K : Submodule ℝ (Fin N → ℝ) := Wᗮ.map eL.symm.toLinearEquiv.toLinearMap
  have hK_dim : Module.finrank ℝ K = N - d :=
    (LinearEquiv.finrank_map_eq eL.symm.toLinearEquiv Wᗮ).trans hW_orth
  have hmem_K (u : Fin N → ℝ) :
      u ∈ K ↔ ∀ v ∈ smoothTangentSubspace M x, ∑ i, u i * v i = 0 := by
    simp only [K, W, Submodule.mem_map, Submodule.mem_orthogonal, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨w, hw, hwe⟩ v hv ↦ ?_, fun hu ↦ ⟨eL u, fun v hv ↦ ?_, eL.symm_apply_apply u⟩⟩
    · have huw : eL u = w := by rw [← hwe]; exact eL.apply_symm_apply w
      have h0 := hw v hv
      rw [← huw] at h0
      simpa [eL, PiLp.inner_apply, mul_comm] using h0
    · simpa [eL, PiLp.inner_apply, mul_comm] using hu v hv
  let b : (Fin (N - d) → ℝ) ≃ₗ[ℝ] K := (Module.finBasisOfFinrankEq ℝ K hK_dim).equivFun.symm
  let ι : (Fin (N - d) → ℝ) →ₗ[ℝ] (Fin N → ℝ) := K.subtype.comp b.toLinearMap
  have hι_inj : Injective ι := K.subtype_injective.comp b.injective
  have hι_emb : IsEmbedding ι :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hι_inj)).isEmbedding
  let Φ : (Fin (N - d) → ℝ) → (Fin N → ℝ) := fun z ↦ x + ι z
  have hΦ_emb : IsEmbedding Φ := (Homeomorph.addLeft x).isEmbedding.comp hι_emb
  have hΦ_img : Φ '' univ = normalFiber M x := by
    ext y
    simp only [Φ, mem_image, mem_univ, true_and, mem_normalFiber_iff]
    constructor
    · rintro ⟨z, rfl⟩
      simpa using (hmem_K (ι z)).1 (b z).2
    · intro hy
      have hyx : y - x ∈ K := (hmem_K (y - x)).2 hy
      exact ⟨b.symm ⟨y - x, hyx⟩, by simp [ι]⟩
  rw [← hΦ_img, semialgebraicDim_image_of_isEmbedding hΦ_emb, semialgebraicDim_univ]

/-- **Normal incidence dimension bound.** If `M ⊆ Fin N → ℝ` is a `d`-dimensional semialgebraic
real-analytic submanifold and `B ⊆ M` is semialgebraic with `semialgebraicDim B < d`, then
`semialgebraicDim (Fin.appendEquiv N N '' normalIncidence M B) < N`. -/
theorem semialgebraicDim_normalIncidence_lt {M B : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) (hBdim : semialgebraicDim B < (d : WithBot ℕ∞)) :
    semialgebraicDim (Fin.appendEquiv N N '' normalIncidence M B) < (N : WithBot ℕ∞) := by
  let I : Set (Fin (N + N) → ℝ) := Fin.appendEquiv N N '' normalIncidence M B
  have hIs : IsSemialgebraic I := isSemialgebraic_image_appendEquiv_normalIncidence hMa hMs hBM hBs
  let π₁ : (Fin (N + N) → ℝ) → (Fin N → ℝ) := fun z ↦ z ∘ Fin.castAdd N
  have hπ₁_on : IsSemialgebraicOn π₁ I := by
    convert isSemialgebraicOn_eval (fun i : Fin N ↦ X (Fin.castAdd N i)) hIs using 1
    funext z i; simp [π₁]
  have hπ₁_sub : π₁ '' I ⊆ B := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change Fin.appendEquiv N N p ∘ Fin.castAdd N ∈ B
    have happ : Fin.appendEquiv N N p ∘ Fin.castAdd N = p.1 :=
      funext fun i ↦ Fin.append_left p.1 p.2 i
    rw [happ]; exact hp.1
  have hfib : ∀ x ∈ π₁ '' I, semialgebraicDim (I ∩ π₁ ⁻¹' {x}) ≤ (N - d : ℕ) := by
    intro x hx
    let ιx : (Fin N → ℝ) → (Fin (N + N) → ℝ) := fun y ↦ Fin.appendEquiv N N (x, y)
    have hιx_cont : Continuous ιx :=
      continuous_pi fun k ↦ by
        cases k using Fin.addCases with
        | left i =>
          have : (fun y : Fin N → ℝ ↦ ιx y (Fin.castAdd N i)) = fun _ ↦ x i :=
            funext fun y ↦ Fin.append_left x y i
          rw [this]; exact continuous_const
        | right j =>
          have : (fun y : Fin N → ℝ ↦ ιx y (Fin.natAdd N j)) = fun y ↦ y j :=
            funext fun y ↦ Fin.append_right x y j
          rw [this]; exact continuous_apply j
    have hιx_emb : IsEmbedding ιx :=
      .of_comp hιx_cont (g := fun z : Fin (N + N) → ℝ ↦ z ∘ Fin.natAdd N) (by fun_prop) <| by
        convert (Homeomorph.refl (Fin N → ℝ)).isEmbedding using 1
        ext y i; exact Fin.append_right x y i
    have hfib_eq : ιx '' normalFiber M x = I ∩ π₁ ⁻¹' {x} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨mem_image_of_mem _ ⟨hπ₁_sub hx, hy⟩, ?_⟩
        change Fin.appendEquiv N N (x, y) ∘ Fin.castAdd N = x
        ext i; exact Fin.append_left x y i
      · rintro ⟨⟨p, hp, rfl⟩, hzx⟩
        have hp1 : p.1 = x := by
          have : Fin.appendEquiv N N p ∘ Fin.castAdd N = x := hzx
          exact (funext fun i ↦ Fin.append_left p.1 p.2 i).symm.trans this
        subst hp1
        exact ⟨p.2, hp.2, rfl⟩
    rw [← hfib_eq, semialgebraicDim_image_of_isEmbedding hιx_emb,
      semialgebraicDim_normalFiber hMa (hBM (hπ₁_sub hx))]
  have hle : semialgebraicDim I ≤ semialgebraicDim B + (N - d : ℕ) :=
    (hπ₁_on.semialgebraicDim_le_image_add hfib).trans
      (add_le_add (semialgebraicDim_mono hπ₁_sub) le_rfl)
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact hle.trans_lt (by simp)
  · obtain ⟨b, _, hb⟩ := exists_natCast_eq_semialgebraicDim hBne
    have hbd : b < d := by exact_mod_cast hb ▸ hBdim
    have hdN : d ≤ N := hMa.le
    rw [hb] at hle
    exact hle.trans_lt (by exact_mod_cast (by omega : b + (N - d) < N))

private lemma snd_normalIncidence_eq_image (M B : Set (Fin N → ℝ)) :
    Prod.snd '' normalIncidence M B =
      (fun z : Fin (N + N) → ℝ ↦ z ∘ Fin.natAdd N) ''
        (Fin.appendEquiv N N '' normalIncidence M B) := by
  ext y; simp only [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Fin.appendEquiv N N p, mem_image_of_mem _ hp, funext fun i ↦ Fin.append_right p.1 p.2 i⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
    exact ⟨p, hp, (funext fun i ↦ Fin.append_right p.1 p.2 i).symm.trans hy⟩

/-- The projected normal-incidence image `Prod.snd '' normalIncidence M B` in `Fin N → ℝ` is
semialgebraic. -/
theorem isSemialgebraic_snd_normalIncidence {M B : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) :
    IsSemialgebraic (Prod.snd '' normalIncidence M B) := by
  rw [snd_normalIncidence_eq_image]
  exact (isSemialgebraic_image_appendEquiv_normalIncidence hMa hMs hBM hBs).image_comp
    (Fin.natAdd N)

/-- Under `semialgebraicDim B < d`, `Prod.snd '' normalIncidence M B` has dimension strictly less
than `N`. -/
theorem semialgebraicDim_snd_normalIncidence_lt {M B : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) (hBdim : semialgebraicDim B < (d : WithBot ℕ∞)) :
    semialgebraicDim (Prod.snd '' normalIncidence M B) < (N : WithBot ℕ∞) := by
  rw [snd_normalIncidence_eq_image]
  exact ((isSemialgebraic_image_appendEquiv_normalIncidence hMa hMs hBM hBs)
    |>.semialgebraicDim_image_comp_le (Fin.natAdd N)).trans_lt
      (semialgebraicDim_normalIncidence_lt hMa hMs hBM hBs hBdim)

/-- **Generic avoidance of normal bundles over lower-dimensional semialgebraic loci.** For a
`d`-dimensional semialgebraic real-analytic submanifold `M ⊆ Fin N → ℝ` and a semialgebraic subset
`B ⊆ M` with `semialgebraicDim B < d`, `Ω := (closure (Prod.snd '' normalIncidence M B))ᶜ` is open,
semialgebraic, and dense in `Fin N → ℝ`, and for every `y ∈ Ω` and `x ∈ M`, if `y - x` is
orthogonal to `smoothTangentSubspace M x`, then `x ∉ B` (`x ∈ M \ B`). -/
theorem exists_open_dense_semialgebraic_avoiding_normalBundle {M B : Set (Fin N → ℝ)}
    (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) (hBdim : semialgebraicDim B < (d : WithBot ℕ∞)) :
    let Ω : Set (Fin N → ℝ) := (closure (Prod.snd '' normalIncidence M B))ᶜ
    IsOpen Ω ∧ IsSemialgebraic Ω ∧ Dense Ω ∧
      ∀ y ∈ Ω, ∀ x ∈ M,
        (∀ v ∈ smoothTangentSubspace M x, ∑ i, (y i - x i) * v i = 0) → x ∉ B := by
  intro Ω
  set S := Prod.snd '' normalIncidence M B
  have hSs : IsSemialgebraic S := isSemialgebraic_snd_normalIncidence hMa hMs hBM hBs
  have hcl_lt : semialgebraicDim (closure S) < (N : WithBot ℕ∞) := by
    rw [hSs.semialgebraicDim_closure]
    exact semialgebraicDim_snd_normalIncidence_lt hMa hMs hBM hBs hBdim
  have hint : interior (closure S) = ∅ := by
    by_contra hne
    exact hcl_lt.ne (hSs.closure.semialgebraicDim_eq_natCast_iff_interior_nonempty.2
      (nonempty_iff_ne_empty.2 hne))
  refine ⟨isClosed_closure.isOpen_compl, hSs.closure.compl,
    interior_eq_empty_iff_dense_compl.1 hint, fun y hyΩ x _ horth hxB ↦ ?_⟩
  exact hyΩ (subset_closure ⟨(x, y), ⟨hxB, horth⟩, rfl⟩)

end NormalIncidence

/-! ### Euclidean distance critical points on real inner product spaces -/

section EDCriticalPoints

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `x : E` is a **Euclidean distance (ED) critical point** on `Sreg ⊆ E` (with tangent space taken
along `S`) relative to data point `y : E` if `x ∈ Sreg` and `x - y` is orthogonal to
`smoothTangentSubspace S x`. -/
def IsEDCriticalPoint (S Sreg : Set E) (y x : E) : Prop :=
  x ∈ Sreg ∧ ∀ v ∈ smoothTangentSubspace S x, ⟪x - y, v⟫ = 0

/-- Definitional expansion of `Semialgebraic.IsEDCriticalPoint`. -/
theorem isEDCriticalPoint_def (S Sreg : Set E) (y x : E) :
    IsEDCriticalPoint S Sreg y x ↔
      x ∈ Sreg ∧ ∀ v ∈ smoothTangentSubspace S x, ⟪x - y, v⟫ = 0 := by rfl

@[simp, grind =]
theorem isEDCriticalPoint_iff {S Sreg : Set E} {y x : E} :
    IsEDCriticalPoint S Sreg y x ↔
      x ∈ Sreg ∧ ∀ v ∈ smoothTangentSubspace S x, ⟪x - y, v⟫ = 0 := by rfl

/-- The set of Euclidean distance critical points on `(S, Sreg)` for data point `y : E`. -/
def edCriticalPoints (S Sreg : Set E) (y : E) : Set E :=
  {x : E | IsEDCriticalPoint S Sreg y x}

/-- Definitional expansion of `Semialgebraic.edCriticalPoints`. -/
theorem edCriticalPoints_def (S Sreg : Set E) (y : E) :
    edCriticalPoints S Sreg y = {x : E | IsEDCriticalPoint S Sreg y x} := by rfl

@[simp, grind =]
theorem mem_edCriticalPoints_iff {S Sreg : Set E} {y x : E} :
    x ∈ edCriticalPoints S Sreg y ↔ IsEDCriticalPoint S Sreg y x := by rfl

/-- Every ED critical point belongs to `Sreg`. -/
theorem edCriticalPoints_subset (S Sreg : Set E) (y : E) :
    edCriticalPoints S Sreg y ⊆ Sreg := fun _ hx ↦ hx.1

/-- Any point `x ∈ Sreg` is an ED critical point for data point `x` itself. -/
theorem self_mem_edCriticalPoints {S Sreg : Set E} {x : E} (hx : x ∈ Sreg) :
    x ∈ edCriticalPoints S Sreg x := by simp [hx]

/-- Cardinality (`Set.ncard`, defaulting to `0` if infinite) of `edCriticalPoints S Sreg y`. -/
noncomputable def edCriticalCount (S Sreg : Set E) (y : E) : ℕ :=
  (edCriticalPoints S Sreg y).ncard

/-- Definitional expansion of `Semialgebraic.edCriticalCount`. -/
theorem edCriticalCount_def (S Sreg : Set E) (y : E) :
    edCriticalCount S Sreg y = (edCriticalPoints S Sreg y).ncard := by rfl

/-- Fréchet derivative of the squared Euclidean distance `z ↦ ‖z - y‖ ^ 2` at `x : E`. -/
theorem hasFDerivAt_dist_sq (y x : E) :
    HasFDerivAt (fun z : E ↦ ‖z - y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - y)) x := by
  refine (((hasFDerivAt_id x).sub_const y).norm_sq).congr_fderiv ?_
  ext v; simp [two_smul]

@[simp]
theorem fderiv_dist_sq_apply (y x v : E) :
    fderiv ℝ (fun z : E ↦ ‖z - y‖ ^ 2) x v = 2 * ⟪x - y, v⟫ := by
  rw [(hasFDerivAt_dist_sq y x).fderiv]; simp [inner_sub_left]

/-- `IsEDCriticalPoint S Sreg y x` holds iff `x ∈ Sreg` and `fderiv ℝ (fun z ↦ ‖z - y‖ ^ 2) x`
vanishes on `smoothTangentSubspace S x`. -/
theorem isEDCriticalPoint_iff_fderiv_dist_sq_eq_zero {S Sreg : Set E} {y x : E} :
    IsEDCriticalPoint S Sreg y x ↔
      x ∈ Sreg ∧ ∀ v ∈ smoothTangentSubspace S x,
        fderiv ℝ (fun z : E ↦ ‖z - y‖ ^ 2) x v = 0 := by
  simp

/-- **First-order optimality for ED critical points.** Any `x ∈ Sreg` that is a local extremum of
`z ↦ ‖z - y‖ ^ 2` on `S` satisfies `IsEDCriticalPoint S Sreg y x`. -/
theorem isEDCriticalPoint_of_isLocalExtrOn_norm_sq {S Sreg : Set E} {y x : E}
    (hx : x ∈ Sreg) (hextr : IsLocalExtrOn (fun z : E ↦ ‖z - y‖ ^ 2) S x) :
    IsEDCriticalPoint S Sreg y x := by
  refine ⟨hx, ?_⟩
  have hcurve : ∀ v ∈ curveTangentSet S x, ⟪x - y, v⟫ = 0 := by
    intro v hv
    obtain ⟨γ, h0, hS, hd⟩ := mem_curveTangentSet_iff.1 hv
    have htend : Tendsto γ (𝓝 0) (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hd.continuousAt.tendsto, hS⟩
    have hloc : IsLocalExtr ((fun z : E ↦ ‖z - y‖ ^ 2) ∘ γ) 0 :=
      (h0.symm ▸ hextr).comp_of_tendsto (h0.symm ▸ htend)
    have hder : HasDerivAt (fun t : ℝ ↦ ‖γ t - y‖ ^ 2) (2 * ⟪x - y, v⟫) 0 := by
      simpa [h0] using (hd.sub_const y).norm_sq
    linarith [hder.deriv.symm.trans hloc.deriv_eq_zero]
  have hle : smoothTangentSubspace S x ≤ LinearMap.ker (innerSL ℝ (x - y)).toLinearMap := by
    rw [smoothTangentSubspace_def]
    exact Submodule.span_le.2 fun v hv ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker]; exact hcurve v hv
  exact fun v hv ↦ LinearMap.mem_ker.1 (hle hv)

/-- Global distance-minimizer specialization of
`Semialgebraic.isEDCriticalPoint_of_isLocalExtrOn_norm_sq`. -/
theorem isEDCriticalPoint_of_forall_dist_le {S Sreg : Set E} {y x : E}
    (hx : x ∈ Sreg) (hmin : ∀ z ∈ S, dist x y ≤ dist z y) :
    IsEDCriticalPoint S Sreg y x := by
  refine isEDCriticalPoint_of_isLocalExtrOn_norm_sq hx (Or.inl (IsMinOn.isLocalMinOn ?_))
  intro z hz
  change ‖x - y‖ ^ 2 ≤ ‖z - y‖ ^ 2
  simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg (hmin z hz) 2

/-- Invariance of `IsEDCriticalPoint` under any linear isometric equivalence `L : E ≃ₗᵢ[ℝ] F`. -/
theorem isEDCriticalPoint_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) {S Sreg : Set E} {y x : E} :
    IsEDCriticalPoint (L '' S) (L '' Sreg) (L y) (L x) ↔ IsEDCriticalPoint S Sreg y x := by
  simp only [isEDCriticalPoint_iff, L.injective.mem_set_image]
  have hcoe : (L.toContinuousLinearEquiv : E → F) = L := rfl
  rw [← hcoe, smoothTangentSubspace_image_continuousLinearEquiv L.toContinuousLinearEquiv S x]
  refine and_congr_right fun _ ↦ ?_
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun v _ ↦ by
    change ⟪L x - L y, L v⟫ = 0 ↔ _
    rw [← map_sub, L.inner_map_map]

/-- Equivariance of `edCriticalPoints` under any linear isometric equivalence `L : E ≃ₗᵢ[ℝ] F`. -/
@[simp, grind =]
theorem edCriticalPoints_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) (S Sreg : Set E) (y : E) :
    edCriticalPoints (L '' S) (L '' Sreg) (L y) = L '' edCriticalPoints S Sreg y := by
  ext w
  refine ⟨fun hw ↦ ⟨L.symm w, ?_, L.apply_symm_apply w⟩, ?_⟩
  · have h := (isEDCriticalPoint_linearIsometryEquiv L (S := S) (Sreg := Sreg)
      (y := y) (x := L.symm w)).1
    rw [L.apply_symm_apply] at h; exact h hw
  · rintro ⟨x, hx, rfl⟩
    exact (isEDCriticalPoint_linearIsometryEquiv L (S := S) (Sreg := Sreg) (y := y) (x := x)).2 hx

/-- Invariance of `edCriticalCount` under any linear isometric equivalence `L : E ≃ₗᵢ[ℝ] F`. -/
@[simp, grind =]
theorem edCriticalCount_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) (S Sreg : Set E) (y : E) :
    edCriticalCount (L '' S) (L '' Sreg) (L y) = edCriticalCount S Sreg y := by
  rw [edCriticalCount_def, edCriticalPoints_linearIsometryEquiv,
    Set.ncard_image_of_injective _ L.injective, ← edCriticalCount_def]

section GroupEquivariance

variable {G : Type*} [Group G] {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {S Sreg : Set E}

private lemma image_eq_of_mapsTo (h : ∀ g : G, MapsTo (ρ g) S S) (g : G) : ρ g '' S = S := by
  refine Subset.antisymm (h g).image_subset fun x hx ↦ ⟨ρ g⁻¹ x, h g⁻¹ hx, ?_⟩
  change ((ρ g * ρ g⁻¹) x) = x
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

/-- Orthogonal group equivariance of `IsEDCriticalPoint` under `ρ : G →* (E ≃ₗᵢ[ℝ] E)`. -/
theorem isEDCriticalPoint_apply_monoidHom (hS : ∀ g, MapsTo (ρ g) S S)
    (hSreg : ∀ g, MapsTo (ρ g) Sreg Sreg) (g : G) (y x : E) :
    IsEDCriticalPoint S Sreg (ρ g y) (ρ g x) ↔ IsEDCriticalPoint S Sreg y x := by
  conv_lhs => rw [← image_eq_of_mapsTo hS g, ← image_eq_of_mapsTo hSreg g]
  exact isEDCriticalPoint_linearIsometryEquiv (ρ g)

/-- **Orthogonal group equivariance of ED critical sets** (`Crit(g · y) = g · Crit(y)`). -/
theorem edCriticalPoints_apply_monoidHom (hS : ∀ g, MapsTo (ρ g) S S)
    (hSreg : ∀ g, MapsTo (ρ g) Sreg Sreg) (g : G) (y : E) :
    edCriticalPoints S Sreg (ρ g y) = ρ g '' edCriticalPoints S Sreg y := by
  conv_lhs => rw [← image_eq_of_mapsTo hS g, ← image_eq_of_mapsTo hSreg g]
  exact edCriticalPoints_linearIsometryEquiv (ρ g) S Sreg y

/-- Orthogonal group invariance of `edCriticalCount`. -/
theorem edCriticalCount_apply_monoidHom (hS : ∀ g, MapsTo (ρ g) S S)
    (hSreg : ∀ g, MapsTo (ρ g) Sreg Sreg) (g : G) (y : E) :
    edCriticalCount S Sreg (ρ g y) = edCriticalCount S Sreg y := by
  rw [edCriticalCount_def, edCriticalPoints_apply_monoidHom hS hSreg,
    Set.ncard_image_of_injective _ (ρ g).injective, ← edCriticalCount_def]

/-- Any orthogonal group element `g` fixing `y` (`ρ g y = y`) preserves
`edCriticalPoints S Sreg y`. -/
theorem mapsTo_edCriticalPoints_of_apply_eq (hS : ∀ g, MapsTo (ρ g) S S)
    (hSreg : ∀ g, MapsTo (ρ g) Sreg Sreg) {g : G} {y : E} (hy : ρ g y = y) :
    MapsTo (ρ g) (edCriticalPoints S Sreg y) (edCriticalPoints S Sreg y) := by
  intro x hx
  rw [mem_edCriticalPoints_iff, ← hy, isEDCriticalPoint_apply_monoidHom hS hSreg]
  exact hx

end GroupEquivariance

/-- **Connected-stabilizer fixed-point localization (Bik–Draisma, Lemma 16).** Suppose a family of
linear isometric equivalences `Φ : T → (E ≃ₗᵢ[ℝ] E)` indexed by a preconnected set `U ⊆ T` fixes
`y`, preserves `S` and `Sreg` (`Φ t '' S = S` and `Φ t '' Sreg = Sreg`), satisfies `Φ t₀ x = x` at
some `t₀ ∈ U`, and varies continuously at `x`. If `edCriticalPoints S Sreg y` is finite, then every
`x ∈ edCriticalPoints S Sreg y` satisfies `Φ t x = x` for all `t ∈ U`. -/
theorem eq_of_mem_edCriticalPoints_of_isPreconnected {T : Type*} [TopologicalSpace T]
    {U : Set T} {t₀ : T} {Φ : T → (E ≃ₗᵢ[ℝ] E)} {S Sreg : Set E} {y x : E}
    (hU : IsPreconnected U) (ht₀ : t₀ ∈ U)
    (hS : ∀ t ∈ U, Φ t '' S = S) (hSreg : ∀ t ∈ U, Φ t '' Sreg = Sreg)
    (hy : ∀ t ∈ U, Φ t y = y) (hfin : (edCriticalPoints S Sreg y).Finite)
    (hx : x ∈ edCriticalPoints S Sreg y) (hx₀ : Φ t₀ x = x)
    (hcont : ContinuousOn (fun t ↦ Φ t x) U) :
    ∀ t ∈ U, Φ t x = x := by
  intro t ht
  let O : Set E := (fun s ↦ Φ s x) '' U
  have hO_sub : O ⊆ edCriticalPoints S Sreg y := by
    rintro _ ⟨s, hsU, rfl⟩
    rw [mem_edCriticalPoints_iff, ← hy s hsU, ← hS s hsU, ← hSreg s hsU,
      isEDCriticalPoint_linearIsometryEquiv]
    exact hx
  have hO_fin : O.Finite := hfin.subset hO_sub
  have hO_prec : IsPreconnected O := hU.image _ hcont
  have hsub : O.Subsingleton := by
    intro a ha b hb
    by_contra hab
    have hcl_a : IsClosed ({a} : Set E) := isClosed_singleton
    have hcl_b : IsClosed (O \ {a}) := (hO_fin.subset sdiff_subset).isClosed
    obtain ⟨z, hzO, hz1, hz2⟩ :=
      hO_prec (O \ {a})ᶜ {a}ᶜ hcl_b.isOpen_compl hcl_a.isOpen_compl
        (fun w _ ↦ by by_cases hwa : w = a <;> simp [hwa])
        ⟨a, ha, fun h ↦ h.2 rfl⟩ ⟨b, hb, Ne.symm hab⟩
    exact hz1 ⟨hzO, hz2⟩
  exact hsub ⟨t, ht, rfl⟩ ⟨t₀, ht₀, hx₀⟩

end EDCriticalPoints

/-! ### Coordinate Euclidean distance critical points on `Fin n → ℝ` -/

section RealEDCriticalPoints

variable {n : ℕ}

/-- Coordinate Euclidean distance critical point on `Fin n → ℝ` via `WithLp.toLp 2` into
`EuclideanSpace ℝ (Fin n)`. -/
def IsRealEDCriticalPoint (S Sreg : Set (Fin n → ℝ)) (y x : Fin n → ℝ) : Prop :=
  IsEDCriticalPoint (WithLp.toLp 2 '' S : Set (EuclideanSpace ℝ (Fin n)))
    (WithLp.toLp 2 '' Sreg) (WithLp.toLp 2 y) (WithLp.toLp 2 x)

/-- Definitional expansion of `Semialgebraic.IsRealEDCriticalPoint`. -/
theorem isRealEDCriticalPoint_def (S Sreg : Set (Fin n → ℝ)) (y x : Fin n → ℝ) :
    IsRealEDCriticalPoint S Sreg y x ↔
      IsEDCriticalPoint (WithLp.toLp 2 '' S : Set (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 '' Sreg) (WithLp.toLp 2 y) (WithLp.toLp 2 x) := by rfl

/-- Explicit coordinate dot-product characterization of `IsRealEDCriticalPoint`. -/
@[simp, grind =]
theorem isRealEDCriticalPoint_iff {S Sreg : Set (Fin n → ℝ)} {y x : Fin n → ℝ} :
    IsRealEDCriticalPoint S Sreg y x ↔
      x ∈ Sreg ∧ ∀ v ∈ smoothTangentSubspace S x, ∑ i, (x i - y i) * v i = 0 := by
  let eL : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm
  have htoLp : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) = eL := rfl
  rw [isRealEDCriticalPoint_def, htoLp, isEDCriticalPoint_iff, eL.injective.mem_set_image,
    smoothTangentSubspace_image_continuousLinearEquiv]
  refine and_congr_right fun _ ↦ ?_
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun v _ ↦ by simp [eL, PiLp.inner_apply, mul_comm]

/-- Set of coordinate Euclidean distance critical points in `Fin n → ℝ`. -/
def realEDCriticalPoints (S Sreg : Set (Fin n → ℝ)) (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | IsRealEDCriticalPoint S Sreg y x}

/-- Definitional expansion of `Semialgebraic.realEDCriticalPoints`. -/
theorem realEDCriticalPoints_def (S Sreg : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    realEDCriticalPoints S Sreg y = {x : Fin n → ℝ | IsRealEDCriticalPoint S Sreg y x} := by rfl

@[simp, grind =]
theorem mem_realEDCriticalPoints_iff {S Sreg : Set (Fin n → ℝ)} {y x : Fin n → ℝ} :
    x ∈ realEDCriticalPoints S Sreg y ↔ IsRealEDCriticalPoint S Sreg y x := by rfl

/-- `WithLp.toLp 2` maps `realEDCriticalPoints S Sreg y` onto `edCriticalPoints` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem image_toLp_realEDCriticalPoints (S Sreg : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' realEDCriticalPoints S Sreg y =
      edCriticalPoints (WithLp.toLp 2 '' S) (WithLp.toLp 2 '' Sreg) (WithLp.toLp 2 y) := by
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hz
    refine ⟨WithLp.ofLp z, ?_, by simp⟩
    rw [mem_realEDCriticalPoints_iff, isRealEDCriticalPoint_def]
    simpa using hz

/-- Cardinality (`Set.ncard`) of `realEDCriticalPoints S Sreg y`. -/
noncomputable def realEDCriticalCount (S Sreg : Set (Fin n → ℝ)) (y : Fin n → ℝ) : ℕ :=
  (realEDCriticalPoints S Sreg y).ncard

/-- Definitional expansion of `Semialgebraic.realEDCriticalCount`. -/
theorem realEDCriticalCount_def (S Sreg : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    realEDCriticalCount S Sreg y = (realEDCriticalPoints S Sreg y).ncard := by rfl

@[simp, grind =]
theorem realEDCriticalCount_eq (S Sreg : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    realEDCriticalCount S Sreg y =
      edCriticalCount (WithLp.toLp 2 '' S : Set (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 '' Sreg) (WithLp.toLp 2 y) := by
  rw [edCriticalCount_def, ← image_toLp_realEDCriticalPoints,
    Set.ncard_image_of_injective _ (WithLp.toLp_injective 2), ← realEDCriticalCount_def]

/-- **Generic avoidance of lower-dimensional loci by ED critical points.** If `M ⊆ Fin n → ℝ` is a
`d`-dimensional semialgebraic real-analytic submanifold and `B ⊆ M` is semialgebraic with
`semialgebraicDim B < d`, there exists an open, semialgebraic, dense subset `Ω ⊆ Fin n → ℝ` such
that for every `y ∈ Ω`, `realEDCriticalPoints M M y ⊆ M \ B`. -/
theorem exists_open_dense_semialgebraic_realEDCriticalPoints_disjoint {d : ℕ}
    {M B : Set (Fin n → ℝ)} (hMa : IsAnalyticSubmanifold d M) (hMs : IsSemialgebraic M)
    (hBM : B ⊆ M) (hBs : IsSemialgebraic B) (hBdim : semialgebraicDim B < (d : WithBot ℕ∞)) :
    ∃ Ω : Set (Fin n → ℝ), IsOpen Ω ∧ IsSemialgebraic Ω ∧ Dense Ω ∧
      ∀ y ∈ Ω, realEDCriticalPoints M M y ⊆ M \ B := by
  obtain ⟨hOpen, hSemi, hDense, havoid⟩ :=
    exists_open_dense_semialgebraic_avoiding_normalBundle hMa hMs hBM hBs hBdim
  refine ⟨_, hOpen, hSemi, hDense, fun y hy x hx ↦ ?_⟩
  rw [mem_realEDCriticalPoints_iff, isRealEDCriticalPoint_iff] at hx
  refine ⟨hx.1, havoid y hy x hx.1 fun v hv ↦ ?_⟩
  have hneg : ∑ i, (y i - x i) * v i = -∑ i, (x i - y i) * v i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg, hx.2 v hv, neg_zero]

end RealEDCriticalPoints

/-! ### Unit circle `S¹ ⊆ Fin 2 → ℝ`: non-vacuity and focal-center sharpness witnesses -/

section UnitCircleWitness

/-- The unit circle `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}` in the Euclidean plane. -/
def unitCircleFinTwo : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- Definitional expansion of `Semialgebraic.unitCircleFinTwo`. -/
theorem unitCircleFinTwo_def :
    unitCircleFinTwo = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} := by rfl

@[simp, grind =]
theorem mem_unitCircleFinTwo_iff {x : Fin 2 → ℝ} :
    x ∈ unitCircleFinTwo ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by rfl

/-- `unitCircleFinTwo` is semialgebraic in `Fin 2 → ℝ`. -/
theorem isSemialgebraic_unitCircleFinTwo : IsSemialgebraic unitCircleFinTwo := by
  convert isSemialgebraic_eval_eq (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 1 using 1
  ext x; simp

private lemma hasFDerivAt_sqSum_finTwo (x : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ z 0 ^ 2 + z 1 ^ 2)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  refine hasFDerivAt_pi.2 fun _ ↦ ?_
  have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)
  have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x)
  convert (p0.mul p0).add (p1.mul p1) using 1
  · ext z; simp [sq]
  · ext v; simp; ring

private lemma surjective_fderiv_sqSum_finTwo :
    ∀ x ∈ (univ : Set (Fin 2 → ℝ)), (fun z : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ z 0 ^ 2 + z 1 ^ 2) x =
      (fun _ ↦ 1) →
      Surjective (fderiv ℝ (fun z : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ z 0 ^ 2 + z 1 ^ 2) x) := by
  intro x _ hFx c
  have hx1 : x 0 ^ 2 + x 1 ^ 2 = 1 := congrFun hFx 0
  rw [(hasFDerivAt_sqSum_finTwo x).fderiv]
  refine ⟨((c 0) / 2) • x, ?_⟩
  ext i; fin_cases i
  simp only [Fin.zero_eta, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination c 0 * hx1

/-- `unitCircleFinTwo` is a `1`-dimensional real-analytic submanifold of `Fin 2 → ℝ`. -/
theorem isAnalyticSubmanifold_unitCircleFinTwo : IsAnalyticSubmanifold 1 unitCircleFinTwo := by
  let F : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 ^ 2 + z 1 ^ 2
  have hF_an : AnalyticOnNhd ℝ F univ := fun x _ ↦ analyticAt_pi_iff.2 fun _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt x).pow 2).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt x).pow 2)
  have hset : unitCircleFinTwo = {x ∈ univ | F x = fun _ ↦ 1} := by ext x; simp [F, funext_iff]
  rw [hset]
  exact isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv (by decide) isOpen_univ hF_an
    ⟨![1, 0], trivial, by ext; simp [F]⟩ surjective_fderiv_sqSum_finTwo

/-- At every `x ∈ unitCircleFinTwo`, `v ∈ smoothTangentSubspace unitCircleFinTwo x` holds if and
only if `x 0 * v 0 + x 1 * v 1 = 0`. -/
theorem mem_smoothTangentSubspace_unitCircleFinTwo_iff {x v : Fin 2 → ℝ}
    (hx : x ∈ unitCircleFinTwo) :
    v ∈ smoothTangentSubspace unitCircleFinTwo x ↔ x 0 * v 0 + x 1 * v 1 = 0 := by
  let F : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 ^ 2 + z 1 ^ 2
  have hF_an : AnalyticOnNhd ℝ F univ := fun z _ ↦ analyticAt_pi_iff.2 fun _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt z).pow 2).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt z).pow 2)
  have hset : unitCircleFinTwo = {z ∈ univ | F z = fun _ ↦ 1} := by ext z; simp [F, funext_iff]
  rw [smoothTangentSubspace_eq_submanifoldTangentSpace isAnalyticSubmanifold_unitCircleFinTwo x,
    hset, submanifoldTangentSpace_setOf_eq_of_surjective_fderiv (by decide) isOpen_univ hF_an
      surjective_fderiv_sqSum_finTwo trivial (by ext; exact hx),
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hasFDerivAt_sqSum_finTwo x).fderiv]
  simp only [funext_iff, Fin.forall_fin_one, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.zero_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mem_realEDCriticalPoints_unitCircleFinTwo_iff {y x : Fin 2 → ℝ} :
    x ∈ realEDCriticalPoints unitCircleFinTwo unitCircleFinTwo y ↔
      x 0 ^ 2 + x 1 ^ 2 = 1 ∧ y 0 * x 1 = y 1 * x 0 := by
  rw [mem_realEDCriticalPoints_iff, isRealEDCriticalPoint_iff, mem_unitCircleFinTwo_iff]
  refine and_congr_right fun hx ↦ ?_
  have hx_mem : x ∈ unitCircleFinTwo := hx
  constructor
  · intro h
    have hv : ![-x 1, x 0] ∈ smoothTangentSubspace unitCircleFinTwo x := by
      rw [mem_smoothTangentSubspace_unitCircleFinTwo_iff hx_mem]; simp; ring
    have h0 := h ![-x 1, x 0] hv
    rw [Fin.sum_univ_two] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  · intro hcol v hv
    have hxv : x 0 * v 0 + x 1 * v 1 = 0 :=
      (mem_smoothTangentSubspace_unitCircleFinTwo_iff hx_mem).1 hv
    rw [Fin.sum_univ_two]
    have h0 : x 0 * ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) = 0 := by
      linear_combination (x 0 - y 0) * hxv + v 1 * hcol
    have h1 : x 1 * ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) = 0 := by
      linear_combination (x 1 - y 1) * hxv - v 0 * hcol
    linear_combination x 0 * h0 + x 1 * h1 - ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) * hx

/-- **Exact ED critical points on the unit circle (`y ≠ 0`).** For every nonzero `y : Fin 2 → ℝ`,
`realEDCriticalPoints unitCircleFinTwo unitCircleFinTwo y` consists of the two antipodal radial
points `± ‖WithLp.toLp 2 y‖⁻¹ • y`. -/
theorem realEDCriticalPoints_unitCircleFinTwo_of_ne_zero {y : Fin 2 → ℝ} (hy : y ≠ 0) :
    realEDCriticalPoints unitCircleFinTwo unitCircleFinTwo y =
      {‖WithLp.toLp 2 y‖⁻¹ • y, -(‖WithLp.toLp 2 y‖⁻¹ • y)} := by
  set r := ‖WithLp.toLp 2 y‖
  have hr_pos : 0 < r := norm_pos_iff.2 ((WithLp.toLp_eq_zero 2).not.2 hy)
  have hr_sq : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (WithLp.toLp 2 y)
    rw [Fin.sum_univ_two] at h
    simpa [r] using h
  set u : Fin 2 → ℝ := r⁻¹ • y
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [u, Pi.smul_apply, smul_eq_mul]
    have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    calc (r⁻¹ * y 0) ^ 2 + (r⁻¹ * y 1) ^ 2 = (y 0 ^ 2 + y 1 ^ 2) / r ^ 2 := by ring
      _ = 1 := by rw [← hr_sq, div_self hne]
  ext x
  rw [mem_realEDCriticalPoints_unitCircleFinTwo_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx_sq, hcol⟩
    have hu_col : u 0 * x 1 - u 1 * x 0 = 0 := by
      simp only [u, Pi.smul_apply, smul_eq_mul]
      linear_combination r⁻¹ * hcol
    set c := u 0 * x 0 + u 1 * x 1
    have hc_sq : c ^ 2 = 1 := by
      calc c ^ 2 = (u 0 * x 0 + u 1 * x 1) ^ 2 + (u 0 * x 1 - u 1 * x 0) ^ 2 := by
            rw [hu_col]; ring
        _ = (u 0 ^ 2 + u 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = 1 := by rw [hu_sq, hx_sq, mul_one]
    have hx_eq : x = c • u := by
      ext i; fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
        linear_combination -x 0 * hu_sq - u 1 * hu_col
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        linear_combination -x 1 * hu_sq + u 0 * hu_col
    rcases sq_eq_one_iff.1 hc_sq with hc1 | hc1
    · left; rw [hx_eq, hc1, one_smul]
    · right; rw [hx_eq, hc1, neg_one_smul]
  · rintro (rfl | rfl)
    · refine ⟨hu_sq, ?_⟩
      simp only [u, Pi.smul_apply, smul_eq_mul]; ring
    · refine ⟨by simp only [Pi.neg_apply]; linear_combination hu_sq, ?_⟩
      simp only [u, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **ED degree `2` of the unit circle.** For every nonzero `y : Fin 2 → ℝ`,
`realEDCriticalCount unitCircleFinTwo unitCircleFinTwo y = 2`. -/
theorem realEDCriticalCount_unitCircleFinTwo_of_ne_zero {y : Fin 2 → ℝ} (hy : y ≠ 0) :
    realEDCriticalCount unitCircleFinTwo unitCircleFinTwo y = 2 := by
  rw [realEDCriticalCount_def, realEDCriticalPoints_unitCircleFinTwo_of_ne_zero hy]
  set u : Fin 2 → ℝ := ‖WithLp.toLp 2 y‖⁻¹ • y
  have hr_ne : ‖WithLp.toLp 2 y‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.2 ((WithLp.toLp_eq_zero 2).not.2 hy))
  have hne : u ≠ -u := fun h ↦ by
    have hu0 : u = 0 := by
      ext i; have := congrFun h i
      simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith
    exact hy ((smul_eq_zero.1 hu0).resolve_left hr_ne)
  exact Set.ncard_pair hne

/-- **Focal-center sharpness witness (`y = 0`).** At `y = 0`, every point of `unitCircleFinTwo` is
an ED critical point (`realEDCriticalPoints unitCircleFinTwo unitCircleFinTwo 0 =
unitCircleFinTwo`). -/
theorem realEDCriticalPoints_unitCircleFinTwo_zero :
    realEDCriticalPoints unitCircleFinTwo unitCircleFinTwo 0 = unitCircleFinTwo := by
  ext x
  rw [mem_realEDCriticalPoints_unitCircleFinTwo_iff, mem_unitCircleFinTwo_iff]
  simp

/-- **Focal-center sharpness witness (`y = 0`).** At `y = 0`, the ED critical set on
`unitCircleFinTwo` is infinite (demonstrating why generic-data avoidance of focal loci is
essential for finiteness of ED critical sets). -/
theorem infinite_realEDCriticalPoints_unitCircleFinTwo_zero :
    (realEDCriticalPoints unitCircleFinTwo unitCircleFinTwo 0).Infinite := by
  rw [realEDCriticalPoints_unitCircleFinTwo_zero,
    isSemialgebraic_unitCircleFinTwo.infinite_iff_one_le_semialgebraicDim,
    semialgebraicDim_eq_of_isAnalyticSubmanifold isAnalyticSubmanifold_unitCircleFinTwo]
  exact le_rfl

end UnitCircleWitness

end Semialgebraic
