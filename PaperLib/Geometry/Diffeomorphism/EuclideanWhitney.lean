module

public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Euclidean Whitney Smooth Embedding and Approximation Theorems

This module develops Euclidean zero-padding and prefix-projection continuous linear maps, Whitney's
smooth embedding approximation theorem on compact subsets of Euclidean space
(`EuclideanSpace.exists_smoothEmbedding_approx_compact` and its coordinatewise sup-norm and
prefix-projection corollaries), and concrete positive and negative dimension witnesses.

## Main declarations

- `EuclideanSpace.nonempty_unitCube`: nonemptiness of `EuclideanSpace.unitCube n`
  (reusing `EuclideanSpace.unitCube` from
  `PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic`).
- `EuclideanSpace.padZeros`: the canonical isometric linear embedding
  `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` for `n ≤ m`, with
  `EuclideanSpace.padZeros_def`, `EuclideanSpace.padZeros_apply_castLE`,
  `EuclideanSpace.padZeros_apply_of_le`, `EuclideanSpace.isometry_padZeros`,
  `EuclideanSpace.isSmoothEmbedding_padZeros`, and `EuclideanSpace.padZerosSmoothEmbedding`.
- `EuclideanSpace.projPrefix`: the orthogonal prefix projection
  `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)` for `m ≤ d`, with
  `EuclideanSpace.projPrefix_def`, `EuclideanSpace.projPrefix_apply`,
  `EuclideanSpace.projPrefix_padZeros`, and `EuclideanSpace.norm_projPrefix_le`.
- `EuclideanSpace.exists_smoothEmbedding_approx_compact`: every continuous map on a compact subset
  `K ⊆ EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin m)` with `2 * n < m` is uniformly
  approximated on `K` by a global $C^\infty$ smooth embedding.
- `EuclideanSpace.exists_smoothEmbedding_approx_compact_sup`: coordinatewise $\ell^\infty$
  approximation on `K` for `2 * n < m`.
- `EuclideanSpace.exists_smoothEmbedding_projPrefix_approx_compact`: for arbitrary `n m : ℕ`,
  every continuous map on a compact subset `K ⊆ EuclideanSpace ℝ (Fin n)` into
  `EuclideanSpace ℝ (Fin m)` is approximated on `K` by `projPrefix d m _` composed with a global
  $C^\infty$ smooth embedding into `EuclideanSpace ℝ (Fin d)` where `d = max (2 * n + 1) m`.
- `EuclideanSpace.whitney_real_to_finThree_witness` and
  `EuclideanSpace.not_embedding_closedBall_finTwo_to_real`: concrete $1 \to 3$ smooth approximation
  witness and $2 \to 1$ topological embedding obstruction.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace EuclideanSpace

/-! ### 1. Unit Cube Nonemptiness, Zero-Padding, and Prefix Projection -/

/-- The unit cube in `EuclideanSpace ℝ (Fin n)` is nonempty. -/
theorem nonempty_unitCube (n : ℕ) : (unitCube n).Nonempty :=
  ⟨0, zero_mem_unitCube n⟩

/-- The orthogonal prefix projection from `EuclideanSpace ℝ (Fin d)` to `EuclideanSpace ℝ (Fin m)`
for `m ≤ d`. -/
def projPrefix (d m : ℕ) (hmd : m ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castLE hmd i)
  map_add' x y := by
    ext i
    rfl
  map_smul' c x := by
    ext i
    rfl
  cont := (PiLp.uniformContinuous_toLp 2 _).continuous.comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castLE hmd i))

/-- Definitional unfolding of `EuclideanSpace.projPrefix`. -/
theorem projPrefix_def (d m : ℕ) (hmd : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    projPrefix d m hmd x = WithLp.toLp 2 (fun i : Fin m ↦ x (Fin.castLE hmd i)) :=
  rfl

/-- Coordinate evaluation of `EuclideanSpace.projPrefix`. -/
@[simp]
theorem projPrefix_apply (d m : ℕ) (hmd : m ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    projPrefix d m hmd x i = x (Fin.castLE hmd i) :=
  rfl

/-- Prefix projection does not increase Euclidean norm. -/
theorem norm_projPrefix_le (d m : ℕ) (hmd : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projPrefix d m hmd x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [projPrefix_apply]
  have hsub : Finset.image (Fin.castLE hmd) Finset.univ ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ sq_nonneg (x j)
  rwa [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hmd hab)] at hle

/-- Canonical isometric zero-padding continuous linear map from `EuclideanSpace ℝ (Fin n)` to
`EuclideanSpace ℝ (Fin m)` for `n ≤ m`. -/
def padZeros (n m : ℕ) (_hnm : n ≤ m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 fun j : Fin m ↦
    if hj : (j : ℕ) < n then x ⟨j, hj⟩ else 0
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  cont := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun j ↦ ?_)
    split_ifs
    · exact PiLp.continuous_apply 2 _ _
    · exact continuous_const

/-- Definitional unfolding of `EuclideanSpace.padZeros`. -/
theorem padZeros_def (n m : ℕ) (hnm : n ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    padZeros n m hnm x =
      WithLp.toLp 2 (fun j : Fin m ↦ if hj : (j : ℕ) < n then x ⟨j, hj⟩ else 0) :=
  rfl

/-- Evaluation of `EuclideanSpace.padZeros` on embedded coordinates `Fin.castLE hnm i`. -/
@[simp]
theorem padZeros_apply_castLE (n m : ℕ) (hnm : n ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    padZeros n m hnm x (Fin.castLE hnm i) = x i := by
  simp [padZeros_def, i.isLt]

/-- Evaluation of `EuclideanSpace.padZeros` on trailing coordinates `n ≤ j`. -/
@[simp]
theorem padZeros_apply_of_le (n m : ℕ) (hnm : n ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) {j : Fin m} (hj : n ≤ j) :
    padZeros n m hnm x j = 0 := by
  simp [padZeros_def, not_lt_of_ge hj]

/-- Zero-padding from `n` to `n` is the identity. -/
@[simp]
theorem padZeros_self (n : ℕ) (hnn : n ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    padZeros n n hnn x = x := by
  ext i
  simp [padZeros_def]

/-- Composing zero-padding with a prefix projection yields the intermediate zero-padding. -/
@[simp]
theorem projPrefix_padZeros (n m d : ℕ) (hnm : n ≤ m) (hmd : m ≤ d)
    (x : EuclideanSpace ℝ (Fin n)) :
    projPrefix d m hmd (padZeros n d (hnm.trans hmd) x) = padZeros n m hnm x := by
  ext i
  by_cases hi : (i : ℕ) < n
  · have h1 : padZeros n d (hnm.trans hmd) x (Fin.castLE hmd i) = x ⟨i, hi⟩ := by
      change padZeros n d (hnm.trans hmd) x (Fin.castLE (hnm.trans hmd) ⟨i, hi⟩) = x ⟨i, hi⟩
      rw [padZeros_apply_castLE]
    have h2 : padZeros n m hnm x i = x ⟨i, hi⟩ := by
      change padZeros n m hnm x (Fin.castLE hnm ⟨i, hi⟩) = x ⟨i, hi⟩
      rw [padZeros_apply_castLE]
    rw [projPrefix_apply, h1, h2]
  · have hle : n ≤ (i : ℕ) := not_lt.1 hi
    rw [projPrefix_apply, padZeros_apply_of_le n d (hnm.trans hmd) x hle,
      padZeros_apply_of_le n m hnm x hle]

/-- Zero-padding preserves Euclidean norms. -/
theorem norm_padZeros (n m : ℕ) (hnm : n ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    ‖padZeros n m hnm x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hsplit : ∑ j : Fin m, (padZeros n m hnm x j) ^ 2 =
      ∑ j ∈ Finset.image (Fin.castLE hnm) Finset.univ, (padZeros n m hnm x j) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hge : n ≤ (j : ℕ) := by
      by_contra! hlt
      exact hj (Finset.mem_image.2 ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [padZeros_apply_of_le n m hnm x hge, sq, mul_zero]
  rw [hsplit, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hnm hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [padZeros_apply_castLE]

/-- Zero-padding is an isometry. -/
theorem isometry_padZeros (n m : ℕ) (hnm : n ≤ m) : Isometry (padZeros n m hnm) :=
  AddMonoidHomClass.isometry_of_norm (padZeros n m hnm) (norm_padZeros n m hnm)

/-- Zero-padding is a $C^\infty$ smooth embedding. -/
theorem isSmoothEmbedding_padZeros (n m : ℕ) (hnm : n ≤ m) :
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (padZeros n m hnm) := by
  have hleft : (padZeros n m hnm).HasLeftInverse :=
    ⟨projPrefix m n hnm, fun x ↦ by
      have h := projPrefix_padZeros n n m le_rfl hnm x
      simp only [padZeros_self] at h
      exact h⟩
  exact ⟨hleft.isImmersion, (isometry_padZeros n m hnm).isEmbedding⟩

/-- Bundled $C^\infty$ smooth embedding given by zero-padding `EuclideanSpace ℝ (Fin n)` into
`EuclideanSpace ℝ (Fin m)` for `n ≤ m`. -/
def padZerosSmoothEmbedding (n m : ℕ) (hnm : n ≤ m) :
    TauCeti.SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (padZeros n m hnm)
    (isSmoothEmbedding_padZeros n m hnm)

/-- Pointwise evaluation of `EuclideanSpace.padZerosSmoothEmbedding`. -/
@[simp]
theorem padZerosSmoothEmbedding_apply (n m : ℕ) (hnm : n ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    padZerosSmoothEmbedding n m hnm x = padZeros n m hnm x :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

/-- Underlying function of `EuclideanSpace.padZerosSmoothEmbedding`. -/
@[simp]
theorem coe_padZerosSmoothEmbedding (n m : ℕ) (hnm : n ≤ m) :
    ⇑(padZerosSmoothEmbedding n m hnm) = padZeros n m hnm :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

section
open TauCeti

/-! ### 2. Compactly Supported Smooth Approximation and Generic Projections -/

/-- Approximate a continuous map on a compact subset `K ⊆ EuclideanSpace ℝ (Fin n)` by a globally
bounded, compactly supported $C^\infty$ map into `EuclideanSpace ℝ (Fin m)`. -/
private lemma exists_contDiff_compactSupport_approx (n m : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f K)
    {η : ℝ} (hη : 0 < η) :
    ∃ (g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (M₀ : ℝ),
      ContDiff ℝ ∞ g₀ ∧ 0 ≤ M₀ ∧ (∀ x, ‖g₀ x‖ ≤ M₀) ∧ ∀ x ∈ K, ‖g₀ x - f x‖ < η := by
  have hf_sub : Continuous (K.domRestrict f) := continuousOn_iff_continuous_domRestrict.1 hf
  choose F_coord hF_coord using fun j : Fin m ↦
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed
      (⟨fun x : K ↦ f x j, (PiLp.continuous_apply 2 _ j).comp hf_sub⟩ : C(K, ℝ))
      (fun _ ↦ Set.mem_univ _) Set.univ_nonempty hK.isClosed
  let F : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin m)) :=
    ⟨fun x ↦ WithLp.toLp 2 (fun j ↦ F_coord j x),
      (PiLp.uniformContinuous_toLp 2 _).continuous.comp
        (continuous_pi fun j ↦ (F_coord j).continuous)⟩
  have hFK : ∀ x ∈ K, F x = f x := fun x hx ↦ by
    ext j
    exact DFunLike.congr_fun (hF_coord j).2 ⟨x, hx⟩
  let W : Set C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin m)) :=
    {g | Set.MapsTo (fun x ↦ g x - F x) K (Metric.ball 0 η)}
  have hW_open : IsOpen W := by
    have hsub : Continuous (fun g : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin m)) ↦
        g - F) := continuous_id.sub continuous_const
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball).preimage hsub
  have hFW : F ∈ W := fun x _ ↦ by simp [hη]
  obtain ⟨g₁, hg₁_smooth, hg₁_mem⟩ :=
    (ContinuousMap.dense_setOfPred_contDiff
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin m))).exists_mem_open
      hW_open ⟨F, hFW⟩
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_ball 0
  have hKR₀ : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R₁ 1) :=
    hR₁.trans ((Metric.ball_subset_ball (le_max_left R₁ 1)).trans Metric.ball_subset_closedBall)
  obtain ⟨ψ, hψ_smooth, -, hψ_one, hψ_supp, -⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R₁ 1)).exists_contDiff_cutoff
      Metric.isOpen_ball (Metric.closedBall_subset_ball (lt_add_one (max R₁ 1)))
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x ↦ ψ x • g₁ x
  have hg₀_smooth : ContDiff ℝ ∞ g₀ := hψ_smooth.smul hg₁_smooth
  have hg₀_supp : HasCompactSupport g₀ := hψ_supp.smul_right
  obtain ⟨M₀, hM₀⟩ := hg₀_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport
    hg₀_supp.norm
  refine ⟨g₀, max M₀ 0, hg₀_smooth, le_max_right M₀ 0,
    fun x ↦ (hM₀ (mem_range_self x)).trans (le_max_left M₀ 0), fun x hx ↦ ?_⟩
  have hψx : ψ x = 1 := interior_subset (hψ_one (hKR₀ hx))
  rw [show g₀ x - f x = g₁ x - F x by simp [g₀, hψx, hFK x hx]]
  simpa [Metric.mem_ball, dist_zero_right] using hg₁_mem hx

/-- Canonical splitting of `EuclideanSpace ℝ (Fin (k + 1))` into its leading `k` coordinates and
its final coordinate. -/
private def splitLastEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ where
  toFun z := (WithLp.toLp 2 fun i : Fin k ↦ z i.castSucc, z (Fin.last k))
  invFun p := WithLp.toLp 2 (Fin.snoc p.1 p.2)
  left_inv z := by
    ext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv p := by
    ext i
    · simp
    · simp
  map_add' x y := by
    ext i
    · rfl
    · rfl
  map_smul' c x := by
    ext i
    · rfl
    · rfl
  continuous_toFun :=
    ((PiLp.uniformContinuous_toLp 2 _).continuous.comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)).prodMk
      (PiLp.continuous_apply 2 _ (Fin.last k))
  continuous_invFun := by
    let invLin : (EuclideanSpace ℝ (Fin k) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      { toFun := fun p ↦ WithLp.toLp 2 (Fin.snoc p.1 p.2)
        map_add' := fun p q ↦ by
          ext j
          induction j using Fin.lastCases with
          | last => simp
          | cast i => simp
        map_smul' := fun c p ↦ by
          ext j
          induction j using Fin.lastCases with
          | last => simp
          | cast i => simp }
    exact invLin.continuous_of_finiteDimensional

/-- Linear projection `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)` along the line spanned by `(w.1, w.2, 1)`. -/
private def projStep (m k : ℕ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) where
  toFun p :=
    let s := splitLastEquiv k p.2
    (p.1 - s.2 • w.1, s.1 - s.2 • w.2)
  map_add' p q := by
    ext i <;> simp [map_add, sub_add_sub_comm, add_smul]
  map_smul' c p := by
    ext i
    · simp [map_smul, smul_sub]
      ring
    · simp [map_smul, smul_sub]
      ring
  cont := by fun_prop

private lemma projStep_apply_zero_snd {m k : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin m)) :
    projStep m k w (y, 0) = (y, 0) := by
  ext i <;> simp [projStep, splitLastEquiv]

private lemma norm_fst_projStep_sub_le {m k : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (k + 1))) :
    ‖(projStep m k w p).1 - p.1‖ ≤ ‖p.2‖ * ‖w‖ := by
  have hsub : (projStep m k w p).1 - p.1 = -(p.2 (Fin.last k)) • w.1 := by
    simp [projStep, splitLastEquiv, sub_eq_add_neg]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul (PiLp.norm_apply_le p.2 (Fin.last k)) (norm_fst_le w)
    (norm_nonneg _) (norm_nonneg _)

private lemma projStep_eq_zero_iff {m k : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (k + 1))) :
    projStep m k w p = 0 ↔
      p = 0 ∨ ∃ _ : p.2 (Fin.last k) ≠ 0,
        w = ((p.2 (Fin.last k))⁻¹ • p.1,
          (p.2 (Fin.last k))⁻¹ • (splitLastEquiv k p.2).1) := by
  constructor
  · intro hp
    have h1 : p.1 - p.2 (Fin.last k) • w.1 = 0 := congrArg Prod.fst hp
    have h2 : (splitLastEquiv k p.2).1 - p.2 (Fin.last k) • w.2 = 0 := congrArg Prod.snd hp
    by_cases hlast : p.2 (Fin.last k) = 0
    · left
      have hp1 : p.1 = 0 := by simpa [hlast] using h1
      have hs1 : (splitLastEquiv k p.2).1 = 0 := by simpa [hlast] using h2
      have hs : splitLastEquiv k p.2 = 0 := Prod.ext hs1 hlast
      exact Prod.ext hp1 ((splitLastEquiv k).injective (hs.trans (map_zero _).symm))
    · right
      refine ⟨hlast, Prod.ext ?_ ?_⟩
      · rw [eq_inv_smul_iff₀ hlast]
        exact (sub_eq_zero.1 h1).symm
      · rw [eq_inv_smul_iff₀ hlast]
        exact (sub_eq_zero.1 h2).symm
  · rintro (rfl | ⟨hlast, rfl⟩)
    · exact map_zero _
    · ext i
      · simp [projStep, splitLastEquiv, smul_smul, mul_inv_cancel₀ hlast]
      · simp [projStep, splitLastEquiv, smul_smul, mul_inv_cancel₀ hlast]

/-- The image of an open subset of a smaller-dimensional Euclidean space under a smooth map is a
null set in the larger-dimensional Euclidean space. -/
private lemma isNullSet_image_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {φ : E → F} (hφ : ContDiffOn ℝ ∞ φ U) :
    TauCeti.IsNullSet 𝓘(ℝ, F) (φ '' U) := by
  let V : TopologicalSpace.Opens E := ⟨U, hU⟩
  have himg : φ '' U = Set.range (φ ∘ (Subtype.val : V → E)) := by
    ext y
    simp [V]
  rw [himg]
  refine MDifferentiable.isNullSet_range_of_finrank_lt_finrank
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) (fun x ↦ ?_) hdim
  rw [TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff,
    mdifferentiableAt_iff_differentiableAt]
  exact (hφ.contDiffAt (hU.mem_nhds x.2)).differentiableAt (by simp)

/-- Inductive stage for the Whitney codimension-reduction loop: after `n - d` projections from
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)`, we obtain a smooth injective immersion `h`
into `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)` decomposing as `(g₀ x, 0) + L x` with
injective continuous linear part `L`. -/
private lemma exists_stage_embedding {n m : ℕ} (hm : 2 * n < m)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hg₀ : ContDiff ℝ ∞ g₀)
    {η : ℝ} (hη : 0 < η) :
    ∀ d ≤ n, ∃ (h : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ h ∧ Function.Injective h ∧
      (∀ x, Function.Injective (fderiv ℝ h x)) ∧ Function.Injective L ∧
      (∀ x, h x = (g₀ x, 0) + L x) ∧
      (∀ x ∈ K, ‖(h x).1 - g₀ x‖ ≤ ((n - d : ℕ) : ℝ) * η) := by
  intro d hd
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hd
  induction s generalizing d with
  | zero =>
    have hdn : d = n := by omega
    subst hdn
    refine ⟨fun x ↦ (g₀ x, x),
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))),
      hg₀.prodMk contDiff_id, fun x y hxy ↦ congrArg Prod.snd hxy, fun x u v huv ↦ ?_,
      fun x y hxy ↦ congrArg Prod.snd hxy, fun x ↦ by simp, fun x _ ↦ by simp⟩
    have hdf : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (g₀ z, z)) x =
        (fderiv ℝ g₀ x).prod (ContinuousLinearMap.id ℝ _) :=
      (hg₀.differentiable (by simp) x).hasFDerivAt.prodMk
        (hasFDerivAt_id x) |>.fderiv
    rw [hdf] at huv
    exact congrArg Prod.snd huv
  | succ s ih =>
    have hd1 : d + 1 ≤ n := by omega
    have hnd : n = s + (d + 1) := by omega
    obtain ⟨h, L, hh, hh_inj, hh_imm, hL_inj, hdecomp, happrox⟩ := ih (d + 1) hd1 hnd
    borelize (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))
    let lastProj : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    let qDiff : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (d + 1)) :=
      fun q ↦ h q.1 - h q.2
    let U₁ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {q | (qDiff q).2 (Fin.last d) ≠ 0}
    let φ₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) :=
      fun q ↦
        (((qDiff q).2 (Fin.last d))⁻¹ • (qDiff q).1,
         ((qDiff q).2 (Fin.last d))⁻¹ • (splitLastEquiv d (qDiff q).2).1)
    have hqDiff : ContDiff ℝ ∞ qDiff :=
      (hh.comp contDiff_fst).sub (hh.comp contDiff_snd)
    have hU₁ : IsOpen U₁ := isOpen_ne.preimage
      ((PiLp.continuous_apply 2 _ (Fin.last d)).comp
        (continuous_snd.comp hqDiff.continuous))
    have hφ₁ : ContDiffOn ℝ ∞ φ₁ U₁ := by
      have hden : ContDiff ℝ ∞ (fun q ↦ (qDiff q).2 (Fin.last d)) :=
        lastProj.contDiff.comp (contDiff_snd.comp hqDiff)
      refine ((ContDiffOn.inv hden.contDiffOn fun _ hq ↦ hq).smul
        (contDiff_fst.comp hqDiff).contDiffOn).prodMk
        ((ContDiffOn.inv hden.contDiffOn fun _ hq ↦ hq).smul
          ((contDiff_fst.comp (splitLastEquiv d).contDiff).comp
            (contDiff_snd.comp hqDiff)).contDiffOn)
    let qTan : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (d + 1)) :=
      fun q ↦ fderiv ℝ h q.1 q.2
    let U₂ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {q | (qTan q).2 (Fin.last d) ≠ 0}
    let φ₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) :=
      fun q ↦
        (((qTan q).2 (Fin.last d))⁻¹ • (qTan q).1,
         ((qTan q).2 (Fin.last d))⁻¹ • (splitLastEquiv d (qTan q).2).1)
    have hqTan : ContDiff ℝ ∞ qTan :=
      ((contDiff_infty_iff_fderiv.1 hh).2.comp contDiff_fst).clm_apply contDiff_snd
    have hU₂ : IsOpen U₂ := isOpen_ne.preimage
      ((PiLp.continuous_apply 2 _ (Fin.last d)).comp
        (continuous_snd.comp hqTan.continuous))
    have hφ₂ : ContDiffOn ℝ ∞ φ₂ U₂ := by
      have hden : ContDiff ℝ ∞ (fun q ↦ (qTan q).2 (Fin.last d)) :=
        lastProj.contDiff.comp (contDiff_snd.comp hqTan)
      refine ((ContDiffOn.inv hden.contDiffOn fun _ hq ↦ hq).smul
        (contDiff_fst.comp hqTan).contDiffOn).prodMk
        ((ContDiffOn.inv hden.contDiffOn fun _ hq ↦ hq).smul
          ((contDiff_fst.comp (splitLastEquiv d).contDiff).comp
            (contDiff_snd.comp hqTan)).contDiffOn)
    let U₃ : Set (EuclideanSpace ℝ (Fin n)) := {x | (L x).2 (Fin.last d) ≠ 0}
    let φ₃ : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) :=
      fun x ↦
        (((L x).2 (Fin.last d))⁻¹ • (L x).1,
         ((L x).2 (Fin.last d))⁻¹ • (splitLastEquiv d (L x).2).1)
    have hU₃ : IsOpen U₃ := isOpen_ne.preimage
      ((PiLp.continuous_apply 2 _ (Fin.last d)).comp
        (continuous_snd.comp L.continuous))
    have hφ₃ : ContDiffOn ℝ ∞ φ₃ U₃ := by
      have hden : ContDiff ℝ ∞ (fun x ↦ (L x).2 (Fin.last d)) :=
        lastProj.contDiff.comp (contDiff_snd.comp L.contDiff)
      refine ((ContDiffOn.inv hden.contDiffOn fun _ hx ↦ hx).smul
        (contDiff_fst.comp L.contDiff).contDiffOn).prodMk
        ((ContDiffOn.inv hden.contDiffOn fun _ hx ↦ hx).smul
          ((contDiff_fst.comp (splitLastEquiv d).contDiff).comp
            (contDiff_snd.comp L.contDiff)).contDiffOn)
    have hdim₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) := by
      simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
      omega
    have hdim₁ : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) := by
      simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
      omega
    have hnull : TauCeti.IsNullSet
        𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))
        ((φ₁ '' U₁ ∪ φ₂ '' U₂) ∪ φ₃ '' U₃) :=
      ((isNullSet_image_open hdim₂ hU₁ hφ₁).union
        (isNullSet_image_open hdim₂ hU₂ hφ₂)).union
        (isNullSet_image_open hdim₁ hU₃ hφ₃)
    obtain ⟨CK, hCK⟩ := hK.bddAbove_image
      (continuous_snd.comp hh.continuous).norm.continuousOn
    let CK' : ℝ := max CK 0
    have hCK'_nonneg : 0 ≤ CK' := le_max_right CK 0
    let δ : ℝ := η / (CK' + 1)
    have hδ : 0 < δ := div_pos hη (by linarith)
    obtain ⟨w, hw_ball, hw_compl⟩ := hnull.dense_compl.inter_open_nonempty
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) δ)
      Metric.isOpen_ball (Metric.nonempty_ball.2 hδ)
    let P := projStep m d w
    refine ⟨P ∘ h, P.comp L, P.contDiff.comp hh, ?_, ?_, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · intro x y hxy
      by_contra hne
      have hsub : P (h x - h y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hxy
      rcases (projStep_eq_zero_iff w (h x - h y)).1 hsub with h0 | ⟨hlast, hw⟩
      · exact hne (hh_inj (sub_eq_zero.1 h0))
      · exact hw_compl (Or.inl (Or.inl ⟨(x, y), hlast, hw.symm⟩))
    · intro x u v huv
      have hdf : fderiv ℝ (P ∘ h) x = P.comp (fderiv ℝ h x) :=
        P.hasFDerivAt.comp x (hh.differentiable (by simp) x).hasFDerivAt |>.fderiv
      have hsub : P (fderiv ℝ h x (u - v)) = 0 := by
        rw [hdf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at huv
        rw [map_sub, map_sub, sub_eq_zero]
        exact huv
      by_contra hne
      rcases (projStep_eq_zero_iff w (fderiv ℝ h x (u - v))).1 hsub with h0 | ⟨hlast, hw⟩
      · exact hne (sub_eq_zero.1 (hh_imm x (h0.trans (map_zero _).symm)))
      · exact hw_compl (Or.inl (Or.inr ⟨(x, u - v), hlast, hw.symm⟩))
    · intro x y hxy
      have hsub : P (L (x - y)) = 0 := by
        change P (L x) = P (L y) at hxy
        rw [map_sub, map_sub, sub_eq_zero]
        exact hxy
      by_contra hne
      rcases (projStep_eq_zero_iff w (L (x - y))).1 hsub with h0 | ⟨hlast, hw⟩
      · exact hne (sub_eq_zero.1 (hL_inj (h0.trans (map_zero _).symm)))
      · exact hw_compl (Or.inr ⟨x - y, hlast, hw.symm⟩)
    · simp only [P, Function.comp_apply, ContinuousLinearMap.comp_apply, hdecomp x, map_add,
        projStep_apply_zero_snd]
    · have h1 : ‖(P (h x)).1 - (h x).1‖ ≤ η := by
        have hhx : ‖(h x).2‖ ≤ CK' := (hCK ⟨x, hx, rfl⟩).trans (le_max_left CK 0)
        calc ‖(P (h x)).1 - (h x).1‖
            ≤ ‖(h x).2‖ * ‖w‖ := norm_fst_projStep_sub_le w (h x)
          _ ≤ CK' * δ := mul_le_mul hhx (mem_ball_zero_iff.1 hw_ball).le
              (norm_nonneg _) hCK'_nonneg
          _ ≤ η := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith)]
              nlinarith
      have h2 : ‖(h x).1 - g₀ x‖ ≤ (s : ℝ) * η := by
        simpa [show n - (d + 1) = s by omega] using happrox x hx
      have hnd' : ((n - d : ℕ) : ℝ) = (s : ℝ) + 1 := by
        have hnat : n - d = s + 1 := by omega
        rw [hnat]
        push_cast
        ring
      dsimp only [Function.comp_apply]
      rw [hnd', add_mul, one_mul, ← sub_add_sub_cancel (P (h x)).1 (h x).1 (g₀ x)]
      calc ‖((P (h x)).1 - (h x).1) + ((h x).1 - g₀ x)‖
          ≤ ‖(P (h x)).1 - (h x).1‖ + ‖(h x).1 - g₀ x‖ := norm_add_le _ _
        _ ≤ η + (s : ℝ) * η := add_le_add h1 h2
        _ = (s : ℝ) * η + η := add_comm _ _

/-! ### 3. Whitney Approximation Theorems on Compact Subsets -/

/-- **Whitney smooth embedding approximation theorem.** Every continuous map `f` from a compact
subset `K` of `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin m)` with `2 * n < m` is
uniformly approximated within any `ε > 0` on `K` by a global $C^\infty$ smooth embedding. -/
theorem exists_smoothEmbedding_approx_compact (n m : ℕ) (hm : 2 * n < m)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SmoothEmbedding
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)),
      ∀ x ∈ K, ‖g x - f x‖ < ε := by
  let η : ℝ := ε / (2 * ((n : ℝ) + 1))
  have hη : 0 < η := by positivity
  obtain ⟨g₀, M₀, hg₀_smooth, _, hg₀_bound, hg₀_approx⟩ :=
    exists_contDiff_compactSupport_approx n m hK hf (half_pos hε)
  obtain ⟨h, L, hh_smooth, hh_inj, hh_imm, hL_inj, hdecomp, happrox⟩ :=
    exists_stage_embedding hm hK g₀ hg₀_smooth hη 0 (Nat.zero_le n)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x ↦ (h x).1
  have hsub0 : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 0), z₁ = z₂ := fun z₁ z₂ ↦
    PiLp.ext fun i ↦ Fin.elim0 i
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_fst.comp hh_smooth
  have hg_inj : Function.Injective g := fun x y hxy ↦
    hh_inj (Prod.ext hxy (hsub0 _ _))
  have hg_imm : Manifold.IsImmersion
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ g := by
    refine isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_
    refine (hg_smooth.contDiffOn.isImmersionAt_iff_injective_fderiv
      isOpen_univ (Set.mem_univ x) (by simp)).2 fun u v huv ↦ ?_
    have hdf : fderiv ℝ g x =
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace ℝ (Fin 0))).comp (fderiv ℝ h x) :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin 0))).hasFDerivAt.comp x
        (hh_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hdf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at huv
    exact hh_imm x (Prod.ext huv (hsub0 _ _))
  let Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin 0))).comp L
  have hΛ_inj : Function.Injective Λ := fun x y hxy ↦
    hL_inj (Prod.ext hxy (hsub0 _ _))
  obtain ⟨KΛ, hKΛ_pos, hKΛ⟩ := Λ.toLinearMap.injective_iff_antilipschitz.1 hΛ_inj
  have hg_proper : IsProperMap g := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hg_smooth.continuous, fun C hC ↦ ?_⟩
    obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded (hC.isClosed.preimage hg_smooth.continuous) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(KΛ : ℝ) * (B + M₀), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hgx : g x = g₀ x + Λ x := by
      have hx0 := congrArg Prod.fst (hdecomp x)
      simpa [g, Λ] using hx0
    have hnormΛ : ‖Λ x‖ ≤ B + M₀ := by
      calc ‖Λ x‖ = ‖g x - g₀ x‖ := by rw [hgx, add_sub_cancel_left]
        _ ≤ ‖g x‖ + ‖g₀ x‖ := norm_sub_le _ _
        _ ≤ B + M₀ := add_le_add (hB _ hx) (hg₀_bound x)
    calc ‖x‖ ≤ (KΛ : ℝ) * ‖Λ x‖ := ZeroHomClass.bound_of_antilipschitz Λ hKΛ x
      _ ≤ (KΛ : ℝ) * (B + M₀) := mul_le_mul_of_nonneg_left hnormΛ KΛ.2
  refine ⟨SmoothEmbedding.ofIsSmoothEmbedding g
    (hg_imm.isSmoothEmbedding_of_isProperMap hg_inj hg_proper), fun x hx ↦ ?_⟩
  simp only [SmoothEmbedding.ofIsSmoothEmbedding_apply, g]
  have hn_lt : (n : ℝ) * η < ε / 2 := by
    simp only [η]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← sub_add_sub_cancel (h x).1 (g₀ x) (f x)]
  calc ‖((h x).1 - g₀ x) + (g₀ x - f x)‖
      ≤ ‖(h x).1 - g₀ x‖ + ‖g₀ x - f x‖ := norm_add_le _ _
    _ < (n : ℝ) * η + ε / 2 := by
        have h1 := happrox x hx
        simp only [Nat.sub_zero] at h1
        exact add_lt_add_of_le_of_lt h1 (hg₀_approx x hx)
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn_lt le_rfl
    _ = ε := add_halves ε

/-- Coordinatewise $\ell^\infty$ Whitney smooth embedding approximation on a compact subset
`K ⊆ EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin m)` when `2 * n < m`. -/
theorem exists_smoothEmbedding_approx_compact_sup (n m : ℕ) (hm : 2 * n < m)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SmoothEmbedding
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)),
      ∀ x ∈ K, ∀ i : Fin m, |g x i - f x i| < ε := by
  obtain ⟨g, hg⟩ := exists_smoothEmbedding_approx_compact n m hm K hK f hf hε
  refine ⟨g, fun x hx i ↦ ?_⟩
  rw [← PiLp.sub_apply, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (g x - f x) i).trans_lt (hg x hx)

/-- Arbitrary-codimension Whitney smooth embedding approximation via orthogonal prefix projection
from `d = max (2 * n + 1) m` down to `m`. -/
theorem exists_smoothEmbedding_projPrefix_approx_compact (n m : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    let d := max (2 * n + 1) m
    ∃ g : SmoothEmbedding
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)),
      ∀ x ∈ K, ‖EuclideanSpace.projPrefix d m (le_max_right _ _) (g x) - f x‖ < ε := by
  intro d
  have hnd : 2 * n < d := Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * n)) (le_max_left _ m)
  have hmd : m ≤ d := le_max_right (2 * n + 1) m
  let fPad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.padZeros m d hmd ∘ f
  obtain ⟨g, hg⟩ := exists_smoothEmbedding_approx_compact n d hnd K hK fPad
    ((EuclideanSpace.padZeros m d hmd).continuous.comp_continuousOn hf) hε
  refine ⟨g, fun x hx ↦ ?_⟩
  have hproj : EuclideanSpace.projPrefix d m hmd (fPad x) = f x := by
    simp [fPad]
  rw [← hproj, ← map_sub]
  exact (EuclideanSpace.norm_projPrefix_le d m hmd _).trans_lt (hg x hx)

/-! ### 4. Concrete Positive and Negative Dimension Witnesses -/

/-- Positive Whitney approximation witness: the non-differentiable corner map
`x ↦ (|x 0|, x 0, 0)` from `EuclideanSpace ℝ (Fin 1)` into `EuclideanSpace ℝ (Fin 3)` (`2 * 1 < 3`)
admits a global $C^\infty$ smooth embedding within `ε` on `EuclideanSpace.unitCube 1`. -/
theorem whitney_real_to_finThree_witness {ε : ℝ} (hε : 0 < ε) :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![|x 0|, x 0, 0]
    ∃ g : SmoothEmbedding
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)),
      ∀ x ∈ EuclideanSpace.unitCube 1, ‖g x - f x‖ < ε := by
  intro f
  have hf : Continuous f := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
    · exact PiLp.continuous_apply 2 _ 0
    · exact continuous_const
  exact exists_smoothEmbedding_approx_compact 1 3 (by norm_num)
    (EuclideanSpace.unitCube 1) (EuclideanSpace.isCompact_unitCube 1) f hf.continuousOn hε

/-- Dimension-sharpness obstruction: there is no injective continuous map (hence no smooth
embedding) from the closed unit disc in `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_embedding_closedBall_finTwo_to_real :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 1),
      Continuous f ∧ Function.Injective f := by
  rintro ⟨f, hf_cont, hf_inj⟩
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.cos (Real.pi * t), Real.sin (Real.pi * t)]
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.cos (Real.pi * t), -Real.sin (Real.pi * t)]
  have hγ₁_mem : ∀ t : ℝ, γ₁ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t ↦ by
    rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one, Set.mem_ofPred, Fin.sum_univ_two]
    simp only [γ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow]
    exact (Real.cos_sq_add_sin_sq (Real.pi * t)).le
  have hγ₂_mem : ∀ t : ℝ, γ₂ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t ↦ by
    rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one, Set.mem_ofPred, Fin.sum_univ_two]
    simp only [γ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      even_two, Even.neg_pow, one_pow]
    exact (Real.cos_sq_add_sin_sq (Real.pi * t)).le
  have hγ₁_cont : Continuous γ₁ := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> fun_prop
  have hγ₂_cont : Continuous γ₂ := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> fun_prop
  have h0_eq : γ₁ 0 = γ₂ 0 := by
    ext i
    fin_cases i <;> simp [γ₁, γ₂]
  have h1_eq : γ₁ 1 = γ₂ 1 := by
    ext i
    fin_cases i <;> simp [γ₁, γ₂]
  suffices hmono : ∀ (g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 1)), Continuous g → Function.Injective g →
      g ⟨γ₁ 0, hγ₁_mem 0⟩ 0 < g ⟨γ₁ 1, hγ₁_mem 1⟩ 0 → False by
    have hne01 : f ⟨γ₁ 0, hγ₁_mem 0⟩ 0 ≠ f ⟨γ₁ 1, hγ₁_mem 1⟩ 0 := by
      intro heq
      have hfeq : f ⟨γ₁ 0, hγ₁_mem 0⟩ = f ⟨γ₁ 1, hγ₁_mem 1⟩ := by
        ext i
        fin_cases i
        exact heq
      have hpt : γ₁ 0 = γ₁ 1 := congrArg Subtype.val (hf_inj hfeq)
      have hcos : Real.cos (Real.pi * 0) = Real.cos (Real.pi * 1) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpt
      norm_num at hcos
    rcases lt_or_gt_of_ne hne01 with hlt | hgt
    · exact hmono f hf_cont hf_inj hlt
    · exact hmono (fun z ↦ -f z) hf_cont.neg (neg_injective.comp hf_inj)
        (by simpa using neg_lt_neg hgt)
  intro g hg_cont hg_inj hlt
  let φ₁ : ℝ → ℝ := fun t ↦ g ⟨γ₁ t, hγ₁_mem t⟩ 0
  let φ₂ : ℝ → ℝ := fun t ↦ g ⟨γ₂ t, hγ₂_mem t⟩ 0
  have hφ₁_cont : Continuous φ₁ :=
    (PiLp.continuous_apply 2 _ 0).comp (hg_cont.comp (hγ₁_cont.subtype_mk hγ₁_mem))
  have hφ₂_cont : Continuous φ₂ :=
    (PiLp.continuous_apply 2 _ 0).comp (hg_cont.comp (hγ₂_cont.subtype_mk hγ₂_mem))
  have hφ0 : φ₁ 0 = φ₂ 0 := congrArg (fun x ↦ g x 0) (Subtype.ext h0_eq)
  have hφ1 : φ₁ 1 = φ₂ 1 := congrArg (fun x ↦ g x 0) (Subtype.ext h1_eq)
  let mid : ℝ := (φ₁ 0 + φ₁ 1) / 2
  have hmid₁ : mid ∈ Set.Icc (φ₁ 0) (φ₁ 1) := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid₂ : mid ∈ Set.Icc (φ₂ 0) (φ₂ 1) := by rw [← hφ0, ← hφ1]; exact hmid₁
  obtain ⟨t₁, ht₁, hφ₁t₁⟩ :=
    intermediate_value_Icc zero_le_one hφ₁_cont.continuousOn hmid₁
  obtain ⟨t₂, ht₂, hφ₂t₂⟩ :=
    intermediate_value_Icc zero_le_one hφ₂_cont.continuousOn hmid₂
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h ↦ by
    have h0 : φ₁ 0 = mid := by rw [h, hφ₁t₁]
    dsimp [mid] at h0
    linarith
  have ht₁_lt : t₁ < 1 := lt_of_le_of_ne ht₁.2 fun h ↦ by
    have h1 : φ₁ 1 = mid := by rw [← h, hφ₁t₁]
    dsimp [mid] at h1
    linarith
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 fun h ↦ by
    have h0 : φ₂ 0 = mid := by rw [h, hφ₂t₂]
    dsimp [mid] at h0
    linarith
  have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂.2 fun h ↦ by
    have h1 : φ₂ 1 = mid := by rw [← h, hφ₂t₂]
    dsimp [mid] at h1
    linarith
  have hfeq : g ⟨γ₁ t₁, hγ₁_mem t₁⟩ = g ⟨γ₂ t₂, hγ₂_mem t₂⟩ := by
    ext i
    fin_cases i
    exact hφ₁t₁.trans hφ₂t₂.symm
  have hsin : Real.sin (Real.pi * t₁) = -Real.sin (Real.pi * t₂) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (congrArg Subtype.val (hg_inj hfeq))
  have hs1 : 0 < Real.sin (Real.pi * t₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht₁_pos)
      (mul_lt_of_lt_one_right Real.pi_pos ht₁_lt)
  have hs2 : 0 < Real.sin (Real.pi * t₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht₂_pos)
      (mul_lt_of_lt_one_right Real.pi_pos ht₂_lt)
  linarith

end

end EuclideanSpace
