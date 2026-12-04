module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.NuclearNorm
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Nuclear-Norm Convex Envelope, Matrix Incoherence, and PhaseLift RIP Recovery

Convex-relaxation foundations for low-rank matrix recovery:
1. **Fazel's convex envelope theorem** (`Matrix.opUnitBall`,
   `Matrix.isGreatest_convexEnvelope_rank_eq_matrixNuclearNorm`): over `𝕜 ∈ {ℝ, ℂ}`,
   `Matrix.matrixNuclearNorm` is the pointwise largest convex minorant of `Matrix.rank` on the
   Euclidean operator-norm unit ball.
2. **Subspace matrix incoherence** (`Matrix.incoherence`): orthogonal-projector definition,
   orthonormal-frame characterization, sharp bounds `1 ≤ X.incoherence ≤ max n₁ n₂ / X.rank`, and
   identity / coordinate-basis benchmarks.
3. **Phase retrieval lifting, `PhaseLift` RIP recovery, and `PhaseCut`**
   (`Optimization.phaseLiftOp`, `Optimization.phaseLiftSymmOp`, `Optimization.HasPhaseLiftRIP`,
   `Optimization.eq_zero_of_hasPhaseLiftRIP`, `Optimization.phaseCutMatrix`): rank-one PSD lifting,
   deterministic and Gaussian `ℓ¹`-RIP recovery for `PhaseLift`, and `WeakPhaseLift`–`PhaseCut`
   correspondence.

## Main declarations

- `Matrix.opUnitBall`, `Matrix.convex_opUnitBall`, `Matrix.convexOn_opUnitBall_matrixNuclearNorm`,
  `Matrix.matrixNuclearNorm_le_rank_of_mem_opUnitBall`,
  `Matrix.isGreatest_convexEnvelope_rank_eq_matrixNuclearNorm`,
  `Matrix.sSup_convexEnvelope_rank_eq_matrixNuclearNorm`.
- `Matrix.incoherence`, `Matrix.incoherence_eq_max_sum_sq_of_orthonormal`,
  `Matrix.incoherence_eq_max_iSup_sum_sq_of_orthonormal`, `Matrix.one_le_incoherence`,
  `Matrix.incoherence_le_max_div_rank`, `Matrix.incoherence_one`, `Matrix.incoherence_single`,
  `Matrix.incoherence_single_zero`.
- `Optimization.hermTraceInner_outerSelf`,
  `Optimization.norm_inner_eq_iff_hermTraceInner_outerSelf_eq_sq`,
  `Optimization.posSemidef_and_rank_le_one_iff_exists_outerSelf`,
  `Optimization.posSemidef_and_rank_eq_one_iff_exists_ne_zero_outerSelf`,
  `Optimization.phaseLiftOp`, `Optimization.phaseLiftSymmOp`, `Optimization.HasPhaseLiftRIP`,
  `Optimization.eq_zero_of_hasPhaseLiftRIP`, `Optimization.eq_outerSelf_of_hasPhaseLiftRIP`,
  `Optimization.phaseMeasurementAdj`, `Optimization.phaseCutMatrix`,
  `Optimization.exists_weakPhaseLift_iff_exists_phaseCut_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Fazel's Convex Envelope Theorem over `𝕜 ∈ {ℝ, ℂ}` -/

section FazelConvexEnvelope

/-- The Euclidean (`ℓ² → ℓ²`) operator-norm unit ball `{X | ‖X‖_{2→2} ≤ 1}` in `Matrix m n 𝕜`. -/
def opUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n]
    (𝕜 : Type*) [RCLike 𝕜] : Set (Matrix m n 𝕜) :=
  {X | ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ 1}

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Definitional expansion of `Matrix.opUnitBall`. -/
theorem opUnitBall_def :
    opUnitBall m n 𝕜 = {X : Matrix m n 𝕜 | ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ 1} := by rfl

@[simp, grind =]
theorem mem_opUnitBall_iff {X : Matrix m n 𝕜} :
    X ∈ opUnitBall m n 𝕜 ↔ ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by rfl

open scoped Matrix.Norms.L2Operator in
/-- Equivalence between membership in `Matrix.opUnitBall` and `‖X‖ ≤ 1` under `L2Operator`. -/
theorem mem_opUnitBall_iff_l2_opNorm {X : Matrix m n 𝕜} : X ∈ opUnitBall m n 𝕜 ↔ ‖X‖ ≤ 1 := by
  rw [mem_opUnitBall_iff, Matrix.l2_opNorm_def]; rfl

/-- The zero matrix belongs to `Matrix.opUnitBall`. -/
theorem zero_mem_opUnitBall : (0 : Matrix m n 𝕜) ∈ opUnitBall m n 𝕜 := by simp [mem_opUnitBall_iff]

/-- The Euclidean operator-norm unit ball `Matrix.opUnitBall m n 𝕜` is convex over `ℝ`. -/
theorem convex_opUnitBall : Convex ℝ (opUnitBall m n 𝕜) := by
  intro X hX Y hY a b ha hb hab; rw [mem_opUnitBall_iff] at hX hY ⊢
  have hlin : ((a • X + b • Y).toEuclideanLin).toContinuousLinearMap =
      (a : 𝕜) • X.toEuclideanLin.toContinuousLinearMap +
        (b : 𝕜) • Y.toEuclideanLin.toContinuousLinearMap := by
    ext x; simp only [map_add, LinearMap.coe_toContinuousLinearMap', add_apply, FunLike.coe_smul,
      Pi.smul_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) a X, RCLike.real_smul_eq_coe_smul (K := 𝕜) b Y,
      map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [hlin]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, RCLike.norm_of_nonneg ha, RCLike.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)).trans_eq
    (by linarith)

/-- `Matrix.matrixNuclearNorm` is convex on `Matrix.opUnitBall m n 𝕜`. -/
theorem convexOn_opUnitBall_matrixNuclearNorm :
    ConvexOn ℝ (opUnitBall m n 𝕜) (matrixNuclearNorm (𝕜 := 𝕜) (m := m) (n := n)) := by
  refine ⟨convex_opUnitBall, fun X _ Y _ a b ha hb _ ↦ (matrixNuclearNorm_add_le _ _).trans_eq ?_⟩
  simp only [smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜) a X,
    RCLike.real_smul_eq_coe_smul (K := 𝕜) b Y, matrixNuclearNorm_smul,
    RCLike.norm_of_nonneg ha, RCLike.norm_of_nonneg hb]

private lemma singularValues_le_one_of_mem_opUnitBall {X : Matrix m n 𝕜}
    (hX : X ∈ opUnitBall m n 𝕜) (i : ℕ) : X.toEuclideanLin.singularValues i ≤ 1 :=
  X.toEuclideanLin.singularValues_le_of_norm_apply_le zero_le_one
    (fun x ↦ (X.toEuclideanLin.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hX (norm_nonneg x))) i

private lemma matrixNuclearNorm_eq_sum_rank (X : Matrix m n 𝕜) :
    matrixNuclearNorm X = ∑ j : Fin X.rank, X.toEuclideanLin.singularValues j := by
  have hr_le : X.rank ≤ Fintype.card n := X.rank_le_card_width
  rw [matrixNuclearNorm_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr_le)))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hr_le h
  · intro i _ hi
    have hge : X.rank ≤ (i : ℕ) := by
      by_contra hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [X.rank_eq_finrank_range_toEuclideanLin] at hge
    exact X.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hge

/-- On `Matrix.opUnitBall m n 𝕜`, `matrixNuclearNorm X ≤ X.rank`. -/
theorem matrixNuclearNorm_le_rank_of_mem_opUnitBall {X : Matrix m n 𝕜}
    (hX : X ∈ opUnitBall m n 𝕜) : matrixNuclearNorm X ≤ (X.rank : ℝ) := by
  rw [matrixNuclearNorm_eq_sum_rank]
  calc ∑ j : Fin X.rank, X.toEuclideanLin.singularValues j
      ≤ ∑ _ : Fin X.rank, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ singularValues_le_one_of_mem_opUnitBall hX j
    _ = (X.rank : ℝ) := by simp

private lemma partialIsometry_mem_opUnitBall_and_rank_le {p : ℕ}
    {v : Fin p → EuclideanSpace 𝕜 n} {w : Fin p → EuclideanSpace 𝕜 m}
    (hv : Orthonormal 𝕜 v) (hw : Orthonormal 𝕜 w) {r : ℕ} (hrp : r ≤ p) (k : ℕ) :
    let Y : Matrix m n 𝕜 := ∑ j : Fin r, if (j : ℕ) < k then
      Matrix.toEuclideanLin.symm
        (InnerProductSpace.rankOne 𝕜 (w (Fin.castLE hrp j)) (v (Fin.castLE hrp j))).toLinearMap
      else 0
    Y ∈ opUnitBall m n 𝕜 ∧ Y.rank ≤ k := by
  classical
  intro Y
  set S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k)
  let v' : Fin r → EuclideanSpace 𝕜 n := fun j ↦ v (Fin.castLE hrp j)
  let w' : Fin r → EuclideanSpace 𝕜 m := fun j ↦ w (Fin.castLE hrp j)
  have hY_apply (x : EuclideanSpace 𝕜 n) :
      Y.toEuclideanLin x = ∑ j ∈ S, ⟪v' j, x⟫_𝕜 • w' j := by
    have hY_eq : Y = ∑ j ∈ S, Matrix.toEuclideanLin.symm
        (InnerProductSpace.rankOne 𝕜 (w' j) (v' j)).toLinearMap := by
      simp only [Y, S, v', w', Finset.sum_filter]
    rw [hY_eq, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [InnerProductSpace.rankOne_apply]
  have hv' : Orthonormal 𝕜 v' := hv.comp _ (Fin.castLE_injective hrp)
  have hw' : Orthonormal 𝕜 w' := hw.comp _ (Fin.castLE_injective hrp)
  refine ⟨?_, ?_⟩
  · rw [mem_opUnitBall_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, LinearMap.coe_toContinuousLinearMap', hY_apply]
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    have hpyth : ‖∑ j ∈ S, ⟪v' j, x⟫_𝕜 • w' j‖ ^ 2 = ∑ j ∈ S, ‖⟪v' j, x⟫_𝕜‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner]; simp_rw [inner_sum, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hw' j j),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, RCLike.conj_mul]; simp [sq]
      · intro l _ hlj
        rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hw' j l),
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlj, mul_zero, mul_zero, RCLike.zero_re]
      · intro hjS; exact absurd hj hjS
    exact hpyth ▸ (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      (hv'.sum_inner_products_le x)
  · rw [Y.rank_eq_finrank_range_toEuclideanLin]
    have hrange : LinearMap.range Y.toEuclideanLin ≤
        Submodule.span 𝕜 ((S.image w' : Finset (EuclideanSpace 𝕜 m)) :
          Set (EuclideanSpace 𝕜 m)) := by
      rintro _ ⟨x, rfl⟩; rw [hY_apply]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem w' hj)))
    have hsub : S.image Fin.val ⊆ Finset.range k := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc Module.finrank 𝕜 (LinearMap.range Y.toEuclideanLin)
        ≤ (S.image w').card := (Submodule.finrank_mono hrange).trans
            (finrank_span_le_card _ |>.trans (by simp))
      _ ≤ S.card := Finset.card_image_le
      _ = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ k := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)

/-- **Fazel's Convex Envelope Theorem**: over `𝕜 ∈ {ℝ, ℂ}`, for every `X ∈ Matrix.opUnitBall m n 𝕜`,
`Matrix.matrixNuclearNorm X` is the greatest value at `X` among all real-valued functions convex on
`Matrix.opUnitBall m n 𝕜` and bounded above by `Matrix.rank`. -/
theorem isGreatest_convexEnvelope_rank_eq_matrixNuclearNorm {X : Matrix m n 𝕜}
    (hX : X ∈ opUnitBall m n 𝕜) :
    IsGreatest
      {y : ℝ | ∃ F : Matrix m n 𝕜 → ℝ,
        ConvexOn ℝ (opUnitBall m n 𝕜) F ∧
          (∀ Y ∈ opUnitBall m n 𝕜, F Y ≤ (Y.rank : ℝ)) ∧ y = F X}
      (matrixNuclearNorm X) := by
  refine ⟨⟨matrixNuclearNorm, convexOn_opUnitBall_matrixNuclearNorm,
    fun Y hY ↦ matrixNuclearNorm_le_rank_of_mem_opUnitBall hY, rfl⟩, ?_⟩
  rintro _ ⟨F, hFconv, hFle, rfl⟩
  let T := X.toEuclideanLin; let r := X.rank
  have hr_eq : r = Module.finrank 𝕜 (LinearMap.range T) := X.rank_eq_finrank_range_toEuclideanLin
  let p := min (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) (Module.finrank 𝕜 (EuclideanSpace 𝕜 m))
  have hrp : r ≤ p := hr_eq ▸ le_min T.finrank_range_le (Submodule.finrank_le _)
  obtain ⟨v, w, hv, hw, hT_svd⟩ := T.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let M : Fin r → Matrix m n 𝕜 := fun j ↦
    Matrix.toEuclideanLin.symm
      (InnerProductSpace.rankOne 𝕜 (w (Fin.castLE hrp j)) (v (Fin.castLE hrp j))).toLinearMap
  have hX_sum : X = ∑ j : Fin r, (T.singularValues j) • M j := by
    apply Matrix.toEuclideanLin.injective
    change T = (∑ j : Fin r, (T.singularValues j) • M j).toEuclideanLin
    rw [map_sum]; conv_lhs => rw [hT_svd]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hrp)))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hrp h]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]; simp [M]
    · intro i _ hi
      have hge : Module.finrank 𝕜 (LinearMap.range T) ≤ (i : ℕ) := by
        rw [← hr_eq]; by_contra hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [T.singularValues_eq_zero_iff_le_finrank_range.mpr hge]
  let Y : Fin (r + 1) → Matrix m n 𝕜 := fun k ↦
    ∑ j : Fin r, if (j : ℕ) < (k : ℕ) then M j else 0
  have hY_mem (k : Fin (r + 1)) := (partialIsometry_mem_opUnitBall_and_rank_le hv hw hrp k).1
  have hY_rank (k : Fin (r + 1)) := (partialIsometry_mem_opUnitBall_and_rank_le hv hw hrp k).2
  let up : ℕ → ℝ := fun k ↦ if k = 0 then 1 else T.singularValues (k - 1)
  let lo : ℕ → ℝ := fun k ↦ if k = r then 0 else T.singularValues k
  let θ : Fin (r + 1) → ℝ := fun k ↦ up k - lo k
  have hσ0 : T.singularValues 0 ≤ 1 := singularValues_le_one_of_mem_opUnitBall hX 0
  have hθ_nonneg (k : Fin (r + 1)) : 0 ≤ θ k := by
    change 0 ≤ up (k : ℕ) - lo (k : ℕ)
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · simp only [hk0, up, ↓reduceIte, lo]; split_ifs <;> linarith [hσ0]
    · simp only [up, ite_eq_right_iff.mpr fun h ↦ absurd h hkpos.ne', lo]
      split_ifs with hkr
      · linarith [T.singularValues_nonneg ((k : ℕ) - 1)]
      · linarith [T.singularValues_antitone (show (k : ℕ) - 1 ≤ (k : ℕ) by omega)]
  have htail_sum (a : ℕ) (ha : a ≤ r) :
      (∑ k : Fin (r + 1), if a ≤ (k : ℕ) then θ k else 0) = up a := by
    have hbij : (∑ k : Fin (r + 1), if a ≤ (k : ℕ) then θ k else 0) =
        ∑ k ∈ Finset.Ico a (r + 1), (up k - lo k) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (k : Fin (r + 1)) _ ↦ (k : ℕ))
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
      intro b hb; rw [Finset.mem_Ico] at hb
      exact ⟨⟨b, hb.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, rfl⟩
    have hind : ∀ t : ℕ, a ≤ t → t ≤ r →
        ∑ k ∈ Finset.Ico a (t + 1), (up k - lo k) = up a - lo t := by
      intro t hat htr
      induction t, hat using Nat.le_induction with
      | base => simp
      | succ d _ ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih (by omega),
          show lo d = up (d + 1) by simp [lo, up, (show d ≠ r by omega)]]; ring
    rw [hbij, hind r ha le_rfl]; simp [lo]
  have hθ_sum : ∑ k : Fin (r + 1), θ k = 1 := by simpa [up] using htail_sum 0 (Nat.zero_le r)
  have hθY : ∑ k : Fin (r + 1), θ k • Y k = X := by
    simp only [Y, Finset.smul_sum]; rw [Finset.sum_comm, hX_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (∑ k : Fin (r + 1), θ k • if (j : ℕ) < (k : ℕ) then M j else 0) =
        (∑ k : Fin (r + 1), if (j : ℕ) + 1 ≤ (k : ℕ) then θ k else 0) • M j := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : (j : ℕ) < (k : ℕ) <;>
        simp [hjk, show ((j : ℕ) + 1 ≤ (k : ℕ)) ↔ (j : ℕ) < k from .rfl]
    rw [hj, htail_sum ((j : ℕ) + 1) (by omega)]; simp [up]
  have hθk_sum : ∑ k : Fin (r + 1), θ k * (k : ℝ) = matrixNuclearNorm X := by
    have hk_eq (k : Fin (r + 1)) :
        (k : ℝ) = ∑ j : Fin r, if (j : ℕ) < (k : ℕ) then (1 : ℝ) else 0 := by
      have hcard : (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < (k : ℕ))).card = (k : ℕ) := by
        calc (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < (k : ℕ))).card
            = (Finset.image Fin.val
                (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < (k : ℕ)))).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ = (Finset.range (k : ℕ)).card := by
              congr 1; ext b
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              exact ⟨fun ⟨j, hj, hjb⟩ ↦ hjb ▸ hj, fun hb ↦ ⟨⟨b, by omega⟩, hb, rfl⟩⟩
          _ = (k : ℕ) := Finset.card_range _
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_one]
    simp_rw [hk_eq, Finset.mul_sum]
    rw [Finset.sum_comm, matrixNuclearNorm_eq_sum_rank]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (∑ k : Fin (r + 1), θ k * if (j : ℕ) < (k : ℕ) then (1 : ℝ) else 0) =
        ∑ k : Fin (r + 1), if (j : ℕ) + 1 ≤ (k : ℕ) then θ k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : (j : ℕ) < (k : ℕ) <;>
          simp [hjk, show ((j : ℕ) + 1 ≤ (k : ℕ)) ↔ (j : ℕ) < k from .rfl]
    rw [hj, htail_sum ((j : ℕ) + 1) (by omega)]; simp only [Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel, up]; rfl
  calc F X = F (∑ k : Fin (r + 1), θ k • Y k) := by rw [hθY]
    _ ≤ ∑ k : Fin (r + 1), θ k * F (Y k) := by
        simpa only [smul_eq_mul] using
          hFconv.map_sum_le (t := Finset.univ) (fun k _ ↦ hθ_nonneg k) hθ_sum fun k _ ↦ hY_mem k
    _ ≤ ∑ k : Fin (r + 1), θ k * (k : ℝ) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left
          ((hFle (Y k) (hY_mem k)).trans (Nat.cast_le.mpr (hY_rank k))) (hθ_nonneg k)
    _ = matrixNuclearNorm X := hθk_sum

/-- Supremum form of Fazel's convex envelope theorem on `Matrix.opUnitBall`. -/
theorem sSup_convexEnvelope_rank_eq_matrixNuclearNorm {X : Matrix m n 𝕜}
    (hX : X ∈ opUnitBall m n 𝕜) :
    sSup {y : ℝ | ∃ F : Matrix m n 𝕜 → ℝ,
      ConvexOn ℝ (opUnitBall m n 𝕜) F ∧
        (∀ Y ∈ opUnitBall m n 𝕜, F Y ≤ (Y.rank : ℝ)) ∧ y = F X} =
      matrixNuclearNorm X :=
  (isGreatest_convexEnvelope_rank_eq_matrixNuclearNorm hX).csSup_eq

end FazelConvexEnvelope

/-! ### 2. Subspace Matrix Incoherence -/

section MatrixIncoherence

lemma univ_nonempty_height_of_rank_ne_zero {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hr : X.rank ≠ 0) : (Finset.univ : Finset (Fin n₁)).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero fun h0 ↦ hr <| Nat.eq_zero_of_le_zero <|
    X.rank_le_card_height.trans (by simp [h0])⟩, Finset.mem_univ _⟩

lemma univ_nonempty_width_of_rank_ne_zero {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hr : X.rank ≠ 0) : (Finset.univ : Finset (Fin n₂)).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero fun h0 ↦ hr <| Nat.eq_zero_of_le_zero <|
    X.rank_le_card_width.trans (by simp [h0])⟩, Finset.mem_univ _⟩

/-- The subspace incoherence `μ₀(X)` of `X : Matrix (Fin n₁) (Fin n₂) ℝ`: `0` when `X.rank = 0`,
and otherwise `max (max_i (n₁ / r) ‖P_{range X} eᵢ‖²) (max_j (n₂ / r) ‖P_{range Xᵀ} fⱼ‖²)`. -/
def incoherence {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  if hr : X.rank = 0 then 0
  else
    max
      (Finset.univ.sup' (univ_nonempty_height_of_rank_ne_zero hr) fun i : Fin n₁ ↦
        ((n₁ : ℝ) / (X.rank : ℝ)) *
          ‖(LinearMap.range X.toEuclideanLin).starProjection (EuclideanSpace.single i 1)‖ ^ 2)
      (Finset.univ.sup' (univ_nonempty_width_of_rank_ne_zero hr) fun j : Fin n₂ ↦
        ((n₂ : ℝ) / (X.rank : ℝ)) *
          ‖(LinearMap.range Xᵀ.toEuclideanLin).starProjection (EuclideanSpace.single j 1)‖ ^ 2)

/-- Definitional expansion of `Matrix.incoherence`. -/
theorem incoherence_def {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    X.incoherence =
      if hr : X.rank = 0 then 0
      else
        max
          (Finset.univ.sup' (univ_nonempty_height_of_rank_ne_zero hr) fun i : Fin n₁ ↦
            ((n₁ : ℝ) / (X.rank : ℝ)) *
              ‖(LinearMap.range X.toEuclideanLin).starProjection (EuclideanSpace.single i 1)‖ ^ 2)
          (Finset.univ.sup' (univ_nonempty_width_of_rank_ne_zero hr) fun j : Fin n₂ ↦
            ((n₂ : ℝ) / (X.rank : ℝ)) *
              ‖(LinearMap.range Xᵀ.toEuclideanLin).starProjection
                (EuclideanSpace.single j 1)‖ ^ 2) := by rfl

@[simp, grind =]
theorem incoherence_of_rank_eq_zero {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hr : X.rank = 0) : X.incoherence = 0 := by
  rw [incoherence_def, dite_eq_left_of_eq_true (eq_true hr)]

/-- The incoherence of the zero matrix is zero. -/
@[grind =]
theorem incoherence_zero (n₁ n₂ : ℕ) : (0 : Matrix (Fin n₁) (Fin n₂) ℝ).incoherence = 0 := by
  simp [incoherence_of_rank_eq_zero]

/-- Positive-rank `iSup` representation of `Matrix.incoherence`. -/
theorem incoherence_eq_max_iSup_of_rank_pos {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hr : 1 ≤ X.rank) :
    X.incoherence =
      max
        (⨆ i : Fin n₁, ((n₁ : ℝ) / (X.rank : ℝ)) *
          ‖(LinearMap.range X.toEuclideanLin).starProjection (EuclideanSpace.single i 1)‖ ^ 2)
        (⨆ j : Fin n₂, ((n₂ : ℝ) / (X.rank : ℝ)) *
          ‖(LinearMap.range Xᵀ.toEuclideanLin).starProjection
            (EuclideanSpace.single j 1)‖ ^ 2) := by
  have hr0 : X.rank ≠ 0 := by omega
  have : Nonempty (Fin n₁) := ⟨(univ_nonempty_height_of_rank_ne_zero hr0).choose⟩
  have : Nonempty (Fin n₂) := ⟨(univ_nonempty_width_of_rank_ne_zero hr0).choose⟩
  rw [incoherence_def, dite_eq_right_of_eq_false (eq_false hr0),
    Finset.sup'_univ_eq_ciSup, Finset.sup'_univ_eq_ciSup]

private lemma norm_starProjection_single_sq_eq_sum_sq {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hU : Uᵀ * U = 1)
    (hrange : LinearMap.range U.toEuclideanLin = W) (i : Fin n) :
    ‖(W.starProjection (EuclideanSpace.single i 1) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ k : Fin r, U i k ^ 2 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let w : EuclideanSpace ℝ (Fin r) := Uᵀ.toEuclideanLin e
  let p : EuclideanSpace ℝ (Fin n) := U.toEuclideanLin w
  have hp_mem : p ∈ W := hrange ▸ ⟨w, rfl⟩
  have hU_iso (x : EuclideanSpace ℝ (Fin r)) : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU,
      show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
      show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
      LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    exact h
  have horth : ∀ z ∈ W, ⟪e - p, z⟫_ℝ = 0 := by
    rw [← hrange]; rintro _ ⟨x, rfl⟩
    have hadj : LinearMap.adjoint U.toEuclideanLin = Uᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have hUU : Uᵀ.toEuclideanLin p = w := by
      change (Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin) w = w
      rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Uᵀ U, hU, Matrix.toLpLin_one]; rfl
    have he1 : ⟪e, U.toEuclideanLin x⟫_ℝ = ⟪w, x⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left U.toEuclideanLin, hadj]
    have hp1 : ⟪p, U.toEuclideanLin x⟫_ℝ = ⟪w, x⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left U.toEuclideanLin, hadj, hUU]
    rw [inner_sub_left, he1, hp1, sub_self]
  have hproj_eq : (W.starProjection e : EuclideanSpace ℝ (Fin n)) = p := by
    let q : EuclideanSpace ℝ (Fin n) := W.starProjection e
    have hdiff_mem : q - p ∈ W := W.sub_mem (W.starProjection_apply_mem e) hp_mem
    have hq_orth : ⟪e - q, q - p⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (W.sub_starProjection_mem_orthogonal e) (q - p) hdiff_mem
    have hp_orth : ⟪e - p, q - p⟫_ℝ = 0 := horth (q - p) hdiff_mem
    exact sub_eq_zero.mp <| inner_self_eq_zero (𝕜 := ℝ).mp <| by
      calc ⟪q - p, q - p⟫_ℝ = ⟪(e - p) - (e - q), q - p⟫_ℝ := by
            congr 1; abel
        _ = 0 := by rw [inner_sub_left, hp_orth, hq_orth, sub_self]
  rw [hproj_eq, hU_iso w, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwk : w.ofLp k = U i k := by
    simp [w, e, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Real.norm_eq_abs, sq_abs, hwk]

/-- **Orthonormal-basis characterization of `Matrix.incoherence`**. -/
theorem incoherence_eq_max_sum_sq_of_orthonormal {n₁ n₂ r : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hr_eq : X.rank = r) (hr : 1 ≤ r)
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hrangeU : LinearMap.range U.toEuclideanLin = LinearMap.range X.toEuclideanLin)
    (hrangeV : LinearMap.range V.toEuclideanLin = LinearMap.range Xᵀ.toEuclideanLin)
    (hn₁ : (Finset.univ : Finset (Fin n₁)).Nonempty)
    (hn₂ : (Finset.univ : Finset (Fin n₂)).Nonempty) :
    X.incoherence =
      max
        (Finset.univ.sup' hn₁ fun i : Fin n₁ ↦ ((n₁ : ℝ) / (r : ℝ)) * ∑ k : Fin r, U i k ^ 2)
        (Finset.univ.sup' hn₂ fun j : Fin n₂ ↦ ((n₂ : ℝ) / (r : ℝ)) * ∑ k : Fin r, V j k ^ 2) := by
  have hr0 : X.rank ≠ 0 := by omega
  rw [incoherence_def, dite_eq_right_of_eq_false (eq_false hr0)]
  congr 1
  · exact Finset.sup'_congr hn₁ rfl fun i _ ↦ by
      rw [hr_eq, norm_starProjection_single_sq_eq_sum_sq hU hrangeU i]
  · exact Finset.sup'_congr hn₂ rfl fun j _ ↦ by
      rw [hr_eq, norm_starProjection_single_sq_eq_sum_sq hV hrangeV j]

/-- `iSup` version of the orthonormal-basis characterization of `Matrix.incoherence`. -/
theorem incoherence_eq_max_iSup_sum_sq_of_orthonormal {n₁ n₂ r : ℕ}
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hr_eq : X.rank = r) (hr : 1 ≤ r)
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hrangeU : LinearMap.range U.toEuclideanLin = LinearMap.range X.toEuclideanLin)
    (hrangeV : LinearMap.range V.toEuclideanLin = LinearMap.range Xᵀ.toEuclideanLin) :
    X.incoherence =
      max
        (⨆ i : Fin n₁, ((n₁ : ℝ) / (r : ℝ)) * ∑ k : Fin r, U i k ^ 2)
        (⨆ j : Fin n₂, ((n₂ : ℝ) / (r : ℝ)) * ∑ k : Fin r, V j k ^ 2) := by
  rw [incoherence_eq_max_iSup_of_rank_pos (hr_eq ▸ hr)]
  congr 1
  · exact iSup_congr fun i ↦ by rw [hr_eq, norm_starProjection_single_sq_eq_sum_sq hU hrangeU i]
  · exact iSup_congr fun j ↦ by rw [hr_eq, norm_starProjection_single_sq_eq_sum_sq hV hrangeV j]

private lemma range_eq_of_svd_pos {p q r : ℕ} {X : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {V : Matrix (Fin q) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k) (hX : X = U * Matrix.diagonal σ * Vᵀ) :
    LinearMap.range U.toEuclideanLin = LinearMap.range X.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    have hmul : X * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) = U := by
      rw [hX]
      calc U * Matrix.diagonal σ * Vᵀ * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹))
          = U * (Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
        _ = U := by
              rw [Matrix.diagonal_mul_diagonal,
                show (fun k : Fin r ↦ σ k * (σ k)⁻¹) = fun _ ↦ 1 from
                  funext fun k ↦ mul_inv_cancel₀ (hσ k).ne', Matrix.diagonal_one, Matrix.mul_one]
    refine ⟨(V * Matrix.diagonal (fun k ↦ (σ k)⁻¹)).toEuclideanLin w, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), hmul]
  · rintro _ ⟨y, rfl⟩; rw [hX]
    refine ⟨(Matrix.diagonal σ * Vᵀ).toEuclideanLin y, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), Matrix.mul_assoc]

/-- Every matrix `X : Matrix (Fin n₁) (Fin n₂) ℝ` with `1 ≤ X.rank` satisfies
`1 ≤ X.incoherence`. -/
theorem one_le_incoherence {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hr : 1 ≤ X.rank) :
    1 ≤ X.incoherence := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_compactSVD_pos X
  have hr0 : X.rank ≠ 0 := by omega
  have hn₁ := univ_nonempty_height_of_rank_ne_zero hr0
  have hn₂ := univ_nonempty_width_of_rank_ne_zero hr0
  have hXtr : Xᵀ = V * Matrix.diagonal σ * Uᵀ := by
    have htr := congrArg Matrix.transpose hX
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose] at htr
    simpa only [Matrix.mul_assoc] using htr
  rw [incoherence_eq_max_sum_sq_of_orthonormal rfl hr hU hV (range_eq_of_svd_pos hV hσ hX)
    (range_eq_of_svd_pos hU hσ hXtr) hn₁ hn₂]
  set M := Finset.univ.sup' hn₁ fun i : Fin n₁ ↦
    ((n₁ : ℝ) / (X.rank : ℝ)) * ∑ k : Fin X.rank, U i k ^ 2
  suffices hM : 1 ≤ M from hM.trans (le_max_left _ _)
  have hr_pos : (0 : ℝ) < (X.rank : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hn₁ with ⟨i_wit, _⟩
  have hn₁_rpos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr i_wit.pos
  have hsum_U : ∑ i : Fin n₁, ∑ k : Fin X.rank, U i k ^ 2 = (X.rank : ℝ) := by
    rw [Finset.sum_comm]
    have hcol (k : Fin X.rank) : ∑ i : Fin n₁, U i k ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
        congrFun (congrFun hU k) k
    simp_rw [hcol]; simp
  have hle_i (i : Fin n₁) : ∑ k : Fin X.rank, U i k ^ 2 ≤ ((X.rank : ℝ) / (n₁ : ℝ)) * M := by
    have hi : ((n₁ : ℝ) / (X.rank : ℝ)) * ∑ k : Fin X.rank, U i k ^ 2 ≤ M :=
      Finset.le_sup' (f := fun i : Fin n₁ ↦
        ((n₁ : ℝ) / (X.rank : ℝ)) * ∑ k : Fin X.rank, U i k ^ 2) (Finset.mem_univ i)
    calc ∑ k : Fin X.rank, U i k ^ 2
        = ((X.rank : ℝ) / (n₁ : ℝ)) *
            (((n₁ : ℝ) / (X.rank : ℝ)) * ∑ k : Fin X.rank, U i k ^ 2) := by
          field_simp [hr_pos.ne', hn₁_rpos.ne']
      _ ≤ ((X.rank : ℝ) / (n₁ : ℝ)) * M :=
          mul_le_mul_of_nonneg_left hi (div_nonneg hr_pos.le hn₁_rpos.le)
  have hsum_le : (X.rank : ℝ) ≤ (X.rank : ℝ) * M := by
    calc (X.rank : ℝ) = ∑ i : Fin n₁, ∑ k : Fin X.rank, U i k ^ 2 := hsum_U.symm
      _ ≤ ∑ _ : Fin n₁, ((X.rank : ℝ) / (n₁ : ℝ)) * M := Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = (X.rank : ℝ) * M := by simp; field_simp [hn₁_rpos.ne']
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hsum_le) hr_pos

/-- Every matrix `X : Matrix (Fin n₁) (Fin n₂) ℝ` with `1 ≤ X.rank` satisfies
`X.incoherence ≤ max n₁ n₂ / X.rank`. -/
theorem incoherence_le_max_div_rank {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hr : 1 ≤ X.rank) :
    X.incoherence ≤ ((max n₁ n₂ : ℕ) : ℝ) / (X.rank : ℝ) := by
  have hr0 : X.rank ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (X.rank : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [incoherence_def, dite_eq_right_of_eq_false (eq_false hr0)]
  have hproj_le {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
      ‖(W.starProjection (EuclideanSpace.single i 1) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ 1 := by
    have h1 : ‖(W.starProjection (EuclideanSpace.single i 1) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
      ((W.starProjection.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) W.starProjection_norm_le)).trans_eq (by simp)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (one_pow 2)
  refine max_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · exact (mul_le_mul_of_nonneg_left (hproj_le _ i) (by positivity)).trans
      ((mul_one _).le.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (le_max_left n₁ n₂)) hr_pos.le))
  · exact (mul_le_mul_of_nonneg_left (hproj_le _ j) (by positivity)).trans
      ((mul_one _).le.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (le_max_right n₁ n₂)) hr_pos.le))

/-- **Identity-matrix benchmark**: for `1 ≤ n`, `(1 : Matrix (Fin n) (Fin n) ℝ).incoherence = 1`. -/
theorem incoherence_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).incoherence = 1 := by
  have hrank : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by simp
  have hr1 : 1 ≤ (1 : Matrix (Fin n) (Fin n) ℝ).rank := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ (one_le_incoherence hr1)
  exact (incoherence_le_max_div_rank hr1).trans_eq (by rw [max_self, hrank, div_self hn_pos.ne'])

/-- **Coordinate-basis benchmark**: for any `(i₀, j₀)` and `c ≠ 0`, `Matrix.single i₀ j₀ c` has
maximal incoherence `max n₁ n₂`. -/
theorem incoherence_single {n₁ n₂ : ℕ} (i₀ : Fin n₁) (j₀ : Fin n₂) {c : ℝ} (hc : c ≠ 0) :
    (Matrix.single i₀ j₀ c).incoherence = ((max n₁ n₂ : ℕ) : ℝ) := by
  let E : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ c
  let sgn : ℝ := if 0 ≤ c then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by simp only [sgn]; split_ifs <;> ring
  have hsgn_abs : sgn * |c| = c := by
    simp only [sgn]; rcases le_or_gt 0 c with hpos | hneg
    · simp [hpos, abs_of_nonneg hpos]
    · simp [not_le.mpr hneg, abs_of_neg hneg]
  let U' : Matrix (Fin n₁) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = i₀ then sgn else 0
  let V : Matrix (Fin n₂) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = j₀ then 1 else 0
  have hU' : U'ᵀ * U' = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [U', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp [hsgn_sq]
  have hV : Vᵀ * V = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  have hE_eq : E = U' * Matrix.diagonal (fun _ : Fin 1 ↦ |c|) * Vᵀ := by
    ext i j
    simp only [E, U', V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.single_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀
    · subst hi hj; simp [hsgn_abs]
    · simp [hi, hj, Ne.symm hj]
    · simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]
  have hEtr_eq : Eᵀ = V * Matrix.diagonal (fun _ : Fin 1 ↦ |c|) * U'ᵀ := by
    have htr := congrArg Matrix.transpose hE_eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose] at htr
    simpa only [Matrix.mul_assoc] using htr
  have hrangeU' := range_eq_of_svd_pos hV (fun _ ↦ abs_pos.mpr hc) hE_eq
  have hrangeV := range_eq_of_svd_pos hU' (fun _ ↦ abs_pos.mpr hc) hEtr_eq
  have hrank : E.rank = 1 := by
    rw [E.rank_eq_finrank_range_toEuclideanLin, ← hrangeU']
    have hinj : Function.Injective U'.toEuclideanLin := fun x y hxy ↦ by
      have h1 : (U'ᵀ * U').toEuclideanLin x = (U'ᵀ * U').toEuclideanLin y := by
        rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply,
          LinearMap.comp_apply, hxy]
      simpa [hU', Matrix.toLpLin_one] using h1
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
  have hn₁ : (Finset.univ : Finset (Fin n₁)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hn₂ : (Finset.univ : Finset (Fin n₂)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  refine le_antisymm (by simpa [hrank] using incoherence_le_max_div_rank (X := E) (by omega)) ?_
  rw [incoherence_eq_max_sum_sq_of_orthonormal hrank le_rfl hU' hV hrangeU' hrangeV hn₁ hn₂,
    Nat.cast_max]
  refine max_le_max ?_ ?_
  · refine le_trans (le_of_eq (by simp [U', sq, hsgn_sq])) <|
      Finset.le_sup' (s := (Finset.univ : Finset (Fin n₁)))
        (f := fun i : Fin n₁ ↦ ((n₁ : ℝ) / ((1 : ℕ) : ℝ)) * ∑ k : Fin 1, U' i k ^ 2)
        (Finset.mem_univ i₀)
  · refine le_trans (le_of_eq (by simp [V])) <|
      Finset.le_sup' (s := (Finset.univ : Finset (Fin n₂)))
        (f := fun j : Fin n₂ ↦ ((n₂ : ℝ) / ((1 : ℕ) : ℝ)) * ∑ k : Fin 1, V j k ^ 2)
        (Finset.mem_univ j₀)

@[simp]
theorem incoherence_single_zero {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] :
    (Matrix.single (0 : Fin n₁) (0 : Fin n₂) (1 : ℝ)).incoherence = ((max n₁ n₂ : ℕ) : ℝ) :=
  incoherence_single 0 0 one_ne_zero

end MatrixIncoherence

end Matrix

namespace Optimization

open Matrix

/-! ### 3. Phase Retrieval Lifting, `PhaseLift`, `PhaseCut` & Deterministic RIP Recovery -/

section PhaseLiftDeterministic

/-- Trace inner product of two rank-one Hermitian outer products: `⟨x x*, y y*⟩ = ‖⟪x, y⟫_ℂ‖²`. -/
theorem hermTraceInner_outerSelf {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    Matrix.hermTraceInner (HermFrobenius.outerSelf x).toMatrix
      (HermFrobenius.outerSelf y).toMatrix = ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [hermTraceInner_def, ← HermFrobenius.inner_eq_re_trace_mul, HermFrobenius.inner_outerSelf_eq,
    HermFrobenius.toMatrix_outerSelf]
  have hvec : star y.ofLp ⬝ᵥ (Matrix.vecMulVec x.ofLp (star x.ofLp) *ᵥ y.ofLp) =
      star ⟪x, y⟫_ℂ * ⟪x, y⟫_ℂ := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
      PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, map_sum, map_mul,
      Complex.conj_conj, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Phase retrieval lifting identity**: `‖⟪x, v_k⟫_ℂ‖ = ‖⟪x_s, v_k⟫_ℂ‖` iff
`⟨x x*, v_k v_k*⟩ = ‖⟪x_s, v_k⟫_ℂ‖²`. -/
theorem norm_inner_eq_iff_hermTraceInner_outerSelf_eq_sq {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (x x_s : EuclideanSpace ℂ (Fin n)) (k : Fin m) :
    ‖⟪x, v k⟫_ℂ‖ = ‖⟪x_s, v k⟫_ℂ‖ ↔
      Matrix.hermTraceInner (HermFrobenius.outerSelf x).toMatrix
        (HermFrobenius.outerSelf (v k)).toMatrix = ‖⟪x_s, v k⟫_ℂ‖ ^ 2 := by
  rw [hermTraceInner_outerSelf, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- **Rank-at-most-one PSD lifting**: `X : Matrix (Fin n) (Fin n) ℂ` satisfies
`X.PosSemidef ∧ X.rank ≤ 1` iff `X = (HermFrobenius.outerSelf x).toMatrix`. -/
theorem posSemidef_and_rank_le_one_iff_exists_outerSelf {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    X.PosSemidef ∧ X.rank ≤ 1 ↔
      ∃ x : EuclideanSpace ℂ (Fin n), X = (HermFrobenius.outerSelf x).toMatrix := by
  have hgram : X.PosSemidef ∧ X.rank ≤ Fintype.card (Fin 1) ↔
      ∃ A : Matrix (Fin 1) (Fin n) ℂ, X = Aᴴ * A :=
    Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self
  rw [Fintype.card_fin] at hgram; rw [hgram]
  exact ⟨fun ⟨A, hA⟩ ↦ ⟨WithLp.toLp 2 fun i ↦ star (A 0 i), by
      subst hA; ext i j
      simp [HermFrobenius.toMatrix_outerSelf, Matrix.mul_apply, Matrix.vecMulVec_apply]⟩,
    fun ⟨x, hx⟩ ↦ ⟨Matrix.of fun _ i ↦ star (x.ofLp i), by
      subst hx; ext i j
      simp [HermFrobenius.toMatrix_outerSelf, Matrix.mul_apply, Matrix.vecMulVec_apply]⟩⟩

/-- **Rank-one PSD lifting**: `X.PosSemidef ∧ X.rank = 1` iff `X = x x*` for some `x ≠ 0`. -/
theorem posSemidef_and_rank_eq_one_iff_exists_ne_zero_outerSelf {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    X.PosSemidef ∧ X.rank = 1 ↔
      ∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0 ∧ X = (HermFrobenius.outerSelf x).toMatrix := by
  have h0_iff (Z : Matrix (Fin n) (Fin n) ℂ) : Z.rank = 0 ↔ Z = 0 := by
    rw [Z.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
  constructor
  · rintro ⟨hpsd, hrk⟩
    obtain ⟨x, hX⟩ := posSemidef_and_rank_le_one_iff_exists_outerSelf.mp ⟨hpsd, hrk.le⟩
    refine ⟨x, fun h0 ↦ ?_, hX⟩
    rw [hX, h0, HermFrobenius.outerSelf_eq_zero_iff.mpr rfl, map_zero, Matrix.rank_zero] at hrk
    exact zero_ne_one hrk
  · rintro ⟨x, hx, hX⟩; subst hX
    obtain ⟨hpsd, hle⟩ := posSemidef_and_rank_le_one_iff_exists_outerSelf.mpr ⟨x, rfl⟩
    have hne : (HermFrobenius.outerSelf x).toMatrix ≠ 0 := by
      rwa [ne_eq, HermFrobenius.toMatrix_eq_zero_iff, HermFrobenius.outerSelf_eq_zero_iff]
    have hrk_ne : (HermFrobenius.outerSelf x).toMatrix.rank ≠ 0 := (h0_iff _).not.mpr hne
    exact ⟨hpsd, by omega⟩

/-- The `PhaseLift` linear measurement operator `X ↦ (⟨X, v_k v_k*⟩)_{k < m}`. -/
def phaseLiftOp {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) : Fin m → ℝ :=
  fun k ↦ Matrix.hermTraceInner X (HermFrobenius.outerSelf (v k)).toMatrix

theorem phaseLiftOp_def {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    phaseLiftOp v X =
      fun k ↦ Matrix.hermTraceInner X (HermFrobenius.outerSelf (v k)).toMatrix := by rfl

@[simp, grind =]
theorem phaseLiftOp_apply {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) (k : Fin m) :
    phaseLiftOp v X k = Matrix.hermTraceInner X (HermFrobenius.outerSelf (v k)).toMatrix := by rfl

/-- The symmetrized `PhaseLift` measurement operator pairing `(2j, 2j + 1)`. -/
def phaseLiftSymmOp {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) : Fin (m / 2) → ℝ :=
  fun j ↦ phaseLiftOp v X ⟨2 * j.1, by omega⟩ - phaseLiftOp v X ⟨2 * j.1 + 1, by omega⟩

theorem phaseLiftSymmOp_def {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    phaseLiftSymmOp v X =
      fun j ↦ phaseLiftOp v X ⟨2 * j.1, by omega⟩ - phaseLiftOp v X ⟨2 * j.1 + 1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem phaseLiftSymmOp_apply {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) (j : Fin (m / 2)) :
    phaseLiftSymmOp v X j =
      phaseLiftOp v X ⟨2 * j.1, by omega⟩ - phaseLiftOp v X ⟨2 * j.1 + 1, by omega⟩ := by rfl

@[simp]
theorem phaseLiftSymmOp_zero {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) :
    phaseLiftSymmOp v 0 = 0 := by ext j; simp

theorem phaseLiftSymmOp_add {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    phaseLiftSymmOp v (X + Y) = phaseLiftSymmOp v X + phaseLiftSymmOp v Y := by
  ext j; simp [Pi.add_apply]; ring

theorem phaseLiftSymmOp_sub {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    phaseLiftSymmOp v (X - Y) = phaseLiftSymmOp v X - phaseLiftSymmOp v Y := by
  ext j; simp [Pi.sub_apply]; ring

theorem phaseLiftSymmOp_smul {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (c : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    phaseLiftSymmOp v (c • X) = c • phaseLiftSymmOp v X := by
  ext j; simp [Pi.smul_apply, mul_sub]

theorem phaseLiftSymmOp_sum {ι : Type*} {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    phaseLiftSymmOp v (∑ i ∈ s, f i) = ∑ i ∈ s, phaseLiftSymmOp v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, phaseLiftSymmOp_add, ih, Finset.sum_insert ha]

/-- **Rank-`r` `ℓ¹` Restricted Isometry Property** (`HasPhaseLiftRIP`) for `phaseLiftSymmOp`. -/
def HasPhaseLiftRIP {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (r : ℕ) (d D : ℝ) : Prop :=
  ∀ (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian), X.rank ≤ r →
    d * ‖HermFrobenius.ofIsHermitian X hX‖ ≤
      (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j| ∧
    (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j| ≤
      D * ‖HermFrobenius.ofIsHermitian X hX‖

theorem hasPhaseLiftRIP_def {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (r : ℕ) (d D : ℝ) :
    HasPhaseLiftRIP v r d D ↔
      ∀ (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian), X.rank ≤ r →
        d * ‖HermFrobenius.ofIsHermitian X hX‖ ≤
          (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j| ∧
        (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j| ≤
          D * ‖HermFrobenius.ofIsHermitian X hX‖ := by rfl

@[simp, grind =]
theorem hasPhaseLiftRIP_iff {m n : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin n)}
    {r : ℕ} {d D : ℝ} :
    HasPhaseLiftRIP v r d D ↔
      ∀ (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian), X.rank ≤ r →
        d * ‖HermFrobenius.ofIsHermitian X hX‖ ≤
          (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j| ∧
        (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j| ≤
          D * ‖HermFrobenius.ofIsHermitian X hX‖ := by rfl

private lemma rank_sum_le_card_of_rank_le_one {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ) (hf : ∀ i ∈ s, (f i).rank ≤ 1) :
    (∑ i ∈ s, f i).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (Matrix.rank_add_le _ _).trans (by omega)

private lemma norm_sum_smul_outerSelf_sq {ι : Type*} {n : ℕ} (s : Finset ι)
    {w : ι → EuclideanSpace ℂ (Fin n)} (hw : Orthonormal ℂ w) (σ : ι → ℝ) :
    ‖∑ i ∈ s, σ i • HermFrobenius.outerSelf (w i)‖ ^ 2 = ∑ i ∈ s, σ i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, HermFrobenius.inner_eq_re_trace_mul,
      ← hermTraceInner_def, hermTraceInner_outerSelf, (orthonormal_iff_ite.mp hw i i),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_one, one_pow, mul_one, sq]
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, HermFrobenius.inner_eq_re_trace_mul,
      ← hermTraceInner_def, hermTraceInner_outerSelf, (orthonormal_iff_ite.mp hw i j),
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, norm_zero]; ring
  · intro his; exact absurd hi his

private lemma hermitian_eq_sum_eigenvalues_outerSelf {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A = ∑ k : Fin n, hA.eigenvalues k •
      (HermFrobenius.outerSelf (hA.eigenvectorBasis k)).toMatrix := by
  ext p q
  rw [hA.apply_eq_sum_eigenvalues, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.real_smul, hA.eigenvectorUnitary_apply, hA.eigenvectorUnitary_apply, mul_assoc]; rfl

/-- **Deterministic `PhaseLift` RIP recovery**: if `HasPhaseLiftRIP v r d D` holds with
`0 < d`, `0 < D`, and `4 * D ^ 2 / d ^ 2 + 2 < r`, then for every signal `x_s` and every
Hermitian `H` with `Re(Tr(H)) ≤ 0`, `phaseLiftSymmOp v H = 0`, and `x_s x_s* + H ⪰ 0`, `H = 0`. -/
theorem eq_zero_of_hasPhaseLiftRIP {m n r : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin n)}
    {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (hr : 4 * D ^ 2 / d ^ 2 + 2 < (r : ℝ))
    (hrip : HasPhaseLiftRIP v r d D) (x_s : EuclideanSpace ℂ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (htr : (H.trace).re ≤ 0) (hker : phaseLiftSymmOp v H = 0)
    (hpsd : ((HermFrobenius.outerSelf x_s).toMatrix + H).PosSemidef) :
    H = 0 := by
  rcases eq_or_ne x_s 0 with rfl | hxs
  · rw [HermFrobenius.outerSelf_eq_zero_iff.mpr rfl, map_zero, zero_add] at hpsd
    have htr_sum : H.trace = ∑ i : Fin n, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    have hre_sum : (H.trace).re = ∑ i : Fin n, hH.eigenvalues i := by
      rw [htr_sum, Complex.re_sum]; simp
    have hall0 : ∀ i : Fin n, hH.eigenvalues i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpsd.eigenvalues_nonneg j).mp
        (le_antisymm (hre_sum ▸ htr) (Finset.sum_nonneg fun j _ ↦ hpsd.eigenvalues_nonneg j))
        i (Finset.mem_univ i)
    exact hpsd.trace_eq_zero_iff.mp (by simp [htr_sum, hall0])
  have hxs_pos : 0 < ‖x_s‖ := norm_pos_iff.mpr hxs
  let u : EuclideanSpace ℂ (Fin n) := (‖x_s‖⁻¹ : ℝ) • x_s
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxs_pos.le), inv_mul_cancel₀ hxs_pos.ne']
  let P : Matrix (Fin n) (Fin n) ℂ := (HermFrobenius.outerSelf u).toMatrix
  have hPH : P.IsHermitian := (HermFrobenius.outerSelf u).isHermitian_toMatrix
  have hPP : P * P = P := by
    ext i j
    simp only [P, HermFrobenius.toMatrix_outerSelf, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    have huu : ∑ k : Fin n, star (u.ofLp k) * u.ofLp k = 1 := by
      have h1 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
      rw [PiLp.inner_apply] at h1
      exact (Finset.sum_congr rfl fun k _ ↦ mul_comm (star (u.ofLp k)) (u.ofLp k)).trans h1
    calc ∑ k : Fin n, u.ofLp i * star (u.ofLp k) * (u.ofLp k * star (u.ofLp j))
        = u.ofLp i * star (u.ofLp j) * ∑ k : Fin n, star (u.ofLp k) * u.ofLp k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = u.ofLp i * star (u.ofLp j) := by rw [huu, mul_one]
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - P
  have hQH : Q.IsHermitian := Matrix.isHermitian_one.sub hPH
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hPP]
  have hxs_eq : (HermFrobenius.outerSelf x_s).toMatrix = (‖x_s‖ ^ 2 : ℝ) • P := by
    have hux : x_s = ‖x_s‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxs_pos.ne']
    ext i j
    simp only [P, HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]
    conv_lhs => rw [hux]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def,
      Complex.conj_ofReal]; ring
  let H_perp : Matrix (Fin n) (Fin n) ℂ := Q * H * Q
  let H_T : Matrix (Fin n) (Fin n) ℂ := P * H + Q * H * P
  have hH_decomp : H = H_T + H_perp := by simp only [H_T, H_perp, Q]; noncomm_ring
  have hHp_psd : H_perp.PosSemidef := by
    have hQxs : Q * ((HermFrobenius.outerSelf x_s).toMatrix + H) * Q = H_perp := by
      rw [Matrix.mul_add, Matrix.add_mul, hxs_eq, Matrix.mul_smul, Matrix.smul_mul, hQP,
        Matrix.zero_mul, smul_zero, zero_add]
    rw [← hQxs]; nth_rw 1 [← hQH.eq]; exact hpsd.conjTranspose_mul_mul_same Q
  have hHpH : H_perp.IsHermitian := hHp_psd.isHermitian
  have hHTH : H_T.IsHermitian := eq_sub_of_add_eq hH_decomp.symm ▸ hH.sub hHpH
  have hPrk : P.rank ≤ 1 := (posSemidef_and_rank_le_one_iff_exists_outerSelf.mpr ⟨u, rfl⟩).2
  have hHTrk : H_T.rank ≤ 2 :=
    (Matrix.rank_add_le _ _).trans
      ((add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)).trans (by omega))
  have hHT_tr_le : |(H_T.trace).re| ≤ ‖HermFrobenius.ofIsHermitian H_T hHTH‖ := by
    have hHTP : H_T * P = H * P := by
      calc (P * H + Q * H * P) * P = P * H * P + Q * H * (P * P) := by noncomm_ring
        _ = (P + Q) * H * P := by rw [hPP]; noncomm_ring
        _ = H * P := by simp [Q]
    have htr_eq : H_T.trace = (H_T * P).trace := by
      rw [hHTP, Matrix.trace_add, Matrix.trace_mul_comm P H, Matrix.trace_mul_cycle Q H P, hPQ,
        Matrix.zero_mul, Matrix.trace_zero, add_zero]
    have hnorm_u : ‖HermFrobenius.outerSelf u‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        rw [HermFrobenius.norm_sq_eq_re_trace_sq, ← hermTraceInner_def, hermTraceInner_outerSelf,
          inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    have hinner : ((H_T * P).trace).re =
        inner ℝ (HermFrobenius.ofIsHermitian H_T hHTH) (HermFrobenius.outerSelf u) := by
      rw [HermFrobenius.inner_eq_re_trace_mul]; rfl
    rw [htr_eq, hinner]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm_u, mul_one])
  have hHp_tr_le : (H_perp.trace).re ≤ ‖HermFrobenius.ofIsHermitian H_T hHTH‖ := by
    have hsum_tr : (H.trace).re = (H_T.trace).re + (H_perp.trace).re := by
      conv_lhs => rw [hH_decomp]; rw [Matrix.trace_add, Complex.add_re]
    linarith [neg_le_abs (H_T.trace).re, hHT_tr_le]
  have hr_gt2 : (2 : ℝ) < (r : ℝ) := by linarith [show 0 < 4 * D ^ 2 / d ^ 2 by positivity]
  have hr3 : 3 ≤ r := by exact_mod_cast (show 2 < r by exact_mod_cast hr_gt2)
  set s : ℕ := r - 2
  have hs1 : 1 ≤ s := by omega
  have hrs : r = s + 2 := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hDs_lt : D / Real.sqrt s < d := by
    have hrsR : (r : ℝ) = (s : ℝ) + 2 := by exact_mod_cast hrs
    have hmul := (div_lt_iff₀ (pow_pos hd 2)).mp (by linarith : 4 * D ^ 2 / d ^ 2 < (s : ℝ))
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hs_pos)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hs_pos.le]; nlinarith [pow_pos hD 2]
  let e₀ : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let e₁ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Fin n → ℝ := fun i ↦ hHpH.eigenvalues₀ (e₀ i)
  let w : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ hHpH.eigenvectorBasis (e₁ (e₀ i))
  have hσ_anti : Antitone σ := fun _ _ hij ↦ hHpH.eigenvalues₀_antitone (by simpa [e₀] using hij)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ hHp_psd.eigenvalues₀_nonneg (e₀ i)
  have hw_orth : Orthonormal ℂ w :=
    hHpH.eigenvectorBasis.orthonormal.comp _ (e₀.trans e₁).injective
  have hσ_eig (i : Fin n) : hHpH.eigenvalues (e₁ (e₀ i)) = σ i :=
    hHpH.eigenvalues_apply_equivOfCardEq (e₀ i)
  have hHp_eq : HermFrobenius.ofIsHermitian H_perp hHpH =
      ∑ i : Fin n, σ i • HermFrobenius.outerSelf (w i) := by
    apply HermFrobenius.toMatrix_injective
    rw [HermFrobenius.toMatrix_ofIsHermitian, map_sum, hermitian_eq_sum_eigenvalues_outerSelf hHpH]
    conv_lhs => rw [← (e₀.trans e₁).sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Equiv.trans_apply, hσ_eig i]
      rfl
  have hHp_tr_eq : ∑ i : Fin n, σ i = (H_perp.trace).re := by
    rw [hHpH.trace_eq_sum_eigenvalues, Complex.re_sum]
    conv_rhs => rw [← (e₀.trans e₁).sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.trans_apply, hσ_eig i]; simp
  have horth_i (i : Fin n) :
      inner ℝ (HermFrobenius.ofIsHermitian H_T hHTH)
        (σ i • HermFrobenius.outerSelf (w i)) = 0 := by
    rw [real_inner_smul_right]
    rcases eq_or_ne (σ i) 0 with h0 | hne
    · simp [h0]
    · have hPw : P *ᵥ (w i).ofLp = 0 := by
        have heig : H_perp *ᵥ (w i).ofLp = (σ i : ℂ) • (w i).ofLp := by
          simpa [w, hσ_eig, Complex.real_smul] using hHpH.mulVec_eigenvectorBasis (e₁ (e₀ i))
        have hPHp : P * H_perp = 0 := by
          simp only [H_perp]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ,
            Matrix.zero_mul, Matrix.zero_mul]
        have hmul0 : (σ i : ℂ) • (P *ᵥ (w i).ofLp) = 0 := by
          rw [← Matrix.mulVec_smul, ← heig, Matrix.mulVec_mulVec, hPHp, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp hmul0).resolve_left (Complex.ofReal_ne_zero.mpr hne)
      rw [HermFrobenius.inner_outerSelf_eq, HermFrobenius.toMatrix_ofIsHermitian]
      have hHTw : star (w i).ofLp ⬝ᵥ (H_T *ᵥ (w i).ofLp) = 0 := by
        simp only [H_T, Matrix.add_mulVec, dotProduct_add]
        have h1 : star (w i).ofLp ⬝ᵥ ((P * H) *ᵥ (w i).ofLp) = 0 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hPH.eq,
            ← Matrix.star_mulVec, hPw, star_zero, zero_dotProduct]
        have h2 : (Q * H * P) *ᵥ (w i).ofLp = 0 := by
          rw [← Matrix.mulVec_mulVec (w i).ofLp (Q * H) P, hPw, Matrix.mulVec_zero]
        rw [h1, h2, dotProduct_zero, add_zero]
      simp [hHTw]
  let S : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter (fun i : Fin n ↦ i.1 / s = k)
  let B : ℕ → HermFrobenius (Fin n) := fun k ↦ ∑ i ∈ S k, σ i • HermFrobenius.outerSelf (w i)
  have hS_card (k : ℕ) : (S k).card ≤ s := by
    let f : {i : Fin n // i ∈ S k} → Fin s := fun i ↦ ⟨i.1.1 % s, Nat.mod_lt _ (by omega)⟩
    have hf : Function.Injective f := by
      rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h
      have hmod : i₁.1 % s = i₂.1 % s := congrArg Fin.val h
      have hd₁ := (Finset.mem_filter.mp hi₁).2; have hd₂ := (Finset.mem_filter.mp hi₂).2
      have h1 := Nat.div_add_mod i₁.1 s; have h2 := Nat.div_add_mod i₂.1 s
      rw [hd₁, hmod] at h1; rw [hd₂] at h2
      exact Subtype.ext (Fin.ext (h1.symm.trans h2))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hB_rk (k : ℕ) : (B k).toMatrix.rank ≤ s := by
    rw [show (B k).toMatrix = ∑ i ∈ S k, σ i • (HermFrobenius.outerSelf (w i)).toMatrix from by
      simp [B, map_sum]]
    refine (rank_sum_le_card_of_rank_le_one (S k) _ fun i _ ↦ ?_).trans (hS_card k)
    refine (posSemidef_and_rank_le_one_iff_exists_outerSelf.mpr ⟨Real.sqrt (σ i) • w i, ?_⟩).2
    ext p q
    simp only [Matrix.smul_apply, HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
      Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    calc (σ i : ℂ) * ((w i).ofLp p * (starRingEnd ℂ) ((w i).ofLp q))
        = (((Real.sqrt (σ i)) ^ 2 : ℝ) : ℂ) * ((w i).ofLp p * (starRingEnd ℂ) ((w i).ofLp q)) := by
          rw [Real.sq_sqrt (hσ_nonneg i)]
      _ = ↑(Real.sqrt (σ i)) * (w i).ofLp p *
            ((starRingEnd ℂ) ((w i).ofLp q) * ↑(Real.sqrt (σ i))) := by
          rw [Complex.ofReal_pow, sq]
          calc (↑(Real.sqrt (σ i)) * ↑(Real.sqrt (σ i))) *
                ((w i).ofLp p * (starRingEnd ℂ) ((w i).ofLp q))
              = ↑(Real.sqrt (σ i)) * (↑(Real.sqrt (σ i)) *
                  ((w i).ofLp p * (starRingEnd ℂ) ((w i).ofLp q))) := by rw [mul_assoc]
            _ = ↑(Real.sqrt (σ i)) * (((w i).ofLp p * (starRingEnd ℂ) ((w i).ofLp q)) *
                  ↑(Real.sqrt (σ i))) := by congr 1; exact mul_comm _ _
            _ = ↑(Real.sqrt (σ i)) * (w i).ofLp p *
                  ((starRingEnd ℂ) ((w i).ofLp q) * ↑(Real.sqrt (σ i))) := by
                simp only [mul_assoc]
  have hpart : (Finset.range (n + 1)).biUnion S = Finset.univ := by
    ext i; simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i.1 / s, (Nat.div_le_self _ _).trans_lt (by omega), rfl⟩⟩
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint S := fun _ _ _ _ hk ↦
    Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
      hk ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hB_sum : ∑ k ∈ Finset.range (n + 1), B k = HermFrobenius.ofIsHermitian H_perp hHpH := by
    rw [hHp_eq]; simpa only [B, hpart] using (Finset.sum_biUnion hdisj).symm
  let H₀ : HermFrobenius (Fin n) := HermFrobenius.ofIsHermitian H_T hHTH + B 0
  have hH₀_rk : H₀.toMatrix.rank ≤ r := by
    rw [map_add, HermFrobenius.toMatrix_ofIsHermitian, hrs]
    exact (Matrix.rank_add_le _ _).trans (by linarith [hHTrk, hB_rk 0])
  have hHT_le_H₀ : ‖HermFrobenius.ofIsHermitian H_T hHTH‖ ≤ ‖H₀‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have horth0 : inner ℝ (HermFrobenius.ofIsHermitian H_T hHTH) (B 0) = 0 := by
      simp only [B, inner_sum]; exact Finset.sum_eq_zero fun i _ ↦ horth_i i
    rw [norm_add_sq_real, horth0, mul_zero, add_zero]; linarith [sq_nonneg ‖B 0‖]
  have hB_tail (k : ℕ) (hk : 1 ≤ k) :
      ‖B k‖ ≤ (1 / Real.sqrt s) * ∑ j ∈ S (k - 1), σ j := by
    rcases (S k).eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
    · simp only [B, hemp, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hσ_nonneg j)
    · have hi₀_div : i₀.1 / s = k := (Finset.mem_filter.mp hi₀).2
      have hks_lt : k * s < n := by
        have := Nat.div_mul_le_self i₀.1 s; rw [hi₀_div] at this; linarith [i₀.2]
      have hcard_eq : (S (k - 1)).card = s := by
        refine le_antisymm (hS_card (k - 1)) ?_
        let g : Fin s → {j : Fin n // j ∈ S (k - 1)} := fun t ↦
          ⟨⟨(k - 1) * s + t.1, calc (k - 1) * s + t.1
              < (k - 1) * s + s := Nat.add_lt_add_left t.2 _
            _ = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
            _ < n := hks_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change ((k - 1) * s + t.1) / s = k - 1
              rw [mul_comm (k - 1) s, Nat.mul_add_div hs1, Nat.div_eq_of_lt t.2, add_zero]⟩⟩
        have hg : Function.Injective g := fun t₁ t₂ h ↦ by
          have hv := congrArg (fun x ↦ x.1.1) h; exact Fin.ext (by dsimp [g] at hv; omega)
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg
      have hσ_le (i : Fin n) (hi : i ∈ S k) :
          σ i ≤ (∑ j ∈ S (k - 1), σ j) / (s : ℝ) := by
        rw [le_div_iff₀ hs_pos]
        have hi_div : i.1 / s = k := (Finset.mem_filter.mp hi).2
        calc σ i * (s : ℝ) = ∑ _ ∈ S (k - 1), σ i := by simp [hcard_eq, mul_comm]
          _ ≤ ∑ j ∈ S (k - 1), σ j := Finset.sum_le_sum fun j hj ↦ by
              have hj_div : j.1 / s = k - 1 := (Finset.mem_filter.mp hj).2
              have hj_lt : j.1 < k * s := calc j.1
                  = s * (j.1 / s) + j.1 % s := (Nat.div_add_mod j.1 s).symm
                _ < s * (k - 1) + s := by
                    rw [hj_div]; exact Nat.add_lt_add_left (Nat.mod_lt j.1 hs1) _
                _ = k * s := by rw [mul_comm s (k - 1), ← Nat.add_one_mul, Nat.sub_add_cancel hk]
              have hi_ge : k * s ≤ i.1 := by
                have := Nat.div_mul_le_self i.1 s; rwa [hi_div] at this
              exact hσ_anti (Fin.mk_le_mk.mpr (by omega))
      have hsum_nonneg : 0 ≤ ∑ j ∈ S (k - 1), σ j := Finset.sum_nonneg fun j _ ↦ hσ_nonneg j
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_sum_smul_outerSelf_sq (S k) hw_orth σ]
      calc ∑ i ∈ S k, σ i ^ 2
          ≤ ∑ _ ∈ S k, ((∑ j ∈ S (k - 1), σ j) / (s : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (hσ_nonneg i) (hσ_le i hi) 2
        _ ≤ (s : ℝ) * ((∑ j ∈ S (k - 1), σ j) ^ 2 / (s : ℝ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul, div_pow]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hS_card k)) (by positivity)
        _ = ((1 / Real.sqrt s) * ∑ j ∈ S (k - 1), σ j) ^ 2 := by
            rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne']
  have htail_sum_le : ∑ k ∈ Finset.Ico 1 (n + 1), ‖B k‖ ≤ (1 / Real.sqrt s) * ‖H₀‖ := by
    calc ∑ k ∈ Finset.Ico 1 (n + 1), ‖B k‖
        ≤ (1 / Real.sqrt s) * ∑ k ∈ Finset.Ico 1 (n + 1), ∑ j ∈ S (k - 1), σ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k hk ↦ hB_tail k (Finset.mem_Ico.mp hk).1
      _ = (1 / Real.sqrt s) * ∑ l ∈ Finset.range n, ∑ j ∈ S l, σ j := by
          congr 1; refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro l hl; rw [Finset.mem_range] at hl
            exact ⟨l + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      _ ≤ (1 / Real.sqrt s) * ∑ l ∈ Finset.range (n + 1), ∑ j ∈ S l, σ j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ n)) fun _ _ _ ↦
              Finset.sum_nonneg fun j _ ↦ hσ_nonneg j) (by positivity)
      _ = (1 / Real.sqrt s) * ∑ i : Fin n, σ i := by
          rw [← Finset.sum_biUnion hdisj, hpart]
      _ ≤ (1 / Real.sqrt s) * ‖H₀‖ := by
          rw [hHp_tr_eq]
          exact mul_le_mul_of_nonneg_left (hHp_tr_le.trans hHT_le_H₀) (by positivity)
  have hH_full : HermFrobenius.ofIsHermitian H hH = H₀ + ∑ k ∈ Finset.Ico 1 (n + 1), B k := by
    apply HermFrobenius.toMatrix_injective
    rw [HermFrobenius.toMatrix_ofIsHermitian, map_add]
    have hsplit : ∑ k ∈ Finset.range (n + 1), B k = B 0 + ∑ k ∈ Finset.Ico 1 (n + 1), B k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hHp_mat := congrArg HermFrobenius.toMatrix (hB_sum.symm.trans hsplit)
    rw [HermFrobenius.toMatrix_ofIsHermitian, map_add] at hHp_mat
    simp only [H₀, map_add, HermFrobenius.toMatrix_ofIsHermitian]
    rw [add_assoc, ← hHp_mat, ← hH_decomp]
  have hH₀_symm : phaseLiftSymmOp v H₀.toMatrix =
      - ∑ k ∈ Finset.Ico 1 (n + 1), phaseLiftSymmOp v (B k).toMatrix := by
    have h1 := congrArg (phaseLiftSymmOp v) (congrArg HermFrobenius.toMatrix hH_full)
    rw [HermFrobenius.toMatrix_ofIsHermitian, map_add, map_sum, hker, phaseLiftSymmOp_add,
      phaseLiftSymmOp_sum] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have hA_H₀_le : (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v H₀.toMatrix j| ≤
      ∑ k ∈ Finset.Ico 1 (n + 1),
        (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v (B k).toMatrix j| := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    rw [hH₀_symm, Pi.neg_apply, abs_neg, Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
  have hrip_H₀ : d * ‖H₀‖ ≤
      (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v H₀.toMatrix j| := by
    simpa using (hrip H₀.toMatrix H₀.isHermitian_toMatrix hH₀_rk).1
  have hineq : d * ‖H₀‖ ≤ (D / Real.sqrt s) * ‖H₀‖ := by
    calc d * ‖H₀‖
        ≤ ∑ k ∈ Finset.Ico 1 (n + 1),
            (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v (B k).toMatrix j| :=
          hrip_H₀.trans hA_H₀_le
      _ ≤ ∑ k ∈ Finset.Ico 1 (n + 1), D * ‖B k‖ := Finset.sum_le_sum fun k _ ↦ by
          simpa using (hrip (B k).toMatrix (B k).isHermitian_toMatrix
            ((hB_rk k).trans (by omega))).2
      _ = D * ∑ k ∈ Finset.Ico 1 (n + 1), ‖B k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (D / Real.sqrt s) * ‖H₀‖ := by
          refine (mul_le_mul_of_nonneg_left htail_sum_le hD.le).trans_eq (by ring)
  have hH₀_norm0 : ‖H₀‖ = 0 :=
    le_antisymm (by nlinarith [hDs_lt, norm_nonneg H₀]) (norm_nonneg H₀)
  have htail_zero : ∑ k ∈ Finset.Ico 1 (n + 1), B k = 0 := by
    rw [hH₀_norm0, mul_zero] at htail_sum_le
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg (B k)).mp
      (le_antisymm htail_sum_le (Finset.sum_nonneg fun k _ ↦ norm_nonneg (B k)))
    exact Finset.sum_eq_zero fun k hk ↦ norm_eq_zero.mp (hall k hk)
  have hH_zero : HermFrobenius.ofIsHermitian H hH = 0 := by
    rw [hH_full, norm_eq_zero.mp hH₀_norm0, htail_zero, add_zero]
  simpa using congrArg HermFrobenius.toMatrix hH_zero

/-- Unique `PhaseLift` recovery under `HasPhaseLiftRIP`. -/
theorem eq_outerSelf_of_hasPhaseLiftRIP {m n r : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin n)}
    {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (hr : 4 * D ^ 2 / d ^ 2 + 2 < (r : ℝ))
    (hrip : HasPhaseLiftRIP v r d D) (x_s : EuclideanSpace ℂ (Fin n))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef)
    (hmeas : ∀ k : Fin m, phaseLiftOp v X k = ‖⟪x_s, v k⟫_ℂ‖ ^ 2)
    (htr : (X.trace).re ≤ ((HermFrobenius.outerSelf x_s).toMatrix.trace).re) :
    X = (HermFrobenius.outerSelf x_s).toMatrix := by
  let X_s := (HermFrobenius.outerSelf x_s).toMatrix
  let H := X - X_s
  have hH_op : phaseLiftOp v H = 0 := by
    ext k; simp only [H, X_s, phaseLiftOp_apply, Matrix.hermTraceInner_sub_left, Pi.zero_apply]
    rw [← phaseLiftOp_apply v X k, hmeas k, hermTraceInner_outerSelf, sub_self]
  have hH0 : H = 0 := eq_zero_of_hasPhaseLiftRIP hd hD hr hrip x_s
    (hX.isHermitian.sub (HermFrobenius.outerSelf x_s).isHermitian_toMatrix)
    (by simp only [H, Matrix.trace_sub, Complex.sub_re]; linarith)
    (by ext j; rw [phaseLiftSymmOp_apply, hH_op]; simp)
    (by simpa [H, X_s] using hX)
  exact sub_eq_zero.mp hH0

/-! ### 4. `PhaseCut` Hermitian Matrix & `WeakPhaseLift`–`PhaseCut` Algebraic Correspondence -/

/-- The measurement matrix `V = [v₁, …, vₘ]* : Matrix (Fin m) (Fin n) ℂ` with rows `star (v k)`. -/
def phaseMeasurementAdj {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun k j ↦ star ((v k).ofLp j)

theorem phaseMeasurementAdj_def {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) :
    phaseMeasurementAdj v = Matrix.of fun k j ↦ star ((v k).ofLp j) := by rfl

@[simp, grind =]
theorem phaseMeasurementAdj_apply {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (k : Fin m) (j : Fin n) :
    phaseMeasurementAdj v k j = star ((v k).ofLp j) := by rfl

/-- The `PhaseCut` Hermitian matrix `M = diag(b) * (1 - colProj V) * diag(b)`. -/
def phaseCutMatrix {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun k ↦ (b k : ℂ)) * (1 - Matrix.colProj (phaseMeasurementAdj v)) *
    Matrix.diagonal (fun k ↦ (b k : ℂ))

theorem phaseCutMatrix_def {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ) :
    phaseCutMatrix v b =
      Matrix.diagonal (fun k ↦ (b k : ℂ)) * (1 - Matrix.colProj (phaseMeasurementAdj v)) *
        Matrix.diagonal (fun k ↦ (b k : ℂ)) := by rfl

/-- `phaseCutMatrix v b` is positive semidefinite for every `v` and `b`. -/
theorem posSemidef_phaseCutMatrix {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (b : Fin m → ℝ) : (phaseCutMatrix v b).PosSemidef := by
  let Q : Matrix (Fin m) (Fin m) ℂ := 1 - Matrix.colProj (phaseMeasurementAdj v)
  have hQH : Q.IsHermitian := Matrix.isHermitian_one.sub (Matrix.isHermitian_colProj _)
  have hQQ : Qᴴ * Q = Q := by
    rw [hQH.eq]; simp [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.colProj_mul_self]
  have hQ_psd : Q.PosSemidef := hQQ ▸ Matrix.posSemidef_conjTranspose_mul_self Q
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ (b k : ℂ)
  have hDH : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ by simp)
  rw [phaseCutMatrix_def]; change (D * Q * D).PosSemidef
  nth_rw 2 [← hDH.eq]; exact hQ_psd.mul_mul_conjTranspose_same D

/-- `phaseCutMatrix v b` is Hermitian. -/
theorem isHermitian_phaseCutMatrix {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (b : Fin m → ℝ) : (phaseCutMatrix v b).IsHermitian :=
  (posSemidef_phaseCutMatrix v b).isHermitian

/-- Diagonal entries of `V * X * Vᴴ` for Hermitian `X` recover `phaseLiftOp v X`. -/
theorem phaseMeasurementAdj_mul_conjTranspose_diag {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (k : Fin m) :
    (phaseMeasurementAdj v * X * (phaseMeasurementAdj v)ᴴ) k k = (phaseLiftOp v X k : ℂ) := by
  have hquad : (phaseMeasurementAdj v * X * (phaseMeasurementAdj v)ᴴ) k k =
      star (v k).ofLp ⬝ᵥ (X *ᵥ (v k).ofLp) := by
    simp only [phaseMeasurementAdj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Complex.star_def, Complex.conj_conj, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring)
  have him : (star (v k).ofLp ⬝ᵥ (X *ᵥ (v k).ofLp)).im = 0 :=
    RCLike.conj_eq_iff_im.mp (hX.star_dotProduct_mulVec_comm (v k).ofLp (v k).ofLp)
  have hre : (star (v k).ofLp ⬝ᵥ (X *ᵥ (v k).ofLp)).re = phaseLiftOp v X k := by
    rw [phaseLiftOp_apply, ← HermFrobenius.toMatrix_ofIsHermitian X hX, hermTraceInner_def,
      ← HermFrobenius.inner_eq_re_trace_mul, HermFrobenius.inner_outerSelf_eq,
      HermFrobenius.toMatrix_ofIsHermitian]
  rw [hquad]; exact Complex.ext hre him

private lemma posSemidef_row_col_zero_of_diag_zero {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℂ}
    (hY : Y.PosSemidef) {k : Fin m} (hk : Y k k = 0) (j : Fin m) :
    Y k j = 0 ∧ Y j k = 0 := by
  have hmul0 : Y *ᵥ Pi.single k (1 : ℂ) = 0 :=
    hY.dotProduct_mulVec_zero_iff.mp (by simp [hk])
  have hcol : Y j k = 0 := by simpa [Matrix.mulVec_single_one] using congrFun hmul0 j
  have hrow : Y k j = 0 := star_injective <| by
    have := congrFun (congrFun hY.isHermitian j) k
    simpa [Matrix.conjTranspose_apply, hcol] using this
  exact ⟨hrow, hcol⟩

/-- **Exact `WeakPhaseLift`–`PhaseCut` algebraic correspondence**. -/
theorem exists_weakPhaseLift_iff_exists_phaseCut_eq_zero {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (hinj : Function.Injective (phaseMeasurementAdj v).toEuclideanLin) :
    ((∃ X : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef ∧ ∀ k : Fin m, phaseLiftOp v X k = (b k) ^ 2) ↔
      (∃ U : Matrix (Fin m) (Fin m) ℂ,
        U.PosSemidef ∧ (∀ k : Fin m, U k k = 1) ∧
          Matrix.hermTraceInner (phaseCutMatrix v b) U = 0)) ∧
    (∀ X₁ X₂ : Matrix (Fin n) (Fin n) ℂ,
      phaseMeasurementAdj v * X₁ * (phaseMeasurementAdj v)ᴴ =
        phaseMeasurementAdj v * X₂ * (phaseMeasurementAdj v)ᴴ → X₁ = X₂) := by
  let V := phaseMeasurementAdj v
  let Q : Matrix (Fin m) (Fin m) ℂ := 1 - Matrix.colProj V
  have hQH : Q.IsHermitian := Matrix.isHermitian_one.sub (Matrix.isHermitian_colProj V)
  have hQQ : Qᴴ * Q = Q := by
    rw [hQH.eq]; simp [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.colProj_mul_self]
  have hQ_psd : Q.PosSemidef := hQQ ▸ Matrix.posSemidef_conjTranspose_mul_self Q
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ (b k : ℂ)
  have hDH : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ by simp)
  have htr_eq (U : Matrix (Fin m) (Fin m) ℂ) :
      Matrix.hermTraceInner (phaseCutMatrix v b) U = Matrix.hermTraceInner Q (D * U * D) := by
    rw [phaseCutMatrix_def, hermTraceInner_def, hermTraceInner_def]
    change (((D * Q * D) * U).trace).re = ((Q * (D * U * D)).trace).re
    congr 1
    calc ((D * Q * D) * U).trace = (D * (Q * (D * U))).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (D * U * D)).trace := by
          rw [Matrix.trace_mul_comm D (Q * (D * U))]; simp only [Matrix.mul_assoc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, hX, hmeas⟩
    let Y : Matrix (Fin m) (Fin m) ℂ := V * X * Vᴴ
    have hY_psd : Y.PosSemidef := hX.mul_mul_conjTranspose_same V
    have hY_diag (k : Fin m) : Y k k = ((b k) ^ 2 : ℂ) := by
      dsimp only [Y, V]
      rw [phaseMeasurementAdj_mul_conjTranspose_diag v hX.isHermitian k, hmeas k,
        Complex.ofReal_pow]
    let Dinv : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal fun k ↦ if b k = 0 then 0 else ((b k)⁻¹ : ℂ)
    let E0 : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal fun k ↦ if b k = 0 then (1 : ℂ) else 0
    have hDinvH : Dinv.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun k ↦ by by_cases h : b k = 0 <;> simp [h])
    have hE0_psd : E0.PosSemidef := Matrix.PosSemidef.diagonal fun k ↦ by
      by_cases h : b k = 0 <;> simp [h]
    let U : Matrix (Fin m) (Fin m) ℂ := Dinv * Y * Dinv + E0
    have hDYD_psd : (Dinv * Y * Dinv).PosSemidef := by
      nth_rw 2 [← hDinvH.eq]; exact hY_psd.mul_mul_conjTranspose_same Dinv
    have hU_psd : U.PosSemidef := hDYD_psd.add hE0_psd
    have hU_diag (k : Fin m) : U k k = 1 := by
      simp only [U, Dinv, E0, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply_eq, hY_diag k]
      by_cases hb0 : b k = 0
      · simp [hb0]
      · have hbC : (b k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
        simp only [hb0, ↓reduceIte, add_zero]; field_simp [hbC]
    have hDUD : D * U * D = Y := by
      have h1 : D * E0 * D = 0 := by
        dsimp only [D, E0]
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.zero_apply]
          by_cases hi : b i = 0 <;> simp [hi]
        · rw [Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
      have h2 : (D * Dinv) * Y * (Dinv * D) = Y := by
        have hDD : D * Dinv = Matrix.diagonal fun k ↦ if b k = 0 then (0 : ℂ) else 1 := by
          dsimp only [D, Dinv]; rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k; by_cases hk : b k = 0
          · simp [hk]
          · have hbC : (b k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
            simp [hk, hbC]
        have hDD' : Dinv * D = Matrix.diagonal fun k ↦ if b k = 0 then (0 : ℂ) else 1 := by
          rw [← hDD]; simp [D, Dinv, Matrix.diagonal_mul_diagonal, mul_comm]
        rw [hDD, hDD']; ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases hi : b i = 0
        · have hyi : Y i i = 0 := by rw [hY_diag i, hi]; simp
          rw [(posSemidef_row_col_zero_of_diag_zero hY_psd hyi j).1]
          simp [hi]
        · by_cases hj : b j = 0
          · have hyj : Y j j = 0 := by rw [hY_diag j, hj]; simp
            rw [(posSemidef_row_col_zero_of_diag_zero hY_psd hyj i).2]
            simp [hi, hj]
          · simp [hi, hj]
      calc D * (Dinv * Y * Dinv + E0) * D
          = (D * Dinv) * Y * (Dinv * D) + D * E0 * D := by noncomm_ring
        _ = Y := by rw [h2, h1, add_zero]
    have hQY : Q * Y = 0 := by
      simp only [Q, Y, ← Matrix.mul_assoc, Matrix.one_sub_colProj_mul_self, Matrix.zero_mul]
    exact ⟨U, hU_psd, hU_diag, by
      rw [htr_eq, hDUD, hQ_psd.hermTraceInner_eq_zero_iff_mul_eq_zero hY_psd, hQY]⟩
  · rintro ⟨U, hU, hU_diag, htr0⟩
    let Y : Matrix (Fin m) (Fin m) ℂ := D * U * D
    have hY_psd : Y.PosSemidef := by
      dsimp [Y]; nth_rw 2 [← hDH.eq]; exact hU.mul_mul_conjTranspose_same D
    have hQY : Q * Y = 0 :=
      (hQ_psd.hermTraceInner_eq_zero_iff_mul_eq_zero hY_psd).mp (htr_eq U ▸ htr0)
    have hPY : Matrix.colProj V * Y = Y :=
      (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQY)).symm
    let Vplus : Matrix (Fin n) (Fin m) ℂ :=
      Matrix.toEuclideanLin.symm V.toEuclideanLin.moorePenroseInverse
    have hVVp : V * Vplus = Matrix.colProj V := by
      have hMP := V.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
      have hcomp : (V * Vplus).toEuclideanLin =
          V.toEuclideanLin ∘ₗ V.toEuclideanLin.moorePenroseInverse := by
        simp [Vplus, Matrix.toEuclideanLin]
      have hsym : (V * Vplus).toEuclideanLin.IsSymmetricProjection := by
        rw [hcomp]; refine ⟨?_, hMP.isSymmetric_comp⟩
        ext x; simp [LinearMap.comp_apply, hMP.apply_apply_apply']
      rcases LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym with
        ⟨_, heq⟩
      have hrange : LinearMap.range (V * Vplus).toEuclideanLin =
          LinearMap.range V.toEuclideanLin := by
        rw [hcomp]; refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨V.toEuclideanLin x, by simp [LinearMap.comp_apply, hMP.apply_apply_apply]⟩
      apply Matrix.toEuclideanLin.injective
      apply LinearMap.ext; intro x
      rw [Matrix.toEuclideanLin_colProj, heq]
      exact congrArg (fun W : Submodule ℂ (EuclideanSpace ℂ (Fin m)) ↦ (W.starProjection x : _))
        hrange
    let X : Matrix (Fin n) (Fin n) ℂ := Vplus * Y * Vplusᴴ
    have hX_psd : X.PosSemidef := hY_psd.mul_mul_conjTranspose_same Vplus
    have hVXV : V * X * Vᴴ = Y := by
      have hYP : Y * Matrix.colProj V = Y := by
        have := congrArg Matrix.conjTranspose hPY
        rwa [Matrix.conjTranspose_mul, hY_psd.isHermitian.eq,
          (Matrix.isHermitian_colProj V).eq] at this
      calc V * (Vplus * Y * Vplusᴴ) * Vᴴ
          = (V * Vplus) * Y * (V * Vplus)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (Matrix.colProj V * Y) * Matrix.colProj V := by
            rw [hVVp, (Matrix.isHermitian_colProj V).eq, Matrix.mul_assoc]
        _ = Y := by rw [hPY, hYP]
    refine ⟨X, hX_psd, fun k ↦ ?_⟩
    have hk := phaseMeasurementAdj_mul_conjTranspose_diag v hX_psd.isHermitian k
    rw [hVXV] at hk
    have hYkk : Y k k = ((b k) ^ 2 : ℂ) := by
      simp [Y, D, Matrix.diagonal_mul, Matrix.mul_diagonal, hU_diag k, sq]
    exact Complex.ofReal_injective (hk.symm.trans (hYkk.trans (Complex.ofReal_pow _ 2).symm))
  · intro X₁ X₂ heq
    have hlin_inj (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : V * Z * Vᴴ = 0) : Z = 0 := by
      have hVVZ : V * (Z * Vᴴ) = 0 := by simpa [Matrix.mul_assoc] using hZ
      have hZV : Z * Vᴴ = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun y ↦
        hinj <| by
          rw [← LinearMap.comp_apply,
            ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), hVVZ]
          simp
      have hZH : V * Zᴴ = 0 := by simpa using congrArg Matrix.conjTranspose hZV
      apply Matrix.toEuclideanLin.injective
      refine LinearMap.ext fun y ↦ ?_
      rw [map_zero, LinearMap.zero_apply]
      refine ext_inner_left ℂ fun z ↦ ?_
      have hZHz : Zᴴ.toEuclideanLin z = 0 := hinj <| by
        rw [← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), hZH]
        simp
      rw [inner_zero_right, ← LinearMap.adjoint_inner_left Z.toEuclideanLin,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hZHz, inner_zero_left]
    exact sub_eq_zero.mp (hlin_inj (X₁ - X₂)
      (by rw [Matrix.mul_sub, Matrix.sub_mul, heq, sub_self]))

end PhaseLiftDeterministic

end Optimization
