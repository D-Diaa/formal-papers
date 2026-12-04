module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.VariationalAnalysis.IntersectionRule
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Rank.Closed

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Tangent Cones, Normal Cones, and Proximal Stationarity of Low-Rank Matrix Sets

Variational geometry and Frobenius metric-projection theory of `Matrix.lowRankSet` and
`Matrix.fixedRankSet` under standard Lean axioms: low-rank sets, fixed-rank strata, orthogonal
normal projector `Matrix.lowRankNormalProj`, normal subspace `Matrix.lowRankNormalSubspace`,
Bouligand tangent, Fréchet normal, and Mordukhovich normal cones, Eckart–Young–Mirsky metric
projection, proximal stationarity, and sharpness witnesses on `Fin 2`.

## Main declarations

- `Matrix.lowRankSet`, `Matrix.fixedRankSet`, `Matrix.isClosed_lowRankSet`,
  `Matrix.isOpen_inter_lowRankSet_of_mem_fixedRankSet`, `Matrix.lowRankNormalProj`,
  `Matrix.lowRankNormalProjLinearMap`, `Matrix.lowRankNormalSubspace`,
  `Matrix.mem_lowRankNormalSubspace_iff_mul_eq_zero`,
  `Matrix.polarCone_lowRankTangentSubspace`.
- `VariationalAnalysis.posTangentConeAt_lowRankSet`,
  `VariationalAnalysis.posTangentConeAt_fixedRankSet`,
  `VariationalAnalysis.innerFrechetNormalCone_fixedRankSet`,
  `VariationalAnalysis.innerFrechetNormalCone_lowRankSet_of_rank_eq`,
  `VariationalAnalysis.innerFrechetNormalCone_lowRankSet_of_rank_lt`,
  `VariationalAnalysis.innerLimitingNormalCone_lowRankSet`,
  `VariationalAnalysis.isNormallyRegularAt_lowRankSet_of_rank_eq`.
- `Matrix.FullSVD.truncate`, `Matrix.truncFullSVD_mem_metricProjSet_lowRankSet`,
  `Matrix.mem_metricProjSet_lowRankSet_sub_smul_iff`,
  `VariationalAnalysis.not_isNormallyRegularAt_lowRankSet_zero_fin2`,
  `VariationalAnalysis.isNormallyRegularAt_lowRankSet_single_fin2`.
-/

public section
open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Matrix

/-! ### 1. Low-Rank Sets, Fixed-Rank Strata, and Normal Subspace -/
section RankSets
private lemma rank_smul_le {m n : Type*} [Fintype n] (c : ℝ) (X : Matrix m n ℝ) :
    (c • X).rank ≤ X.rank := Submodule.finrank_mono fun _ ⟨v, hv⟩ ↦
  ⟨c • v, by rw [← hv]; ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]⟩
private lemma rank_smul_eq_of_ne_zero {m n : Type*} [Fintype n] {c : ℝ} (hc : c ≠ 0)
    (X : Matrix m n ℝ) : (c • X).rank = X.rank :=
  le_antisymm (rank_smul_le c X) (by simpa [inv_smul_smul₀ hc] using rank_smul_le c⁻¹ (c • X))
private lemma rank_eq_zero_iff_eq_zero {m n : Type*} [Fintype n] {X : Matrix m n ℝ} :
    X.rank = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩
  classical
  have hbot : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j; have hj : X.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ (m → ℝ)) :=
    hbot ▸ LinearMap.mem_range_self X.mulVecLin (Pi.single j 1)
  simpa using congrFun ((Submodule.mem_bot ℝ).mp hj) i

/-- Determinantal set `{X : Matrix m n ℝ | X.rank ≤ r}` of real matrices of rank at most `r`. -/
def lowRankSet (m n : Type*) [Fintype n] (r : ℕ) : Set (Matrix m n ℝ) := {X | X.rank ≤ r}
theorem lowRankSet_def (m n : Type*) [Fintype n] (r : ℕ) :
    lowRankSet m n r = {X | X.rank ≤ r} := by rfl
theorem zero_mem_lowRankSet (m n : Type*) [Fintype n] (r : ℕ) :
    (0 : Matrix m n ℝ) ∈ lowRankSet m n r := by simp [lowRankSet_def]
theorem lowRankSet_nonempty (m n : Type*) [Fintype n] (r : ℕ) : (lowRankSet m n r).Nonempty := by
  exact ⟨0, zero_mem_lowRankSet m n r⟩
/-- The fixed-rank matrix stratum `{X : Matrix m n ℝ | X.rank = s}`. -/
def fixedRankSet (m n : Type*) [Fintype n] (s : ℕ) : Set (Matrix m n ℝ) := {X | X.rank = s}
theorem fixedRankSet_def (m n : Type*) [Fintype n] (s : ℕ) :
    fixedRankSet m n s = {X | X.rank = s} := by rfl

section ImplicitDim
variable {m n : Type*} [Fintype n]
@[simp, grind =] theorem mem_lowRankSet_iff {r : ℕ} {X : Matrix m n ℝ} :
    X ∈ lowRankSet m n r ↔ X.rank ≤ r := by rfl
theorem smul_mem_lowRankSet {r : ℕ} {X : Matrix m n ℝ} (c : ℝ) (hX : X ∈ lowRankSet m n r) :
    c • X ∈ lowRankSet m n r := by exact (rank_smul_le c X).trans hX
theorem neg_mem_lowRankSet {r : ℕ} {X : Matrix m n ℝ} (hX : X ∈ lowRankSet m n r) :
    -X ∈ lowRankSet m n r := by rwa [mem_lowRankSet_iff, Matrix.rank_neg, ← mem_lowRankSet_iff]
theorem lowRankSet_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : lowRankSet m n r₁ ⊆ lowRankSet m n r₂ := by
  exact fun _ hX ↦ hX.trans hr
@[simp] theorem lowRankSet_zero : lowRankSet m n 0 = {(0 : Matrix m n ℝ)} := by
  ext X; simp [mem_lowRankSet_iff, rank_eq_zero_iff_eq_zero]
theorem lowRankSet_eq_univ_of_min_le [Fintype m] {r : ℕ}
    (hr : min (Fintype.card m) (Fintype.card n) ≤ r) : lowRankSet m n r = Set.univ := by
  exact eq_univ_of_forall fun X ↦ (le_min X.rank_le_card_height X.rank_le_card_width).trans hr
/-- `Matrix.lowRankSet m n r` is closed in the standard topology on `Matrix m n ℝ`. -/
theorem isClosed_lowRankSet [Finite m] (r : ℕ) : IsClosed (lowRankSet m n r) := by
  exact Matrix.isClosed_setOfPred_rank_le r
@[simp, grind =] theorem mem_fixedRankSet_iff {s : ℕ} {X : Matrix m n ℝ} :
    X ∈ fixedRankSet m n s ↔ X.rank = s := by rfl
theorem fixedRankSet_subset_lowRankSet (s : ℕ) : fixedRankSet m n s ⊆ lowRankSet m n s := by
  exact fun _ hX ↦ (mem_fixedRankSet_iff.mp hX).le
theorem lowRankSet_eq_biUnion_fixedRankSet (r : ℕ) :
    lowRankSet m n r = ⋃ s ≤ r, fixedRankSet m n s := by
  ext X; simp only [mem_lowRankSet_iff, mem_iUnion, mem_fixedRankSet_iff, exists_prop]
  exact ⟨fun h ↦ ⟨X.rank, h, rfl⟩, fun ⟨_, hs, hX⟩ ↦ hX ▸ hs⟩
private lemma isOpen_setOf_le_rank [Finite m] (s : ℕ) :
    IsOpen {Y : Matrix m n ℝ | s ≤ Y.rank} := by
  cases s with
  | zero => exact (show {Y : Matrix m n ℝ | 0 ≤ Y.rank} = Set.univ by ext; simp) ▸ isOpen_univ
  | succ k => exact (show {Y : Matrix m n ℝ | k + 1 ≤ Y.rank} =
      (lowRankSet m n k)ᶜ by ext; simp) ▸ (isClosed_lowRankSet k).isOpen_compl
/-- Open neighborhood agreement of `lowRankSet m n s` and `fixedRankSet m n s`. -/
theorem isOpen_inter_lowRankSet_of_mem_fixedRankSet [Finite m] {s : ℕ} {X : Matrix m n ℝ}
    (hX : X ∈ fixedRankSet m n s) :
    ∃ U : Set (Matrix m n ℝ), IsOpen U ∧ X ∈ U ∧ U ∩ lowRankSet m n s = fixedRankSet m n s := by
  refine ⟨{Y | s ≤ Y.rank}, isOpen_setOf_le_rank s, (mem_fixedRankSet_iff.mp hX).symm.le, ?_⟩
  ext Y; simp only [mem_inter_iff, mem_ofPred_eq, mem_lowRankSet_iff, mem_fixedRankSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.symm.le, h.le⟩⟩
private lemma eventuallyEq_nhds_fixedRankSet_lowRankSet [Finite m] {s : ℕ} {X : Matrix m n ℝ}
    (hX : X ∈ fixedRankSet m n s) :
    (fixedRankSet m n s : Set (Matrix m n ℝ)) =ᶠ[𝓝 X] lowRankSet m n s := by
  obtain ⟨U, hUopen, hXU, hUeq⟩ := isOpen_inter_lowRankSet_of_mem_fixedRankSet hX
  filter_upwards [hUopen.mem_nhds hXU] with Y hYU; simp [← hUeq, hYU]
end ImplicitDim
end RankSets

section NormalProjAndSubspace
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Orthogonal normal projection `(1 - colProj L) * H * (1 - rowProj L)` at `L`. -/
noncomputable def lowRankNormalProj (L H : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  (1 - colProj L) * H * (1 - rowProj L)
theorem lowRankNormalProj_def (L H : Matrix m n 𝕜) :
    lowRankNormalProj L H = (1 - colProj L) * H * (1 - rowProj L) := by rfl
theorem lowRankNormalProj_eq_sub_lowRankTangentProj (L H : Matrix m n 𝕜) :
    lowRankNormalProj L H = H - lowRankTangentProj L H := by
  rw [lowRankNormalProj_def, sub_lowRankTangentProj_eq]
@[simp] theorem lowRankNormalProj_apply_add_tangent (L H : Matrix m n 𝕜) :
    lowRankTangentProj L H + lowRankNormalProj L H = H := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj, add_sub_cancel]
@[simp] theorem lowRankNormalProj_self (L : Matrix m n 𝕜) : lowRankNormalProj L L = 0 := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_self, sub_self]
@[simp] theorem lowRankNormalProj_zero_left (H : Matrix m n 𝕜) :
    lowRankNormalProj (0 : Matrix m n 𝕜) H = H := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_zero_left, sub_zero]
@[simp] theorem lowRankNormalProj_zero_right (L : Matrix m n 𝕜) :
    lowRankNormalProj L (0 : Matrix m n 𝕜) = 0 := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_zero_right, sub_self]
theorem lowRankNormalProj_add (L H₁ H₂ : Matrix m n 𝕜) :
    lowRankNormalProj L (H₁ + H₂) = lowRankNormalProj L H₁ + lowRankNormalProj L H₂ := by
  simp only [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_add]; abel
@[simp] theorem lowRankNormalProj_neg (L H : Matrix m n 𝕜) :
    lowRankNormalProj L (-H) = -lowRankNormalProj L H := by
  simp only [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_neg]; abel
theorem lowRankNormalProj_sub (L H₁ H₂ : Matrix m n 𝕜) :
    lowRankNormalProj L (H₁ - H₂) = lowRankNormalProj L H₁ - lowRankNormalProj L H₂ := by
  rw [sub_eq_add_neg, lowRankNormalProj_add, lowRankNormalProj_neg, ← sub_eq_add_neg]
theorem lowRankNormalProj_smul (L : Matrix m n 𝕜) (c : 𝕜) (H : Matrix m n 𝕜) :
    lowRankNormalProj L (c • H) = c • lowRankNormalProj L H := by
  simp only [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_smul, smul_sub]
/-- Bundled `𝕜`-linear map `H ↦ lowRankNormalProj L H`. -/
noncomputable def lowRankNormalProjLinearMap (L : Matrix m n 𝕜) :
    Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜 :=
  ⟨⟨lowRankNormalProj L, lowRankNormalProj_add L⟩, lowRankNormalProj_smul L⟩
@[simp, grind =] theorem lowRankNormalProjLinearMap_apply (L H : Matrix m n 𝕜) :
    lowRankNormalProjLinearMap L H = lowRankNormalProj L H := by rfl
@[simp] theorem lowRankNormalProj_lowRankTangentProj (L H : Matrix m n 𝕜) :
    lowRankNormalProj L (lowRankTangentProj L H) = 0 := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_idem, sub_self]
@[simp] theorem lowRankTangentProj_lowRankNormalProj (L H : Matrix m n 𝕜) :
    lowRankTangentProj L (lowRankNormalProj L H) = 0 := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj, lowRankTangentProj_sub]; simp
/-- Idempotence of `Matrix.lowRankNormalProj L`. -/
@[simp] theorem lowRankNormalProj_idem (L H : Matrix m n 𝕜) :
    lowRankNormalProj L (lowRankNormalProj L H) = lowRankNormalProj L H := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj L (lowRankNormalProj L H)]; simp
open scoped Matrix.Norms.Frobenius in
theorem frobenius_inner_lowRankNormalProj_left (L A B : Matrix m n 𝕜) :
    ⟪lowRankNormalProj L A, B⟫_𝕜 = ⟪A, lowRankNormalProj L B⟫_𝕜 := by
  rw [lowRankNormalProj_eq_sub_lowRankTangentProj L A,
    lowRankNormalProj_eq_sub_lowRankTangentProj L B, inner_sub_left, inner_sub_right,
    frobenius_inner_lowRankTangentProj_left]
open scoped Matrix.Norms.Frobenius in
theorem frobenius_inner_lowRankTangentProj_lowRankNormalProj (L A B : Matrix m n 𝕜) :
    ⟪lowRankTangentProj L A, lowRankNormalProj L B⟫_𝕜 = 0 := by
  rw [frobenius_inner_lowRankTangentProj_left]; simp
/-- The low-rank normal subspace `N_L = range (lowRankNormalProj L)` at `L : Matrix m n 𝕜`. -/
noncomputable def lowRankNormalSubspace (L : Matrix m n 𝕜) : Submodule 𝕜 (Matrix m n 𝕜) :=
  LinearMap.range (lowRankNormalProjLinearMap L)
theorem lowRankNormalSubspace_def (L : Matrix m n 𝕜) :
    lowRankNormalSubspace L = LinearMap.range (lowRankNormalProjLinearMap L) := by rfl
@[simp, grind =] theorem mem_lowRankNormalSubspace_iff {L W : Matrix m n 𝕜} :
    W ∈ lowRankNormalSubspace L ↔ lowRankNormalProj L W = W := by
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun hW ↦ ⟨W, hW⟩⟩; simp [← hH]
theorem lowRankNormalProj_mem_lowRankNormalSubspace (L H : Matrix m n 𝕜) :
    lowRankNormalProj L H ∈ lowRankNormalSubspace L := by exact ⟨H, rfl⟩
theorem mem_lowRankNormalSubspace_iff_lowRankTangentProj_eq_zero {L W : Matrix m n 𝕜} :
    W ∈ lowRankNormalSubspace L ↔ lowRankTangentProj L W = 0 := by
  rw [mem_lowRankNormalSubspace_iff, lowRankNormalProj_eq_sub_lowRankTangentProj, sub_eq_self]
private lemma colProj_mul_eq_zero_of_conjTranspose_mul_eq_zero {p : Type*} [Finite p]
    {L : Matrix m n 𝕜} {W : Matrix m p 𝕜} (hLW : Lᴴ * W = 0) : colProj L * W = 0 := by
  classical
  let _ : Fintype p := Fintype.ofFinite p
  apply toEuclideanLin.injective; rw [map_zero]; refine LinearMap.ext fun v ↦ ?_
  rw [toLpLin_mul (p := 2) (q := 2) (r := 2) (colProj L) W, LinearMap.comp_apply,
    toEuclideanLin_colProj]
  change (LinearMap.range L.toEuclideanLin).starProjection (W.toEuclideanLin v) = 0
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]; rintro y ⟨u, rfl⟩
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  have hcomp : Lᴴ.toEuclideanLin (W.toEuclideanLin v) = (Lᴴ * W).toEuclideanLin v := by
    rw [toLpLin_mul (p := 2) (q := 2) (r := 2) Lᴴ W]; rfl
  simp [hcomp, hLW]
/-- Kernel characterization: `W ∈ lowRankNormalSubspace L ↔ Lᴴ * W = 0 ∧ L * Wᴴ = 0`. -/
theorem mem_lowRankNormalSubspace_iff_mul_eq_zero {L W : Matrix m n 𝕜} :
    W ∈ lowRankNormalSubspace L ↔ Lᴴ * W = 0 ∧ L * Wᴴ = 0 := by
  refine ⟨fun hW ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [mem_lowRankNormalSubspace_iff, lowRankNormalProj_def] at hW; rw [← hW]
    have hann : Lᴴ * (1 - colProj L) = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_colProj,
        conjTranspose_zero] using congrArg Matrix.conjTranspose (one_sub_colProj_mul_self L)
    refine ⟨by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hann, Matrix.zero_mul,
      Matrix.zero_mul], ?_⟩
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_rowProj,
      conjTranspose_colProj]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_one_sub_rowProj_self L, Matrix.zero_mul,
      Matrix.zero_mul]
  · rw [mem_lowRankNormalSubspace_iff, lowRankNormalProj_def]
    have hrow : W * rowProj L = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, colProj_conjTranspose,
        conjTranspose_rowProj, conjTranspose_zero] using congrArg Matrix.conjTranspose
          (colProj_mul_eq_zero_of_conjTranspose_mul_eq_zero (by simpa using h2 : (Lᴴ)ᴴ * Wᴴ = 0))
    rw [Matrix.sub_mul, Matrix.one_mul, colProj_mul_eq_zero_of_conjTranspose_mul_eq_zero h1,
      sub_zero, Matrix.mul_sub, Matrix.mul_one, hrow, sub_zero]
theorem mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero {L W : Matrix m n ℝ} :
    W ∈ lowRankNormalSubspace L ↔ Lᵀ * W = 0 ∧ L * Wᵀ = 0 :=
  mem_lowRankNormalSubspace_iff_mul_eq_zero (L := L) (W := W)
section Polar
open scoped Matrix.Norms.Frobenius
theorem setOf_frobenius_inner_lowRankTangentSubspace_eq_zero (L : Matrix m n 𝕜) :
    {W : Matrix m n 𝕜 | ∀ Z ∈ lowRankTangentSubspace L, ⟪Z, W⟫_𝕜 = 0} =
      (lowRankNormalSubspace L : Set (Matrix m n 𝕜)) := by
  ext W; simp only [mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun horth ↦ ?_, fun hW Z hZ ↦ ?_⟩
  · rw [mem_lowRankNormalSubspace_iff_lowRankTangentProj_eq_zero]
    exact (inner_self_eq_zero (𝕜 := 𝕜)).mp (by
      rw [← frobenius_inner_lowRankTangentProj_left, lowRankTangentProj_idem]
      exact horth _ (lowRankTangentProj_mem_lowRankTangentSubspace L W))
  · rw [← mem_lowRankTangentSubspace_iff.mp hZ, ← mem_lowRankNormalSubspace_iff.mp hW]
    exact frobenius_inner_lowRankTangentProj_lowRankNormalProj L Z W
theorem setOf_frobenius_inner_lowRankNormalSubspace_eq_zero (L : Matrix m n 𝕜) :
    {Z : Matrix m n 𝕜 | ∀ W ∈ lowRankNormalSubspace L, ⟪W, Z⟫_𝕜 = 0} =
      (lowRankTangentSubspace L : Set (Matrix m n 𝕜)) := by
  ext Z; simp only [mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun horth ↦ ?_, fun hZ W hW ↦ ?_⟩
  · rw [mem_lowRankTangentSubspace_iff_compl_eq_zero, ← lowRankNormalProj_def]
    exact (inner_self_eq_zero (𝕜 := 𝕜)).mp (by
      rw [← frobenius_inner_lowRankNormalProj_left, lowRankNormalProj_idem]
      exact horth _ (lowRankNormalProj_mem_lowRankNormalSubspace L Z))
  · rw [← mem_lowRankTangentSubspace_iff.mp hZ, ← mem_lowRankNormalSubspace_iff.mp hW,
      ← inner_conj_symm (lowRankNormalProj L W) (lowRankTangentProj L Z),
      frobenius_inner_lowRankTangentProj_lowRankNormalProj, map_zero]
omit [DecidableEq m] [DecidableEq n] in
private lemma polarCone_submodule_eq_setOf_inner_eq_zero (S : Submodule ℝ (Matrix m n ℝ)) :
    Optimization.polarCone (S : Set (Matrix m n ℝ)) =
      {W : Matrix m n ℝ | ∀ Z ∈ S, ⟪Z, W⟫_ℝ = 0} := by
  ext W; simp only [Optimization.mem_polarCone_iff, SetLike.mem_coe, mem_ofPred_eq]
  refine ⟨fun h Z hZ ↦ le_antisymm (by rw [real_inner_comm]; exact h Z hZ) ?_,
    fun h Z hZ ↦ by rw [real_inner_comm, h Z hZ]⟩
  have hneg := h (-Z) (S.neg_mem hZ); rw [inner_neg_right, real_inner_comm] at hneg; linarith
/-- Frobenius polar cone of `lowRankTangentSubspace L` equals `lowRankNormalSubspace L`. -/
theorem polarCone_lowRankTangentSubspace (L : Matrix m n ℝ) :
    Optimization.polarCone (lowRankTangentSubspace L : Set (Matrix m n ℝ)) =
      (lowRankNormalSubspace L : Set (Matrix m n ℝ)) := by
  exact (polarCone_submodule_eq_setOf_inner_eq_zero _).trans
    (setOf_frobenius_inner_lowRankTangentSubspace_eq_zero L)
/-- Frobenius polar cone of `lowRankNormalSubspace L` equals `lowRankTangentSubspace L`. -/
theorem polarCone_lowRankNormalSubspace (L : Matrix m n ℝ) :
    Optimization.polarCone (lowRankNormalSubspace L : Set (Matrix m n ℝ)) =
      (lowRankTangentSubspace L : Set (Matrix m n ℝ)) := by
  exact (polarCone_submodule_eq_setOf_inner_eq_zero _).trans
    (setOf_frobenius_inner_lowRankNormalSubspace_eq_zero L)
end Polar
end NormalProjAndSubspace
section BlockSVD

private lemma rank_fromBlocks_diag {p₁ p₂ q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂]
    (A : Matrix p₁ q₁ ℝ) (D : Matrix p₂ q₂ ℝ) :
    (fromBlocks A (0 : Matrix p₁ q₂ ℝ) (0 : Matrix p₂ q₁ ℝ) D).rank = A.rank + D.rank := by
  let f : ↥(LinearMap.range (fromBlocks A 0 0 D).mulVecLin) ≃ₗ[ℝ]
      ↥(LinearMap.range A.mulVecLin) × ↥(LinearMap.range D.mulVecLin) :=
    { toFun := fun y ↦
        (⟨y.1 ∘ Sum.inl, by rcases y.2 with ⟨v, hv⟩; exact ⟨v ∘ Sum.inl,
            funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hv (.inl i)⟩⟩,
         ⟨y.1 ∘ Sum.inr, by rcases y.2 with ⟨v, hv⟩; exact ⟨v ∘ Sum.inr,
            funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hv (.inr i)⟩⟩)
      invFun := fun z ↦ ⟨Sum.elim z.1.1 z.2.1, by
        rcases z.1.2 with ⟨v₁, hv₁⟩; rcases z.2.2 with ⟨v₂, hv₂⟩
        refine ⟨Sum.elim v₁ v₂, funext fun k ↦ ?_⟩
        cases k <;> [simpa [Matrix.mulVec, dotProduct] using congrFun hv₁ _;
          simpa [Matrix.mulVec, dotProduct] using congrFun hv₂ _]⟩
      left_inv := fun _ ↦ Subtype.ext (by ext k; cases k <;> rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  exact f.finrank_eq.trans Module.finrank_prod
private lemma rank_eq_card_of_isUnit_det {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : IsUnit A.det) : A.rank = Fintype.card p :=
  le_antisymm A.rank_le_card_width <| by
    simpa only [Matrix.mul_nonsing_inv A hA, Matrix.rank_one] using Matrix.rank_mul_le_left A A⁻¹
private lemma rank_single_le_one {p q : Type*} [Fintype q] [DecidableEq p] [DecidableEq q]
    (a : p) (b : q) (c : ℝ) : (Matrix.single a b c).rank ≤ 1 := by
  let L : Matrix p (Fin 1) ℝ := Matrix.of fun i _ ↦ if a = i then c else 0
  let R : Matrix (Fin 1) q ℝ := Matrix.of fun _ j ↦ if b = j then 1 else 0
  have hLR : Matrix.single a b c = L * R := by
    ext i j; simp only [Matrix.single, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one, L, R]
    by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
  exact hLR ▸ (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
private lemma transpose_mem_orthogonalGroup {p : Type*} [Fintype p] [DecidableEq p]
    {Q : Matrix p p ℝ} (hQ : Q ∈ orthogonalGroup p ℝ) : Qᵀ ∈ orthogonalGroup p ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; simpa using (Matrix.mem_orthogonalGroup_iff' p ℝ).mp hQ
private lemma rank_mul_orthogonal_left {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {U : Matrix p p ℝ} (hU : U ∈ orthogonalGroup p ℝ) (A : Matrix p q ℝ) :
    (U * A).rank = A.rank := le_antisymm (Matrix.rank_mul_le_right U A) (by
  simpa [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' p ℝ).mp hU] using
    Matrix.rank_mul_le_right Uᵀ (U * A))
private lemma rank_mul_orthogonal_right {p q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) {V : Matrix q q ℝ} (hV : V ∈ orthogonalGroup q ℝ) :
    (A * V).rank = A.rank := le_antisymm (Matrix.rank_mul_le_left A V) (by
  simpa [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff q ℝ).mp hV] using
    Matrix.rank_mul_le_left (A * V) Vᵀ)
private lemma mem_unitaryGroup_of_mem_orthogonalGroup {p : Type*} [Fintype p] [DecidableEq p]
    {Q : Matrix p p ℝ} (hQ : Q ∈ orthogonalGroup p ℝ) : Q ∈ unitaryGroup p ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.mem_orthogonalGroup_iff p ℝ).mp hQ
private lemma fullSVD_conj_eq_sigmaMatrix {p q : ℕ} {F : FullSVD p q}
    {A : Matrix (Fin p) (Fin q) ℝ} (hF : F.IsFullSVD A) : F.Uᵀ * A * F.V = F.sigmaMatrix := by
  rw [hF.2.2.2.2, FullSVD.eval_def]
  calc F.Uᵀ * (F.U * F.sigmaMatrix * F.Vᵀ) * F.V
      = (F.Uᵀ * F.U) * F.sigmaMatrix * (F.Vᵀ * F.V) := by simp only [Matrix.mul_assoc]
    _ = F.sigmaMatrix := by rw [(Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hF.1,
        (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hF.2.1, Matrix.one_mul, Matrix.mul_one]
private lemma singularValues_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] (em : m₂ ≃ m₁) (en : n₂ ≃ n₁)
    (A : Matrix m₁ n₁ ℝ) : (Matrix.toEuclideanLin (A.submatrix em en)).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
  let Um := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ em.symm
  let Un := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ en
  have hlin : Matrix.toEuclideanLin (A.submatrix em en) =
      (Um : EuclideanSpace ℝ m₁ →ₗ[ℝ] EuclideanSpace ℝ m₂) ∘ₗ Matrix.toEuclideanLin A ∘ₗ
        (Un : EuclideanSpace ℝ n₂ →ₗ[ℝ] EuclideanSpace ℝ n₁) := by
    ext x i₂; simp only [LinearMap.comp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Um, Un]
    exact Fintype.sum_equiv en _ _ fun _ ↦ by simp
  rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]
private lemma submatrix_eq_zero_iff {m₁ m₂ n₁ n₂ : Type*} (em : m₂ ≃ m₁) (en : n₂ ≃ n₁)
    (M : Matrix m₁ n₁ ℝ) : M.submatrix em en = 0 ↔ M = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using congrFun (congrFun h (em.symm i)) (en.symm j),
    fun h ↦ by simp [h]⟩
private lemma trace_transpose_mul_submatrix {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (e₁ : α₂ ≃ α₁) (e₂ : β₂ ≃ β₁) (M N : Matrix α₁ β₁ ℝ) :
    ((M.submatrix e₁ e₂)ᵀ * N.submatrix e₁ e₂).trace = (Mᵀ * N).trace := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  exact Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl
private lemma conj_orthogonal_eq_zero_iff {p : Type*} [Fintype p] [DecidableEq p]
    {Q : Matrix p p ℝ} (hQ1 : Q * Qᵀ = 1) (M : Matrix p p ℝ) : Qᵀ * M * Q = 0 ↔ M = 0 :=
  ⟨fun h0 ↦ by calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul],
    fun h0 ↦ by rw [h0, Matrix.mul_zero, Matrix.zero_mul]⟩
open scoped Matrix.Norms.Frobenius
private lemma frobenius_real_inner_eq_trace_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (M N : Matrix α β ℝ) : ⟪M, N⟫_ℝ = (Mᵀ * N).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul M N
private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp only [sq]
private lemma exists_svd_block_isometry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    ∃ (Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix (Fin X.rank ⊕ Fin (Fintype.card m - X.rank))
          (Fin X.rank ⊕ Fin (Fintype.card n - X.rank)) ℝ) (d : Fin X.rank → ℝ),
      (∀ i, 0 < d i) ∧ Antitone d ∧
      (∀ i : Fin X.rank, d i = (Matrix.toEuclideanLin X).singularValues i) ∧
      Φ X = Matrix.fromBlocks (Matrix.diagonal d) 0 0 0 ∧
      (∀ A B, ⟪Φ A, Φ B⟫_ℝ = ⟪A, B⟫_ℝ) ∧ (∀ A, ‖Φ A‖ = ‖A‖) ∧ (∀ A, (Φ A).rank = A.rank) ∧
      (∀ A, (Matrix.toEuclideanLin (Φ A)).singularValues =
        (Matrix.toEuclideanLin A).singularValues) ∧
      (∀ W, W ∈ lowRankNormalSubspace X ↔ Φ W ∈ lowRankNormalSubspace (Φ X)) ∧
      (∀ Z, Z ∈ lowRankTangentSubspace X ↔ Φ Z ∈ lowRankTangentSubspace (Φ X)) := by
  let p := Fintype.card m; let q := Fintype.card n; let s := X.rank
  have hs_p : s ≤ p := X.rank_le_card_height; have hs_q : s ≤ q := X.rank_le_card_width
  let em : m ≃ Fin p := Fintype.equivFin m; let en : n ≃ Fin q := Fintype.equivFin n
  let ep : Fin s ⊕ Fin (p - s) ≃ Fin p := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs_p))
  let eq : Fin s ⊕ Fin (q - s) ≃ Fin q := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs_q))
  let X₀ : Matrix (Fin p) (Fin q) ℝ := X.submatrix em.symm en.symm
  have hX₀_rank : X₀.rank = s := by dsimp [X₀, s]; rw [Matrix.rank_submatrix]
  obtain ⟨F, hF⟩ : ∃ F, F.IsFullSVD X₀ := ⟨canonicalFullSVD X₀, isFullSVD_canonicalFullSVD X₀⟩
  have hUt_orth := transpose_mem_orthogonalGroup hF.1
  have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hF.1
  have hUUt := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hF.1
  have hVtV := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hF.2.1
  have hVVt := (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hF.2.1
  let Ψ : Matrix m n ℝ → Matrix (Fin p) (Fin q) ℝ := fun A ↦ F.Uᵀ * A.reindex em en * F.V
  have hΨ_tmul (A B) : (Ψ A)ᵀ * Ψ B = F.Vᵀ * (Aᵀ * B).submatrix en.symm en.symm * F.V := by
    simp only [Ψ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.reindex_apply]
    calc F.Vᵀ * ((A.submatrix em.symm en.symm)ᵀ * F.U) *
          (F.Uᵀ * B.submatrix em.symm en.symm * F.V)
        = F.Vᵀ * ((A.submatrix em.symm en.symm)ᵀ * (F.U * F.Uᵀ) *
            B.submatrix em.symm en.symm) * F.V := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hUUt, Matrix.mul_one, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have hΨ_mult (A B) : Ψ A * (Ψ B)ᵀ = F.Uᵀ * (A * Bᵀ).submatrix em.symm em.symm * F.U := by
    simp only [Ψ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.reindex_apply]
    calc (F.Uᵀ * A.submatrix em.symm en.symm * F.V) *
          (F.Vᵀ * ((B.submatrix em.symm en.symm)ᵀ * F.U))
        = F.Uᵀ * (A.submatrix em.symm en.symm * (F.V * F.Vᵀ) *
            (B.submatrix em.symm en.symm)ᵀ) * F.U := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hVVt, Matrix.mul_one, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  let Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix (Fin s ⊕ Fin (p - s)) (Fin s ⊕ Fin (q - s)) ℝ :=
    { toFun := fun A ↦ (Ψ A).submatrix ep eq
      invFun := fun B ↦ (F.U * B.reindex ep eq * F.Vᵀ).submatrix em en
      left_inv := fun A ↦ by
        have h1 : ((Ψ A).submatrix ep eq).reindex ep eq = Ψ A := by ext; simp [reindex_apply]
        have h2 : F.U * Ψ A * F.Vᵀ = A.reindex em en := by
          calc F.U * (F.Uᵀ * A.reindex em en * F.V) * F.Vᵀ
              = (F.U * F.Uᵀ) * A.reindex em en * (F.V * F.Vᵀ) := by simp only [Matrix.mul_assoc]
            _ = A.reindex em en := by rw [hUUt, hVVt, Matrix.one_mul, Matrix.mul_one]
        dsimp only; rw [h1, h2]; ext; simp [Matrix.reindex_apply]
      right_inv := fun B ↦ by
        have h1 : ((F.U * B.reindex ep eq * F.Vᵀ).submatrix em en).reindex em en =
            F.U * B.reindex ep eq * F.Vᵀ := by ext; simp [Matrix.reindex_apply]
        have h2 : F.Uᵀ * (F.U * B.reindex ep eq * F.Vᵀ) * F.V = B.reindex ep eq := by
          calc F.Uᵀ * (F.U * B.reindex ep eq * F.Vᵀ) * F.V
              = (F.Uᵀ * F.U) * B.reindex ep eq * (F.Vᵀ * F.V) := by simp only [Matrix.mul_assoc]
            _ = B.reindex ep eq := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
        dsimp only [Ψ]; rw [h1, h2]; ext; simp [Matrix.reindex_apply]
      map_add' := fun A B ↦ by
        dsimp only [Ψ]
        rw [reindex_apply, show (A + B).submatrix em.symm en.symm =
          A.submatrix em.symm en.symm + B.submatrix em.symm en.symm from rfl,
          Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c A ↦ by
        dsimp only [Ψ, RingHom.id_apply]
        rw [reindex_apply, show (c • A).submatrix em.symm en.symm =
          c • A.submatrix em.symm en.symm from rfl,
          Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let d : Fin s → ℝ := fun i ↦ F.s ⟨i.1, lt_min (i.2.trans_le hs_p) (i.2.trans_le hs_q)⟩
  have hd_pos (i : Fin s) : 0 < d i := by
    change 0 < F.toThin.s ⟨i.1, lt_min (i.2.trans_le hs_p) (i.2.trans_le hs_q)⟩
    rw [hF.toOrderedThinSVD.singularValues_pos_iff_lt_rank]; simp [hX₀_rank]
  have hd_sv (i : Fin s) : d i = (Matrix.toEuclideanLin X).singularValues i := by
    dsimp only [d]; rw [hF.singularValues_eq]
    dsimp only [X₀]; rw [singularValues_submatrix_equiv]
  have hΦX : Φ X = Matrix.fromBlocks (Matrix.diagonal d) 0 0 0 := by
    change (F.Uᵀ * X₀ * F.V).submatrix ep eq = Matrix.fromBlocks (Matrix.diagonal d) 0 0 0
    rw [fullSVD_conj_eq_sigmaMatrix hF]; ext (i₁ | i₂) (j₁ | j₂)
    · simp only [Matrix.submatrix_apply, ep, eq, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, FullSVD.sigmaMatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases hij : i₁ = j₁
      · subst hij; simp [d]
      · simp [hij, show i₁.1 ≠ j₁.1 from fun h ↦ hij (Fin.ext h)]
    · simp [ep, eq, FullSVD.sigmaMatrix_apply, show i₁.1 ≠ s + j₂.1 by omega]
    · simp [ep, eq, FullSVD.sigmaMatrix_apply, show s + i₂.1 ≠ j₁.1 by omega]
    · simp only [Matrix.submatrix_apply, ep, eq, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd, FullSVD.sigmaMatrix_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      split_ifs with h
      · let k : Fin (min p q) := ⟨s + i₂.1, by omega⟩
        have hnp : ¬ 0 < F.toThin.s k := fun hp ↦ (by omega : ¬ (s + i₂.1 < X₀.rank))
          ((hF.toOrderedThinSVD.singularValues_pos_iff_lt_rank k).mp hp)
        exact le_antisymm (not_lt.mp hnp) (hF.2.2.1 k)
      · rfl
  have hΦ_inner (A B) : ⟪Φ A, Φ B⟫_ℝ = ⟪A, B⟫_ℝ := by
    rw [frobenius_real_inner_eq_trace_transpose_mul, frobenius_real_inner_eq_trace_transpose_mul]
    change (((Ψ A).submatrix ep eq)ᵀ * (Ψ B).submatrix ep eq).trace = (Aᵀ * B).trace
    rw [trace_transpose_mul_submatrix ep eq, hΨ_tmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hVVt, Matrix.one_mul]; exact Fintype.sum_equiv en.symm _ _ fun _ ↦ rfl
  have hΦ_norm (A) : ‖Φ A‖ = ‖A‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hΦ_inner]
  have hΦ_rank (A) : (Φ A).rank = A.rank := by
    change ((Ψ A).submatrix ep eq).rank = A.rank
    rw [Matrix.rank_submatrix, rank_mul_orthogonal_right _ hF.2.1,
      rank_mul_orthogonal_left hUt_orth, Matrix.rank_reindex]
  have hΦ_sv (A) : (Matrix.toEuclideanLin (Φ A)).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
    change (Matrix.toEuclideanLin ((Ψ A).submatrix ep eq)).singularValues = _
    rw [singularValues_submatrix_equiv ep eq]
    exact (Matrix.singularValues_toEuclideanLin_mul_unitary _
      ⟨F.V, mem_unitaryGroup_of_mem_orthogonalGroup hF.2.1⟩).trans <|
      (Matrix.singularValues_toEuclideanLin_unitary_mul _
        ⟨F.Uᵀ, mem_unitaryGroup_of_mem_orthogonalGroup hUt_orth⟩).trans
        (singularValues_submatrix_equiv em.symm en.symm A)
  have hΦ_norm_sub (W) : W ∈ lowRankNormalSubspace X ↔ Φ W ∈ lowRankNormalSubspace (Φ X) := by
    simp only [mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero]
    have hleft : (Φ X)ᵀ * Φ W = 0 ↔ Xᵀ * W = 0 := by
      change ((Ψ X).submatrix ep eq)ᵀ * (Ψ W).submatrix ep eq = 0 ↔ Xᵀ * W = 0
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, submatrix_eq_zero_iff,
        hΨ_tmul, conj_orthogonal_eq_zero_iff hVVt, submatrix_eq_zero_iff]
    have hright : Φ X * (Φ W)ᵀ = 0 ↔ X * Wᵀ = 0 := by
      change (Ψ X).submatrix ep eq * ((Ψ W).submatrix ep eq)ᵀ = 0 ↔ X * Wᵀ = 0
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, submatrix_eq_zero_iff,
        hΨ_mult, conj_orthogonal_eq_zero_iff hUUt, submatrix_eq_zero_iff]
    rw [hleft, hright]
  have hΦ_tan_sub (Z) : Z ∈ lowRankTangentSubspace X ↔ Φ Z ∈ lowRankTangentSubspace (Φ X) := by
    change Z ∈ (lowRankTangentSubspace X : Set _) ↔ Φ Z ∈ (lowRankTangentSubspace (Φ X) : Set _)
    rw [← setOf_frobenius_inner_lowRankNormalSubspace_eq_zero X,
      ← setOf_frobenius_inner_lowRankNormalSubspace_eq_zero (Φ X)]; simp only [mem_ofPred_eq]
    refine ⟨fun h W' hW' ↦ ?_, fun h W hW ↦ hΦ_inner W Z ▸ h (Φ W) ((hΦ_norm_sub W).mp hW)⟩
    rw [← Φ.apply_symm_apply W', hΦ_inner]
    exact h (Φ.symm W') ((hΦ_norm_sub _).mpr (by simpa using hW'))
  exact ⟨Φ, d, hd_pos, fun _ _ hij ↦ hF.2.2.2.1 hij, hd_sv, hΦX, hΦ_inner, hΦ_norm, hΦ_rank,
    hΦ_sv, hΦ_norm_sub, hΦ_tan_sub⟩
private lemma mem_lowRankNormalSubspace_fromBlocks_diagonal_iff
    {s : ℕ} {p₂ q₂ : Type*} [Fintype p₂] [Fintype q₂] [DecidableEq p₂] [DecidableEq q₂]
    {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {W : Matrix (Fin s ⊕ p₂) (Fin s ⊕ q₂) ℝ} :
    W ∈ lowRankNormalSubspace
        (fromBlocks (diagonal d) (0 : Matrix (Fin s) q₂ ℝ) (0 : Matrix p₂ (Fin s) ℝ) 0) ↔
      W = fromBlocks 0 0 0 W.toBlocks₂₂ := by
  rw [mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero]
  have hW := (fromBlocks_toBlocks W).symm
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hWeq ↦ by rw [hWeq]; simp [fromBlocks_transpose,
    fromBlocks_multiply]⟩
  (conv_lhs at h1 => rw [hW]); (conv_lhs at h2 => rw [hW])
  simp only [fromBlocks_transpose, diagonal_transpose, transpose_zero, fromBlocks_multiply,
    Matrix.zero_mul, add_zero] at h1 h2
  have h11 : W.toBlocks₁₁ = 0 := Matrix.ext fun i j ↦ by
    simpa [(hd i).ne'] using congrFun (congrFun h1 (.inl i)) (.inl j)
  have h12 : W.toBlocks₁₂ = 0 := Matrix.ext fun i j ↦ by
    simpa [(hd i).ne'] using congrFun (congrFun h1 (.inl i)) (.inr j)
  have h21 : W.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ by
    simpa [(hd j).ne'] using congrFun (congrFun h2 (.inl j)) (.inr i)
  exact hW.trans (by rw [h11, h12, h21])
private lemma mem_lowRankTangentSubspace_fromBlocks_diagonal_iff
    {s : ℕ} {p₂ q₂ : Type*} [Fintype p₂] [Fintype q₂] [DecidableEq p₂] [DecidableEq q₂]
    {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {Z : Matrix (Fin s ⊕ p₂) (Fin s ⊕ q₂) ℝ} :
    Z ∈ lowRankTangentSubspace
        (fromBlocks (diagonal d) (0 : Matrix (Fin s) q₂ ℝ) (0 : Matrix p₂ (Fin s) ℝ) 0) ↔
      Z.toBlocks₂₂ = 0 := by
  rw [← SetLike.mem_coe, ← setOf_frobenius_inner_lowRankNormalSubspace_eq_zero, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun hZ22 W hW ↦ ?_⟩
  · let W₀ : Matrix (Fin s ⊕ p₂) (Fin s ⊕ q₂) ℝ := fromBlocks 0 0 0 Z.toBlocks₂₂
    have h0 := h W₀ ((mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd).mpr rfl)
    have hsum : (∑ i : Fin s ⊕ p₂, ∑ j : Fin s ⊕ q₂, W₀ i j * Z i j) =
        ∑ i : p₂, ∑ j : q₂, (Z.toBlocks₂₂ i j) ^ 2 := by
      simp [W₀, Fintype.sum_sum_type, sq, Matrix.toBlocks₂₂]
    rw [frobenius_real_inner_eq_sum_mul, hsum] at h0; ext i j
    exact sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans <|
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans h0.le) (sq_nonneg _)
  · rw [(mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd).mp hW,
      frobenius_real_inner_eq_sum_mul]
    have hZ : Z = fromBlocks Z.toBlocks₁₁ Z.toBlocks₁₂ Z.toBlocks₂₁ 0 :=
      hZ22 ▸ (fromBlocks_toBlocks Z).symm
    conv_lhs => enter [2, i, 2, j]; rw [hZ]
    simp [Fintype.sum_sum_type]
/-- Every matrix in `Matrix.lowRankNormalSubspace L` has rank at most `min |m| |n| - L.rank`. -/
theorem rank_le_min_card_sub_rank_of_mem_lowRankNormalSubspace
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {L W : Matrix m n ℝ} (hW : W ∈ lowRankNormalSubspace L) :
    W.rank ≤ min (Fintype.card m) (Fintype.card n) - L.rank := by
  obtain ⟨Φ, d, hd_pos, _, _, hΦL, _, _, hΦ_rank, _, hΦ_ns, _⟩ := exists_svd_block_isometry L
  have hblk := (mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd_pos).mp
    (hΦL ▸ (hΦ_ns W).mp hW)
  have hrank_eq : W.rank = ((Φ W).toBlocks₂₂).rank :=
    (hΦ_rank W).symm.trans ((congrArg Matrix.rank hblk).trans
      (by rw [rank_fromBlocks_diag, Matrix.rank_zero, zero_add]))
  have hle : ((Φ W).toBlocks₂₂).rank ≤ min (Fintype.card m - L.rank) (Fintype.card n - L.rank) :=
    le_min (by simpa using ((Φ W).toBlocks₂₂).rank_le_card_height)
      (by simpa using ((Φ W).toBlocks₂₂).rank_le_card_width)
  omega
private lemma frobenius_module_eq (m n : Type*) [Fintype m] [Fintype n] :
    @NormedSpace.toModule ℝ (Matrix m n ℝ) _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace =
      Matrix.module :=
  @Module.ext ℝ (Matrix m n ℝ) _ NormedAddCommGroup.toAddCommGroup.toAddCommMonoid _ _
    (funext fun c ↦ funext fun A ↦ sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by
      rw [inner_sub_left]; exact sub_eq_zero.mpr
        ((@inner_smul_left ℝ (Matrix m n ℝ) _ _ _ A _ c).trans
          (Matrix.frobenius_inner_smul_left c A _).symm))))
private lemma normedSpace_eq_of_toModule_eq {E : Type*} [SeminormedAddCommGroup E]
    (ns1 ns2 : NormedSpace ℝ E) (h : ns1.toModule = ns2.toModule) : ns1 = ns2 := by
  cases ns1; cases ns2; cases h; rfl
private lemma frobenius_normedSpace_eq (m n : Type*) [Fintype m] [Fintype n] :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace =
      (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix m n ℝ)) :=
  normedSpace_eq_of_toModule_eq _ _ (frobenius_module_eq m n)
private lemma frobenius_topologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n] :
    (Matrix.frobeniusSeminormedAddCommGroup :
      SeminormedAddCommGroup (Matrix m n ℝ)).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceMatrix := rfl
private lemma frobenius_finiteDimensional (m n : Type*) [Fintype m] [Fintype n] :
    @FiniteDimensional ℝ (Matrix m n ℝ) _ _
      (Matrix.frobeniusInnerProductSpace
        (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace.toModule :=
  frobenius_module_eq m n ▸ (inferInstance : FiniteDimensional ℝ (Matrix m n ℝ))
end BlockSVD
end Matrix
/-! ### 2. Bouligand Tangent, Fréchet Normal, and Mordukhovich Normal Cones -/
namespace VariationalAnalysis
section Cones
open Matrix
private lemma matrix_mem_posTangentConeAt_iff {m n : Type*} [Finite m] [Finite n]
    {S : Set (Matrix m n ℝ)} {X V : Matrix m n ℝ} :
    V ∈ posTangentConeAt S X ↔ ∃ (t : ℕ → ℝ) (w : ℕ → Matrix m n ℝ),
      (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 V) ∧
      (∀ k, X + t k • w k ∈ S) := by
  let _ : Fintype m := Fintype.ofFinite m; let _ : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in exact mem_posTangentConeAt_iff_exists_seq_pos
private lemma matrix_mem_posTangentConeAt_iff_eventually {m n : Type*} [Finite m] [Finite n]
    {S : Set (Matrix m n ℝ)} {X V : Matrix m n ℝ} :
    V ∈ posTangentConeAt S X ↔ ∃ (t : ℕ → ℝ) (w : ℕ → Matrix m n ℝ),
      (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 V) ∧
      (∀ᶠ k in atTop, X + t k • w k ∈ S) := by
  let _ : Fintype m := Fintype.ofFinite m; let _ : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in exact mem_posTangentConeAt_iff_exists_seq_pos_eventually
private lemma tendsto_matrix_iff_forall_entry {α m n : Type*} {l : Filter α}
    {u : α → Matrix m n ℝ} {A : Matrix m n ℝ} :
    Tendsto u l (𝓝 A) ↔ ∀ i j, Tendsto (fun k ↦ u k i j) l (𝓝 (A i j)) :=
  (tendsto_pi_nhds (f := fun k i j ↦ u k i j)).trans (forall_congr' fun _ ↦ tendsto_pi_nhds)
private lemma tendsto_matrix_mul {α l m n : Type*} [Fintype m] {f : Filter α}
    {u : α → Matrix l m ℝ} {v : α → Matrix m n ℝ} {A : Matrix l m ℝ} {B : Matrix m n ℝ}
    (hu : Tendsto u f (𝓝 A)) (hv : Tendsto v f (𝓝 B)) :
    Tendsto (fun k ↦ u k * v k) f (𝓝 (A * B)) :=
  (continuous_fst.matrix_mul continuous_snd).tendsto (A, B) |>.comp (hu.prodMk_nhds hv)
private lemma posTangentConeAt_lowRankSet_block {s r p₂ q₂ : ℕ} (hs : s ≤ r)
    {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) :
    posTangentConeAt (Matrix.lowRankSet (Fin s ⊕ Fin p₂) (Fin s ⊕ Fin q₂) r)
        (fromBlocks (diagonal d) (0 : Matrix (Fin s) (Fin q₂) ℝ)
          (0 : Matrix (Fin p₂) (Fin s) ℝ) 0) = {H | H.toBlocks₂₂.rank ≤ r - s} := by
  let X_blk : Matrix (Fin s ⊕ Fin p₂) (Fin s ⊕ Fin q₂) ℝ := fromBlocks (diagonal d) 0 0 0
  ext H; simp only [mem_ofPred_eq]; refine ⟨fun hH ↦ ?_, fun hH22 ↦ ?_⟩
  · obtain ⟨t, V, ht_pos, ht0, hVH, hmem⟩ := matrix_mem_posTangentConeAt_iff.mp hH
    have hVH_ent := tendsto_matrix_iff_forall_entry.mp hVH
    let A : ℕ → Matrix (Fin s) (Fin s) ℝ := fun k ↦ diagonal d + t k • (V k).toBlocks₁₁
    have hV11 : Tendsto (fun k ↦ (V k).toBlocks₁₁) atTop (𝓝 H.toBlocks₁₁) :=
      tendsto_matrix_iff_forall_entry.mpr fun i j ↦ hVH_ent (.inl i) (.inl j)
    have hV12 : Tendsto (fun k ↦ (V k).toBlocks₁₂) atTop (𝓝 H.toBlocks₁₂) :=
      tendsto_matrix_iff_forall_entry.mpr fun i j ↦ hVH_ent (.inl i) (.inr j)
    have hV21 : Tendsto (fun k ↦ (V k).toBlocks₂₁) atTop (𝓝 H.toBlocks₂₁) :=
      tendsto_matrix_iff_forall_entry.mpr fun i j ↦ hVH_ent (.inr i) (.inl j)
    have hV22 : Tendsto (fun k ↦ (V k).toBlocks₂₂) atTop (𝓝 H.toBlocks₂₂) :=
      tendsto_matrix_iff_forall_entry.mpr fun i j ↦ hVH_ent (.inr i) (.inr j)
    have hA_lim : Tendsto A atTop (𝓝 (diagonal d)) := by
      simpa [A] using tendsto_const_nhds.add (ht0.smul hV11)
    have hdet_lim := (continuous_id.matrix_det.tendsto (diagonal d)).comp hA_lim
    have hdet_ne : (diagonal d).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ ↦ hd i).ne'
    have hA_inv_lim : Tendsto (fun k ↦ (A k)⁻¹) atTop (𝓝 (diagonal d)⁻¹) := by
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']; exact (hdet_lim.inv₀ hdet_ne).smul
        ((continuous_id.matrix_adjugate.tendsto (diagonal d)).comp hA_lim)
    let S := fun k ↦ (V k).toBlocks₂₂ - t k • ((V k).toBlocks₂₁ * (A k)⁻¹ * (V k).toBlocks₁₂)
    have hS_lim : Tendsto S atTop (𝓝 H.toBlocks₂₂) := by
      simpa [S] using hV22.sub
        (ht0.smul (tendsto_matrix_mul (tendsto_matrix_mul hV21 hA_inv_lim) hV12))
    refine (Matrix.isClosed_lowRankSet (r - s)).mem_of_tendsto hS_lim ?_
    filter_upwards [hdet_lim.eventually_ne hdet_ne] with k hk
    have hAk : IsUnit (A k).det := hk.isUnit
    let Bk := t k • (V k).toBlocks₁₂; let Ck := t k • (V k).toBlocks₂₁
    let Dk := t k • (V k).toBlocks₂₂
    have hYk : X_blk + t k • V k = fromBlocks (A k) Bk Ck Dk := by
      ext i j; cases i <;> cases j <;> simp [X_blk, A, Bk, Ck, Dk, Matrix.toBlocks₁₁,
        Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    have helim : fromBlocks 1 0 (-(Ck * (A k)⁻¹)) 1 *
        (fromBlocks (A k) Bk Ck Dk * fromBlocks 1 (-((A k)⁻¹ * Bk)) 0 1) =
        fromBlocks (A k) 0 0 (Dk - Ck * (A k)⁻¹ * Bk) := by
      simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg]
      rw [← Matrix.mul_assoc (A k), Matrix.mul_nonsing_inv (A k) hAk, Matrix.one_mul,
        neg_add_cancel, Matrix.mul_zero, neg_zero, zero_add, Matrix.mul_assoc Ck,
        Matrix.nonsing_inv_mul (A k) hAk, Matrix.mul_one, neg_add_cancel,
        ← Matrix.mul_assoc Ck, sub_eq_neg_add]
    have hrank_le : (fromBlocks (A k) 0 0 (Dk - Ck * (A k)⁻¹ * Bk)).rank ≤ r :=
      helim ▸ (Matrix.rank_mul_le_right _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (hYk ▸ mem_lowRankSet_iff.mp (hmem k)))
    have hsmul_eq : Dk - Ck * (A k)⁻¹ * Bk = t k • S k := by
      simp only [Dk, Ck, Bk, S, smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [rank_fromBlocks_diag, rank_eq_card_of_isUnit_det hAk, Fintype.card_fin, hsmul_eq,
      rank_smul_eq_of_ne_zero (ht_pos k).ne'] at hrank_le
    exact mem_lowRankSet_iff.mpr (by omega)
  · let Dinv : Matrix (Fin s) (Fin s) ℝ := diagonal fun i ↦ (d i)⁻¹
    have hdD : diagonal d * Dinv = 1 := by
      simp [Dinv, diagonal_mul_diagonal, mul_inv_cancel₀ (hd _).ne']
    have hDd : Dinv * diagonal d = 1 := by
      simp [Dinv, diagonal_mul_diagonal, inv_mul_cancel₀ (hd _).ne']
    let ξ : ℝ → Matrix (Fin s ⊕ Fin p₂) (Fin s ⊕ Fin q₂) ℝ := fun t ↦
      fromBlocks 1 0 (t • (H.toBlocks₂₁ * Dinv)) 1 *
        (fromBlocks (diagonal d + t • H.toBlocks₁₁) 0 0 (t • H.toBlocks₂₂) *
          fromBlocks 1 (t • (Dinv * H.toBlocks₁₂)) 0 1)
    let Q₁ : Matrix (Fin s ⊕ Fin p₂) (Fin s ⊕ Fin q₂) ℝ :=
      fromBlocks 0 (H.toBlocks₁₁ * (Dinv * H.toBlocks₁₂))
        (H.toBlocks₂₁ * Dinv * H.toBlocks₁₁) (H.toBlocks₂₁ * Dinv * H.toBlocks₁₂)
    let Q₂ : Matrix (Fin s ⊕ Fin p₂) (Fin s ⊕ Fin q₂) ℝ :=
      fromBlocks 0 0 0 ((H.toBlocks₂₁ * Dinv) * (H.toBlocks₁₁ * (Dinv * H.toBlocks₁₂)))
    have hξ_mem : ∀ t, ξ t ∈ Matrix.lowRankSet (Fin s ⊕ Fin p₂) (Fin s ⊕ Fin q₂) r := fun t ↦ by
      refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans ?_)
      rw [rank_fromBlocks_diag]
      have h1 : (diagonal d + t • H.toBlocks₁₁).rank ≤ s := by
        simpa using (diagonal d + t • H.toBlocks₁₁).rank_le_card_width
      have h2 := (rank_smul_le t H.toBlocks₂₂).trans hH22; omega
    have hξ_poly : ∀ t : ℝ, ξ t = X_blk + t • H + (t ^ 2) • Q₁ + (t ^ 3) • Q₂ := fun t ↦ by
      conv_rhs => rw [(fromBlocks_toBlocks H).symm]
      simp only [ξ, X_blk, Q₁, Q₂, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
        smul_zero, ← Matrix.mul_assoc (diagonal d), hdD, Matrix.mul_assoc H.toBlocks₂₁, hDd]
      ext i j; cases i <;> cases j <;>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
    refine mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi (Filter.Eventually.of_forall hξ_mem) ?_
    have hcont : Continuous (fun t : ℝ ↦ H + t • Q₁ + (t ^ 2) • Q₂) :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        ((continuous_id.pow 2).smul continuous_const)
    refine (by simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)) :
      Tendsto (fun t : ℝ ↦ H + t • Q₁ + (t ^ 2) • Q₂) (𝓝[>] 0) (𝓝 H)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); rw [hξ_poly t]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hne : t ≠ 0 := ht.ne'; field_simp [hne]; ring
private lemma posTangentConeAt_subset_nhds {m n : Type*} [Finite m] [Finite n]
    {S₁ S₂ : Set (Matrix m n ℝ)} {X : Matrix m n ℝ} (h : S₁ =ᶠ[𝓝 X] S₂) :
    posTangentConeAt S₁ X ⊆ posTangentConeAt S₂ X := by
  intro V hV; obtain ⟨t, w, ht, ht0, hw, hmem⟩ := matrix_mem_posTangentConeAt_iff_eventually.mp hV
  have hlim : Tendsto (fun k ↦ X + t k • w k) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.add (ht0.smul hw)
  exact matrix_mem_posTangentConeAt_iff_eventually.mpr ⟨t, w, ht, ht0, hw,
    by filter_upwards [hmem, hlim.eventually h] with _ hk heq using heq.mp hk⟩
private lemma posTangentConeAt_congr_nhds {m n : Type*} [Finite m] [Finite n]
    {S₁ S₂ : Set (Matrix m n ℝ)} {X : Matrix m n ℝ} (h : S₁ =ᶠ[𝓝 X] S₂) :
    posTangentConeAt S₁ X = posTangentConeAt S₂ X :=
  Subset.antisymm (posTangentConeAt_subset_nhds h) (posTangentConeAt_subset_nhds h.symm)

open scoped Matrix.Norms.Frobenius
private lemma matrix_innerFrechetNormalCone_eq_polar {m n : Type*} [Fintype m] [Fintype n]
    {S : Set (Matrix m n ℝ)} {X : Matrix m n ℝ} (hX : X ∈ S) :
    innerFrechetNormalCone S X = Optimization.polarCone (posTangentConeAt S X) := by
  convert @innerFrechetNormalCone_eq_optimizationPolarCone_posTangentConeAt
    (Matrix m n ℝ) _ _ (frobenius_finiteDimensional m n) S X hX
  exacts [(frobenius_module_eq m n).symm, (frobenius_topologicalSpace_eq m n).symm]
private lemma matrix_isNormallyRegularAt_iff {m n : Type*} [Fintype m] [Fintype n]
    {S : Set (Matrix m n ℝ)} {X : Matrix m n ℝ} :
    IsNormallyRegularAt S X ↔
      X ∈ S ∧ innerLimitingNormalCone S X = innerFrechetNormalCone S X := by
  convert @isNormallyRegularAt_iff_innerLimitingNormalCone_eq (Matrix m n ℝ) _ _ _ S X
  exact (frobenius_normedSpace_eq m n).symm
private lemma innerFrechetNormalCone_congr_nhds {m n : Type*} [Fintype m] [Fintype n]
    {S₁ S₂ : Set (Matrix m n ℝ)} {X : Matrix m n ℝ} (h : S₁ =ᶠ[𝓝 X] S₂) :
    innerFrechetNormalCone S₁ X = innerFrechetNormalCone S₂ X := by
  have hmem : X ∈ S₁ ↔ X ∈ S₂ := mem_of_mem_nhds h
  by_cases hX₁ : X ∈ S₁
  · rw [matrix_innerFrechetNormalCone_eq_polar hX₁,
      matrix_innerFrechetNormalCone_eq_polar (hmem.mp hX₁), posTangentConeAt_congr_nhds h]
  · ext V; simp only [mem_innerFrechetNormalCone_iff_exists_pos, hX₁, mt hmem.mpr hX₁, false_and]
private lemma continuous_of_linearEquiv_norm {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix m' n' ℝ) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖) : Continuous Φ :=
  (Isometry.of_dist_eq fun A B ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]).continuous
private lemma mem_posTangentConeAt_isometry_iff {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix m' n' ℝ) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖)
    (S : Set (Matrix m' n' ℝ)) (X H : Matrix m n ℝ) :
    H ∈ posTangentConeAt (Φ ⁻¹' S) X ↔ Φ H ∈ posTangentConeAt S (Φ X) := by
  have hcont := continuous_of_linearEquiv_norm Φ hnorm
  have hcont_s := continuous_of_linearEquiv_norm Φ.symm fun B ↦ by
    rw [← hnorm (Φ.symm B), Φ.apply_symm_apply]
  simp only [matrix_mem_posTangentConeAt_iff]
  refine ⟨fun ⟨t, w, ht, ht0, hw, hmem⟩ ↦ ⟨t, fun k ↦ Φ (w k), ht, ht0, (hcont.tendsto H).comp hw,
    fun k ↦ by simpa [map_add, map_smul] using hmem k⟩,
    fun ⟨t, w, ht, ht0, hw, hmem⟩ ↦ ⟨t, fun k ↦ Φ.symm (w k), ht, ht0,
      Φ.symm_apply_apply H ▸ (hcont_s.tendsto (Φ H)).comp hw,
      fun k ↦ by change Φ _ ∈ S; simpa [map_add, map_smul] using hmem k⟩⟩
private lemma mem_innerFrechetNormalCone_isometry_iff {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix m' n' ℝ)
    (hinner : ∀ A B, ⟪Φ A, Φ B⟫_ℝ = ⟪A, B⟫_ℝ) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖)
    (S : Set (Matrix m' n' ℝ)) (X V : Matrix m n ℝ) :
    V ∈ innerFrechetNormalCone (Φ ⁻¹' S) X ↔ Φ V ∈ innerFrechetNormalCone S (Φ X) := by
  simp only [mem_innerFrechetNormalCone_iff_exists_pos, mem_preimage]
  refine ⟨fun ⟨hX, hb⟩ ↦ ⟨hX, fun ε hε ↦ ?_⟩, fun ⟨hX, hb⟩ ↦ ⟨hX, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := hb ε hε; refine ⟨δ, hδ, fun Y' hY' hn ↦ ?_⟩
    have hi := hball (Φ.symm Y') (by simpa using hY')
      (by rwa [← hnorm, map_sub, Φ.apply_symm_apply])
    rwa [← hinner V, ← hnorm (Φ.symm Y' - X), map_sub, Φ.apply_symm_apply] at hi
  · obtain ⟨δ, hδ, hball⟩ := hb ε hε; refine ⟨δ, hδ, fun Y hY hn ↦ ?_⟩
    have hi := hball (Φ Y) hY (by rwa [← map_sub, hnorm]); rwa [← map_sub, hinner, hnorm] at hi
private lemma mem_innerLimitingNormalCone_isometry_iff {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix m' n' ℝ)
    (hinner : ∀ A B, ⟪Φ A, Φ B⟫_ℝ = ⟪A, B⟫_ℝ) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖)
    (S : Set (Matrix m' n' ℝ)) (X V : Matrix m n ℝ) :
    V ∈ innerLimitingNormalCone (Φ ⁻¹' S) X ↔ Φ V ∈ innerLimitingNormalCone S (Φ X) := by
  have hcont := continuous_of_linearEquiv_norm Φ hnorm
  have hcont_s := continuous_of_linearEquiv_norm Φ.symm fun B ↦ by
    rw [← hnorm (Φ.symm B), Φ.apply_symm_apply]
  simp only [mem_innerLimitingNormalCone_iff_exists_seq]
  refine ⟨fun ⟨u, w, huS, huX, hwV, hmem⟩ ↦ ⟨fun k ↦ Φ (u k), fun k ↦ Φ (w k), huS,
      (hcont.tendsto X).comp huX, (hcont.tendsto V).comp hwV, fun k ↦
        (mem_innerFrechetNormalCone_isometry_iff Φ hinner hnorm S (u k) (w k)).mp (hmem k)⟩,
    fun ⟨u, w, huS, huX, hwV, hmem⟩ ↦ ⟨fun k ↦ Φ.symm (u k), fun k ↦ Φ.symm (w k),
      fun k ↦ by simpa using huS k, Φ.symm_apply_apply X ▸ (hcont_s.tendsto (Φ X)).comp huX,
      Φ.symm_apply_apply V ▸ (hcont_s.tendsto (Φ V)).comp hwV, fun k ↦ by
        rw [mem_innerFrechetNormalCone_isometry_iff Φ hinner hnorm]; simpa using hmem k⟩⟩
/-- **Bouligand tangent cone of `Matrix.lowRankSet`**. -/
theorem posTangentConeAt_lowRankSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : ℕ} {X : Matrix m n ℝ} (hX : X ∈ Matrix.lowRankSet m n r) :
    posTangentConeAt (Matrix.lowRankSet m n r) X =
      (Matrix.lowRankTangentSubspace X : Set (Matrix m n ℝ)) +
        {W : Matrix m n ℝ | W ∈ Matrix.lowRankNormalSubspace X ∧ W.rank ≤ r - X.rank} := by
  obtain ⟨Φ, d, hd_pos, _, _, hΦX, _, hΦ_norm, hΦ_rank, _, hΦ_norm_sub, hΦ_tan_sub⟩ :=
    exists_svd_block_isometry X
  have hpre : Φ ⁻¹' Matrix.lowRankSet _ _ r = Matrix.lowRankSet m n r := by ext A; simp [hΦ_rank]
  have hadd22 : ∀ A B : Matrix (Fin X.rank ⊕ Fin (Fintype.card m - X.rank))
      (Fin X.rank ⊕ Fin (Fintype.card n - X.rank)) ℝ,
      (A + B).toBlocks₂₂ = A.toBlocks₂₂ + B.toBlocks₂₂ := fun _ _ ↦ rfl
  have hrank22 (W) (hW : W ∈ lowRankNormalSubspace X) : ((Φ W).toBlocks₂₂).rank = W.rank := by
    have hblk := (mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd_pos).mp
      (hΦX ▸ (hΦ_norm_sub W).mp hW)
    exact (show ((Φ W).toBlocks₂₂).rank =
        (fromBlocks (0 : Matrix (Fin X.rank) (Fin X.rank) ℝ) 0 0 (Φ W).toBlocks₂₂).rank by
        rw [rank_fromBlocks_diag, Matrix.rank_zero, zero_add]).trans
      ((congrArg Matrix.rank hblk.symm).trans (hΦ_rank W))
  ext H; rw [← hpre, mem_posTangentConeAt_isometry_iff Φ hΦ_norm, hΦX,
    posTangentConeAt_lowRankSet_block (mem_lowRankSet_iff.mp hX) hd_pos]
  simp only [mem_ofPred_eq, Set.mem_add, SetLike.mem_coe]
  refine ⟨fun hH22 ↦ ?_, fun ⟨Z, hZ, W, ⟨hW, hWrank⟩, hZW⟩ ↦ ?_⟩
  · refine ⟨lowRankTangentProj X H, lowRankTangentProj_mem_lowRankTangentSubspace X H,
      lowRankNormalProj X H, ⟨lowRankNormalProj_mem_lowRankNormalSubspace X H, ?_⟩,
      lowRankNormalProj_apply_add_tangent X H⟩
    have htan : (Φ (lowRankTangentProj X H)).toBlocks₂₂ = 0 :=
      (mem_lowRankTangentSubspace_fromBlocks_diagonal_iff hd_pos).mp
        (hΦX ▸ (hΦ_tan_sub _).mp (lowRankTangentProj_mem_lowRankTangentSubspace X H))
    rw [← hrank22 _ (lowRankNormalProj_mem_lowRankNormalSubspace X H),
      ← zero_add (Φ (lowRankNormalProj X H)).toBlocks₂₂, ← htan, ← hadd22, ← map_add,
      lowRankNormalProj_apply_add_tangent]; exact hH22
  · subst hZW; have hZ22 := (mem_lowRankTangentSubspace_fromBlocks_diagonal_iff hd_pos).mp
      (hΦX ▸ (hΦ_tan_sub Z).mp hZ)
    rw [map_add, hadd22, hZ22, zero_add, hrank22 W hW]; exact hWrank
/-- **Bouligand tangent cone of `Matrix.fixedRankSet`**. -/
theorem posTangentConeAt_fixedRankSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {s : ℕ} {X : Matrix m n ℝ} (hX : X ∈ Matrix.fixedRankSet m n s) :
    posTangentConeAt (Matrix.fixedRankSet m n s) X =
      (Matrix.lowRankTangentSubspace X : Set (Matrix m n ℝ)) := by
  rw [posTangentConeAt_congr_nhds (eventuallyEq_nhds_fixedRankSet_lowRankSet hX),
    posTangentConeAt_lowRankSet (fixedRankSet_subset_lowRankSet s hX),
    mem_fixedRankSet_iff.mp hX, Nat.sub_self,
    show {W : Matrix m n ℝ | W ∈ lowRankNormalSubspace X ∧ W.rank ≤ 0} = (0 : Set _) from
      Subset.antisymm
        (fun _ hW ↦ mem_singleton_iff.mpr (rank_eq_zero_iff_eq_zero.mp (Nat.le_zero.mp hW.2)))
        (singleton_subset_iff.mpr ⟨(lowRankNormalSubspace X).zero_mem, by simp⟩), add_zero]
/-- **Fréchet normal cone of `Matrix.fixedRankSet`**. -/
theorem innerFrechetNormalCone_fixedRankSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {s : ℕ} {X : Matrix m n ℝ} (hX : X ∈ Matrix.fixedRankSet m n s) :
    innerFrechetNormalCone (Matrix.fixedRankSet m n s) X =
      (Matrix.lowRankNormalSubspace X : Set (Matrix m n ℝ)) := by
  rw [matrix_innerFrechetNormalCone_eq_polar hX, posTangentConeAt_fixedRankSet hX,
    polarCone_lowRankTangentSubspace]
/-- **Fréchet normal cone of `Matrix.lowRankSet` at boundary rank `X.rank = r`**. -/
theorem innerFrechetNormalCone_lowRankSet_of_rank_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : ℕ} {X : Matrix m n ℝ} (hX : X.rank = r) :
    innerFrechetNormalCone (Matrix.lowRankSet m n r) X =
      (Matrix.lowRankNormalSubspace X : Set (Matrix m n ℝ)) := by
  have hXf : X ∈ Matrix.fixedRankSet m n r := mem_fixedRankSet_iff.mpr hX
  rw [← innerFrechetNormalCone_congr_nhds (eventuallyEq_nhds_fixedRankSet_lowRankSet hXf),
    innerFrechetNormalCone_fixedRankSet hXf]
/-- **Fréchet normal cone of `Matrix.lowRankSet` at strict interior rank `X.rank < r`**. -/
theorem innerFrechetNormalCone_lowRankSet_of_rank_lt {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {X : Matrix m n ℝ} (hX : X.rank < r) :
    innerFrechetNormalCone (Matrix.lowRankSet m n r) X = {0} := by
  classical
  have hXmem : X ∈ Matrix.lowRankSet m n r := hX.le
  refine Subset.antisymm (fun V hV ↦ ?_) (singleton_subset_iff.mpr
    (zero_mem_innerFrechetNormalCone_iff.mpr hXmem))
  rw [matrix_innerFrechetNormalCone_eq_polar hXmem, posTangentConeAt_lowRankSet hXmem,
    Optimization.mem_polarCone_iff] at hV
  have hV_norm : V ∈ lowRankNormalSubspace X := by
    change V ∈ (lowRankNormalSubspace X : Set (Matrix m n ℝ))
    rw [← polarCone_lowRankTangentSubspace X, Optimization.mem_polarCone_iff]
    exact fun Z hZ ↦ hV Z ⟨Z, hZ, 0, ⟨(lowRankNormalSubspace X).zero_mem, by simp⟩, add_zero Z⟩
  obtain ⟨Φ, d, hd_pos, _, _, hΦX, hΦ_inner, _, hΦ_rank, _, hΦ_norm_sub, _⟩ :=
    exists_svd_block_isometry X
  have hΦV_blk := (mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd_pos).mp
    (hΦX ▸ (hΦ_norm_sub V).mp hV_norm)
  have hD0 : (Φ V).toBlocks₂₂ = 0 := by
    ext a b
    let E : Matrix (Fin X.rank ⊕ Fin (Fintype.card m - X.rank))
        (Fin X.rank ⊕ Fin (Fintype.card n - X.rank)) ℝ := fromBlocks 0 0 0 (Matrix.single a b 1)
    have hE_mem (c : ℝ) : Φ.symm (c • E) ∈ lowRankNormalSubspace X ∧
        (Φ.symm (c • E)).rank ≤ r - X.rank := by
      have hcE : c • E = fromBlocks 0 0 0 (Matrix.single a b c) := by
        ext i j; cases i <;> cases j <;> simp [E, Matrix.single]
      refine ⟨by rw [hΦ_norm_sub, Φ.apply_symm_apply, hΦX,
          mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd_pos, hcE]; rfl, ?_⟩
      rw [← hΦ_rank, Φ.apply_symm_apply, hcE, rank_fromBlocks_diag, Matrix.rank_zero, zero_add]
      exact (rank_single_le_one a b c).trans (by omega)
    have hpos := hV _ ⟨0, (lowRankTangentSubspace X).zero_mem, _, hE_mem 1, zero_add _⟩
    have hneg := hV _ ⟨0, (lowRankTangentSubspace X).zero_mem, _, hE_mem (-1), zero_add _⟩
    rw [one_smul] at hpos; rw [neg_one_smul, map_neg, inner_neg_right] at hneg
    have h0 : ⟪Φ V, E⟫_ℝ = 0 := by rw [← Φ.apply_symm_apply E, hΦ_inner V (Φ.symm E)]; linarith
    rw [hΦV_blk, frobenius_real_inner_eq_sum_mul] at h0
    simpa [E, Fintype.sum_sum_type, Matrix.single, ite_and] using h0
  exact Φ.injective ((by rw [hΦV_blk, hD0]; ext i j; cases i <;> cases j <;> simp : Φ V = 0).trans
    (map_zero Φ).symm)
private def shiftIsometry (p k a : ℕ) : Matrix (Fin p) (Fin k) ℝ :=
  Matrix.of fun i t ↦ if i.1 = a + t.1 then 1 else 0
private lemma transpose_mul_shiftIsometry {p k a : ℕ} (hak : a + k ≤ p) :
    (shiftIsometry p k a)ᵀ * shiftIsometry p k a = 1 := by
  ext t₁ t₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftIsometry, Matrix.of_apply,
    Matrix.one_apply]
  by_cases ht : t₁ = t₂
  · subst ht; refine (Finset.sum_eq_single ⟨a + t₁.1, by omega⟩
      (fun i _ hi ↦ by rw [ite_eq_right fun h ↦ hi (Fin.ext h), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  · refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans (by simp [ht])
    by_cases h1 : i.1 = a + t₁.1 <;> simp [h1, show t₁.1 ≠ t₂.1 from fun h ↦ ht (Fin.ext h)]
/-- **Mordukhovich (limiting) normal cone of `Matrix.lowRankSet`**. -/
theorem innerLimitingNormalCone_lowRankSet
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : ℕ} {X : Matrix m n ℝ} (hX : X ∈ Matrix.lowRankSet m n r) :
    innerLimitingNormalCone (Matrix.lowRankSet m n r) X =
      {W : Matrix m n ℝ | W ∈ Matrix.lowRankNormalSubspace X ∧
        W.rank ≤ min (Fintype.card m) (Fintype.card n) - r} := by
  ext W; simp only [mem_ofPred_eq]; refine ⟨fun hW ↦ ?_, fun ⟨hW_norm, hW_rank⟩ ↦ ?_⟩
  · obtain ⟨u, w, huS, huX, hwW, hmem⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp hW
    have hstep (k) : w k ∈ lowRankNormalSubspace (u k) ∧
        (w k).rank ≤ min (Fintype.card m) (Fintype.card n) - r := by
      rcases lt_or_eq_of_le (mem_lowRankSet_iff.mp (huS k)) with hlt | heq
      · have hw0 : w k = 0 := by
          simpa [innerFrechetNormalCone_lowRankSet_of_rank_lt hlt] using hmem k
        exact hw0 ▸ ⟨(lowRankNormalSubspace (u k)).zero_mem, by simp⟩
      · have hwn : w k ∈ lowRankNormalSubspace (u k) := by
          simpa [innerFrechetNormalCone_lowRankSet_of_rank_eq heq] using hmem k
        exact ⟨hwn, heq ▸ rank_le_min_card_sub_rank_of_mem_lowRankNormalSubspace hwn⟩
    have huXt : Tendsto (fun k ↦ (u k)ᵀ) atTop (𝓝 Xᵀ) :=
      tendsto_matrix_iff_forall_entry.mpr fun i j ↦ (tendsto_matrix_iff_forall_entry.mp huX) j i
    have hwWt : Tendsto (fun k ↦ (w k)ᵀ) atTop (𝓝 Wᵀ) :=
      tendsto_matrix_iff_forall_entry.mpr fun i j ↦ (tendsto_matrix_iff_forall_entry.mp hwW) j i
    have h0_1 : Xᵀ * W = 0 := tendsto_nhds_unique (tendsto_matrix_mul huXt hwW) (by
      simp only [(mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero.mp (hstep _).1).1]
      exact tendsto_const_nhds)
    have h0_2 : X * Wᵀ = 0 := tendsto_nhds_unique (tendsto_matrix_mul huX hwWt) (by
      simp only [(mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero.mp (hstep _).1).2]
      exact tendsto_const_nhds)
    exact ⟨mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero.mpr ⟨h0_1, h0_2⟩,
      mem_lowRankSet_iff.mp ((Matrix.isClosed_lowRankSet _).mem_of_tendsto hwW
        (Filter.Eventually.of_forall fun k ↦ mem_lowRankSet_iff.mpr (hstep k).2))⟩
  · rcases lt_or_eq_of_le (mem_lowRankSet_iff.mp hX) with hs_lt | hs_eq
    · by_cases hr_min : r ≤ min (Fintype.card m) (Fintype.card n)
      · obtain ⟨Φ, d, hd_pos, _, _, hΦX, hΦ_inner, hΦ_norm, hΦ_rank, _, hΦ_norm_sub, _⟩ :=
          exists_svd_block_isometry X
        have hpre : Φ ⁻¹' Matrix.lowRankSet _ _ r = Matrix.lowRankSet m n r := by
          ext A; simp [hΦ_rank]
        rw [← hpre, mem_innerLimitingNormalCone_isometry_iff Φ hΦ_inner hΦ_norm, hΦX]
        have hΦW_blk := (mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd_pos).mp
          (hΦX ▸ (hΦ_norm_sub W).mp hW_norm)
        let D := (Φ W).toBlocks₂₂
        have hD_rank : D.rank ≤ min (Fintype.card m) (Fintype.card n) - r := by
          have h1 : D.rank = W.rank :=
            (show D.rank = (fromBlocks (0 : Matrix (Fin X.rank) (Fin X.rank) ℝ) 0 0 D).rank by
              rw [rank_fromBlocks_diag, Matrix.rank_zero, zero_add]).trans
              ((congrArg Matrix.rank hΦW_blk.symm).trans (hΦ_rank W))
          exact h1 ▸ hW_rank
        obtain ⟨G, hG⟩ : ∃ G, G.IsFullSVD D := ⟨canonicalFullSVD D, isFullSVD_canonicalFullSVD D⟩
        let k := r - X.rank; let m₂ := min (Fintype.card m - X.rank) (Fintype.card n - X.rank)
        let a := m₂ - k; have ha_p : a + k ≤ Fintype.card m - X.rank := by dsimp [a, m₂, k]; omega
        have ha_q : a + k ≤ Fintype.card n - X.rank := by dsimp [a, m₂, k]; omega
        have hDa : D.rank ≤ a := by dsimp [a, m₂, k]; omega
        let L := shiftIsometry (Fintype.card m - X.rank) k a
        let R := (shiftIsometry (Fintype.card n - X.rank) k a)ᵀ
        have hLtL : Lᵀ * L = 1 := transpose_mul_shiftIsometry ha_p
        have hRRt : R * Rᵀ = 1 := by simpa [R] using transpose_mul_shiftIsometry ha_q
        have hLR_rank : (L * R).rank = k := by
          refine le_antisymm
            ((Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)) ?_
          have hid : Lᵀ * (L * R) * Rᵀ = 1 := by
            calc Lᵀ * (L * R) * Rᵀ = (Lᵀ * L) * (R * Rᵀ) := by simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hLtL, hRRt, Matrix.mul_one]
          simpa using (hid ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _) :
            (1 : Matrix (Fin k) (Fin k) ℝ).rank ≤ (L * R).rank)
        have hsig_van (idx : Fin m₂) (hidx : a ≤ idx.1) : G.s idx = 0 := by
          have hnp : ¬ 0 < G.toThin.s idx := fun hp ↦ (by omega : ¬ (idx.1 < D.rank))
            ((hG.toOrderedThinSVD.singularValues_pos_iff_lt_rank idx).mp hp)
          exact le_antisymm (not_lt.mp hnp) (hG.2.2.1 idx)
        have hsigL : G.sigmaMatrixᵀ * L = 0 := by
          ext j t; simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftIsometry,
            Matrix.of_apply, Matrix.zero_apply, L]
          refine (Finset.sum_eq_single ⟨a + t.1, by have := t.2; omega⟩
            (fun i _ hi ↦ by rw [ite_eq_right fun h ↦ hi (Fin.ext h), mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
          simp only [↓reduceIte, mul_one, FullSVD.sigmaMatrix_apply]
          split_ifs with hjt; exacts [hsig_van _ (Nat.le_add_right a t.1), rfl]
        have hsigR : G.sigmaMatrix * Rᵀ = 0 := by
          ext i t; simp only [Matrix.mul_apply, Matrix.transpose_transpose, shiftIsometry,
            Matrix.of_apply, Matrix.zero_apply, R]
          refine (Finset.sum_eq_single ⟨a + t.1, by have := t.2; omega⟩
            (fun j _ hj ↦ by rw [ite_eq_right fun h ↦ hj (Fin.ext h), mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
          simp only [↓reduceIte, mul_one, FullSVD.sigmaMatrix_apply]
          split_ifs with hit
          exacts [hsig_van _ ((Nat.le_add_right a t.1).trans_eq hit.symm), rfl]
        let E := G.U * (L * R) * G.Vᵀ
        have hE_rank : E.rank = k := by
          dsimp only [E]; rw [rank_mul_orthogonal_right _ (transpose_mem_orthogonalGroup hG.2.1),
            rank_mul_orthogonal_left hG.1, hLR_rank]
        have hEtD : Eᵀ * D = 0 := by
          have hLsig : Lᵀ * G.sigmaMatrix = 0 := by simpa using congrArg Matrix.transpose hsigL
          rw [hG.2.2.2.2, FullSVD.eval_def]; simp only [E, transpose_mul, transpose_transpose]
          calc G.V * (Rᵀ * Lᵀ * G.Uᵀ) * (G.U * G.sigmaMatrix * G.Vᵀ)
              = G.V * Rᵀ * (Lᵀ * (G.Uᵀ * G.U) * G.sigmaMatrix) * G.Vᵀ := by
                  simp [Matrix.mul_assoc]
            _ = 0 := by rw [(mem_orthogonalGroup_iff' _ ℝ).mp hG.1, Matrix.mul_one, hLsig,
                Matrix.mul_zero, Matrix.zero_mul]
        have hEDt : E * Dᵀ = 0 := by
          have hRsig : R * G.sigmaMatrixᵀ = 0 := by simpa using congrArg Matrix.transpose hsigR
          rw [hG.2.2.2.2, FullSVD.eval_def]; simp only [E, transpose_mul, transpose_transpose]
          calc G.U * (L * R) * G.Vᵀ * (G.V * (G.sigmaMatrixᵀ * G.Uᵀ))
              = G.U * L * (R * (G.Vᵀ * G.V) * G.sigmaMatrixᵀ) * G.Uᵀ := by simp [Matrix.mul_assoc]
            _ = 0 := by rw [(mem_orthogonalGroup_iff' _ ℝ).mp hG.2.1, Matrix.mul_one, hRsig,
                Matrix.mul_zero, Matrix.zero_mul]
        let u_blk := fun n : ℕ ↦ fromBlocks (diagonal d) 0 0 ((1 / ((n : ℝ) + 1)) • E)
        have hd_unit : IsUnit (diagonal d).det := by
          rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ ↦ hd_pos i).ne'.isUnit
        have hu_rank (n) : (u_blk n).rank = r := by
          rw [rank_fromBlocks_diag, rank_eq_card_of_isUnit_det hd_unit, Fintype.card_fin,
            rank_smul_eq_of_ne_zero (by positivity), hE_rank]; omega
        rw [mem_innerLimitingNormalCone_iff_exists_seq]
        refine ⟨u_blk, fun _ ↦ Φ W, fun n ↦ (hu_rank n).le, ?_, tendsto_const_nhds, fun n ↦ ?_⟩
        · refine tendsto_matrix_iff_forall_entry.mpr fun i j ↦ ?_
          cases i <;> cases j <;> first | exact tendsto_const_nhds |
            (simpa [u_blk] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (E _ _))
        · rw [innerFrechetNormalCone_lowRankSet_of_rank_eq (hu_rank n), SetLike.mem_coe,
            mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero, hΦW_blk]
          change (u_blk n)ᵀ * fromBlocks 0 0 0 D = 0 ∧ u_blk n * (fromBlocks 0 0 0 D)ᵀ = 0
          simp [u_blk, fromBlocks_transpose, fromBlocks_multiply, Matrix.smul_mul, hEtD, hEDt]
      · rw [show min (Fintype.card m) (Fintype.card n) - r = 0 by omega, Nat.le_zero,
          rank_eq_zero_iff_eq_zero] at hW_rank
        exact hW_rank ▸ innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
          (zero_mem_innerFrechetNormalCone_iff.mpr hX)
    · have hW_set : W ∈ (lowRankNormalSubspace X : Set (Matrix m n ℝ)) := hW_norm
      rw [← innerFrechetNormalCone_lowRankSet_of_rank_eq hs_eq] at hW_set
      exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hW_set
/-- **Boundary normal regularity of `Matrix.lowRankSet`**. -/
theorem isNormallyRegularAt_lowRankSet_of_rank_eq {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {X : Matrix m n ℝ} (hX : X.rank = r) :
    IsNormallyRegularAt (Matrix.lowRankSet m n r) X := by
  classical
  have hXmem : X ∈ Matrix.lowRankSet m n r := hX.le
  rw [matrix_isNormallyRegularAt_iff]; refine ⟨hXmem, ?_⟩
  rw [innerLimitingNormalCone_lowRankSet hXmem, innerFrechetNormalCone_lowRankSet_of_rank_eq hX]
  ext W; simp only [mem_ofPred_eq, SetLike.mem_coe, and_iff_left_iff_imp]
  exact fun hW ↦ hX ▸ rank_le_min_card_sub_rank_of_mem_lowRankNormalSubspace hW
end Cones
end VariationalAnalysis

/-! ### 3. Eckart–Young–Mirsky Metric Projection and Proximal Stationarity -/
namespace Matrix
section MetricProjection
/-- Rank-`r` singular-value truncation of `D : FullSVD m n`, retaining `D.s k` for `k < r`. -/
def FullSVD.truncate {m n : ℕ} (D : FullSVD m n) (r : ℕ) : FullSVD m n :=
  ⟨D.U, fun k ↦ if k.1 < r then D.s k else 0, D.V⟩
theorem FullSVD.truncate_def {m n : ℕ} (D : FullSVD m n) (r : ℕ) :
    D.truncate r = ⟨D.U, fun k ↦ if k.1 < r then D.s k else 0, D.V⟩ := by rfl
@[simp, grind =] theorem FullSVD.truncate_U {m n : ℕ} (D : FullSVD m n) (r : ℕ) :
    (D.truncate r).U = D.U := by rfl
@[simp, grind =] theorem FullSVD.truncate_s {m n : ℕ} (D : FullSVD m n) (r : ℕ)
    (k : Fin (min m n)) : (D.truncate r).s k = if k.1 < r then D.s k else 0 := by rfl
@[simp, grind =] theorem FullSVD.truncate_V {m n : ℕ} (D : FullSVD m n) (r : ℕ) :
    (D.truncate r).V = D.V := by rfl
/-- If `D.IsFullSVD Z`, then `D.truncate r` is a valid `FullSVD` of `(D.truncate r).eval`. -/
theorem FullSVD.IsFullSVD.truncate {m n : ℕ} {D : FullSVD m n} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD Z) (r : ℕ) : (D.truncate r).IsFullSVD (D.truncate r).eval := by
  refine ⟨hD.1, hD.2.1, fun k ↦ ?_, fun i j hij ↦ ?_, rfl⟩
  · simp only [truncate_s]; split_ifs; exacts [hD.2.2.1 k, le_rfl]
  · simp only [truncate_s]; split_ifs with hj hi hi
    exacts [hD.2.2.2.1 hij, by omega, hD.2.2.1 i, le_rfl]
open scoped Matrix.Norms.Frobenius
/-- Every matrix `Z : Matrix m n ℝ` admits a Frobenius metric projection onto `lowRankSet`. -/
theorem metricProjSet_lowRankSet_nonempty {m n : Type*} [Fintype m] [Fintype n] (r : ℕ)
    (Z : Matrix m n ℝ) : (NormedSpace.metricProjSet (lowRankSet m n r) Z).Nonempty := by
  exact IsClosed.isProximinal (isClosed_lowRankSet r) (lowRankSet_nonempty m n r) Z
/-- **Eckart–Young–Mirsky theorem in Frobenius norm**. -/
theorem truncFullSVD_mem_metricProjSet_lowRankSet {m n : ℕ} (r : ℕ)
    {Z : Matrix (Fin m) (Fin n) ℝ} {D : FullSVD m n} (hD : D.IsFullSVD Z) :
    (D.truncate r).eval ∈ NormedSpace.metricProjSet (lowRankSet (Fin m) (Fin n) r) Z ∧
      ‖Z - (D.truncate r).eval‖ ^ 2 =
        ∑ k : Fin (min m n), if r ≤ k.1 then D.s k ^ 2 else 0 := by
  have hThin := hD.toOrderedThinSVD; have hTr := (hD.truncate r).toOrderedThinSVD
  have hrank : ((D.truncate r).eval).rank ≤ r := by
    rw [← hTr.card_pos_eq_rank]
    have hsub : (Finset.univ.filter fun k : Fin (min m n) ↦ 0 < (D.truncate r).toThin.s k) ⊆
        Finset.univ.filter fun k : Fin (min m n) ↦ k.1 < r := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FullSVD.toThin_s,
        FullSVD.truncate_s] at hk ⊢; by_contra hnr; simp [hnr] at hk
    have hmap : ((Finset.univ.filter fun k : Fin (min m n) ↦ k.1 < r).map
        ⟨Fin.val, Fin.val_injective⟩) ⊆ Finset.range r := fun x hx ↦ by
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨_, hk, rfl⟩; exact Finset.mem_range.mpr hk
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_map _).symm.le.trans ((Finset.card_le_card hmap).trans (by simp)))
  let C : CompactSVD m n (min m n) :=
    ⟨D.toThin.U, fun k ↦ if r ≤ k.1 then D.s k else 0, D.toThin.V⟩
  have hC : C.IsCompactSVD (Z - (D.truncate r).eval) := by
    rw [CompactSVD.isCompactSVD_def]; refine ⟨hThin.1.1, hThin.1.2.1, fun k ↦ ?_, ?_⟩
    · dsimp [C]; split_ifs; exacts [hD.2.2.1 k, le_rfl]
    have hU : (D.truncate r).toThin.U = D.toThin.U := by simp [FullSVD.toThin_U]
    have hV : (D.truncate r).toThin.V = D.toThin.V := by simp [FullSVD.toThin_V]
    rw [hD.2.2.2.2, ← D.toThin_eval, ← (D.truncate r).toThin_eval]; ext i j
    simp only [Matrix.sub_apply, CompactSVD.eval_apply, hU, hV, FullSVD.toThin_s,
      FullSVD.truncate_s, ← Finset.sum_sub_distrib, C]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> [omega; ring; ring; omega]
  have herr : ‖Z - (D.truncate r).eval‖ ^ 2 =
      ∑ k : Fin (min m n), if r ≤ k.1 then D.s k ^ 2 else 0 := by
    rw [frobenius_norm_sq_eq_sum_sq, ← hC.sum_sq_eq_sum_sq_entries]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [C]; split_ifs <;> simp
  refine ⟨(NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le
    (lowRankSet_nonempty _ _ r)).mpr ⟨mem_lowRankSet_iff.mpr hrank, fun Y hY ↦ ?_⟩, herr⟩
  have hYr : Y.rank ≤ r := mem_lowRankSet_iff.mp hY
  obtain ⟨DY, hDY⟩ : ∃ DY, DY.IsOrderedThinSVD Y :=
    ⟨canonicalThinSVD Y, isOrderedThinSVD_canonicalThinSVD Y⟩
  have hsq : ‖Z - (D.truncate r).eval‖ ^ 2 ≤ ‖Z - Y‖ ^ 2 := by
    rw [herr, frobenius_norm_sq_eq_sum_sq]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hThin.sum_sq_sub_le_sum_sq_entries hDY)
    split_ifs with hrk
    · have hnp : ¬ 0 < DY.s k := fun hp ↦ (by omega : ¬ (k.1 < Y.rank))
        ((hDY.singularValues_pos_iff_lt_rank k).mp hp)
      rw [FullSVD.toThin_s, le_antisymm (not_lt.mp hnp) (hDY.1.2.2.1 k), sub_zero]
    · exact sq_nonneg _
  nlinarith [norm_nonneg (Z - (D.truncate r).eval), norm_nonneg (Z - Y)]
/-- **Interior proximal stationarity on `Matrix.lowRankSet`**. -/
theorem mem_metricProjSet_lowRankSet_sub_smul_iff_of_rank_lt {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {X G : Matrix m n ℝ} {α : ℝ} (hs : X.rank < r) (hα : 0 < α) :
    X ∈ NormedSpace.metricProjSet (lowRankSet m n r) (X - α • G) ↔ G = 0 := by
  refine ⟨fun hproj ↦ ?_, fun hG ↦ by
    rw [hG, smul_zero, sub_zero]; exact NormedSpace.self_mem_metricProjSet hs.le⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (lowRankSet_nonempty m n r)] at hproj
  have hfn := VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_isMinOn_norm hproj.1 hproj.2
  rw [show (X - α • G) - X = -(α • G) by abel,
    VariationalAnalysis.innerFrechetNormalCone_lowRankSet_of_rank_lt hs,
    Set.mem_singleton_iff, neg_eq_zero, smul_eq_zero] at hfn
  exact hfn.resolve_left hα.ne'
private lemma opNorm_toEuclideanLin_fromBlocks_zero_diag
    {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂] (D : Matrix α₂ β₂ ℝ) :
    ‖(Matrix.toEuclideanLin (fromBlocks (0 : Matrix α₁ β₁ ℝ) 0 0 D)).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin D).toContinuousLinearMap‖ := by
  let cM := (Matrix.toEuclideanLin (fromBlocks (0 : Matrix α₁ β₁ ℝ) 0 0 D)).toContinuousLinearMap
  let cD := (Matrix.toEuclideanLin D).toContinuousLinearMap
  let r : EuclideanSpace ℝ (β₁ ⊕ β₂) → EuclideanSpace ℝ β₂ :=
    fun x ↦ WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
  have happly (x) : ‖cM x‖ = ‖cD (r x)‖ := by
    have hsq : ‖cM x‖ ^ 2 = ‖cD (r x)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      simp [cM, cD, r, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    nlinarith [norm_nonneg (cM x), norm_nonneg (cD (r x))]
  refine le_antisymm (cM.opNorm_le_bound (norm_nonneg cD) fun x ↦ ?_)
    (cD.opNorm_le_bound (norm_nonneg cM) fun y ↦ ?_)
  · have hsq : ‖r x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (happly x).le.trans ((cD.le_opNorm (r x)).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg (r x), norm_nonneg x]) (norm_nonneg cD)))
  · let x : EuclideanSpace ℝ (β₁ ⊕ β₂) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
    have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]; simp [x]
    exact (happly x).symm.le.trans ((cM.le_opNorm x).trans_eq
      (by congr 1; nlinarith [norm_nonneg x, norm_nonneg y]))
private lemma mem_orthogonalGroup_fromBlocks_one {p₁ p₂ : Type*}
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂]
    {Q : Matrix p₂ p₂ ℝ} (hQ : Q ∈ orthogonalGroup p₂ ℝ) :
    fromBlocks (1 : Matrix p₁ p₁ ℝ) 0 0 Q ∈ orthogonalGroup (p₁ ⊕ p₂) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, (Matrix.mem_orthogonalGroup_iff p₂ ℝ).mp hQ]; exact fromBlocks_one
private lemma frobenius_norm_orthogonal_conj {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {U : Matrix p p ℝ}
    (hU : U ∈ orthogonalGroup p ℝ) {V : Matrix q q ℝ} (hV : V ∈ orthogonalGroup q ℝ)
    (A : Matrix p q ℝ) : ‖U * A * V‖ = ‖A‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    frobenius_real_inner_eq_trace_transpose_mul, frobenius_real_inner_eq_trace_transpose_mul]
  congr 1; have hconj : (U * A * V)ᵀ * (U * A * V) = Vᵀ * (Aᵀ * A) * V := by
    simp only [Matrix.transpose_mul]
    calc Vᵀ * (Aᵀ * Uᵀ) * (U * A * V) = Vᵀ * (Aᵀ * (Uᵀ * U) * A) * V := by simp [Matrix.mul_assoc]
      _ = Vᵀ * (Aᵀ * A) * V := by rw [(Matrix.mem_orthogonalGroup_iff' p ℝ).mp hU, Matrix.mul_one]
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff q ℝ).mp hV, Matrix.one_mul]
private lemma conj_fromBlocks_one {p₁ p₂ q₁ q₂ : Type*}
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [Fintype q₁] [DecidableEq q₁] [Fintype q₂]
    (U : Matrix p₂ p₂ ℝ) (V : Matrix q₂ q₂ ℝ) (A : Matrix p₁ q₁ ℝ) (D : Matrix p₂ q₂ ℝ) :
    (fromBlocks (1 : Matrix p₁ p₁ ℝ) 0 0 U)ᵀ * fromBlocks A 0 0 D *
        fromBlocks (1 : Matrix q₁ q₁ ℝ) 0 0 V = fromBlocks A 0 0 (Uᵀ * D * V) := by
  simp [fromBlocks_transpose, fromBlocks_multiply]
private lemma diagonal_mul_apply_left {n m : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) (M : Matrix n m ℝ) (i : n) (j : m) : (diagonal w * M) i j = w i * M i j := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_single i
    (fun _ _ hk ↦ by simp [Matrix.diagonal_apply_ne _ hk.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h) |>.trans (by simp)
/-- **Boundary proximal stationarity on `Matrix.lowRankSet`**. -/
theorem mem_metricProjSet_lowRankSet_sub_smul_iff_of_rank_eq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : ℕ} {X G : Matrix m n ℝ} {α : ℝ} (hs : X.rank = r) (hα : 0 < α) :
    X ∈ NormedSpace.metricProjSet (lowRankSet m n r) (X - α • G) ↔
      G ∈ lowRankNormalSubspace X ∧
        (1 ≤ r → α * ‖(Matrix.toEuclideanLin G).toContinuousLinearMap‖ ≤
          (Matrix.toEuclideanLin X).singularValues (r - 1)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hX0 := rank_eq_zero_iff_eq_zero.mp hs; subst hX0; simp [mem_lowRankNormalSubspace_iff]
  subst hs; by_cases hG_norm : G ∈ lowRankNormalSubspace X
  · obtain ⟨Φ, d, hd_pos, hd_anti, hd_sv, hΦX, _, hΦ_norm, hΦ_rank, hΦ_sv, hΦ_norm_sub, _⟩ :=
      exists_svd_block_isometry X
    let s := X.rank; let p := Fintype.card m; let q := Fintype.card n
    let i_last : Fin s := ⟨s - 1, Nat.sub_lt hr zero_lt_one⟩
    have hd_last : d i_last = (Matrix.toEuclideanLin X).singularValues (s - 1) := hd_sv i_last
    have hΦG_blk : Φ G = fromBlocks 0 0 0 (Φ G).toBlocks₂₂ :=
      (mem_lowRankNormalSubspace_fromBlocks_diagonal_iff hd_pos).mp
        (hΦX ▸ (hΦ_norm_sub G).mp hG_norm)
    let D : Matrix (Fin (p - s)) (Fin (q - s)) ℝ := (Φ G).toBlocks₂₂
    have hopG : ‖(Matrix.toEuclideanLin G).toContinuousLinearMap‖ =
        ‖(Matrix.toEuclideanLin D).toContinuousLinearMap‖ := by
      rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, ← hΦ_sv G,
        ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, hΦG_blk]
      exact opNorm_toEuclideanLin_fromBlocks_zero_diag D
    obtain ⟨FD, hFD⟩ : ∃ FD, FD.IsFullSVD D := ⟨canonicalFullSVD D, isFullSVD_canonicalFullSVD D⟩
    let Q₁ := fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 FD.U
    let Q₂ := fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 FD.V
    have hQ₁ := mem_orthogonalGroup_fromBlocks_one (p₁ := Fin s) hFD.1
    have hQ₂ := mem_orthogonalGroup_fromBlocks_one (p₁ := Fin s) hFD.2.1
    have hQ₁t := transpose_mem_orthogonalGroup hQ₁; have hQ₂t := transpose_mem_orthogonalGroup hQ₂
    let Z_blk : Matrix (Fin s ⊕ Fin (p - s)) (Fin s ⊕ Fin (q - s)) ℝ :=
      fromBlocks (diagonal d) 0 0 (-(α • FD.sigmaMatrix))
    have hZ_conj : Q₁ᵀ * Φ (X - α • G) * Q₂ = Z_blk := by
      have hΦZ : Φ (X - α • G) = fromBlocks (diagonal d) 0 0 (-(α • D)) := by
        rw [map_sub, map_smul, hΦX, hΦG_blk]; ext i j; cases i <;> cases j <;> simp [D]
      rw [hΦZ]; dsimp only [Q₁, Q₂, Z_blk]; rw [conj_fromBlocks_one, Matrix.mul_neg,
        Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul, fullSVD_conj_eq_sigmaMatrix hFD]
    have hdist_eq (A) : ‖(X - α • G) - A‖ = ‖Z_blk - Q₁ᵀ * Φ A * Q₂‖ := by
      rw [← hΦ_norm, ← frobenius_norm_orthogonal_conj hQ₁t hQ₂, map_sub,
        Matrix.mul_sub, Matrix.sub_mul, hZ_conj]
    have hX_conj : Q₁ᵀ * Φ X * Q₂ = fromBlocks (diagonal d) 0 0 0 := by
      rw [hΦX]; dsimp only [Q₁, Q₂]; rw [conj_fromBlocks_one, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨fun hproj ↦ ⟨hG_norm, fun _ ↦ ?_⟩, fun ⟨_, hthresh⟩ ↦ ?_⟩
    · rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (lowRankSet_nonempty m n s)]
        at hproj
      rcases Nat.eq_zero_or_pos (min (p - s) (q - s)) with hmin0 | h0
      · have hD0 : D = 0 := by
          rcases Nat.min_eq_zero_iff.mp hmin0 with hp0 | hq0 <;>
            (ext i j; first | exact absurd i.2 (by omega) | exact absurd j.2 (by omega))
        have hc0 : (Matrix.toEuclideanLin
            (0 : Matrix (Fin (p - s)) (Fin (q - s)) ℝ)).toContinuousLinearMap = 0 := by ext; simp
        rw [hopG, hD0, hc0, norm_zero, mul_zero, ← hd_last]; exact (hd_pos i_last).le
      · have hopD : FD.s ⟨0, h0⟩ = ‖(Matrix.toEuclideanLin D).toContinuousLinearMap‖ :=
          hFD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0
        let p₀ : Fin (p - s) := ⟨0, (Nat.lt_min.mp h0).1⟩
        let q₀ : Fin (q - s) := ⟨0, (Nat.lt_min.mp h0).2⟩
        let w : Fin s → ℝ := fun i ↦ if i = i_last then 0 else d i
        let B_tilde : Matrix (Fin s ⊕ Fin (p - s)) (Fin s ⊕ Fin (q - s)) ℝ :=
          fromBlocks (diagonal w) 0 0 (Matrix.single p₀ q₀ (-(α * FD.s ⟨0, h0⟩)))
        have hB_rank : B_tilde.rank ≤ s := by
          rw [rank_fromBlocks_diag, Matrix.rank_diagonal]
          have hw_card : Fintype.card {i : Fin s // w i ≠ 0} ≤ s - 1 := by
            rw [Fintype.card_subtype]; exact (Finset.card_le_card (t := Finset.univ.erase i_last)
              fun i hi ↦ Finset.mem_erase.mpr ⟨by rintro rfl; simp [w] at hi,
                Finset.mem_univ i⟩).trans (by simp)
          have hsing := rank_single_le_one p₀ q₀ (-(α * FD.s ⟨0, h0⟩)); omega
        let Y : Matrix m n ℝ := Φ.symm (Q₁ * B_tilde * Q₂ᵀ)
        have hY_rank : Y ∈ lowRankSet m n s := by
          rw [mem_lowRankSet_iff, ← hΦ_rank Y]; simp only [Y, LinearEquiv.apply_symm_apply]
          rwa [rank_mul_orthogonal_right _ hQ₂t, rank_mul_orthogonal_left hQ₁]
        have hB_conj : Q₁ᵀ * Φ Y * Q₂ = B_tilde := by
          simp only [Y, LinearEquiv.apply_symm_apply]
          calc Q₁ᵀ * (Q₁ * B_tilde * Q₂ᵀ) * Q₂
              = (Q₁ᵀ * Q₁) * B_tilde * (Q₂ᵀ * Q₂) := by simp only [Matrix.mul_assoc]
            _ = B_tilde := by rw [(Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ₁,
                (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ₂, Matrix.one_mul, Matrix.mul_one]
        have hminY := hproj.2 Y hY_rank
        rw [hdist_eq X, hX_conj, hdist_eq Y, hB_conj] at hminY
        have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hminY 2
        let U : Matrix (Fin s ⊕ Fin (p - s)) (Fin s ⊕ Fin (q - s)) ℝ :=
          fromBlocks 0 0 0 (-(α • FD.sigmaMatrix))
        let V : Matrix (Fin s ⊕ Fin (p - s)) (Fin s ⊕ Fin (q - s)) ℝ :=
          fromBlocks (Matrix.single i_last i_last (d i_last)) 0 0
            (Matrix.single p₀ q₀ (α * FD.s ⟨0, h0⟩))
        have hZU : Z_blk - fromBlocks (diagonal d) 0 0 0 = U := by
          ext i j; cases i <;> cases j <;> simp [Z_blk, U]
        have hZB : Z_blk - B_tilde = U + V := by
          ext (i₁ | i₂) (j₁ | j₂)
          · by_cases h : i₁ = j₁
            · subst h; by_cases hl : i₁ = i_last
              · subst hl; simp [Z_blk, B_tilde, U, V, w, Matrix.single]
              · simp [Z_blk, B_tilde, U, V, w, Matrix.single, hl, Ne.symm hl]
            · simp only [Z_blk, B_tilde, U, V, fromBlocks_apply₁₁, Matrix.sub_apply,
                Matrix.add_apply, Matrix.zero_apply, diagonal_apply_ne _ h, sub_zero, zero_add, w,
                Matrix.single_apply]
              split_ifs with hs
              · exact absurd (hs.1.symm.trans hs.2) h
              · rfl
          · simp [Z_blk, B_tilde, U, V]
          · simp [Z_blk, B_tilde, U, V]
          · simp only [Z_blk, B_tilde, U, V, fromBlocks_apply₂₂, Matrix.sub_apply,
              Matrix.add_apply, Matrix.single, Matrix.of_apply]; split_ifs <;> ring
        have hUV : ⟪U, V⟫_ℝ = -((α * FD.s ⟨0, h0⟩) ^ 2) := by
          rw [frobenius_real_inner_eq_sum_mul]; simp [U, V, Fintype.sum_sum_type, Matrix.single,
            ite_and, p₀, q₀, FullSVD.sigmaMatrix_apply, sq]
        have hVV : ‖V‖ ^ 2 = (d i_last) ^ 2 + (α * FD.s ⟨0, h0⟩) ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_sq]; simp [V, Fintype.sum_sum_type, Matrix.single, ite_and]
        rw [hZU, hZB, norm_add_sq_real, hUV, hVV] at hsq_le; rw [hopG, ← hopD, ← hd_last]
        nlinarith [mul_nonneg hα.le (hFD.2.2.1 ⟨0, h0⟩), hd_pos i_last]
    · have hbound := hthresh hr
      let ep : Fin s ⊕ Fin (p - s) ≃ Fin p :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le X.rank_le_card_height))
      let eq : Fin s ⊕ Fin (q - s) ≃ Fin q :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le X.rank_le_card_width))
      have hep1 (x : Fin s) : (ep (.inl x)).1 = x.1 := by simp [ep]
      have heq1 (y : Fin s) : (eq (.inl y)).1 = y.1 := by simp [eq]
      have hep2 (x : Fin (p - s)) : (ep (.inr x)).1 = s + x.1 := by simp [ep]
      have heq2 (y : Fin (q - s)) : (eq (.inr y)).1 = s + y.1 := by simp [eq]
      let X_blk : Matrix (Fin s ⊕ Fin (p - s)) (Fin s ⊕ Fin (q - s)) ℝ :=
        fromBlocks (diagonal d) 0 0 0
      let X_fin : Matrix (Fin p) (Fin q) ℝ := X_blk.submatrix ep.symm eq.symm
      let Z_fin : Matrix (Fin p) (Fin q) ℝ := Z_blk.submatrix ep.symm eq.symm
      let u_sign : Fin p → ℝ := fun i ↦ if i.1 < s then 1 else -1
      let mkDZ : (Fin (min (p - s) (q - s)) → ℝ) → FullSVD p q := fun w₂ ↦
        ⟨diagonal u_sign, fun k ↦ if hk : k.1 < s then d ⟨k.1, hk⟩ else w₂ ⟨k.1 - s, by omega⟩, 1⟩
      have hmk_eval (w₂ : Fin (min (p - s) (q - s)) → ℝ) : (mkDZ w₂).eval =
          (fromBlocks (diagonal d) 0 0 (-(FullSVD.mk 1 w₂ 1).sigmaMatrix)).submatrix
            ep.symm eq.symm := by
        ext i j; obtain ⟨u, rfl⟩ := ep.surjective i; obtain ⟨v, rfl⟩ := eq.surjective j
        rw [FullSVD.eval_def]
        change (diagonal u_sign * (mkDZ w₂).sigmaMatrix *
          (1 : Matrix (Fin q) (Fin q) ℝ)ᵀ) (ep u) (eq v) = _
        rw [transpose_one, Matrix.mul_one, diagonal_mul_apply_left]
        simp only [u_sign, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        cases u with
        | inl i₁ =>
          rw [hep1 i₁, ite_eq_left i₁.2, one_mul, FullSVD.sigmaMatrix_apply]
          cases v with
          | inl j₁ =>
            simp only [hep1, heq1, fromBlocks_apply₁₁, mkDZ]; by_cases hij : i₁ = j₁
            · subst hij; simp [i₁.2]
            · simp [hij, show i₁.1 ≠ j₁.1 from fun h ↦ hij (Fin.ext h)]
          | inr j₂ => rw [dite_eq_right (by rw [hep1, heq2]; omega)]; rfl
        | inr i₂ =>
          rw [hep2 i₂, ite_eq_right (by omega), neg_one_mul, FullSVD.sigmaMatrix_apply]
          cases v with
          | inl j₁ => rw [dite_eq_right (by rw [hep2, heq1]; omega)]; simp
          | inr j₂ =>
            dsimp only [fromBlocks_apply₂₂, mkDZ]; by_cases hij : i₂.1 = j₂.1
            · rw [dite_eq_left (by rw [hep2, heq2]; omega), dite_eq_right (by rw [hep2]; omega)]
              simp [hep2, FullSVD.sigmaMatrix_apply, hij]
            · rw [dite_eq_right (by rw [hep2, heq2]; omega)]
              simp [FullSVD.sigmaMatrix_apply, hij]
      let DZ : FullSVD p q := mkDZ (fun k ↦ α * FD.s k)
      have hDZ : DZ.IsFullSVD Z_fin := by
        refine ⟨?_, Submonoid.one_mem _, fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_, ?_⟩
        · dsimp only [DZ, mkDZ, u_sign]
          rw [Matrix.mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp only [diagonal_apply_eq, one_apply_eq]; split_ifs <;> norm_num
          · simp [hij]
        · dsimp [DZ, mkDZ]; split_ifs with hk
          exacts [(hd_pos _).le, mul_nonneg hα.le (hFD.2.2.1 _)]
        · dsimp [DZ, mkDZ]; split_ifs with hk₂ hk₁ hk₁
          · exact hd_anti (Fin.mk_le_mk.mpr hk₁₂)
          · omega
          · have h0 : 0 < min (p - s) (q - s) := by omega
            have hopD : FD.s ⟨0, h0⟩ = ‖(Matrix.toEuclideanLin D).toContinuousLinearMap‖ :=
              hFD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0
            have hs_le : FD.s ⟨k₂.1 - s, by omega⟩ ≤ FD.s ⟨0, h0⟩ :=
              hFD.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
            calc α * FD.s ⟨k₂.1 - s, by omega⟩
                ≤ α * FD.s ⟨0, h0⟩ := mul_le_mul_of_nonneg_left hs_le hα.le
              _ = α * ‖(Matrix.toEuclideanLin G).toContinuousLinearMap‖ := by rw [hopD, hopG]
              _ ≤ d i_last := hbound.trans_eq hd_last.symm
              _ ≤ d ⟨k₁.1, hk₁⟩ := hd_anti (Fin.mk_le_mk.mpr (by change k₁.1 ≤ s - 1; omega))
          · exact mul_le_mul_of_nonneg_left (hFD.2.2.2.1 (Fin.mk_le_mk.mpr (by omega))) hα.le
        · have hsig_smul : α • FD.sigmaMatrix =
              (FullSVD.mk 1 (fun k ↦ α * FD.s k) 1).sigmaMatrix := by
            ext i j; simp only [Matrix.smul_apply, smul_eq_mul, FullSVD.sigmaMatrix_apply]
            split_ifs <;> simp
          dsimp only [Z_fin, Z_blk, DZ]; rw [hsig_smul, ← hmk_eval]
      have htr_eq : (DZ.truncate s).eval = X_fin := by
        have htr_eq_mk : DZ.truncate s = mkDZ 0 := by
          ext i j
          · rfl
          · simp only [FullSVD.truncate_s, DZ, mkDZ, Pi.zero_apply]; split_ifs <;> simp
          · rfl
        have hsig0 : (FullSVD.mk (1 : Matrix (Fin (p - s)) (Fin (p - s)) ℝ) 0
            (1 : Matrix (Fin (q - s)) (Fin (q - s)) ℝ)).sigmaMatrix = 0 := by
          ext i j; simp [FullSVD.sigmaMatrix_apply]
        dsimp only [X_fin, X_blk]
        rw [htr_eq_mk, hmk_eval, hsig0, neg_zero]
      have hfin_proj := htr_eq ▸ (truncFullSVD_mem_metricProjSet_lowRankSet s hDZ).1
      rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (lowRankSet_nonempty _ _ s)]
        at hfin_proj ⊢
      refine ⟨mem_lowRankSet_iff.mpr le_rfl, fun Y hY ↦ ?_⟩
      let Y_blk := Q₁ᵀ * Φ Y * Q₂
      let Y_fin : Matrix (Fin p) (Fin q) ℝ := Y_blk.submatrix ep.symm eq.symm
      have hY_fin_mem : Y_fin ∈ lowRankSet (Fin p) (Fin q) s := by
        rw [mem_lowRankSet_iff]; dsimp only [Y_fin, Y_blk]
        rw [Matrix.rank_submatrix, rank_mul_orthogonal_right _ hQ₂,
          rank_mul_orthogonal_left hQ₁t, hΦ_rank]; exact mem_lowRankSet_iff.mp hY
      have hsubm_norm (B) : ‖Z_fin - B.submatrix ep.symm eq.symm‖ = ‖Z_blk - B‖ := by
        change ‖(Z_blk - B).submatrix ep.symm eq.symm‖ = ‖Z_blk - B‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
          frobenius_real_inner_eq_trace_transpose_mul,
          frobenius_real_inner_eq_trace_transpose_mul, trace_transpose_mul_submatrix]
      have hineq := hfin_proj.2 Y_fin hY_fin_mem
      rw [hsubm_norm X_blk, hsubm_norm Y_blk] at hineq; rwa [hdist_eq X, hX_conj, hdist_eq Y]
  · refine ⟨fun hproj ↦ absurd ?_ hG_norm, fun ⟨hG, _⟩ ↦ absurd hG hG_norm⟩
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (lowRankSet_nonempty m n X.rank)]
      at hproj
    have hfn := VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_isMinOn_norm hproj.1 hproj.2
    rw [show (X - α • G) - X = -(α • G) by abel,
      VariationalAnalysis.innerFrechetNormalCone_lowRankSet_of_rank_eq rfl, SetLike.mem_coe] at hfn
    simpa [smul_smul, inv_mul_cancel₀ hα.ne'] using (lowRankNormalSubspace X).smul_mem (-α⁻¹) hfn
/-- **Proximal fixed-point characterization on `Matrix.lowRankSet`**. -/
theorem mem_metricProjSet_lowRankSet_sub_smul_iff
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : ℕ} {X G : Matrix m n ℝ} {α : ℝ} (hX : X ∈ lowRankSet m n r) (hα : 0 < α) :
    X ∈ NormedSpace.metricProjSet (lowRankSet m n r) (X - α • G) ↔
      (X.rank < r ∧ G = 0) ∨
        (X.rank = r ∧ G ∈ lowRankNormalSubspace X ∧
          (1 ≤ r → α * ‖(Matrix.toEuclideanLin G).toContinuousLinearMap‖ ≤
            (Matrix.toEuclideanLin X).singularValues (r - 1))) := by
  rcases lt_or_eq_of_le (mem_lowRankSet_iff.mp hX) with hlt | heq
  · simp [hlt, hlt.ne, mem_metricProjSet_lowRankSet_sub_smul_iff_of_rank_lt hlt hα]
  · simp [heq, mem_metricProjSet_lowRankSet_sub_smul_iff_of_rank_eq heq hα]
end MetricProjection
end Matrix

/-! ### 4. Sharpness and Non-Regularity Witnesses on `Fin 2` -/
namespace VariationalAnalysis
section Witnesses
open Matrix
open scoped Matrix.Norms.Frobenius
/-- `Matrix.lowRankSet (Fin 2) (Fin 2) 1` fails Clarke normal regularity at `0`: its Fréchet
normal cone at `0` is `{0}`, whereas `Matrix.single 0 0 1` belongs to its limiting normal cone. -/
theorem not_isNormallyRegularAt_lowRankSet_zero_fin2 :
    innerFrechetNormalCone (Matrix.lowRankSet (Fin 2) (Fin 2) 1) 0 = {0} ∧
      Matrix.single 0 0 (1 : ℝ) ∈
        innerLimitingNormalCone (Matrix.lowRankSet (Fin 2) (Fin 2) 1) 0 ∧
      ¬ IsNormallyRegularAt (Matrix.lowRankSet (Fin 2) (Fin 2) 1) 0 := by
  have hF : innerFrechetNormalCone (Matrix.lowRankSet (Fin 2) (Fin 2) 1) 0 = {0} :=
    innerFrechetNormalCone_lowRankSet_of_rank_lt (by simp)
  have hL : Matrix.single 0 0 (1 : ℝ) ∈
      innerLimitingNormalCone (Matrix.lowRankSet (Fin 2) (Fin 2) 1) 0 := by
    rw [innerLimitingNormalCone_lowRankSet (Matrix.zero_mem_lowRankSet _ _ 1)]
    exact ⟨mem_lowRankNormalSubspace_iff_transpose_mul_eq_zero.mpr ⟨by simp, by simp⟩,
      by simpa using Matrix.rank_single_le_one (0 : Fin 2) (0 : Fin 2) (1 : ℝ)⟩
  refine ⟨hF, hL, fun hreg ↦ ?_⟩; rw [matrix_isNormallyRegularAt_iff] at hreg
  have h0 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) = 0 := by simpa [hreg.2, hF] using hL
  simpa using congrFun (congrFun h0 0) 0
/-- At the rank-one matrix `Matrix.single 0 0 1`, `Matrix.lowRankSet (Fin 2) (Fin 2) 1` is
normally (Clarke) regular. -/
theorem isNormallyRegularAt_lowRankSet_single_fin2 :
    IsNormallyRegularAt (Matrix.lowRankSet (Fin 2) (Fin 2) 1) (Matrix.single 0 0 1) := by
  refine isNormallyRegularAt_lowRankSet_of_rank_eq
    (le_antisymm (Matrix.rank_single_le_one 0 0 1) (by
      by_contra hlt
      have hr0 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)).rank = 0 := by omega
      simpa using congrFun (congrFun (Matrix.rank_eq_zero_iff_eq_zero.mp hr0) 0) 0))
end Witnesses
end VariationalAnalysis
