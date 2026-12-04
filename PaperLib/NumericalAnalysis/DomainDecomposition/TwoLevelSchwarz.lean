module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.NumericalAnalysis.DomainDecomposition.XuZikatanovSchwarz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Two-Level Additive Schwarz: Lions's Lemma, Coloring, and 1D Dryja–Widlund Bounds

Hilbert-space, SPD matrix, and 1D finite-element theory of two-level additive Schwarz under
standard Lean axioms: `TwoLevelDecomposition` (with `toSubspaceDecomposition` into
`XuZikatanovSchwarz`), Lions's lemma, SCS/coloring `κ(P_ad)` bounds, SPD matrix bounds,
1D Dryja–Widlund `1 + H / δ`, and positive/negative witnesses.
-/

public section

open scoped InnerProductSpace

universe u v

namespace PaperLib.NumericalAnalysis.DomainDecomposition

/-! ### 1. Quadratic Helpers -/

section QuadHelpers

private lemma quad_nonneg_sq_le {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases hc.eq_or_lt with rfl | hcp
  · by_cases hb : b = 0; · simp [hb]
    linarith [h (-(a + 1) / (2 * b)),
      show 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) by field_simp [hb]]
  nlinarith [mul_nonneg (h (-b / c)) hcp.le, show (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) * c =
    a * c - b ^ 2 by field_simp [hcp.ne']; ring]

private lemma le_of_sq_le_mul_self {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B) (h : s ^ 2 ≤ B * s) :
    s ≤ B := hs.eq_or_lt.elim (fun h0 ↦ h0 ▸ hB) fun hp ↦ le_of_mul_le_mul_right (by nlinarith) hp

end QuadHelpers
/-! ### 2. Two-Level Subspace Decomposition and Schwarz Operator -/
/-- A two-level subspace decomposition of `V` into closed coarse `V₀` and local `V_i` spaces. -/
@[ext] structure TwoLevelDecomposition (ι : Type v) (V : Type u)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Coarse subspace `V₀`. -/
  coarse : Submodule ℝ V
  /-- Family of local subspaces `(V_i)_{i ∈ ι}`. -/
  localSubspace : ι → Submodule ℝ V
  /-- Closedness of the coarse subspace `V₀`. -/
  isClosed_coarse : IsClosed (coarse : Set V)
  /-- Closedness of each local subspace `V_i`. -/
  isClosed_local : ∀ i : ι, IsClosed (localSubspace i : Set V)
  /-- Spanning condition `V₀ ⊔ ⨆ i, V_i = ⊤`. -/
  sup_iSup_eq_top : coarse ⊔ (⨆ i : ι, localSubspace i) = ⊤
namespace TwoLevelDecomposition
variable {ι : Type v} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
section Projections
variable [CompleteSpace V]
private lemma starProj_isPositive {S : Submodule ℝ V} (hS : IsClosed (S : Set V)) :
    (have := hS.completeSpace_coe; S.starProjection).IsPositive :=
  have := hS.completeSpace_coe; (ContinuousLinearMap.isPositive_iff' _).mpr
    ⟨S.starProjection_isSymmetric.isSelfAdjoint, fun u ↦ (sq_nonneg ‖S.starProjection u‖).trans_eq
      (by rw [← real_inner_self_eq_norm_sq, ← S.inner_starProjection_left_eq_right,
        S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem u)])⟩
section
variable (D : TwoLevelDecomposition ι V)
/-- Canonical orthogonal projection `P₀ : V →L[ℝ] V` onto `D.coarse`. -/
noncomputable def coarseProj : V →L[ℝ] V :=
  have := D.isClosed_coarse.completeSpace_coe; D.coarse.starProjection
/-- Definitional unfolding of `TwoLevelDecomposition.coarseProj`. -/
theorem coarseProj_def :
    D.coarseProj = have := D.isClosed_coarse.completeSpace_coe; D.coarse.starProjection := by rfl
/-- Canonical orthogonal projection `P_i : V →L[ℝ] V` onto `D.localSubspace i`. -/
noncomputable def localProj (i : ι) : V →L[ℝ] V :=
  have := (D.isClosed_local i).completeSpace_coe; (D.localSubspace i).starProjection
/-- Definitional unfolding of `TwoLevelDecomposition.localProj`. -/
theorem localProj_def (i : ι) : D.localProj i =
    have := (D.isClosed_local i).completeSpace_coe; (D.localSubspace i).starProjection := by rfl
/-- Range membership `D.coarseProj u ∈ D.coarse`. -/
@[simp] theorem coarseProj_mem (u : V) : D.coarseProj u ∈ D.coarse :=
  have := D.isClosed_coarse.completeSpace_coe; D.coarse.starProjection_apply_mem u
/-- Range membership `D.localProj i u ∈ D.localSubspace i`. -/
@[simp] theorem localProj_mem (i : ι) (u : V) : D.localProj i u ∈ D.localSubspace i :=
  have := (D.isClosed_local i).completeSpace_coe; (D.localSubspace i).starProjection_apply_mem u
/-- Fixed-point property on `D.coarse`. -/
theorem coarseProj_apply_of_mem {u : V} (hu : u ∈ D.coarse) : D.coarseProj u = u :=
  have := D.isClosed_coarse.completeSpace_coe; D.coarse.starProjection_eq_self_iff.mpr hu
/-- Fixed-point property on `D.localSubspace i`. -/
theorem localProj_apply_of_mem {i : ι} {u : V} (hu : u ∈ D.localSubspace i) :
    D.localProj i u = u := have := (D.isClosed_local i).completeSpace_coe
  (D.localSubspace i).starProjection_eq_self_iff.mpr hu
/-- Symmetry of `D.coarseProj`. -/
theorem inner_coarseProj_left (u v : V) : ⟪D.coarseProj u, v⟫_ℝ = ⟪u, D.coarseProj v⟫_ℝ :=
  have := D.isClosed_coarse.completeSpace_coe; D.coarse.inner_starProjection_left_eq_right u v
/-- Symmetry of `D.localProj i`. -/
theorem inner_localProj_left (i : ι) (u v : V) :
    ⟪D.localProj i u, v⟫_ℝ = ⟪u, D.localProj i v⟫_ℝ :=
  have := (D.isClosed_local i).completeSpace_coe
  (D.localSubspace i).inner_starProjection_left_eq_right u v
/-- Variational characterization of `D.coarseProj`. -/
theorem inner_coarseProj_eq_of_mem (u : V) {v : V} (hv : v ∈ D.coarse) :
    ⟪D.coarseProj u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [D.inner_coarseProj_left, D.coarseProj_apply_of_mem hv]
/-- Variational characterization of `D.localProj i`. -/
theorem inner_localProj_eq_of_mem {i : ι} (u : V) {v : V} (hv : v ∈ D.localSubspace i) :
    ⟪D.localProj i u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [D.inner_localProj_left, D.localProj_apply_of_mem hv]
/-- Energy identity `⟪D.coarseProj u, u⟫_ℝ = ‖D.coarseProj u‖ ^ 2`. -/
theorem coarseProj_inner_self (u : V) : ⟪D.coarseProj u, u⟫_ℝ = ‖D.coarseProj u‖ ^ 2 := by
  rw [real_inner_comm, ← D.inner_coarseProj_eq_of_mem u (D.coarseProj_mem u),
    real_inner_self_eq_norm_sq]
/-- Energy identity `⟪D.localProj i u, u⟫_ℝ = ‖D.localProj i u‖ ^ 2`. -/
theorem localProj_inner_self (i : ι) (u : V) :
    ⟪D.localProj i u, u⟫_ℝ = ‖D.localProj i u‖ ^ 2 := by
  rw [real_inner_comm, ← D.inner_localProj_eq_of_mem u (D.localProj_mem i u),
    real_inner_self_eq_norm_sq]
/-- Non-expansiveness `‖D.coarseProj u‖ ≤ ‖u‖`. -/
theorem norm_coarseProj_apply_le (u : V) : ‖D.coarseProj u‖ ≤ ‖u‖ :=
  have := D.isClosed_coarse.completeSpace_coe; D.coarse.norm_starProjection_apply_le u
/-- Positivity of `D.coarseProj`. -/
theorem coarseProj_isPositive : D.coarseProj.IsPositive := starProj_isPositive D.isClosed_coarse
/-- Positivity of `D.localProj i`. -/
theorem localProj_isPositive (i : ι) : (D.localProj i).IsPositive :=
  starProj_isPositive (D.isClosed_local i)
end
/-- The two-level additive Schwarz operator `P_ad = P₀ + ∑ i, P_i`. -/
noncomputable def additiveSchwarzOp [Fintype ι] (D : TwoLevelDecomposition ι V) : V →L[ℝ] V :=
  D.coarseProj + ∑ i : ι, D.localProj i
/-- Definitional unfolding of `TwoLevelDecomposition.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_def [Fintype ι] (D : TwoLevelDecomposition ι V) :
    D.additiveSchwarzOp = D.coarseProj + ∑ i : ι, D.localProj i := by rfl
/-- Pointwise evaluation `D.additiveSchwarzOp u = D.coarseProj u + ∑ i, D.localProj i u`. -/
@[simp] theorem additiveSchwarzOp_apply [Fintype ι] (D : TwoLevelDecomposition ι V) (u : V) :
    D.additiveSchwarzOp u = D.coarseProj u + ∑ i : ι, D.localProj i u := by
  simp only [additiveSchwarzOp, add_apply, sum_apply]
/-- Self-adjointness of `D.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_isSelfAdjoint [Fintype ι] (D : TwoLevelDecomposition ι V) :
    IsSelfAdjoint D.additiveSchwarzOp := (show D.additiveSchwarzOp.IsSymmetric from fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, D.additiveSchwarzOp_apply, inner_add_left,
    inner_add_right, sum_inner, inner_sum, D.inner_coarseProj_left u v]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ D.inner_localProj_left i u v)).isSelfAdjoint
/-- Energy identity `⟪D.additiveSchwarzOp u, u⟫_ℝ = ‖P₀ u‖^2 + ∑ i, ‖P_i u‖^2`. -/
theorem additiveSchwarzOp_inner_self [Fintype ι] (D : TwoLevelDecomposition ι V) (u : V) :
    ⟪D.additiveSchwarzOp u, u⟫_ℝ = ‖D.coarseProj u‖ ^ 2 + ∑ i : ι, ‖D.localProj i u‖ ^ 2 := by
  rw [D.additiveSchwarzOp_apply, inner_add_left, D.coarseProj_inner_self, sum_inner]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ D.localProj_inner_self i u)
/-- Positivity of `D.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_isPositive [Fintype ι] (D : TwoLevelDecomposition ι V) :
    D.additiveSchwarzOp.IsPositive := (ContinuousLinearMap.isPositive_iff' _).mpr
  ⟨D.additiveSchwarzOp_isSelfAdjoint, fun u ↦ by rw [D.additiveSchwarzOp_inner_self]; positivity⟩
/-- Kernel triviality `D.additiveSchwarzOp u = 0 ↔ u = 0`. -/
theorem additiveSchwarzOp_eq_zero_iff [Fintype ι] (D : TwoLevelDecomposition ι V) (u : V) :
    D.additiveSchwarzOp u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hs := (D.additiveSchwarzOp_inner_self u).symm.trans (by rw [h, inner_zero_left])
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hs
  have hk : ⊤ ≤ LinearMap.ker (innerSL ℝ u : V →ₗ[ℝ] ℝ) := D.sup_iSup_eq_top ▸ sup_le
    (fun v hv ↦ by simp [← D.inner_coarseProj_eq_of_mem u hv, by simpa using hs.1])
    (iSup_le fun i v hv ↦ by
      simp [← D.inner_localProj_eq_of_mem u hv, by simpa using hs.2 i (Finset.mem_univ i)])
  simpa using hk (Submodule.mem_top : u ∈ ⊤)
end Projections
/-- Two-level stable splitting predicate with constant `C₀ > 0`. -/
def HasStableSplitting [Fintype ι] (D : TwoLevelDecomposition ι V) (C₀ : ℝ) : Prop :=
  0 < C₀ ∧ ∀ u : V, ∃ (u₀ : V) (uLoc : ι → V), u₀ ∈ D.coarse ∧ (∀ i, uLoc i ∈ D.localSubspace i) ∧
    u = u₀ + ∑ i, uLoc i ∧ ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2
/-- Definitional unfolding of `TwoLevelDecomposition.HasStableSplitting`. -/
theorem hasStableSplitting_def [Fintype ι] (D : TwoLevelDecomposition ι V) (C₀ : ℝ) :
    D.HasStableSplitting C₀ = (0 < C₀ ∧ ∀ u : V, ∃ (u₀ : V) (uLoc : ι → V), u₀ ∈ D.coarse ∧
      (∀ i, uLoc i ∈ D.localSubspace i) ∧ u = u₀ + ∑ i, uLoc i ∧
      ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) := by rfl
/-- Equivalence characterization of `TwoLevelDecomposition.HasStableSplitting`. -/
theorem hasStableSplitting_iff [Fintype ι] (D : TwoLevelDecomposition ι V) (C₀ : ℝ) :
    D.HasStableSplitting C₀ ↔ 0 < C₀ ∧ ∀ u : V, ∃ (u₀ : V) (uLoc : ι → V), u₀ ∈ D.coarse ∧
      (∀ i, uLoc i ∈ D.localSubspace i) ∧ u = u₀ + ∑ i, uLoc i ∧
      ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2 := by rfl
/-- Monotonicity of `HasStableSplitting` in `C₀`. -/
theorem HasStableSplitting.mono [Fintype ι] {D : TwoLevelDecomposition ι V} {C₀ C₁ : ℝ}
    (hS : D.HasStableSplitting C₀) (hC : C₀ ≤ C₁) : D.HasStableSplitting C₁ :=
  ⟨hS.1.trans_le hC, fun u ↦ let ⟨u₀, uLoc, hc, hl, hs, hb⟩ := hS.2 u; ⟨u₀, uLoc, hc, hl, hs,
    hb.trans (mul_le_mul_of_nonneg_right (by nlinarith [hS.1]) (sq_nonneg _))⟩⟩
/-- Strengthened Cauchy–Schwarz condition on `D.localSubspace` with symmetric `E`. -/
def HasStrengthenedCauchySchwarz (D : TwoLevelDecomposition ι V) (E : Matrix ι ι ℝ) : Prop :=
  (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧
    ∀ i j, ∀ u ∈ D.localSubspace i, ∀ v ∈ D.localSubspace j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖
/-- Definitional unfolding of `TwoLevelDecomposition.HasStrengthenedCauchySchwarz`. -/
theorem hasStrengthenedCauchySchwarz_def (D : TwoLevelDecomposition ι V) (E : Matrix ι ι ℝ) :
    D.HasStrengthenedCauchySchwarz E = ((∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧ ∀ i j,
    ∀ u ∈ D.localSubspace i, ∀ v ∈ D.localSubspace j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖) := by rfl
/-- Equivalence characterization of `TwoLevelDecomposition.HasStrengthenedCauchySchwarz`. -/
theorem hasStrengthenedCauchySchwarz_iff (D : TwoLevelDecomposition ι V) (E : Matrix ι ι ℝ) :
    D.HasStrengthenedCauchySchwarz E ↔ (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧ ∀ i j,
    ∀ u ∈ D.localSubspace i, ∀ v ∈ D.localSubspace j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖ := by rfl
/-- Monotonicity of `HasStrengthenedCauchySchwarz` under entrywise upper bounds. -/
theorem HasStrengthenedCauchySchwarz.mono {D : TwoLevelDecomposition ι V} {E F : Matrix ι ι ℝ}
    (hE : D.HasStrengthenedCauchySchwarz E) (hF_symm : ∀ i j, F i j = F j i)
    (hEF : ∀ i j, E i j ≤ F i j) : D.HasStrengthenedCauchySchwarz F :=
  ⟨hF_symm, fun i j ↦ (hE.2.1 i j).trans (hEF i j), fun i j u hu v hv ↦
    (hE.2.2 i j u hu v hv).trans (by gcongr; exact hEF i j)⟩
/-- All-ones matrix `E = 1` always satisfies `HasStrengthenedCauchySchwarz`. -/
theorem hasStrengthenedCauchySchwarz_ones (D : TwoLevelDecomposition ι V) :
    D.HasStrengthenedCauchySchwarz (Matrix.of fun _ _ ↦ (1 : ℝ)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ zero_le_one, fun _ _ u _ v _ ↦ by
    simpa only [Matrix.of_apply, one_mul] using abs_real_inner_le_norm u v⟩
/-- Orthogonal `n_c`-coloring of the local subspaces `D.localSubspace`. -/
def HasLocalColoring (D : TwoLevelDecomposition ι V) (n_c : ℕ) : Prop :=
  ∃ color : ι → Fin n_c, ∀ i j, color i = color j → i ≠ j → D.localSubspace i ⟂ D.localSubspace j
/-- Definitional unfolding of `TwoLevelDecomposition.HasLocalColoring`. -/
theorem hasLocalColoring_def (D : TwoLevelDecomposition ι V) (n_c : ℕ) :
    D.HasLocalColoring n_c = (∃ color : ι → Fin n_c,
      ∀ i j, color i = color j → i ≠ j → D.localSubspace i ⟂ D.localSubspace j) := by rfl
/-- Inner-product characterization of `TwoLevelDecomposition.HasLocalColoring`. -/
theorem hasLocalColoring_iff (D : TwoLevelDecomposition ι V) (n_c : ℕ) :
    D.HasLocalColoring n_c ↔ ∃ color : ι → Fin n_c, ∀ i j, color i = color j → i ≠ j →
      ∀ u ∈ D.localSubspace i, ∀ v ∈ D.localSubspace j, ⟪u, v⟫_ℝ = 0 := by
  simp_rw [hasLocalColoring_def, Submodule.isOrtho_iff_inner_eq]
/-- Monotonicity of `HasLocalColoring` in `n_c`. -/
theorem HasLocalColoring.mono {D : TwoLevelDecomposition ι V} {n₁ n₂ : ℕ}
    (hC : D.HasLocalColoring n₁) (hn : n₁ ≤ n₂) : D.HasLocalColoring n₂ :=
  let ⟨c, hc⟩ := hC; ⟨fun i ↦ Fin.castLE hn (c i), fun i j h ↦ hc i j (Fin.castLE_injective hn h)⟩
/-- Optimal squared two-level stable-splitting constant of `D`. -/
noncomputable def optimalSplittingConstSq [Fintype ι] (D : TwoLevelDecomposition ι V) : ℝ :=
  sSup {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = sInf {s : ℝ | ∃ (u₀ : V) (uLoc : ι → V), u₀ ∈ D.coarse ∧
    (∀ i, uLoc i ∈ D.localSubspace i) ∧ u = u₀ + ∑ i, uLoc i ∧ s = ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2}}
/-- Definitional unfolding of `TwoLevelDecomposition.optimalSplittingConstSq`. -/
theorem optimalSplittingConstSq_def [Fintype ι] (D : TwoLevelDecomposition ι V) :
    D.optimalSplittingConstSq = sSup {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = sInf {s : ℝ |
      ∃ (u₀ : V) (uLoc : ι → V), u₀ ∈ D.coarse ∧ (∀ i, uLoc i ∈ D.localSubspace i) ∧
        u = u₀ + ∑ i, uLoc i ∧ s = ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2}} := by rfl
/-- Canonical embedding of `TwoLevelDecomposition ι V` into `SubspaceDecomposition (Option ι) V`. -/
def toSubspaceDecomposition (D : TwoLevelDecomposition ι V) :
    SubspaceDecomposition (Option ι) V where
  subspace o := o.elim D.coarse D.localSubspace
  isClosed o := Option.casesOn o D.isClosed_coarse D.isClosed_local
  iSup_eq_top := eq_top_iff.mpr <| D.sup_iSup_eq_top ▸ sup_le
    (le_iSup (fun o : Option ι ↦ o.elim D.coarse D.localSubspace) none)
    (iSup_le fun i ↦ le_iSup (fun o : Option ι ↦ o.elim D.coarse D.localSubspace) (some i))
/-- Equivalence of stable splitting under `TwoLevelDecomposition.toSubspaceDecomposition`. -/
theorem toSubspaceDecomposition_hasStableSplitting_iff [Fintype ι]
    (D : TwoLevelDecomposition ι V) (C₀ : ℝ) :
    D.HasStableSplitting C₀ ↔ D.toSubspaceDecomposition.HasStableSplitting C₀ := by
  rw [D.hasStableSplitting_iff, SubspaceDecomposition.hasStableSplitting_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ⟨fun ⟨u₀, uLoc, hc, hl, hs, hb⟩ ↦
    ⟨fun o : Option ι ↦ o.elim u₀ uLoc, Option.forall.mpr ⟨hc, hl⟩,
      by simpa [Fintype.sum_option] using hs, by simpa [Fintype.sum_option] using hb⟩,
    fun ⟨w, hw, hs, hb⟩ ↦ ⟨w none, fun i ↦ w (some i), (Option.forall.mp hw).1,
      (Option.forall.mp hw).2, by simpa [Fintype.sum_option] using hs,
      by simpa [Fintype.sum_option] using hb⟩⟩
/-- Agreement of `D.toSubspaceDecomposition.proj none` with `D.coarseProj`. -/
theorem toSubspaceDecomposition_proj_none [CompleteSpace V] (D : TwoLevelDecomposition ι V) :
    D.toSubspaceDecomposition.proj none = D.coarseProj := by
  have : CompleteSpace (D.toSubspaceDecomposition.subspace none) :=
    (D.toSubspaceDecomposition.isClosed none).completeSpace_coe
  rw [D.toSubspaceDecomposition.proj_eq_starProjection none, D.coarseProj_def]; rfl
/-- Agreement of `D.toSubspaceDecomposition.proj (some i)` with `D.localProj i`. -/
theorem toSubspaceDecomposition_proj_some [CompleteSpace V] (D : TwoLevelDecomposition ι V)
    (i : ι) : D.toSubspaceDecomposition.proj (some i) = D.localProj i := by
  have : CompleteSpace (D.toSubspaceDecomposition.subspace (some i)) :=
    (D.toSubspaceDecomposition.isClosed (some i)).completeSpace_coe
  rw [D.toSubspaceDecomposition.proj_eq_starProjection (some i), D.localProj_def]; rfl
/-- Agreement of `D.toSubspaceDecomposition.additiveSchwarzOp` with `D.additiveSchwarzOp`. -/
theorem toSubspaceDecomposition_additiveSchwarzOp [Fintype ι] [CompleteSpace V]
    (D : TwoLevelDecomposition ι V) :
    D.toSubspaceDecomposition.additiveSchwarzOp = D.additiveSchwarzOp := by
  rw [SubspaceDecomposition.additiveSchwarzOp_def, Fintype.sum_option, D.additiveSchwarzOp_def,
    D.toSubspaceDecomposition_proj_none]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ D.toSubspaceDecomposition_proj_some i)
private lemma option_split_set_eq [Fintype ι] (D : TwoLevelDecomposition ι V) (u : V) :
    {s : ℝ | ∃ (u₀ : V) (uLoc : ι → V), u₀ ∈ D.coarse ∧ (∀ i, uLoc i ∈ D.localSubspace i) ∧
      u = u₀ + ∑ i, uLoc i ∧ s = ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2} =
    {s : ℝ | ∃ w : Option ι → V, (∀ i, w i ∈ D.toSubspaceDecomposition.subspace i) ∧
      u = ∑ i, w i ∧ s = ∑ i, ‖w i‖ ^ 2} :=
  Set.ext fun _ ↦ ⟨fun ⟨u₀, uLoc, hc, hl, hs, hb⟩ ↦ ⟨fun o : Option ι ↦ o.elim u₀ uLoc,
    Option.forall.mpr ⟨hc, hl⟩, by simpa [Fintype.sum_option] using hs,
    by simpa [Fintype.sum_option] using hb⟩,
    fun ⟨w, hw, hs, hb⟩ ↦ ⟨w none, fun i ↦ w (some i), (Option.forall.mp hw).1,
      (Option.forall.mp hw).2, by simpa [Fintype.sum_option] using hs,
      by simpa [Fintype.sum_option] using hb⟩⟩
/-- Agreement of `optimalSplittingConstSq` under `toSubspaceDecomposition`. -/
theorem toSubspaceDecomposition_optimalSplittingConstSq [Fintype ι]
    (D : TwoLevelDecomposition ι V) :
    D.optimalSplittingConstSq = D.toSubspaceDecomposition.optimalSplittingConstSq := by
  rw [D.optimalSplittingConstSq_def, SubspaceDecomposition.optimalSplittingConstSq_def]
  simp_rw [option_split_set_eq D]
end TwoLevelDecomposition
/-! ### 3. Lions's Stable-Splitting Lemma, Coloring Bounds, and Condition Number -/
section PositiveOpHelpers
private lemma option_sq_cs {ι : Type*} [Fintype ι] {a₀ b₀ A B s : ℝ} {a b : ι → ℝ}
    (hA : a₀ ^ 2 + ∑ i, a i ^ 2 ≤ A) (hB : b₀ ^ 2 + ∑ i, b i ^ 2 = B) (hs0 : 0 ≤ s)
    (hs : s ≤ a₀ * b₀ + ∑ i, a i * b i) : s ^ 2 ≤ A * B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Option.elim · a₀ a) (Option.elim · b₀ b)
  simp only [Fintype.sum_option] at h; rw [← hB]
  exact ((pow_le_pow_left₀ hs0 hs 2).trans h).trans
    (mul_le_mul_of_nonneg_right hA (by positivity))
private lemma sq_inner_le_of_norm_sq_le {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {q u : V} {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hsq : s = ⟪q, u⟫_ℝ) (hq : ‖q‖ ^ 2 ≤ B * s) : s ≤ B * ‖u‖ ^ 2 :=
  le_of_sq_le_mul_self hs (mul_nonneg hB (sq_nonneg _)) <| by
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg ‖u‖), real_inner_le_norm q u,
      norm_nonneg q, norm_nonneg u]
end PositiveOpHelpers
section LionsAndConditionBounds
variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]
private lemma split_inner_eq (D : TwoLevelDecomposition ι V) {u u₀ v : V} {uLoc : ι → V}
    (hc : u₀ ∈ D.coarse) (hl : ∀ i, uLoc i ∈ D.localSubspace i) (hsum : u = u₀ + ∑ i, uLoc i) :
    ⟪u₀, D.coarseProj v⟫_ℝ + ∑ i, ⟪uLoc i, D.localProj i v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [← D.inner_coarseProj_left, D.coarseProj_apply_of_mem hc]; simp_rw [← D.inner_localProj_left,
    fun i ↦ D.localProj_apply_of_mem (hl i)]; rw [← sum_inner, ← inner_add_left, ← hsum]
/-- Pointwise quadratic-form lower bound from a two-level stable splitting (`C₀ > 0`). -/
theorem lionsLemma_stableSubspaceDecomp_energyLower (D : TwoLevelDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) :
    C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪D.additiveSchwarzOp u, u⟫_ℝ := by
  by_cases hu : u = 0; · simp [hu]
  obtain ⟨hC₀, u₀, uLoc, hc, hl, hsum, hbd⟩ := hS.1, hS.2 u
  have h4 := option_sq_cs hbd (D.additiveSchwarzOp_inner_self u).symm (sq_nonneg ‖u‖) <| by
    rw [← real_inner_self_eq_norm_sq, ← split_inner_eq D hc hl hsum]
    exact add_le_add (real_inner_le_norm _ _) (Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _)
  rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hC₀)]
  exact le_of_mul_le_mul_right (by nlinarith) (sq_pos_of_pos (norm_pos_iff.mpr hu))
/-- **P.-L. Lions's Stable-Splitting Lower Eigenvalue Lemma**: `λ_min(P_ad) ≥ C₀⁻²`. -/
theorem lionsLemma_stableSubspaceDecomp_minEigenLower [Nontrivial V]
    (D : TwoLevelDecomposition ι V) {C₀ : ℝ} (hS : D.HasStableSplitting C₀) :
    C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp :=
  (le_minRayleigh_iff D.additiveSchwarzOp).2 (lionsLemma_stableSubspaceDecomp_energyLower D hS)
namespace TwoLevelDecomposition
section
variable (D : TwoLevelDecomposition ι V) {C₀ : ℝ} (hS : D.HasStableSplitting C₀)
/-- Continuous linear equivalence `V ≃L[ℝ] V` induced by `D.additiveSchwarzOp`. -/
noncomputable def additiveSchwarzEquiv : V ≃L[ℝ] V :=
  D.toSubspaceDecomposition.additiveSchwarzEquiv
    ((D.toSubspaceDecomposition_hasStableSplitting_iff C₀).mp hS)
/-- Coercion of `D.additiveSchwarzEquiv hS` is `D.additiveSchwarzOp`. -/
@[simp] theorem coe_additiveSchwarzEquiv :
    (D.additiveSchwarzEquiv hS : V →L[ℝ] V) = D.additiveSchwarzOp := by
  ext u
  exact (D.toSubspaceDecomposition.additiveSchwarzEquiv_apply _ u).trans
    (congrArg (· u) D.toSubspaceDecomposition_additiveSchwarzOp)
/-- Inverse `P_ad⁻¹ : V →L[ℝ] V` of the two-level additive Schwarz operator. -/
noncomputable def additiveSchwarzInv : V →L[ℝ] V :=
  D.toSubspaceDecomposition.additiveSchwarzInv
    ((D.toSubspaceDecomposition_hasStableSplitting_iff C₀).mp hS)
/-- Definitional unfolding of `TwoLevelDecomposition.additiveSchwarzInv`. -/
theorem additiveSchwarzInv_def :
    D.additiveSchwarzInv hS = (D.additiveSchwarzEquiv hS).symm.toContinuousLinearMap :=
  D.toSubspaceDecomposition.additiveSchwarzInv_def _
/-- Right inverse identity `D.additiveSchwarzOp (D.additiveSchwarzInv hS u) = u`. -/
theorem additiveSchwarzOp_additiveSchwarzInv (u : V) :
    D.additiveSchwarzOp (D.additiveSchwarzInv hS u) = u := by
  rw [← D.toSubspaceDecomposition_additiveSchwarzOp]
  exact D.toSubspaceDecomposition.additiveSchwarzOp_additiveSchwarzInv _ u
/-- Left inverse identity `D.additiveSchwarzInv hS (D.additiveSchwarzOp u) = u`. -/
theorem additiveSchwarzInv_additiveSchwarzOp (u : V) :
    D.additiveSchwarzInv hS (D.additiveSchwarzOp u) = u := by
  rw [← D.toSubspaceDecomposition_additiveSchwarzOp]
  exact D.toSubspaceDecomposition.additiveSchwarzInv_additiveSchwarzOp _ u
/-- Self-adjointness of `D.additiveSchwarzInv hS`. -/
theorem additiveSchwarzInv_isSelfAdjoint : IsSelfAdjoint (D.additiveSchwarzInv hS) :=
  D.toSubspaceDecomposition.additiveSchwarzInv_isSelfAdjoint _
/-- Positivity of `D.additiveSchwarzInv hS`. -/
theorem additiveSchwarzInv_isPositive : (D.additiveSchwarzInv hS).IsPositive :=
  D.toSubspaceDecomposition.additiveSchwarzInv_isPositive _
end
end TwoLevelDecomposition
/-- Exact Lions variational minimizer `u₀ = P₀ P_ad⁻¹ u`, `u_i = P_i P_ad⁻¹ u`. -/
theorem lionsLemma_variational_minimizer (D : TwoLevelDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) : let v := D.additiveSchwarzInv hS u
    D.coarseProj v ∈ D.coarse ∧ (∀ i, D.localProj i v ∈ D.localSubspace i) ∧
      u = D.coarseProj v + ∑ i, D.localProj i v ∧
      ‖D.coarseProj v‖ ^ 2 + ∑ i, ‖D.localProj i v‖ ^ 2 = ⟪D.additiveSchwarzInv hS u, u⟫_ℝ :=
  let v := D.additiveSchwarzInv hS u
  ⟨D.coarseProj_mem v, (D.localProj_mem · v),
   by rw [← D.additiveSchwarzOp_apply v, D.additiveSchwarzOp_additiveSchwarzInv],
   by rw [← D.additiveSchwarzOp_inner_self v, D.additiveSchwarzOp_additiveSchwarzInv,
     real_inner_comm]⟩
/-- **P.-L. Lions's Variational Optimality Characterization**: `⟪P_ad⁻¹ u, u⟫_ℝ` minimizes
`‖u₀‖² + ∑ i, ‖u_i‖²` over all decompositions `u = u₀ + ∑ i, u_i`. -/
theorem lionsLemma_variational_identity (D : TwoLevelDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) : IsLeast {s : ℝ | ∃ (u₀ : V) (uLoc : ι → V),
      u₀ ∈ D.coarse ∧ (∀ i, uLoc i ∈ D.localSubspace i) ∧ u = u₀ + ∑ i, uLoc i ∧
        s = ‖u₀‖ ^ 2 + ∑ i, ‖uLoc i‖ ^ 2} ⟪D.additiveSchwarzInv hS u, u⟫_ℝ := by
  have hL := lions_variational_identity D.toSubspaceDecomposition
    ((D.toSubspaceDecomposition_hasStableSplitting_iff C₀).mp hS) u
  rwa [← TwoLevelDecomposition.option_split_set_eq D u] at hL
/-- **P.-L. Lions's Equivalence**: for `C₀ > 0`,
`D.HasStableSplitting C₀ ↔ C₀⁻² ≤ λ_min(P_ad)`. -/
theorem lionsLemma_stableSplitting_iff_minEigenLower [Nontrivial V]
    (D : TwoLevelDecomposition ι V) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    D.HasStableSplitting C₀ ↔ C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp := by
  rw [D.toSubspaceDecomposition_hasStableSplitting_iff C₀,
    ← D.toSubspaceDecomposition_additiveSchwarzOp]
  exact lions_stableSplitting_iff_minRayleigh D.toSubspaceDecomposition hC₀
/-- Exact optimality: `D.optimalSplittingConstSq = (minRayleigh D.additiveSchwarzOp)⁻¹`. -/
theorem lionsLemma_optimalSplittingConstSq_eq_inv_minEigen [Nontrivial V]
    (D : TwoLevelDecomposition ι V) (hex : ∃ C₀, D.HasStableSplitting C₀) :
    D.optimalSplittingConstSq = (minRayleigh D.additiveSchwarzOp)⁻¹ := by
  rw [D.toSubspaceDecomposition_optimalSplittingConstSq,
    ← D.toSubspaceDecomposition_additiveSchwarzOp]
  obtain ⟨C₀, hS⟩ := hex
  exact lions_optimalSplittingConstSq_eq_inv_minRayleigh D.toSubspaceDecomposition
    ⟨C₀, (D.toSubspaceDecomposition_hasStableSplitting_iff C₀).mp hS⟩
omit [Fintype ι] in
private lemma sum_localProj_sq_eq_inner (D : TwoLevelDecomposition ι V) (S : Finset ι) (u : V) :
    ∑ i ∈ S, ‖D.localProj i u‖ ^ 2 = ⟪∑ i ∈ S, D.localProj i u, u⟫_ℝ := by
  rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (D.localProj_inner_self i u).symm
private lemma maxEigenUpper_of_localSum [Nontrivial V] (D : TwoLevelDecomposition ι V) {B : ℝ}
    (hB : ∀ u : V, ∑ i : ι, ‖D.localProj i u‖ ^ 2 ≤ B * ‖u‖ ^ 2) :
    maxRayleigh D.additiveSchwarzOp ≤ B + 1 := (maxRayleigh_le_iff _).2 fun u ↦ by
  rw [D.additiveSchwarzOp_inner_self u]
  linarith [hB u, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (D.norm_coarseProj_apply_le u)]
/-- **Two-Level Strengthened Cauchy–Schwarz Upper Eigenvalue Bound**. -/
theorem scs_additiveSchwarz_maxEigenUpper [Nontrivial V] (D : TwoLevelDecomposition ι V)
    {E : Matrix ι ι ℝ} (hE : D.HasStrengthenedCauchySchwarz E) :
    maxRayleigh D.additiveSchwarzOp ≤ symmMatrixRayleighBound E + 1 :=
  maxEigenUpper_of_localSum D fun u ↦ sq_inner_le_of_norm_sq_le (by positivity)
    (symmMatrixRayleighBound_nonneg hE.2.1) (sum_localProj_sq_eq_inner D Finset.univ u) <| by
      rw [← real_inner_self_eq_norm_sq]; simp_rw [sum_inner, inner_sum]
      exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans
        (hE.2.2 i j _ (D.localProj_mem i u) _ (D.localProj_mem j u))).trans
        (quadForm_le_symmMatrixRayleighBound E _)
/-- **Two-Level Finite-Coloring Upper Eigenvalue Bound** (`λ_max(P_ad) ≤ n_c + 1`). -/
theorem finiteColoring_additiveSchwarz_maxEigenUpper [Nontrivial V]
    (D : TwoLevelDecomposition ι V) {n_c : ℕ} (hC : D.HasLocalColoring n_c) :
    maxRayleigh D.additiveSchwarzOp ≤ (n_c : ℝ) + 1 :=
  maxEigenUpper_of_localSum D fun u ↦ by
    classical
    obtain ⟨color, hcolor⟩ := hC; rw [← Finset.sum_fiberwise Finset.univ color]
    refine (Finset.sum_le_sum fun c _ ↦ (?_ : _ ≤ ‖u‖ ^ 2)).trans_eq (by simp)
    let S := Finset.univ.filter (color · = c); let p := ∑ i ∈ S, D.localProj i u
    have hp : ‖p‖ ^ 2 = ∑ i ∈ S, ‖D.localProj i u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; simp only [p, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j hj hij ↦ (Submodule.isOrtho_iff_inner_eq.mp (hcolor j i
        ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm) hij))
        _ (D.localProj_mem j u) _ (D.localProj_mem i u)) (fun hi' ↦ absurd hi hi'),
        real_inner_self_eq_norm_sq]
    nlinarith [hp, sum_localProj_sq_eq_inner D S u, real_inner_le_norm p u, sq_nonneg (‖p‖ - ‖u‖)]
/-- **Two-Level SCS + Row-Sum Upper Eigenvalue Chain**: `λ_max(P_ad) ≤ ρ(E) + 1 ≤ n_c + 1`. -/
theorem scs_rowSum_additiveSchwarz_maxEigenUpper [Nontrivial V] (D : TwoLevelDecomposition ι V)
    {n_c : ℕ} {E : Matrix ι ι ℝ} (hE : D.HasStrengthenedCauchySchwarz E)
    (hrow : ∀ i, ∑ j, E i j ≤ (n_c : ℝ)) :
    maxRayleigh D.additiveSchwarzOp ≤ symmMatrixRayleighBound E + 1 ∧
      symmMatrixRayleighBound E + 1 ≤ (n_c : ℝ) + 1 := ⟨scs_additiveSchwarz_maxEigenUpper D hE,
  by linarith [symmMatrixRayleighBound_le_of_rowSum_le hE.1 hE.2.1 (Nat.cast_nonneg n_c) hrow]⟩
private lemma twoLevelCond_of_upper [Nontrivial V] (D : TwoLevelDecomposition ι V) {C₀ B : ℝ}
    (hS : D.HasStableSplitting C₀) (hhi : maxRayleigh D.additiveSchwarzOp ≤ B) :
    symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * B :=
  (symmConditionNumber_le_of_bounds (by positivity [hS.1])
    (lionsLemma_stableSubspaceDecomp_energyLower D hS)
    fun u ↦ (maxRayleigh_le_iff _).1 hhi u).trans_eq (by field_simp [hS.1.ne'])
/-- **Two-Level Additive Schwarz Condition Number Bound (SCS Form)**:
`κ(P_ad) ≤ C₀²(ρ(E) + 1)`. -/
theorem twoLevelSchwarz_conditionNumber_c0SqRho [Nontrivial V]
    (D : TwoLevelDecomposition ι V) {C₀ : ℝ} {E : Matrix ι ι ℝ}
    (hS : D.HasStableSplitting C₀) (hE : D.HasStrengthenedCauchySchwarz E) :
    symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * (symmMatrixRayleighBound E + 1) :=
  twoLevelCond_of_upper D hS (scs_additiveSchwarz_maxEigenUpper D hE)
/-- **Two-Level Additive Schwarz Condition Number Bound (Coloring Corollary)**. -/
theorem twoLevelSchwarz_conditionNumber_of_coloring [Nontrivial V]
    (D : TwoLevelDecomposition ι V) {C₀ : ℝ} {n_c : ℕ}
    (hS : D.HasStableSplitting C₀) (hC : D.HasLocalColoring n_c) :
    symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * ((n_c : ℝ) + 1) :=
  twoLevelCond_of_upper D hS (finiteColoring_additiveSchwarz_maxEigenUpper D hC)
end LionsAndConditionBounds
/-! ### 4. Concrete SPD Matrix Additive Schwarz Preconditioner -/

section MatrixAdditiveSchwarz
open Matrix
open scoped MatrixOrder
/-- Galerkin restriction submatrix `R * A * Rᵀ`. -/
noncomputable def galerkinSubmatrix {p n : Type*} [Fintype n]
    (R : Matrix p n ℝ) (A : Matrix n n ℝ) : Matrix p p ℝ := R * A * Rᵀ
/-- Definitional unfolding of `galerkinSubmatrix`. -/
theorem galerkinSubmatrix_def {p n : Type*} [Fintype n] (R : Matrix p n ℝ) (A : Matrix n n ℝ) :
    galerkinSubmatrix R A = R * A * Rᵀ := by rfl
/-- `A`-orthogonal `n_c`-coloring of the matrix local ranges `R_iᵀ`. -/
def HasMatrixLocalColoring {ι n : Type*} [Fintype n] {m : ι → Type*}
    (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) (n_c : ℕ) : Prop :=
  ∃ color : ι → Fin n_c, ∀ i j, color i = color j → i ≠ j → R i * A * (R j)ᵀ = 0
/-- Definitional unfolding of `HasMatrixLocalColoring`. -/
theorem hasMatrixLocalColoring_def {ι n : Type*} [Fintype n] {m : ι → Type*}
    (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) (n_c : ℕ) :
    HasMatrixLocalColoring R A n_c = (∃ color : ι → Fin n_c,
      ∀ i j, color i = color j → i ≠ j → R i * A * (R j)ᵀ = 0) := by rfl
/-- Strengthened Cauchy–Schwarz condition in the matrix `A`-energy norm. -/
def HasMatrixStrengthenedCauchySchwarz {ι n : Type*} [Fintype n] {m : ι → Type*}
    [∀ i, Fintype (m i)] (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) (E : Matrix ι ι ℝ) :
    Prop := (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧ ∀ i j (w₁ : m i → ℝ) (w₂ : m j → ℝ),
      |dotProduct w₁ ((R i * A * (R j)ᵀ) *ᵥ w₂)| ≤ E i j *
        Real.sqrt (dotProduct w₁ (galerkinSubmatrix (R i) A *ᵥ w₁)) *
        Real.sqrt (dotProduct w₂ (galerkinSubmatrix (R j) A *ᵥ w₂))
/-- Definitional unfolding of `HasMatrixStrengthenedCauchySchwarz`. -/
theorem hasMatrixStrengthenedCauchySchwarz_def {ι n : Type*} [Fintype n] {m : ι → Type*}
    [∀ i, Fintype (m i)] (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) (E : Matrix ι ι ℝ) :
    HasMatrixStrengthenedCauchySchwarz R A E = ((∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧
      ∀ i j (w₁ : m i → ℝ) (w₂ : m j → ℝ), |dotProduct w₁ ((R i * A * (R j)ᵀ) *ᵥ w₂)| ≤ E i j *
        Real.sqrt (dotProduct w₁ (galerkinSubmatrix (R i) A *ᵥ w₁)) *
        Real.sqrt (dotProduct w₂ (galerkinSubmatrix (R j) A *ᵥ w₂))) := by rfl
/-- Two-level matrix preconditioner inverse `R₀ᵀ A₀⁻¹ R₀ + ∑ i, R_iᵀ A_i⁻¹ R_i`. -/
noncomputable def twoLevelMatrixPrecondInv {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    [DecidableEq m₀] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  R₀ᵀ * (galerkinSubmatrix R₀ A)⁻¹ * R₀ + ∑ i : ι, (R i)ᵀ * (galerkinSubmatrix (R i) A)⁻¹ * R i
/-- Definitional unfolding of `twoLevelMatrixPrecondInv`. -/
theorem twoLevelMatrixPrecondInv_def {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    [DecidableEq m₀] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) :
    twoLevelMatrixPrecondInv R₀ R A = R₀ᵀ * (galerkinSubmatrix R₀ A)⁻¹ * R₀ +
      ∑ i : ι, (R i)ᵀ * (galerkinSubmatrix (R i) A)⁻¹ * R i := by rfl
/-- Concrete two-level matrix additive Schwarz operator `P_ad = M⁻¹ A`. -/
noncomputable def twoLevelMatrixOperator {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    [DecidableEq m₀] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  twoLevelMatrixPrecondInv R₀ R A * A
/-- Definitional unfolding of `twoLevelMatrixOperator`. -/
theorem twoLevelMatrixOperator_def {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    [DecidableEq m₀] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) :
    twoLevelMatrixOperator R₀ R A = twoLevelMatrixPrecondInv R₀ R A * A := by rfl
/-- Action of `twoLevelMatrixOperator` on a vector `x : n → ℝ`. -/
theorem twoLevelMatrixOperator_mulVec {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    [DecidableEq m₀] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) (x : n → ℝ) :
    twoLevelMatrixOperator R₀ R A *ᵥ x = R₀ᵀ *ᵥ ((galerkinSubmatrix R₀ A)⁻¹ *ᵥ (R₀ *ᵥ (A *ᵥ x))) +
      ∑ i : ι, (R i)ᵀ *ᵥ ((galerkinSubmatrix (R i) A)⁻¹ *ᵥ (R i *ᵥ (A *ᵥ x))) := by
  rw [twoLevelMatrixOperator_def, twoLevelMatrixPrecondInv_def, add_mul, add_mulVec,
    Matrix.sum_mul, sum_mulVec]; simp only [Matrix.mul_assoc, mulVec_mulVec]
/-- Two-level matrix stable splitting predicate (`C₀ > 0`) in the `A`-energy norm. -/
def HasMatrixStableSplitting {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    {m : ι → Type*} [∀ i, Fintype (m i)] (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ)
    (A : Matrix n n ℝ) (C₀ : ℝ) : Prop :=
  0 < C₀ ∧ ∀ x : n → ℝ, ∃ (x₀ : m₀ → ℝ) (xLoc : ∀ i, m i → ℝ),
    x = R₀ᵀ *ᵥ x₀ + ∑ i : ι, (R i)ᵀ *ᵥ xLoc i ∧
    dotProduct x₀ (galerkinSubmatrix R₀ A *ᵥ x₀) + ∑ i : ι, dotProduct (xLoc i)
      (galerkinSubmatrix (R i) A *ᵥ xLoc i) ≤ C₀ ^ 2 * dotProduct x (A *ᵥ x)
/-- Definitional unfolding of `HasMatrixStableSplitting`. -/
theorem hasMatrixStableSplitting_def {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀]
    {m : ι → Type*} [∀ i, Fintype (m i)] (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ)
    (A : Matrix n n ℝ) (C₀ : ℝ) :
    HasMatrixStableSplitting R₀ R A C₀ = (0 < C₀ ∧ ∀ x : n → ℝ,
      ∃ (x₀ : m₀ → ℝ) (xLoc : ∀ i, m i → ℝ), x = R₀ᵀ *ᵥ x₀ + ∑ i : ι, (R i)ᵀ *ᵥ xLoc i ∧
        dotProduct x₀ (galerkinSubmatrix R₀ A *ᵥ x₀) + ∑ i : ι, dotProduct (xLoc i)
          (galerkinSubmatrix (R i) A *ᵥ xLoc i) ≤ C₀ ^ 2 * dotProduct x (A *ᵥ x)) := by rfl
private lemma dp_mulVec {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) (u : q → ℝ)
    (y : p → ℝ) : dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose,
    transpose_transpose, dotProduct_comm]
private lemma dp_gal {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (R₁ : Matrix p r ℝ) (A : Matrix r r ℝ) (R₂ : Matrix q r ℝ) (u : p → ℝ) (v : q → ℝ) :
    dotProduct (R₁ᵀ *ᵥ u) (A *ᵥ (R₂ᵀ *ᵥ v)) = dotProduct u ((R₁ * A * R₂ᵀ) *ᵥ v) := by
  rw [dp_mulVec, transpose_transpose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
private lemma gal_symm {p n : Type*} [Fintype n] (Q : Matrix p n ℝ) {A : Matrix n n ℝ}
    (hA : A.IsSymm) : (galerkinSubmatrix Q A).IsSymm := by
  rw [Matrix.IsSymm, galerkinSubmatrix_def, transpose_mul, transpose_mul, transpose_transpose,
    hA.eq, Matrix.mul_assoc]
/-- Positive definiteness of Galerkin submatrix `R * A * Rᵀ` for SPD `A` and injective `Rᵀ`. -/
theorem galerkinSubmatrix_posDef {p n : Type*} [Fintype p] [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {R : Matrix p n ℝ} (hR : Function.Injective Rᵀ.mulVec) :
    (galerkinSubmatrix R A).PosDef := PosDef.of_dotProduct_mulVec_pos
  (isHermitian_iff_isSymm.mpr (gal_symm R hA.isHermitian.isSymm)) fun w hw ↦ by
    rw [star_trivial, galerkinSubmatrix_def, ← dp_gal]; simpa only [star_trivial] using
      hA.dotProduct_mulVec_pos fun h ↦ hw (hR (by simpa using h))
section MatrixHelpers
variable {n p : Type*} [Fintype n]
private lemma spd_nn {A : Matrix n n ℝ} (hA : A.PosDef) (v : n → ℝ) : 0 ≤ dotProduct v (A *ᵥ v) :=
  by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
private lemma spd_sq_le {A : Matrix n n ℝ} (hA : A.PosDef) (u v : n → ℝ) :
    dotProduct u (A *ᵥ v) ^ 2 ≤ dotProduct u (A *ᵥ u) * dotProduct v (A *ᵥ v) :=
  quad_nonneg_sq_le (spd_nn hA v) fun t ↦ by
    have hs : dotProduct v (A *ᵥ u) = dotProduct u (A *ᵥ v) := by
      rw [dotProduct_comm, dp_mulVec, hA.isHermitian.isSymm.eq]
    have h0 := spd_nn hA (u + t • v); simp only [mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at h0; linarith
private lemma spd_le_sqrt {A : Matrix n n ℝ} (hA : A.PosDef) {a b : ℝ} (u v : n → ℝ)
    (ha : a = dotProduct u (A *ᵥ u)) (hb : b = dotProduct v (A *ᵥ v)) :
    dotProduct u (A *ᵥ v) ≤ Real.sqrt a * Real.sqrt b := by
  subst ha hb; rw [← Real.sqrt_mul (spd_nn hA u)]; exact Real.le_sqrt_of_sq_le (spd_sq_le hA u v)
private lemma galTerm_symm (Q : Matrix p n ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm) [Fintype p]
    [DecidableEq p] : (Qᵀ * (galerkinSubmatrix Q A)⁻¹ * Q).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    (gal_symm Q hA).eq, Matrix.mul_assoc]
private noncomputable def gProj [Fintype p] [DecidableEq p] (Q : Matrix p n ℝ) (A : Matrix n n ℝ)
    (x : n → ℝ) : n → ℝ := Qᵀ *ᵥ ((galerkinSubmatrix Q A)⁻¹ *ᵥ (Q *ᵥ (A *ᵥ x)))
section FixedQ
variable [Fintype p] [DecidableEq p] {A : Matrix n n ℝ} (hA : A.PosDef)
  {Q : Matrix p n ℝ} (hQ : Function.Injective Qᵀ.mulVec)
include hA hQ
private lemma galTerm_psd : (Qᵀ * (galerkinSubmatrix Q A)⁻¹ * Q).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    (galerkinSubmatrix_posDef hA hQ).inv.posSemidef.mul_mul_conjTranspose_same Qᵀ
private lemma gProj_dp (w : p → ℝ) (x : n → ℝ) :
    dotProduct (Qᵀ *ᵥ w) (A *ᵥ gProj Q A x) = dotProduct (Qᵀ *ᵥ w) (A *ᵥ x) := by
  rw [gProj, dp_gal, ← galerkinSubmatrix_def, mulVec_mulVec, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (galerkinSubmatrix_posDef hA hQ).isUnit), one_mulVec,
    dotProduct_comm, dp_mulVec, dotProduct_comm]
private lemma gProj_self (x : n → ℝ) :
    dotProduct (gProj Q A x) (A *ᵥ gProj Q A x) = dotProduct (gProj Q A x) (A *ᵥ x) :=
  gProj_dp hA hQ _ x
private lemma gProj_le (x : n → ℝ) :
    dotProduct (gProj Q A x) (A *ᵥ gProj Q A x) ≤ dotProduct x (A *ᵥ x) :=
  le_of_sq_le_mul_self (spd_nn hA _) (spd_nn hA x) <| by
    have h := spd_sq_le hA (gProj Q A x) x; rw [← gProj_self hA hQ x] at h
    exact h.trans_eq (mul_comm _ _)
end FixedQ
end MatrixHelpers
section MatrixTwoLevelTheorems
variable {ι n m₀ : Type*} [Fintype ι] [Fintype n] [Fintype m₀] [DecidableEq m₀]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
/-- Symmetry of `twoLevelMatrixPrecondInv R₀ R A` for symmetric `A`. -/
theorem isSymm_twoLevelMatrixPrecondInv (R₀ : Matrix m₀ n ℝ) (R : ∀ i : ι, Matrix (m i) n ℝ)
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (twoLevelMatrixPrecondInv R₀ R A).IsSymm := by
  rw [Matrix.IsSymm, twoLevelMatrixPrecondInv_def, transpose_add, transpose_sum,
    (galTerm_symm R₀ hA).eq]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (galTerm_symm (R i) hA).eq)
/-- Positive semidefiniteness of `twoLevelMatrixPrecondInv R₀ R A` for SPD `A`. -/
theorem posSemidef_twoLevelMatrixPrecondInv {R₀ : Matrix m₀ n ℝ} {R : ∀ i : ι, Matrix (m i) n ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec)
    (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) : (twoLevelMatrixPrecondInv R₀ R A).PosSemidef :=
  twoLevelMatrixPrecondInv_def R₀ R A ▸ (galTerm_psd hA hR₀).add (Finset.sum_induction _
    PosSemidef (fun _ _ a b ↦ a.add b) PosSemidef.zero fun i _ ↦ galTerm_psd hA (hR i))
/-- **`A`-self-adjointness**: `A * P_ad = P_adᵀ * A`. -/
theorem mul_twoLevelMatrixOperator_eq_transpose_mul (R₀ : Matrix m₀ n ℝ)
    (R : ∀ i : ι, Matrix (m i) n ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A * twoLevelMatrixOperator R₀ R A = (twoLevelMatrixOperator R₀ R A)ᵀ * A := by
  rw [twoLevelMatrixOperator_def, transpose_mul, hA.eq,
    (isSymm_twoLevelMatrixPrecondInv R₀ R hA).eq, Matrix.mul_assoc]
/-- **`A`-symmetry** in quadratic form: `x ⬝ᵥ A *ᵥ (P_ad *ᵥ y) = (P_ad *ᵥ x) ⬝ᵥ A *ᵥ y`. -/
theorem dotProduct_mulVec_twoLevelMatrixOperator_symm (R₀ : Matrix m₀ n ℝ)
    (R : ∀ i : ι, Matrix (m i) n ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm)
    (x y : n → ℝ) : dotProduct x (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ y)) =
      dotProduct (twoLevelMatrixOperator R₀ R A *ᵥ x) (A *ᵥ y) := by
  rw [mulVec_mulVec, mul_twoLevelMatrixOperator_eq_transpose_mul R₀ R hA, ← mulVec_mulVec,
    ← dp_mulVec]
/-- **`A`-positivity**: `0 ≤ x ⬝ᵥ A *ᵥ (P_ad *ᵥ x)` for SPD `A`. -/
theorem dotProduct_mulVec_twoLevelMatrixOperator_nonneg {R₀ : Matrix m₀ n ℝ}
    {R : ∀ i : ι, Matrix (m i) n ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R₀ᵀ.mulVec) (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    (x : n → ℝ) : 0 ≤ dotProduct x (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x)) := by
  rw [twoLevelMatrixOperator_def, dotProduct_comm, dp_mulVec, hA.isHermitian.isSymm.eq,
    ← mulVec_mulVec, dotProduct_comm]; simpa only [star_trivial] using
      (posSemidef_twoLevelMatrixPrecondInv hA hR₀ hR).dotProduct_mulVec_nonneg (A *ᵥ x)
private lemma matOp_energy_eq {R₀ : Matrix m₀ n ℝ} {R : ∀ i : ι, Matrix (m i) n ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec)
    (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) (x : n → ℝ) :
    dotProduct x (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x)) = dotProduct (gProj R₀ A x)
      (A *ᵥ gProj R₀ A x) + ∑ i : ι, dotProduct (gProj (R i) A x) (A *ᵥ gProj (R i) A x) := by
  rw [twoLevelMatrixOperator_mulVec]
  change dotProduct x (A *ᵥ (gProj R₀ A x + ∑ i, gProj (R i) A x)) = _
  rw [mulVec_add, mulVec_sum, dotProduct_add, dotProduct_sum]
  simp_rw [dotProduct_comm x, dp_mulVec, hA.isHermitian.isSymm.eq, gProj_self hA hR₀,
    gProj_self hA (hR _)]
omit [Fintype ι] [Fintype m₀] [DecidableEq m₀] in
private lemma sum_gProj_energy {R : ∀ i : ι, Matrix (m i) n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) (S : Finset ι) (x : n → ℝ) :
    ∑ i ∈ S, dotProduct (gProj (R i) A x) (A *ᵥ gProj (R i) A x) =
      dotProduct (∑ i ∈ S, gProj (R i) A x) (A *ᵥ x) := by
  rw [sum_dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ gProj_self hA (hR i) x
/-- **Concrete Matrix Lions Lower Energy Bound**: `C₀⁻² (x ⬝ᵥ A x) ≤ x ⬝ᵥ A (P_ad x)`. -/
theorem twoLevelMatrixOperator_energyLower {R₀ : Matrix m₀ n ℝ} {R : ∀ i : ι, Matrix (m i) n ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec)
    (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) {C₀ : ℝ}
    (hS : HasMatrixStableSplitting R₀ R A C₀) (x : n → ℝ) : C₀⁻¹ ^ 2 * dotProduct x (A *ᵥ x) ≤
      dotProduct x (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x)) := by
  by_cases hx : x = 0; · simp [hx]
  have hxpos : 0 < dotProduct x (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
  obtain ⟨hC₀, x₀, xLoc, hsum, hbd⟩ := hS.1, hS.2 x
  let p₀ := gProj R₀ A x; let p i := gProj (R i) A x
  let a₀ := Real.sqrt (dotProduct x₀ (galerkinSubmatrix R₀ A *ᵥ x₀))
  let a i := Real.sqrt (dotProduct (xLoc i) (galerkinSubmatrix (R i) A *ᵥ xLoc i))
  let b₀ := Real.sqrt (dotProduct p₀ (A *ᵥ p₀)); let b i := Real.sqrt (dotProduct (p i) (A *ᵥ p i))
  have hcs := @option_sq_cs ι _ a₀ b₀ (C₀ ^ 2 * dotProduct x (A *ᵥ x))
    (dotProduct x (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x))) (dotProduct x (A *ᵥ x)) a b
    (by simp_rw [a₀, a, Real.sq_sqrt (spd_nn (galerkinSubmatrix_posDef hA hR₀) _),
      Real.sq_sqrt (spd_nn (galerkinSubmatrix_posDef hA (hR _)) _)]; exact hbd)
    (by simp_rw [b₀, b, Real.sq_sqrt (spd_nn hA _)]; exact (matOp_energy_eq hA hR₀ hR x).symm)
    hxpos.le <| by
      rw [show dotProduct x (A *ᵥ x) = dotProduct (R₀ᵀ *ᵥ x₀) (A *ᵥ p₀) +
          ∑ i, dotProduct ((R i)ᵀ *ᵥ xLoc i) (A *ᵥ p i) from by
        conv_lhs => arg 1; rw [hsum]
        rw [add_dotProduct, sum_dotProduct, ← gProj_dp hA hR₀ x₀ x]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (gProj_dp hA (hR i) _ x).symm)]
      exact add_le_add (spd_le_sqrt hA _ p₀ (by rw [galerkinSubmatrix_def, ← dp_gal]) rfl)
        (Finset.sum_le_sum fun i _ ↦ spd_le_sqrt hA _ (p i)
          (by rw [galerkinSubmatrix_def, ← dp_gal]) rfl)
  exact inv_pow C₀ 2 ▸ (inv_mul_le_iff₀ (sq_pos_of_pos hC₀)).mpr
    (le_of_mul_le_mul_right (by nlinarith) hxpos)
/-- **Concrete Matrix Coloring Upper Energy Bound**: `x ⬝ᵥ A (P_ad x) ≤ (n_c + 1) (x ⬝ᵥ A x)`. -/
theorem twoLevelMatrixOperator_energyUpper_of_coloring {R₀ : Matrix m₀ n ℝ}
    {R : ∀ i : ι, Matrix (m i) n ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R₀ᵀ.mulVec) (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {n_c : ℕ} (hC : HasMatrixLocalColoring R A n_c) (x : n → ℝ) : dotProduct x
      (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x)) ≤ ((n_c : ℝ) + 1) * dotProduct x (A *ᵥ x) := by
  classical
  obtain ⟨color, hcolor⟩ := hC; let p i := gProj (R i) A x
  have hsum : ∑ i : ι, dotProduct (p i) (A *ᵥ p i) ≤ (n_c : ℝ) * dotProduct x (A *ᵥ x) := by
    rw [← Finset.sum_fiberwise Finset.univ color]
    refine (Finset.sum_le_sum fun c _ ↦ (?_ : _ ≤ dotProduct x (A *ᵥ x))).trans_eq (by simp)
    let S := Finset.univ.filter (color · = c); let s := ∑ i ∈ S, p i
    have hs : dotProduct s (A *ᵥ s) = ∑ i ∈ S, dotProduct (p i) (A *ᵥ p i) := by
      simp only [s, sum_dotProduct]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mulVec_sum, dotProduct_sum, Finset.sum_eq_single i (fun j hj hij ↦ by simp only [p,
        gProj, dp_gal, hcolor i j ((Finset.mem_filter.mp hi).2.trans
          (Finset.mem_filter.mp hj).2.symm) hij.symm, zero_mulVec, dotProduct_zero])
        (fun hi' ↦ absurd hi hi')]
    have hsq := spd_sq_le hA s x; rw [← hs.trans (sum_gProj_energy hA hR S x), mul_comm] at hsq
    exact hs ▸ le_of_sq_le_mul_self (spd_nn hA s) (spd_nn hA x) hsq
  rw [matOp_energy_eq hA hR₀ hR x]; linarith [gProj_le hA hR₀ x]
/-- **Concrete Matrix SCS Upper Energy Bound**: `x ⬝ᵥ A (P_ad x) ≤ (ρ(E) + 1) (x ⬝ᵥ A x)`. -/
theorem twoLevelMatrixOperator_energyUpper_of_scs {R₀ : Matrix m₀ n ℝ}
    {R : ∀ i : ι, Matrix (m i) n ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R₀ᵀ.mulVec) (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {E : Matrix ι ι ℝ} (hE : HasMatrixStrengthenedCauchySchwarz R A E) (x : n → ℝ) :
    dotProduct x (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x)) ≤
      (symmMatrixRayleighBound E + 1) * dotProduct x (A *ᵥ x) := by
  let p i := gProj (R i) A x; let s := ∑ i : ι, dotProduct (p i) (A *ᵥ p i)
  have hpSum : dotProduct (∑ i, p i) (A *ᵥ ∑ i, p i) ≤ symmMatrixRayleighBound E * s := by
    rw [sum_dotProduct]; simp_rw [mulVec_sum, dotProduct_sum]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
      simpa only [p, gProj, dp_gal, ← galerkinSubmatrix_def] using hE.2.2 i j _ _).trans <|
      (quadForm_le_symmMatrixRayleighBound E _).trans_eq <| congrArg _
        (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (spd_nn hA _))
  have h := spd_sq_le hA (∑ i, p i) x; rw [← sum_gProj_energy hA hR Finset.univ x] at h
  have hsum : s ≤ symmMatrixRayleighBound E * dotProduct x (A *ᵥ x) := le_of_sq_le_mul_self
    (Finset.sum_nonneg fun i _ ↦ spd_nn hA (p i))
    (mul_nonneg (symmMatrixRayleighBound_nonneg hE.2.1) (spd_nn hA x))
    (by nlinarith [mul_le_mul_of_nonneg_right hpSum (spd_nn hA x)])
  rw [matOp_energy_eq hA hR₀ hR x]; linarith [gProj_le hA hR₀ x]
/-- **Eigenvalue Containment for `twoLevelMatrixOperator`**: `C₀⁻² ≤ μ ≤ n_c + 1`. -/
theorem twoLevelMatrixOperator_eigenvalue_bounds_of_coloring {R₀ : Matrix m₀ n ℝ}
    {R : ∀ i : ι, Matrix (m i) n ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R₀ᵀ.mulVec) (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) {C₀ : ℝ}
    (hS : HasMatrixStableSplitting R₀ R A C₀) {n_c : ℕ} (hC : HasMatrixLocalColoring R A n_c)
    {μ : ℝ} {x : n → ℝ} (hx : x ≠ 0) (heig : twoLevelMatrixOperator R₀ R A *ᵥ x = μ • x) :
    C₀⁻¹ ^ 2 ≤ μ ∧ μ ≤ (n_c : ℝ) + 1 := by
  have hpos : 0 < dotProduct x (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
  have hlo := twoLevelMatrixOperator_energyLower hA hR₀ hR hS x
  have hhi := twoLevelMatrixOperator_energyUpper_of_coloring hA hR₀ hR hC x
  rw [heig, mulVec_smul, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hpos, le_of_mul_le_mul_right hhi hpos⟩
/-- Symmetrized matrix two-level additive Schwarz operator `S_ad = A^{1/2} M⁻¹ A^{1/2}`. -/
noncomputable def twoLevelMatrixSymm [DecidableEq n] (R₀ : Matrix m₀ n ℝ)
    (R : ∀ i : ι, Matrix (m i) n ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt A * twoLevelMatrixPrecondInv R₀ R A * CFC.sqrt A
/-- Characteristic polynomial equality `P_ad.charpoly = S_ad.charpoly` for SPD `A`. -/
theorem charpoly_twoLevelMatrixOperator_eq_symm [DecidableEq n] (R₀ : Matrix m₀ n ℝ)
    (R : ∀ i : ι, Matrix (m i) n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    (twoLevelMatrixOperator R₀ R A).charpoly = (twoLevelMatrixSymm R₀ R A).charpoly := by
  rw [twoLevelMatrixOperator_def, show twoLevelMatrixPrecondInv R₀ R A * A =
    (twoLevelMatrixPrecondInv R₀ R A * CFC.sqrt A) * CFC.sqrt A by
      rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg],
    charpoly_mul_comm, ← Matrix.mul_assoc]; rfl
/-- Positive definiteness and spectral condition bound `λ_i / λ_j ≤ C₀² (n_c + 1)` for `S_ad`. -/
theorem twoLevelMatrixSymm_spectralBounds_of_coloring [DecidableEq n] {R₀ : Matrix m₀ n ℝ}
    {R : ∀ i : ι, Matrix (m i) n ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R₀ᵀ.mulVec) (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) {C₀ : ℝ}
    (hS : HasMatrixStableSplitting R₀ R A C₀) {n_c : ℕ} (hC : HasMatrixLocalColoring R A n_c) :
    ∃ hPD : (twoLevelMatrixSymm R₀ R A).PosDef, (∀ i : n, C₀⁻¹ ^ 2 ≤ hPD.isHermitian.eigenvalues i
      ∧ hPD.isHermitian.eigenvalues i ≤ (n_c : ℝ) + 1) ∧ ∀ i j : n,
        hPD.isHermitian.eigenvalues i / hPD.isHermitian.eigenvalues j ≤
          C₀ ^ 2 * ((n_c : ℝ) + 1) := by
  let S := twoLevelMatrixSymm R₀ R A; let K := CFC.sqrt A
  have htr : Kᵀ = K := by
    simpa [K] using (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hS_sym : S.IsHermitian := isHermitian_iff_isSymm.mpr <| by
    simp only [S, K, twoLevelMatrixSymm, Matrix.IsSymm, transpose_mul, htr,
      (isSymm_twoLevelMatrixPrecondInv R₀ R hA.isHermitian.isSymm).eq, Matrix.mul_assoc]
  have hsq : K * K = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSA : K * S * K = A * twoLevelMatrixOperator R₀ R A := by
    simp only [S, twoLevelMatrixSymm, twoLevelMatrixOperator_def, Matrix.mul_assoc]
    rw [hsq, ← Matrix.mul_assoc K K, hsq]
  have hpull (y : n → ℝ) : let x := K⁻¹ *ᵥ y; dotProduct y (S *ᵥ y) = dotProduct x
      (A *ᵥ (twoLevelMatrixOperator R₀ R A *ᵥ x)) ∧ dotProduct y y = dotProduct x (A *ᵥ x) := by
    have hy : K *ᵥ (K⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)), one_mulVec]
    refine ⟨?_, ?_⟩ <;> conv_lhs => rw [← hy]
    · rw [dp_mulVec, htr, mulVec_mulVec, mulVec_mulVec, hSA, ← mulVec_mulVec]
    · rw [dp_mulVec, htr, mulVec_mulVec, hsq]
  have hPD : S.PosDef := PosDef.of_dotProduct_mulVec_pos hS_sym fun y hy ↦ by
    rw [star_trivial]; obtain ⟨h1, h2⟩ := hpull y
    have hlo := twoLevelMatrixOperator_energyLower hA hR₀ hR hS (K⁻¹ *ᵥ y)
    rw [← h1, ← h2] at hlo; exact lt_of_lt_of_le (mul_pos (by positivity [hS.1])
      (by simpa using (dotProduct_self_star_pos_iff (v := y)).mpr hy)) hlo
  have hbounds (i : n) : C₀⁻¹ ^ 2 ≤ hPD.isHermitian.eigenvalues i ∧
      hPD.isHermitian.eigenvalues i ≤ (n_c : ℝ) + 1 := by
    let E := hPD.isHermitian; let v : n → ℝ := (E.eigenvectorBasis i).ofLp
    have hvn : dotProduct v v = 1 := by
      have h0 := congrArg (· ^ 2) (E.eigenvectorBasis.orthonormal.1 i)
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [v] using h0
    obtain ⟨h1, h2⟩ := hpull v
    have hlo := twoLevelMatrixOperator_energyLower hA hR₀ hR hS (K⁻¹ *ᵥ v)
    have hhi := twoLevelMatrixOperator_energyUpper_of_coloring hA hR₀ hR hC (K⁻¹ *ᵥ v)
    rw [← h1, ← h2, show S *ᵥ v = E.eigenvalues i • v from E.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, hvn, mul_one, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩
  refine ⟨hPD, hbounds, fun i j ↦ (div_le_div₀ (by positivity [hS.1]) (hbounds i).2
    (by positivity [hS.1]) (hbounds j).1).trans_eq (by field_simp [hS.1.ne'])⟩
end MatrixTwoLevelTheorems
end MatrixAdditiveSchwarz
/-! ### 5. Dryja–Widlund `1 + H / δ` 1D Overlapping Two-Level Theorem -/
section DryjaWidlund1D
/-- Discrete 1D homogeneous Dirichlet energy `∑ k : Fin N, (u (k+1) - u k) ^ 2`. -/
def dirichlet1DEnergy {N : ℕ} (u : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, (u k.succ - u k.castSucc) ^ 2
/-- Definitional unfolding of `dirichlet1DEnergy`. -/
theorem dirichlet1DEnergy_def {N : ℕ} (u : Fin (N + 1) → ℝ) :
    dirichlet1DEnergy u = ∑ k : Fin N, (u k.succ - u k.castSucc) ^ 2 := by rfl
/-- Discrete 1D homogeneous Dirichlet inner product `∑ k : Fin N, Δu_k * Δv_k`. -/
def dirichlet1DInner {N : ℕ} (u v : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, (u k.succ - u k.castSucc) * (v k.succ - v k.castSucc)
/-- Definitional unfolding of `dirichlet1DInner`. -/
theorem dirichlet1DInner_def {N : ℕ} (u v : Fin (N + 1) → ℝ) : dirichlet1DInner u v =
    ∑ k : Fin N, (u k.succ - u k.castSucc) * (v k.succ - v k.castSucc) := by rfl
/-- 1D finite-element space of grid functions on `Fin (N + 1)` vanishing at both endpoints. -/
@[ext] structure Dirichlet1DSpace (N : ℕ) where
  /-- Nodal values on `Fin (N + 1)`. -/
  toFun : Fin (N + 1) → ℝ
  /-- Left homogeneous Dirichlet boundary condition `u 0 = 0`. -/
  bc0 : toFun 0 = 0
  /-- Right homogeneous Dirichlet boundary condition `u N = 0`. -/
  bcLast : toFun (Fin.last N) = 0
namespace Dirichlet1DSpace
instance (N : ℕ) : CoeFun (Dirichlet1DSpace N) fun _ ↦ Fin (N + 1) → ℝ := ⟨toFun⟩
@[simp] theorem coe_mk {N} (f : Fin (N + 1) → ℝ) (h0 : f 0 = 0) (hN : f (Fin.last N) = 0) :
    (⟨f, h0, hN⟩ : Dirichlet1DSpace N) = f := by rfl
noncomputable instance (N : ℕ) : AddCommGroup (Dirichlet1DSpace N) :=
  let T := Dirichlet1DSpace N; let _ : Zero T := ⟨⟨0, rfl, rfl⟩⟩
  let _ : Neg T := ⟨fun u ↦ ⟨-u.1, by simp [u.2], by simp [u.3]⟩⟩
  let _ : Add T := ⟨fun u v ↦ ⟨u.1 + v.1, by simp [u.2, v.2], by simp [u.3, v.3]⟩⟩
  let _ : Sub T := ⟨fun u v ↦ ⟨u.1 - v.1, by simp [u.2, v.2], by simp [u.3, v.3]⟩⟩
  let _ : SMul ℕ T := ⟨fun n u ↦ ⟨n • u.1, by simp [u.2], by simp [u.3]⟩⟩
  let _ : SMul ℤ T := ⟨fun n u ↦ ⟨n • u.1, by simp [u.2], by simp [u.3]⟩⟩
  Function.Injective.addCommGroup toFun (fun _ _ ↦ Dirichlet1DSpace.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance (N : ℕ) : Module ℝ (Dirichlet1DSpace N) :=
  let _ : SMul ℝ (Dirichlet1DSpace N) := ⟨fun c u ↦ ⟨c • u.1, by simp [u.2], by simp [u.3]⟩⟩
  Function.Injective.module ℝ { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Dirichlet1DSpace.ext) fun _ _ ↦ rfl
@[simp] theorem add_apply {N} (u v : Dirichlet1DSpace N) (j) : (u + v) j = u j + v j := by rfl
@[simp] theorem sub_apply {N} (u v : Dirichlet1DSpace N) (j) : (u - v) j = u j - v j := by rfl
@[simp] theorem smul_apply {N} (c : ℝ) (u : Dirichlet1DSpace N) (j) :
    (c • u) j = c * u j := by rfl
@[simp] theorem zero_apply {N} (j) : (0 : Dirichlet1DSpace N) j = 0 := by rfl
/-- Linear difference embedding `u ↦ (u (k+1) - u k)_{k < N}` into `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def diffEmbedding (N : ℕ) : Dirichlet1DSpace N →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun u := WithLp.toLp 2 (fun k : Fin N ↦ u k.succ - u k.castSucc)
  map_add' u v := by ext k; simp [add_apply]; ring
  map_smul' c u := by ext k; simp [smul_apply]; ring
/-- Injectivity of `diffEmbedding` via homogeneous Dirichlet condition `u 0 = 0`. -/
theorem diffEmbedding_injective (N : ℕ) : Function.Injective (diffEmbedding N) := fun u v h ↦
  Dirichlet1DSpace.ext <| funext fun j ↦ Nat.rec (motive := fun k ↦ ∀ hk : k < N + 1,
    u ⟨k, hk⟩ = v ⟨k, hk⟩) (fun _ ↦ u.bc0.trans v.bc0.symm) (fun k ih hi ↦ by
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp ⟨k, by omega⟩) h
      have := ih (Nat.lt_of_succ_lt hi)
      change u ⟨k + 1, hi⟩ - u ⟨k, _⟩ = v ⟨k + 1, hi⟩ - v ⟨k, _⟩ at hk; linarith) j.1 j.2
noncomputable instance (N : ℕ) : NormedAddCommGroup (Dirichlet1DSpace N) :=
  NormedAddCommGroup.induced _ _ (diffEmbedding N) (diffEmbedding_injective N)
noncomputable instance (N : ℕ) : NormedSpace ℝ (Dirichlet1DSpace N) :=
  NormedSpace.induced ℝ _ _ (diffEmbedding N)
noncomputable instance (N : ℕ) : Inner ℝ (Dirichlet1DSpace N) :=
  ⟨fun u v ↦ ⟪diffEmbedding N u, diffEmbedding N v⟫_ℝ⟩
noncomputable instance (N : ℕ) : InnerProductSpace ℝ (Dirichlet1DSpace N) where
  norm_sq_eq_re_inner x := (real_inner_self_eq_norm_sq (diffEmbedding N x)).symm
  conj_inner_symm x y := by
    change starRingEnd ℝ ⟪diffEmbedding N y, _⟫_ℝ = _; rw [conj_trivial, real_inner_comm]; rfl
  add_left x y z := by
    change ⟪diffEmbedding N (x + y), _⟫_ℝ = _; rw [map_add, inner_add_left]; rfl
  smul_left x y r := by
    change ⟪diffEmbedding N (r • x), _⟫_ℝ = _; rw [map_smul, real_inner_smul_left]; rfl
instance (N : ℕ) : FiniteDimensional ℝ (Dirichlet1DSpace N) :=
  FiniteDimensional.of_injective (diffEmbedding N) (diffEmbedding_injective N)
instance (N : ℕ) : CompleteSpace (Dirichlet1DSpace N) := FiniteDimensional.completeSpace ℝ _
/-- Inner-product identity `⟪u, v⟫_ℝ = dirichlet1DInner u v`. -/
theorem inner_eq_dirichlet1DInner {N : ℕ} (u v : Dirichlet1DSpace N) :
    ⟪u, v⟫_ℝ = dirichlet1DInner u v := by
  change ⟪diffEmbedding N u, _⟫_ℝ = _
  simp [diffEmbedding, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dirichlet1DInner,
    mul_comm]
/-- Norm-squared identity `‖u‖ ^ 2 = dirichlet1DEnergy u`. -/
theorem norm_sq_eq_dirichlet1DEnergy {N : ℕ} (u : Dirichlet1DSpace N) :
    ‖u‖ ^ 2 = dirichlet1DEnergy u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dirichlet1DInner, dirichlet1DInner_def,
    dirichlet1DEnergy_def]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
/-- Nontriviality of `Dirichlet1DSpace N` for `2 ≤ N`. -/
theorem dirichlet1DSpace_nontrivial {N : ℕ} (hN : 2 ≤ N) : Nontrivial (Dirichlet1DSpace N) :=
  ⟨⟨⟨fun j ↦ if j.1 = 1 then 1 else 0, by simp, by simp [Fin.val_last]; omega⟩, 0, fun h ↦ by
    have := congrArg (fun z : Dirichlet1DSpace N ↦ z ⟨1, by omega⟩) h; simp at this⟩⟩
end Dirichlet1DSpace
open Dirichlet1DSpace
private lemma elemIdx_lt {M H : ℕ} (m : Fin M) {s : ℕ} (hs : s ≤ H) : m.1 * H + s < M * H + 1 :=
  Nat.lt_succ_of_le ((Nat.add_le_add_left hs _).trans
    (Nat.succ_mul m.1 H ▸ Nat.mul_le_mul_right H m.2))
private def segDiff {M H : ℕ} (v : Fin (M * H + 1) → ℝ) (m : Fin M) (r : Fin H) : ℝ :=
  v ⟨m.1 * H + r.1 + 1, Nat.add_assoc _ r.1 1 ▸ elemIdx_lt m r.2⟩ -
    v ⟨m.1 * H + r.1, elemIdx_lt m r.2.le⟩
/-- Piecewise-linear coarse nodal interpolation `I_H u` on mesh width `H`. -/
noncomputable def coarseNodalInterp1D (M H : ℕ) (u : Dirichlet1DSpace (M * H)) :
    Dirichlet1DSpace (M * H) where
  toFun j := if hj : j.1 < M * H then
    let m := j.1 / H; let r := j.1 % H
    have hq : m < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (mul_comm M H))
    u ⟨m * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H hq.le)⟩ + (r : ℝ) / (H : ℝ) *
      (u ⟨(m + 1) * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H hq)⟩ -
        u ⟨m * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H hq.le)⟩) else 0
  bc0 := by by_cases h : 0 < M * H <;> simp [h, u.bc0]
  bcLast := by simp
/-- Nodal exactness `(I_H u)(m * H) = u(m * H)` at every coarse grid vertex `m ≤ M`. -/
theorem coarseNodalInterp1D_node {M H : ℕ} (hH : 0 < H) (u : Dirichlet1DSpace (M * H))
    {m : ℕ} (hm : m ≤ M) (hidx : m * H < M * H + 1) :
    coarseNodalInterp1D M H u ⟨m * H, hidx⟩ = u ⟨m * H, hidx⟩ := by
  simp only [coarseNodalInterp1D, coe_mk]; rcases hm.lt_or_eq with hlt | hmEq
  · simp [Nat.mul_lt_mul_of_pos_right hlt hH, Nat.mul_div_left m hH, Nat.mul_mod_left m H]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hmEq]; exact lt_irrefl _),
      show (⟨m * H, hidx⟩ : Fin _) = Fin.last (M * H) from Fin.ext (by simp [hmEq]), u.bcLast]
/-- Elementwise affine formula for `I_H u` on coarse element `m` (`s ≤ H`). -/
theorem coarseNodalInterp1D_elem {M H : ℕ} (hH : 0 < H) (u : Dirichlet1DSpace (M * H))
    (m : Fin M) {s : ℕ} (hs : s ≤ H) (hidx : m.1 * H + s < M * H + 1) :
    coarseNodalInterp1D M H u ⟨m.1 * H + s, hidx⟩ =
      u ⟨m.1 * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H m.2.le)⟩ + (s : ℝ) / (H : ℝ) *
        (u ⟨(m.1 + 1) * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H m.2)⟩ -
          u ⟨m.1 * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H m.2.le)⟩) := by
  rcases hs.lt_or_eq with hlt | hsEq
  · simp only [coarseNodalInterp1D, coe_mk, (Nat.add_lt_add_left hlt _).trans_le
      (Nat.succ_mul m.1 H ▸ Nat.mul_le_mul_right H m.2), ↓reduceDIte]
    simp [mul_comm m.1 H, Nat.mul_add_div hH, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  · have h1 : m.1 * H + s = (m.1 + 1) * H := by rw [hsEq, ← Nat.succ_mul]
    rw [show (⟨m.1 * H + s, hidx⟩ : Fin _) = ⟨(m.1 + 1) * H, h1 ▸ hidx⟩ from Fin.ext h1,
      coarseNodalInterp1D_node hH u m.2 (h1 ▸ hidx)]; simp [hsEq, hH.ne']
/-- Coarse nodal interpolation as a linear map on `Dirichlet1DSpace (M * H)`. -/
noncomputable def coarseInterpLM (M H : ℕ) :
    Dirichlet1DSpace (M * H) →ₗ[ℝ] Dirichlet1DSpace (M * H) where
  toFun := coarseNodalInterp1D M H
  map_add' u v := by ext j; simp only [coarseNodalInterp1D, coe_mk, add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext j; simp only [coarseNodalInterp1D, coe_mk, smul_apply, RingHom.id_apply]
    split_ifs <;> ring
/-- Coarse finite-element subspace `V₀ = range (I_H)` in `Dirichlet1DSpace (M * H)`. -/
noncomputable def coarseMeshSubspace (M H : ℕ) : Submodule ℝ (Dirichlet1DSpace (M * H)) :=
  LinearMap.range (coarseInterpLM M H)
private lemma dirichlet1DInner_eq_sum_sum {M H : ℕ} (u v : Dirichlet1DSpace (M * H)) :
    dirichlet1DInner u v = ∑ m : Fin M, ∑ r : Fin H, segDiff u m r * segDiff v m r := by
  rw [dirichlet1DInner_def, ← Fintype.sum_equiv finProdFinEquiv _ (fun k ↦
    (u k.succ - u k.castSucc) * (v k.succ - v k.castSucc)) (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (finProdFinEquiv (m, r)).succ = ⟨m.1 * H + r.1 + 1,
    Nat.add_assoc _ r.1 1 ▸ elemIdx_lt m r.2⟩ := Fin.ext (by dsimp [finProdFinEquiv]; ring)
  have h2 : (finProdFinEquiv (m, r)).castSucc = ⟨m.1 * H + r.1, elemIdx_lt m r.2.le⟩ :=
    Fin.ext (by dsimp [finProdFinEquiv]; ring)
  rw [h1, h2]; rfl
private lemma sum_segDiff_range {M H : ℕ} (v : Fin (M * H + 1) → ℝ) (m : Fin M) {s : ℕ}
    (hs : s ≤ H) : ∑ r ∈ Finset.range s, (if hr : r < H then segDiff v m ⟨r, hr⟩ else 0) =
      v ⟨m.1 * H + s, elemIdx_lt m hs⟩ - v ⟨m.1 * H, elemIdx_lt m (Nat.zero_le H)⟩ := by
  let f t : ℝ := if ht : t ≤ H then v ⟨m.1 * H + t, elemIdx_lt m ht⟩ else 0
  rw [Finset.sum_congr rfl fun r hr ↦ (by
    have h : r < H := (Finset.mem_range.mp hr).trans_le hs
    simp only [f, h, h.le, Nat.succ_le_of_lt h, ↓reduceDIte, segDiff, Nat.add_assoc] :
    _ = f (r + 1) - f r), Finset.sum_range_sub]; simp [f, hs]
/-- Exact `H¹`-orthogonality `⟪I_H u, u - I_H u⟫_ℝ = 0`. -/
theorem coarseNodalInterp1D_inner_orthog {M H : ℕ} (hH : 0 < H) (u : Dirichlet1DSpace (M * H)) :
    ⟪coarseNodalInterp1D M H u, u - coarseNodalInterp1D M H u⟫_ℝ = 0 := by
  set w := u - coarseNodalInterp1D M H u
  rw [inner_eq_dirichlet1DInner, dirichlet1DInner_eq_sum_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  let c := (u ⟨(m.1 + 1) * H, Nat.lt_succ_of_le (Nat.mul_le_mul_right H m.2)⟩ -
    u ⟨m.1 * H, elemIdx_lt m (Nat.zero_le H)⟩) / (H : ℝ)
  rw [show ∑ r : Fin H, segDiff (coarseNodalInterp1D M H u) m r * segDiff w m r =
      c * ∑ r ∈ Finset.range H, (if hr : r < H then segDiff w m ⟨r, hr⟩ else 0) from by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [segDiff, r.2, ↓reduceDIte, Nat.add_assoc]; rw [coarseNodalInterp1D_elem hH u m
      (Nat.succ_le_of_lt r.2), coarseNodalInterp1D_elem hH u m r.2.le]; congr 1; dsimp only [c]
    push_cast; field_simp [hH.ne']; ring, sum_segDiff_range w m le_rfl]
  have hH' : (⟨m.1 * H + H, elemIdx_lt m le_rfl⟩ : Fin _) = ⟨(m.1 + 1) * H,
    Nat.lt_succ_of_le (Nat.mul_le_mul_right H m.2)⟩ := Fin.ext (Nat.succ_mul m.1 H).symm
  simp [w, hH', coarseNodalInterp1D_node hH u m.2, coarseNodalInterp1D_node hH u m.2.le]
/-- Exact Pythagoras energy splitting for `I_H u` and `u - I_H u`. -/
theorem coarseNodalInterp1D_energy_orthog {M H : ℕ} (hH : 0 < H) (u : Dirichlet1DSpace (M * H)) :
    dirichlet1DEnergy (coarseNodalInterp1D M H u) +
      dirichlet1DEnergy (u - coarseNodalInterp1D M H u) = dirichlet1DEnergy u := by
  simp_rw [← norm_sq_eq_dirichlet1DEnergy]
  have h := norm_add_sq_real (coarseNodalInterp1D M H u) (u - coarseNodalInterp1D M H u)
  rw [add_sub_cancel, coarseNodalInterp1D_inner_orthog hH u] at h; linarith
/-- Coarse-element energy contribution on element `m : Fin M`. -/
def elemEnergy {M H : ℕ} (m : Fin M) (v : Fin (M * H + 1) → ℝ) : ℝ :=
  ∑ r : Fin H, segDiff v m r ^ 2
private lemma sum_elemEnergy {M H : ℕ} (v : Dirichlet1DSpace (M * H)) :
    ∑ m : Fin M, elemEnergy m v = dirichlet1DEnergy v := by
  have h := dirichlet1DInner_eq_sum_sum v v
  rw [← inner_eq_dirichlet1DInner, real_inner_self_eq_norm_sq, norm_sq_eq_dirichlet1DEnergy] at h
  simpa only [elemEnergy, ← sq] using h.symm
/-- **Discrete Elementwise Poincaré / `L^∞` Estimate** for `u - I_H u`. -/
theorem sub_coarseNodalInterp1D_sq_le {M H : ℕ} (hH : 0 < H) (u : Dirichlet1DSpace (M * H))
    (m : Fin M) {s : ℕ} (hs : s ≤ H) (hidx : m.1 * H + s < M * H + 1) :
    (u ⟨m.1 * H + s, hidx⟩ - coarseNodalInterp1D M H u ⟨m.1 * H + s, hidx⟩) ^ 2 ≤
      (H : ℝ) * elemEnergy m (u - coarseNodalInterp1D M H u) := by
  set w := u - coarseNodalInterp1D M H u
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range s) (fun _ ↦ (1 : ℝ))
    (fun r ↦ if hr : r < H then segDiff w m ⟨r, hr⟩ else 0)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  rw [show u ⟨m.1 * H + s, hidx⟩ - coarseNodalInterp1D M H u ⟨m.1 * H + s, hidx⟩ =
      ∑ r ∈ Finset.range s, (if hr : r < H then segDiff w m ⟨r, hr⟩ else 0) from by
    rw [sum_segDiff_range w m hs]; simp [w, sub_apply, coarseNodalInterp1D_node hH u m.2.le]]
  refine hcs.trans ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hs) fun _ _ _ ↦ sq_nonneg _).trans_eq (by
      rw [elemEnergy, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]))
    (by positivity)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
/-- Cutoff ramp stepping linearly from `1` on `[0, a * H]` to `0` on `[a * H + δ, ∞)`. -/
noncomputable def dwStep (a H δ j : ℕ) : ℝ :=
  if j ≤ a * H then 1 else if j < a * H + δ then ((a * H + δ : ℝ) - j) / (δ : ℝ) else 0
/-- Definitional unfolding of `dwStep`. -/
theorem dwStep_def (a H δ j : ℕ) : dwStep a H δ j = if j ≤ a * H then 1
    else if j < a * H + δ then ((a * H + δ : ℝ) - j) / (δ : ℝ) else 0 := by rfl
private lemma dwStep_mem_Icc (a H δ j : ℕ) : 0 ≤ dwStep a H δ j ∧ dwStep a H δ j ≤ 1 := by
  rw [dwStep_def]; split_ifs with h1 h2; · exact ⟨zero_le_one, le_rfl⟩
  · have hδ : (0 : ℝ) < δ := Nat.cast_pos.mpr (by omega)
    exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast h2.le)) hδ.le, (div_le_one hδ).mpr
      (sub_le_iff_le_add.mpr (by exact_mod_cast (by omega : a * H + δ ≤ δ + j)))⟩
  · exact ⟨le_rfl, zero_le_one⟩
private lemma dwStep_diff_sq {a H δ : ℕ} (hδ : 0 < δ) (k : ℕ) :
    (dwStep a H δ (k + 1) - dwStep a H δ k) ^ 2 =
      if a * H ≤ k ∧ k < a * H + δ then (1 / (δ : ℝ)) ^ 2 else 0 := by
  have hδr : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ.ne'
  have hval j (h1 : a * H ≤ j) (h2 : j ≤ a * H + δ) : dwStep a H δ j =
      ((a * H + δ : ℝ) - j) / (δ : ℝ) := by
    rw [dwStep_def]; split_ifs
    · rw [show j = a * H by omega]; push_cast; field_simp [hδr]; ring
    · rfl
    · rw [show j = a * H + δ by omega]; push_cast; simp
  split_ifs with hk
  · rw [hval (k + 1) (by omega) hk.2, hval k hk.1 hk.2.le,
      show (((a * H + δ : ℝ) - ↑(k + 1)) / ↑δ - ((a * H + δ : ℝ) - ↑k) / ↑δ) =
        -(1 / (δ : ℝ)) by push_cast; field_simp [hδr]; ring, neg_sq]
  · rcases le_or_gt (a * H + δ) k with _ | _ <;> simp only [dwStep_def] <;> split_ifs <;>
      first | omega | norm_num
/-- Overlapping 1D partition of unity `θ_m` on `M` subdomains with width `H` and overlap `δ`. -/
noncomputable def dryjaWidlundPartition1D (M H δ : ℕ) (m : Fin M) (j : ℕ) : ℝ :=
  (if m.1 + 1 = M then 1 else dwStep (m.1 + 1) H δ j) - (if m.1 = 0 then 0 else dwStep m.1 H δ j)
/-- Definitional unfolding of `dryjaWidlundPartition1D`. -/
theorem dryjaWidlundPartition1D_def (M H δ : ℕ) (m : Fin M) (j : ℕ) :
    dryjaWidlundPartition1D M H δ m j = (if m.1 + 1 = M then 1 else dwStep (m.1 + 1) H δ j) -
      (if m.1 = 0 then 0 else dwStep m.1 H δ j) := by rfl
/-- Partition-of-unity sum `∑ m, θ_m(j) = 1`. -/
theorem dryjaWidlundPartition1D_sum {M H δ : ℕ} (hM : 0 < M) (j : ℕ) :
    ∑ m : Fin M, dryjaWidlundPartition1D M H δ m j = 1 := by
  let F (a : ℕ) : ℝ := if a = 0 then 0 else if a = M then 1 else dwStep a H δ j
  rw [show ∑ m : Fin M, dryjaWidlundPartition1D M H δ m j = ∑ m ∈ Finset.range M,
      (F (m + 1) - F m) from by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [dryjaWidlundPartition1D_def, F, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, m.2.ne], Finset.sum_range_sub]; simp [F, hM.ne']
private lemma dwPart_zero_left {M H δ : ℕ} {m : Fin M} {j : ℕ} (hm : 0 < m.1)
    (hj : j ≤ m.1 * H) : dryjaWidlundPartition1D M H δ m j = 0 := by
  rw [dryjaWidlundPartition1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']
  have hj1 : j ≤ (m.1 + 1) * H := hj.trans (Nat.mul_le_mul_right H (Nat.le_succ m.1))
  split_ifs <;> simp [dwStep_def, hj, hj1]
private lemma dwPart_zero_right {M H δ : ℕ} {m : Fin M} {j : ℕ} (hm : m.1 + 1 < M)
    (hδH : δ ≤ H) (hgt : (m.1 + 1) * H < j) (hj : (m.1 + 1) * H + δ ≤ j) :
    dryjaWidlundPartition1D M H δ m j = 0 := by
  rw [dryjaWidlundPartition1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne]
  have := Nat.add_one_mul m.1 H; split_ifs <;> simp [dwStep_def,
    show ¬ (j ≤ (m.1 + 1) * H) by omega, show ¬ (j < (m.1 + 1) * H + δ) by omega,
    show ¬ (j ≤ m.1 * H) by omega, show ¬ (j < m.1 * H + δ) by omega]
private lemma dirichlet_sum_apply {α : Type*} {N : ℕ} (S : Finset α)
    (f : α → Dirichlet1DSpace N) (j : Fin (N + 1)) : (∑ i ∈ S, f i) j = ∑ i ∈ S, f i j := by
  classical
  induction S using Finset.induction <;> simp [*]
/-- Multiplication linear map `u ↦ θ_m • u` on `Dirichlet1DSpace (M * H)`. -/
noncomputable def dwMulLM (M H δ : ℕ) (m : Fin M) :
    Dirichlet1DSpace (M * H) →ₗ[ℝ] Dirichlet1DSpace (M * H) where
  toFun u := ⟨fun j ↦ dryjaWidlundPartition1D M H δ m j.1 * u j, by simp [u.bc0],
    by simp [u.bcLast]⟩
  map_add' u v := by ext j; simp [add_apply, mul_add]
  map_smul' c u := by ext j; simp [smul_apply]; ring
/-- Dryja–Widlund overlapping two-level decomposition `V₀ = range(I_H)`, `V_m = range(θ_m·-)`. -/
noncomputable def dryjaWidlundTwoLevel (M H δ : ℕ) (hM : 0 < M) :
    TwoLevelDecomposition (Fin M) (Dirichlet1DSpace (M * H)) where
  coarse := coarseMeshSubspace M H
  localSubspace m := LinearMap.range (dwMulLM M H δ m)
  isClosed_coarse := Submodule.isClosed_of_finiteDimensional _
  isClosed_local _ := Submodule.isClosed_of_finiteDimensional _
  sup_iSup_eq_top := eq_top_iff.mpr fun u _ ↦ by
    let w := u - coarseInterpLM M H u
    have hsum : u = coarseInterpLM M H u + ∑ m : Fin M, dwMulLM M H δ m w := by
      ext j; rw [add_apply, dirichlet_sum_apply]; simp only [dwMulLM, LinearMap.coe_mk,
        AddHom.coe_mk, coe_mk, ← Finset.sum_mul, dryjaWidlundPartition1D_sum hM j.1, one_mul, w,
        sub_apply]; ring
    exact Submodule.mem_sup.mpr ⟨_, LinearMap.mem_range_self _ u, _, Submodule.sum_mem _ fun m _ ↦
      Submodule.mem_iSup_of_mem m (LinearMap.mem_range_self _ w), hsum.symm⟩
/-- 2-coloring of the 1D overlapping Dryja–Widlund subdomains (`δ ≤ H`). -/
theorem dryjaWidlundTwoLevel_coloring {M H δ : ℕ} (hM : 0 < M) (hδH : δ ≤ H) :
    (dryjaWidlundTwoLevel M H δ hM).HasLocalColoring 2 := by
  refine ⟨fun m ↦ ⟨m.1 % 2, Nat.mod_lt _ (by decide)⟩, fun m₁ m₂ hc hne ↦ ?_⟩
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
  rw [inner_eq_dirichlet1DInner, dirichlet1DInner_def]
  wlog hlt : m₁.1 < m₂.1 generalizing m₁ m₂ u₁ u₂
  · rw [Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]; exact this m₂ m₁ hc.symm hne.symm u₂ u₁
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  have hm2 : m₁.1 + 2 ≤ m₂.1 := by have := congrArg Fin.val hc; simp at this; omega
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [dwMulLM, LinearMap.coe_mk, AddHom.coe_mk, coe_mk, Fin.val_succ, Fin.val_castSucc]
  by_cases hk : k.1 + 1 ≤ m₂.1 * H
  · rw [dwPart_zero_left (by omega) hk, dwPart_zero_left (by omega) (by omega : k.1 ≤ m₂.1 * H)]
    ring
  · have hH : 0 < H := Nat.pos_of_ne_zero fun h0 ↦ by have := k.2; simp [h0] at this
    have hmul : (m₁.1 + 2) * H = (m₁.1 + 1) * H + H := Nat.add_one_mul (m₁.1 + 1) H
    have hmle : (m₁.1 + 2) * H ≤ m₂.1 * H := Nat.mul_le_mul_right H hm2
    rw [dwPart_zero_right (by omega) hδH (by omega) (by omega),
      dwPart_zero_right (by omega) hδH (by omega) (by omega)]; ring
private lemma sum_dwStep_sq_le {M H δ : ℕ} (hH : 0 < H) (hδ : 0 < δ) (hδH : δ ≤ H)
    (u : Dirichlet1DSpace (M * H)) (m : Fin M) :
    ∑ k : Fin (M * H), (dwStep m.1 H δ (k.1 + 1) - dwStep m.1 H δ k.1) ^ 2 *
      (u - coarseNodalInterp1D M H u) k.castSucc ^ 2 ≤
        (H : ℝ) / (δ : ℝ) * elemEnergy m (u - coarseNodalInterp1D M H u) := by
  let S := Finset.univ.filter fun k : Fin (M * H) ↦ m.1 * H ≤ k.1 ∧ k.1 < m.1 * H + δ
  have hcard : S.card ≤ δ := by
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    refine (Finset.card_le_card (t := Finset.Ico (m.1 * H) (m.1 * H + δ)) fun x hx ↦ ?_).trans_eq
      (by simp)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2
  simp_rw [dwStep_diff_sq hδ, ite_mul, zero_mul, ← Finset.sum_filter]
  have hle k (hk : k ∈ S) : (1 / (δ : ℝ)) ^ 2 * (u - coarseNodalInterp1D M H u) k.castSucc ^ 2 ≤
      (1 / (δ : ℝ)) ^ 2 * ((H : ℝ) * elemEnergy m (u - coarseNodalInterp1D M H u)) := by
    have hmk := (Finset.mem_filter.mp hk).2
    have hs := sub_coarseNodalInterp1D_sq_le hH u m (by omega : k.1 - m.1 * H ≤ H)
      (elemIdx_lt m (by omega))
    rw [show (⟨m.1 * H + (k.1 - m.1 * H), elemIdx_lt m (by omega)⟩ : Fin (M * H + 1)) =
      k.castSucc from Fin.ext (Nat.add_sub_cancel' hmk.1)] at hs
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  refine (Finset.sum_le_sum hle).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) <| mul_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq
    (by field_simp [show (δ : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hδ.ne']; rfl)
/-- **Dryja–Widlund Stable Splitting Bound**: `C₀² = 4 (1 + H / δ)`. -/
theorem dryjaWidlund_hasStableSplitting {M H δ : ℕ} (hM : 0 < M) (hH : 0 < H) (hδ : 0 < δ)
    (hδH : δ ≤ H) : (dryjaWidlundTwoLevel M H δ hM).HasStableSplitting
      (Real.sqrt (4 * (1 + (H : ℝ) / (δ : ℝ)))) := by
  let r := (H : ℝ) / (δ : ℝ); have hC0pos : 0 < 4 * (1 + r) := by positivity
  refine ⟨Real.sqrt_pos.mpr hC0pos, fun u ↦ ?_⟩
  set u₀ := coarseNodalInterp1D M H u; set w := u - u₀
  let θ := dryjaWidlundPartition1D M H δ; let Δ a k := dwStep a H δ (k + 1) - dwStep a H δ k
  let A (m : Fin M) (k : ℕ) := if m.1 + 1 = M then 0 else Δ (m.1 + 1) k
  let B (m : Fin M) (k : ℕ) := if m.1 = 0 then 0 else Δ m.1 k
  refine ⟨u₀, fun m ↦ dwMulLM M H δ m w, LinearMap.mem_range_self _ u,
    fun m ↦ LinearMap.mem_range_self _ w, ?_, ?_⟩
  · ext j; rw [add_apply, dirichlet_sum_apply]; simp only [dwMulLM, LinearMap.coe_mk,
      AddHom.coe_mk, coe_mk, ← Finset.sum_mul, dryjaWidlundPartition1D_sum hM j.1, one_mul, w,
      sub_apply]; ring
  have hstep (m : Fin M) (k : Fin (M * H)) :
      (θ m (k.1 + 1) - θ m k.1) ^ 2 = A m k.1 ^ 2 + B m k.1 ^ 2 := by
    have h0' : A m k.1 * B m k.1 = 0 := by
      have := Nat.add_one_mul m.1 H; dsimp only [A, B]
      split_ifs <;> first | exact mul_zero _ | exact zero_mul _ | exact sq_eq_zero_iff.mp (by
        rw [mul_pow, dwStep_diff_sq hδ, dwStep_diff_sq hδ]; split_ifs <;> first | omega | ring)
    have hd : θ m (k.1 + 1) - θ m k.1 = A m k.1 - B m k.1 := by
      simp only [θ, Δ, A, B, dryjaWidlundPartition1D_def]; split_ifs <;> ring
    rw [hd, sub_sq, mul_assoc, h0']; ring
  have hpt m (k : Fin (M * H)) : ((dwMulLM M H δ m w) k.succ - (dwMulLM M H δ m w) k.castSucc) ^
      2 ≤ 2 * θ m (k.1 + 1) ^ 2 * (w k.succ - w k.castSucc) ^ 2 + (2 * A m k.1 ^ 2 *
        w k.castSucc ^ 2 + 2 * B m k.1 ^ 2 * w k.castSucc ^ 2) := by
    simp only [dwMulLM, LinearMap.coe_mk, AddHom.coe_mk, coe_mk, Fin.val_succ, Fin.val_castSucc]
    nlinarith [congrArg (· * w k.castSucc ^ 2) (hstep m k), sq_nonneg
      (θ m (k.1 + 1) * (w k.succ - w k.castSucc) - (θ m (k.1 + 1) - θ m k.1) * w k.castSucc)]
  have hsum1 : ∑ m : Fin M, ∑ k : Fin (M * H), 2 * θ m (k.1 + 1) ^ 2 *
      (w k.succ - w k.castSucc) ^ 2 ≤ 2 * ∑ k : Fin (M * H), (w k.succ - w k.castSucc) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hIcc m : 0 ≤ θ m (k.1 + 1) ∧ θ m (k.1 + 1) ≤ 1 := by
      have h1 := dwStep_mem_Icc (m.1 + 1) H δ (k.1 + 1)
      have h0 := dwStep_mem_Icc m.1 H δ (k.1 + 1)
      have hle : dwStep m.1 H δ (k.1 + 1) ≤ dwStep (m.1 + 1) H δ (k.1 + 1) := by
        by_cases hj : k.1 + 1 ≤ (m.1 + 1) * H
        · rw [show dwStep (m.1 + 1) H δ (k.1 + 1) = 1 by simp [dwStep_def, hj]]; exact h0.2
        · have := Nat.add_one_mul m.1 H; rw [show dwStep m.1 H δ (k.1 + 1) = 0 by
            simp [dwStep_def, show ¬ (k.1 + 1 ≤ m.1 * H) by omega,
              show ¬ (k.1 + 1 < m.1 * H + δ) by omega]]; exact h1.1
      simp only [θ, dryjaWidlundPartition1D_def]; split_ifs <;> constructor <;> linarith
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) <|
      (Finset.sum_le_sum fun m _ ↦ by have := hIcc m; nlinarith).trans_eq
        (dryjaWidlundPartition1D_sum hM (k.1 + 1))) zero_le_two
  have hsumB : ∑ m : Fin M, ∑ k : Fin (M * H), B m k.1 ^ 2 * w k.castSucc ^ 2 ≤
      r * dirichlet1DEnergy w := by
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, sum_elemEnergy])
    by_cases hm : m.1 = 0
    · dsimp only [B]
      simp only [hm, ↓reduceIte, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · simpa [B, hm, Δ, w, r] using sum_dwStep_sq_le hH hδ hδH u m
  have hsumA : ∑ m : Fin M, ∑ k : Fin (M * H), A m k.1 ^ 2 * w k.castSucc ^ 2 ≤
      r * dirichlet1DEnergy w := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [Fin.sum_univ_castSucc, (by simp [A] : ∑ k : Fin ((M' + 1) * H),
      A (Fin.last M') k.1 ^ 2 * w k.castSucc ^ 2 = 0), add_zero]
    have hptA (m : Fin M') : ∑ k : Fin ((M' + 1) * H), A m.castSucc k.1 ^ 2 * w k.castSucc ^ 2 ≤
        r * elemEnergy m.succ w := by
      simpa [A, Fin.val_castSucc, Fin.val_succ, m.2.ne, Δ, w, u₀, r] using
        sum_dwStep_sq_le hH hδ hδH u m.succ
    refine (Finset.sum_le_sum fun m _ ↦ hptA m).trans ?_
    rw [← sum_elemEnergy w, Finset.mul_sum, Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _))
  have htot := Finset.sum_le_sum (s := Finset.univ) fun m _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hpt m k
  have horth := coarseNodalInterp1D_energy_orthog hH u
  simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at htot hsum1
  simp only [norm_sq_eq_dirichlet1DEnergy, dirichlet1DEnergy_def] at *
  have hw0 : 0 ≤ ∑ k : Fin (M * H), (w k.succ - w k.castSucc) ^ 2 := by positivity
  rw [Real.sq_sqrt hC0pos.le]; nlinarith [show (0 : ℝ) ≤ ∑ k : Fin (M * H),
    (u₀ k.succ - u₀ k.castSucc) ^ 2 by positivity, show (0 : ℝ) ≤ r by positivity]
/-- **Mesh-Independent Two-Level Dryja–Widlund Condition Bound**: `κ(P_ad) ≤ 12 (1 + H / δ)`. -/
theorem dryjaWidlund_conditionNumber_bound {M H δ : ℕ} (hM : 0 < M) (hH : 0 < H) (hδ : 0 < δ)
    (hδH : δ ≤ H) (hN : 2 ≤ M * H) : symmConditionNumber
      (dryjaWidlundTwoLevel M H δ hM).additiveSchwarzOp ≤ 12 * (1 + (H : ℝ) / (δ : ℝ)) := by
  have := dirichlet1DSpace_nontrivial hN
  have hcond := twoLevelSchwarz_conditionNumber_of_coloring (dryjaWidlundTwoLevel M H δ hM)
    (dryjaWidlund_hasStableSplitting hM hH hδ hδH) (dryjaWidlundTwoLevel_coloring hM hδH)
  have hpos : 0 ≤ 1 + (H : ℝ) / (δ : ℝ) := by positivity
  rwa [Real.sq_sqrt (by linarith), show 4 * (1 + (H : ℝ) / (δ : ℝ)) * ((2 : ℕ) + 1 : ℝ) =
    12 * (1 + (H : ℝ) / (δ : ℝ)) by norm_num; ring] at hcond

end DryjaWidlund1D

/-! ### 6. Concrete Positive and Negative Non-Vacuity Witnesses -/
private lemma span_singleton_scs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} {c : ℝ} (hxy : |⟪x, y⟫_ℝ| ≤ c * ‖x‖ * ‖y‖) : ∀ u ∈ Submodule.span ℝ {x},
    ∀ v ∈ Submodule.span ℝ {y}, |⟪u, v⟫_ℝ| ≤ c * ‖u‖ * ‖v‖ := by
  rintro _ hu _ hv; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv; simpa only [real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm] using
    mul_le_mul_of_nonneg_left hxy (mul_nonneg (abs_nonneg a) (abs_nonneg b))
private noncomputable def e20 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def e21 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private lemma e20_norm : ‖e20‖ = 1 := by simp [e20, PiLp.norm_eq_of_L2]
private lemma e21_norm : ‖e21‖ = 1 := by simp [e21, PiLp.norm_eq_of_L2]
/-- Concrete positive two-level decomposition witness on `EuclideanSpace ℝ (Fin 2)` with
nontrivial coarse space, stable splitting, 2-coloring, SCS, and `1 ≤ κ ≤ 3`. -/
private theorem exists_twoLevelDecomposition_positive_witness :
    ∃ D : TwoLevelDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2)), D.coarse ≠ ⊥ ∧
      D.HasStableSplitting 1 ∧ D.HasLocalColoring 2 ∧ D.HasStrengthenedCauchySchwarz 1 ∧
      1 ≤ symmConditionNumber D.additiveSchwarzOp ∧
      symmConditionNumber D.additiveSchwarzOp ≤ 3 := by
  let D : TwoLevelDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2)) := ⟨Submodule.span ℝ {e20},
    fun i ↦ Submodule.span ℝ {if i = 0 then e20 else e21},
    Submodule.isClosed_of_finiteDimensional _, fun _ ↦ Submodule.isClosed_of_finiteDimensional _,
    eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr ⟨u 0 • e20, Submodule.smul_mem _ _
      (Submodule.subset_span rfl), u 1 • e21, Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _
        (Submodule.subset_span rfl)), by ext k; fin_cases k <;> simp [e20, e21]⟩⟩
  have hS : D.HasStableSplitting 1 := ⟨zero_lt_one, fun u ↦ ⟨u 0 • e20, fun i ↦
    if i = 0 then 0 else u 1 • e21, Submodule.smul_mem _ _ (Submodule.subset_span rfl), fun i ↦ by
      fin_cases i <;> simp [D, Submodule.smul_mem], by ext k; fin_cases k <;> simp [e20, e21], by
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, norm_zero, one_pow,
        one_mul, norm_smul, Real.norm_eq_abs, e20_norm, e21_norm, mul_one, sq_abs]
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]⟩⟩
  have hC : D.HasLocalColoring 2 := ⟨id, fun i j h hij ↦ absurd h hij⟩
  have hneBot : D.coarse ≠ ⊥ := fun h ↦ by
    have he : e20 = 0 := (Submodule.mem_bot ℝ).mp <|
      h ▸ (Submodule.subset_span rfl : e20 ∈ Submodule.span ℝ {e20})
    simpa [e20] using congrArg (· 0) he
  have hSCS : D.HasStrengthenedCauchySchwarz 1 := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp [D]
    · exact span_singleton_scs (by simp [e20_norm])
    · exact span_singleton_scs (by simp [e20, e21, PiLp.inner_apply])
    · exact span_singleton_scs (by simp [e20, e21, PiLp.inner_apply])
    · exact span_singleton_scs (by simp [e21_norm])
  exact ⟨D, hneBot, hS, hC, hSCS, one_le_symmConditionNumber (lt_of_lt_of_le (by positivity)
    (lionsLemma_stableSubspaceDecomp_minEigenLower D hS)),
    (twoLevelSchwarz_conditionNumber_of_coloring D hS hC).trans (by norm_num)⟩
/-- Concrete negative witnesses for the spanning hypothesis, 1-coloring, SCS matrix entry,
and sub-optimal stable splitting constant on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_twoLevel_negative_witnesses :
    (∃ (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (Vloc : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))), V₀ ⊔ (⨆ i, Vloc i) ≠ ⊤) ∧
    (∃ D : TwoLevelDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2)),
      D.HasStrengthenedCauchySchwarz !![1, 3 / 5; 3 / 5, 1] ∧ ¬ D.HasLocalColoring 1 ∧
        ¬ D.HasStrengthenedCauchySchwarz !![1, 1 / 2; 1 / 2, 1] ∧
          ¬ D.HasStableSplitting (1 / 2)) := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ) / 5, 4 / 5]
  refine ⟨⟨Submodule.span ℝ {e20}, fun _ ↦ Submodule.span ℝ {e20}, fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by simpa [iSup_const] using
      (h ▸ trivial : e21 ∈ Submodule.span ℝ {e20} ⊔ ⨆ _ : Fin 2, Submodule.span ℝ {e20}))
    simpa [e20, e21] using congrArg (· 1) hc⟩, ?_⟩
  let D : TwoLevelDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2)) := ⟨⊥, fun i ↦ Submodule.span ℝ
    {if i = 0 then e20 else v₁}, Submodule.isClosed_of_finiteDimensional _, fun _ ↦
    Submodule.isClosed_of_finiteDimensional _, eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr ⟨0,
      Submodule.zero_mem _, (u 0 - 3 / 4 * u 1) • e20 + (5 / 4 * u 1) • v₁, Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl))),
      by ext k; fin_cases k <;> simp [e20, v₁] <;> ring⟩⟩
  have hv1n : ‖v₁‖ = 1 :=
    have hsq : ‖v₁‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [v₁]; norm_num
    by nlinarith [norm_nonneg v₁]
  have hiv : ⟪e20, v₁⟫_ℝ = 3 / 5 := by simp [e20, v₁, PiLp.inner_apply]
  have hSCS : D.HasStrengthenedCauchySchwarz !![1, 3 / 5; 3 / 5, 1] := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp [D]
    · exact span_singleton_scs (by simp [e20_norm])
    · exact span_singleton_scs (by
        simp [hiv, e20_norm, hv1n, show |(3 : ℝ) / 5| = 3 / 5 by norm_num])
    · exact span_singleton_scs (by
        rw [real_inner_comm, hiv]
        simp [e20_norm, hv1n, show |(3 : ℝ) / 5| = 3 / 5 by norm_num])
    · exact span_singleton_scs (by simp [hv1n])
  have hnotC : ¬ D.HasLocalColoring 1 := fun ⟨_, hc⟩ ↦ by
    have horth := Submodule.isOrtho_iff_inner_eq.mp (hc 0 1 (Subsingleton.elim _ _) (by decide))
      e20 (Submodule.subset_span rfl) v₁ (Submodule.subset_span rfl)
    linarith [hiv, horth]
  have hnotSCS : ¬ D.HasStrengthenedCauchySchwarz !![1, 1 / 2; 1 / 2, 1] := fun hE ↦ by
    have h := hE.2.2 0 1 e20 (Submodule.subset_span rfl) v₁ (Submodule.subset_span rfl)
    simp [hiv, e20_norm, hv1n] at h; norm_num at h
  have hnotS : ¬ D.HasStableSplitting (1 / 2) := fun ⟨_, hsp⟩ ↦ by
    obtain ⟨u₀, uLoc, hu0, _, hsum, hbd⟩ := hsp e21
    have h0 : u₀ = 0 := by simpa [D] using hu0
    have htri : ‖e21‖ ≤ ‖uLoc 0‖ + ‖uLoc 1‖ :=
      (congrArg norm (by simpa [h0] using hsum)).trans_le (norm_add_le _ _)
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Fin.sum_univ_two, e21_norm, one_pow, mul_one] at hbd htri
    nlinarith [sq_nonneg (‖uLoc 0‖ - ‖uLoc 1‖)]
  exact ⟨D, hSCS, hnotC, hnotSCS, hnotS⟩
/-- Concrete 1D Dryja–Widlund instance (`M = 2, H = 2, δ = 1`): `C₀ = √12` and `κ ≤ 36`. -/
private theorem exists_dryjaWidlund_concrete_witness : Nontrivial (Dirichlet1DSpace (2 * 2)) ∧
    (dryjaWidlundTwoLevel 2 2 1 (by decide)).HasLocalColoring 2 ∧
    (dryjaWidlundTwoLevel 2 2 1 (by decide)).HasStableSplitting (Real.sqrt 12) ∧
    symmConditionNumber (dryjaWidlundTwoLevel 2 2 1 (by decide)).additiveSchwarzOp ≤ 36 :=
  ⟨Dirichlet1DSpace.dirichlet1DSpace_nontrivial (by decide),
    dryjaWidlundTwoLevel_coloring (by decide) (by decide),
    by have h := dryjaWidlund_hasStableSplitting (M := 2) (H := 2) (δ := 1) (by decide)
         (by decide) (by decide) (by decide); norm_num at h; exact h,
    by have h := dryjaWidlund_conditionNumber_bound (M := 2) (H := 2) (δ := 1) (by decide)
         (by decide) (by decide) (by decide) (by decide); norm_num at h; exact h⟩
end PaperLib.NumericalAnalysis.DomainDecomposition
