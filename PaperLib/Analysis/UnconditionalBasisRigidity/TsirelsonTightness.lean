module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonMinSupp

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Perturbation.Ambient
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Tightness with Constants of `T^{(2)}` and Normalized Block Subspace Extraction

This module establishes standard Lean axioms block subspace extraction, tightness transfer, and the
tightness with constants of the 2-convexified Tsirelson space `TsirelsonConvexified 𝕜 2`:

1. **Normalized block subspace extraction and tightness transfer**:
   - `UnconditionalSchauderBasis.exists_normalized_block_equiv_submodule`: every closed
     infinite-dimensional subspace `M` of a Banach space with an unconditional Schauder basis `b`
     contains a closed subspace `N ≤ M` topologically isomorphic to the closed span of a normalized
     block sequence `y` supported on successive intervals `[pMin r, qMax r]`.
   - `UnconditionalSchauderBasis.isTightWithConstantsIn_of_embedsInto`: upward transfer of
     tightness with constants along `EmbedsInto`.
2. **Tightness with constants of `TsirelsonConvexified 𝕜 2`** (`1 ≤ 2`):
   - `TsirelsonConvexified.isTightWithConstants_two`, `TsirelsonConvexified.isTight_two`,
   - `TsirelsonConvexified.not_isMinimal_submodule_two`, `TsirelsonConvexified.not_isMinimal_two`,
   - `TsirelsonConvexified.not_isTightBySupport_two` (sharpness: canonical basis of `T^{(2)}` is
     tight with constants yet **not** tight by support).

## Main declarations

- `UnconditionalSchauderBasis.not_moduleFinite_span_of_disjoint_proj`,
  `UnconditionalSchauderBasis.exists_normalized_block_equiv_submodule`,
  `UnconditionalSchauderBasis.basisSpan_range_equiv_of_areEquivalentSeq`,
  `UnconditionalSchauderBasis.isTightWithConstantsIn_of_embedsInto`
- `TsirelsonConvexified.isTightWithConstants_two`, `TsirelsonConvexified.isTight_two`,
  `TsirelsonConvexified.not_isMinimal_submodule_two`, `TsirelsonConvexified.not_isMinimal_two`,
  `TsirelsonConvexified.not_isTightBySupport_two`
-/

@[expose] public section

noncomputable section

open Finset Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp

namespace UnconditionalSchauderBasis

section BlockExtraction

private lemma exists_unit_mem_ker_fin {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {M : Submodule 𝕜 E} (hM_inf : ¬ Module.Finite 𝕜 M) {n : ℕ}
    (f : E →ₗ[𝕜] (Fin n → 𝕜)) :
    ∃ x ∈ M, ‖x‖ = 1 ∧ f x = 0 := by
  let fM : M →ₗ[𝕜] (Fin n → 𝕜) := f.comp M.subtype
  have hker_ne : LinearMap.ker fM ≠ ⊥ := fun hker ↦
    hM_inf (Module.Finite.of_injective fM (LinearMap.ker_eq_bot.1 hker))
  obtain ⟨⟨x, hxM⟩, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx0' : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0'
  refine ⟨((‖x‖ : ℝ) : 𝕜)⁻¹ • x, M.smul_mem _ hxM, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ hnx]
  · rw [map_smul, show f x = 0 from LinearMap.mem_ker.1 hx_mem, smul_zero]

private lemma gliding_norm_block_step {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) {M : Submodule 𝕜 X}
    (hM_inf : ¬ Module.Finite 𝕜 M) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (x y : X), n < m ∧ x ∈ M ∧ ‖y‖ = 1 ∧
      y = b.proj (Finset.Ico n m) y ∧ ‖x - y‖ < ε := by
  let f : X →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun y i ↦ b.coord i.1 y
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  obtain ⟨x₀, hx₀M, hx₀norm, hfx₀⟩ := exists_unit_mem_ker_fin hM_inf f
  have hx₀_lt : ∀ i < n, b.coord i x₀ = 0 := fun i hi ↦ congrFun hfx₀ ⟨i, hi⟩
  have htend : Tendsto (fun m : ℕ ↦ b.proj (Finset.range m) x₀) atTop (𝓝 x₀) := by
    simpa [GeneralSchauderBasis.proj_apply] using (b.expansion x₀).tendsto_sum_nat
  obtain ⟨m₀, hm₀⟩ :=
    Metric.tendsto_atTop.1 htend (min (ε / 2) (1 / 2)) (lt_min (half_pos hε) (by norm_num))
  let m : ℕ := max (n + 1) m₀
  let z : X := b.proj (Finset.Ico n m) x₀
  have hz_eq : z = b.proj (Finset.range m) x₀ := by
    simp only [z, GeneralSchauderBasis.proj_apply]
    have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
    have hzero : ∑ i ∈ Finset.range n, b.coord i x₀ • b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx₀_lt i (Finset.mem_range.1 hi), zero_smul]
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
  have hdist : ‖x₀ - z‖ < min (ε / 2) (1 / 2) := by
    rw [hz_eq, norm_sub_rev, ← dist_eq_norm]
    exact hm₀ m (le_max_right _ _)
  have hz_ge : 1 / 2 ≤ ‖z‖ := by
    linarith [norm_le_norm_sub_add x₀ z, hdist.le.trans (min_le_right _ _)]
  have hz_pos : 0 < ‖z‖ := by linarith
  let c : 𝕜 := ((‖z‖ : ℝ) : 𝕜)⁻¹
  let x : X := c • x₀
  let y : X := c • z
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
  have hproj_idem : b.proj (Finset.Ico n m) z = z := by
    change b.proj (Finset.Ico n m) (b.proj (Finset.Ico n m) x₀) = b.proj (Finset.Ico n m) x₀
    simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [b.ortho]
    · intro r _ hri; simp [b.ortho, hri]
    · intro hnot; exact (hnot hi).elim
  have hxy : ‖x - y‖ < ε := by
    have hsub : x - y = c • (x₀ - z) := (smul_sub c x₀ z).symm
    rw [hsub, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos]
    have hxz : ‖x₀ - z‖ < ε / 2 := hdist.trans_le (min_le_left _ _)
    calc ‖z‖⁻¹ * ‖x₀ - z‖ ≤ 2 * ‖x₀ - z‖ :=
          mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hz_pos).2 (by linarith))
            (norm_nonneg _)
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hxz (by norm_num)
      _ = ε := by ring
  exact ⟨m, x, y, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
    M.smul_mem c hx₀M, hy_norm, by simp only [y, map_smul, hproj_idem], hxy⟩

private lemma ico_eq_icc_of_lt {a b : ℕ} (h : a < b) :
    Finset.Ico a b = Finset.Icc a (b - 1) := by
  ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma exists_geom_eighth_equiv {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1)) {x y : ℕ → X}
    (hy_norm : ∀ k, ‖y k‖ = 1) (hy_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (y k) = y k)
    (hxy : ∀ k, ‖x k - y k‖ < (1 / 2 : ℝ) ^ (k + 3) / (b.nnNormProjBound + 1)) :
    Nonempty ((Submodule.span 𝕜 (Set.range y)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (Set.range x)).topologicalClosure) := by
  obtain ⟨by_, hby_coe, hby_coord⟩ :=
    b.exists_block hm hy_proj zero_lt_one fun k ↦ (hy_norm k).ge
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let jZ : Z →ₗᵢ[𝕜] X := Z.subtypeₗᵢ
  have hterm_le (k : ℕ) : ‖by_.coord k‖ * ‖x k - jZ (by_ k)‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    rw [show jZ (by_ k) = y k from hby_coe k]
    have hKpos : (0 : ℝ) < (b.nnNormProjBound : ℝ) + 1 := by positivity
    have hcoord : ‖by_.coord k‖ ≤ (b.nnNormProjBound : ℝ) := by
      simpa only [inv_one, one_mul] using hby_coord k
    calc ‖by_.coord k‖ * ‖x k - y k‖
        ≤ ((b.nnNormProjBound : ℝ) + 1) *
            ((1 / 2 : ℝ) ^ (k + 3) / ((b.nnNormProjBound : ℝ) + 1)) :=
          mul_le_mul (hcoord.trans (by linarith)) (hxy k).le (norm_nonneg _) hKpos.le
      _ = (1 / 2 : ℝ) ^ (k + 3) := mul_div_cancel₀ _ hKpos.ne'
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 / 2 : ℝ) ^ 3) using 1
    · ext k; ring
    · norm_num
  have hs : Summable (fun k ↦ ‖by_.coord k‖ * ‖x k - jZ (by_ k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom.summable
  have hθ : (∑' k, ‖by_.coord k‖ * ‖x k - jZ (by_ k)‖) < 1 :=
    lt_of_le_of_lt (hs.tsum_le_tsum hterm_le hgeom.summable) (by rw [hgeom.tsum_eq]; norm_num)
  exact ⟨by_.ambientSmallPerturbationEquiv jZ x hs hθ⟩

/-- A closed span of nonzero vectors supported on pairwise disjoint finite coordinate projections of
an unconditional Schauder basis `b` is infinite-dimensional. -/
theorem not_moduleFinite_span_of_disjoint_proj {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {s : ℕ → Finset ℕ} {v : ℕ → X} (hdisj : Pairwise fun r k ↦ Disjoint (s r) (s k))
    (hproj : ∀ k, b.proj (s k) (v k) = v k) (hv : ∀ k, v k ≠ 0) :
    ¬ Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  intro _
  let w : ℕ → (Submodule.span 𝕜 (Set.range v)).topologicalClosure := fun k ↦
    ⟨v k, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self k))⟩
  have hli : LinearIndependent 𝕜 w := by
    rw [linearIndependent_iff']
    intro A c hc k hk
    have hc' : ∑ r ∈ A, c r • v r = 0 := by simpa [w] using congrArg Subtype.val hc
    have hpk := congrArg (b.proj (s k)) hc'
    rw [map_sum, map_zero, Finset.sum_eq_single k] at hpk
    · rw [map_smul, hproj k] at hpk
      exact (smul_eq_zero.1 hpk).resolve_right (hv k)
    · intro r _ hrk
      have hpr0 : b.proj (s k) (v r) = 0 := by
        rw [GeneralSchauderBasis.proj_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [← hproj r, GeneralSchauderBasis.proj_apply, map_sum,
          Finset.sum_eq_zero fun m hm ↦ ?_, zero_smul]
        have hne : m ≠ i := fun h ↦ Finset.disjoint_left.1 (hdisj hrk) hm (h ▸ hi)
        simp [b.ortho, hne.symm]
      rw [map_smul, hpr0, smul_zero]
    · intro hnot; exact (hnot hk).elim
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- Every closed infinite-dimensional subspace `M` of a Banach space `X` over `ℝ` or `ℂ` with an
unconditional Schauder basis `b` contains a closed infinite-dimensional subspace `N ≤ M`
topologically isomorphic to the closed span of a normalized block sequence `y` supported on
successive intervals `[pMin r, qMax r]`. -/
theorem exists_normalized_block_equiv_submodule {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {M : Submodule 𝕜 X}
    (hM_closed : IsClosed (M : Set X)) (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ (pMin qMax : ℕ → ℕ) (y : ℕ → X) (N : Submodule 𝕜 X),
      (∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1)) ∧
      (∀ r, ‖y r‖ = 1) ∧
      (∀ r, b.proj (Finset.Icc (pMin r) (qMax r)) (y r) = y r) ∧
      (∀ r i, i ∉ Finset.Icc (pMin r) (qMax r) → b.coord i (y r) = 0) ∧
      N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
      Nonempty ((Submodule.span 𝕜 (Set.range y)).topologicalClosure ≃L[𝕜] N) := by
  classical
  have hKpos : (0 : ℝ) < (b.nnNormProjBound : ℝ) + 1 := by positivity
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3) / ((b.nnNormProjBound : ℝ) + 1)
  let step : ∀ k n : ℕ, { t : ℕ × X × X //
      n < t.1 ∧ t.2.1 ∈ M ∧ ‖t.2.2‖ = 1 ∧
      t.2.2 = b.proj (Finset.Ico n t.1) t.2.2 ∧ ‖t.2.1 - t.2.2‖ < ε k } := fun k n ↦ by
    have hex := gliding_norm_block_step b hM_inf n (div_pos (by positivity) hKpos : 0 < ε k)
    exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose),
      hex.choose_spec.choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun k p ↦ (step k p).1.1
  let x : ℕ → X := fun k ↦ (step k (m k)).1.2.1
  let y : ℕ → X := fun k ↦ (step k (m k)).1.2.2
  have hm_lt : ∀ k, m k < m (k + 1) := fun k ↦ (step k (m k)).2.1
  have hy_norm : ∀ k, ‖y k‖ = 1 := fun k ↦ (step k (m k)).2.2.2.1
  have hy_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (y k) = y k :=
    fun k ↦ ((step k (m k)).2.2.2.2.1).symm
  obtain ⟨eYN⟩ := exists_geom_eighth_equiv b hm_lt hy_norm hy_proj
    fun k ↦ (step k (m k)).2.2.2.2.2
  let pMin : ℕ → ℕ := m
  let qMax : ℕ → ℕ := fun k ↦ m (k + 1) - 1
  have hpq : ∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1) := fun r ↦ by
    have hlt := hm_lt r; dsimp only [pMin, qMax]; omega
  have hy_icc : ∀ r, b.proj (Finset.Icc (pMin r) (qMax r)) (y r) = y r := fun r ↦ by
    rw [← ico_eq_icc_of_lt (hm_lt r)]; exact hy_proj r
  have hy_supp : ∀ r i, i ∉ Finset.Icc (pMin r) (qMax r) → b.coord i (y r) = 0 := fun r i hi ↦ by
    rw [← hy_icc r, GeneralSchauderBasis.proj_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [map_smul, b.ortho, hne.symm]
  have hdisj : Pairwise fun r k ↦ Disjoint (Finset.Icc (pMin r) (qMax r))
      (Finset.Icc (pMin k) (qMax k)) := fun r k hrk ↦ by
    dsimp only
    rw [Finset.disjoint_left]; intro i hir hik; rw [Finset.mem_Icc] at hir hik
    have hmono : StrictMono pMin := strictMono_nat_of_lt_succ hm_lt
    rcases lt_or_gt_of_ne hrk with hlt | hgt
    · have := (hpq r).2.trans_le (hmono.monotone (Nat.succ_le_of_lt hlt)); omega
    · have := (hpq k).2.trans_le (hmono.monotone (Nat.succ_le_of_lt hgt)); omega
  have hy_inf : ¬ Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range y)).topologicalClosure :=
    not_moduleFinite_span_of_disjoint_proj b hdisj hy_icc fun k h0 ↦ by
      linarith [hy_norm k, norm_eq_zero.2 h0]
  let N : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hN_le : N ≤ M := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (step k (m k)).2.2.1)) hM_closed
  have hN_inf : ¬ Module.Finite 𝕜 N := fun _ ↦ hy_inf (Module.Finite.equiv eYN.symm.toLinearEquiv)
  exact ⟨pMin, qMax, y, N, hpq, hy_norm, hy_icc, hy_supp, hN_le,
    Submodule.isClosed_topologicalClosure _, hN_inf, ⟨eYN⟩⟩

/-- If `y : ℕ → X` is equivalent to the subsequence `r ↦ b (φ r)` of an unconditional basis `b`,
then `b.basisSpan (Set.range φ)` is topologically isomorphic to the closed span of `y`. -/
theorem basisSpan_range_equiv_of_areEquivalentSeq {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {φ : ℕ → ℕ} {y : ℕ → Y}
    (heq : NormedSpace.AreEquivalentSeq 𝕜 y (fun r ↦ b (φ r))) :
    Nonempty (b.basisSpan (Set.range φ) ≃L[𝕜]
      (Submodule.span 𝕜 (Set.range y)).topologicalClosure) := by
  have hset : b '' Set.range φ = Set.range fun r ↦ b (φ r) := (Set.range_comp b φ).symm
  have hsub : b.basisSpan (Set.range φ) =
      (Submodule.span 𝕜 (Set.range fun r ↦ b (φ r))).topologicalClosure := by
    rw [b.basisSpan_def, hset]
  exact ⟨(LinearIsometryEquiv.ofEq _ _ hsub).toContinuousLinearEquiv.trans
    heq.symm.continuousLinearEquiv⟩

/-- Upward transfer of `IsTightWithConstantsIn` along an isomorphic embedding `Y ⊑ Z`. -/
theorem isTightWithConstantsIn_of_embedsInto {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hY : b.IsTightWithConstantsIn Y) (hYZ : NormedSpace.EmbedsInto 𝕜 Y Z) :
    b.IsTightWithConstantsIn Z := by
  rw [NormedSpace.embedsInto_def] at hYZ
  obtain ⟨W, ⟨e⟩⟩ := hYZ
  have hW := hY.of_continuousLinearEquiv e
  rw [UnconditionalSchauderBasis.isTightWithConstantsIn_def] at hW ⊢
  obtain ⟨I, hI, hno⟩ := hW
  refine ⟨I, hI, fun j hemb ↦ ?_⟩
  rw [NormedSpace.embedsWithConstant_def] at hemb
  obtain ⟨T, a, c, ha, hc, hac, hupper, hlower⟩ := hemb
  have hnot := hno j
  rw [NormedSpace.embedsWithConstant_def] at hnot
  refine hnot ⟨T.comp W.subtypeL, a, c, ha, hc, hac, fun w ↦ ?_, fun w ↦ ?_⟩
  · simpa using hupper (w : Z)
  · simpa using hlower (w : Z)

end BlockExtraction

end UnconditionalSchauderBasis

namespace TsirelsonConvexified

section TightnessTwo

open scoped Tsirelson

private lemma finset_sum_smul_basisVec_apply {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    (s : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ s, a i • basisVec 𝕜 p i) n = Tsirelson.restrict s a n := by
  classical
  simp only [finset_sum_apply, smul_apply, basisVec_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Tsirelson.restrict_apply]
  exact Finset.sum_ite_eq s n a

private lemma strictMono_tail_l1_iso_false {p : ℕ → ℕ} (hp : StrictMono p) (L : ℕ) (C : ℝ)
    (hC : 1 ≤ C)
    (hdom : ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ s, i ∈ Set.range p ∧ L ≤ i) →
      ∑ i ∈ s, ‖a i‖ ≤ C * ‖∑ i ∈ s, a i • basisVec ℝ 1 i‖) :
    False := by
  classical
  let S : Submodule ℝ (TsirelsonSpace ℝ) :=
    { carrier := {x | ∀ n, (∀ k, n ≠ p (k + L)) → x n = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy n hn ↦ by simp [hx n hn, hy n hn]
      smul_mem' := fun _ _ hx n hn ↦ by simp [hx n hn] }
  have hS_closed : IsClosed (S : Set (TsirelsonSpace ℝ)) := by
    rw [show (S : Set (TsirelsonSpace ℝ)) =
        ⋂ (n : ℕ) (_ : ∀ k, n ≠ p (k + L)), (coordCLM ℝ 1 n) ⁻¹' {0} by
      ext x; simp [S]]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (coordCLM ℝ 1 _).continuous
  let fwdFun (a : ℕ → ℝ) (n : ℕ) : ℝ :=
    ∑ k ∈ Finset.range (n + 1), if p (k + L) = n then a k else 0
  have hfwd_at (a : ℕ → ℝ) (k : ℕ) : fwdFun a (p (k + L)) = a k := by
    have hk_lt : k < p (k + L) + 1 := Nat.lt_succ_of_le ((Nat.le_add_right k L).trans (hp.id_le _))
    dsimp only [fwdFun]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [show p (k' + L) ≠ p (k + L) from fun h ↦ hk' (by have := hp.injective h; omega)]
    · intro h; exact absurd (Finset.mem_range.2 hk_lt) h
  have hfwd_off (a : ℕ → ℝ) {n : ℕ} (hn : ∀ k, n ≠ p (k + L)) : fwdFun a n = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [(hn k).symm]
  have hfwd_enorm (a : ℓ^1(ℕ, ℝ)) : Tsirelson.convexENorm 1 (fwdFun a) ≤ ENNReal.ofReal ‖a‖ := by
    have hle := Tsirelson.convexENorm_le_lp (p := 1) (fwdFun a)
    simp only [div_one, ENNReal.rpow_one] at hle
    have hsum : Summable (fun k ↦ ‖a k‖) := by
      simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hnorm_a : ‖a‖ = ∑' k, ‖a k‖ := by
      simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) a
    have htsum : ∑' n, ‖fwdFun a n‖ₑ ≤ ∑' k, ‖a k‖ₑ := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ le_iSup_of_le N ?_
      have hterm (n : ℕ) (hn : n ∈ Finset.range N) :
          ‖fwdFun a n‖ₑ ≤ ∑ k ∈ Finset.range N, if p (k + L) = n then ‖a k‖ₑ else 0 := by
        by_cases hex : ∃ k, n = p (k + L)
        · obtain ⟨k, rfl⟩ := hex
          have hkN : k ∈ Finset.range N := Finset.mem_range.2
            (lt_of_le_of_lt ((Nat.le_add_right k L).trans (hp.id_le _)) (Finset.mem_range.1 hn))
          rw [hfwd_at, Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'
            simp [show p (k' + L) ≠ p (k + L) from fun h ↦ hk' (by have := hp.injective h; omega)]
          · intro h; exact absurd hkN h
        · push Not at hex; rw [hfwd_off a hex, eNorm_zero]; exact zero_le
      calc ∑ n ∈ Finset.range N, ‖fwdFun a n‖ₑ
          ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
              if p (k + L) = n then ‖a k‖ₑ else 0 := Finset.sum_le_sum hterm
        _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
              if p (k + L) = n then ‖a k‖ₑ else 0 := Finset.sum_comm
        _ ≤ ∑ k ∈ Finset.range N, ‖a k‖ₑ := Finset.sum_le_sum fun k _ ↦ by
              by_cases hk : p (k + L) ∈ Finset.range N
              · rw [Finset.sum_eq_single (p (k + L))]
                · simp
                · intro n _ hn; simp [Ne.symm hn]
                · intro h; exact absurd hk h
              · rw [Finset.sum_eq_zero fun n hn ↦ by
                    simp [show p (k + L) ≠ n from fun h ↦ hk (h ▸ hn)]]
                exact zero_le
    exact (hle.trans htsum).trans_eq (by
      rw [tsum_congr fun k ↦ (ofReal_norm (a k)).symm, hnorm_a,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum])
  let fwd : ℓ^1(ℕ, ℝ) →L[ℝ] S := LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨⟨fwdFun a, lt_of_le_of_lt (hfwd_enorm a) ENNReal.ofReal_lt_top⟩,
        fun _ hn ↦ hfwd_off a hn⟩
      map_add' := fun a b ↦ by
        ext n; change fwdFun ⇑(a + b) n = fwdFun ⇑a n + fwdFun ⇑b n
        dsimp only [fwdFun]; simp only [lp.coeFn_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      map_smul' := fun c a ↦ by ext n; simp [fwdFun, Finset.mul_sum, mul_ite] }
    1 (fun a ↦ by
      rw [one_mul]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfwd_enorm a)).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg a)))
  have hmem_l1 (x : S) : Memℓp (fun k ↦ x.1 (p (k + L))) 1 ∧ ∑' k, ‖x.1 (p (k + L))‖ ≤ C * ‖x‖ := by
    have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, ‖x.1 (p (k + L))‖ ≤ C * ‖x‖ := by
      let emb : ℕ ↪ ℕ := ⟨fun k ↦ p (k + L), fun _ _ h ↦ by have := hp.injective h; omega⟩
      have hs : ∀ i ∈ (Finset.range N).map emb, i ∈ Set.range p ∧ L ≤ i := fun i hi ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hi
        exact ⟨⟨k + L, rfl⟩, (Nat.le_add_left L k).trans (hp.id_le _)⟩
      rw [show ∑ k ∈ Finset.range N, ‖x.1 (p (k + L))‖ =
          ∑ i ∈ (Finset.range N).map emb, ‖x.1 i‖ from
        (Finset.sum_map (Finset.range N) emb fun i ↦ ‖x.1 i‖).symm]
      refine (hdom _ x.1 hs).trans (mul_le_mul_of_nonneg_left
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ by
          rw [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]; split_ifs <;> simp)
        (by linarith))
    have hsum := summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpartial
    exact ⟨(memℓp_gen_iff (by norm_num)).2 (by simpa using hsum),
      Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hpartial⟩
  let bwd : S →L[ℝ] ℓ^1(ℕ, ℝ) := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x.1 (p (k + L)), (hmem_l1 x).1⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    C (fun x ↦ by
      have hnorm : ‖(⟨fun k ↦ x.1 (p (k + L)), (hmem_l1 x).1⟩ : ℓ^1(ℕ, ℝ))‖ =
          ∑' k, ‖x.1 (p (k + L))‖ := by
        simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
          (⟨fun k ↦ x.1 (p (k + L)), (hmem_l1 x).1⟩ : ℓ^1(ℕ, ℝ))
      exact hnorm.le.trans (hmem_l1 x).2)
  let e : ℓ^1(ℕ, ℝ) ≃L[ℝ] S := ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun a ↦ by ext k; exact hfwd_at a k)
    (fun x ↦ by
      ext n
      by_cases hex : ∃ k, n = p (k + L)
      · obtain ⟨k, rfl⟩ := hex; exact hfwd_at _ k
      · push Not at hex; exact (hfwd_off _ hex).trans (x.2 n hex).symm)
  exact lp.not_surjective_inclusionInDoubleDual_one (𝕜 := ℝ) (ι := ℕ)
    ((ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).2
      (S.surjective_inclusionInDoubleDual hS_closed (surjective_inclusionInDoubleDual ℝ 1)))

private lemma exists_tail_finset_l1_ratio_gt_subseq {p : ℕ → ℕ} (hp : StrictMono p)
    (L : ℕ) (M : ℝ) :
    ∃ (s : Finset ℕ) (z : ℕ → ℝ),
      (∀ i ∈ s, i ∈ Set.range p ∧ L ≤ i) ∧ (∀ i ∈ s, 0 ≤ z i) ∧
      (∑ i ∈ s, z i) = 1 ∧ M * ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖ < 1 := by
  let C : ℝ := max M 1
  have hraw : ∃ (s : Finset ℕ) (z : ℕ → ℝ),
      (∀ i ∈ s, i ∈ Set.range p ∧ L ≤ i) ∧ (∀ i ∈ s, 0 ≤ z i) ∧
      C * ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖ < ∑ i ∈ s, z i := by
    by_contra hnot; push Not at hnot
    refine strictMono_tail_l1_iso_false hp L C (le_max_right M 1) fun s a hs ↦ ?_
    have hnorm_eq : ‖∑ i ∈ s, ‖a i‖ • basisVec ℝ 1 i‖ = ‖∑ i ∈ s, a i • basisVec ℝ 1 i‖ :=
      le_antisymm
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ by
          simp only [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]; split_ifs <;> simp)
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ by
          simp only [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]; split_ifs <;> simp)
    exact hnorm_eq ▸ hnot s (fun i ↦ ‖a i‖) hs (fun _ _ ↦ norm_nonneg _)
  obtain ⟨s, z, hs, hz, hgt⟩ := hraw
  have hSpos : 0 < ∑ i ∈ s, z i :=
    lt_of_le_of_lt (mul_nonneg (le_trans zero_le_one (le_max_right M 1)) (norm_nonneg _)) hgt
  refine ⟨s, fun i ↦ (∑ j ∈ s, z j)⁻¹ * z i, hs,
    fun i hi ↦ mul_nonneg (inv_nonneg.2 hSpos.le) (hz i hi), ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hSpos.ne']
  · have hsum_smul : ∑ i ∈ s, ((∑ j ∈ s, z j)⁻¹ * z i) • basisVec ℝ 1 i =
        (∑ j ∈ s, z j)⁻¹ • ∑ i ∈ s, z i • basisVec ℝ 1 i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    rw [hsum_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hSpos.le)]
    have hlt1 : C * ((∑ j ∈ s, z j)⁻¹ * ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖) < 1 := by
      calc C * ((∑ j ∈ s, z j)⁻¹ * ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖)
          = (∑ j ∈ s, z j)⁻¹ * (C * ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖) := by ring
        _ < (∑ j ∈ s, z j)⁻¹ * (∑ j ∈ s, z j) := mul_lt_mul_of_pos_left hgt (inv_pos.2 hSpos)
        _ = 1 := inv_mul_cancel₀ hSpos.ne'
    exact (mul_le_mul_of_nonneg_right (le_max_left M 1)
      (mul_nonneg (inv_nonneg.2 hSpos.le) (norm_nonneg _))).trans_lt hlt1

private lemma proj_range_norm_sq_le {𝕜 : Type*} [RCLike 𝕜]
    {x : TsirelsonConvexified 𝕜 2} {a : ℕ} (hx : ∀ n, a ≤ n → x n = 0) :
    ‖x‖ ^ 2 ≤ ∑ n ∈ Finset.range a, ‖x n‖ ^ 2 := by
  have hle := Tsirelson.convexENorm_le_lp (p := 2) ⇑x
  have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
  rw [show (1 / (2 : ℝ)) = 2⁻¹ by norm_num, ENNReal.rpow_inv_rpow (by norm_num),
    ← enorm_eq_convexENorm] at hpow
  have htsum : ∑' n, ‖x n‖ₑ ^ (2 : ℝ) = ∑ n ∈ Finset.range a, ‖x n‖ₑ ^ (2 : ℝ) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have han : a ≤ n := by simpa [Finset.mem_range] using hn
    simp [hx n han, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [htsum] at hpow
  have hto := ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun _ _ ↦
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top).ne hpow
  rw [← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.toReal_sum fun _ _ ↦
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top] at hto
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_two] using hto

private lemma tightnessTwo_w_rad_bound {𝕜 : Type*} [RCLike 𝕜]
    (a_cut : ℕ) (ha_pos : 1 ≤ a_cut) (S : Finset ℕ) (w : S → TsirelsonConvexified 𝕜 2)
    (hw_supp : ∀ i : S, ∀ n, a_cut ≤ n → w i n = 0)
    {B : ℝ} (hB : ∀ ε : S → Bool, ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • w i‖ ^ 2 < B) :
    ∑ i : S, ‖w i‖ ^ 2 < (a_cut : ℝ) * B := by
  have hcoord_rad (n : ℕ) : ∑ i : S, ‖w i n‖ ^ 2 < B := by
    rw [← Tsirelson.radAvg_norm_sq_eq S (fun i ↦ w i n), Tsirelson.radAvg_def]
    have hcard : (0 : ℝ) < (Fintype.card (S → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := S → Bool)
    rw [div_lt_iff₀ hcard,
      show B * (Fintype.card (S → Bool) : ℝ) = ∑ _ε : S → Bool, B by simp [mul_comm]]
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := S → Bool)) fun ε _ ↦ ?_
    have hpt : ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) * w i n‖ ≤
        ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • w i‖ := by
      simpa [finset_sum_apply, smul_apply] using
        coord_norm_le_norm (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • w i) n
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_lt (hB ε)
  calc ∑ i : S, ‖w i‖ ^ 2
      ≤ ∑ i : S, ∑ n ∈ Finset.range a_cut, ‖w i n‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ proj_range_norm_sq_le (hw_supp i)
    _ = ∑ n ∈ Finset.range a_cut, ∑ i : S, ‖w i n‖ ^ 2 := Finset.sum_comm
    _ < ∑ _ ∈ Finset.range a_cut, B := Finset.sum_lt_sum_of_nonempty
        (Finset.nonempty_range_iff.2 (by omega)) fun n _ ↦ hcoord_rad n
    _ = (a_cut : ℝ) * B := by simp

private lemma tightnessTwo_u_rad_bound {𝕜 : Type*} [RCLike 𝕜]
    (S : Finset ℕ) (hS : 1 ≤ S.card) (u : S → TsirelsonConvexified 𝕜 2)
    (hu_supp : ∀ i : S, ∀ n, n < S.card → u i n = 0)
    {B : ℝ} (hB : ∀ ε : S → Bool, ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ^ 2 < B) :
    ∑ i : S, ‖u i‖ ^ 2 < 12 * B := by
  classical
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let y : Fin S.card → ℕ → ℝ := fun r n ↦ ‖u (eqv r) n‖ ^ 2
  have h12 := Tsirelson.sum_tENorm_le_twelve_mul_tENorm_sum hS
    (fun r n ↦ sq_nonneg (‖u (eqv r) n‖)) fun r n hn ↦ by simp [hu_supp (eqv r) n hn]
  let M : ℝ := (Fintype.card (S → Bool) : ℝ)⁻¹ *
    ∑ ε : S → Bool, ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ^ 2
  have hcard : (0 : ℝ) < (Fintype.card (S → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S → Bool)
  have hB_pos : 0 < B := lt_of_le_of_lt (sq_nonneg _) (hB fun _ ↦ true)
  have hM_lt : M < B := by
    have hsum_lt : ∑ ε : S → Bool, ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ^ 2 <
        (Fintype.card (S → Bool) : ℝ) * B := by
      simpa using Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty (α := S → Bool)) fun ε _ ↦ hB ε
    calc M < (Fintype.card (S → Bool) : ℝ)⁻¹ * ((Fintype.card (S → Bool) : ℝ) * B) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.2 hcard)
      _ = B := by field_simp [hcard.ne']
  have hsum_tENorm : Tsirelson.tENorm (fun n ↦ ∑ r : Fin S.card, y r n) ≤ ENNReal.ofReal M := by
    have hcoord (n : ℕ) : (∑ r : Fin S.card, y r n) =
        (Fintype.card (S → Bool) : ℝ)⁻¹ *
          ∑ ε : S → Bool, ‖(∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i) n‖ ^ 2 := by
      have hrad := Tsirelson.radAvg_norm_sq_eq S (fun i ↦ u i n)
      rw [Tsirelson.radAvg_def, div_eq_inv_mul] at hrad
      rw [Equiv.sum_comp eqv (fun i : S ↦ ‖u i n‖ ^ 2), ← hrad]
      congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_
      simp only [finset_sum_apply, smul_apply]
    have heq_fun : (fun n ↦ ∑ r : Fin S.card, y r n) =
        (Fintype.card (S → Bool) : ℝ)⁻¹ •
          fun n ↦ ∑ ε : S → Bool, ‖(∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i) n‖ ^ 2 :=
      funext hcoord
    rw [heq_fun, show Tsirelson.tENorm ((Fintype.card (S → Bool) : ℝ)⁻¹ • _) =
        ‖(Fintype.card (S → Bool) : ℝ)⁻¹‖ₑ * Tsirelson.tENorm _ from
      Tsirelson.convexENorm_smul (p := 1) _ _]
    have hle_sum : Tsirelson.tENorm (fun n ↦ ∑ ε : S → Bool,
        ‖(∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i) n‖ ^ 2) ≤
        ENNReal.ofReal (∑ ε : S → Bool,
          ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ^ 2) := by
      refine (Tsirelson.tENorm_finset_sum_le _ _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_le_sum fun ε _ ↦ ?_
      rw [← Tsirelson.enorm_sq_eq_tENorm (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i),
        ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc ‖(Fintype.card (S → Bool) : ℝ)⁻¹‖ₑ * Tsirelson.tENorm _
        ≤ ENNReal.ofReal (Fintype.card (S → Bool) : ℝ)⁻¹ *
            ENNReal.ofReal (∑ ε : S → Bool,
              ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ^ 2) := by
          rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hcard.le)]
          exact mul_le_mul_of_nonneg_left hle_sum zero_le
      _ = ENNReal.ofReal M := (ENNReal.ofReal_mul (inv_nonneg.2 hcard.le)).symm
  have htotal : ∑ i : S, ‖u i‖ₑ ^ (2 : ℝ) < ENNReal.ofReal (12 * B) := by
    calc ∑ i : S, ‖u i‖ₑ ^ (2 : ℝ)
        = ∑ r : Fin S.card, Tsirelson.tENorm (y r) := by
          rw [← Equiv.sum_comp eqv fun i : S ↦ ‖u i‖ₑ ^ (2 : ℝ)]
          exact Finset.sum_congr rfl fun r _ ↦ Tsirelson.enorm_sq_eq_tENorm (u (eqv r))
      _ ≤ 12 * Tsirelson.tENorm (fun n ↦ ∑ r : Fin S.card, y r n) := h12
      _ ≤ 12 * ENNReal.ofReal M := mul_le_mul_of_nonneg_left hsum_tENorm zero_le
      _ = ENNReal.ofReal (12 * M) := by
          rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      _ < ENNReal.ofReal (12 * B) :=
          (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) hB_pos)).2
            (mul_lt_mul_of_pos_left hM_lt (by norm_num))
  have hto := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top htotal
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (lt_of_le_of_lt (sq_nonneg _) (hB fun _ ↦ true)).le)] at hto
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_two] using hto

private lemma not_embedsWithConstant_step {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ}
    {j a_j b_j : ℕ} (ha_pos : 1 ≤ a_j) {S : Finset ℕ} {z : ℕ → ℝ}
    (hS : ∀ i ∈ S, i ∈ Set.range p ∧ a_j ≤ i ∧ i ≤ b_j) (hz : ∀ i ∈ S, 0 ≤ z i)
    (hsum1 : (∑ i ∈ S, z i) = 1)
    (hM_lt : (2 * (((j : ℝ) + 1) ^ 2 * ((a_j : ℝ) + 12)) + 1) *
      ‖∑ i ∈ S, z i • basisVec ℝ 1 i‖ < 1) :
    ¬ NormedSpace.EmbedsWithConstant 𝕜 ((unconditionalBasis 𝕜 2).basisSpan (Set.range p))
      ((unconditionalBasis 𝕜 2).basisSpan (Finset.Icc a_j b_j : Set ℕ)ᶜ) j := by
  classical
  intro hemb
  rw [NormedSpace.embedsWithConstant_def] at hemb
  obtain ⟨T, a₀, c₀, ha₀, hc₀, hac₀, hupper, hlower⟩ := hemb
  let U := (unconditionalBasis 𝕜 2).basisSpan (Set.range p)
  let Ij : Finset ℕ := Finset.Icc a_j b_j
  let M₀ : ℝ := 2 * (((j : ℝ) + 1) ^ 2 * ((a_j : ℝ) + 12)) + 1
  have hM₀_gt : 1 < M₀ := by
    have hpos : 0 < 2 * (((j : ℝ) + 1) ^ 2 * ((a_j : ℝ) + 12)) := by positivity
    dsimp [M₀]; linarith
  let T' : U →L[𝕜] TsirelsonConvexified 𝕜 2 :=
    ((unconditionalBasis 𝕜 2).basisSpan (Ij : Set ℕ)ᶜ).subtypeL.comp T
  let v (i : S) : U := ⟨((Real.sqrt (z i.1) : ℝ) : 𝕜) • basisVec 𝕜 2 i.1,
    U.smul_mem _ ((unconditionalBasis_apply 𝕜 2 i.1) ▸
      (unconditionalBasis 𝕜 2).basis_mem_basisSpan (hS i.1 i.2).1)⟩
  let P := (unconditionalBasis 𝕜 2).proj (Finset.range a_j)
  let w (i : S) : TsirelsonConvexified 𝕜 2 := P (T' (v i))
  let u (i : S) : TsirelsonConvexified 𝕜 2 := T' (v i) - w i
  have hS_ne : S.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by
    have := hsum1; rw [he, Finset.sum_empty] at this; norm_num at this
  have hw_supp (i : S) (n : ℕ) (hn : a_j ≤ n) : w i n = 0 := by
    dsimp only [w, P]
    rw [unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
    simp [Finset.mem_range, not_lt.2 hn]
  have hu_supp (i : S) (n : ℕ) (hn : n < S.card) : u i n = 0 := by
    have hS_sub : S ⊆ Finset.Icc 1 b_j := fun k hk ↦
      Finset.mem_Icc.2 ⟨ha_pos.trans (hS k hk).2.1, (hS k hk).2.2⟩
    have hn_le : n < b_j + 1 :=
      lt_of_lt_of_le hn ((Finset.card_le_card hS_sub).trans (by simp [Nat.card_Icc]))
    by_cases hna : n < a_j
    · dsimp only [u, w, P]
      rw [sub_apply, unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
      simp [Finset.mem_range, hna]
    · have hnI : n ∈ (Ij : Set ℕ) := Finset.mem_Icc.2 ⟨not_lt.1 hna, by omega⟩
      have hzero : T' (v i) n = 0 := by
        simpa [T', coordCLM_apply] using
          (unconditionalBasis 𝕜 2).coord_eq_zero_of_mem_basisSpan
            (Set.notMem_compl_iff.2 hnI) (T (v i)).2
      dsimp only [u, w, P]
      rw [sub_apply, unconditionalBasis_proj_apply, Tsirelson.restrict_apply, hzero]
      split_ifs <;> simp
  have hxε_norm (ε : S → Bool) :
      ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i‖ ^ 2 < M₀⁻¹ := by
    let xε : TsirelsonConvexified 𝕜 2 :=
      ∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • (v i : TsirelsonConvexified 𝕜 2)
    have hcoe : (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i : U).1 = xε := by simp [xε]
    rw [show ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i‖ = ‖xε‖ from hcoe ▸ rfl,
      Tsirelson.norm_sq_eq_tNorm]
    have hsq : (fun n ↦ ‖xε n‖ ^ 2) = ⇑(∑ i ∈ S, z i • basisVec ℝ 1 i) := by
      ext n
      rw [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]
      by_cases hnS : n ∈ S
      · simp only [hnS, ↓reduceIte, xε, finset_sum_apply, smul_apply, v, basisVec_apply,
          Pi.single_apply]
        rw [Finset.sum_eq_single ⟨n, hnS⟩]
        · simp [abs_of_nonneg (Real.sqrt_nonneg _), Tsirelson.abs_boolSgn,
            Real.sq_sqrt (hz n hnS)]
        · intro k _ hk; have : n ≠ k.1 := fun h ↦ hk (Subtype.ext h.symm); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hnS, ↓reduceIte, xε, finset_sum_apply, smul_apply, v, basisVec_apply,
          Pi.single_apply]
        rw [Finset.sum_eq_zero fun k _ ↦ by
          have : n ≠ k.1 := fun h ↦ hnS (h ▸ k.2); simp [this]]
        simp
    rw [hsq, Tsirelson.tNorm_def, ← TsirelsonConvexified.norm_def]
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀_gt
    calc ‖∑ i ∈ S, z i • basisVec ℝ 1 i‖
        = M₀⁻¹ * (M₀ * ‖∑ i ∈ S, z i • basisVec ℝ 1 i‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hM₀_pos.ne', one_mul]
      _ < M₀⁻¹ * 1 := mul_lt_mul_of_pos_left hM_lt (inv_pos.2 hM₀_pos)
      _ = M₀⁻¹ := mul_one _
  have hBw (ε : S → Bool) :
      ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • w i‖ ^ 2 < a₀ ^ 2 * M₀⁻¹ := by
    have h1 : ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • w i‖ ≤
        ‖T' (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i)‖ := by
      rw [show ∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • w i =
          P (T' (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i)) by
        simp [w, map_sum, map_smul]]
      exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_unconditionalBasis_proj_le 𝕜 2 _) (norm_nonneg _))).trans_eq (one_mul _)
    exact ((pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hupper _)) 2).trans_eq
      (mul_pow _ _ 2)).trans_lt (mul_lt_mul_of_pos_left (hxε_norm ε) (sq_pos_of_pos ha₀))
  have hBu (ε : S → Bool) :
      ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ^ 2 < a₀ ^ 2 * M₀⁻¹ := by
    have h2 : ∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i =
        T' (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i) -
          P (T' (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i)) := by
      simp [u, w, map_sum, map_smul, sub_eq_add_neg, Finset.sum_add_distrib]
    have h1 : ‖∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • u i‖ ≤
        ‖T' (∑ i : S, (Tsirelson.boolSgn (ε i) : 𝕜) • v i)‖ := by
      rw [h2]
      exact norm_le_of_norm_coord_le (p := 2) fun n ↦ by
        rw [sub_apply]
        dsimp only [P]
        rw [unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
        split_ifs <;> simp
    exact ((pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hupper _)) 2).trans_eq
      (mul_pow _ _ 2)).trans_lt (mul_lt_mul_of_pos_left (hxε_norm ε) (sq_pos_of_pos ha₀))
  have hw_tot := tightnessTwo_w_rad_bound a_j ha_pos S w hw_supp hBw
  have hu_tot := tightnessTwo_u_rad_bound S (Finset.Nonempty.card_pos hS_ne) u hu_supp hBu
  have hv_sum1 : ∑ i : S, ‖v i‖ ^ 2 = 1 := by
    calc ∑ i : S, ‖v i‖ ^ 2 = ∑ i : S, z i.1 := Finset.sum_congr rfl fun i _ ↦ by
          change ‖((Real.sqrt (z i.1) : ℝ) : 𝕜) • basisVec 𝕜 2 i.1‖ ^ 2 = z i.1
          rw [norm_smul, norm_basisVec, mul_one, RCLike.norm_ofReal,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hz i.1 i.2)]
      _ = ∑ i ∈ S, z i := Finset.sum_coe_sort S z
      _ = 1 := hsum1
  have hvi_le (i : S) : ‖v i‖ ^ 2 ≤ 2 * c₀ ^ 2 * (‖w i‖ ^ 2 + ‖u i‖ ^ 2) := by
    have hT : ‖T' (v i)‖ ^ 2 ≤ 2 * (‖w i‖ ^ 2 + ‖u i‖ ^ 2) := by
      rw [show T' (v i) = w i + u i by simp [u]]
      have htr : ‖w i + u i‖ ^ 2 ≤ (‖w i‖ + ‖u i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖w i‖ - ‖u i‖)]
    calc ‖v i‖ ^ 2 ≤ (c₀ * ‖T' (v i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlower (v i)) 2
      _ = c₀ ^ 2 * ‖T' (v i)‖ ^ 2 := mul_pow _ _ _
      _ ≤ c₀ ^ 2 * (2 * (‖w i‖ ^ 2 + ‖u i‖ ^ 2)) := mul_le_mul_of_nonneg_left hT (sq_nonneg _)
      _ = 2 * c₀ ^ 2 * (‖w i‖ ^ 2 + ‖u i‖ ^ 2) := by ring
  have hcontr : (1 : ℝ) < 2 * c₀ ^ 2 * (a₀ ^ 2 * M₀⁻¹ * ((a_j : ℝ) + 12)) := by
    calc (1 : ℝ) = ∑ i : S, ‖v i‖ ^ 2 := hv_sum1.symm
      _ ≤ 2 * c₀ ^ 2 * (∑ i : S, ‖w i‖ ^ 2 + ∑ i : S, ‖u i‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hvi_le i
      _ < 2 * c₀ ^ 2 * ((a_j : ℝ) * (a₀ ^ 2 * M₀⁻¹) + 12 * (a₀ ^ 2 * M₀⁻¹)) :=
          mul_lt_mul_of_pos_left (add_lt_add hw_tot hu_tot) (by positivity)
      _ = 2 * c₀ ^ 2 * (a₀ ^ 2 * M₀⁻¹ * ((a_j : ℝ) + 12)) := by ring
  have hac_sq : (a₀ * c₀) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (mul_pos ha₀ hc₀).le (hac₀.trans (by linarith)) 2
  have hfin : 2 * c₀ ^ 2 * (a₀ ^ 2 * M₀⁻¹ * ((a_j : ℝ) + 12)) < 1 := by
    rw [show 2 * c₀ ^ 2 * (a₀ ^ 2 * M₀⁻¹ * ((a_j : ℝ) + 12)) =
        2 * (a₀ * c₀) ^ 2 * ((a_j : ℝ) + 12) * M₀⁻¹ by ring,
      mul_inv_lt_iff₀ (by positivity), one_mul]
    have hle : 2 * (a₀ * c₀) ^ 2 * ((a_j : ℝ) + 12) ≤
        2 * ((j : ℝ) + 1) ^ 2 * ((a_j : ℝ) + 12) := by gcongr
    linarith
  linarith

private lemma isTightWithConstantsIn_basisSpan_range {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → ℕ} (hp : StrictMono p) :
    (unconditionalBasis 𝕜 2).IsTightWithConstantsIn
      ((unconditionalBasis 𝕜 2).basisSpan (Set.range p)) := by
  classical
  let step : ∀ j a_j : ℕ, { q : ℕ × Finset ℕ × (ℕ → ℝ) //
      a_j ≤ q.1 ∧ (∀ i ∈ q.2.1, i ∈ Set.range p ∧ a_j ≤ i ∧ i ≤ q.1) ∧
      (∀ i ∈ q.2.1, 0 ≤ q.2.2 i) ∧ (∑ i ∈ q.2.1, q.2.2 i) = 1 ∧
      (2 * (((j : ℝ) + 1) ^ 2 * ((a_j : ℝ) + 12)) + 1) *
        ‖∑ i ∈ q.2.1, q.2.2 i • basisVec ℝ 1 i‖ < 1 } := fun j a_j ↦ by
    let M₀ : ℝ := 2 * (((j : ℝ) + 1) ^ 2 * ((a_j : ℝ) + 12)) + 1
    let ex := exists_tail_finset_l1_ratio_gt_subseq hp a_j M₀
    let S := ex.choose
    let z := ex.choose_spec.choose
    have hspec := ex.choose_spec.choose_spec
    let b_j := max a_j (S.sup id)
    exact ⟨(b_j, S, z), le_max_left _ _, fun i hi ↦ ⟨(hspec.1 i hi).1, (hspec.1 i hi).2,
      (Finset.le_sup (f := id) hi).trans (le_max_right _ _)⟩,
      hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  let a : ℕ → ℕ := Nat.rec 1 fun j a_j ↦ (step j a_j).1.1 + 1
  have ha_ge1 : ∀ j, 1 ≤ a j := fun j ↦ by
    induction j with
    | zero => exact le_rfl
    | succ j _ => change 1 ≤ (step j (a j)).1.1 + 1; omega
  let b : ℕ → ℕ := fun j ↦ (step j (a j)).1.1
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (a j) (b j)
  have hI (j : ℕ) : (I j).Nonempty ∧ ∀ x ∈ I j, ∀ y ∈ I (j + 1), x < y := by
    have hab : a j ≤ b j := (step j (a j)).2.1
    refine ⟨⟨a j, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩, fun x hx y hy ↦ ?_⟩
    have ha_succ : a (j + 1) = b j + 1 := rfl
    rw [Finset.mem_Icc] at hx hy
    omega
  rw [UnconditionalSchauderBasis.isTightWithConstantsIn_def]
  refine ⟨I, hI, fun j ↦ ?_⟩
  have hs := (step j (a j)).2
  exact not_embedsWithConstant_step (ha_ge1 j) hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

/-- Over `𝕜 = ℝ` or `ℂ`, the canonical unconditional Schauder basis of
`TsirelsonConvexified 𝕜 2` is tight with constants. -/
theorem isTightWithConstants_two (𝕜 : Type*) [RCLike 𝕜] :
    (unconditionalBasis 𝕜 2).IsTightWithConstants := by
  rw [(unconditionalBasis 𝕜 2).isTightWithConstants_iff_forall_closed_submodule]
  intro W hW_closed hW_inf
  obtain ⟨pMin, qMax, y, N, hpq, hy_norm, _, hy_supp, hNW, _, _, ⟨eYN⟩⟩ :=
    (unconditionalBasis 𝕜 2).exists_normalized_block_equiv_submodule hW_closed hW_inf
  have heq := areEquivalentSeq_basisVec_of_block (p := 2) hpq hy_norm
    fun r n hn ↦ by simpa [unconditionalBasis_coord] using hy_supp r n hn
  have heq' : NormedSpace.AreEquivalentSeq 𝕜 y
      (fun r ↦ (unconditionalBasis 𝕜 2) (pMin r)) := by
    simpa only [unconditionalBasis_apply] using heq
  obtain ⟨eUN⟩ := (unconditionalBasis 𝕜 2).basisSpan_range_equiv_of_areEquivalentSeq heq'
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  exact UnconditionalSchauderBasis.isTightWithConstantsIn_of_embedsInto
    (isTightWithConstantsIn_basisSpan_range hp_mono)
    ((NormedSpace.embedsInto_of_continuousLinearEquiv (eUN.trans eYN)).trans
      (NormedSpace.embedsInto_of_le hNW))

/-- Over `𝕜 = ℝ` or `ℂ`, the canonical unconditional Schauder basis of `TsirelsonConvexified 𝕜 2`
is tight. -/
theorem isTight_two (𝕜 : Type*) [RCLike 𝕜] :
    (unconditionalBasis 𝕜 2).IsTight :=
  (isTightWithConstants_two 𝕜).isTight

/-- No closed infinite-dimensional subspace of `TsirelsonConvexified 𝕜 2` is minimal. -/
theorem not_isMinimal_submodule_two (𝕜 : Type*) [RCLike 𝕜]
    {M : Submodule 𝕜 (TsirelsonConvexified 𝕜 2)}
    (hM_closed : IsClosed (M : Set (TsirelsonConvexified 𝕜 2)))
    (hM_inf : ¬ Module.Finite 𝕜 M) : ¬ NormedSpace.IsMinimal 𝕜 M :=
  (isTight_two 𝕜).not_isMinimal_submodule hM_closed hM_inf

/-- `TsirelsonConvexified 𝕜 2` is not a minimal Banach space. -/
theorem not_isMinimal_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.IsMinimal 𝕜 (TsirelsonConvexified 𝕜 2) :=
  (isTight_two 𝕜).not_isMinimal

private lemma norm_finset_sum_strictMono_sq {𝕜 : Type*} [RCLike 𝕜] {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ k)‖ₑ ^ (2 : ℝ) =
      Tsirelson.tENorm (fun n ↦ ∑ k ∈ s, if n = φ k then ‖a k‖ ^ 2 else 0) := by
  rw [enorm_eq_convexENorm, Tsirelson.convexENorm_rpow_eq_one]
  congr 1; ext n; rw [finset_sum_apply]
  by_cases hex : ∃ k₀ ∈ s, n = φ k₀
  · obtain ⟨k₀, hk₀, hnk⟩ := hex
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [smul_apply, basisVec_apply,
          show n ≠ φ k from fun h ↦ hne (hφ.injective (h.symm.trans hnk))]) (fun h ↦ absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [show n ≠ φ k from fun h ↦
          hne (hφ.injective (h.symm.trans hnk))]) (fun h ↦ absurd hk₀ h)]
    simp [smul_apply, basisVec_apply, hnk]
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk ↦ by simp [smul_apply, basisVec_apply, hex k hk],
      Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk], norm_zero, Real.zero_rpow (by norm_num)]

/-- **Sharpness**: the canonical unconditional Schauder basis of `TsirelsonConvexified 𝕜 2`
fails tightness by support, because its even and odd coordinate subspaces are equivalent. -/
theorem not_isTightBySupport_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (unconditionalBasis 𝕜 2).IsTightBySupport := by
  classical
  let φ₂ : ℕ → ℕ := fun k ↦ 2 * k + 2
  let φ₃ : ℕ → ℕ := fun k ↦ 2 * k + 3
  have hφ₂ : StrictMono φ₂ := fun _ _ h ↦ by simp only [φ₂]; omega
  have hφ₃ : StrictMono φ₃ := fun _ _ h ↦ by simp only [φ₃]; omega
  let A : Set ℕ := Set.range φ₂
  let B : Set ℕ := Set.range φ₃
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]; rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk⟩; simp only [φ₂, φ₃] at hk; omega
  have heq : NormedSpace.AreEquivalentSeq 𝕜
      (fun k ↦ unconditionalBasis 𝕜 2 (φ₂ k))
      (fun k ↦ unconditionalBasis 𝕜 2 (φ₃ k)) := by
    rw [NormedSpace.areEquivalentSeq_iff_exists_norm_sum_bounds]
    refine ⟨1, zero_lt_one, Real.sqrt 3, Real.sqrt_pos.2 (by norm_num), fun s a ↦ ?_⟩
    have hlow_enorm : ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₂ k)‖ₑ ^ (2 : ℝ) ≤
        ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₃ k)‖ₑ ^ (2 : ℝ) := by
      rw [norm_finset_sum_strictMono_sq hφ₂, norm_finset_sum_strictMono_sq hφ₃]
      let S₃ : Finset ℕ := s.image φ₃
      let ψ : ℕ → ℕ := fun n ↦ n - 1
      let x₃ : ℕ → ℝ := fun n ↦ ‖a ((n - 3) / 2)‖ ^ 2
      have hleft := Tsirelson.tENorm_left_shift_le (A := S₃)
        (fun n hn ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hn; dsimp only [φ₃]; omega)
        (φ := ψ) (fun a₁ ha₁ a₂ ha₂ hlt ↦ by
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.1 ha₁
          obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.1 ha₂
          dsimp only [φ₃, ψ] at hlt ⊢; omega)
        (fun n hn ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hn; dsimp only [φ₃, ψ]; omega)
        (fun n _ ↦ Nat.sub_le n 1) (x := x₃) (fun _ _ ↦ sq_nonneg _)
      have hL : (fun m ↦ ∑ n ∈ S₃, if m = ψ n then x₃ n else 0) =
          fun m ↦ ∑ k ∈ s, if m = φ₂ k then ‖a k‖ ^ 2 else 0 := by
        ext m; rw [Finset.sum_image fun k₁ _ k₂ _ h ↦ hφ₃.injective h]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : (φ₃ k - 3) / 2 = k := by dsimp only [φ₃]; omega
        have hsh : ψ (φ₃ k) = φ₂ k := by dsimp only [φ₂, φ₃, ψ]; omega
        dsimp only [x₃]; rw [hidx, hsh]
      have hR : Tsirelson.restrict S₃ x₃ =
          fun m ↦ ∑ k ∈ s, if m = φ₃ k then ‖a k‖ ^ 2 else 0 := by
        ext m; simp only [Tsirelson.restrict_apply]
        by_cases hm : m ∈ S₃
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
          dsimp only [x₃]
          have hidx : (φ₃ k - 3) / 2 = k := by dsimp only [φ₃]; omega
          simp only [hm, ↓reduceIte]
          rw [hidx, Finset.sum_eq_single k (fun k' _ hne ↦ by
            simp [show φ₃ k ≠ φ₃ k' from hφ₃.injective.ne hne.symm]) (fun h ↦ absurd hk h)]
          simp
        · simp only [hm, ↓reduceIte]; symm
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hne : m ≠ φ₃ k := fun h ↦ hm (Finset.mem_image.2 ⟨k, hk, h.symm⟩)
            simp [hne]
      simpa [hL, hR] using hleft
    have hupp_enorm : ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₃ k)‖ₑ ^ (2 : ℝ) ≤
        (3 : ℝ≥0∞) * ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₂ k)‖ₑ ^ (2 : ℝ) := by
      rw [norm_finset_sum_strictMono_sq hφ₂, norm_finset_sum_strictMono_sq hφ₃]
      let m : ℕ := s.sup id
      let p_fin : Fin (m + 1) → ℕ := fun j ↦ φ₃ j.1
      let q_fin : Fin (m + 1) → ℕ := fun j ↦ φ₂ j.1
      let coeff : Fin (m + 1) → ℝ := fun j ↦ if j.1 ∈ s then ‖a j.1‖ ^ 2 else 0
      have hpb := Tsirelson.tENorm_universal_pullback_le (m := m) (p := p_fin) (q := q_fin)
        (fun i j h ↦ hφ₃ h) (fun i j h ↦ hφ₂ h) (by simp [p_fin, φ₃]) (by simp [q_fin, φ₂])
        (fun j ↦ by simp [p_fin, q_fin, φ₂, φ₃]) (a := coeff)
        (fun _ ↦ by dsimp only [coeff]; split_ifs <;> positivity)
      have hsum_eq (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) :
          (∑ j : Fin (m + 1), if n = f j.1 then coeff j else 0) =
            ∑ k ∈ s, if n = f k then ‖a k‖ ^ 2 else 0 := by
        dsimp only [coeff]
        by_cases hex : ∃ k ∈ s, n = f k
        · obtain ⟨k₀, hk₀, rfl⟩ := hex
          have hk₀_lt : k₀ < m + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk₀)
          rw [Finset.sum_eq_single ⟨k₀, hk₀_lt⟩ (fun j _ hne ↦ by
                have hne' : f k₀ ≠ f j.1 := fun h ↦ hne (Fin.ext (hf.injective h.symm))
                simp [hne']) (fun h ↦ absurd (Finset.mem_univ _) h),
              Finset.sum_eq_single k₀ (fun k _ hne ↦ by
                have hne' : f k₀ ≠ f k := fun h ↦ hne (hf.injective h.symm)
                simp [hne']) (fun h ↦ absurd hk₀ h)]
          simp [hk₀]
        · push Not at hex
          rw [Finset.sum_eq_zero fun j _ ↦ by
                split_ifs with h1 h2
                · exact absurd h1 (hex j.1 h2)
                · rfl
                · rfl,
              Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]]
      simpa [p_fin, q_fin, hsum_eq φ₃ hφ₃, hsum_eq φ₂ hφ₂] using hpb
    have hlow : 1 * ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₂ k)‖ ≤
        ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₃ k)‖ := by
      have hto := ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top) hlow_enorm
      rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, toReal_eNorm, toReal_eNorm,
        Real.rpow_two, Real.rpow_two] at hto
      nlinarith [norm_nonneg (∑ k ∈ s, a k • basisVec 𝕜 2 (φ₂ k)),
        norm_nonneg (∑ k ∈ s, a k • basisVec 𝕜 2 (φ₃ k))]
    have hupp : ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₃ k)‖ ≤
        Real.sqrt 3 * ‖∑ k ∈ s, a k • basisVec 𝕜 2 (φ₂ k)‖ := by
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)) hupp_enorm
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm,
        toReal_eNorm, Real.rpow_two, Real.rpow_two,
        show ((3 : ℝ≥0∞).toReal) = (3 : ℝ) by norm_num] at hto
      have hsq := Real.sqrt_le_sqrt hto
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg _)] at hsq
    simpa only [unconditionalBasis_apply] using And.intro hlow hupp
  intro hts
  have hA_inf : ¬ Module.Finite 𝕜 ((unconditionalBasis 𝕜 2).basisSpan A) :=
    (unconditionalBasis 𝕜 2).not_moduleFinite_basisSpan_of_infinite
      (Set.infinite_range_of_injective hφ₂.injective)
  have hA_eq : (unconditionalBasis 𝕜 2).basisSpan A =
      (Submodule.span 𝕜 (Set.range fun k ↦ unconditionalBasis 𝕜 2 (φ₂ k))).topologicalClosure := by
    rw [GeneralSchauderBasis.basisSpan_def,
      show (unconditionalBasis 𝕜 2 '' A) = Set.range fun k ↦ unconditionalBasis 𝕜 2 (φ₂ k) by
        dsimp only [A]; rw [← Set.range_comp]; rfl]
  have hB_eq : (unconditionalBasis 𝕜 2).basisSpan B =
      (Submodule.span 𝕜 (Set.range fun k ↦ unconditionalBasis 𝕜 2 (φ₃ k))).topologicalClosure := by
    rw [GeneralSchauderBasis.basisSpan_def,
      show (unconditionalBasis 𝕜 2 '' B) = Set.range fun k ↦ unconditionalBasis 𝕜 2 (φ₃ k) by
        dsimp only [B]; rw [← Set.range_comp]; rfl]
  let eAB : (unconditionalBasis 𝕜 2).basisSpan A ≃L[𝕜] (unconditionalBasis 𝕜 2).basisSpan B :=
    (LinearIsometryEquiv.ofEq _ _ hA_eq).toContinuousLinearEquiv.trans
      (heq.continuousLinearEquiv.trans
        (LinearIsometryEquiv.ofEq _ _ hB_eq.symm).toContinuousLinearEquiv)
  rw [UnconditionalSchauderBasis.isTightBySupport_def] at hts
  have hnot := hts A B hdisj
  rw [NormedSpace.totallyIncomparable_def] at hnot
  exact hnot ⊤ isClosed_univ
    (fun _ ↦ hA_inf (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule 𝕜 _) ≃ₗ[𝕜] _)))
    ((NormedSpace.embedsInto_of_continuousLinearEquiv
      ({ toLinearEquiv := Submodule.topEquiv
         continuous_toFun := continuous_subtype_val
         continuous_invFun := continuous_id.subtype_mk _ } :
        (⊤ : Submodule 𝕜 ((unconditionalBasis 𝕜 2).basisSpan A)) ≃L[𝕜]
          (unconditionalBasis 𝕜 2).basisSpan A)).trans
      (NormedSpace.embedsInto_of_continuousLinearEquiv eAB))

end TightnessTwo

end TsirelsonConvexified
