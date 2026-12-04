module

public import PaperLib.Analysis.Normed.GowersSpace.TightSupport
public import PaperLib.Analysis.Fredholm.Incomparability

/-!
# Diagonal-Plus-Strictly-Singular Rigidity and Hyperplane Non-Isomorphism on `GowersSpace`

This module proves that every continuous linear operator on `GowersSpace 𝕜` is a diagonal
coordinate multiplier plus a strictly singular operator, deduces via Fredholm index rigidity that
`GowersSpace 𝕜` is not isomorphic to any proper closed subspace of itself, and assembles Gowers'
(1994) tight-by-support unconditional hyperplane pillar:

1. **Diagonal coordinate multipliers and strictly singular decomposition**
   (`PaperLib.GowersTight.diagCLM`,
   `PaperLib.GowersTight.exists_diagCLM_sub_isStrictlySingular`): every endomorphism
   `T : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜` decomposes as `diagCLM d C hd + S` with
   `S.IsStrictlySingular`.
2. **Proper closed subspace non-isomorphism and pillar assembly**
   (`PaperLib.GowersTight.isEmpty_continuousLinearEquiv_of_isClosed_ne_top`,
   `PaperLib.GowersTight.gowers_exists_tightBySupport_hyperplane_proved`): Fredholm index
   rigidity (`index = 0` plus injectivity implies bijectivity) rules out topological `𝕜`-linear
   isomorphisms between `GowersSpace 𝕜` and any proper closed subspace `W ≠ ⊤`.

## Main definitions

- `PaperLib.GowersTight.diagCLM`: bounded diagonal coordinate multiplier `x ↦ (n ↦ d n * x n)` on
  `GowersSpace 𝕜`.

## Main results

- `PaperLib.GowersTight.seqVal_diagCLM`, `PaperLib.GowersTight.opNorm_diagCLM_le`: coordinate
  action and operator-norm bound for `diagCLM`.
- `PaperLib.GowersTight.exists_diagCLM_sub_isStrictlySingular`: every endomorphism of
  `GowersSpace 𝕜` is a diagonal coordinate multiplier plus a strictly singular operator.
- `PaperLib.GowersTight.isEmpty_continuousLinearEquiv_of_isClosed_ne_top`,
  `PaperLib.GowersTight.gowers_exists_tightBySupport_hyperplane_proved`: non-isomorphism of
  `GowersSpace 𝕜` with any proper closed subspace and assembly of Gowers' (1994) hyperplane
  theorem.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Filter Function Metric Set Topology
open scoped BigOperators

open NormedSpace

namespace PaperLib.GowersTight

section RigidityProofs

/-! ### Section 1: Diagonal Coordinate Multipliers and Strictly Singular Decomposition -/

/-- Bounded diagonal coordinate multiplier `x ↦ (n ↦ d n * x n)` on `GowersSpace 𝕜` associated
with a bounded scalar sequence `d : ℕ → 𝕜` (`∀ n, ‖d n‖ ≤ C`). -/
def diagCLM {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → 𝕜) (C : ℝ) (hd : ∀ n : ℕ, ‖d n‖ ≤ C) :
    GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkGowers (fun n ↦ d n * seqVal x n) (by
        have hC0 : 0 ≤ max C 0 := le_max_right C 0
        have hdom : ∀ n, ‖d n * seqVal x n‖ ≤ ‖(algebraMap ℝ 𝕜 (max C 0) • seqVal x) n‖ := by
          intro n
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_algebraMap',
            Real.norm_eq_abs, abs_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_right ((hd n).trans (le_max_left C 0)) (norm_nonneg _)
        exact lt_of_le_of_lt (gowersENorm_mono hdom) (by
          rw [gowersENorm_smul]
          exact ENNReal.mul_lt_top eNorm_lt_top (gowersENorm_seqVal_lt_top x)))
      map_add' := fun x y ↦ GowersSpace.ext fun n ↦ by
        simp only [seqVal_mkGowers, seqVal_add]
        exact mul_add (d n) (seqVal x n) (seqVal y n)
      map_smul' := fun c x ↦ GowersSpace.ext fun n ↦ by
        simp only [seqVal_mkGowers, seqVal_smul, RingHom.id_apply]
        ring }
    (max C 0) fun x ↦ by
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      calc ‖mkGowers (fun n ↦ d n * seqVal x n) _‖
          ≤ ‖algebraMap ℝ 𝕜 (max C 0) • x‖ := norm_le_of_coord_norm_le fun n ↦ by
            rw [seqVal_mkGowers, seqVal_smul, norm_mul, norm_mul, norm_algebraMap',
              Real.norm_eq_abs, abs_of_nonneg hC0]
            exact mul_le_mul_of_nonneg_right ((hd n).trans (le_max_left C 0)) (norm_nonneg _)
        _ = max C 0 * ‖x‖ := by
            rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hC0]

/-- Coordinate evaluation of `diagCLM d C hd`. -/
@[simp]
theorem seqVal_diagCLM {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → 𝕜) (C : ℝ) (hd : ∀ n : ℕ, ‖d n‖ ≤ C)
    (x : GowersSpace 𝕜) (n : ℕ) :
    seqVal (diagCLM d C hd x) n = d n * seqVal x n := by
  simp [diagCLM]

/-- Operator norm bound `‖diagCLM d C hd‖ ≤ C` when `0 ≤ C`. -/
theorem opNorm_diagCLM_le {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ C) :
    ‖diagCLM d C hd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  calc ‖diagCLM d C hd x‖
      ≤ ‖algebraMap ℝ 𝕜 C • x‖ := norm_le_of_coord_norm_le fun n ↦ by
        rw [seqVal_diagCLM, seqVal_smul, norm_mul, norm_mul, norm_algebraMap',
          Real.norm_eq_abs, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _)
    _ = C * ‖x‖ := by
        rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hC]

private theorem sum_half_pow_succ_two (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
  have heq : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [heq M]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
  linarith

private theorem sub_coordProj_eq_coordProj_compl {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ)
    (x : GowersSpace 𝕜) :
    x - coordProj S x = coordProj Sᶜ x := by
  ext n
  classical
  rw [seqVal_sub, seqVal_coordProj, seqVal_coordProj, seqRestrict_apply, seqRestrict_apply]
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn]

private theorem exists_block_span_norm_ge {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 (GowersSpace 𝕜)} (hM_inf : ¬ Module.Finite 𝕜 M)
    (S : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜) {c : ℝ} (hc : 0 < c)
    (hS_low : ∀ x : M, c * ‖(x : GowersSpace 𝕜)‖ ≤ ‖S (x : GowersSpace 𝕜)‖) :
    ∃ (p₀_seq q₀_seq : ℕ → ℕ) (y_seq : ℕ → GowersSpace 𝕜),
      (∀ r, p₀_seq r ≤ q₀_seq r ∧ q₀_seq r < p₀_seq (r + 1)) ∧
      ((∀ r, ‖y_seq r‖ = 1) ∧
        ∀ r n, n ∉ Finset.Icc (p₀_seq r) (q₀_seq r) → seqVal (y_seq r) n = 0) ∧
      (∀ z ∈ Submodule.span 𝕜 (Set.range y_seq), (c / 2) * ‖z‖ ≤ ‖S z‖) := by
  classical
  let δ₁ : ℝ := min (1 / 4) (c / (4 * (‖S‖ + 1)))
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (div_pos hc (by positivity))
  let ε : ℕ → ℝ := fun r ↦ δ₁ * (1 / 2 : ℝ) ^ (r + 2)
  let step (r n : ℕ) :=
    let hex := gliding_gowers_block_step hM_inf n (mul_pos hδ₁ (by positivity) : 0 < ε r)
    (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)
  let m : ℕ → ℕ := Nat.rec 0 fun r p ↦ (step r p).1
  let x_seq : ℕ → GowersSpace 𝕜 := fun r ↦ (step r (m r)).2.1
  let y_seq : ℕ → GowersSpace 𝕜 := fun r ↦ (step r (m r)).2.2
  have hspec (r : ℕ) :=
    (gliding_gowers_block_step hM_inf (m r)
      (mul_pos hδ₁ (by positivity) : 0 < ε r)).choose_spec.choose_spec.choose_spec
  have hm_lt : ∀ r, m r < m (r + 1) := fun r ↦ (hspec r).1.1
  have hx_M : ∀ r, x_seq r ∈ M := fun r ↦ (hspec r).1.2.1
  have hy_norm : ∀ r, ‖y_seq r‖ = 1 := fun r ↦ (hspec r).1.2.2
  let p₀_seq : ℕ → ℕ := m
  let q₀_seq : ℕ → ℕ := fun r ↦ m (r + 1) - 1
  have hpq : ∀ r, p₀_seq r ≤ q₀_seq r ∧ q₀_seq r < p₀_seq (r + 1) := by
    intro r
    have hlt := hm_lt r
    dsimp [p₀_seq, q₀_seq]
    omega
  have hy_supp : ∀ r n, n ∉ Finset.Icc (p₀_seq r) (q₀_seq r) → seqVal (y_seq r) n = 0 := by
    intro r n hn
    have hnot_ico : n ∉ (Finset.Ico (m r) (m (r + 1)) : Set ℕ) := by
      intro hmem
      have hm' := Finset.mem_Ico.mp (Finset.mem_coe.mp hmem)
      apply hn
      dsimp [p₀_seq, q₀_seq]
      exact Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩
    have hy_ico : coordProj (Finset.Ico (m r) (m (r + 1)) : Set ℕ) (y_seq r) = y_seq r :=
      (hspec r).2.1.1
    rw [← hy_ico, seqVal_coordProj, seqRestrict_apply]
    simp only [hnot_ico, ↓reduceIte]
  have hp_mono : StrictMono p₀_seq :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  refine ⟨p₀_seq, q₀_seq, y_seq, hpq, ⟨hy_norm, hy_supp⟩, fun z hz ↦ ?_⟩
  obtain ⟨α, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  change (c / 2) * ‖∑ r ∈ α.support, α r • y_seq r‖ ≤ ‖S (∑ r ∈ α.support, α r • y_seq r)‖
  set z₀ : GowersSpace 𝕜 := ∑ r ∈ α.support, α r • y_seq r
  let K : ℕ := α.support.sup id + 1
  have hz₀_eq : z₀ = ∑ r ∈ Finset.range K, α r • y_seq r := by
    refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))) fun r _ hr_not ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hr_not, zero_smul]
  have hcoeff_le : ∀ r ∈ Finset.range K, ‖α r‖ ≤ ‖z₀‖ := by
    intro r hr
    let J := Finset.Icc (p₀_seq r) (q₀_seq r)
    have hproj : coordProj (J : Set ℕ) z₀ = α r • y_seq r := by
      rw [hz₀_eq]
      ext n
      rw [seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
      by_cases hnJ : n ∈ (J : Set ℕ)
      · have hnJ' : n ∈ J := Finset.mem_coe.mp hnJ
        simp only [hnJ, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · intro s _ hsr
          rw [seqVal_smul, hy_supp s n ?_, mul_zero]
          intro hns
          have h1 := Finset.mem_Icc.mp hnJ'
          have h2 := Finset.mem_Icc.mp hns
          rcases lt_or_gt_of_ne hsr with hlt | hgt
          · have := lt_of_lt_of_le (hpq s).2 (hp_mono.monotone (Nat.succ_le_of_lt hlt))
            omega
          · have := lt_of_lt_of_le (hpq r).2 (hp_mono.monotone (Nat.succ_le_of_lt hgt))
            omega
        · intro hnot
          exact absurd hr hnot
      · simp only [hnJ, ↓reduceIte]
        rw [seqVal_smul, hy_supp r n (fun h ↦ hnJ (Finset.mem_coe.mpr h)), mul_zero]
    calc ‖α r‖ = ‖α r • y_seq r‖ := by rw [norm_smul, hy_norm r, mul_one]
      _ = ‖coordProj (J : Set ℕ) z₀‖ := by rw [hproj]
      _ ≤ ‖z₀‖ := norm_coordProj_le _ z₀
  let x_z : GowersSpace 𝕜 := ∑ r ∈ Finset.range K, α r • x_seq r
  have hx_z_M : x_z ∈ M :=
    Submodule.sum_mem M fun r _ ↦ M.smul_mem (α r) (hx_M r)
  have hdiff_le : ‖x_z - z₀‖ ≤ (δ₁ / 2) * ‖z₀‖ := by
    have hsub : x_z - z₀ = ∑ r ∈ Finset.range K, α r • (x_seq r - y_seq r) := by
      rw [hz₀_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (smul_sub (α r) (x_seq r) (y_seq r)).symm
    rw [hsub]
    calc ‖∑ r ∈ Finset.range K, α r • (x_seq r - y_seq r)‖
        ≤ ∑ r ∈ Finset.range K, ‖α r • (x_seq r - y_seq r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range K, ‖z₀‖ * (δ₁ * (1 / 2 : ℝ) ^ (r + 2)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hxy_le : ‖x_seq r - y_seq r‖ ≤ δ₁ * (1 / 2 : ℝ) ^ (r + 2) := (hspec r).2.1.2.le
          rw [norm_smul]
          exact mul_le_mul (hcoeff_le r hr) hxy_le (norm_nonneg _) (norm_nonneg _)
      _ = ‖z₀‖ * δ₁ * ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ (r + 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ ‖z₀‖ * δ₁ * (1 / 2) :=
          mul_le_mul_of_nonneg_left (sum_half_pow_succ_two K) (by positivity)
      _ = (δ₁ / 2) * ‖z₀‖ := by ring
  have hδ₁_le1 : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hδ₁_le2 : δ₁ ≤ c / (4 * (‖S‖ + 1)) := min_le_right _ _
  have hxz_ge : (7 / 8 : ℝ) * ‖z₀‖ ≤ ‖x_z‖ := by
    have htri := norm_le_norm_sub_add z₀ x_z
    rw [norm_sub_rev] at htri
    have h18 : ‖x_z - z₀‖ ≤ (1 / 8 : ℝ) * ‖z₀‖ :=
      hdiff_le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z₀))
    linarith
  have hS_xz : c * ((7 / 8 : ℝ) * ‖z₀‖) ≤ ‖S x_z‖ :=
    (mul_le_mul_of_nonneg_left hxz_ge hc.le).trans (hS_low ⟨x_z, hx_z_M⟩)
  have hS_diff : ‖S x_z - S z₀‖ ≤ (c / 8) * ‖z₀‖ := by
    rw [← map_sub]
    calc ‖S (x_z - z₀)‖ ≤ (‖S‖ + 1) * ‖x_z - z₀‖ :=
          (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ ≤ (‖S‖ + 1) * ((δ₁ / 2) * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = ((‖S‖ + 1) * δ₁ / 2) * ‖z₀‖ := by ring
      _ ≤ (c / 8) * ‖z₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z₀)
          have hmul_le : (‖S‖ + 1) * δ₁ ≤ c / 4 := by
            have hpos : 0 < 4 * (‖S‖ + 1) := by positivity
            have h1 := mul_le_mul_of_nonneg_left hδ₁_le2 (by positivity : 0 ≤ ‖S‖ + 1)
            calc (‖S‖ + 1) * δ₁ ≤ (‖S‖ + 1) * (c / (4 * (‖S‖ + 1))) := h1
              _ = c / 4 := by
                  field_simp [hpos.ne']
          linarith
  have htri_S : ‖S x_z‖ ≤ ‖S z₀‖ + ‖S x_z - S z₀‖ := by
    simpa only [add_sub_cancel] using norm_add_le (S z₀) (S x_z - S z₀)
  have hc_z0 : 0 ≤ c * ‖z₀‖ := mul_nonneg hc.le (norm_nonneg z₀)
  linarith

private theorem exists_almost_invariant_block_seq {𝕜 : Type*} [RCLike 𝕜]
    {p₀_seq q₀_seq : ℕ → ℕ} {y_seq : ℕ → GowersSpace 𝕜}
    (hpq₀ : ∀ r, p₀_seq r ≤ q₀_seq r ∧ q₀_seq r < p₀_seq (r + 1))
    (hy_norm : ∀ r, ‖y_seq r‖ = 1)
    (hy_supp : ∀ r n, n ∉ Finset.Icc (p₀_seq r) (q₀_seq r) → seqVal (y_seq r) n = 0)
    (S : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜) {c : ℝ} (hc : 0 < c) :
    ∃ (P_min Q_max : ℕ → ℕ) (z : ℕ → GowersSpace 𝕜),
      (∀ k, P_min k ≤ Q_max k ∧ Q_max k < P_min (k + 1)) ∧
      ((∀ k, z k ∈ Submodule.span 𝕜 (Set.range y_seq) ∧ ‖z k‖ = 1) ∧
        ∀ k n, n ∉ Finset.Icc (P_min k) (Q_max k) → seqVal (z k) n = 0) ∧
      (∀ k, ‖coordProj (Finset.Icc (P_min k) (Q_max k) : Set ℕ)ᶜ (S (z k))‖ ≤
        (c / 16) * (1 / 2 : ℝ) ^ (k + 2)) := by
  classical
  have hp₀_mono : StrictMono p₀_seq :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq₀ r).1 (hpq₀ r).2
  let S_top : (⊤ : Submodule 𝕜 (GowersSpace 𝕜)) →L[𝕜] GowersSpace 𝕜 :=
    S.comp (⊤ : Submodule 𝕜 (GowersSpace 𝕜)).subtypeL
  have hsingle : ∀ (k r_start P_cur : ℕ),
      ∃ (Q_cur r_next : ℕ) (z_cur : GowersSpace 𝕜),
        (P_cur ≤ Q_cur ∧ r_start < r_next) ∧
        ((z_cur ∈ Submodule.span 𝕜 (Set.range y_seq) ∧ ‖z_cur‖ = 1) ∧
          ∀ n, n ∉ Finset.Icc P_cur Q_cur → seqVal z_cur n = 0) ∧
        ‖coordProj (Finset.Icc P_cur Q_cur : Set ℕ)ᶜ (S z_cur)‖ ≤
          (c / 16) * (1 / 2 : ℝ) ^ (k + 2) := by
    intro k r_start P_cur
    let r₀ : ℕ := max r_start P_cur
    have hP_le_p : P_cur ≤ p₀_seq r₀ :=
      le_trans (le_max_right r_start P_cur) (hp₀_mono.id_le r₀)
    obtain ⟨u_top, hu_span, hu_norm, hu_supp, hu_tail⟩ :=
      exists_tail_vanishing_combination S_top P_cur
        (p := fun t : Fin (P_cur + 1) ↦ p₀_seq (r₀ + t.1))
        (q := fun t : Fin (P_cur + 1) ↦ q₀_seq (r₀ + t.1))
        (fun t ↦ (hpq₀ _).1)
        (fun t₁ t₂ hlt ↦ lt_of_lt_of_le (hpq₀ _).2 (hp₀_mono.monotone (by omega)))
        (fun t ↦ ⟨y_seq (r₀ + t.1), Submodule.mem_top⟩)
        (fun t ↦ hy_norm _)
        (fun t n hn ↦ hy_supp _ n hn)
    let z_cur : GowersSpace 𝕜 := (u_top : GowersSpace 𝕜)
    have hz_span : z_cur ∈ Submodule.span 𝕜 (Set.range y_seq) := by
      have hmem : ∀ w ∈ Submodule.span 𝕜
          (Set.range fun t : Fin (P_cur + 1) ↦
            (⟨y_seq (r₀ + t.1), Submodule.mem_top⟩ : (⊤ : Submodule 𝕜 (GowersSpace 𝕜)))),
          (w : GowersSpace 𝕜) ∈ Submodule.span 𝕜 (Set.range y_seq) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨t, rfl⟩ := hv
          exact Submodule.subset_span ⟨r₀ + t.1, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add v₁ v₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
        | smul a v _ ih => exact Submodule.smul_mem _ a ih
      exact hmem u_top hu_span
    obtain ⟨Q_tail, hQ_tail⟩ :=
      exists_tail_coordProj_lt (S z_cur) (by positivity : 0 < (c / 16) * (1 / 2 : ℝ) ^ (k + 2))
    let b_raw : ℕ := q₀_seq (r₀ + P_cur)
    let Q_cur : ℕ := max b_raw Q_tail
    have hP_le_Q : P_cur ≤ Q_cur :=
      le_trans hP_le_p
        (le_trans (hp₀_mono.monotone (Nat.le_add_right r₀ P_cur))
          (le_trans (hpq₀ _).1 (le_max_left _ _)))
    have hz_supp : ∀ n, n ∉ Finset.Icc P_cur Q_cur → seqVal z_cur n = 0 := by
      intro n hn
      refine hu_supp n fun hm ↦ hn ?_
      have hm' := Finset.mem_Icc.mp hm
      have hp0_eq : p₀_seq (r₀ + 0) = p₀_seq r₀ := by simp
      rw [hp0_eq] at hm'
      exact Finset.mem_Icc.mpr
        ⟨le_trans hP_le_p hm'.1, le_trans hm'.2 (le_max_left b_raw Q_tail)⟩
    have hcompl_le :
        ‖coordProj (Finset.Icc P_cur Q_cur : Set ℕ)ᶜ (S z_cur)‖ ≤
          ‖coordProj (Set.Ici Q_tail) (S z_cur)‖ := by
      refine norm_le_of_coord_norm_le fun n ↦ ?_
      rw [seqVal_coordProj, seqVal_coordProj, seqRestrict_apply, seqRestrict_apply]
      by_cases hn_icc : n ∈ (Finset.Icc P_cur Q_cur : Set ℕ)ᶜ
      · simp only [hn_icc, ↓reduceIte]
        have hnot_mem : n ∉ Finset.Icc P_cur Q_cur :=
          fun h ↦ hn_icc (Finset.mem_coe.mpr h)
        by_cases hlt_P : n < P_cur
        · have hz0 : seqVal (S z_cur) n = 0 := hu_tail n hlt_P
          rw [hz0]
          split_ifs
          · exact le_rfl
          · exact le_rfl
        · have hgt_Q : Q_cur < n := by
            by_contra hle_Q
            exact hnot_mem (Finset.mem_Icc.mpr ⟨le_of_not_gt hlt_P, le_of_not_gt hle_Q⟩)
          have hn_ici : n ∈ Set.Ici Q_tail :=
            le_trans (le_max_right b_raw Q_tail) hgt_Q.le
          simp only [hn_ici, ↓reduceIte]
          exact le_rfl
      · simp only [hn_icc, ↓reduceIte, norm_zero]
        exact norm_nonneg _
    exact ⟨Q_cur, r₀ + P_cur + 1, z_cur,
      ⟨hP_le_Q, lt_of_le_of_lt (le_max_left r_start P_cur) (by omega)⟩,
      ⟨⟨hz_span, hu_norm⟩, hz_supp⟩, hcompl_le.trans hQ_tail.le⟩
  let stepRec (k r_start P_cur : ℕ) :=
    let hex := hsingle k r_start P_cur
    (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)
  let state : ℕ → (ℕ × ℕ) :=
    Nat.rec (0, 0) fun k st ↦
      let cur := stepRec k st.1 st.2
      (cur.2.1, cur.1 + 1)
  let P_min : ℕ → ℕ := fun k ↦ (state k).2
  let Q_max : ℕ → ℕ := fun k ↦ (stepRec k (state k).1 (state k).2).1
  let z : ℕ → GowersSpace 𝕜 := fun k ↦ (stepRec k (state k).1 (state k).2).2.2
  have hspec_k (k : ℕ) := (hsingle k (state k).1 (state k).2).choose_spec.choose_spec.choose_spec
  exact ⟨P_min, Q_max, z,
    fun k ↦ ⟨(hspec_k k).1.1, Nat.lt_succ_self (Q_max k)⟩,
    ⟨fun k ↦ (hspec_k k).2.1.1, fun k ↦ (hspec_k k).2.1.2⟩,
    fun k ↦ (hspec_k k).2.2⟩

/-- Every continuous `𝕜`-linear operator on `GowersSpace 𝕜` is a bounded diagonal coordinate
multiplier plus a strictly singular perturbation. -/
theorem exists_diagCLM_sub_isStrictlySingular {𝕜 : Type*} [RCLike 𝕜]
    (T : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜) :
    ∃ (d : ℕ → 𝕜) (C : ℝ) (hd : ∀ n : ℕ, ‖d n‖ ≤ C),
      (T - diagCLM d C hd).IsStrictlySingular := by
  classical
  let d : ℕ → 𝕜 := fun n ↦ seqVal (T (gowersBasis 𝕜 n)) n
  have hd : ∀ n : ℕ, ‖d n‖ ≤ ‖T‖ := by
    intro n
    have hn1 : ‖gowersBasis 𝕜 n‖ = 1 :=
      GeneralSchauderBasis.isNormalized_iff.mp isNormalized_gowersBasis n
    calc ‖seqVal (T (gowersBasis 𝕜 n)) n‖
        ≤ ‖T (gowersBasis 𝕜 n)‖ := coord_norm_le_norm _ n
      _ ≤ ‖T‖ * ‖gowersBasis 𝕜 n‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [hn1, mul_one]
  refine ⟨d, ‖T‖, hd, ?_⟩
  let S : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 := T - diagCLM d ‖T‖ hd
  have hdiag : ∀ n : ℕ, seqVal (S (gowersBasis 𝕜 n)) n = 0 := by
    intro n
    dsimp [S, d]
    rw [sub_apply, seqVal_sub, seqVal_diagCLM, gowersBasis_apply,
      seqVal_basisVec, Pi.single_eq_same, mul_one, sub_self]
  rw [ContinuousLinearMap.isStrictlySingular_iff]
  intro M _ hM_inf ⟨c, hc, hS_low⟩
  obtain ⟨p₀_seq, q₀_seq, y_seq, hpq₀, ⟨hy_norm, hy_supp⟩, hy_span_low⟩ :=
    exists_block_span_norm_ge hM_inf S hc hS_low
  obtain ⟨P_min, Q_max, z, hPQ_z, ⟨hz_span_norm, hz_supp⟩, hz_compl⟩ :=
    exists_almost_invariant_block_seq hpq₀ hy_norm hy_supp S hc
  have hP_mono : StrictMono P_min :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (hPQ_z k).1 (hPQ_z k).2
  have hQ_mono : StrictMono Q_max :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (hPQ_z k).2 (hPQ_z (k + 1)).1
  let S_top : (⊤ : Submodule 𝕜 (GowersSpace 𝕜)) →L[𝕜] GowersSpace 𝕜 :=
    S.comp (⊤ : Submodule 𝕜 (GowersSpace 𝕜)).subtypeL
  refine not_exists_disjoint_stepGenerator S_top (by positivity : 0 < c / 32) fun p₀ N hN ↦ ?_
  obtain ⟨R, x₀, hx₀_span, hx₀_avg, hx₀_norm, hx₀_supp⟩ :=
    exists_l1_avg_in_block_span N hN
      (fun k ↦ P_min (p₀ + k)) (fun k ↦ Q_max (p₀ + k))
      (fun k ↦ (hPQ_z (p₀ + k)).1) (fun k ↦ (hPQ_z (p₀ + k)).2)
      (fun k ↦ z (p₀ + k)) (fun k ↦ (hz_span_norm (p₀ + k)).2)
      (fun k n hn ↦ hz_supp (p₀ + k) n hn)
  let I : Finset ℕ := Finset.Icc (P_min p₀) (Q_max (p₀ + R))
  have hx₀_y_span : x₀ ∈ Submodule.span 𝕜 (Set.range y_seq) := by
    refine Submodule.span_le.mpr ?_ hx₀_span
    rintro _ ⟨k, rfl⟩
    exact (hz_span_norm (p₀ + k)).1
  have hSx₀_ge : c / 2 ≤ ‖S x₀‖ := by
    have hlow := hy_span_low x₀ hx₀_y_span
    rwa [hx₀_norm, mul_one] at hlow
  have hcompl_x₀ : ‖coordProj (I : Set ℕ)ᶜ (S x₀)‖ ≤ c / 32 := by
    obtain ⟨β, hβ_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx₀_span
    change ∑ k ∈ β.support, β k • z (p₀ + k) = x₀ at hβ_eq
    have hproj_k : ∀ k : ℕ,
        coordProj (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ) x₀ =
          β k • z (p₀ + k) := by
      intro k
      rw [← hβ_eq]
      ext n
      rw [seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
      by_cases hn_k : n ∈ (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ)
      · have hn_k' : n ∈ Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) := Finset.mem_coe.mp hn_k
        simp only [hn_k, ↓reduceIte]
        by_cases hk_supp : k ∈ β.support
        · rw [Finset.sum_eq_single k]
          · intro s _ hsk
            rw [seqVal_smul, hz_supp (p₀ + s) n ?_, mul_zero]
            intro hns
            have h1 := Finset.mem_Icc.mp hn_k'
            have h2 := Finset.mem_Icc.mp hns
            rcases lt_or_gt_of_ne hsk with hlt | hgt
            · have hQP : Q_max (p₀ + s) < P_min (p₀ + k) :=
                lt_of_lt_of_le (hPQ_z (p₀ + s)).2
                  (hP_mono.monotone (a := p₀ + s + 1) (by omega))
              omega
            · have hQP : Q_max (p₀ + k) < P_min (p₀ + s) :=
                lt_of_lt_of_le (hPQ_z (p₀ + k)).2
                  (hP_mono.monotone (a := p₀ + k + 1) (by omega))
              omega
          · intro hnot
            exact absurd hk_supp hnot
        · rw [Finsupp.notMem_support_iff.mp hk_supp, zero_smul, seqVal_zero]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hsk : s ≠ k := fun h ↦ hk_supp (h ▸ hs)
          rw [seqVal_smul, hz_supp (p₀ + s) n ?_, mul_zero]
          intro hns
          have h1 := Finset.mem_Icc.mp hn_k'
          have h2 := Finset.mem_Icc.mp hns
          rcases lt_or_gt_of_ne hsk with hlt | hgt
          · have hQP : Q_max (p₀ + s) < P_min (p₀ + k) :=
              lt_of_lt_of_le (hPQ_z (p₀ + s)).2
                (hP_mono.monotone (a := p₀ + s + 1) (by omega))
            omega
          · have hQP : Q_max (p₀ + k) < P_min (p₀ + s) :=
              lt_of_lt_of_le (hPQ_z (p₀ + k)).2
                (hP_mono.monotone (a := p₀ + k + 1) (by omega))
            omega
      · simp only [hn_k, ↓reduceIte]
        rw [seqVal_smul, hz_supp (p₀ + k) n (fun h ↦ hn_k (Finset.mem_coe.mpr h)), mul_zero]
    have hsupp_sub : β.support ⊆ Finset.range (R + 1) := by
      intro k hk
      by_contra hnot_lt
      have hRk : R < k := by
        have hge : R + 1 ≤ k := not_lt.mp (Finset.mem_range.not.mp hnot_lt)
        omega
      have hproj_zero :
          coordProj (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ) x₀ = 0 := by
        ext n
        rw [seqVal_coordProj, seqRestrict_apply, seqVal_zero]
        split_ifs with hn_k
        · refine hx₀_supp n fun hnI ↦ ?_
          have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hn_k)
          have h2 := Finset.mem_Icc.mp hnI
          have hQP : Q_max (p₀ + R) < P_min (p₀ + k) :=
            lt_of_lt_of_le (hPQ_z (p₀ + R)).2 (hP_mono.monotone (a := p₀ + R + 1) (by omega))
          omega
        · rfl
      rw [hproj_k k] at hproj_zero
      have hnorm0 := congrArg norm hproj_zero
      rw [norm_smul, (hz_span_norm (p₀ + k)).2, mul_one, norm_zero] at hnorm0
      exact (Finsupp.mem_support_iff.mp hk) (norm_eq_zero.mp hnorm0)
    have hx₀_sum : x₀ = ∑ k ∈ Finset.range (R + 1), β k • z (p₀ + k) := by
      rw [← hβ_eq]
      exact Finset.sum_subset hsupp_sub fun k _ hk_not ↦ by
        rw [Finsupp.notMem_support_iff.mp hk_not, zero_smul]
    have hβ_le1 : ∀ k : ℕ, ‖β k‖ ≤ 1 := by
      intro k
      calc ‖β k‖ = ‖β k • z (p₀ + k)‖ := by
            rw [norm_smul, (hz_span_norm (p₀ + k)).2, mul_one]
        _ = ‖coordProj (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ) x₀‖ := by
            rw [hproj_k k]
        _ ≤ ‖x₀‖ := norm_coordProj_le _ x₀
        _ = 1 := hx₀_norm
    rw [hx₀_sum, map_sum, map_sum]
    calc ‖∑ k ∈ Finset.range (R + 1), coordProj (I : Set ℕ)ᶜ (S (β k • z (p₀ + k)))‖
        ≤ ∑ k ∈ Finset.range (R + 1), ‖coordProj (I : Set ℕ)ᶜ (S (β k • z (p₀ + k)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (R + 1), (c / 16) * (1 / 2 : ℝ) ^ (k + 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [map_smul, map_smul, norm_smul]
          have hkR : k ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub_I :
              (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ) ⊆ (I : Set ℕ) := by
            intro n hn
            have hm := Finset.mem_Icc.mp (Finset.mem_coe.mp hn)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
              ⟨le_trans (hP_mono.monotone (Nat.le_add_right p₀ k)) hm.1,
                le_trans hm.2 (hQ_mono.monotone (by omega))⟩)
          have hcompl_sub :
              ‖coordProj (I : Set ℕ)ᶜ (S (z (p₀ + k)))‖ ≤
                ‖coordProj (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ)ᶜ
                  (S (z (p₀ + k)))‖ := by
            have hinter :
                (I : Set ℕ)ᶜ ∩
                  (Finset.Icc (P_min (p₀ + k)) (Q_max (p₀ + k)) : Set ℕ)ᶜ = (I : Set ℕ)ᶜ :=
              Set.inter_eq_left.mpr (Set.compl_subset_compl.mpr hsub_I)
            rw [← hinter, ← coordProj_coordProj]
            exact norm_coordProj_le _ _
          have hpow_le : (1 / 2 : ℝ) ^ (p₀ + k + 2) ≤ (1 / 2 : ℝ) ^ (k + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hterm_k : ‖coordProj (I : Set ℕ)ᶜ (S (z (p₀ + k)))‖ ≤
              (c / 16) * (1 / 2 : ℝ) ^ (k + 2) :=
            (hcompl_sub.trans (hz_compl (p₀ + k))).trans
              (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          calc ‖β k‖ * ‖coordProj (I : Set ℕ)ᶜ (S (z (p₀ + k)))‖
              ≤ 1 * ((c / 16) * (1 / 2 : ℝ) ^ (k + 2)) :=
                mul_le_mul (hβ_le1 k) hterm_k (norm_nonneg _) zero_le_one
            _ = (c / 16) * (1 / 2 : ℝ) ^ (k + 2) := one_mul _
      _ = (c / 16) * ∑ k ∈ Finset.range (R + 1), (1 / 2 : ℝ) ^ (k + 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (c / 16) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (sum_half_pow_succ_two (R + 1)) (by positivity)
      _ = c / 32 := by ring
  have hprojI_ge : c / 4 ≤ ‖coordProj (I : Set ℕ) (S x₀)‖ := by
    have hsplit : S x₀ = coordProj (I : Set ℕ) (S x₀) + coordProj (I : Set ℕ)ᶜ (S x₀) := by
      rw [← sub_coordProj_eq_coordProj_compl, add_sub_cancel]
    have htri : ‖S x₀‖ ≤ ‖coordProj (I : Set ℕ) (S x₀)‖ + ‖coordProj (I : Set ℕ)ᶜ (S x₀)‖ := by
      conv_lhs => rw [hsplit]
      exact norm_add_le _ _
    linarith
  obtain ⟨E, hE_pow, hE_off⟩ := exists_subset_offDiag_norm_ge S hdiag I hx₀_supp
  have hE_sub : E ⊆ I := Finset.mem_powerset.mp hE_pow
  let v_vec : GowersSpace 𝕜 := coordProj (E : Set ℕ) x₀
  have hoff_ge : c / 16 ≤ ‖coordProj ((I \ E : Finset ℕ) : Set ℕ) (S v_vec)‖ := by
    have h14 : c / 16 ≤ (1 / 4 : ℝ) * ‖coordProj (I : Set ℕ) (S x₀)‖ := by linarith
    exact h14.trans hE_off
  obtain ⟨φ₀, hφ₀, hpair_gt⟩ :=
    exists_validFunc_pairFunc_gt (coordProj ((I \ E : Finset ℕ) : Set ℕ) (S v_vec))
      (lt_of_lt_of_le (by linarith : c / 32 < c / 16) hoff_ge)
  let φ : PreFunc := .restrict (I \ E) φ₀
  let q : ℕ := Q_max (p₀ + R)
  have hp₀_le_P : p₀ ≤ P_min p₀ := hP_mono.id_le p₀
  have hp₀_le_q : p₀ ≤ q :=
    le_trans hp₀_le_P
      (le_trans (hP_mono.monotone (Nat.le_add_right p₀ R)) (hPQ_z (p₀ + R)).1)
  have hI_sub : I ⊆ Finset.Icc p₀ q := fun n hn ↦ by
    have hm := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans hp₀_le_P hm.1, hm.2⟩
  refine ⟨p₀, q, q, ⟨v_vec, Submodule.mem_top⟩, φ, ⟨le_rfl, hp₀_le_q, le_rfl⟩,
    ⟨hx₀_avg.coordProj (E : Set ℕ), IsValidFunc.restrict (I \ E) φ₀ hφ₀,
      (suppFunc_restrict_subset (I \ E) φ₀).trans (Finset.sdiff_subset.trans hI_sub)⟩,
    ⟨?_, ?_, ?_⟩⟩
  · intro n hn
    dsimp [v_vec]
    rw [seqVal_coordProj, seqRestrict_apply]
    split_ifs with hnE
    · exact hx₀_supp n fun hnI ↦ hn (hI_sub hnI)
    · rfl
  · intro n hn
    have hn_sdiff : n ∈ I \ E := suppFunc_restrict_subset (I \ E) φ₀ hn
    have hn_notE : n ∉ (E : Set ℕ) :=
      fun h ↦ (Finset.mem_sdiff.mp hn_sdiff).2 (Finset.mem_coe.mp h)
    dsimp [v_vec]
    rw [seqVal_coordProj, seqRestrict_apply]
    simp only [hn_notE, ↓reduceIte]
  · dsimp [φ, S_top]
    rw [pairFunc_restrict]
    exact hpair_gt.le

/-! ### Section 2: Fredholm Index Rigidity and Hyperplane Non-Isomorphism -/

private theorem isStrictlySingular_of_finite_range {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {L : X →L[𝕜] Y} (hfin : Module.Finite 𝕜 L.range) :
    L.IsStrictlySingular := by
  rw [ContinuousLinearMap.isStrictlySingular_iff]
  intro M _ hM_inf ⟨c, hc, hbd⟩
  have : FiniteDimensional 𝕜 L.range := hfin
  let f : M →ₗ[𝕜] L.range :=
    LinearMap.codRestrict L.range (L.toLinearMap.comp M.subtype) fun m ↦ ⟨m.1, rfl⟩
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have hLm : L m.1 = 0 := congrArg Subtype.val hm
    have hle := hbd m
    rw [hLm, norm_zero] at hle
    have hm0 : ‖m‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact norm_le_zero_iff.mp hm0
  exact hM_inf (Module.Finite.of_injective f hf_inj)

private theorem isStrictlySingular_diag_comp_coordProj_finset {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (d : ℕ → 𝕜) (C : ℝ) (hd : ∀ n : ℕ, ‖d n‖ ≤ C)
    (F : Finset ℕ) (A : X →L[𝕜] GowersSpace 𝕜) :
    ((diagCLM d C hd).comp ((coordProj (F : Set ℕ)).comp A)).IsStrictlySingular := by
  refine isStrictlySingular_of_finite_range ?_
  let S_F : Submodule 𝕜 (GowersSpace 𝕜) := Submodule.span 𝕜 ((gowersBasis 𝕜) '' (F : Set ℕ))
  have hSF_fin : Module.Finite 𝕜 S_F :=
    Module.Finite.span_of_finite 𝕜 (F.finite_toSet.image (gowersBasis 𝕜))
  have : FiniteDimensional 𝕜 S_F := hSF_fin
  have hsub : ((diagCLM d C hd).comp ((coordProj (F : Set ℕ)).comp A)).range ≤ S_F := by
    rintro _ ⟨x, rfl⟩
    have heq : (diagCLM d C hd) (coordProj (F : Set ℕ) (A x)) =
        ∑ j ∈ F, (d j * seqVal (A x) j) • gowersBasis 𝕜 j := by
      ext n
      classical
      rw [seqVal_diagCLM, seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
      by_cases hnF : n ∈ (F : Set ℕ)
      · have hnF' : n ∈ F := Finset.mem_coe.mp hnF
        simp only [hnF, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hjn
          rw [seqVal_smul, gowersBasis_apply, seqVal_basisVec,
            Pi.single_eq_of_ne (Ne.symm hjn), mul_zero]
        · intro hnot
          exact absurd hnF' hnot
      · simp only [hnF, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnj : n ≠ j := fun h ↦ hnF (Finset.mem_coe.mpr (h ▸ hj))
        rw [seqVal_smul, gowersBasis_apply, seqVal_basisVec, Pi.single_eq_of_ne hnj, mul_zero]
    change (diagCLM d C hd) (coordProj (F : Set ℕ) (A x)) ∈ S_F
    rw [heq]
    exact Submodule.sum_mem S_F fun j hj ↦
      S_F.smul_mem _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

private theorem exists_tail_lower_bound_diag {𝕜 : Type*} [RCLike 𝕜]
    {T : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜} {c_T : ℝ} (hc_T : 0 < c_T)
    (hT_low : ∀ x : GowersSpace 𝕜, c_T * ‖x‖ ≤ ‖T x‖)
    {d : ℕ → 𝕜} {C : ℝ} {hd : ∀ n : ℕ, ‖d n‖ ≤ C}
    (hS_ss : (T - diagCLM d C hd).IsStrictlySingular) :
    ∃ (N₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N₀, δ ≤ ‖d n‖ := by
  classical
  by_contra hno
  push Not at hno
  have hstep : ∀ (r m_prev : ℕ), ∃ n : ℕ, m_prev < n ∧ ‖d n‖ < (1 / 2 : ℝ) ^ r := by
    intro r m_prev
    obtain ⟨n, hn_ge, hn_lt⟩ := hno (m_prev + 1) ((1 / 2 : ℝ) ^ r) (by positivity)
    exact ⟨n, hn_ge, hn_lt⟩
  let n_rec : ℕ → ℕ :=
    Nat.rec (hno 0 1 zero_lt_one).choose fun r prev ↦ (hstep (r + 1) prev).choose
  have hn_lt : ∀ r : ℕ, n_rec r < n_rec (r + 1) := fun r ↦ (hstep (r + 1) (n_rec r)).choose_spec.1
  have hd_small : ∀ r : ℕ, ‖d (n_rec r)‖ ≤ (1 / 2 : ℝ) ^ r := by
    intro r
    cases r with
    | zero =>
      have h0_eq : n_rec 0 = (hno 0 1 zero_lt_one).choose := rfl
      rw [h0_eq, pow_zero]
      exact (hno 0 1 zero_lt_one).choose_spec.2.le
    | succ t =>
      exact (hstep (t + 1) (n_rec t)).choose_spec.2.le
  have hn_mono : StrictMono n_rec := strictMono_nat_of_lt_succ hn_lt
  have hrange_inf : (Set.range n_rec).Infinite := Set.infinite_range_of_injective hn_mono.injective
  let M : Submodule 𝕜 (GowersSpace 𝕜) := (gowersBasis 𝕜).basisSpan (Set.range n_rec)
  have hM_inf : ¬ Module.Finite 𝕜 M :=
    (gowersBasis 𝕜).not_moduleFinite_basisSpan_of_infinite hrange_inf
  let D_M : M →L[𝕜] GowersSpace 𝕜 := (diagCLM d C hd).comp M.subtypeL
  let D_approx (R : ℕ) : M →L[𝕜] GowersSpace 𝕜 :=
    (diagCLM d C hd).comp ((coordProj (((Finset.range R).image n_rec : Finset ℕ) : Set ℕ)).comp
      M.subtypeL)
  have happrox_ss : ∀ R : ℕ, (D_approx R).IsStrictlySingular := fun R ↦
    isStrictlySingular_diag_comp_coordProj_finset d C hd ((Finset.range R).image n_rec) M.subtypeL
  have hnorm_diff : ∀ R : ℕ, ‖D_approx R - D_M‖ ≤ (1 / 2 : ℝ) ^ R := by
    intro R
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hx_span : coordProj (Set.range n_rec) (x : GowersSpace 𝕜) = (x : GowersSpace 𝕜) :=
      (mem_basisSpan_iff_coordProj_eq (Set.range n_rec) (x : GowersSpace 𝕜)).mp x.2
    calc ‖(D_approx R - D_M) x‖
        ≤ ‖algebraMap ℝ 𝕜 ((1 / 2 : ℝ) ^ R) • (x : GowersSpace 𝕜)‖ := by
          refine norm_le_of_coord_norm_le fun m ↦ ?_
          rw [sub_apply, seqVal_sub, seqVal_smul]
          dsimp [D_approx, D_M]
          rw [seqVal_diagCLM, seqVal_diagCLM, seqVal_coordProj, seqRestrict_apply]
          by_cases hm_im : m ∈ (((Finset.range R).image n_rec : Finset ℕ) : Set ℕ)
          · simp only [hm_im, ↓reduceIte, sub_self, norm_zero]
            exact norm_nonneg _
          · simp only [hm_im, ↓reduceIte, mul_zero, zero_sub, norm_neg]
            by_cases hm_range : m ∈ Set.range n_rec
            · obtain ⟨r, rfl⟩ := hm_range
              have hr_ge : R ≤ r := by
                by_contra hlt_R
                exact hm_im (Finset.mem_coe.mpr
                  (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (not_le.mp hlt_R), rfl⟩))
              have hpow_r : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ R :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_ge
              rw [norm_mul, norm_mul, norm_algebraMap', Real.norm_eq_abs,
                abs_of_nonneg (by positivity)]
              exact mul_le_mul ((hd_small r).trans hpow_r) le_rfl (norm_nonneg _) (by positivity)
            · have hxm0 : seqVal (x : GowersSpace 𝕜) m = 0 := by
                rw [← hx_span, seqVal_coordProj, seqRestrict_apply]
                simp only [hm_range, ↓reduceIte]
              simp only [hxm0, mul_zero, norm_zero, le_rfl]
      _ = (1 / 2 : ℝ) ^ R * ‖x‖ := by
          rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rfl
  have htend : Tendsto D_approx atTop (𝓝 D_M) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let R₀ : ℕ := Nat.ceil (1 / ε) + 1
    refine ⟨R₀, fun r hr ↦ ?_⟩
    rw [dist_eq_norm]
    have hpow_lt : (1 / 2 : ℝ) ^ R₀ < ε := by
      have h1 : 1 / ε < (R₀ : ℝ) := by
        have hc_le : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        have hcast : (R₀ : ℝ) = (Nat.ceil (1 / ε) : ℝ) + 1 := by
          dsimp [R₀]
          push_cast
          rfl
        linarith
      have h2 : (R₀ : ℝ) < (2 : ℝ) ^ R₀ := by
        exact_mod_cast Nat.lt_two_pow_self (n := R₀)
      have h3 : 1 / ε < (2 : ℝ) ^ R₀ := h1.trans h2
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ R₀ := by positivity
      have hinv : ((2 : ℝ) ^ R₀)⁻¹ < ε := by
        rw [inv_eq_one_div, div_lt_iff₀ h2pos]
        have hmul := (div_lt_iff₀ hε).mp h3
        linarith
      simpa [one_div, inv_pow] using hinv
    exact ((hnorm_diff r).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)).trans_lt hpow_lt
  have hDM_ss : D_M.IsStrictlySingular :=
    ContinuousLinearMap.isClosed_setOf_isStrictlySingular.mem_of_tendsto htend
      (Eventually.of_forall happrox_ss)
  have hSM_ss : ((T - diagCLM d C hd).comp M.subtypeL).IsStrictlySingular :=
    hS_ss.comp_clm M.subtypeL
  have hTM_eq : T.comp M.subtypeL = D_M + (T - diagCLM d C hd).comp M.subtypeL := by
    ext x
    simp [D_M]
  have hTM_ss : (T.comp M.subtypeL).IsStrictlySingular := by
    rw [hTM_eq]
    exact hDM_ss.add hSM_ss
  have htop_inf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 M) :=
    fun _ ↦ hM_inf (Module.Finite.equiv Submodule.topEquiv)
  exact (ContinuousLinearMap.isStrictlySingular_iff (T.comp M.subtypeL)).mp hTM_ss
    ⊤ isClosed_univ htop_inf ⟨c_T, hc_T, fun x ↦ hT_low (x : M).1⟩

/-- Hyperplane and proper-subspace rigidity of `GowersSpace 𝕜`: no proper closed `𝕜`-submodule
`W ≠ ⊤` of `GowersSpace 𝕜` is topologically `𝕜`-linearly isomorphic to `GowersSpace 𝕜`. -/
theorem isEmpty_continuousLinearEquiv_of_isClosed_ne_top {𝕜 : Type*} [RCLike 𝕜]
    {W : Submodule 𝕜 (GowersSpace 𝕜)} (_hW_closed : IsClosed (W : Set (GowersSpace 𝕜)))
    (hW_ne : W ≠ ⊤) :
    IsEmpty (W ≃L[𝕜] GowersSpace 𝕜) := by
  refine ⟨fun e ↦ ?_⟩
  classical
  let T : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 :=
    W.subtypeL.comp (e.symm : GowersSpace 𝕜 →L[𝕜] W)
  have hT_inj : Function.Injective T := Subtype.val_injective.comp e.symm.injective
  have hT_range : T.range = W := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e.symm x).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [T]⟩
  let c_T : ℝ := (‖(e : W →L[𝕜] GowersSpace 𝕜)‖ + 1)⁻¹
  have hc_T : 0 < c_T := by positivity
  have hT_low : ∀ x : GowersSpace 𝕜, c_T * ‖x‖ ≤ ‖T x‖ := by
    intro x
    have hx_le : ‖x‖ ≤ (‖(e : W →L[𝕜] GowersSpace 𝕜)‖ + 1) * ‖T x‖ := by
      calc ‖x‖ = ‖e (e.symm x)‖ := by rw [e.apply_symm_apply]
        _ ≤ ‖(e : W →L[𝕜] GowersSpace 𝕜)‖ * ‖e.symm x‖ :=
            (e : W →L[𝕜] GowersSpace 𝕜).le_opNorm _
        _ ≤ (‖(e : W →L[𝕜] GowersSpace 𝕜)‖ + 1) * ‖e.symm x‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (‖(e : W →L[𝕜] GowersSpace 𝕜)‖ + 1) * ‖T x‖ := rfl
    dsimp [c_T]
    rwa [inv_mul_le_iff₀ (by positivity)]
  obtain ⟨d, C, hd, hS_ss⟩ := exists_diagCLM_sub_isStrictlySingular T
  obtain ⟨N₀, δ, hδ, hd_tail⟩ := exists_tail_lower_bound_diag hc_T hT_low hS_ss
  let d' : ℕ → 𝕜 := fun n ↦ if n < N₀ then 1 else d n
  let C' : ℝ := max C 1
  have hd' : ∀ n : ℕ, ‖d' n‖ ≤ C' := by
    intro n
    dsimp [d', C']
    split_ifs
    · rw [norm_one]
      exact le_max_right C 1
    · exact (hd n).trans (le_max_left C 1)
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hd'_ge : ∀ n : ℕ, δ' ≤ ‖d' n‖ := by
    intro n
    dsimp [d', δ']
    split_ifs with hn
    · rw [norm_one]
      exact min_le_right δ 1
    · exact (min_le_left δ 1).trans (hd_tail n (le_of_not_gt hn))
  have hd'_ne : ∀ n : ℕ, d' n ≠ 0 :=
    fun n h0 ↦ (lt_of_lt_of_le hδ' (hd'_ge n)).ne' (by rw [h0, norm_zero])
  have hd'_inv : ∀ n : ℕ, ‖(d' n)⁻¹‖ ≤ δ'⁻¹ := by
    intro n
    rw [norm_inv]
    exact inv_anti₀ hδ' (hd'_ge n)
  let D' : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 := diagCLM d' C' hd'
  let D'_inv : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 := diagCLM (fun n ↦ (d' n)⁻¹) δ'⁻¹ hd'_inv
  have hleft : LeftInverse D'_inv D' := by
    intro x
    ext n
    rw [seqVal_diagCLM, seqVal_diagCLM, ← mul_assoc, inv_mul_cancel₀ (hd'_ne n), one_mul]
  have hright : RightInverse D'_inv D' := by
    intro x
    ext n
    rw [seqVal_diagCLM, seqVal_diagCLM, ← mul_assoc, mul_inv_cancel₀ (hd'_ne n), one_mul]
  let D_equiv : GowersSpace 𝕜 ≃L[𝕜] GowersSpace 𝕜 :=
    ContinuousLinearEquiv.equivOfInverse D' D'_inv hleft hright
  have hD'_coe : (D_equiv : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜) = D' := rfl
  have hD'_fred : D'.IsFredholm := hD'_coe ▸ D_equiv.isFredholm
  have hD'_idx : D'.index = 0 := by
    rw [← hD'_coe]
    exact D_equiv.index_eq_zero
  let idG : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 := ContinuousLinearMap.id 𝕜 (GowersSpace 𝕜)
  have hdiff_eq : diagCLM d C hd - D' =
      (diagCLM (fun n ↦ d n - d' n) (C + C') (fun n ↦
        (norm_sub_le (d n) (d' n)).trans (add_le_add (hd n) (hd' n)))).comp
        ((coordProj (Finset.range N₀ : Set ℕ)).comp idG) := by
    ext x n
    rw [sub_apply, seqVal_sub, seqVal_diagCLM, seqVal_diagCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      seqVal_diagCLM, seqVal_coordProj, seqRestrict_apply]
    dsimp [idG]
    by_cases hn : n < N₀
    · have hn_mem : n ∈ (Finset.range N₀ : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr hn)
      simp only [hn_mem, ↓reduceIte]
      ring
    · have hn_not : n ∉ (Finset.range N₀ : Set ℕ) :=
        fun h ↦ hn (Finset.mem_range.mp (Finset.mem_coe.mp h))
      simp only [hn_not, ↓reduceIte, mul_zero]
      dsimp [d']
      simp [hn]
  have hdiff_ss : (diagCLM d C hd - D').IsStrictlySingular := by
    rw [hdiff_eq]
    exact isStrictlySingular_diag_comp_coordProj_finset _ _ _ (Finset.range N₀) idG
  let K : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 :=
    (diagCLM d C hd - D') + (T - diagCLM d C hd)
  have hK_iness : K.IsInessential := (hdiff_ss.add hS_ss).isInessential
  have hT_decomp : D' + K = T := by
    dsimp [K]
    ext x
    simp only [add_apply, sub_apply]
    abel_nf
  have hT_fred : T.IsFredholm := by
    rw [← hT_decomp]
    exact hD'_fred.add_of_isInessential hK_iness
  have hT_idx : T.index = 0 := by
    rw [← hT_decomp, ContinuousLinearMap.index_add_of_isInessential hD'_fred hK_iness, hD'_idx]
  have : FiniteDimensional 𝕜 (GowersSpace 𝕜 ⧸ T.range) := hT_fred.finite_coker
  have hbij : Function.Bijective T :=
    T.bijective_of_injective_of_index_eq_zero hT_inj hT_idx
  exact hW_ne (hT_range ▸ LinearMap.range_eq_top.mpr hbij.2)

/-- Complete proof of Gowers' (1994) tight-by-support unconditional hyperplane theorem in the
universe of `𝕜`. -/
theorem gowers_exists_tightBySupport_hyperplane_proved.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G) (_ : CompleteSpace G)
      (b : UnconditionalSchauderBasis ℕ 𝕜 G),
      b.IsNormalized ∧ b.IsTightBySupport ∧
        ∀ W : Submodule 𝕜 G, IsClosed (W : Set G) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] G) :=
  ⟨GowersSpace 𝕜, instNormedAddCommGroupGowersSpace 𝕜, instNormedSpaceGowersSpace 𝕜,
    instCompleteSpaceGowersSpace 𝕜, gowersBasis 𝕜, isNormalized_gowersBasis,
    isTightBySupport_gowersBasis, fun _ hW_closed hW_ne ↦
      isEmpty_continuousLinearEquiv_of_isClosed_ne_top hW_closed hW_ne⟩

end RigidityProofs

end PaperLib.GowersTight
