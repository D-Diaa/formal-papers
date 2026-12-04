module

public import PaperLib.Probability.FunctionalLimit.BrokenLine
public import PaperLib.Probability.FunctionalLimit.MartingaleFCLT.Basic

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Tightness and Continuous Grid Approximation for Rescaled Martingales

Establishes compact-interval path tightness
(`PaperLib.ProbabilityTheory.tightness_rescaledMartingale_Icc`)
and continuous piecewise-linear grid interpolation estimates
(`PaperLib.ProbabilityTheory.gridInterpIcc`) for rescaled discrete-time martingales via truncated
martingale differences and the stopped-QV bounded-jump quartic maximal inequality.

## Main declarations

* `PaperLib.ProbabilityTheory.gridInterpIcc`,
  `PaperLib.ProbabilityTheory.gridInterpIcc_apply_zero`,
  `PaperLib.ProbabilityTheory.dist_gridInterpIcc_le`: piecewise-linear grid interpolation on
  `[0, N]` and uniform cell-excursion bound.
* `PaperLib.ProbabilityTheory.tightness_rescaledMartingale_Icc`: uniform modulus-of-continuity tail
  bound on `[0, N]` (`1 ≤ N`) for `rescaledMartingalePath (V n) M τ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix Nat NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Continuous Piecewise-Linear Grid Interpolation on `[0, N]` -/

section Helpers

/-- Continuous piecewise-linear interpolation on `[0, N]` of `x 0, ..., x m` (`1 ≤ m`, `1 ≤ N`)
at grid nodes `(j : ℝ) * N / m`. -/
@[expose] noncomputable def gridInterpIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N m : ℕ) (x : ℕ → E) : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E) :=
  let Δ (j : ℕ) : E := x (j + 1) - x j
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) ↦
      x 0 + brokenLine m Δ ⟨if (N : ℝ) = 0 then 0 else (t.1 : ℝ) / (N : ℝ), by
        split_ifs with hN0
        · simp
        · exact unitInterval.div_mem t.1.coe_nonneg (Nat.cast_nonneg N)
            (by exact_mod_cast t.2.2)⟩) := by
    refine continuous_const.add ((brokenLine m Δ).continuous.comp (Continuous.subtype_mk ?_ _))
    split_ifs <;> fun_prop
  ⟨_, hcont⟩

lemma gridInterpIcc_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N m : ℕ) (x : ℕ → E) (t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :
    gridInterpIcc N m x t =
      x 0 + brokenLine m (fun j ↦ x (j + 1) - x j)
        ⟨if (N : ℝ) = 0 then 0 else (t.1 : ℝ) / (N : ℝ), by
          split_ifs with hN0
          · simp
          · exact unitInterval.div_mem t.1.coe_nonneg (Nat.cast_nonneg N)
              (by exact_mod_cast t.2.2)⟩ := rfl

lemma gridInterpIcc_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N m : ℕ} (hN : 1 ≤ N) (x : ℕ → E) :
    gridInterpIcc N m x ⟨0, ⟨le_rfl, Nat.cast_nonneg N⟩⟩ = x 0 := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  dsimp only [gridInterpIcc, ContinuousMap.coe_mk]
  have h0 : (⟨if (N : ℝ) = 0 then 0 else ((0 : ℝ≥0) : ℝ) / (N : ℝ), by
      split_ifs <;> simp⟩ : unitInterval) = 0 := by
    ext; simp
  rw [h0, brokenLine_apply_zero, add_zero]

lemma dist_gridInterpIcc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (x : ℕ → E) (t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :
    ∃ j < m,
      dist (gridInterpIcc N m x t) (x j) ≤ dist (x (j + 1)) (x j) ∧
        (j : ℝ) * (N : ℝ) / m ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ ((j : ℝ) + 1) * (N : ℝ) / m := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let s : unitInterval := ⟨(t.1 : ℝ) / (N : ℝ),
    unitInterval.div_mem t.1.coe_nonneg (Nat.cast_nonneg N) (by exact_mod_cast t.2.2)⟩
  let q : ℕ := min (m - 1) ⌊(m : ℝ) * (s : ℝ)⌋₊
  have hq_lt : q < m := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hm zero_lt_one)
  have hs_lo : (q : ℝ) / m ≤ (s : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right _ _))
      hm_pos.le) ?_
    exact (div_le_iff₀ hm_pos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
  have hs_hi : (s : ℝ) ≤ ((q : ℝ) + 1) / m := by
    rcases le_or_gt (m - 1) ⌊(m : ℝ) * (s : ℝ)⌋₊ with hle | hlt
    · have hq_eq : q = m - 1 := min_eq_left hle
      rw [hq_eq, show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm,
        div_self hm_pos.ne']
      exact s.2.2
    · have hq_eq : q = ⌊(m : ℝ) * (s : ℝ)⌋₊ := min_eq_right hlt.le
      rw [hq_eq]
      exact (le_div_iff₀ hm_pos).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)
  let Δ (j : ℕ) : E := x (j + 1) - x j
  have hsum (k : ℕ) : x 0 + ∑ i ∈ Finset.range k, Δ i = x k := by
    rw [Finset.sum_range_sub x k, add_sub_cancel]
  have haff := brokenLine_eq_affine_on_subinterval hq_lt Δ hs_lo hs_hi
  have h0 : 0 ≤ (m : ℝ) * (s : ℝ) - q := by
    linarith [(div_le_iff₀ hm_pos).mp hs_lo]
  have h1 : (m : ℝ) * (s : ℝ) - q ≤ 1 := by
    linarith [(le_div_iff₀ hm_pos).mp hs_hi]
  have hval : gridInterpIcc N m x t = x q + ((m : ℝ) * (s : ℝ) - q) • (x (q + 1) - x q) := by
    dsimp only [gridInterpIcc, ContinuousMap.coe_mk]
    have hpt : (⟨if (N : ℝ) = 0 then 0 else (t.1 : ℝ) / (N : ℝ), by
        split_ifs with h0'
        · exact absurd h0' hN0
        · exact s.2⟩ : unitInterval) = s := by
      ext; simp [s, hN0]
    rw [hpt, haff, ← add_assoc, hsum q]
  refine ⟨q, hq_lt, ?_, ?_, ?_⟩
  · rw [hval, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · calc (q : ℝ) * (N : ℝ) / m = ((q : ℝ) / m) * (N : ℝ) := by ring
      _ ≤ (s : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hs_lo hN_pos.le
      _ = (t.1 : ℝ) := by dsimp [s]; field_simp [hN0]
  · calc (t.1 : ℝ) = (s : ℝ) * (N : ℝ) := by dsimp [s]; field_simp [hN0]
      _ ≤ (((q : ℝ) + 1) / m) * (N : ℝ) := mul_le_mul_of_nonneg_right hs_hi hN_pos.le
      _ = ((q : ℝ) + 1) * (N : ℝ) / m := by ring

end Helpers

/-! ### 2. Compact-Interval Path Tightness and Continuous Approximation -/

section Tightness

private lemma condExp_sub_condExp_sq_le' {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {Y : Ω₀ → ℝ}
    (hY : MemLp Y 2 μ) :
    μ[fun ω ↦ (Y ω - μ[Y | m] ω) ^ 2 | m] ≤ᵐ[μ] μ[fun ω ↦ Y ω ^ 2 | m] := by
  let mY : Ω₀ → ℝ := μ[Y | m]
  have hmY2 : MemLp mY 2 μ := hY.condExp one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hmY_sq : Integrable (fun ω ↦ mY ω ^ 2) μ := hmY2.integrable_sq
  have hprod : Integrable (fun ω ↦ mY ω * Y ω) μ := hmY2.integrable_mul hY
  have hpull : μ[fun ω ↦ mY ω * Y ω | m] =ᵐ[μ] fun ω ↦ mY ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      (hY.integrable one_le_two)).trans (.of_forall fun ω ↦ by simp [mY, sq])
  have hself : μ[fun ω ↦ mY ω ^ 2 | m] = fun ω ↦ mY ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hmY_sq
  have hsub_eq : (fun ω ↦ (Y ω - mY ω) ^ 2) =
      ((fun ω ↦ Y ω ^ 2) - (2 : ℝ) • fun ω ↦ mY ω * Y ω) + fun ω ↦ mY ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub_eq]
  filter_upwards [condExp_add (hY2.sub (hprod.smul (2 : ℝ))) hmY_sq m,
    condExp_sub hY2 (hprod.smul (2 : ℝ)) m,
    condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ mY ω * Y ω) m, hpull] with ω ha hs hsm hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm hp
  rw [ha, hs, hsm, hp, hself]
  nlinarith [sq_nonneg (mY ω)]

private lemma martingale_diff_coord_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (hM_mart : Martingale M ℱ P) (k : ℕ) (a : Fin d) :
    P[fun ω ↦ M (k + 1) ω a - M k ω a | ℱ k] =ᵐ[P] 0 := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
  have hp : P[fun ω ↦ proj (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[P]
      fun ω ↦ proj (P[fun ω' ↦ M (k + 1) ω' - M k ω' | ℱ k] ω) :=
    (proj.comp_condExp_comm ((hM_L2 k).integrable one_le_two)).symm
  have hdiff_zero : P[fun ω' ↦ M (k + 1) ω' - M k ω' | ℱ k] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hM_mart.integrable (k + 1)) (hM_mart.integrable k) (ℱ k)
    have hself : P[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM_mart.stronglyAdapted k) (hM_mart.integrable k)
    have heq : (fun ω' ↦ M (k + 1) ω' - M k ω') = M (k + 1) - M k := rfl
    filter_upwards [h1, hM_mart.condExp_ae_eq (Nat.le_succ k)] with ω ha hm
    simp only [Pi.zero_apply]; rw [heq, ha]; simp only [Pi.sub_apply]; rw [hm, hself, sub_self]
  filter_upwards [hp, hdiff_zero] with ω h1 h2
  simpa [proj] using h1.trans (congrArg proj h2)

private lemma condExp_mulVec_coord_sq_le_diag {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (A : Matrix (Fin d) (Fin d) ℝ) (m₁ m₂ : ℕ) (hm : m₁ ≤ m₂) (a : Fin d) :
    ∀ᵐ ω ∂P,
      ∑ k ∈ Finset.Ico m₁ m₂,
        (P[fun ω' ↦ (WithLp.toLp 2 (A.mulVec (M (k + 1) ω' - M k ω').ofLp) a) ^ 2 | ℱ k]) ω =
          (A * predictableQuadVarMatrix M ℱ P m₂ ω * Aᵀ) a a -
            (A * predictableQuadVarMatrix M ℱ P m₁ ω * Aᵀ) a a := by
  have hterm (k : Fin m₂) : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ (WithLp.toLp 2 (A.mulVec (M (k.1 + 1) ω' - M k.1 ω').ofLp) a) ^ 2 |
          ℱ k.1]) ω =
        ∑ i : Fin d, ∑ j : Fin d, A a i * A a j *
          (P[fun ω' ↦ (M (k.1 + 1) ω' i - M k.1 ω' i) *
            (M (k.1 + 1) ω' j - M k.1 ω' j) | ℱ k.1]) ω := by
    have hprod_int (i j : Fin d) :
        Integrable (fun ω' ↦ (M (k.1 + 1) ω' i - M k.1 ω' i) *
          (M (k.1 + 1) ω' j - M k.1 ω' j)) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hM_L2 k.1)).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hM_L2 k.1))
    have hsq_eq :
        (fun ω' ↦ (WithLp.toLp 2 (A.mulVec (M (k.1 + 1) ω' - M k.1 ω').ofLp) a) ^ 2) =
          ∑ p : Fin d × Fin d, (A a p.1 * A a p.2) • fun ω' ↦
            (M (k.1 + 1) ω' p.1 - M k.1 ω' p.1) * (M (k.1 + 1) ω' p.2 - M k.1 ω' p.2) := by
      ext ω'
      simp only [Matrix.mulVec, dotProduct, PiLp.sub_apply, sq, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum := condExp_finsetSum (μ := P) (m := ℱ k.1) (s := Finset.univ)
      (f := fun p : Fin d × Fin d ↦ (A a p.1 * A a p.2) • fun ω' ↦
        (M (k.1 + 1) ω' p.1 - M k.1 ω' p.1) * (M (k.1 + 1) ω' p.2 - M k.1 ω' p.2))
      fun p _ ↦ (hprod_int p.1 p.2).const_mul _
    have hsm (p : Fin d × Fin d) :
        P[(A a p.1 * A a p.2) • fun ω' ↦ (M (k.1 + 1) ω' p.1 - M k.1 ω' p.1) *
            (M (k.1 + 1) ω' p.2 - M k.1 ω' p.2) | ℱ k.1] =ᵐ[P]
          fun ω ↦ A a p.1 * A a p.2 *
            (P[fun ω' ↦ (M (k.1 + 1) ω' p.1 - M k.1 ω' p.1) *
              (M (k.1 + 1) ω' p.2 - M k.1 ω' p.2) | ℱ k.1]) ω :=
      (condExp_smul (E := ℝ) (A a p.1 * A a p.2) _ (ℱ k.1)).mono fun ω hω ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hsum, eventually_all.mpr hsm] with ω h1 h2
    rw [hsq_eq, h1, Finset.sum_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h2 (i, j)
  filter_upwards [eventually_all.mpr hterm] with ω hω
  have hsum_ω : ∑ k ∈ Finset.Ico m₁ m₂,
        (P[fun ω' ↦ (WithLp.toLp 2 (A.mulVec (M (k + 1) ω' - M k ω').ofLp) a) ^ 2 | ℱ k]) ω =
      ∑ k ∈ Finset.Ico m₁ m₂, ∑ i : Fin d, ∑ j : Fin d, A a i * A a j *
        (P[fun ω' ↦ (M (k + 1) ω' i - M k ω' i) *
          (M (k + 1) ω' j - M k ω' j) | ℱ k]) ω :=
    Finset.sum_congr rfl fun k hk ↦ hω ⟨k, (Finset.mem_Ico.mp hk).2⟩
  rw [hsum_ω]
  have hQ (m : ℕ) : (A * predictableQuadVarMatrix M ℱ P m ω * Aᵀ) a a =
      ∑ k ∈ Finset.range m, ∑ i : Fin d, ∑ j : Fin d, A a i * A a j *
        (P[fun ω' ↦ (M (k + 1) ω' i - M k ω' i) *
          (M (k + 1) ω' j - M k ω' j) | ℱ k]) ω := by
    let c (k : ℕ) (i j : Fin d) : ℝ :=
      (P[fun ω' ↦ (M (k + 1) ω' i - M k ω' i) * (M (k + 1) ω' j - M k ω' j) | ℱ k]) ω
    change (A * predictableQuadVarMatrix M ℱ P m ω * Aᵀ) a a =
      ∑ k ∈ Finset.range m, ∑ i : Fin d, ∑ j : Fin d, A a i * A a j * c k i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, predictableQuadVarMatrix_apply]
    have h_inner (i j : Fin d) :
        A a i * (∑ k ∈ Finset.range m, c k i j) * A a j =
          ∑ k ∈ Finset.range m, A a i * A a j * c k i j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h_mid (j : Fin d) :
        (∑ i : Fin d, A a i * (∑ k ∈ Finset.range m, c k i j) * A a j) =
          ∑ k ∈ Finset.range m, ∑ i : Fin d, A a i * A a j * c k i j := by
      simp_rw [h_inner]; exact Finset.sum_comm
    calc (∑ j : Fin d, (∑ i : Fin d, A a i * (∑ k ∈ Finset.range m, c k i j)) * A a j)
        = ∑ j : Fin d, ∑ k ∈ Finset.range m, ∑ i : Fin d, A a i * A a j * c k i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, h_mid j]
      _ = ∑ k ∈ Finset.range m, ∑ j : Fin d, ∑ i : Fin d, A a i * A a j * c k i j :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.range m, ∑ i : Fin d, ∑ j : Fin d, A a i * A a j * c k i j :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  rw [hQ m₂, hQ m₁, ← Finset.sum_Ico_eq_sub _ hm]

private lemma condExp_mulVec_coord_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (hM_mart : Martingale M ℱ P) (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (a : Fin d) :
    P[fun ω ↦ WithLp.toLp 2 (A.mulVec (M (k + 1) ω - M k ω).ofLp) a | ℱ k] =ᵐ[P] 0 := by
  let f (i : Fin d) : Ω → ℝ := A a i • fun ω ↦ M (k + 1) ω i - M k ω i
  have heq : (fun ω ↦ WithLp.toLp 2 (A.mulVec (M (k + 1) ω - M k ω).ofLp) a) =
      ∑ i : Fin d, f i := by
    ext ω; simp [f, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hf_int (i : Fin d) : Integrable (f i) P :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hM_L2 k)).integrable one_le_two).const_mul _
  have hsum := condExp_finsetSum (μ := P) (m := ℱ k) (s := Finset.univ) (f := f) fun i _ ↦ hf_int i
  have hsm (i : Fin d) : P[f i | ℱ k] =ᵐ[P] 0 :=
    (condExp_smul (E := ℝ) (A a i) _ (ℱ k)).trans
      ((martingale_diff_coord_condExp_zero hM_L2 hM_mart k i).mono fun ω hω ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hω ⊢; simp [hω])
  filter_upwards [hsum, eventually_all.mpr hsm] with ω h1 h2
  rw [heq, h1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ h2 i

/-- Block excursion tail bound in `ℝ^d` combining truncation at level `ε`, stopped-QV quartic
maximal inequality (`measureReal_exists_le_abs_sum_ge_le_of_bdd_jump`), and the Markov/Chebyshev
bound on the large-jump remainder. -/
private lemma measureReal_block_excursion_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (hM_mart : Martingale M ℱ P)
    (A : Matrix (Fin d) (Fin d) ℝ) {ε B η δ_lind : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hη : 0 < η) (hδ : 0 < δ_lind)
    (m₁ m₂ : ℕ) (hm : m₁ ≤ m₂) :
    P.real {ω | ∃ r ∈ Set.Icc m₁ m₂,
        η ≤ ‖WithLp.toLp 2 (A.mulVec (M r ω - M m₁ ω).ofLp)‖} ≤
      (d : ℝ) * (4 * (32 * B ^ 2 + 3 * (2 * ε) ^ 2 * B) /
          (η / (2 * (√(d : ℝ) + 1))) ^ 4) +
        (d : ℝ) * (4 * δ_lind / (η / (2 * (√(d : ℝ) + 1))) ^ 2) +
        (d : ℝ) * P.real {ω | ∃ a : Fin d,
          B < (A * predictableQuadVarMatrix M ℱ P m₂ ω * Aᵀ) a a -
            (A * predictableQuadVarMatrix M ℱ P m₁ ω * Aᵀ) a a} +
        (d : ℝ) * P.real {ω | δ_lind ≤ condLindebergSum M ℱ P A m₂ ε ω} := by
  by_cases hd0 : d = 0
  · subst hd0
    have hemp : {ω | ∃ r ∈ Set.Icc m₁ m₂,
        η ≤ ‖WithLp.toLp 2 (A.mulVec (M r ω - M m₁ ω).ofLp)‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro r _; rw [PiLp.norm_eq_of_L2]; simp [hη.not_ge]
    rw [hemp, measureReal_empty]; positivity
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let η' : ℝ := η / (2 * (√(d : ℝ) + 1))
  have hη' : 0 < η' := by positivity
  let Δ (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (A.mulVec (M (k + 1) ω - M k ω).ofLp)
  have hΔ_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (Δ k) := by
    have hdiff : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ M (k + 1) ω - M k ω) :=
      (hM_mart.stronglyAdapted (k + 1)).sub
        ((hM_mart.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k)))
    change StronglyMeasurable[ℱ (k + 1)]
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A ∘ fun ω ↦ M (k + 1) ω - M k ω)
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).continuous.comp_stronglyMeasurable hdiff
  have hΔ_mem (k : ℕ) : MemLp (Δ k) 2 P := by
    change MemLp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A ∘ fun ω ↦ M (k + 1) ω - M k ω) 2 P
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).comp_memLp' (hM_L2 k)
  let E_qv : Set Ω := {ω | ∃ a : Fin d,
    B < (A * predictableQuadVarMatrix M ℱ P m₂ ω * Aᵀ) a a -
      (A * predictableQuadVarMatrix M ℱ P m₁ ω * Aᵀ) a a}
  let E_lind : Set Ω := {ω | δ_lind ≤ condLindebergSum M ℱ P A m₂ ε ω}
  have hsub_union :
      {ω | ∃ r ∈ Set.Icc m₁ m₂, η ≤ ‖WithLp.toLp 2 (A.mulVec (M r ω - M m₁ ω).ofLp)‖} ⊆
        ⋃ a : Fin d, {ω | ∃ j ≤ m₂ - m₁,
          2 * η' ≤ |∑ k ∈ Finset.range j, Δ (m₁ + k) ω a|} := by
    rintro ω ⟨r, ⟨hr1, hr2⟩, hnorm⟩
    have htele : WithLp.toLp 2 (A.mulVec (M r ω - M m₁ ω).ofLp) =
        ∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω := by
      have hvec : (M r ω - M m₁ ω).ofLp =
          ∑ k ∈ Finset.range (r - m₁), (M (m₁ + k + 1) ω - M (m₁ + k) ω).ofLp := by
        ext i; simp only [PiLp.sub_apply, Finset.sum_apply]
        have h := Finset.sum_range_sub (fun k ↦ M (m₁ + k) ω i) (r - m₁)
        have heq_sum : ∑ x ∈ Finset.range (r - m₁), ((M (m₁ + x + 1) ω).ofLp i -
              (M (m₁ + x) ω).ofLp i) =
            ∑ x ∈ Finset.range (r - m₁), ((M (m₁ + (x + 1)) ω).ofLp i -
              (M (m₁ + x) ω).ofLp i) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_assoc]
        rw [heq_sum]
        simpa [Nat.add_sub_of_le hr1] using h.symm
      refine PiLp.ext fun a ↦ ?_
      simp only [Δ, hvec, Matrix.mulVec_sum, Finset.sum_apply]
      have h_rhs : (∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω) a =
          ∑ k ∈ Finset.range (r - m₁), (Δ (m₁ + k) ω) a := by
        change (WithLp.ofLp (∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω)) a = _
        rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [h_rhs]
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hsq : ∑ a : Fin d, ‖(∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω) a‖ ^ 2 ≤
        (d : ℝ) * (2 * η') ^ 2 := by
      calc ∑ a : Fin d, ‖(∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω) a‖ ^ 2
          ≤ ∑ _ : Fin d, (2 * η') ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have ha_eq : (∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω) a =
                ∑ k ∈ Finset.range (r - m₁), (Δ (m₁ + k) ω) a := by
              change (WithLp.ofLp (∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω)) a = _
              rw [WithLp.ofLp_sum, Finset.sum_apply]
            rw [ha_eq, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hnot a (r - m₁) (Nat.sub_le_sub_right hr2 m₁)).le 2
        _ = (d : ℝ) * (2 * η') ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle_norm : ‖WithLp.toLp 2 (A.mulVec (M r ω - M m₁ ω).ofLp)‖ ≤
        √(d : ℝ) * (2 * η') := by
      rw [htele, PiLp.norm_eq_of_L2]
      calc √(∑ a : Fin d, ‖(∑ k ∈ Finset.range (r - m₁), Δ (m₁ + k) ω) a‖ ^ 2)
          ≤ √((d : ℝ) * (2 * η') ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(d : ℝ) * (2 * η') := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    have hlt : √(d : ℝ) * (2 * η') < η := by
      have hpos_den : 0 < √(d : ℝ) + 1 := by positivity
      dsimp only [η']
      calc √(d : ℝ) * (2 * (η / (2 * (√(d : ℝ) + 1))))
          = η * (√(d : ℝ) / (√(d : ℝ) + 1)) := by field_simp [hpos_den.ne']
        _ < η := mul_lt_of_lt_one_right hη ((div_lt_one hpos_den).mpr (by linarith))
    exact (hle_norm.trans_lt hlt).not_ge hnorm
  have hcoord (a : Fin d) :
      P.real {ω | ∃ j ≤ m₂ - m₁, 2 * η' ≤ |∑ k ∈ Finset.range j, Δ (m₁ + k) ω a|} ≤
        4 * (32 * B ^ 2 + 3 * (2 * ε) ^ 2 * B) / η' ^ 4 +
          4 * δ_lind / η' ^ 2 + P.real E_qv + P.real E_lind := by
    let ℱ' : Filtration ℕ mΩ :=
      ⟨fun k ↦ ℱ (m₁ + k), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij m₁), fun k ↦ ℱ.le _⟩
    let u (k : ℕ) (ω : Ω) : ℝ :=
      {ω' | ‖Δ (m₁ + k) ω'‖ ≤ ε}.indicator (fun ω' ↦ Δ (m₁ + k) ω' a) ω
    let r_big (k : ℕ) (ω : Ω) : ℝ :=
      {ω' | ε < ‖Δ (m₁ + k) ω'‖}.indicator (fun ω' ↦ Δ (m₁ + k) ω' a) ω
    let X_tr (k : ℕ) (ω : Ω) : ℝ := u k ω - (P[u k | ℱ' k]) ω
    let r_tr (k : ℕ) (ω : Ω) : ℝ := Δ (m₁ + k) ω a - X_tr k ω
    have hΔa_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (fun ω ↦ Δ (m₁ + k) ω a) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_stronglyMeasurable (hΔ_sm (m₁ + k))
    have hΔa_mem (k : ℕ) : MemLp (fun ω ↦ Δ (m₁ + k) ω a) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hΔ_mem (m₁ + k))
    have hu_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (u k) := by
      refine (hΔa_sm k).indicator ?_
      have hsm_norm : StronglyMeasurable[ℱ' (k + 1)] (fun ω ↦ ‖Δ (m₁ + k) ω‖) :=
        continuous_norm.comp_stronglyMeasurable (hΔ_sm (m₁ + k))
      exact hsm_norm.measurable measurableSet_Iic
    have hr_big_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (r_big k) := by
      refine (hΔa_sm k).indicator ?_
      exact (continuous_norm.comp_stronglyMeasurable (hΔ_sm (m₁ + k))).measurable measurableSet_Ioi
    have hu_mem (k : ℕ) : MemLp (u k) 2 P :=
      (hΔa_mem k).mono ((hu_sm k).mono (ℱ'.le (k + 1))).aestronglyMeasurable
        (.of_forall fun ω ↦ norm_indicator_le_norm_self _ _)
    have hr_big_mem (k : ℕ) : MemLp (r_big k) 2 P :=
      (hΔa_mem k).mono ((hr_big_sm k).mono (ℱ'.le (k + 1))).aestronglyMeasurable
        (.of_forall fun ω ↦ norm_indicator_le_norm_self _ _)
    have hX_tr_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (X_tr k) :=
      (hu_sm k).sub (stronglyMeasurable_condExp.mono (ℱ'.mono (Nat.le_succ k)))
    have hX_tr_cond (k : ℕ) : P[X_tr k | ℱ' k] =ᵐ[P] 0 := by
      have hsub_eq : X_tr k = u k - P[u k | ℱ' k] := rfl
      have h1 := condExp_sub ((hu_mem k).integrable one_le_two)
        (integrable_condExp (f := u k) (m := ℱ' k)) (ℱ' k)
      filter_upwards [h1, condExp_condExp_of_le (μ := P) (f := u k) le_rfl (ℱ'.le k)]
        with ω ha hc
      rw [hsub_eq]; simp only [Pi.sub_apply, Pi.zero_apply] at ha hc ⊢; rw [ha, hc, sub_self]
    have hX_tr_bdd (k : ℕ) : ∀ᵐ ω ∂P, |X_tr k ω| ≤ 2 * ε := by
      have hub (ω : Ω) : |u k ω| ≤ ε := by
        by_cases hω : ‖Δ (m₁ + k) ω‖ ≤ ε
        · simp only [u, Set.mem_ofPred_eq, hω, Set.indicator_of_mem]
          have hle : |Δ (m₁ + k) ω a| ≤ ‖Δ (m₁ + k) ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δ (m₁ + k) ω) a
          exact hle.trans hω
        · simp [u, hω, hε.le]
      filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ' k) (.of_forall hub)] with ω hω
      calc |X_tr k ω| ≤ |u k ω| + |P[u k | ℱ' k] ω| := abs_sub _ _
        _ ≤ ε + ε := add_le_add (hub ω) hω
        _ = 2 * ε := by ring
    have hr_tr_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (r_tr k) :=
      (hΔa_sm k).sub (hX_tr_sm k)
    have hr_tr_cond (k : ℕ) : P[r_tr k | ℱ' k] =ᵐ[P] 0 := by
      have hsub_eq : r_tr k = (fun ω ↦ Δ (m₁ + k) ω a) - X_tr k := rfl
      have hX_mem : MemLp (X_tr k) 2 P :=
        (hu_mem k).sub ((hu_mem k).condExp (m := ℱ' k) one_le_two)
      have h1 := condExp_sub ((hΔa_mem k).integrable one_le_two) (hX_mem.integrable one_le_two)
        (ℱ' k)
      filter_upwards [h1, condExp_mulVec_coord_condExp_zero hM_L2 hM_mart A (m₁ + k) a,
        hX_tr_cond k] with ω ha hΔ0 hX0
      rw [hsub_eq]; simp only [Pi.sub_apply, Pi.zero_apply] at ha hΔ0 hX0 ⊢
      rw [ha, hΔ0, hX0, sub_zero]
    have hr_tr_ae (k : ℕ) : r_tr k =ᵐ[P] fun ω ↦ r_big k ω - (P[r_big k | ℱ' k]) ω := by
      have hur : (fun ω ↦ Δ (m₁ + k) ω a) = u k + r_big k := by
        ext ω; dsimp only [u, r_big, Pi.add_apply]
        by_cases hω : ‖Δ (m₁ + k) ω‖ ≤ ε
        · simp [hω, not_lt.mpr hω]
        · simp [hω, lt_of_not_ge hω]
      have hadd := condExp_add ((hu_mem k).integrable one_le_two)
        ((hr_big_mem k).integrable one_le_two) (ℱ' k)
      rw [← hur] at hadd
      filter_upwards [condExp_mulVec_coord_condExp_zero hM_L2 hM_mart A (m₁ + k) a, hadd]
        with ω h0 ha
      have hsum_0 : (P[u k | ℱ' k]) ω + (P[r_big k | ℱ' k]) ω = 0 := by
        simpa only [Pi.add_apply, Pi.zero_apply] using ha.symm.trans h0
      dsimp only [r_tr, X_tr]
      rw [congrFun hur ω]; dsimp only [Pi.add_apply]; linarith
    let N_len : ℕ := m₂ - m₁
    let w_tr (k : ℕ) (ω : Ω) : ℝ := max 0 ((P[fun ω' ↦ X_tr k ω' ^ 2 | ℱ' k]) ω)
    have hw_tr_sm (k : ℕ) : StronglyMeasurable[ℱ' k] (w_tr k) :=
      (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
    have hw_tr_ae (k : ℕ) : w_tr k =ᵐ[P] P[fun ω' ↦ X_tr k ω' ^ 2 | ℱ' k] :=
      (condExp_nonneg (μ := P) (m := ℱ' k) (.of_forall fun _ ↦ sq_nonneg _)).mono
        fun _ hω ↦ max_eq_right hω
    let H (k : ℕ) (ω : Ω) : ℝ :=
      if ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B then 1 else 0
    have hH_sm (k : ℕ) : StronglyMeasurable[ℱ' k] (H k) := by
      have hs : MeasurableSet[ℱ' k] {ω | ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B} :=
        (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
          (hw_tr_sm i).mono (ℱ'.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).measurable
          measurableSet_Iic
      have heq : H k = {ω | ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B}.indicator (fun _ ↦ 1) := by
        ext ω; by_cases hω : ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B <;> simp [H, hω]
      rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ' k) _ _).indicator hs
    have hH_abs (k : ℕ) (ω : Ω) : |H k ω| ≤ 1 := by
      by_cases hω : ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B <;> simp [H, hω]
    have hH_sq (k : ℕ) (ω : Ω) : H k ω ^ 2 = H k ω := by
      by_cases hω : ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B <;> simp [H, hω]
    let X_stop (k : ℕ) (ω : Ω) : ℝ := H k ω * X_tr k ω
    have hX_stop_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (X_stop k) :=
      ((hH_sm k).mono (ℱ'.mono (Nat.le_succ k))).mul (hX_tr_sm k)
    have hX_stop_mem (k : ℕ) : MemLp (X_stop k) 2 P := by
      refine MemLp.mono' (((hu_mem k).sub ((hu_mem k).condExp (m := ℱ' k) one_le_two)).norm)
        ((hX_stop_sm k).mono (ℱ'.le (k + 1))).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      change |H k ω * X_tr k ω| ≤ |X_tr k ω|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hH_abs k ω)
    have hX_stop_cond (k : ℕ) : P[X_stop k | ℱ' k] =ᵐ[P] 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hH_sm k)
        ((hX_stop_mem k).integrable one_le_two)
        (((hu_mem k).sub ((hu_mem k).condExp (m := ℱ' k) one_le_two)).integrable one_le_two)
      change P[H k * X_tr k | ℱ' k] =ᵐ[P] 0
      filter_upwards [hp, hX_tr_cond k] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have hX_stop_bdd (k : ℕ) : ∀ᵐ ω ∂P, |X_stop k ω| ≤ 2 * ε := by
      filter_upwards [hX_tr_bdd k] with ω hω
      rw [abs_mul]
      exact (mul_le_mul (hH_abs k ω) hω (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have hX_stop_V_bdd :
        ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N_len, (P[fun ω' ↦ X_stop k ω' ^ 2 | ℱ' k]) ω ≤ B := by
      have hterm_sq (k : Fin N_len) :
          P[fun ω' ↦ X_stop k.1 ω' ^ 2 | ℱ' k.1] =ᵐ[P] fun ω ↦ H k.1 ω * w_tr k.1 ω := by
        let f : Ω → ℝ := fun ω' ↦ H k.1 ω' ^ 2
        let g : Ω → ℝ := fun ω' ↦ X_tr k.1 ω' ^ 2
        have hf_sm : StronglyMeasurable[ℱ' k.1] f := (hH_sm k.1).pow 2
        have hg_int : Integrable g P :=
          ((hu_mem k.1).sub ((hu_mem k.1).condExp (m := ℱ' k.1) one_le_two)).integrable_sq
        have hHX2_int : Integrable (f * g) P := by
          refine hg_int.mono'
            ((hf_sm.mono (ℱ'.le k.1)).mul
              (((hX_tr_sm k.1).pow 2).mono (ℱ'.le (k.1 + 1)))).aestronglyMeasurable
            (.of_forall fun ω ↦ ?_)
          change ‖f ω * g ω‖ ≤ g ω
          rw [Real.norm_eq_abs, abs_mul]
          have hf_le : |f ω| ≤ 1 := by
            dsimp only [f]; rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (hH_abs k.1 ω)
          have hg_nn : 0 ≤ g ω := sq_nonneg _
          rw [abs_of_nonneg hg_nn]
          exact mul_le_of_le_one_left hg_nn hf_le
        have heq1 : (fun ω' ↦ X_stop k.1 ω' ^ 2) = f * g := by
          ext ω'; simp [X_stop, mul_pow, f, g]
        have hp := condExp_mul_of_stronglyMeasurable_left hf_sm hHX2_int hg_int
        rw [heq1]
        filter_upwards [hp, hw_tr_ae k.1] with ω h1 h2
        simp only [Pi.mul_apply, f, g] at h1 ⊢
        rw [h1, hH_sq, h2]
      filter_upwards [eventually_all.mpr hterm_sq] with ω hω
      have hsum_ω : ∑ k ∈ Finset.range N_len, (P[fun ω' ↦ X_stop k ω' ^ 2 | ℱ' k]) ω =
          ∑ k ∈ Finset.range N_len, H k ω * w_tr k ω :=
        Finset.sum_congr rfl fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
      rw [hsum_ω]
      clear hterm_sq hω hsum_ω
      suffices hgen : ∀ m : ℕ, ∑ k ∈ Finset.range m, H k ω * w_tr k ω ≤ B from hgen N_len
      intro m; induction m with
      | zero => simp [hB]
      | succ m ih =>
        by_cases hlast : ∑ i ∈ Finset.range (m + 1), w_tr i ω ≤ B
        · refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hlast
          have hsub_le : ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B :=
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
              fun _ _ _ ↦ le_max_left _ _).trans hlast
          simp [H, hsub_le]
        · rw [Finset.sum_range_succ]
          have hHm0 : H m ω = 0 := by simp [H, hlast]
          rw [hHm0, zero_mul, add_zero]
          exact ih
    have hquartic := measureReal_exists_le_abs_sum_ge_le_of_bdd_jump (by positivity : 0 ≤ 2 * ε) hB
      hη' (fun k _ ↦ hX_stop_sm k) (fun k _ ↦ hX_stop_cond k) (fun k _ ↦ hX_stop_bdd k)
      hX_stop_V_bdd
    have hX_tr_V_le_qv : ∀ᵐ ω ∂P,
        ∑ k ∈ Finset.range N_len, w_tr k ω ≤
          (A * predictableQuadVarMatrix M ℱ P m₂ ω * Aᵀ) a a -
            (A * predictableQuadVarMatrix M ℱ P m₁ ω * Aᵀ) a a := by
      have hle_k (k : Fin N_len) :
          w_tr k.1 ≤ᵐ[P] P[fun ω' ↦ Δ (m₁ + k.1) ω' a ^ 2 | ℱ' k.1] := by
        have h1 : P[fun ω' ↦ u k.1 ω' ^ 2 | ℱ' k.1] ≤ᵐ[P]
            P[fun ω' ↦ Δ (m₁ + k.1) ω' a ^ 2 | ℱ' k.1] :=
          condExp_mono ((hu_mem k.1).integrable_sq) ((hΔa_mem k.1).integrable_sq)
            (.of_forall fun ω' ↦ by
              by_cases hω' : ‖Δ (m₁ + k.1) ω'‖ ≤ ε
              · simp [u, hω']
              · simp [u, hω', sq_nonneg])
        filter_upwards [hw_tr_ae k.1, condExp_sub_condExp_sq_le' (ℱ'.le k.1) (hu_mem k.1), h1]
          with ω hwa hsub hle
        exact hwa ▸ (hsub.trans hle)
      have hqv := condExp_mulVec_coord_sq_le_diag (ℱ := ℱ) hM_L2 A m₁ m₂ hm a
      filter_upwards [eventually_all.mpr hle_k, hqv] with ω hk hq
      have hsum1 : ∑ k ∈ Finset.range N_len, w_tr k ω ≤
          ∑ k ∈ Finset.range N_len, (P[fun ω' ↦ Δ (m₁ + k) ω' a ^ 2 | ℱ' k]) ω :=
        Finset.sum_le_sum fun k hk' ↦ hk ⟨k, Finset.mem_range.mp hk'⟩
      have hsum2 : ∑ k ∈ Finset.range N_len, (P[fun ω' ↦ Δ (m₁ + k) ω' a ^ 2 | ℱ' k]) ω =
          ∑ k ∈ Finset.Ico m₁ m₂, (P[fun ω' ↦ Δ k ω' a ^ 2 | ℱ k]) ω := by
        rw [Finset.sum_Ico_eq_sum_range]
      exact hsum1.trans (hsum2 ▸ hq).le
    let w_rem (k : ℕ) (ω : Ω) : ℝ := max 0 ((P[fun ω' ↦ r_tr k ω' ^ 2 | ℱ' k]) ω)
    have hw_rem_sm (k : ℕ) : StronglyMeasurable[ℱ' k] (w_rem k) :=
      (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
    have hw_rem_ae (k : ℕ) : w_rem k =ᵐ[P] P[fun ω' ↦ r_tr k ω' ^ 2 | ℱ' k] :=
      (condExp_nonneg (μ := P) (m := ℱ' k) (.of_forall fun _ ↦ sq_nonneg _)).mono
        fun _ hω ↦ max_eq_right hω
    have hr_rem_V_le_lind : ∀ᵐ ω ∂P,
        ∑ k ∈ Finset.range N_len, w_rem k ω ≤ condLindebergSum M ℱ P A m₂ ε ω := by
      have hle_k (k : Fin N_len) : w_rem k.1 ≤ᵐ[P]
          P[fun ω' ↦ ‖Δ (m₁ + k.1) ω'‖ ^ 2 *
            {ω'' | ε < ‖Δ (m₁ + k.1) ω''‖}.indicator (fun _ ↦ (1 : ℝ)) ω' | ℱ' k.1] := by
        have hsq_eq : P[fun ω' ↦ r_tr k.1 ω' ^ 2 | ℱ' k.1] =ᵐ[P]
            P[fun ω' ↦ (r_big k.1 ω' - (P[r_big k.1 | ℱ' k.1]) ω') ^ 2 | ℱ' k.1] :=
          condExp_congr_ae ((hr_tr_ae k.1).mono fun _ hω ↦ by dsimp only; rw [hω])
        have hr_sq : P[fun ω' ↦ r_big k.1 ω' ^ 2 | ℱ' k.1] ≤ᵐ[P]
            P[fun ω' ↦ ‖Δ (m₁ + k.1) ω'‖ ^ 2 *
              {ω'' | ε < ‖Δ (m₁ + k.1) ω''‖}.indicator (fun _ ↦ (1 : ℝ)) ω' | ℱ' k.1] := by
          have hΔa_sm_k : StronglyMeasurable (Δ (m₁ + k.1)) :=
            (hΔ_sm (m₁ + k.1)).mono (ℱ'.le (k.1 + 1))
          have hΔ_sq_int : Integrable (fun ω' ↦ ‖Δ (m₁ + k.1) ω'‖ ^ 2) P :=
            (memLp_two_iff_integrable_sq_norm hΔa_sm_k.aestronglyMeasurable).mp
              (hΔ_mem (m₁ + k.1))
          have hs_ind : MeasurableSet {ω'' | ε < ‖Δ (m₁ + k.1) ω''‖} :=
            stronglyMeasurable_const.measurableSet_lt hΔa_sm_k.norm
          have hdom_int : Integrable (fun ω' ↦ ‖Δ (m₁ + k.1) ω'‖ ^ 2 *
              {ω'' | ε < ‖Δ (m₁ + k.1) ω''‖}.indicator (fun _ ↦ (1 : ℝ)) ω') P := by
            refine hΔ_sq_int.mono'
              ((hΔa_sm_k.norm.pow 2).mul
                (stronglyMeasurable_const.indicator hs_ind)).aestronglyMeasurable
              (.of_forall fun ω' ↦ ?_)
            rw [Real.norm_eq_abs, Set.indicator_apply]
            split_ifs
            · simp only [mul_one]; exact le_of_eq (abs_of_nonneg (sq_nonneg _))
            · simp
          refine condExp_mono (hr_big_mem k.1).integrable_sq hdom_int (.of_forall fun ω' ↦ ?_)
          by_cases hω' : ε < ‖Δ (m₁ + k.1) ω'‖
          · simp only [r_big, Set.mem_ofPred_eq, hω', Set.indicator_of_mem, mul_one]
            rw [← sq_abs]
            have hle : |Δ (m₁ + k.1) ω' a| ≤ ‖Δ (m₁ + k.1) ω'‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δ (m₁ + k.1) ω') a
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          · simp [r_big, hω']
        filter_upwards [hw_rem_ae k.1, hsq_eq,
          condExp_sub_condExp_sq_le' (ℱ'.le k.1) (hr_big_mem k.1), hr_sq] with ω hwa hs hsub hle
        exact hwa ▸ hs ▸ (hsub.trans hle)
      filter_upwards [eventually_all.mpr hle_k,
        condLindebergSum_nonneg_ae M ℱ P A m₁ ε] with ω hk hnn1
      calc ∑ k ∈ Finset.range N_len, w_rem k ω
          ≤ ∑ k ∈ Finset.range N_len,
              (P[fun ω' ↦ ‖Δ (m₁ + k) ω'‖ ^ 2 *
                {ω'' | ε < ‖Δ (m₁ + k) ω''‖}.indicator (fun _ ↦ (1 : ℝ)) ω' | ℱ (m₁ + k)]) ω :=
            Finset.sum_le_sum fun k hk' ↦ hk ⟨k, Finset.mem_range.mp hk'⟩
        _ = ∑ k ∈ Finset.Ico m₁ m₂,
              (P[fun ω' ↦ ‖Δ k ω'‖ ^ 2 *
                {ω'' | ε < ‖Δ k ω''‖}.indicator (fun _ ↦ (1 : ℝ)) ω' | ℱ k]) ω := by
            rw [Finset.sum_Ico_eq_sum_range _ m₁ m₂]
        _ ≤ ∑ k ∈ Finset.range m₂,
              (P[fun ω' ↦ ‖Δ k ω'‖ ^ 2 *
                {ω'' | ε < ‖Δ k ω''‖}.indicator (fun _ ↦ (1 : ℝ)) ω' | ℱ k]) ω := by
            rw [← Finset.sum_range_add_sum_Ico _ hm]
            exact le_add_of_nonneg_left hnn1
        _ = condLindebergSum M ℱ P A m₂ ε ω := rfl
    let H_rem (k : ℕ) (ω : Ω) : ℝ :=
      if ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind then 1 else 0
    have hH_rem_sm (k : ℕ) : StronglyMeasurable[ℱ' k] (H_rem k) := by
      have hs : MeasurableSet[ℱ' k] {ω | ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind} :=
        (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
          (hw_rem_sm i).mono (ℱ'.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).measurable
          measurableSet_Iic
      have heq : H_rem k =
          {ω | ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind}.indicator (fun _ ↦ 1) := by
        ext ω; by_cases hω : ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind <;> simp [H_rem, hω]
      rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ' k) _ _).indicator hs
    have hH_rem_abs (k : ℕ) (ω : Ω) : |H_rem k ω| ≤ 1 := by
      by_cases hω : ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind <;> simp [H_rem, hω]
    have hH_rem_sq (k : ℕ) (ω : Ω) : H_rem k ω ^ 2 = H_rem k ω := by
      by_cases hω : ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind <;> simp [H_rem, hω]
    let r_stop (k : ℕ) (ω : Ω) : ℝ := H_rem k ω * r_tr k ω
    have hr_tr_mem (k : ℕ) : MemLp (r_tr k) 2 P :=
      (hΔa_mem k).sub ((hu_mem k).sub ((hu_mem k).condExp one_le_two))
    have hr_stop_sm (k : ℕ) : StronglyMeasurable[ℱ' (k + 1)] (r_stop k) :=
      ((hH_rem_sm k).mono (ℱ'.mono (Nat.le_succ k))).mul (hr_tr_sm k)
    have hr_stop_mem (k : ℕ) : MemLp (r_stop k) 2 P := by
      refine (hr_tr_mem k).mono ((hr_stop_sm k).mono (ℱ'.le (k + 1))).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      change |H_rem k ω * r_tr k ω| ≤ |r_tr k ω|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hH_rem_abs k ω)
    have hr_stop_cond (k : ℕ) : P[r_stop k | ℱ' k] =ᵐ[P] 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hH_rem_sm k)
        ((hr_stop_mem k).integrable one_le_two) ((hr_tr_mem k).integrable one_le_two)
      change P[H_rem k * r_tr k | ℱ' k] =ᵐ[P] 0
      filter_upwards [hp, hr_tr_cond k] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    let S_stop_rem (r : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range r, r_stop k ω
    have hS_stop_rem_mart : Martingale S_stop_rem ℱ' P := by
      refine ⟨fun r ↦ Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
          (hr_stop_sm k).mono (ℱ'.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))),
        fun i j hij ↦ ?_⟩
      have hsplit : S_stop_rem j = S_stop_rem i + fun ω ↦ ∑ k ∈ Finset.Ico i j, r_stop k ω := by
        ext ω; simp only [S_stop_rem, Pi.add_apply]; rw [Finset.sum_range_add_sum_Ico _ hij]
      rw [hsplit]
      have hIco_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Ico i j, r_stop k ω) P :=
        integrable_finsetSum _ fun k _ ↦ (hr_stop_mem k).integrable one_le_two
      have hIco_cond : P[fun ω ↦ ∑ k ∈ Finset.Ico i j, r_stop k ω | ℱ' i] =ᵐ[P] 0 := by
        have hterm : ∀ k : Finset.Ico i j, P[r_stop k.1 | ℱ' i] =ᵐ[P] 0 := fun k ↦
          (condExp_condExp_of_le (ℱ'.mono (Finset.mem_Ico.mp k.2).1) (ℱ'.le k.1)).symm.trans
            ((condExp_congr_ae (hr_stop_cond k.1)).trans (by rw [condExp_zero]))
        have heq : (fun ω ↦ ∑ k ∈ Finset.Ico i j, r_stop k ω) =
            ∑ k ∈ Finset.Ico i j, r_stop k := by ext ω; simp
        filter_upwards [condExp_finsetSum (μ := P) (m := ℱ' i) (s := Finset.Ico i j)
          (fun k _ ↦ (hr_stop_mem k).integrable one_le_two), eventually_all.mpr hterm] with ω h1 h2
        simp only [Pi.zero_apply]; rw [heq, h1, Finset.sum_apply]
        exact Finset.sum_eq_zero fun k hk ↦ h2 ⟨k, hk⟩
      have hself : P[S_stop_rem i | ℱ' i] = S_stop_rem i :=
        condExp_of_stronglyMeasurable (ℱ'.le i) (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
          (hr_stop_sm k).mono (ℱ'.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
          ((memLp_finsetSum _ fun k _ ↦ hr_stop_mem k).integrable one_le_two)
      have hS_int : Integrable (S_stop_rem i) P :=
        (memLp_finsetSum _ fun k _ ↦ hr_stop_mem k).integrable one_le_two
      filter_upwards [condExp_add hS_int hIco_int (ℱ' i), hIco_cond] with ω ha hc
      simp only [Pi.add_apply, Pi.zero_apply] at ha hc; rw [ha, hself, hc, add_zero]
    have hdoob_rem : P.real {ω | ∃ j ≤ N_len, η' ≤ |S_stop_rem j ω|} ≤ 4 * δ_lind / η' ^ 2 := by
      have hS_sq_int : ∫ ω, S_stop_rem N_len ω ^ 2 ∂P ≤ δ_lind := by
        let X_mda : ℕ → ℕ → Ω → ℝ := fun _ k ω ↦ if k < N_len then r_stop k ω else 0
        have hmda : IsMartingaleDiffArray X_mda (fun _ ↦ ℱ') (fun _ ↦ N_len) (fun _ ↦ P) :=
          isMartingaleDiffArray_iff.mpr fun _ k hk ↦ by
            have heq : X_mda 0 k = r_stop k := funext fun ω ↦ by simp [X_mda, hk]
            exact ⟨by simpa [X_mda, hk] using hr_stop_sm k,
              by simpa [X_mda, hk] using hr_stop_mem k,
              by simpa [X_mda, hk] using (hr_stop_mem k).integrable one_le_two,
              by rw [heq]; exact hr_stop_cond k⟩
        have hsum_eq : (fun ω ↦ S_stop_rem N_len ω ^ 2) =
            fun ω ↦ (∑ k ∈ Finset.range N_len, X_mda 0 k ω) ^ 2 := by
          ext ω; dsimp only [S_stop_rem]; congr 1
          exact Finset.sum_congr rfl fun k hk ↦ by
            simp only [X_mda, Finset.mem_range.mp hk, ↓reduceIte]
        rw [hsum_eq, hmda.integral_sum_sq_eq 0]
        simp_rw [rowPredictableQuadVar_def]
        have hterm_sq (k : Fin N_len) :
            P[fun ω' ↦ X_mda 0 k.1 ω' ^ 2 | ℱ' k.1] =ᵐ[P] fun ω ↦ H_rem k.1 ω * w_rem k.1 ω := by
          let f : Ω → ℝ := fun ω' ↦ H_rem k.1 ω' ^ 2
          let g : Ω → ℝ := fun ω' ↦ r_tr k.1 ω' ^ 2
          have hf_sm : StronglyMeasurable[ℱ' k.1] f := (hH_rem_sm k.1).pow 2
          have heq1 : (fun ω' ↦ X_mda 0 k.1 ω' ^ 2) = f * g := by
            ext ω'; simp [X_mda, k.2, r_stop, mul_pow, f, g]
          have hHr_int : Integrable (f * g) P := by
            refine (hr_tr_mem k.1).integrable_sq.mono'
              ((hf_sm.mono (ℱ'.le k.1)).mul
                (((hr_tr_sm k.1).pow 2).mono (ℱ'.le (k.1 + 1)))).aestronglyMeasurable
              (.of_forall fun ω ↦ ?_)
            change ‖f ω * g ω‖ ≤ g ω
            rw [Real.norm_eq_abs, abs_mul]
            have hf_le : |f ω| ≤ 1 := by
              dsimp only [f]; rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) (hH_rem_abs k.1 ω)
            have hg_nn : 0 ≤ g ω := sq_nonneg _
            rw [abs_of_nonneg hg_nn]
            exact mul_le_of_le_one_left hg_nn hf_le
          have hp := condExp_mul_of_stronglyMeasurable_left hf_sm hHr_int
            (hr_tr_mem k.1).integrable_sq
          rw [heq1]
          filter_upwards [hp, hw_rem_ae k.1] with ω h1 h2
          simp only [Pi.mul_apply, f, g] at h1 ⊢; rw [h1, hH_rem_sq, h2]
        have hsum_ae : (fun ω ↦ ∑ k ∈ Finset.range N_len,
              (P[fun ω' ↦ X_mda 0 k ω' ^ 2 | ℱ' k]) ω) =ᵐ[P]
            fun ω ↦ ∑ k ∈ Finset.range N_len, H_rem k ω * w_rem k ω := by
          filter_upwards [eventually_all.mpr hterm_sq] with ω hω
          exact Finset.sum_congr rfl fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
        rw [integral_congr_ae hsum_ae]
        have hint_Hw : Integrable (fun ω ↦ ∑ k ∈ Finset.range N_len, H_rem k ω * w_rem k ω) P :=
          (integrable_finsetSum _ fun _ _ ↦ integrable_condExp).congr hsum_ae
        refine (integral_mono_ae hint_Hw (integrable_const δ_lind) (.of_forall fun ω ↦ ?_)).trans_eq
          (by simp)
        suffices hgen : ∀ m : ℕ, ∑ k ∈ Finset.range m, H_rem k ω * w_rem k ω ≤ δ_lind from
          hgen N_len
        intro m; induction m with
        | zero => simp [hδ.le]
        | succ m ih =>
          by_cases hlast : ∑ i ∈ Finset.range (m + 1), w_rem i ω ≤ δ_lind
          · refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hlast
            have hsub_le : ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind :=
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
                fun _ _ _ ↦ le_max_left _ _).trans hlast
            simp [H_rem, hsub_le]
          · rw [Finset.sum_range_succ]
            have hHm0 : H_rem m ω = 0 := by simp [H_rem, hlast]
            rw [hHm0, zero_mul, add_zero]; exact ih
      let U_rem : Ω → ℝ := partialSups (fun r ω' ↦ ‖S_stop_rem r ω'‖) N_len
      have hU_mem : MemLp U_rem 2 P := by
        dsimp only [U_rem]; rw [partialSups_apply]
        exact Finset.sup'_induction _ _ (p := fun f ↦ MemLp f 2 P) (fun _ hf _ hg ↦ hf.sup hg)
          fun r _ ↦ (memLp_finsetSum _ fun k _ ↦ hr_stop_mem k).norm
      have hU_sq_int : ∫ ω, U_rem ω ^ 2 ∂P ≤ 4 * δ_lind :=
        (Martingale.integral_sq_partialSups_norm_le hS_stop_rem_mart N_len
          (memLp_finsetSum _ fun k _ ↦ hr_stop_mem k)).trans
          (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, sq_abs] using hS_sq_int)
            (by norm_num))
      have hsub_u : {ω | ∃ j ≤ N_len, η' ≤ |S_stop_rem j ω|} ⊆ {ω | η' ^ 2 ≤ U_rem ω ^ 2} := by
        rintro ω ⟨j, hj, hηj⟩
        have hjU : |S_stop_rem j ω| ≤ U_rem ω := by
          dsimp only [U_rem]; simp only [partialSups_apply, Finset.sup'_apply, Real.norm_eq_abs]
          exact Finset.le_sup' (f := fun r ↦ |S_stop_rem r ω|) (Finset.mem_Iic.mpr hj)
        exact pow_le_pow_left₀ hη'.le (hηj.trans hjU) 2
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        hU_mem.integrable_sq (η' ^ 2)
      refine (measureReal_mono hsub_u).trans ?_
      rw [le_div_iff₀' (sq_pos_of_pos hη')]
      exact hmarkov.trans hU_sq_int
    have hsub_coord : {ω | ∃ j ≤ N_len, 2 * η' ≤ |∑ k ∈ Finset.range j, Δ (m₁ + k) ω a|} ≤ᵐ[P]
        ({ω | ∃ j ≤ N_len, η' ≤ |∑ k ∈ Finset.range j, X_stop k ω|} ∪
          {ω | ∃ j ≤ N_len, η' ≤ |S_stop_rem j ω|} ∪ E_qv ∪ E_lind) := by
      filter_upwards [hX_tr_V_le_qv, hr_rem_V_le_lind] with ω hqv_ω hlind_ω ⟨j, hj, hj_ge⟩
      by_cases hbad_qv : ω ∈ E_qv
      · exact Or.inl (Or.inr hbad_qv)
      by_cases hbad_lind : ω ∈ E_lind
      · exact Or.inr hbad_lind
      have hqv_le : ∑ k ∈ Finset.range N_len, w_tr k ω ≤ B := by
        simp only [E_qv, Set.mem_ofPred_eq, not_exists, not_lt] at hbad_qv
        exact hqv_ω.trans (hbad_qv a)
      have hlind_le : ∑ k ∈ Finset.range N_len, w_rem k ω ≤ δ_lind := by
        simp only [E_lind, Set.mem_ofPred_eq, not_le] at hbad_lind
        exact hlind_ω.trans hbad_lind.le
      have hsum_X : ∑ k ∈ Finset.range j, Δ (m₁ + k) ω a =
          (∑ k ∈ Finset.range j, X_stop k ω) + S_stop_rem j ω := by
        dsimp only [S_stop_rem]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < N_len := (Finset.mem_range.mp hk).trans_le hj
        have hk_sub : Finset.range (k + 1) ⊆ Finset.range N_len := Finset.range_mono hk_lt
        have hH1 : H k ω = 1 := by
          have hle1 : ∑ i ∈ Finset.range (k + 1), w_tr i ω ≤ B :=
            (Finset.sum_le_sum_of_subset_of_nonneg hk_sub fun _ _ _ ↦ le_max_left _ _).trans hqv_le
          simp [H, hle1]
        have hHr1 : H_rem k ω = 1 := by
          have hle2 : ∑ i ∈ Finset.range (k + 1), w_rem i ω ≤ δ_lind :=
            (Finset.sum_le_sum_of_subset_of_nonneg hk_sub
              fun _ _ _ ↦ le_max_left _ _).trans hlind_le
          simp [H_rem, hle2]
        simp [X_stop, r_stop, r_tr, hH1, hHr1]
      rw [hsum_X] at hj_ge
      have htri : 2 * η' ≤ |∑ k ∈ Finset.range j, X_stop k ω| + |S_stop_rem j ω| :=
        hj_ge.trans (abs_add_le _ _)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
      linarith [hnot.1.1.1 j hj, hnot.1.1.2 j hj]
    calc P.real {ω | ∃ j ≤ m₂ - m₁, 2 * η' ≤ |∑ k ∈ Finset.range j, Δ (m₁ + k) ω a|}
        ≤ P.real ({ω | ∃ j ≤ N_len, η' ≤ |∑ k ∈ Finset.range j, X_stop k ω|} ∪
            {ω | ∃ j ≤ N_len, η' ≤ |S_stop_rem j ω|} ∪ E_qv ∪ E_lind) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_coord)
      _ ≤ P.real {ω | ∃ j ≤ N_len, η' ≤ |∑ k ∈ Finset.range j, X_stop k ω|} +
            P.real {ω | ∃ j ≤ N_len, η' ≤ |S_stop_rem j ω|} +
            P.real E_qv + P.real E_lind := by
          let A1 : Set Ω := {ω | ∃ j ≤ N_len, η' ≤ |∑ k ∈ Finset.range j, X_stop k ω|}
          let A2 : Set Ω := {ω | ∃ j ≤ N_len, η' ≤ |S_stop_rem j ω|}
          have h1 : P.real (A1 ∪ A2 ∪ E_qv ∪ E_lind) ≤ P.real (A1 ∪ A2 ∪ E_qv) + P.real E_lind :=
            measureReal_union_le _ _
          have h2 : P.real (A1 ∪ A2 ∪ E_qv) ≤ P.real (A1 ∪ A2) + P.real E_qv :=
            measureReal_union_le _ _
          have h3 : P.real (A1 ∪ A2) ≤ P.real A1 + P.real A2 := measureReal_union_le _ _
          dsimp only [A1, A2] at h1 h2 h3; linarith
      _ ≤ 4 * (32 * B ^ 2 + 3 * (2 * ε) ^ 2 * B) / η' ^ 4 +
            4 * δ_lind / η' ^ 2 + P.real E_qv + P.real E_lind := by
          gcongr
  calc P.real {ω | ∃ r ∈ Set.Icc m₁ m₂, η ≤ ‖WithLp.toLp 2 (A.mulVec (M r ω - M m₁ ω).ofLp)‖}
      ≤ P.real (⋃ a : Fin d, {ω | ∃ j ≤ m₂ - m₁,
          2 * η' ≤ |∑ k ∈ Finset.range j, Δ (m₁ + k) ω a|}) := measureReal_mono hsub_union
    _ ≤ ∑ a : Fin d, P.real {ω | ∃ j ≤ m₂ - m₁,
          2 * η' ≤ |∑ k ∈ Finset.range j, Δ (m₁ + k) ω a|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d, (4 * (32 * B ^ 2 + 3 * (2 * ε) ^ 2 * B) / η' ^ 4 +
          4 * δ_lind / η' ^ 2 + P.real E_qv + P.real E_lind) :=
        Finset.sum_le_sum fun a _ ↦ hcoord a
    _ = (d : ℝ) * (4 * (32 * B ^ 2 + 3 * (2 * ε) ^ 2 * B) / η' ^ 4) +
          (d : ℝ) * (4 * δ_lind / η' ^ 2) + (d : ℝ) * P.real E_qv + (d : ℝ) * P.real E_lind := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Compact-interval tightness and vanishing càdlàg discretization error on `[0, N]` (`1 ≤ N`). -/
theorem tightness_rescaledMartingale_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (hM_mart : Martingale M ℱ P)
    {V : ℕ → Matrix (Fin d) (Fin d) ℝ} {τ : ℝ≥0 → ℕ}
    (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t)
    {Vlim : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hH1 : ∀ (t : ℝ≥0) (a b : Fin d) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |(V n * predictableQuadVarMatrix M ℱ P
        (τ ((n : ℝ≥0) * t)) ω * (V n)ᵀ) a b - Vlim t a b|}) atTop (𝓝 0))
    (hH2 : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ condLindebergSum M ℱ P (V n)
        (τ ((n : ℝ≥0) * t)) ε ω}) atTop (𝓝 0))
    (hV_cont : Continuous Vlim)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ η > 0, ∀ ε > 0, ∃ (m : ℕ), 1 ≤ m ∧
      ∀ᶠ n in atTop, P.real {ω | ∃ s t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0),
        dist s t ≤ (N : ℝ) / m ∧
          η ≤ dist (rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω s.1)
            (rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω t.1)} ≤ ε := by
  intro η hη ε hε
  have hV_cont_diag (a : Fin d) : Continuous (fun t : ℝ≥0 ↦ Vlim t a a) :=
    (continuous_apply a).comp ((continuous_apply a).comp hV_cont)
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, le_rfl, Eventually.of_forall fun n ↦ ?_⟩
    have hemp_n : {ω | ∃ s t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0), dist s t ≤ (N : ℝ) / (1 : ℕ) ∧
        η ≤ dist (rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω s.1)
          (rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω t.1)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s t _; rw [dist_eq_norm, PiLp.norm_eq_of_L2]; simp [hη.not_ge]
    rw [hemp_n, measureReal_empty]; exact hε.le
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hd_ne0 : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  have hV_psd := posSemidef_sub_of_tendsto_predictableQuadVar hM_L2 hτ_mono hH1
  let trN : ℝ := ∑ a : Fin d, (Vlim N a a - Vlim 0 a a)
  have htrN_nn : 0 ≤ trN := Finset.sum_nonneg fun a _ ↦ by
    have := (hV_psd 0 N zero_le).diag_nonneg (i := a)
    simpa using this
  have htrN_pos : 0 < trN + 1 := by linarith
  let η' : ℝ := (η / 3) / (2 * (√(d : ℝ) + 1))
  have hη' : 0 < η' := by positivity
  let b₀ : ℝ := min 1 (ε * η' ^ 4 / (1024 * (d : ℝ) * ((d : ℝ) + 1) * (trN + 1)))
  have hb₀_pos : 0 < b₀ := lt_min zero_lt_one (by positivity)
  have hb₀_le1 : b₀ ≤ 1 := min_le_left _ _
  have hb₀_le : b₀ ≤ ε * η' ^ 4 / (1024 * (d : ℝ) * ((d : ℝ) + 1) * (trN + 1)) := min_le_right _ _
  have hV_unif : ∀ a : Fin d, UniformContinuousOn (fun t : ℝ≥0 ↦ Vlim t a a)
      (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) := fun a ↦
    isCompact_Icc.uniformContinuousOn_of_continuous (hV_cont_diag a).continuousOn
  have h_unif_all : ∃ δ_V > 0, ∀ a : Fin d, ∀ s t : ℝ≥0, s ∈ Set.Icc 0 (N : ℝ≥0) →
      t ∈ Set.Icc 0 (N : ℝ≥0) → dist s t < δ_V → |Vlim t a a - Vlim s a a| ≤ b₀ / 2 := by
    have h1 (a : Fin d) := Metric.uniformContinuousOn_iff.mp (hV_unif a) (b₀ / 2) (half_pos hb₀_pos)
    choose δ_a hδ_pos hδ_a using h1
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ_a,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hδ_pos a, fun a s t hs ht hst ↦ ?_⟩
    rw [← Real.dist_eq, dist_comm]
    exact (hδ_a a s hs t ht (hst.trans_le (Finset.inf'_le δ_a (Finset.mem_univ a)))).le
  obtain ⟨δ_V, hδ_V_pos, hV_close⟩ := h_unif_all
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((N : ℝ) / δ_V)
  let m : ℕ := m₀ + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos m₀
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hNm_lt : (N : ℝ) / m < δ_V := by
    rw [div_lt_iff₀ hm_real]
    have h1 := (div_lt_iff₀ hδ_V_pos).mp hm₀
    have hm_cast : (m : ℝ) = (m₀ : ℝ) + 1 := Nat.cast_add_one m₀
    nlinarith
  refine ⟨m, hm_pos, ?_⟩
  let tGrid (j : ℕ) : ℝ≥0 := ⟨(j : ℝ) * (N : ℝ) / m, by positivity⟩
  have htGrid_mono : Monotone tGrid := fun i j hij ↦ by
    change (i : ℝ) * (N : ℝ) / m ≤ (j : ℝ) * (N : ℝ) / m
    gcongr
  have htGrid_le (j : ℕ) (hj : j ≤ m) : tGrid j ≤ (N : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    calc (tGrid j : ℝ) = (j : ℝ) * (N : ℝ) / m := rfl
      _ ≤ (m : ℝ) * (N : ℝ) / m := by gcongr
      _ = (N : ℝ) := mul_div_cancel_left₀ _ hm_real.ne'
  have htGrid_dist (j : Fin m) : dist (tGrid j.1) (tGrid (j.1 + 1)) < δ_V := by
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (NNReal.coe_le_coe.mpr (htGrid_mono (Nat.le_succ _))))]
    have hgap : (tGrid (j.1 + 1) : ℝ) - (tGrid j.1 : ℝ) = (N : ℝ) / m := by
      change ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) / m - (j.1 : ℝ) * (N : ℝ) / m = (N : ℝ) / m
      push_cast; ring
    exact hgap ▸ hNm_lt
  let B (j : Fin m) : ℝ := (∑ a : Fin d, (Vlim (tGrid (j.1 + 1)) a a - Vlim (tGrid j.1) a a)) +
    b₀ / (2 * m)
  have hB_pos (j : Fin m) : 0 < B j := by
    have hnn : 0 ≤ ∑ a : Fin d, (Vlim (tGrid (j.1 + 1)) a a - Vlim (tGrid j.1) a a) :=
      Finset.sum_nonneg fun a _ ↦ by
        have := (hV_psd (tGrid j.1) (tGrid (j.1 + 1)) (htGrid_mono (Nat.le_succ _))).diag_nonneg
          (i := a)
        simpa using this
    linarith [show 0 < b₀ / (2 * m) by positivity]
  have hB_le_b0 (j : Fin m) (a : Fin d) :
      Vlim (tGrid (j.1 + 1)) a a - Vlim (tGrid j.1) a a ≤ b₀ / 2 :=
    (le_abs_self _).trans (hV_close a (tGrid j.1) (tGrid (j.1 + 1))
      ⟨zero_le, htGrid_le j.1 j.isLt.le⟩ ⟨zero_le, htGrid_le (j.1 + 1) j.isLt⟩
      (htGrid_dist j))
  have hsum_B : ∑ j : Fin m, B j = trN + b₀ / 2 := by
    dsimp only [B]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have htel (a : Fin d) : ∑ j : Fin m, (Vlim (tGrid (j.1 + 1)) a a - Vlim (tGrid j.1) a a) =
        Vlim (tGrid m) a a - Vlim (tGrid 0) a a := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Vlim (tGrid (j + 1)) a a - Vlim (tGrid j) a a) m]
      exact Finset.sum_range_sub (fun j ↦ Vlim (tGrid j) a a) m
    have ht0 : tGrid 0 = 0 := by
      apply NNReal.coe_injective; change ((0 : ℕ) : ℝ) * (N : ℝ) / m = 0; simp
    have htm : tGrid m = (N : ℝ≥0) := by
      apply NNReal.coe_injective
      change (m : ℝ) * (N : ℝ) / m = (N : ℝ)
      exact mul_div_cancel_left₀ _ hm_real.ne'
    simp_rw [htel, ht0, htm]
    have hconst : ∑ _ : Fin m, b₀ / (2 * (m : ℝ)) = b₀ / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hconst]
  have hB_sum_le : ∑ j : Fin m, B j ^ 2 ≤ ((d : ℝ) + 1) * b₀ * (trN + 1) := by
    have hB_le_each (j : Fin m) : B j ≤ ((d : ℝ) + 1) * (b₀ / 2) := by
      have h1 : ∑ a : Fin d, (Vlim (tGrid (j.1 + 1)) a a - Vlim (tGrid j.1) a a) ≤
          (d : ℝ) * (b₀ / 2) :=
        (Finset.sum_le_sum fun a _ ↦ hB_le_b0 j a).trans_eq (by simp)
      have h2 : b₀ / (2 * m) ≤ b₀ / 2 :=
        div_le_div_of_nonneg_left hb₀_pos.le zero_lt_two
          (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm_pos])
      dsimp only [B]; linarith
    calc ∑ j : Fin m, B j ^ 2
        ≤ ∑ j : Fin m, (((d : ℝ) + 1) * (b₀ / 2)) * B j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [sq]; exact mul_le_mul_of_nonneg_right (hB_le_each j) (hB_pos j).le
      _ = ((d : ℝ) + 1) * (b₀ / 2) * ∑ j : Fin m, B j := (Finset.mul_sum _ _ _).symm
      _ = ((d : ℝ) + 1) * (b₀ / 2) * (trN + b₀ / 2) := by rw [hsum_B]
      _ ≤ ((d : ℝ) + 1) * (b₀ / 2) * (trN + 1) := by gcongr; linarith [hb₀_le1]
      _ ≤ ((d : ℝ) + 1) * b₀ * (trN + 1) := by gcongr; linarith [hb₀_pos]
  let δ_lind : ℝ := ε * η' ^ 2 / (16 * (d : ℝ) * (m : ℝ))
  have hδ_lind_pos : 0 < δ_lind := by positivity
  let ε₀ : ℝ := √(ε * η' ^ 4 / (384 * (d : ℝ) * (trN + 1)))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  have hε₀_sq : ε₀ ^ 2 = ε * η' ^ 4 / (384 * (d : ℝ) * (trN + 1)) := Real.sq_sqrt (by positivity)
  have h_qv_tail (j : Fin m) :
      Tendsto (fun n ↦ P.real {ω | ∃ a : Fin d,
          B j < (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω *
            (V n)ᵀ) a a -
            (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω *
            (V n)ᵀ) a a}) atTop (𝓝 0) := by
    let δ_j : ℝ := b₀ / (8 * m * d)
    have hδ_j_pos : 0 < δ_j := by positivity
    have hcoord_prob (a : Fin d) :
        Tendsto (fun n ↦ P.real {ω | B j <
            (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω *
              (V n)ᵀ) a a -
              (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω *
              (V n)ᵀ) a a}) atTop (𝓝 0) := by
      have h1 := hH1 (tGrid (j.1 + 1)) a a δ_j hδ_j_pos
      have h0 := hH1 (tGrid j.1) a a δ_j hδ_j_pos
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using h1.add h0)
      refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot; push Not at hnot
      have hV_diff : Vlim (tGrid (j.1 + 1)) a a - Vlim (tGrid j.1) a a ≤
          ∑ b : Fin d, (Vlim (tGrid (j.1 + 1)) b b - Vlim (tGrid j.1) b b) := by
        have hnn (b : Fin d) : 0 ≤ Vlim (tGrid (j.1 + 1)) b b - Vlim (tGrid j.1) b b := by
          have := (hV_psd (tGrid j.1) (tGrid (j.1 + 1)) (htGrid_mono (Nat.le_succ _))).diag_nonneg
            (i := b)
          simpa using this
        exact Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ a)
      have h2δ : 2 * δ_j < b₀ / (2 * m) := by
        have hle1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        dsimp [δ_j]
        rw [show 2 * (b₀ / (8 * (m : ℝ) * (d : ℝ))) = (b₀ / (4 * m)) / d by ring]
        calc (b₀ / (4 * (m : ℝ))) / (d : ℝ) ≤ (b₀ / (4 * (m : ℝ))) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hle1
          _ = b₀ / (4 * m) := div_one _
          _ < b₀ / (2 * m) := by
              have : 0 < b₀ / (4 * (m : ℝ)) := by positivity
              linarith [show b₀ / (2 * (m : ℝ)) = 2 * (b₀ / (4 * (m : ℝ))) by ring]
      linarith [abs_lt.mp hnot.1, abs_lt.mp hnot.2]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using tendsto_finsetSum Finset.univ fun a _ ↦ hcoord_prob a)
    have hEq : {ω | ∃ a : Fin d, B j <
        (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω * (V n)ᵀ) a a -
          (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω * (V n)ᵀ) a a} =
        ⋃ a : Fin d, {ω | B j <
          (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω * (V n)ᵀ) a a -
            (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω * (V n)ᵀ) a a} := by
      ext ω; simp
    rw [hEq]; exact measureReal_iUnion_fintype_le _
  have h_qv_ev : ∀ᶠ n in atTop, ∀ j : Fin m,
      P.real {ω | ∃ a : Fin d,
        B j < (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω *
          (V n)ᵀ) a a -
          (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω *
          (V n)ᵀ) a a} ≤ ε / (4 * (d : ℝ) * (m : ℝ)) :=
    Filter.eventually_all.mpr fun j ↦
      ((h_qv_tail j).eventually (gt_mem_nhds (by positivity :
        0 < ε / (4 * (d : ℝ) * (m : ℝ))))).mono fun _ h ↦ h.le
  have h_lind_ev : ∀ᶠ n in atTop, ∀ j : Fin m,
      P.real {ω | δ_lind ≤ condLindebergSum M ℱ P (V n)
        (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ε₀ ω} ≤ ε / (4 * (d : ℝ) * (m : ℝ)) :=
    Filter.eventually_all.mpr fun j ↦
      ((hH2 (tGrid (j.1 + 1)) ε₀ hε₀_pos δ_lind hδ_lind_pos).eventually
        (gt_mem_nhds (by positivity : 0 < ε / (4 * (d : ℝ) * (m : ℝ))))).mono fun _ h ↦ h.le
  filter_upwards [h_qv_ev, h_lind_ev] with n hqv_n hlind_n
  have hsub_grid :
      {ω | ∃ s t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0), dist s t ≤ (N : ℝ) / m ∧
          η ≤ dist (rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω s.1)
            (rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω t.1)} ⊆
        ⋃ j : Fin m, {ω | ∃ r ∈ Set.Icc (τ ((n : ℝ≥0) * tGrid j.1))
            (τ ((n : ℝ≥0) * tGrid (j.1 + 1))),
          η / 3 ≤ ‖WithLp.toLp 2 ((V n).mulVec
            (M r ω - M (τ ((n : ℝ≥0) * tGrid j.1)) ω).ofLp)‖} := by
    rintro ω ⟨s, t, hst, hη_dist⟩
    let Xn (t₀ : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
      rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n ω t₀
    let cellIdx (u : Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) : Fin m :=
      ⟨min (m - 1) ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊,
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hm_pos zero_lt_one)⟩
    have hcell_bounds (u : Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :
        tGrid (cellIdx u).1 ≤ u.1 ∧ u.1 ≤ tGrid ((cellIdx u).1 + 1) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hlo : (cellIdx u).1 ≤ ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ := Nat.min_le_right _ _
      constructor
      · rw [← NNReal.coe_le_coe]
        calc (tGrid (cellIdx u).1 : ℝ) = ((cellIdx u).1 : ℝ) * (N : ℝ) / m := rfl
          _ ≤ (⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ : ℝ) * (N : ℝ) / m := by gcongr
          _ ≤ ((m : ℝ) * (u.1 : ℝ) / (N : ℝ)) * (N : ℝ) / m := by
              gcongr; exact Nat.floor_le (by positivity)
          _ = (u.1 : ℝ) := by field_simp [hN_pos.ne', hm_real.ne']
      · rw [← NNReal.coe_le_coe]
        change (u.1 : ℝ) ≤ (((cellIdx u).1 + 1 : ℕ) : ℝ) * (N : ℝ) / m
        rcases le_or_gt (m - 1) ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ with hle | hlt
        · have hce : (cellIdx u).1 = m - 1 := min_eq_left hle
          rw [hce, Nat.sub_add_cancel hm_pos, mul_div_cancel_left₀ _ hm_real.ne']
          exact u.2.2
        · have hce : (cellIdx u).1 = ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ := min_eq_right hlt.le
          rw [hce]
          calc (u.1 : ℝ) = ((m : ℝ) * (u.1 : ℝ) / (N : ℝ)) * (N : ℝ) / m := by
                field_simp [hN_pos.ne', hm_real.ne']
            _ ≤ ((⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (N : ℝ) / m := by
                gcongr; push_cast; exact (Nat.lt_floor_add_one _).le
    have hcell_adj (u v : Set.Icc (0 : ℝ≥0) (N : ℝ≥0))
        (huv : (u.1 : ℝ) ≤ (v.1 : ℝ)) (hgap : (v.1 : ℝ) - (u.1 : ℝ) ≤ (N : ℝ) / m) :
        (cellIdx v).1 ≤ (cellIdx u).1 + 1 := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hm_mul_le : (m : ℝ) * (v.1 : ℝ) / (N : ℝ) ≤ (m : ℝ) * (u.1 : ℝ) / (N : ℝ) + 1 := by
        calc (m : ℝ) * (v.1 : ℝ) / (N : ℝ)
            ≤ (m : ℝ) * ((u.1 : ℝ) + (N : ℝ) / m) / (N : ℝ) := by gcongr; linarith
          _ = (m : ℝ) * (u.1 : ℝ) / (N : ℝ) + 1 := by field_simp [hN_pos.ne', hm_real.ne']
      have hfl_le : ⌊(m : ℝ) * (v.1 : ℝ) / (N : ℝ)⌋₊ ≤
          ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ + 1 := by
        calc ⌊(m : ℝ) * (v.1 : ℝ) / (N : ℝ)⌋₊
            ≤ ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ) + 1⌋₊ := Nat.floor_mono hm_mul_le
          _ = ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ + 1 := Nat.floor_add_one (by positivity)
      change min (m - 1) ⌊(m : ℝ) * (v.1 : ℝ) / (N : ℝ)⌋₊ ≤
        min (m - 1) ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ + 1
      rcases le_or_gt (m - 1) ⌊(m : ℝ) * (u.1 : ℝ) / (N : ℝ)⌋₊ with hle | hlt
      · rw [min_eq_left hle]; exact (Nat.min_le_left _ _).trans (Nat.le_succ _)
      · rw [min_eq_right hlt.le]; exact (Nat.min_le_right _ _).trans hfl_le
    have hosc_gt : ∃ j : Fin m, ∃ u : Set.Icc (0 : ℝ≥0) (N : ℝ≥0),
        tGrid j.1 ≤ u.1 ∧ u.1 ≤ tGrid (j.1 + 1) ∧ η / 3 ≤ dist (Xn u.1) (Xn (tGrid j.1)) := by
      by_contra hnot; push Not at hnot
      let js : Fin m := cellIdx s
      let jt : Fin m := cellIdx t
      obtain ⟨hjs1, hjs2⟩ := hcell_bounds s
      obtain ⟨hjt1, hjt2⟩ := hcell_bounds t
      have hdist_le_grid (j : Fin m) : dist (Xn (tGrid (j.1 + 1))) (Xn (tGrid j.1)) ≤ η / 3 :=
        (hnot j ⟨tGrid (j.1 + 1), ⟨zero_le, htGrid_le (j.1 + 1) j.isLt⟩⟩
          (htGrid_mono (Nat.le_succ _)) le_rfl).le
      have hds : dist (Xn s.1) (Xn (tGrid js.1)) < η / 3 := hnot js s hjs1 hjs2
      have hdt : dist (Xn t.1) (Xn (tGrid jt.1)) < η / 3 := hnot jt t hjt1 hjt2
      have hadj : dist (Xn (tGrid js.1)) (Xn (tGrid jt.1)) ≤ η / 3 := by
        rcases le_total (s.1 : ℝ) (t.1 : ℝ) with hst_le | hts_le
        · have hgap : (t.1 : ℝ) - (s.1 : ℝ) ≤ (N : ℝ) / m := by
            have := hst; rw [Subtype.dist_eq, NNReal.dist_eq] at this
            exact (le_abs_self _).trans (by rwa [abs_sub_comm])
          have hjt_le : jt.1 ≤ js.1 + 1 := hcell_adj s t hst_le hgap
          have hjs_le : js.1 ≤ jt.1 := by
            dsimp [js, jt, cellIdx]
            exact min_le_min le_rfl (Nat.floor_mono (by gcongr))
          rcases eq_or_lt_of_le hjs_le with h_eq | h_lt
          · rw [h_eq, dist_self]; positivity
          · have h_succ : js.1 + 1 = jt.1 := le_antisymm h_lt hjt_le
            have hstep := hdist_le_grid js
            rw [h_succ] at hstep; rwa [dist_comm]
        · have hgap : (s.1 : ℝ) - (t.1 : ℝ) ≤ (N : ℝ) / m := by
            have := hst; rw [Subtype.dist_eq, NNReal.dist_eq] at this
            exact (le_abs_self _).trans this
          have hjs_le : js.1 ≤ jt.1 + 1 := hcell_adj t s hts_le hgap
          have hjt_le : jt.1 ≤ js.1 := by
            dsimp [js, jt, cellIdx]
            exact min_le_min le_rfl (Nat.floor_mono (by gcongr))
          rcases eq_or_lt_of_le hjt_le with h_eq | h_lt
          · rw [h_eq, dist_self]; positivity
          · have h_succ : jt.1 + 1 = js.1 := le_antisymm h_lt hjs_le
            have hstep := hdist_le_grid jt
            rwa [h_succ] at hstep
      have htri : dist (Xn s.1) (Xn t.1) ≤
          dist (Xn s.1) (Xn (tGrid js.1)) + dist (Xn (tGrid js.1)) (Xn (tGrid jt.1)) +
            dist (Xn (tGrid jt.1)) (Xn t.1) :=
        dist_triangle4 (Xn s.1) (Xn (tGrid js.1)) (Xn (tGrid jt.1)) (Xn t.1)
      have hdt' : dist (Xn (tGrid jt.1)) (Xn t.1) < η / 3 := by rwa [dist_comm]
      have hη_lt : η ≤ dist (Xn s.1) (Xn t.1) := hη_dist
      linarith
    obtain ⟨j, u, hju1, hju2, hju_dist⟩ := hosc_gt
    refine Set.mem_iUnion.mpr ⟨j, τ ((n : ℝ≥0) * u.1),
      ⟨hτ_mono (mul_le_mul_of_nonneg_left hju1 (zero_le : (0 : ℝ≥0) ≤ n)),
       hτ_mono (mul_le_mul_of_nonneg_left hju2 (zero_le : (0 : ℝ≥0) ≤ n))⟩, ?_⟩
    have hdiff_eq : WithLp.toLp 2 ((V n).mulVec (M (τ ((n : ℝ≥0) * u.1)) ω -
        M (τ ((n : ℝ≥0) * tGrid j.1)) ω).ofLp) = Xn u.1 - Xn (tGrid j.1) := by
      ext a
      simp only [Xn, rescaledMartingalePath_apply, PiLp.sub_apply,
        Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff_eq, ← dist_eq_norm]
    exact hju_dist
  have h_sum_ex :
      ∑ j : Fin m, P.real {ω | ∃ r ∈ Set.Icc (τ ((n : ℝ≥0) * tGrid j.1))
          (τ ((n : ℝ≥0) * tGrid (j.1 + 1))),
        η / 3 ≤ ‖WithLp.toLp 2 ((V n).mulVec
          (M r ω - M (τ ((n : ℝ≥0) * tGrid j.1)) ω).ofLp)‖} ≤ ε := by
    have hη3_pos : 0 < η / 3 := div_pos hη (by norm_num)
    have hterm (j : Fin m) :=
      measureReal_block_excursion_le hM_L2 hM_mart (V n) hε₀_pos (hB_pos j).le
        hη3_pos hδ_lind_pos (τ ((n : ℝ≥0) * tGrid j.1))
        (τ ((n : ℝ≥0) * tGrid (j.1 + 1)))
        (hτ_mono (mul_le_mul_of_nonneg_left (htGrid_mono (Nat.le_succ _))
          (zero_le : (0 : ℝ≥0) ≤ n)))
    calc ∑ j : Fin m, P.real {ω | ∃ r ∈ Set.Icc (τ ((n : ℝ≥0) * tGrid j.1))
            (τ ((n : ℝ≥0) * tGrid (j.1 + 1))),
          η / 3 ≤ ‖WithLp.toLp 2 ((V n).mulVec
            (M r ω - M (τ ((n : ℝ≥0) * tGrid j.1)) ω).ofLp)‖}
        ≤ ∑ j : Fin m,
            ((d : ℝ) * (4 * (32 * B j ^ 2 + 3 * (2 * ε₀) ^ 2 * B j) / η' ^ 4) +
              (d : ℝ) * (4 * δ_lind / η' ^ 2) +
              (d : ℝ) * P.real {ω | ∃ a : Fin d,
                B j < (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω *
                  (V n)ᵀ) a a -
                  (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω *
                  (V n)ᵀ) a a} +
              (d : ℝ) * P.real {ω | δ_lind ≤ condLindebergSum M ℱ P (V n)
                (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ε₀ ω}) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ (128 * (d : ℝ) / η' ^ 4) * (((d : ℝ) + 1) * b₀ * (trN + 1)) +
            (48 * (d : ℝ) * ε₀ ^ 2 / η' ^ 4) * (trN + 1) +
            (4 * (d : ℝ) * (m : ℝ) * δ_lind / η' ^ 2) +
            (d : ℝ) * (m : ℝ) * (ε / (4 * (d : ℝ) * (m : ℝ))) +
            (d : ℝ) * (m : ℝ) * (ε / (4 * (d : ℝ) * (m : ℝ))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : (d : ℝ) * ∑ j : Fin m,
                (4 * (32 * B j ^ 2 + 3 * (2 * ε₀) ^ 2 * B j) / η' ^ 4) ≤
              (128 * (d : ℝ) / η' ^ 4) * (((d : ℝ) + 1) * b₀ * (trN + 1)) +
                (48 * (d : ℝ) * ε₀ ^ 2 / η' ^ 4) * (trN + 1) := by
            have hsplit : ∑ j : Fin m, (4 * (32 * B j ^ 2 + 3 * (2 * ε₀) ^ 2 * B j) / η' ^ 4) =
                (128 / η' ^ 4) * ∑ j : Fin m, B j ^ 2 +
                  (48 * ε₀ ^ 2 / η' ^ 4) * ∑ j : Fin m, B j := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsplit, hsum_B]
            have hle1 : (d : ℝ) * ((128 / η' ^ 4) * ∑ j : Fin m, B j ^ 2) ≤
                (128 * (d : ℝ) / η' ^ 4) * (((d : ℝ) + 1) * b₀ * (trN + 1)) := by
              rw [show (d : ℝ) * ((128 / η' ^ 4) * ∑ j : Fin m, B j ^ 2) =
                (128 * (d : ℝ) / η' ^ 4) * ∑ j : Fin m, B j ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hB_sum_le (by positivity)
            have hle2 : (d : ℝ) * ((48 * ε₀ ^ 2 / η' ^ 4) * (trN + b₀ / 2)) ≤
                (48 * (d : ℝ) * ε₀ ^ 2 / η' ^ 4) * (trN + 1) := by
              rw [show (d : ℝ) * ((48 * ε₀ ^ 2 / η' ^ 4) * (trN + b₀ / 2)) =
                (48 * (d : ℝ) * ε₀ ^ 2 / η' ^ 4) * (trN + b₀ / 2) by ring]
              exact mul_le_mul_of_nonneg_left (by linarith [hb₀_le1]) (by positivity)
            linarith
          have h2 : (d : ℝ) * ∑ _ : Fin m, (4 * δ_lind / η' ^ 2) =
              4 * (d : ℝ) * (m : ℝ) * δ_lind / η' ^ 2 := by simp; ring
          have h3 : (d : ℝ) * ∑ j : Fin m, P.real {ω | ∃ a : Fin d, B j <
                (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ω *
                  (V n)ᵀ) a a -
                  (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * tGrid j.1)) ω *
                  (V n)ᵀ) a a} ≤
              (d : ℝ) * (m : ℝ) * (ε / (4 * (d : ℝ) * (m : ℝ))) := by
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            exact (Finset.sum_le_sum fun j _ ↦ hqv_n j).trans_eq (by simp)
          have h4 : (d : ℝ) * ∑ j : Fin m, P.real {ω | δ_lind ≤ condLindebergSum M ℱ P (V n)
                (τ ((n : ℝ≥0) * tGrid (j.1 + 1))) ε₀ ω} ≤
              (d : ℝ) * (m : ℝ) * (ε / (4 * (d : ℝ) * (m : ℝ))) := by
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            exact (Finset.sum_le_sum fun j _ ↦ hlind_n j).trans_eq (by simp)
          linarith
      _ ≤ ε / 8 + ε / 8 + ε / 4 + ε / 4 + ε / 4 := by
          have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
          have hm_ne : (m : ℝ) ≠ 0 := hm_real.ne'
          have hη'_ne : η' ≠ 0 := hη'.ne'
          have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
          have htr_ne : trN + 1 ≠ 0 := htrN_pos.ne'
          have ha1 : (128 * (d : ℝ) / η' ^ 4) * (((d : ℝ) + 1) * b₀ * (trN + 1)) ≤ ε / 8 := by
            calc (128 * (d : ℝ) / η' ^ 4) * (((d : ℝ) + 1) * b₀ * (trN + 1))
                ≤ (128 * (d : ℝ) / η' ^ 4) * (((d : ℝ) + 1) *
                    (ε * η' ^ 4 / (1024 * (d : ℝ) * ((d : ℝ) + 1) * (trN + 1))) * (trN + 1)) := by
                  gcongr
              _ = ε / 8 := by field_simp; ring
          have ha2 : (48 * (d : ℝ) * ε₀ ^ 2 / η' ^ 4) * (trN + 1) = ε / 8 := by
            rw [hε₀_sq]; field_simp; ring
          have ha3 : 4 * (d : ℝ) * (m : ℝ) * δ_lind / η' ^ 2 = ε / 4 := by
            dsimp [δ_lind]; field_simp; ring
          have ha4 : (d : ℝ) * (m : ℝ) * (ε / (4 * (d : ℝ) * (m : ℝ))) = ε / 4 := by
            field_simp
          linarith
      _ = ε := by ring
  exact (measureReal_mono hsub_grid).trans ((measureReal_iUnion_fintype_le _).trans h_sum_ex)

end Tightness

end PaperLib.ProbabilityTheory

