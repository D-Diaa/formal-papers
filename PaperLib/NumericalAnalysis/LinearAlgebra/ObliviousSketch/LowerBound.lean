module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.DeltaLowerBound
import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.RankLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Nelson–Nguyên Oblivious Subspace Embedding Lower Bound

This module proves the Nelson–Nguyên oblivious subspace embedding (OSE) row-dimension lower bound,
derives its sub-ambient corollary, and establishes structural bounds and hypothesis-sharpness
witnesses:

1. **Rank-distortion lower bound for all `r ≥ 1`
   (`Matrix.IsObliviousSubspaceEmbedding.rank_div_eps_sq_le`)**:
   For `1 ≤ r ≤ m`, `0 < ε < 1 / 2`, `0 < δ < 1 / 3`, and every `(r, ε, δ)`-oblivious subspace
   embedding `μ` on `Matrix (Fin s) (Fin m) ℝ`,
   `(1 / 10 ^ 13) * min m (r / ε ^ 2) ≤ s`, combining
   `Matrix.IsObliviousSubspaceEmbedding.log_inv_delta_div_eps_sq_le` (`r = 1`) with
   `Matrix.IsObliviousSubspaceEmbedding.rank_div_eps_sq_le_of_two_le` (`2 ≤ r`).
2. **Nelson–Nguyên lower bound (`Matrix.nelsonNguyen_obliviousSubspaceEmbedding_lowerBound`)**:
   There exists an absolute constant `c₀ > 0` (explicitly `c₀ = 1 / (2 * 10 ^ 13)`) such that
   every `(r, ε, δ)`-oblivious subspace embedding `μ` on `Matrix (Fin s) (Fin m) ℝ` (`1 ≤ r ≤ m`,
   `0 < ε < 1 / 2`, `0 < δ < 1 / 3`) requires sketch dimension
   `s ≥ c₀ * min m ((r + log (1 / δ)) / ε ^ 2)`.
   The ambient cap `min m ...` is mathematically essential because the deterministic identity
   embedding `1 : Matrix (Fin m) (Fin m) ℝ` satisfies `IsObliviousSubspaceEmbedding` at `s = m`
   for arbitrarily small `ε > 0`.
3. **Sub-ambient corollary
   (`Matrix.nelsonNguyen_obliviousSubspaceEmbedding_lowerBound_of_le_dim`)**:
   Specializes the lower bound to `(r + log (1 / δ)) / ε ^ 2 ≤ m`.
4. **Structural bounds and sharpness witnesses**:
   - `Matrix.IsObliviousSubspaceEmbedding.rank_le`: `r ≤ s` whenever `r ≤ m` and `δ < 1`.
   - `Matrix.IsObliviousSubspaceEmbedding.base_lowerBound_of_ge_one_fourth`: explicit constant
     `1 / 80` for `1 / 4 ≤ ε < 1 / 2` and `1 / 10 ≤ δ < 1 / 3`.
   - `Matrix.exists_isObliviousSubspaceEmbedding_not_div_eps_sq`: refutes dropping `min m ...`
     via `Measure.dirac (1 : Matrix (Fin 2) (Fin 2) ℝ)`.
   - `Matrix.exists_isObliviousSubspaceEmbedding_zero_rank_lt`: refutes dropping `1 ≤ r` via
     `Measure.dirac (0 : Matrix (Fin 0) (Fin 2) ℝ)`.

## Main declarations

- `Matrix.IsObliviousSubspaceEmbedding.rank_div_eps_sq_le`,
  `Matrix.nelsonNguyen_obliviousSubspaceEmbedding_lowerBound`,
  `Matrix.nelsonNguyen_obliviousSubspaceEmbedding_lowerBound_of_le_dim`,
  `Matrix.IsObliviousSubspaceEmbedding.rank_le`,
  `Matrix.IsObliviousSubspaceEmbedding.base_lowerBound_of_ge_one_fourth`,
  `Matrix.exists_isObliviousSubspaceEmbedding_not_div_eps_sq`,
  `Matrix.exists_isObliviousSubspaceEmbedding_zero_rank_lt`.
-/

public section

namespace Matrix

open MeasureTheory

section LowerBound

/-- Rank-distortion lower bound for all `1 ≤ r ≤ m`: any `(r, ε, δ)`-oblivious subspace
embedding on `Matrix (Fin s) (Fin m) ℝ` (`1 ≤ r ≤ m`, `0 < ε < 1 / 2`, `0 < δ < 1 / 3`) satisfies
`(1 / 10 ^ 13) * min m (r / ε ^ 2) ≤ s`. -/
theorem IsObliviousSubspaceEmbedding.rank_div_eps_sq_le {m s r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    (1 / 10 ^ 13 : ℝ) * min (m : ℝ) ((r : ℝ) / ε ^ 2) ≤ (s : ℝ) := by
  rcases Nat.lt_or_ge r 2 with hr1 | hr2
  · have hr_eq : r = 1 := by omega
    subst hr_eq
    have h3_lt : (3 : ℝ) < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
    have hexp_lt : Real.exp 1 < 1 / δ := lt_trans Real.exp_one_lt_d9 (by linarith)
    have hlog_ge : (1 : ℝ) ≤ Real.log (1 / δ) :=
      ((Real.lt_log_iff_exp_lt (div_pos one_pos hδ0)).mpr hexp_lt).le
    have hdiv_le : ((1 : ℕ) : ℝ) / ε ^ 2 ≤ Real.log (1 / δ) / ε ^ 2 := by
      simpa using div_le_div_of_nonneg_right hlog_ge (sq_nonneg ε)
    have hmin_le : min (m : ℝ) (((1 : ℕ) : ℝ) / ε ^ 2) ≤
        min (m : ℝ) (Real.log (1 / δ) / ε ^ 2) :=
      min_le_min_left (m : ℝ) hdiv_le
    have hmul_le : (1 / 10 ^ 13 : ℝ) * min (m : ℝ) (((1 : ℕ) : ℝ) / ε ^ 2) ≤
        (1 / 10 ^ 13 : ℝ) * min (m : ℝ) (Real.log (1 / δ) / ε ^ 2) :=
      mul_le_mul_of_nonneg_left hmin_le (by norm_num)
    exact hmul_le.trans (hμ.log_inv_delta_div_eps_sq_le hr hrm hε0 hε1 hδ0 hδ1)
  · have hmin_nn : 0 ≤ min (m : ℝ) ((r : ℝ) / ε ^ 2) :=
      le_min (Nat.cast_nonneg m) (by positivity)
    have hcoeff : (1 / 10 ^ 13 : ℝ) ≤ (1 / 10 ^ 9 : ℝ) := by norm_num
    have hmul_le : (1 / 10 ^ 13 : ℝ) * min (m : ℝ) ((r : ℝ) / ε ^ 2) ≤
        (1 / 10 ^ 9 : ℝ) * min (m : ℝ) ((r : ℝ) / ε ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff hmin_nn
    exact hmul_le.trans (hμ.rank_div_eps_sq_le_of_two_le hr2 hrm hε0 hε1 hδ0 hδ1)

/-- **Nelson–Nguyên Oblivious Subspace Embedding Lower Bound** (J. Nelson and H. L. Nguyên,
2014, *Lower bounds for oblivious subspace embeddings*, ICALP 2014, Theorem 3): there exists an
absolute constant `c₀ > 0` such that for all `1 ≤ r ≤ m`, `0 < ε < 1 / 2`, `0 < δ < 1 / 3`, and
every `(r, ε, δ)`-oblivious subspace embedding `μ` on `Matrix (Fin s) (Fin m) ℝ`,
`c₀ * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ)`. -/
theorem nelsonNguyen_obliviousSubspaceEmbedding_lowerBound :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {m s r : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ},
        1 ≤ r → r ≤ m → 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 3 →
        Matrix.IsObliviousSubspaceEmbedding μ r ε δ →
          c₀ * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ) := by
  refine ⟨(1 / (2 * 10 ^ 13) : ℝ), by norm_num,
    fun {m s r μ ε δ} hr hrm hε0 hε1 hδ0 hδ1 hμ ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have ha_nn : 0 ≤ (r : ℝ) / ε ^ 2 := by positivity
  have hb_nn : 0 ≤ Real.log (1 / δ) / ε ^ 2 := by positivity
  have hmin_add :
      min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤
        min (m : ℝ) ((r : ℝ) / ε ^ 2) + min (m : ℝ) (Real.log (1 / δ) / ε ^ 2) := by
    rw [add_div]
    rcases le_total (m : ℝ) ((r : ℝ) / ε ^ 2) with hma | ham
    · have hmb_nn : 0 ≤ min (m : ℝ) (Real.log (1 / δ) / ε ^ 2) :=
        le_min (Nat.cast_nonneg m) hb_nn
      rw [min_eq_left hma]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hmb_nn)
    · rcases le_total (m : ℝ) (Real.log (1 / δ) / ε ^ 2) with hmb | hbm
      · have hma_nn : 0 ≤ min (m : ℝ) ((r : ℝ) / ε ^ 2) :=
          le_min (Nat.cast_nonneg m) ha_nn
        rw [min_eq_left hmb]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left hma_nn)
      · rw [min_eq_right ham, min_eq_right hbm]
        exact min_le_right _ _
  have hr_bound := hμ.rank_div_eps_sq_le hr hrm hε0 hε1 hδ0 hδ1
  have hδ_bound := hμ.log_inv_delta_div_eps_sq_le hr hrm hε0 hε1 hδ0 hδ1
  have hsum :
      (1 / 10 ^ 13 : ℝ) *
          (min (m : ℝ) ((r : ℝ) / ε ^ 2) + min (m : ℝ) (Real.log (1 / δ) / ε ^ 2)) ≤
        2 * (s : ℝ) := by
    linarith only [hr_bound, hδ_bound]
  calc
    (1 / (2 * 10 ^ 13) : ℝ) * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2)
      ≤ (1 / (2 * 10 ^ 13) : ℝ) *
          (min (m : ℝ) ((r : ℝ) / ε ^ 2) + min (m : ℝ) (Real.log (1 / δ) / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hmin_add (by norm_num)
    _ = (1 / 2 : ℝ) * ((1 / 10 ^ 13 : ℝ) *
          (min (m : ℝ) ((r : ℝ) / ε ^ 2) + min (m : ℝ) (Real.log (1 / δ) / ε ^ 2))) := by
        ring
    _ ≤ (1 / 2 : ℝ) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (s : ℝ) := by ring

/-- **Nelson–Nguyên OSE lower bound in the sub-ambient regime**: whenever
`((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ m`, any `(r, ε, δ)`-oblivious subspace embedding
(`1 ≤ r ≤ m`, `0 < ε < 1 / 2`, `0 < δ < 1 / 3`) satisfies
`c₀ * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ s`. -/
theorem nelsonNguyen_obliviousSubspaceEmbedding_lowerBound_of_le_dim :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {m s r : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ},
        1 ≤ r → r ≤ m → 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 3 →
        ((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ) →
        Matrix.IsObliviousSubspaceEmbedding μ r ε δ →
          c₀ * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ) := by
  rcases nelsonNguyen_obliviousSubspaceEmbedding_lowerBound with ⟨c₀, hc₀, hbound⟩
  refine ⟨c₀, hc₀, fun hr hrm hε0 hε1 hδ0 hδ1 hle hμ ↦ ?_⟩
  have h := hbound hr hrm hε0 hε1 hδ0 hδ1 hμ
  rwa [min_eq_right hle] at h

end LowerBound

section StructuralAndSharpnessBounds

private lemma exists_finrank_eq_submodule_euclidean {m r : ℕ} (hrm : r ≤ m) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ W = r := by
  let v : Fin r → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ EuclideanSpace.single (Fin.castLE hrm j) (1 : ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    have hb := (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.linearIndependent.comp
      (Fin.castLE hrm) (Fin.castLE_injective hrm)
    convert hb using 1
    funext j
    simp [v, EuclideanSpace.basisFun_apply]
  refine ⟨Submodule.span ℝ (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv_lin, Fintype.card_fin]

/-- Any `(r, ε, δ)`-oblivious subspace embedding on `Matrix (Fin s) (Fin m) ℝ` with `r ≤ m` and
`δ < 1` must satisfy `r ≤ s`. -/
theorem IsObliviousSubspaceEmbedding.rank_le {m s r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hrm : r ≤ m) (hδ1 : δ < 1) :
    r ≤ s := by
  obtain ⟨W, hW⟩ := exists_finrank_eq_submodule_euclidean hrm
  have hpos : 0 < μ.real {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} :=
    lt_of_lt_of_le (sub_pos.mpr hδ1) (hμ.prob_subspace_ge hW)
  have hne : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨S, hS⟩ := hne
  have hinj : Function.Injective (S.toEuclideanLin.domRestrict W) :=
    fun ⟨_x, hx⟩ ⟨_y, hy⟩ hxy ↦ Subtype.ext (hS.injOn hx hy hxy)
  have hfin : Module.finrank ℝ W ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rwa [hW, finrank_euclideanSpace_fin] at hfin

/-- Explicit-constant base lower bound for coarse parameters `1 / 4 ≤ ε < 1 / 2` and
`1 / 10 ≤ δ < 1 / 3`. -/
theorem IsObliviousSubspaceEmbedding.base_lowerBound_of_ge_one_fourth {m s r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hε_lo : 1 / 4 ≤ ε) (_hε_hi : ε < 1 / 2)
    (hδ_lo : 1 / 10 ≤ δ) (hδ_hi : δ < 1 / 3)
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    (1 / 80 : ℝ) * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ) := by
  have hrs : r ≤ s := hμ.rank_le hrm (by linarith)
  have hrs_real : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hδ_pos : 0 < δ := by linarith
  have hlog_le : Real.log (1 / δ) ≤ 4 := by
    have hinv_le : 1 / δ ≤ 10 := (div_le_iff₀ hδ_pos).mpr (by linarith)
    have hexp4 : (10 : ℝ) < Real.exp 4 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hlog10 : Real.log 10 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
    exact (Real.log_le_log (div_pos one_pos hδ_pos) hinv_le).trans hlog10.le
  have hε_sq : (1 / 16 : ℝ) ≤ ε ^ 2 := by nlinarith
  have hdiv_le : ((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ 80 * (r : ℝ) := by
    calc ((r : ℝ) + Real.log (1 / δ)) / ε ^ 2
        ≤ ((r : ℝ) + 4) / (1 / 16 : ℝ) :=
          div_le_div₀ (by linarith) (by linarith) (by norm_num) hε_sq
      _ = 16 * ((r : ℝ) + 4) := by ring
      _ ≤ 16 * (5 * (r : ℝ)) := by linarith
      _ = 80 * (r : ℝ) := by ring
  calc (1 / 80 : ℝ) * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2)
      ≤ (1 / 80 : ℝ) * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ ≤ (1 / 80 : ℝ) * (80 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    _ = (r : ℝ) := by ring
    _ ≤ (s : ℝ) := hrs_real

/-- Sharpness witness refuting `c * ((r + log (1 / δ)) / ε ^ 2) ≤ s` when the `min m ...` cap is
dropped: `Measure.dirac (1 : Matrix (Fin 2) (Fin 2) ℝ)` (`m = s = 2`, `r = 1`, `δ = 1 / 4`) is
an OSE for arbitrarily small `ε > 0`. -/
theorem exists_isObliviousSubspaceEmbedding_not_div_eps_sq (c : ℝ) (hc : 0 < c) :
    ∃ (m s r : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      1 ≤ r ∧ r ≤ m ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsObliviousSubspaceEmbedding μ r ε δ ∧
      (s : ℝ) < c * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) := by
  let ε : ℝ := min (1 / 4) (Real.sqrt (c / 4))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hε_le_fourth : ε ≤ 1 / 4 := min_le_left _ _
  have hε12 : ε < 1 / 2 := hε_le_fourth.trans_lt (by norm_num)
  have hε1 : ε < 1 := hε12.trans (by norm_num)
  have hε_sq : ε ^ 2 ≤ c / 4 := by
    have hle : ε ≤ Real.sqrt (c / 4) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hε0.le hle 2
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have hμ : IsObliviousSubspaceEmbedding
      (Measure.dirac (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ε (1 / 4) :=
    isObliviousSubspaceEmbedding_dirac_one_fin_two 1 hε0.le hε1 (by norm_num) (by norm_num)
  have hlog_pos : 0 < Real.log (1 / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
  have hc_div : 4 ≤ c / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    linarith
  have hlt : (2 : ℝ) < c * ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ε ^ 2) := by
    have h1 : 1 ≤ ((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ)) := by norm_num; linarith
    have h2 : 4 ≤ c * ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ε ^ 2) := by
      calc (4 : ℝ) ≤ c / ε ^ 2 := hc_div
        _ = c * (1 / ε ^ 2) := by ring
        _ ≤ c * ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ε ^ 2) := by
            gcongr
    linarith
  exact ⟨2, 2, 1, Measure.dirac 1, ε, 1 / 4, le_rfl, by omega, hε0, hε12, by norm_num,
    by norm_num, hμ, hlt⟩

/-- Sharpness witness refuting the lower bound when `1 ≤ r` is dropped: at `r = 0`, `s = 0`,
`m = 2`, `Measure.dirac (0 : Matrix (Fin 0) (Fin 2) ℝ)` is an OSE while
`c * min m ((0 + log (1 / δ)) / ε ^ 2) > 0`. -/
theorem exists_isObliviousSubspaceEmbedding_zero_rank_lt (c : ℝ) (hc : 0 < c) :
    ∃ (m s : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsObliviousSubspaceEmbedding μ 0 ε δ ∧
      (s : ℝ) < c * min (m : ℝ) (((0 : ℕ) + Real.log (1 / δ)) / ε ^ 2) := by
  let μ : Measure (Matrix (Fin 0) (Fin 2) ℝ) := Measure.dirac 0
  have hμ : IsObliviousSubspaceEmbedding μ 0 (1 / 4) (1 / 10) := by
    refine ⟨inferInstance, by norm_num, by norm_num, by norm_num, by norm_num, fun W hW ↦ ?_⟩
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    have hmem : (0 : Matrix (Fin 0) (Fin 2) ℝ) ∈
        {S : Matrix (Fin 0) (Fin 2) ℝ | S.IsNormSubspaceEmbedding W (1 / 4)} := by
      refine ⟨by norm_num, by norm_num, fun y hy ↦ ?_⟩
      rw [hWbot, Submodule.mem_bot] at hy
      simp [hy]
    rw [Measure.real_def, Measure.dirac_apply' _ (measurableSet_setOf_isNormSubspaceEmbedding W _),
      Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
    norm_num
  have hlog_pos : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hmin_pos : 0 < min ((2 : ℕ) : ℝ) (((0 : ℕ) + Real.log (1 / (1 / 10 : ℝ))) / (1 / 4) ^ 2) :=
    lt_min (by norm_num) (by positivity)
  exact ⟨2, 0, μ, 1 / 4, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num, hμ,
    by simpa using mul_pos hc hmin_pos⟩

end StructuralAndSharpnessBounds

end Matrix
