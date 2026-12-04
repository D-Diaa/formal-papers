module

public import PaperLib.Analysis.Normed.BilinearTensor.NuclearNorm
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tensor Rank, Border Rank, and the Complex Multiplication Bilinear Operator

This module defines the tensor rank `tensorRank B` and border rank `borderRank B` of a continuous
real bilinear operator `B : U →L[ℝ] V →L[ℝ] W`, proves their core structural properties
(monotonicity, vanishing characterization, exact value `1` on nonzero rank-one operators, exact
rank-`r` reformulation of border rank via zero-padding, sequential and punctured-limit
`nhdsWithin 0 (Set.Ioi 0)` characterizations of border rank, and invariance under linear isometric
equivalences), and establishes complete exact invariants for the complex multiplication bilinear
operator `β_ℂ : ℝ² × ℝ² → ℝ²` (`complexMulBilin`):

* `borderRank complexMulBilin = 3` (proved under standard Lean axioms via the continuous pencil
  discriminant
  `mid(A, B)^2 - 4 det(A) det(B)`, which is nonnegative on all rank-`≤ 2` bilinear maps and equals
  `-4` on `complexMulBilin`);
* `tensorRank complexMulBilin = 3`;
* `tensorNuclearNorm complexMulBilin = 4` (proved via the dual Frobenius contraction functional
  `Λ(T) = ∑ i j k, β_{ijk} (T eᵢ eⱼ)_k`).

We also construct the three classical decompositions of `complexMulBilin`:
* `complexRegularDecomp` (rank `4`, growth factor `4` — nuclear-optimal, not rank-optimal);
* `complexGaussDecomp` (rank `3`, growth factor `2 * (1 + √2)` — rank-optimal, not nuclear-optimal);
* `complexOptimalDecomp` (Dai–Lim cube-roots-of-unity decomposition: rank `3`, growth factor `4` —
  simultaneously rank-optimal and nuclear-optimal).

## Main definitions

* `PaperLib.BilinearTensor.tensorRank`,
  `PaperLib.BilinearTensor.BilinearDecomp.IsTensorRankDecompOf`,
  `PaperLib.BilinearTensor.borderRank`: tensor rank, rank-optimality, and border rank.
* `PaperLib.BilinearTensor.complexEquivEuclidean`, `PaperLib.BilinearTensor.complexMulBilin`:
  real isometric identification `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` and the complex multiplication
  bilinear operator.
* `PaperLib.BilinearTensor.complexRegularDecomp`, `PaperLib.BilinearTensor.complexGaussDecomp`,
  `PaperLib.BilinearTensor.complexOptimalDecomp`: schoolbook, Gauss, and Dai–Lim decompositions.

## Main results

* `PaperLib.BilinearTensor.tensorRank_le_of_isDecompOf`, `PaperLib.BilinearTensor.tensorRank_zero`,
  `PaperLib.BilinearTensor.tensorRank_eq_zero_iff`,
  `PaperLib.BilinearTensor.tensorRank_rankOneBilin_eq_one`,
  `PaperLib.BilinearTensor.exists_isTensorRankDecompOf`,
  `PaperLib.BilinearTensor.tensorRank_congr_isometry`: core tensor-rank theorems.
* `PaperLib.BilinearTensor.borderRank_le_tensorRank`,
  `PaperLib.BilinearTensor.borderRank_eq_sInf_rank_eq`,
  `PaperLib.BilinearTensor.forall_exists_rank_eq_norm_sub_eval_lt_iff_exists_tendsto`,
  `PaperLib.BilinearTensor.forall_exists_rank_eq_norm_sub_eval_lt_iff_exists_tendsto_nhdsWithin`,
  `PaperLib.BilinearTensor.borderRank_congr_isometry`: border-rank characterizations and invariance.
* `PaperLib.BilinearTensor.borderRank_complexMulBilin`,
  `PaperLib.BilinearTensor.tensorRank_complexMulBilin`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_complexMulBilin`: exact invariants of `β_ℂ`.

## References

* J. M. Landsberg, *Tensors: Geometry and Applications*, AMS GSM 128, 2011,
  DOI `10.1090/gsm/128`.
* V. de Silva and L.-H. Lim, *Tensor Rank and the Ill-Posedness of the Best Low-Rank Approximation
  Problem*, SIAM J. Matrix Anal. Appl. 30 (2008), 1084–1127, DOI `10.1137/06066518x`.
* S. Friedland and L.-H. Lim, *Nuclear norm of higher-order tensors*, Math. Comp. 87 (2018),
  1255–1281, DOI `10.1090/mcom/3239`.
-/

public section

open scoped InnerProductSpace Topology

namespace PaperLib.BilinearTensor

section TensorRank

variable {U V W U' V' W' : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
  [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
  [SeminormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The tensor rank of a bounded real bilinear operator `B`: the least `r : ℕ` for which `B`
admits a finite rank-one decomposition of rank `r` (defaulting to `0` if no finite rank-one
decomposition exists). -/
noncomputable def tensorRank (B : U →L[ℝ] V →L[ℝ] W) : ℕ :=
  sInf {r : ℕ | ∃ D : BilinearDecomp U V W, D.IsDecompOf B ∧ D.rank = r}

theorem tensorRank_def (B : U →L[ℝ] V →L[ℝ] W) :
    tensorRank B = sInf {r : ℕ | ∃ D : BilinearDecomp U V W, D.IsDecompOf B ∧ D.rank = r} :=
  by rfl

/-- Any finite rank-one decomposition of `B` gives an upper bound on `tensorRank B`. -/
theorem tensorRank_le_of_isDecompOf {B : U →L[ℝ] V →L[ℝ] W}
    {D : BilinearDecomp U V W} (hD : D.IsDecompOf B) :
    tensorRank B ≤ D.rank :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- The tensor rank of the zero bilinear operator is `0`. -/
@[simp]
theorem tensorRank_zero : tensorRank (0 : U →L[ℝ] V →L[ℝ] W) = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa only [BilinearDecomp.rank_zero] using
      tensorRank_le_of_isDecompOf (D := BilinearDecomp.zero (U := U) (V := V) (W := W)) (by simp)

/-- Predicate asserting that `D` achieves the minimum tensor rank among decompositions of `B`. -/
def BilinearDecomp.IsTensorRankDecompOf (D : BilinearDecomp U V W) (B : U →L[ℝ] V →L[ℝ] W) :
    Prop :=
  D.IsDecompOf B ∧ D.rank = tensorRank B

theorem BilinearDecomp.isTensorRankDecompOf_iff (D : BilinearDecomp U V W)
    (B : U →L[ℝ] V →L[ℝ] W) :
    D.IsTensorRankDecompOf B ↔ D.IsDecompOf B ∧ D.rank = tensorRank B :=
  by rfl

/-- Every decomposable bilinear operator admits a decomposition realizing its tensor rank. -/
theorem exists_isTensorRankDecompOf_of_exists {B : U →L[ℝ] V →L[ℝ] W}
    (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    ∃ D : BilinearDecomp U V W, D.IsTensorRankDecompOf B := by
  have hne : {r : ℕ | ∃ D : BilinearDecomp U V W, D.IsDecompOf B ∧ D.rank = r}.Nonempty :=
    let ⟨D, hD⟩ := hB
    ⟨D.rank, D, hD, rfl⟩
  obtain ⟨D, hD, hrank⟩ := Nat.sInf_mem hne
  exact ⟨D, hD, hrank⟩

/-- A decomposable bilinear operator has tensor rank `0` if and only if it is zero. -/
theorem tensorRank_eq_zero_iff_of_exists {B : U →L[ℝ] V →L[ℝ] W}
    (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    tensorRank B = 0 ↔ B = 0 := by
  constructor
  · intro h0
    obtain ⟨D, hD, hrank⟩ := exists_isTensorRankDecompOf_of_exists hB
    rw [h0] at hrank
    rw [BilinearDecomp.isDecompOf_iff] at hD
    rw [← hD, BilinearDecomp.eval_def]
    have hfin : IsEmpty (Fin D.rank) := by
      rw [hrank]
      infer_instance
    exact Finset.sum_eq_zero fun i _ ↦ hfin.elim i
  · rintro rfl
    exact tensorRank_zero

/-- Every nonzero rank-one bilinear operator has tensor rank `1`. -/
theorem tensorRank_rankOneBilin_eq_one {φ : StrongDual ℝ U} {ψ : StrongDual ℝ V} {w : W}
    (hne : rankOneBilin φ ψ w ≠ 0) :
    tensorRank (rankOneBilin φ ψ w) = 1 := by
  have hle : tensorRank (rankOneBilin φ ψ w) ≤ 1 := by
    simpa only [BilinearDecomp.rank_single] using
      tensorRank_le_of_isDecompOf (D := BilinearDecomp.single φ ψ w) (by simp)
  have hne0 : tensorRank (rankOneBilin φ ψ w) ≠ 0 := by
    intro h0
    exact hne ((tensorRank_eq_zero_iff_of_exists ⟨BilinearDecomp.single φ ψ w, by simp⟩).mp h0)
  omega

/-- The tensor rank is invariant under transport along linear isometric equivalences. -/
@[simp]
theorem tensorRank_congr_isometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    tensorRank (congrBilinIsometry eU eV eW B) = tensorRank B := by
  unfold tensorRank
  congr 1
  ext r
  constructor
  · rintro ⟨D', hD', rfl⟩
    refine ⟨D'.mapIsometry eU.symm eV.symm eW.symm, ?_, by simp⟩
    rw [BilinearDecomp.isDecompOf_iff] at hD' ⊢
    simp [hD']
  · rintro ⟨D, hD, rfl⟩
    refine ⟨D.mapIsometry eU eV eW, ?_, by simp⟩
    rw [BilinearDecomp.isDecompOf_iff] at hD ⊢
    simp [hD]

end TensorRank

section BorderRank

variable {U V W U' V' W' : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
  [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
  [SeminormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The border rank of a bounded real bilinear operator `B`: the least `r : ℕ` such that `B` can
be approximated arbitrarily closely in operator norm by finite rank-one decompositions of rank
at most `r`. -/
noncomputable def borderRank (B : U →L[ℝ] V →L[ℝ] W) : ℕ :=
  sInf {r : ℕ | ∀ ε > 0, ∃ D : BilinearDecomp U V W, D.rank ≤ r ∧ ‖B - D.eval‖ < ε}

theorem borderRank_def (B : U →L[ℝ] V →L[ℝ] W) :
    borderRank B =
      sInf {r : ℕ | ∀ ε > 0, ∃ D : BilinearDecomp U V W, D.rank ≤ r ∧ ‖B - D.eval‖ < ε} :=
  by rfl

/-- Any finite rank-one decomposition of `B` bounds `borderRank B` from above by its rank. -/
theorem borderRank_le_of_isDecompOf {B : U →L[ℝ] V →L[ℝ] W}
    {D : BilinearDecomp U V W} (hD : D.IsDecompOf B) :
    borderRank B ≤ D.rank := by
  refine Nat.sInf_le fun ε hε ↦ ⟨D, le_rfl, ?_⟩
  rw [BilinearDecomp.isDecompOf_iff] at hD
  simpa [hD] using hε

/-- The border rank of the zero bilinear operator is `0`. -/
@[simp]
theorem borderRank_zero : borderRank (0 : U →L[ℝ] V →L[ℝ] W) = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa only [BilinearDecomp.rank_zero] using
      borderRank_le_of_isDecompOf (D := BilinearDecomp.zero (U := U) (V := V) (W := W)) (by simp)

/-- For any decomposable bilinear operator `B`, `borderRank B ≤ tensorRank B`. -/
theorem borderRank_le_tensorRank_of_exists {B : U →L[ℝ] V →L[ℝ] W}
    (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    borderRank B ≤ tensorRank B := by
  obtain ⟨D, hD, hrank⟩ := exists_isTensorRankDecompOf_of_exists hB
  exact hrank ▸ borderRank_le_of_isDecompOf hD

/-- Border rank equals the infimum of ranks `r` admitting exact rank-`r` approximations, via
zero-padding. -/
theorem borderRank_eq_sInf_rank_eq (B : U →L[ℝ] V →L[ℝ] W) :
    borderRank B =
      sInf {r : ℕ | ∀ ε > 0, ∃ D : BilinearDecomp U V W, D.rank = r ∧ ‖B - D.eval‖ < ε} := by
  rw [borderRank_def]
  congr 1
  ext r
  constructor
  · intro h ε hε
    obtain ⟨D, hle, hdist⟩ := h ε hε
    refine ⟨D.padZero (r - D.rank), ?_, ?_⟩
    · simp only [BilinearDecomp.rank_padZero]
      omega
    · simpa only [BilinearDecomp.eval_padZero] using hdist
  · intro h ε hε
    obtain ⟨D, heq, hdist⟩ := h ε hε
    exact ⟨D, heq.le, hdist⟩

/-- Sequential characterization of border-rank-`≤ r` approximation. -/
theorem forall_exists_rank_eq_norm_sub_eval_lt_iff_exists_tendsto
    (B : U →L[ℝ] V →L[ℝ] W) (r : ℕ) :
    (∀ ε > 0, ∃ D : BilinearDecomp U V W, D.rank = r ∧ ‖B - D.eval‖ < ε) ↔
      ∃ D : ℕ → BilinearDecomp U V W,
        (∀ n, (D n).rank = r) ∧ Filter.Tendsto (fun n ↦ (D n).eval) Filter.atTop (nhds B) := by
  constructor
  · intro h
    have hex : ∀ n : ℕ, ∃ D : BilinearDecomp U V W,
        D.rank = r ∧ ‖B - D.eval‖ < 1 / ((n : ℝ) + 1) := fun n ↦
      h (1 / ((n : ℝ) + 1)) (by positivity)
    choose D hrank hdist using hex
    refine ⟨D, hrank, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine (hdist n).trans_le ?_
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hn 1
    exact hle.trans hN.le
  · rintro ⟨D, hrank, htend⟩ ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨D N, hrank N, ?_⟩
    have h := hN N le_rfl
    rwa [dist_eq_norm, norm_sub_rev] at h

/-- Punctured-right-limit (`t → 0⁺`) characterization of border-rank-`≤ r` approximation. -/
theorem forall_exists_rank_eq_norm_sub_eval_lt_iff_exists_tendsto_nhdsWithin
    (B : U →L[ℝ] V →L[ℝ] W) (r : ℕ) :
    (∀ ε > 0, ∃ D : BilinearDecomp U V W, D.rank = r ∧ ‖B - D.eval‖ < ε) ↔
      ∃ D : ℝ → BilinearDecomp U V W,
        (∀ t > 0, (D t).rank = r) ∧
          Filter.Tendsto (fun t ↦ (D t).eval) (nhdsWithin 0 (Set.Ioi 0)) (nhds B) := by
  classical
  constructor
  · intro h
    let D : ℝ → BilinearDecomp U V W := fun t ↦
      if ht : 0 < t then Classical.choose (h t ht) else BilinearDecomp.zero.padZero r
    refine ⟨D, fun t ht ↦ ?_, ?_⟩
    · simp only [D, ht, ↓reduceDIte]
      exact (Classical.choose_spec (h t ht)).1
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε, hε, fun t ht hdist ↦ ?_⟩
      have ht_pos : 0 < t := ht
      simp only [D, ht_pos, ↓reduceDIte]
      rw [dist_eq_norm, norm_sub_rev]
      have hspec := (Classical.choose_spec (h t ht_pos)).2
      have ht_lt : t < ε := by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos ht_pos] using hdist
      exact hspec.trans ht_lt
  · rintro ⟨D, hrank, htend⟩ ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hmap⟩ := htend ε hε
    have ht_pos : 0 < δ / 2 := half_pos hδ
    have ht_dist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith
    refine ⟨D (δ / 2), hrank (δ / 2) ht_pos, ?_⟩
    have h := hmap ht_pos ht_dist
    rwa [dist_eq_norm, norm_sub_rev] at h

/-- The border rank is invariant under transport along linear isometric equivalences. -/
@[simp]
theorem borderRank_congr_isometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    borderRank (congrBilinIsometry eU eV eW B) = borderRank B := by
  rw [borderRank_def, borderRank_def]
  congr 1
  ext r
  constructor
  · intro h ε hε
    obtain ⟨D', hle, hdist⟩ := h ε hε
    refine ⟨D'.mapIsometry eU.symm eV.symm eW.symm, by simpa using hle, ?_⟩
    have hnorm :
        ‖B - (D'.mapIsometry eU.symm eV.symm eW.symm).eval‖ =
          ‖congrBilinIsometry eU eV eW B - D'.eval‖ := by
      rw [BilinearDecomp.eval_mapIsometry, ← norm_congrBilinIsometry eU eV eW]
      simp only [congrBilinIsometry_sub, congrBilinIsometry_self_symm]
    rwa [hnorm]
  · intro h ε hε
    obtain ⟨D, hle, hdist⟩ := h ε hε
    refine ⟨D.mapIsometry eU eV eW, by simpa using hle, ?_⟩
    have hnorm :
        ‖congrBilinIsometry eU eV eW B - (D.mapIsometry eU eV eW).eval‖ = ‖B - D.eval‖ := by
      rw [BilinearDecomp.eval_mapIsometry, ← congrBilinIsometry_sub, norm_congrBilinIsometry]
    rwa [hnorm]

end BorderRank

section FiniteDimensionalRank

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On finite-dimensional domain spaces, every continuous bilinear map admits a rank-optimal
decomposition. -/
theorem exists_isTensorRankDecompOf (B : U →L[ℝ] V →L[ℝ] W) :
    ∃ D : BilinearDecomp U V W, D.IsTensorRankDecompOf B :=
  let ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  exists_isTensorRankDecompOf_of_exists ⟨D, hD⟩

/-- On finite-dimensional domain spaces, `tensorRank B = 0 ↔ B = 0`. -/
@[simp]
theorem tensorRank_eq_zero_iff (B : U →L[ℝ] V →L[ℝ] W) :
    tensorRank B = 0 ↔ B = 0 :=
  let ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  tensorRank_eq_zero_iff_of_exists ⟨D, hD⟩

/-- On finite-dimensional domain spaces, `borderRank B ≤ tensorRank B`. -/
theorem borderRank_le_tensorRank (B : U →L[ℝ] V →L[ℝ] W) :
    borderRank B ≤ tensorRank B :=
  let ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  borderRank_le_tensorRank_of_exists ⟨D, hD⟩

end FiniteDimensionalRank

section ComplexMultiplication

/-- The canonical real linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`z ↦ (Re z, Im z)`. -/
noncomputable def complexEquivEuclidean : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := euclideanVec2 z.re z.im
  invFun x := ⟨x.ofLp 0, x.ofLp 1⟩
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' c z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    change ‖euclideanVec2 z.re z.im‖ = ‖z‖
    rw [norm_euclideanVec2, Complex.norm_def, Complex.normSq_apply]
    simp [sq]

@[simp]
theorem complexEquivEuclidean_apply_zero (z : ℂ) :
    (complexEquivEuclidean z).ofLp 0 = z.re := by
  simp [complexEquivEuclidean]

@[simp]
theorem complexEquivEuclidean_apply_one (z : ℂ) :
    (complexEquivEuclidean z).ofLp 1 = z.im := by
  simp [complexEquivEuclidean]

@[simp]
theorem complexEquivEuclidean_symm_re (x : EuclideanSpace ℝ (Fin 2)) :
    (complexEquivEuclidean.symm x).re = x.ofLp 0 :=
  by rfl

@[simp]
theorem complexEquivEuclidean_symm_im (x : EuclideanSpace ℝ (Fin 2)) :
    (complexEquivEuclidean.symm x).im = x.ofLp 1 :=
  by rfl

private lemma complexMul_norm_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanVec2 (u.ofLp 0 * v.ofLp 0 - u.ofLp 1 * v.ofLp 1)
      (u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0)‖ = ‖u‖ * ‖v‖ := by
  have hsq :
      ‖euclideanVec2 (u.ofLp 0 * v.ofLp 0 - u.ofLp 1 * v.ofLp 1)
        (u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0)‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_euclideanVec2, mul_pow]
    have hu : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
      simpa only [euclideanVec2_eta] using norm_sq_euclideanVec2 (u.ofLp 0) (u.ofLp 1)
    have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
      simpa only [euclideanVec2_eta] using norm_sq_euclideanVec2 (v.ofLp 0) (v.ofLp 1)
    rw [hu, hv]
    ring
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    at hsqrt

/-- The complex multiplication bilinear operator `β_ℂ : ℝ² × ℝ² → ℝ²`, mapping
`((u₀, u₁), (v₀, v₁))` to `(u₀ v₀ - u₁ v₁, u₀ v₁ + u₁ v₀)`. -/
noncomputable def complexMulBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v ↦ euclideanVec2 (u.ofLp 0 * v.ofLp 0 - u.ofLp 1 * v.ofLp 1)
        (u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0))
      (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring))
    1
    (fun u v ↦ by
      simp only [LinearMap.mk₂_apply, one_mul, complexMul_norm_eq, le_rfl])

@[simp]
theorem complexMulBilin_apply_zero (u v : EuclideanSpace ℝ (Fin 2)) :
    (complexMulBilin u v).ofLp 0 = u.ofLp 0 * v.ofLp 0 - u.ofLp 1 * v.ofLp 1 := by
  simp [complexMulBilin]

@[simp]
theorem complexMulBilin_apply_one (u v : EuclideanSpace ℝ (Fin 2)) :
    (complexMulBilin u v).ofLp 1 = u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0 := by
  simp [complexMulBilin]

/-- `complexMulBilin` realizes complex multiplication under `complexEquivEuclidean`. -/
theorem complexMulBilin_complexEquivEuclidean (z w : ℂ) :
    complexMulBilin (complexEquivEuclidean z) (complexEquivEuclidean w) =
      complexEquivEuclidean (z * w) := by
  ext i
  fin_cases i <;> simp [Complex.mul_re, Complex.mul_im]

/-- Multiplicativity of the Euclidean norm under `complexMulBilin`. -/
theorem norm_complexMulBilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖complexMulBilin u v‖ = ‖u‖ * ‖v‖ :=
  complexMul_norm_eq u v

/-- The bilinear operator norm of `complexMulBilin` is `1`. -/
@[simp]
theorem norm_complexMulBilin : ‖complexMulBilin‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [norm_complexMulBilin_apply, one_mul]
  · let e₀ := euclideanVec2 1 0
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_euclideanVec2]
      norm_num
    have h := (complexMulBilin e₀).le_opNorm e₀
    have h2 := complexMulBilin.le_opNorm e₀
    rw [norm_complexMulBilin_apply, he₀, mul_one, mul_one] at h
    rw [he₀, mul_one] at h2
    exact h.trans h2

/-- The schoolbook rank-`4` decomposition of complex multiplication (growth factor `4`). -/
noncomputable def complexRegularDecomp :
    BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) where
  rank := 4
  φ := ![euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 0 1),
         euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 0 1)]
  ψ := ![euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 0 1),
         euclideanLinearFunctional (euclideanVec2 0 1),
         euclideanLinearFunctional (euclideanVec2 1 0)]
  w := ![euclideanVec2 1 0, euclideanVec2 (-1) 0, euclideanVec2 0 1, euclideanVec2 0 1]

@[simp]
theorem rank_complexRegularDecomp : complexRegularDecomp.rank = 4 :=
  by rfl

/-- `complexRegularDecomp` evaluates to `complexMulBilin`. -/
theorem isDecompOf_complexRegularDecomp : complexRegularDecomp.IsDecompOf complexMulBilin := by
  rw [BilinearDecomp.isDecompOf_iff]
  ext u v i
  rw [BilinearDecomp.eval_apply]
  change (∑ j : Fin 4,
      (complexRegularDecomp.φ j u * complexRegularDecomp.ψ j v) •
        complexRegularDecomp.w j).ofLp i = (complexMulBilin u v).ofLp i
  rw [Fin.sum_univ_four]
  simp only [complexRegularDecomp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    euclideanLinearFunctional_apply_eq_sum, Fin.sum_univ_two, euclideanVec2_zero,
    euclideanVec2_one]
  fin_cases i <;> simp [sub_eq_add_neg]

/-- The growth factor of `complexRegularDecomp` is `4`. -/
theorem growthFactor_complexRegularDecomp : complexRegularDecomp.growthFactor = 4 := by
  rw [BilinearDecomp.growthFactor_def]
  change ∑ j : Fin 4,
      ‖complexRegularDecomp.φ j‖ * ‖complexRegularDecomp.ψ j‖ * ‖complexRegularDecomp.w j‖ = 4
  rw [Fin.sum_univ_four]
  simp only [complexRegularDecomp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    norm_euclideanLinearFunctional, norm_euclideanVec2]
  norm_num

/-- Gauss's classical rank-`3` decomposition of complex multiplication (growth factor
`2 * (1 + √2)`). -/
noncomputable def complexGaussDecomp :
    BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) where
  rank := 3
  φ := ![euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 0 1),
         euclideanLinearFunctional (euclideanVec2 1 1)]
  ψ := ![euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 0 1),
         euclideanLinearFunctional (euclideanVec2 1 1)]
  w := ![euclideanVec2 1 (-1), euclideanVec2 (-1) (-1), euclideanVec2 0 1]

@[simp]
theorem rank_complexGaussDecomp : complexGaussDecomp.rank = 3 :=
  by rfl

/-- `complexGaussDecomp` evaluates to `complexMulBilin`. -/
theorem isDecompOf_complexGaussDecomp : complexGaussDecomp.IsDecompOf complexMulBilin := by
  rw [BilinearDecomp.isDecompOf_iff]
  ext u v i
  rw [BilinearDecomp.eval_apply]
  change (∑ j : Fin 3,
      (complexGaussDecomp.φ j u * complexGaussDecomp.ψ j v) •
        complexGaussDecomp.w j).ofLp i = (complexMulBilin u v).ofLp i
  rw [Fin.sum_univ_three]
  simp only [complexGaussDecomp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    euclideanLinearFunctional_apply_eq_sum, Fin.sum_univ_two, euclideanVec2_zero,
    euclideanVec2_one]
  fin_cases i <;> simp <;> ring

/-- The growth factor of `complexGaussDecomp` is `2 * (1 + √2)`. -/
theorem growthFactor_complexGaussDecomp :
    complexGaussDecomp.growthFactor = 2 * (1 + √2) := by
  rw [BilinearDecomp.growthFactor_def]
  change ∑ j : Fin 3,
      ‖complexGaussDecomp.φ j‖ * ‖complexGaussDecomp.ψ j‖ * ‖complexGaussDecomp.w j‖ =
    2 * (1 + √2)
  rw [Fin.sum_univ_three]
  simp only [complexGaussDecomp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    norm_euclideanLinearFunctional, norm_euclideanVec2]
  have h2 : √((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = √2 := by norm_num
  have h2a : √((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) = √2 := by norm_num
  have h2b : √((-1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) = √2 := by norm_num
  have h1a : √((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 := by norm_num
  have h1b : √((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 := by norm_num
  rw [h2, h2a, h2b, h1a, h1b]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- The Dai–Lim symmetric rank-`3` decomposition of complex multiplication built from the cube
roots of unity, simultaneously achieving minimum rank `3` and minimum nuclear norm `4`. -/
noncomputable def complexOptimalDecomp :
    BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) where
  rank := 3
  φ := ![euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 (-(1 / 2)) (√3 / 2)),
         euclideanLinearFunctional (euclideanVec2 (-(1 / 2)) (-(√3 / 2)))]
  ψ := ![euclideanLinearFunctional (euclideanVec2 1 0),
         euclideanLinearFunctional (euclideanVec2 (-(1 / 2)) (√3 / 2)),
         euclideanLinearFunctional (euclideanVec2 (-(1 / 2)) (-(√3 / 2)))]
  w := ![euclideanVec2 (4 / 3) 0,
         euclideanVec2 (-(2 / 3)) (-(2 * √3 / 3)),
         euclideanVec2 (-(2 / 3)) (2 * √3 / 3)]

@[simp]
theorem rank_complexOptimalDecomp : complexOptimalDecomp.rank = 3 :=
  by rfl

/-- `complexOptimalDecomp` evaluates to `complexMulBilin`. -/
theorem isDecompOf_complexOptimalDecomp : complexOptimalDecomp.IsDecompOf complexMulBilin := by
  rw [BilinearDecomp.isDecompOf_iff]
  ext u v i
  rw [BilinearDecomp.eval_apply]
  change (∑ j : Fin 3,
      (complexOptimalDecomp.φ j u * complexOptimalDecomp.ψ j v) •
        complexOptimalDecomp.w j).ofLp i = (complexMulBilin u v).ofLp i
  rw [Fin.sum_univ_three]
  simp only [complexOptimalDecomp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    euclideanLinearFunctional_apply_eq_sum, Fin.sum_univ_two, euclideanVec2_zero,
    euclideanVec2_one]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanVec2_zero, complexMulBilin_apply_zero]
    ring_nf
    rw [hsq3]
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanVec2_one, complexMulBilin_apply_one]
    ring_nf
    rw [hsq3]
    ring

/-- The growth factor of `complexOptimalDecomp` is `4`. -/
theorem growthFactor_complexOptimalDecomp : complexOptimalDecomp.growthFactor = 4 := by
  rw [BilinearDecomp.growthFactor_def]
  change ∑ j : Fin 3,
      ‖complexOptimalDecomp.φ j‖ * ‖complexOptimalDecomp.ψ j‖ * ‖complexOptimalDecomp.w j‖ = 4
  rw [Fin.sum_univ_three]
  simp only [complexOptimalDecomp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    norm_euclideanLinearFunctional, norm_euclideanVec2]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (-(1 / 2 : ℝ)) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    have : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq3]; norm_num
    linarith
  have h2 : (-(1 / 2 : ℝ)) ^ 2 + (-(√3 / 2)) ^ 2 = 1 := by
    have : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, div_pow, hsq3]; norm_num
    linarith
  have h3 : (-(2 / 3 : ℝ)) ^ 2 + (-(2 * √3 / 3)) ^ 2 = 16 / 9 := by
    have : (-(2 * √3 / 3)) ^ 2 = 4 / 3 := by rw [neg_sq, div_pow, mul_pow, hsq3]; norm_num
    linarith
  have h4 : (-(2 / 3 : ℝ)) ^ 2 + (2 * √3 / 3) ^ 2 = 16 / 9 := by
    have : (2 * √3 / 3) ^ 2 = 4 / 3 := by rw [div_pow, mul_pow, hsq3]; norm_num
    linarith
  have h0 : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have h0w : (4 / 3 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 16 / 9 := by norm_num
  rw [h0, h0w, h1, h2, h3, h4]
  have hs16 : √(16 / 9 : ℝ) = 4 / 3 := by
    rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_one, hs16]
  norm_num

/-! ### Pencil Discriminant and Exact Border Rank / Tensor Rank of `complexMulBilin` -/

private noncomputable def pencilEntry
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (i j k : Fin 2) : ℝ :=
  (T (if i = 0 then euclideanVec2 1 0 else euclideanVec2 0 1)
     (if j = 0 then euclideanVec2 1 0 else euclideanVec2 0 1)).ofLp k

private lemma continuous_pencilEntry (i j k : Fin 2) :
    Continuous (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) ↦ pencilEntry T i j k) := by
  let u : EuclideanSpace ℝ (Fin 2) := if i = 0 then euclideanVec2 1 0 else euclideanVec2 0 1
  let v : EuclideanSpace ℝ (Fin 2) := if j = 0 then euclideanVec2 1 0 else euclideanVec2 0 1
  have h1 : Continuous (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) ↦ T u) :=
    (ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) u).continuous
  have h2 : Continuous (fun S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ S v) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).continuous
  have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k) :=
    (EuclideanSpace.proj k).continuous
  exact h3.comp (h2.comp h1)

private noncomputable def pencilDisc
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  let a00 := pencilEntry T 0 0 0
  let a01 := pencilEntry T 0 1 0
  let a10 := pencilEntry T 1 0 0
  let a11 := pencilEntry T 1 1 0
  let b00 := pencilEntry T 0 0 1
  let b01 := pencilEntry T 0 1 1
  let b10 := pencilEntry T 1 0 1
  let b11 := pencilEntry T 1 1 1
  let mid := a00 * b11 + b00 * a11 - a01 * b10 - b01 * a10
  let detA := a00 * a11 - a01 * a10
  let detB := b00 * b11 - b01 * b10
  mid ^ 2 - 4 * detA * detB

private lemma continuous_pencilDisc : Continuous pencilDisc := by
  unfold pencilDisc
  have c000 := continuous_pencilEntry 0 0 0
  have c010 := continuous_pencilEntry 0 1 0
  have c100 := continuous_pencilEntry 1 0 0
  have c110 := continuous_pencilEntry 1 1 0
  have c001 := continuous_pencilEntry 0 0 1
  have c011 := continuous_pencilEntry 0 1 1
  have c101 := continuous_pencilEntry 1 0 1
  have c111 := continuous_pencilEntry 1 1 1
  fun_prop

private lemma pencilDisc_complexMulBilin : pencilDisc complexMulBilin = -4 := by
  simp only [pencilDisc, pencilEntry, Fin.isValue, ↓reduceIte, one_ne_zero,
    complexMulBilin_apply_zero, complexMulBilin_apply_one, euclideanVec2_zero, euclideanVec2_one]
  norm_num

private lemma pencilDisc_eval_nonneg_of_rank_eq_two
    (D : BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))
    (hrank : D.rank = 2) :
    0 ≤ pencilDisc D.eval := by
  let e₀ := euclideanVec2 1 0
  let e₁ := euclideanVec2 0 1
  let idx0 : Fin D.rank := ⟨0, by omega⟩
  let idx1 : Fin D.rank := ⟨1, by omega⟩
  have hsum : ∀ u v : EuclideanSpace ℝ (Fin 2),
      D.eval u v =
        (D.φ idx0 u * D.ψ idx0 v) • D.w idx0 + (D.φ idx1 u * D.ψ idx1 v) • D.w idx1 := by
    intro u v
    rw [BilinearDecomp.eval_apply]
    have hfin : (Finset.univ : Finset (Fin D.rank)) = {idx0, idx1} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx : x.val < 2 := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
      · left
        exact Fin.ext (Nat.lt_one_iff.mp hlt)
      · right
        exact Fin.ext heq
    have hne : idx0 ≠ idx1 := fun h ↦ by
      have := congrArg Fin.val h
      simp [idx0, idx1] at this
    rw [hfin, Finset.sum_pair hne]
  let a0 := D.φ idx0 e₀
  let b0 := D.φ idx0 e₁
  let c0 := D.ψ idx0 e₀
  let d0 := D.ψ idx0 e₁
  let x0 := (D.w idx0).ofLp 0
  let y0 := (D.w idx0).ofLp 1
  let a1 := D.φ idx1 e₀
  let b1 := D.φ idx1 e₁
  let c1 := D.ψ idx1 e₀
  let d1 := D.ψ idx1 e₁
  let x1 := (D.w idx1).ofLp 0
  let y1 := (D.w idx1).ofLp 1
  have hident :
      pencilDisc D.eval =
        ((a0 * b1 - a1 * b0) * (c0 * d1 - c1 * d0) * (x0 * y1 - x1 * y0)) ^ 2 := by
    simp only [pencilDisc, pencilEntry, Fin.isValue, ↓reduceIte, one_ne_zero]
    simp only [hsum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change
      ((a0 * c0 * x0 + a1 * c1 * x1) * (b0 * d0 * y0 + b1 * d1 * y1) +
        (a0 * c0 * y0 + a1 * c1 * y1) * (b0 * d0 * x0 + b1 * d1 * x1) -
        (a0 * d0 * x0 + a1 * d1 * x1) * (b0 * c0 * y0 + b1 * c1 * y1) -
        (a0 * d0 * y0 + a1 * d1 * y1) * (b0 * c0 * x0 + b1 * c1 * x1)) ^ 2 -
      4 *
        ((a0 * c0 * x0 + a1 * c1 * x1) * (b0 * d0 * x0 + b1 * d1 * x1) -
          (a0 * d0 * x0 + a1 * d1 * x1) * (b0 * c0 * x0 + b1 * c1 * x1)) *
        ((a0 * c0 * y0 + a1 * c1 * y1) * (b0 * d0 * y0 + b1 * d1 * y1) -
          (a0 * d0 * y0 + a1 * d1 * y1) * (b0 * c0 * y0 + b1 * c1 * y1)) =
      ((a0 * b1 - a1 * b0) * (c0 * d1 - c1 * d0) * (x0 * y1 - x1 * y0)) ^ 2
    ring
  rw [hident]
  exact sq_nonneg _

/-- Exact border rank of complex multiplication: `borderRank complexMulBilin = 3`. -/
theorem borderRank_complexMulBilin : borderRank complexMulBilin = 3 := by
  have hle : borderRank complexMulBilin ≤ 3 :=
    borderRank_le_of_isDecompOf isDecompOf_complexOptimalDecomp
  have hge : 3 ≤ borderRank complexMulBilin := by
    rw [borderRank_eq_sInf_rank_eq]
    have hne :
        {r : ℕ | ∀ ε > 0, ∃ D : BilinearDecomp (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
            D.rank = r ∧ ‖complexMulBilin - D.eval‖ < ε}.Nonempty :=
      ⟨3, fun ε hε ↦ ⟨complexOptimalDecomp, rfl, by
        have h := isDecompOf_complexOptimalDecomp
        rw [BilinearDecomp.isDecompOf_iff] at h
        simpa [h] using hε⟩⟩
    refine le_csInf hne fun r hr ↦ ?_
    by_contra hlt
    have hr2 : r ≤ 2 := by omega
    have hr2_approx :
        ∀ ε > 0, ∃ D : BilinearDecomp (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
            D.rank = 2 ∧ ‖complexMulBilin - D.eval‖ < ε := by
      intro ε hε
      obtain ⟨D, hrank, hdist⟩ := hr ε hε
      refine ⟨D.padZero (2 - r), ?_, by simpa only [BilinearDecomp.eval_padZero] using hdist⟩
      simp only [BilinearDecomp.rank_padZero, hrank]
      omega
    obtain ⟨Dseq, hrank, htend⟩ :=
      (forall_exists_rank_eq_norm_sub_eval_lt_iff_exists_tendsto complexMulBilin 2).mp hr2_approx
    have hdisc_tend :
        Filter.Tendsto (fun n ↦ pencilDisc (Dseq n).eval) Filter.atTop
          (nhds (pencilDisc complexMulBilin)) :=
      (continuous_pencilDisc.tendsto complexMulBilin).comp htend
    have hnonneg : 0 ≤ pencilDisc complexMulBilin :=
      ge_of_tendsto' hdisc_tend fun n ↦ pencilDisc_eval_nonneg_of_rank_eq_two (Dseq n) (hrank n)
    rw [pencilDisc_complexMulBilin] at hnonneg
    norm_num at hnonneg
  exact le_antisymm hle hge

/-- Exact tensor rank of complex multiplication: `tensorRank complexMulBilin = 3`. -/
theorem tensorRank_complexMulBilin : tensorRank complexMulBilin = 3 := by
  have hle : tensorRank complexMulBilin ≤ 3 :=
    tensorRank_le_of_isDecompOf isDecompOf_complexOptimalDecomp
  have hge : 3 ≤ tensorRank complexMulBilin := by
    calc
      3 = borderRank complexMulBilin := borderRank_complexMulBilin.symm
      _ ≤ tensorRank complexMulBilin := borderRank_le_tensorRank complexMulBilin
  exact le_antisymm hle hge

/-- Exact tensor nuclear norm of complex multiplication:
`tensorNuclearNorm complexMulBilin = 4`. -/
theorem tensorNuclearNorm_complexMulBilin : tensorNuclearNorm complexMulBilin = 4 := by
  have hle : tensorNuclearNorm complexMulBilin ≤ 4 := by
    rw [← growthFactor_complexOptimalDecomp]
    exact tensorNuclearNorm_le_growthFactor_of_isDecompOf isDecompOf_complexOptimalDecomp
  let e₀ := euclideanVec2 1 0
  let e₁ := euclideanVec2 0 1
  let Λ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦
        (T e₀ e₀).ofLp 0 - (T e₁ e₁).ofLp 0 + (T e₀ e₁).ofLp 1 + (T e₁ e₀).ofLp 1
      map_add' := fun T₁ T₂ ↦ by simp; ring
      map_smul' := fun c T ↦ by simp; ring }
  have hΛ_complex : Λ complexMulBilin = 4 := by
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, e₀, e₁, complexMulBilin_apply_zero,
      complexMulBilin_apply_one, euclideanVec2_zero, euclideanVec2_one]
    norm_num
  have hΛ_rankOne : ∀ (φ ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (w : EuclideanSpace ℝ (Fin 2)),
      Λ (rankOneBilin φ ψ w) ≤ 1 * (‖φ‖ * ‖ψ‖ * ‖w‖) := by
    intro φ ψ w
    obtain ⟨u, rfl⟩ := exists_eq_euclideanLinearFunctional φ
    obtain ⟨v, rfl⟩ := exists_eq_euclideanLinearFunctional ψ
    have hval : Λ (rankOneBilin (euclideanLinearFunctional u) (euclideanLinearFunctional v) w) =
        ⟪complexMulBilin u v, w⟫_ℝ := by
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, rankOneBilin_apply, PiLp.smul_apply,
        smul_eq_mul, euclideanLinearFunctional_apply_eq_sum, Fin.sum_univ_two, e₀, e₁,
        euclideanVec2_zero, euclideanVec2_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        complexMulBilin_apply_zero, complexMulBilin_apply_one]
      ring
    rw [hval, one_mul, norm_euclideanLinearFunctional, norm_euclideanLinearFunctional,
      ← norm_complexMulBilin_apply u v]
    exact real_inner_le_norm (complexMulBilin u v) w
  have hge : 4 ≤ tensorNuclearNorm complexMulBilin := by
    have h := le_tensorNuclearNorm_of_dual Λ zero_lt_one hΛ_rankOne complexMulBilin
    rwa [hΛ_complex, div_one] at h
  exact le_antisymm hle hge

/-- `complexOptimalDecomp` is simultaneously rank-optimal and nuclear-optimal for
`complexMulBilin`. -/
theorem complexOptimalDecomp_isTensorRank_and_isNuclear :
    complexOptimalDecomp.IsTensorRankDecompOf complexMulBilin ∧
      complexOptimalDecomp.IsNuclearDecompOf complexMulBilin := by
  rw [BilinearDecomp.isNuclearDecompOf_iff]
  refine ⟨⟨isDecompOf_complexOptimalDecomp, ?_⟩, ⟨isDecompOf_complexOptimalDecomp, ?_⟩⟩
  · rw [rank_complexOptimalDecomp, tensorRank_complexMulBilin]
  · rw [growthFactor_complexOptimalDecomp, tensorNuclearNorm_complexMulBilin]

/-- Separation witness: `complexGaussDecomp` is rank-optimal (`rank = 3`) for `complexMulBilin`,
yet strictly fails nuclear optimality (`2 * (1 + √2) > 4`). -/
theorem complexGaussDecomp_isTensorRank_and_not_isNuclear :
    complexGaussDecomp.IsTensorRankDecompOf complexMulBilin ∧
      ¬ complexGaussDecomp.IsNuclearDecompOf complexMulBilin := by
  refine ⟨⟨isDecompOf_complexGaussDecomp,
    by rw [rank_complexGaussDecomp, tensorRank_complexMulBilin]⟩, ?_⟩
  intro h
  have hgf := ((BilinearDecomp.isNuclearDecompOf_iff _ _).mp h).2
  rw [growthFactor_complexGaussDecomp, tensorNuclearNorm_complexMulBilin] at hgf
  have hsqrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Separation witness: `complexRegularDecomp` is nuclear-optimal (`growthFactor = 4`) for
`complexMulBilin`, yet strictly fails rank optimality (`rank = 4 > 3`). -/
theorem complexRegularDecomp_isNuclear_and_not_isTensorRank :
    complexRegularDecomp.IsNuclearDecompOf complexMulBilin ∧
      ¬ complexRegularDecomp.IsTensorRankDecompOf complexMulBilin := by
  rw [BilinearDecomp.isNuclearDecompOf_iff]
  refine ⟨⟨isDecompOf_complexRegularDecomp,
    by rw [growthFactor_complexRegularDecomp, tensorNuclearNorm_complexMulBilin]⟩, ?_⟩
  intro h
  have hr := h.2
  rw [rank_complexRegularDecomp, tensorRank_complexMulBilin] at hr
  omega

end ComplexMultiplication

end PaperLib.BilinearTensor
