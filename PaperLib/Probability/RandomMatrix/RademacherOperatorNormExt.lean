module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Non-Asymptotic Operator-Norm Bounds for Symmetric Rademacher Matrices

This module proves non-asymptotic covering-net tail bounds and the linear-in-`√n` expected
Euclidean (`ℓ²`) operator-norm bound `𝔼 ‖E‖ ≤ 18 * √n` for symmetric zero-diagonal Rademacher
random matrices.

1. **Deterministic `1 / 4`-net Rayleigh bound**: Volumetric covering gives a `1 / 4`-net on the
   unit sphere of `EuclideanSpace ℝ V` of size `≤ 9 ^ card V`, bounding `‖B‖` for real symmetric
   `B` by twice the maximum Rayleigh quotient on the net.
2. **Symmetric zero-diagonal Rademacher matrices**: `symmRademacherMatrix` and
   `symmRademacherMatrixRV` build symmetric zero-diagonal matrices from unordered-pair values or
   independent off-diagonal Rademacher random variables indexed by `{e : Sym2 V // ¬ e.IsDiag}`.
3. **Sub-Gaussian Rayleigh & operator-norm tails**: Expanding `⟪y, E y⟫` over unordered pairs
   yields `2`-sub-Gaussianity on the unit sphere and a union bound gives
   `μ.real {ω | t ≤ ‖symmRademacherMatrixRV X ω‖} ≤ 2 * 9 ^ card V * exp (-t ^ 2 / 16)`.
4. **Expected operator norm**: Layer-cake integration splitting at `12 * √(card V)` proves
   `𝔼 ‖E‖ ≤ 18 * √(card V)`.

## Main declarations

* `ProbabilityTheory.exists_sphere_quarter_net_card_le`,
  `ProbabilityTheory.l2_opNorm_le_two_mul_finset_max_rayleigh`
* `ProbabilityTheory.symmRademacherMatrix`, `ProbabilityTheory.symmRademacherMatrixRV`
* `ProbabilityTheory.hasSubgaussianMGF_of_map_eq_rademacherMeasure`,
  `ProbabilityTheory.inner_toEuclideanLin_symmRademacherMatrix`,
  `ProbabilityTheory.inner_toEuclideanLin_symmRademacherMatrixRV`,
  `ProbabilityTheory.sum_sq_symmRademacher_rayleigh_coeff_le`,
  `ProbabilityTheory.hasSubgaussianMGF_symmRademacher_rayleigh`,
  `ProbabilityTheory.symmRademacher_rayleigh_tail`
* `ProbabilityTheory.symmRademacher_opNorm_tail`,
  `ProbabilityTheory.integrable_l2_opNorm_symmRademacher`,
  `ProbabilityTheory.integral_l2_opNorm_symmRademacher_le`,
  `ProbabilityTheory.exists_pos_integral_l2_opNorm_symmRademacher_le`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Deterministic `1 / 4`-Net Rayleigh Bound -/

section NetRayleigh

/-- There exists a `1 / 4`-net `N` contained in the unit sphere of `EuclideanSpace ℝ V` with
cardinality at most `9 ^ Fintype.card V`. -/
theorem exists_sphere_quarter_net_card_le (V : Type*) [Fintype V] :
    ∃ N : Finset (EuclideanSpace ℝ V),
      (N : Set (EuclideanSpace ℝ V)) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ V) 1) N ∧
      (N.card : ℝ) ≤ (9 : ℝ) ^ Fintype.card V := by
  have hη : (1 / 4 : ℝ≥0) ≠ 0 := by norm_num
  obtain ⟨N, hsub, hcov, hcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ V) hη
  refine ⟨N, hsub, hcov, hcard.trans_eq ?_⟩
  rw [finrank_euclideanSpace]; norm_num

/-- The `ℓ²` operator norm of a real symmetric matrix `B` is at most twice the maximum of
`|⟪y, B y⟫|` over any nonempty `1 / 4`-net `N` on the unit sphere. -/
theorem l2_opNorm_le_two_mul_finset_max_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) {N : Finset (EuclideanSpace ℝ V)}
    (hN_sub : (N : Set (EuclideanSpace ℝ V)) ⊆ Metric.sphere 0 1)
    (hN_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ V) 1) N)
    (hN_ne : N.Nonempty) :
    ‖B‖ ≤ 2 * N.sup' hN_ne (fun y ↦ |inner ℝ y (B.toEuclideanLin y)|) := by
  have hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  let M : ℝ := N.sup' hN_ne (fun y ↦ |inner ℝ y (B.toEuclideanLin y)|)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨y₀, hy₀⟩ := hN_ne
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun y ↦ |inner ℝ y (B.toEuclideanLin y)|) hy₀)
  have h_eig : ∀ j : V, ‖hH.eigenvalues j‖ ≤ M + (1 / 2 : ℝ) * ‖B‖ := by
    intro j
    let x : EuclideanSpace ℝ V := hH.eigenvectorBasis j
    have hx_norm : ‖x‖ = 1 := hH.eigenvectorBasis.norm_eq_one j
    have hx_sphere : x ∈ Metric.sphere (0 : EuclideanSpace ℝ V) 1 :=
      mem_sphere_zero_iff_norm.mpr hx_norm
    obtain ⟨y, hyN, hxy⟩ := Set.mem_iUnion₂.mp (hN_cov.subset_iUnion_closedBall hx_sphere)
    have hy_norm : ‖y‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hN_sub hyN
    have hdist : ‖x - y‖ ≤ 1 / 4 := by
      have h' : dist x y ≤ ((1 / 4 : ℝ≥0) : ℝ) := Metric.mem_closedBall.mp hxy
      rw [dist_eq_norm] at h'; norm_num at h'; exact h'
    have hx_rayleigh : |inner ℝ x (B.toEuclideanLin x)| = ‖hH.eigenvalues j‖ := by
      have hBx : B.toEuclideanLin x = hH.eigenvalues j • x := hH.toEuclideanLin_eigenvectorBasis j
      rw [hBx, inner_smul_right, hH.eigenvectorBasis.inner_eq_one j, mul_one, Real.norm_eq_abs]
    have hsplit : inner ℝ x (B.toEuclideanLin x) =
        inner ℝ y (B.toEuclideanLin y) + inner ℝ (x - y) (B.toEuclideanLin x) +
          inner ℝ y (B.toEuclideanLin (x - y)) := by
      rw [map_sub, inner_sub_right, inner_sub_left]; ring
    have hlin_bound : ∀ z : EuclideanSpace ℝ V, ‖B.toEuclideanLin z‖ ≤ ‖B‖ * ‖z‖ := fun z ↦ by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm z
    have hterm1 : |inner ℝ y (B.toEuclideanLin y)| ≤ M :=
      Finset.le_sup' (fun u ↦ |inner ℝ u (B.toEuclideanLin u)|) hyN
    have hterm2 : |inner ℝ (x - y) (B.toEuclideanLin x)| ≤ (1 / 4 : ℝ) * ‖B‖ := by
      calc |inner ℝ (x - y) (B.toEuclideanLin x)|
          ≤ ‖x - y‖ * ‖B.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 / 4 : ℝ) * (‖B‖ * ‖x‖) := by gcongr; exact hlin_bound x
        _ = (1 / 4 : ℝ) * ‖B‖ := by rw [hx_norm, mul_one]
    have hterm3 : |inner ℝ y (B.toEuclideanLin (x - y))| ≤ (1 / 4 : ℝ) * ‖B‖ := by
      calc |inner ℝ y (B.toEuclideanLin (x - y))|
          ≤ ‖y‖ * ‖B.toEuclideanLin (x - y)‖ := abs_real_inner_le_norm _ _
        _ = ‖B.toEuclideanLin (x - y)‖ := by rw [hy_norm, one_mul]
        _ ≤ ‖B‖ * ‖x - y‖ := hlin_bound (x - y)
        _ ≤ (1 / 4 : ℝ) * ‖B‖ := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hdist (norm_nonneg B)
    rw [← hx_rayleigh, hsplit]
    calc |inner ℝ y (B.toEuclideanLin y) + inner ℝ (x - y) (B.toEuclideanLin x) +
            inner ℝ y (B.toEuclideanLin (x - y))|
        ≤ |inner ℝ y (B.toEuclideanLin y) + inner ℝ (x - y) (B.toEuclideanLin x)| +
            |inner ℝ y (B.toEuclideanLin (x - y))| := abs_add_le _ _
      _ ≤ |inner ℝ y (B.toEuclideanLin y)| + |inner ℝ (x - y) (B.toEuclideanLin x)| +
            |inner ℝ y (B.toEuclideanLin (x - y))| := by gcongr; exact abs_add_le _ _
      _ ≤ M + (1 / 4 : ℝ) * ‖B‖ + (1 / 4 : ℝ) * ‖B‖ := by gcongr
      _ = M + (1 / 2 : ℝ) * ‖B‖ := by ring
  have hnorm : ‖B‖ ≤ M + (1 / 2 : ℝ) * ‖B‖ :=
    hH.l2_opNorm_eq_norm_eigenvalues.trans_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 h_eig)
  change ‖B‖ ≤ 2 * M
  linarith

end NetRayleigh

/-! ### 2. Symmetric Zero-Diagonal Rademacher Matrices -/

section MatrixConstruction

/-- The symmetric zero-diagonal real matrix determined by values `s : Sym2 V → ℝ` on unordered
pairs. -/
def symmRademacherMatrix {V : Type*} [DecidableEq V] (s : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else s s(i, j)

/-- Unapplied defining equation for `symmRademacherMatrix`. -/
theorem symmRademacherMatrix_def {V : Type*} [DecidableEq V] (s : Sym2 V → ℝ) :
    symmRademacherMatrix s = Matrix.of fun i j ↦ if i = j then 0 else s s(i, j) := by
  rw [symmRademacherMatrix]

/-- Entrywise evaluation of `symmRademacherMatrix`. -/
theorem symmRademacherMatrix_apply {V : Type*} [DecidableEq V] (s : Sym2 V → ℝ) (i j : V) :
    symmRademacherMatrix s i j = if i = j then 0 else s s(i, j) := by
  rw [symmRademacherMatrix, Matrix.of_apply]

/-- Diagonal entries of `symmRademacherMatrix` vanish. -/
@[simp]
theorem symmRademacherMatrix_apply_self {V : Type*} [DecidableEq V] (s : Sym2 V → ℝ) (i : V) :
    symmRademacherMatrix s i i = 0 := by
  simp [symmRademacherMatrix_apply]

/-- Off-diagonal `(i, j)` entries of `symmRademacherMatrix` evaluate `s` at `s(i, j)`. -/
@[simp]
theorem symmRademacherMatrix_apply_ne {V : Type*} [DecidableEq V] (s : Sym2 V → ℝ)
    {i j : V} (hij : i ≠ j) :
    symmRademacherMatrix s i j = s s(i, j) := by
  simp [symmRademacherMatrix_apply, hij]

/-- Every `symmRademacherMatrix s` is symmetric. -/
@[simp]
theorem isSymm_symmRademacherMatrix {V : Type*} [DecidableEq V] (s : Sym2 V → ℝ) :
    (symmRademacherMatrix s).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symmRademacherMatrix_apply, symmRademacherMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, Sym2.eq_swap]

/-- Continuity of `symmRademacherMatrix` from the product topology on `Sym2 V → ℝ`. -/
theorem symmRademacherMatrix_continuous {V : Type*} [DecidableEq V] :
    Continuous (symmRademacherMatrix : (Sym2 V → ℝ) → Matrix V V ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [symmRademacherMatrix_apply]
  by_cases hij : i = j <;> simp [hij, continuous_const, continuous_apply]

/-- Measurability of `symmRademacherMatrix` from the product `σ`-algebra on `Sym2 V → ℝ`. -/
theorem symmRademacherMatrix_measurable {V : Type*} [DecidableEq V] :
    Measurable (symmRademacherMatrix : (Sym2 V → ℝ) → Matrix V V ℝ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp_rw [symmRademacherMatrix_apply]
  by_cases hij : i = j <;> simp [hij, measurable_const, measurable_pi_apply]

/-- The symmetric zero-diagonal random matrix generated by a family of off-diagonal edge random
variables `X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ`. -/
noncomputable def symmRademacherMatrixRV {V Ω : Type*} [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) (ω : Ω) : Matrix V V ℝ :=
  symmRademacherMatrix fun e ↦ if h : e.IsDiag then 0 else X ⟨e, h⟩ ω

/-- Unapplied defining equation for `symmRademacherMatrixRV`. -/
theorem symmRademacherMatrixRV_def {V Ω : Type*} [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) :
    symmRademacherMatrixRV X =
      fun ω ↦ symmRademacherMatrix fun e ↦ if h : e.IsDiag then 0 else X ⟨e, h⟩ ω := by
  funext ω; rw [symmRademacherMatrixRV]

/-- Entrywise evaluation of `symmRademacherMatrixRV`. -/
theorem symmRademacherMatrixRV_apply {V Ω : Type*} [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) (ω : Ω) (i j : V) :
    symmRademacherMatrixRV X ω i j =
      if hij : i = j then 0 else X ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ ω := by
  rw [symmRademacherMatrixRV_def]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Sym2.mk_isDiag_iff.not.mpr hij]

/-- Diagonal entries of `symmRademacherMatrixRV` vanish. -/
@[simp]
theorem symmRademacherMatrixRV_apply_self {V Ω : Type*} [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) (ω : Ω) (i : V) :
    symmRademacherMatrixRV X ω i i = 0 := by
  simp [symmRademacherMatrixRV_apply]

/-- Off-diagonal `(i, j)` entries of `symmRademacherMatrixRV` evaluate `X` at the non-diagonal
unordered pair `⟨s(i, j), _⟩`. -/
@[simp]
theorem symmRademacherMatrixRV_apply_ne {V Ω : Type*} [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) (ω : Ω) {i j : V} (hij : i ≠ j) :
    symmRademacherMatrixRV X ω i j = X ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ ω := by
  simp [symmRademacherMatrixRV_apply, hij]

/-- Every realization of `symmRademacherMatrixRV` is symmetric. -/
@[simp]
theorem isSymm_symmRademacherMatrixRV {V Ω : Type*} [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) (ω : Ω) :
    (symmRademacherMatrixRV X ω).IsSymm := by
  rw [symmRademacherMatrixRV_def]
  exact isSymm_symmRademacherMatrix _

/-- Measurability of `symmRademacherMatrixRV X` from measurability of its edge variables. -/
theorem symmRademacherMatrixRV_measurable {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (hX : ∀ e, Measurable (X e)) :
    Measurable (symmRademacherMatrixRV X) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij, measurable_const]
  · simp_rw [symmRademacherMatrixRV_apply_ne _ _ hij]
    exact hX ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩

/-- Almost-everywhere measurability of `symmRademacherMatrixRV X` from that of its edge variables
on a countable index type `V`. -/
theorem symmRademacherMatrixRV_aemeasurable {V Ω : Type*} [Countable V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (hX : ∀ e, AEMeasurable (X e) μ) :
    AEMeasurable (symmRademacherMatrixRV X) μ := by
  change AEMeasurable (Matrix.of ∘ fun ω i j ↦ symmRademacherMatrixRV X ω i j) μ
  refine (Matrix.measurable_of V V ℝ).comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ ?_)
  by_cases hij : i = j
  · simp [hij, aemeasurable_const]
  · simp_rw [symmRademacherMatrixRV_apply_ne _ _ hij]
    exact hX ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩

end MatrixConstruction

/-! ### 3. Sub-Gaussian Rayleigh Tail and Operator-Norm Tail -/

section TailBound

private lemma hasSubgaussianMGF_id_rademacherMeasure_aux :
    HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure where
  integrable_exp_mul _ := TauCeti.Probability.integrable_rademacherMeasure _
  mgf_le t := by
    rw [TauCeti.Probability.mgf_id_rademacherMeasure]
    simpa using Real.cosh_le_exp_half_sq t

/-- Any real random variable whose pushforward measure is `TauCeti.Probability.rademacherMeasure`
has `1`-sub-Gaussian moment-generating function. -/
theorem hasSubgaussianMGF_of_map_eq_rademacherMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ε : Ω → ℝ} (hε : μ.map ε = TauCeti.Probability.rademacherMeasure) :
    HasSubgaussianMGF ε 1 μ := by
  refine (HasSubgaussianMGF.id_map_iff
    (TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure hε)).mp ?_
  rw [hε]; exact hasSubgaussianMGF_id_rademacherMeasure_aux

private lemma filter_offDiag_pair_eq {V : Type*} [Fintype V] [DecidableEq V]
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ((Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)).filter
        (fun p ↦ s(p.1, p.2) = (e : Sym2 V)) =
      {((e : Sym2 V).out.1, (e : Sym2 V).out.2),
        ((e : Sym2 V).out.2, (e : Sym2 V).out.1)} := by
  ext p
  have hout : s((e : Sym2 V).out.1, (e : Sym2 V).out.2) = (e : Sym2 V) := (e : Sym2 V).out_eq
  have hne : (e : Sym2 V).out.1 ≠ (e : Sym2 V).out.2 := fun heq ↦
    e.2 (by rw [← hout, heq]; simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, hmk⟩; rw [← hout, Sym2.mk_eq_mk_iff] at hmk; exact hmk
  · rintro (rfl | rfl)
    · exact ⟨hne, hout⟩
    · exact ⟨hne.symm, by rw [Sym2.eq_swap, hout]⟩

private lemma offDiag_sum_eq_sym2_sum {V : Type*} [Fintype V] [DecidableEq V]
    (g : V × V → ℝ) (hg : ∀ i j, g (i, j) = g (j, i)) :
    ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2), g p =
      ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        2 * g ((e : Sym2 V).out.1, (e : Sym2 V).out.2) := by
  let S : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)
  let T : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag)
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ T := fun p hp ↦ by
    simpa [S, T, Sym2.mk_isDiag_iff] using hp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
  refine Finset.sum_bij
    (fun (e : Sym2 V) he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : {e : Sym2 V // ¬ e.IsDiag}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, by simp [T, b.2], rfl⟩) fun e he ↦ ?_
  have he_nd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
  have hne : e.out.1 ≠ e.out.2 := fun heq ↦
    he_nd (by rw [← Sym2.mk_fst_out_snd_out e, heq, Sym2.mk_isDiag_iff])
  have hpair_ne : (e.out.1, e.out.2) ≠ (e.out.2, e.out.1) := fun h ↦ hne (congrArg Prod.fst h)
  rw [filter_offDiag_pair_eq ⟨e, he_nd⟩, Finset.sum_pair hpair_ne, hg e.out.2 e.out.1]
  ring

/-- Expansion of the Rayleigh quotient `⟪y, symmRademacherMatrix s y⟫` as a sum over unordered
off-diagonal pairs `{e : Sym2 V // ¬ e.IsDiag}`. -/
theorem inner_toEuclideanLin_symmRademacherMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (s : Sym2 V → ℝ) (y : EuclideanSpace ℝ V) :
    inner ℝ y ((symmRademacherMatrix s).toEuclideanLin y) =
      ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        (2 * y.ofLp (e : Sym2 V).out.1 * y.ofLp (e : Sym2 V).out.2) * s e := by
  have hinner : inner ℝ y ((symmRademacherMatrix s).toEuclideanLin y) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
        s s(p.1, p.2) * (y.ofLp p.1 * y.ofLp p.2) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
      Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp [hp]; ring
  rw [hinner, offDiag_sum_eq_sym2_sum]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only; rw [Sym2.mk_fst_out_snd_out (e : Sym2 V)]; ring
  · intro i j; rw [Sym2.eq_swap]; ring

/-- Expansion of the Rayleigh quotient of `symmRademacherMatrixRV X ω` as a linear combination
of the off-diagonal random variables `X e ω`. -/
theorem inner_toEuclideanLin_symmRademacherMatrixRV {V Ω : Type*} [Fintype V] [DecidableEq V]
    (X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ) (y : EuclideanSpace ℝ V) (ω : Ω) :
    inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y) =
      ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        (2 * y.ofLp (e : Sym2 V).out.1 * y.ofLp (e : Sym2 V).out.2) * X e ω := by
  rw [symmRademacherMatrixRV_def, inner_toEuclideanLin_symmRademacherMatrix]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [e.2]

/-- The sum of squared coefficients in the off-diagonal Rayleigh expansion is at most
`2 * ‖y‖ ^ 4`. -/
theorem sum_sq_symmRademacher_rayleigh_coeff_le {V : Type*} [Fintype V] [DecidableEq V]
    (y : EuclideanSpace ℝ V) :
    ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        (2 * y.ofLp (e : Sym2 V).out.1 * y.ofLp (e : Sym2 V).out.2) ^ 2 ≤ 2 * ‖y‖ ^ 4 := by
  have hsum :
      ∑ e : {e : Sym2 V // ¬ e.IsDiag},
          (2 * y.ofLp (e : Sym2 V).out.1 * y.ofLp (e : Sym2 V).out.2) ^ 2 =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
          2 * (y.ofLp p.1 ^ 2 * y.ofLp p.2 ^ 2) := by
    rw [offDiag_sum_eq_sym2_sum _ (fun i j ↦ by ring)]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsum]
  calc ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
          2 * (y.ofLp p.1 ^ 2 * y.ofLp p.2 ^ 2)
      ≤ ∑ p : V × V, 2 * (y.ofLp p.1 ^ 2 * y.ofLp p.2 ^ 2) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ = 2 * (∑ i : V, y.ofLp i ^ 2) ^ 2 := by
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, sq]
    _ = 2 * ‖y‖ ^ 4 := by
        have hynorm : ∑ i : V, y.ofLp i ^ 2 = ‖y‖ ^ 2 := by
          simpa using (EuclideanSpace.real_norm_sq_eq y).symm
        rw [hynorm]; ring

/-- For any unit vector `y`, the Rayleigh quotient `ω ↦ ⟪y, E(ω) y⟫` has sub-Gaussian MGF with
parameter `2`. -/
theorem hasSubgaussianMGF_symmRademacher_rayleigh {V Ω : Type*} [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, μ.map (X e) = TauCeti.Probability.rademacherMeasure)
    {y : EuclideanSpace ℝ V} (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ V) 1) :
    HasSubgaussianMGF
      (fun ω ↦ inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)) 2 μ := by
  let a : {e : Sym2 V // ¬ e.IsDiag} → ℝ :=
    fun e ↦ 2 * y.ofLp (e : Sym2 V).out.1 * y.ofLp (e : Sym2 V).out.2
  let c : {e : Sym2 V // ¬ e.IsDiag} → ℝ≥0 := fun e ↦ ⟨(a e) ^ 2, sq_nonneg _⟩
  have hX_sub : ∀ e, HasSubgaussianMGF (fun ω ↦ a e * X e ω) (c e) μ := fun e ↦
    (mul_one (c e)) ▸ (hasSubgaussianMGF_of_map_eq_rademacherMeasure (h_law e)).const_mul (a e)
  have hindep_scaled : iIndepFun (fun e ω ↦ a e * X e ω) μ :=
    h_indep.comp (fun e r ↦ a e * r) fun e ↦ measurable_const.mul measurable_id
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ e, a e * X e ω) (∑ e, c e) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep_scaled fun e _ ↦ hX_sub e
  have hc_le : ((∑ e, c e : ℝ≥0) : ℝ) ≤ 2 := by
    have hcoeff := sum_sq_symmRademacher_rayleigh_coeff_le y
    rw [mem_sphere_zero_iff_norm.mp hy] at hcoeff
    rw [NNReal.coe_sum]
    exact hcoeff.trans_eq (by norm_num)
  have heq : (fun ω ↦ inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)) =
      fun ω ↦ ∑ e, a e * X e ω :=
    funext fun ω ↦ inner_toEuclideanLin_symmRademacherMatrixRV X y ω
  rw [heq]
  refine ⟨hsum.integrable_exp_mul, fun t ↦ (hsum.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  calc ((∑ e, c e : ℝ≥0) : ℝ) * t ^ 2 / 2
      = ((∑ e, c e : ℝ≥0) : ℝ) * (t ^ 2 / 2) := by ring
    _ ≤ (2 : ℝ) * (t ^ 2 / 2) := mul_le_mul_of_nonneg_right hc_le (by positivity)
    _ = ((2 : ℝ≥0) : ℝ) * t ^ 2 / 2 := by simp only [NNReal.coe_ofNat]; ring

/-- Two-sided sub-Gaussian tail bound for the Rayleigh quotient at a fixed unit vector `y`. -/
theorem symmRademacher_rayleigh_tail {V Ω : Type*} [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, μ.map (X e) = TauCeti.Probability.rademacherMeasure)
    {y : EuclideanSpace ℝ V} (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ V) 1)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)|} ≤
      2 * Real.exp (-u ^ 2 / 4) := by
  have hsub := hasSubgaussianMGF_symmRademacher_rayleigh h_indep h_law hy
  have htail := TauCeti.measureReal_le_abs_le_add (μ := μ)
    (f := fun ω ↦ inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)) (ε := u)
  calc μ.real {ω | u ≤ |inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)|}
      ≤ μ.real {ω | u ≤ inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)} +
          μ.real {ω | u ≤ -inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)} := htail
    _ ≤ Real.exp (-u ^ 2 / (2 * (2 : ℝ≥0))) + Real.exp (-u ^ 2 / (2 * (2 : ℝ≥0))) :=
        add_le_add (hsub.measure_ge_le hu) (hsub.neg.measure_ge_le hu)
    _ = 2 * Real.exp (-u ^ 2 / 4) := by norm_num; ring

/-- Non-asymptotic covering-net tail bound for the `ℓ²` operator norm of a symmetric zero-diagonal
Rademacher random matrix: `ℙ (t ≤ ‖E‖) ≤ 2 * 9 ^ card V * exp (-t ^ 2 / 16)`. -/
theorem symmRademacher_opNorm_tail {V Ω : Type*} [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, μ.map (X e) = TauCeti.Probability.rademacherMeasure)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖symmRademacherMatrixRV X ω‖} ≤
      2 * (9 : ℝ) ^ Fintype.card V * Real.exp (-t ^ 2 / 16) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  by_cases hV : IsEmpty V
  · have hzero : ∀ ω, ‖symmRademacherMatrixRV X ω‖ = 0 := fun ω ↦ by
      rw [Subsingleton.elim (symmRademacherMatrixRV X ω) 0, norm_zero]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hle : μ.real {ω | (0 : ℝ) ≤ ‖symmRademacherMatrixRV X ω‖} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
      exact hle.trans (by norm_num)
    · have hempty : {ω | t ≤ ‖symmRademacherMatrixRV X ω‖} = ∅ := by
        ext ω; simp [hzero ω, ht_pos]
      rw [hempty, measureReal_empty]; positivity
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_sphere_quarter_net_card_le V
    have hN_ne : N.Nonempty := hN_cov.nonempty ⟨EuclideanSpace.single v₀ (1 : ℝ), by simp⟩
    have hsub_event : {ω | t ≤ ‖symmRademacherMatrixRV X ω‖} ⊆
        ⋃ y ∈ N, {ω | t / 2 ≤ |inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)|} := by
      intro ω hω
      have hnorm_le := l2_opNorm_le_two_mul_finset_max_rayleigh
        (isSymm_symmRademacherMatrixRV X ω) hN_sub hN_cov hN_ne
      have hsup : t / 2 ≤
          N.sup' hN_ne (fun y ↦ |inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)|) := by
        linarith [hω.trans hnorm_le]
      obtain ⟨y, hyN, hy⟩ := (Finset.le_sup'_iff hN_ne).mp hsup
      exact Set.mem_iUnion₂.mpr ⟨y, hyN, hy⟩
    calc μ.real {ω | t ≤ ‖symmRademacherMatrixRV X ω‖}
        ≤ μ.real (⋃ y ∈ N,
            {ω | t / 2 ≤ |inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)|}) :=
          measureReal_mono hsub_event (measure_ne_top μ _)
      _ ≤ ∑ y ∈ N,
            μ.real {ω | t / 2 ≤ |inner ℝ y ((symmRademacherMatrixRV X ω).toEuclideanLin y)|} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _y ∈ N, 2 * Real.exp (-(t / 2) ^ 2 / 4) := Finset.sum_le_sum fun y hyN ↦
          symmRademacher_rayleigh_tail h_indep h_law (hN_sub hyN) (by positivity)
      _ = (N.card : ℝ) * (2 * Real.exp (-t ^ 2 / 16)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 2; ring_nf
      _ ≤ (9 : ℝ) ^ Fintype.card V * (2 * Real.exp (-t ^ 2 / 16)) := by gcongr
      _ = 2 * (9 : ℝ) ^ Fintype.card V * Real.exp (-t ^ 2 / 16) := by ring

end TailBound

/-! ### 4. Expected Operator-Norm Bound -/

section ExpectationBound

private lemma l2_opNorm_le_card_of_abs_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (hB : ∀ i j, |B i j| ≤ 1) :
    ‖B‖ ≤ Fintype.card V := by
  have hCLM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Fintype.card V := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ i : V, ((Matrix.toEuclideanCLM (𝕜 := ℝ) B x).ofLp i) ^ 2 ≤
        (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by
      intro i
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      have hsq : (∑ j : V, B i j * x.ofLp j) ^ 2 ≤
          (∑ j : V, (B i j) ^ 2) * ∑ j : V, (x.ofLp j) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ x.ofLp j)
      have hBsq : ∑ j : V, (B i j) ^ 2 ≤ Fintype.card V := by
        calc ∑ j : V, (B i j) ^ 2
            ≤ ∑ _j : V, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
          _ = Fintype.card V := by simp
      have hxsq : ∑ j : V, (x.ofLp j) ^ 2 = ‖x‖ ^ 2 := by
        simpa using (EuclideanSpace.real_norm_sq_eq x).symm
      rw [hxsq] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hBsq (sq_nonneg _))
    calc ∑ i : V, (Matrix.toEuclideanCLM (𝕜 := ℝ) B x i) ^ 2
        ≤ ∑ _i : V, (Fintype.card V : ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((Fintype.card V : ℝ) * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hCLM

/-- The `ℓ²` operator norm of `symmRademacherMatrixRV X` is integrable under `μ`. -/
theorem integrable_l2_opNorm_symmRademacher {V Ω : Type*} [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, μ.map (X e) = TauCeti.Probability.rademacherMeasure) :
    Integrable (fun ω ↦ ‖symmRademacherMatrixRV X ω‖) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hae_meas : AEMeasurable (fun ω ↦ ‖symmRademacherMatrixRV X ω‖) μ :=
    continuous_norm.aemeasurable.comp_aemeasurable
      (symmRademacherMatrixRV_aemeasurable fun e ↦
        TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (h_law e))
  have hae_pm_one : ∀ᵐ ω ∂μ, ∀ e, X e ω = 1 ∨ X e ω = -1 :=
    ae_all_iff.2 fun e ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (h_law e)
  refine Integrable.of_bound hae_meas.aestronglyMeasurable (Fintype.card V : ℝ) ?_
  filter_upwards [hae_pm_one] with ω hω
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine l2_opNorm_le_card_of_abs_le_one (symmRademacherMatrixRV X ω) fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [symmRademacherMatrixRV_apply_ne _ _ hij]
    rcases hω ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ with h | h <;> simp [h]

private lemma nine_lt_exp_four : (9 : ℝ) < Real.exp 4 := by
  have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc (9 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
    _ < (Real.exp 1) ^ 4 := by gcongr

private lemma nine_pow_mul_exp_tail_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 12 * Real.sqrt (n : ℝ) ≤ t) :
    (9 : ℝ) ^ n * Real.exp (-t ^ 2 / 16) ≤ Real.exp (-(3 / 8 : ℝ) * t) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_ge : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have ht_ge12 : 12 ≤ t := by linarith
  have ht_sq : 144 * (n : ℝ) ≤ t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 12 * Real.sqrt (n : ℝ)) ht 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at h1; linarith
  have hpow : (9 : ℝ) ^ n ≤ Real.exp (4 * (n : ℝ)) := by
    calc (9 : ℝ) ^ n
        ≤ (Real.exp 4) ^ n := pow_le_pow_left₀ (by norm_num) nine_lt_exp_four.le n
      _ = Real.exp (4 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp1 : 4 * (n : ℝ) - t ^ 2 / 16 ≤ -t ^ 2 / 32 := by linarith
  have hexp2 : -t ^ 2 / 32 ≤ -(3 / 8 : ℝ) * t := by
    have hquad : 12 * t ≤ t * t := mul_le_mul_of_nonneg_right ht_ge12 (by linarith)
    linarith [show t ^ 2 = t * t by ring]
  calc (9 : ℝ) ^ n * Real.exp (-t ^ 2 / 16)
      ≤ Real.exp (4 * (n : ℝ)) * Real.exp (-t ^ 2 / 16) := by gcongr
    _ = Real.exp (4 * (n : ℝ) - t ^ 2 / 16) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-t ^ 2 / 32) := Real.exp_le_exp.mpr hexp1
    _ ≤ Real.exp (-(3 / 8 : ℝ) * t) := Real.exp_le_exp.mpr hexp2

/-- Linear-in-`√n` non-asymptotic expectation bound for the `ℓ²` operator norm of a symmetric
zero-diagonal Rademacher matrix: `𝔼 ‖E‖ ≤ 18 * √(card V)`. -/
theorem integral_l2_opNorm_symmRademacher_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_law : ∀ e, μ.map (X e) = TauCeti.Probability.rademacherMeasure) :
    ∫ ω, ‖symmRademacherMatrixRV X ω‖ ∂μ ≤ 18 * Real.sqrt (Fintype.card V : ℝ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hcard0 | hcard_pos
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    have hzero : (fun ω ↦ ‖symmRademacherMatrixRV X ω‖) = fun _ ↦ 0 := by
      funext ω
      rw [Subsingleton.elim (symmRademacherMatrixRV X ω) 0, norm_zero]
    simp [hzero]
  · set n : ℕ := Fintype.card V
    set T₀ : ℝ := 12 * Real.sqrt (n : ℝ)
    have hn_ge1 : 1 ≤ n := hcard_pos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn_ge1)
    have hT₀_pos : 0 < T₀ := by positivity
    let f : Ω → ℝ := fun ω ↦ ‖symmRademacherMatrixRV X ω‖
    have hf_int : Integrable f μ := integrable_l2_opNorm_symmRademacher h_indep h_law
    have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω ↦ norm_nonneg _
    rw [hf_int.integral_eq_integral_meas_le hf_nn]
    let g : ℝ → ℝ := fun t ↦ μ.real {ω | t ≤ f ω}
    have hg_anti : Antitone g := fun s t hst ↦
      measureReal_mono (fun ω hω ↦ hst.trans hω) (measure_ne_top μ _)
    have hg_meas : Measurable g := hg_anti.measurable
    have hg_le_one : ∀ t : ℝ, g t ≤ 1 := fun t ↦ by
      have h1 := measureReal_mono (μ := μ) (Set.subset_univ {ω | t ≤ f ω}) (measure_ne_top μ _)
      rwa [probReal_univ] at h1
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun _ ↦ measureReal_nonneg
    have hg_int_Ioc : IntegrableOn g (Set.Ioc 0 T₀) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        hg_meas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (hg_nonneg t)]
      exact hg_le_one t
    have hg_tail_bound : ∀ t ∈ Set.Ioi T₀, g t ≤ 2 * Real.exp (-(3 / 8 : ℝ) * t) := by
      intro t ht
      have ht_ge : T₀ ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      have ht_nonneg : 0 ≤ t := hT₀_pos.le.trans ht_ge
      calc g t
          ≤ 2 * (9 : ℝ) ^ n * Real.exp (-t ^ 2 / 16) :=
            symmRademacher_opNorm_tail h_indep h_law ht_nonneg
        _ = 2 * ((9 : ℝ) ^ n * Real.exp (-t ^ 2 / 16)) := by ring
        _ ≤ 2 * Real.exp (-(3 / 8 : ℝ) * t) := by
            gcongr
            exact nine_pow_mul_exp_tail_le hn_ge1 ht_ge
    have h_exp_int : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(3 / 8 : ℝ) * t)) (Set.Ioi T₀) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(3 / 8 : ℝ) < 0) T₀).const_mul 2
    have hg_int_Ioi : IntegrableOn g (Set.Ioi T₀) := by
      refine h_exp_int.mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hg_nonneg t)]
      exact hg_tail_bound t ht
    have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 T₀ ∪ Set.Ioi T₀ :=
      (Set.Ioc_union_Ioi_eq_Ioi hT₀_pos.le).symm
    change ∫ t in Set.Ioi (0 : ℝ), g t ≤ 18 * Real.sqrt (n : ℝ)
    rw [hsplit_set, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg_int_Ioc hg_int_Ioi]
    have hpart1 : ∫ t in Set.Ioc 0 T₀, g t ≤ 12 * Real.sqrt (n : ℝ) := by
      calc ∫ t in Set.Ioc 0 T₀, g t
          ≤ ∫ _t in Set.Ioc 0 T₀, (1 : ℝ) :=
            setIntegral_mono_on hg_int_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun t _ ↦ hg_le_one t
        _ = T₀ := by
            rw [← intervalIntegral.integral_of_le hT₀_pos.le, intervalIntegral.integral_const]
            simp
    have hpart2 : ∫ t in Set.Ioi T₀, g t ≤ 6 * Real.sqrt (n : ℝ) := by
      calc ∫ t in Set.Ioi T₀, g t
          ≤ ∫ t in Set.Ioi T₀, 2 * Real.exp (-(3 / 8 : ℝ) * t) :=
            setIntegral_mono_on hg_int_Ioi h_exp_int measurableSet_Ioi hg_tail_bound
        _ = 2 * ∫ t in Set.Ioi T₀, Real.exp (-(3 / 8 : ℝ) * t) := integral_const_mul _ _
        _ = (16 / 3 : ℝ) * Real.exp (-(3 / 8 : ℝ) * T₀) := by
            rw [integral_exp_mul_Ioi (by norm_num : -(3 / 8 : ℝ) < 0) T₀]
            ring
        _ ≤ (16 / 3 : ℝ) * 1 := by
            gcongr
            exact Real.exp_le_one_iff.mpr (by linarith [hT₀_pos])
        _ ≤ 6 * Real.sqrt (n : ℝ) := by linarith
    linarith

/-- Existential-constant formulation of the linear-in-`√n` expected operator-norm bound for
symmetric zero-diagonal Rademacher matrices. -/
theorem exists_pos_integral_l2_opNorm_symmRademacher_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
        {X : {e : Sym2 V // ¬ e.IsDiag} → Ω → ℝ},
        iIndepFun X μ →
        (∀ e, μ.map (X e) = TauCeti.Probability.rademacherMeasure) →
        ∫ ω, ‖symmRademacherMatrixRV X ω‖ ∂μ ≤ K * Real.sqrt (Fintype.card V : ℝ) :=
  ⟨18, by norm_num, fun h_indep h_law ↦ integral_l2_opNorm_symmRademacher_le h_indep h_law⟩

end ExpectationBound

end ProbabilityTheory

end
