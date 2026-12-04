module

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Real Projector Grassmannian, Tangent Subspace, and Riemannian Calculus

Ambient Frobenius geometry and extrinsic Riemannian calculus on `Matrix.grassmannProjSet n r`
inside `Matrix (Fin n) (Fin n) ℝ` (`namespace Matrix`):

1. **Projector Grassmannian**: `Matrix.stdGrassmannProj`, `Matrix.grassmannProjSet`,
   spectral/trace/Stiefel characterizations, compactness, nonemptiness, and semialgebraicity.
2. **Tangent subspace**: `Matrix.grassmannTangentSubspace`, trace vanishing, and dimension
   `r * (n - r)` (`Matrix.finrank_grassmannTangentSubspace`).
3. **Adjoint tangent projection**: `Matrix.grassmannAd`, `Matrix.grassmannTangentProj`,
   agreement with `Submodule.starProjection`, and quadratic normal-remainder bound.
4. **Riemannian calculus**: `Matrix.grassmannRiemGrad`, Helmke–Hüper–Trumpf
   `Matrix.grassmannRiemHess`, symmetry, compact Taylor bound (`Matrix.grassmann_taylor_bound`),
   second-derivative curve formula (`Matrix.second_deriv_comp_curve_of_mem_grassmannProjSet`),
   and `n = 2, r = 1` witnesses.
-/

@[expose] public section

open Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Real projector Grassmannian `Matrix.grassmannProjSet` -/

section GrassmannProjSet

/-- Canonical rank-`r` diagonal orthogonal projector in $\mathbb{R}^{n \times n}$. -/
def stdGrassmannProj (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0

/-- Definitional expansion of `Matrix.stdGrassmannProj`. -/
theorem stdGrassmannProj_def (n r : ℕ) :
    stdGrassmannProj n r = Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.stdGrassmannProj`. -/
@[simp, grind =]
theorem stdGrassmannProj_apply (n r : ℕ) (i j : Fin n) :
    stdGrassmannProj n r i j = if i = j then (if (i : ℕ) < r then 1 else 0) else 0 := by
  simp [stdGrassmannProj_def, Matrix.diagonal_apply]

/-- `Matrix.stdGrassmannProj n r` is symmetric. -/
theorem isSymm_stdGrassmannProj (n r : ℕ) : (stdGrassmannProj n r).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `Matrix.stdGrassmannProj n r` is idempotent. -/
theorem stdGrassmannProj_mul_self (n r : ℕ) :
    stdGrassmannProj n r * stdGrassmannProj n r = stdGrassmannProj n r := by
  rw [stdGrassmannProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; by_cases hi : (i : ℕ) < r <;> simp [hi]

private lemma filter_fin_lt_eq_image {n r : ℕ} (hr : r ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) = Finset.univ.image (Fin.castLE hr) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩

private lemma card_filter_fin_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card = r := by
  rw [filter_fin_lt_eq_image hr, Finset.card_image_of_injective _ (Fin.castLE_injective hr),
    Finset.card_univ, Fintype.card_fin]

/-- Trace of `Matrix.stdGrassmannProj n r` when `r ≤ n`. -/
theorem trace_stdGrassmannProj {n r : ℕ} (hr : r ≤ n) : (stdGrassmannProj n r).trace = r := by
  rw [stdGrassmannProj_def, Matrix.trace_diagonal, Finset.sum_boole]
  exact_mod_cast card_filter_fin_lt hr

/-- Rank of `Matrix.stdGrassmannProj n r` when `r ≤ n`. -/
theorem rank_stdGrassmannProj {n r : ℕ} (hr : r ≤ n) : (stdGrassmannProj n r).rank = r := by
  rw [stdGrassmannProj_def, Matrix.rank_diagonal, Fintype.card_subtype]
  have h : Finset.univ.filter (fun i : Fin n ↦ (if (i : ℕ) < r then (1 : ℝ) else 0) ≠ 0) =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) := by ext i; simp
  rw [h, card_filter_fin_lt hr]

/-- The real projector Grassmannian
$\mathrm{Gr}(n, r) = \{P \in \mathbb{R}^{n \times n} \mid
P^\top = P,\, P^2 = P,\, \mathrm{rank}(P) = r\}$. -/
def grassmannProjSet (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P : Matrix (Fin n) (Fin n) ℝ | P.IsSymm ∧ P * P = P ∧ P.rank = r}

/-- Definitional expansion of `Matrix.grassmannProjSet`. -/
theorem grassmannProjSet_def (n r : ℕ) :
    grassmannProjSet n r =
      {P : Matrix (Fin n) (Fin n) ℝ | P.IsSymm ∧ P * P = P ∧ P.rank = r} := rfl

/-- Membership criterion for `Matrix.grassmannProjSet`. -/
@[simp, grind =]
theorem mem_grassmannProjSet_iff {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ grassmannProjSet n r ↔ P.IsSymm ∧ P * P = P ∧ P.rank = r := Iff.rfl

/-- `Matrix.stdGrassmannProj n r` belongs to `Matrix.grassmannProjSet n r` when `r ≤ n`. -/
theorem stdGrassmannProj_mem_grassmannProjSet {n r : ℕ} (hr : r ≤ n) :
    stdGrassmannProj n r ∈ grassmannProjSet n r :=
  ⟨isSymm_stdGrassmannProj n r, stdGrassmannProj_mul_self n r, rank_stdGrassmannProj hr⟩

private lemma eigenvalues_eq_zero_or_one_of_isSymm_mul_self {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hSymm : P.IsSymm) (hIdem : P * P = P) (i : Fin n) :
    (isHermitian_iff_isSymm.mpr hSymm).eigenvalues i = 0 ∨
      (isHermitian_iff_isSymm.mpr hSymm).eigenvalues i = 1 := by
  let hHerm := isHermitian_iff_isSymm.mpr hSymm; let v := hHerm.eigenvectorBasis i
  have hv : P *ᵥ v.ofLp = hHerm.eigenvalues i • v.ofLp := hHerm.mulVec_eigenvectorBasis i
  have hv2 : (P * P) *ᵥ v.ofLp = (hHerm.eigenvalues i * hHerm.eigenvalues i) • v.ofLp := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
  rw [hIdem, hv] at hv2
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have h1 : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    rw [(WithLp.ofLp_eq_zero 2).mp h0, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨k, hk⟩ : ∃ k : Fin n, v.ofLp k ≠ 0 := by
    by_contra h; push Not at h; exact hv_ne (funext h)
  have heq := congrFun hv2 k; simp only [Pi.smul_apply, smul_eq_mul] at heq
  have hmul : (hHerm.eigenvalues i * (hHerm.eigenvalues i - 1)) * v.ofLp k = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma rank_and_trace_of_isSymm_mul_self {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hSymm : P.IsSymm) (hIdem : P * P = P) :
    P.rank = (Finset.univ.filter (fun i : Fin n ↦
      (isHermitian_iff_isSymm.mpr hSymm).eigenvalues i = 1)).card ∧
      P.trace = ((Finset.univ.filter (fun i : Fin n ↦
        (isHermitian_iff_isSymm.mpr hSymm).eigenvalues i = 1)).card : ℝ) := by
  let hHerm := isHermitian_iff_isSymm.mpr hSymm
  have heig : ∀ i : Fin n, hHerm.eigenvalues i ≠ 0 ↔ hHerm.eigenvalues i = 1 := fun i ↦ by
    rcases eigenvalues_eq_zero_or_one_of_isSymm_mul_self hSymm hIdem i with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨?_, ?_⟩
  · rw [hHerm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]; congr 1; ext i; simp [heig i]
  · rw [hHerm.trace_eq_sum_eigenvalues, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eigenvalues_eq_zero_or_one_of_isSymm_mul_self hSymm hIdem i with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Trace characterization of `Matrix.grassmannProjSet`. -/
theorem mem_grassmannProjSet_iff_trace {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ grassmannProjSet n r ↔ P.IsSymm ∧ P * P = P ∧ P.trace = (r : ℝ) := by
  rw [mem_grassmannProjSet_iff]
  refine and_congr_right fun hSymm ↦ and_congr_right fun hIdem ↦ ?_
  obtain ⟨hrank, htrace⟩ := rank_and_trace_of_isSymm_mul_self hSymm hIdem
  rw [hrank, htrace, Nat.cast_inj]

/-- Every `P ∈ Matrix.grassmannProjSet n r` is orthogonally conjugate to
`Matrix.stdGrassmannProj n r`. -/
theorem exists_orth_conj_stdProj_of_mem_grassmannProjSet {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ grassmannProjSet n r) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, P = U * stdGrassmannProj n r * Uᵀ := by
  let hHerm := isHermitian_iff_isSymm.mpr hP.1
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ hHerm.eigenvalues i = 1)
  have hS_card : S.card = r :=
    (rank_and_trace_of_isSymm_mul_self hP.1 hP.2.1).1.symm.trans hP.2.2
  have hr : r ≤ n := by
    rw [← hS_card]; simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)
  have hT_card : T.card = r := card_filter_fin_lt hr
  let e₁ := (T.equivFinOfCardEq hT_card).trans (S.equivFinOfCardEq hS_card).symm
  let e₂ := (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm).trans
    ((Tᶜ.equivFinOfCardEq (by simp [Finset.card_compl, hT_card, hS_card])).trans
      ((Sᶜ.equivFinOfCardEq rfl).symm.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)))
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S)))
  have hσ_mem : ∀ j : Fin n, σ j ∈ S ↔ (j : ℕ) < r := fun j ↦ by
    by_cases hj : j ∈ T
    · rw [show σ j = (e₁ ⟨j, hj⟩).1 by simp [σ, Equiv.sumCompl_symm_apply_of_pos hj]]
      exact iff_of_true (e₁ ⟨j, hj⟩).2 (by simpa [T] using hj)
    · rw [show σ j = (e₂ ⟨j, hj⟩).1 by simp [σ, Equiv.sumCompl_symm_apply_of_neg hj]]
      exact iff_of_false (e₂ ⟨j, hj⟩).2 (by simpa [T] using hj)
  let V : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hVVt : V * Vᵀ = 1 := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.property
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ V i (σ j)
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (Matrix.ext fun i₁ i₂ ↦ by
      simpa [U, Matrix.mul_apply, Matrix.one_apply] using
        (Equiv.sum_comp σ (fun k ↦ V i₁ k * V i₂ k)).trans (congr_fun (congr_fun hVVt i₁) i₂))
  have hspec : P = V * Matrix.diagonal hHerm.eigenvalues * Vᵀ := by
    simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hHerm.spectral_theorem
  refine ⟨U, hU_orth, ?_⟩
  rw [hspec, stdGrassmannProj_def]; ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, U, Matrix.of_apply]
  rw [← Equiv.sum_comp σ (fun k ↦ V i₁ k * hHerm.eigenvalues k * V i₂ k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eigenvalues_eq_zero_or_one_of_isSymm_mul_self hP.1 hP.2.1 (σ j) with h0 | h1
  · have hnot : ¬ (j : ℕ) < r := fun hj ↦ by
      have hm := (hσ_mem j).2 hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm; linarith
    simp [h0, hnot]
  · simp [h1, (hσ_mem j).1 (by simp [S, h1])]

/-- Every Stiefel projection $Q Q^\top$ lies in `Matrix.grassmannProjSet n r`. -/
theorem orthonormalProjMat_mem_grassmannProjSet {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) : Q * Qᵀ ∈ grassmannProjSet n r := by
  have hQtQ : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ)
  refine mem_grassmannProjSet_iff_trace.mpr ⟨isSymm_orthonormalProjMat Q,
    orthonormalProjMat_mul_self hQ, ?_⟩
  rw [Matrix.trace_mul_comm, hQtQ, Matrix.trace_one, Fintype.card_fin]

/-- Quotient parameterization: $P \in \mathrm{Gr}(n, r)$ iff $P = Q Q^\top$ for some
$Q \in \mathrm{St}(n, r)$. -/
theorem mem_grassmannProjSet_iff_exists_stiefel {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ grassmannProjSet n r ↔ ∃ Q ∈ stiefelMatrixSet (Fin n) (Fin r), P = Q * Qᵀ := by
  refine ⟨fun hP ↦ ?_, fun ⟨Q, hQ, hPQ⟩ ↦ hPQ ▸ orthonormalProjMat_mem_grassmannProjSet hQ⟩
  obtain ⟨U, hU, hPU⟩ := exists_orth_conj_stdProj_of_mem_grassmannProjSet hP
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hr : r ≤ n := by simpa only [← hP.2.2, Fintype.card_fin] using P.rank_le_card_height
  let Q : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ U i (Fin.castLE hr j)
  refine ⟨Q, (mem_stiefelMatrixSet_iff.mpr <| isOrthonormalCols_iff.mpr <| Matrix.ext fun a b ↦ by
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hUtU (Fin.castLE hr a)) (Fin.castLE hr b)), ?_⟩
  rw [hPU, stdGrassmannProj_def]; ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.transpose_apply, Matrix.of_apply, Q, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  rw [← Finset.sum_filter, filter_fin_lt_eq_image hr,
    Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hr h)]

/-- Every projector in `Matrix.grassmannProjSet n r` has trace `r`. -/
theorem trace_eq_of_mem_grassmannProjSet {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ grassmannProjSet n r) : P.trace = (r : ℝ) :=
  (mem_grassmannProjSet_iff_trace.mp hP).2.2

/-- Every projector in `Matrix.grassmannProjSet n r` has squared Frobenius norm `r`. -/
theorem frobenius_norm_sq_of_mem_grassmannProjSet {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ grassmannProjSet n r) : ‖P‖ ^ 2 = (r : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, hP.1.eq, hP.2.1, trace_eq_of_mem_grassmannProjSet hP]

/-- `Matrix.grassmannProjSet n r` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_grassmannProjSet (n r : ℕ) : IsClosed (grassmannProjSet n r) := by
  rw [show grassmannProjSet n r =
      {P : Matrix (Fin n) (Fin n) ℝ | Pᵀ = P} ∩ {P | P * P = P} ∩ {P | P.trace = (r : ℝ)} by
    ext P; simp only [mem_grassmannProjSet_iff_trace, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Matrix.IsSymm]; tauto]
  exact ((isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id)).inter
    (isClosed_eq continuous_id.matrix_trace continuous_const)

/-- `Matrix.grassmannProjSet n r` is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_grassmannProjSet (n r : ℕ) : IsCompact (grassmannProjSet n r) := by
  refine (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) (Real.sqrt r)).of_isClosed_subset
    (isClosed_grassmannProjSet n r) fun P hP ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg P),
    frobenius_norm_sq_of_mem_grassmannProjSet hP]

/-- `Matrix.grassmannProjSet n r` is nonempty iff `r ≤ n`. -/
theorem nonempty_grassmannProjSet_iff (n r : ℕ) : (grassmannProjSet n r).Nonempty ↔ r ≤ n :=
  ⟨fun ⟨P, hP⟩ ↦ by simpa only [← hP.2.2, Fintype.card_fin] using P.rank_le_card_height,
    fun hr ↦ ⟨stdGrassmannProj n r, stdGrassmannProj_mem_grassmannProjSet hr⟩⟩

/-- `Matrix.grassmannProjSet n r` is semialgebraic in `Fin n × Fin n → ℝ`. -/
theorem isSemialgebraic_grassmannProjSet (n r : ℕ) :
    TauCeti.IsSemialgebraic
      {x : Fin n × Fin n → ℝ | Matrix.of (Function.curry x) ∈ grassmannProjSet n r} := by
  rw [show {x : Fin n × Fin n → ℝ | Matrix.of (Function.curry x) ∈ grassmannProjSet n r} =
      (⋂ i : Fin n, ⋂ j : Fin n, {x | MvPolynomial.eval x
        (MvPolynomial.X (i, j) - MvPolynomial.X (j, i)) = 0}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {x | MvPolynomial.eval x
        ((∑ k : Fin n, MvPolynomial.X (i, k) * MvPolynomial.X (k, j)) -
          MvPolynomial.X (i, j)) = 0}) ∩
      {x | MvPolynomial.eval x
        ((∑ i : Fin n, MvPolynomial.X (i, i)) - MvPolynomial.C (r : ℝ)) = 0} by
    ext x
    simp only [Set.mem_ofPred_eq, mem_grassmannProjSet_iff_trace, Set.mem_inter_iff,
      Set.mem_iInter, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_eq_zero]
    refine ⟨fun ⟨hS, hI, hT⟩ ↦ ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ?_⟩,
      fun ⟨⟨hS, hI⟩, hT⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa [Function.curry] using congr_fun (congr_fun hS.eq j) i
    · simpa [Matrix.mul_apply, Function.curry] using congr_fun (congr_fun hI i) j
    · simpa [Matrix.trace, Function.curry] using hT
    · exact Matrix.ext fun i j ↦ by simpa [Function.curry] using hS j i
    · exact Matrix.ext fun i j ↦ by simpa [Matrix.mul_apply, Function.curry] using hI i j
    · simpa [Matrix.trace, Function.curry] using hT]
  exact ((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _).inter
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _)).inter (TauCeti.isSemialgebraic_eval_eq_zero _)

end GrassmannProjSet

/-! ### 2. Grassmann tangent subspace and dimension -/

section GrassmannTangentSubspace

private lemma frobenius_smul_eq {m p : Type*} [Fintype m] [Fintype p] (c : ℝ)
    (A : Matrix m p ℝ) :
    frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A = c • A := by
  refine ext_inner_right ℝ fun B ↦ ?_; rw [frobenius_inner_smul_left]
  exact @real_inner_smul_left (Matrix m p ℝ) frobeniusSeminormedAddCommGroup
    frobeniusInnerProductSpace A B c

private lemma frobenius_real_inner_eq_trace {m p : Type*} [Fintype m] [Fintype p]
    (A B : Matrix m p ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

/-- Euclidean tangent subspace `{H | H.IsSymm ∧ P * H + H * P = H}` at `P`. -/
def grassmannTangentSubspace {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    @Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) _ _
      frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk ℝ (Matrix (Fin n) (Fin n) ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := {H : Matrix (Fin n) (Fin n) ℝ | H.IsSymm ∧ P * H + H * P = H}
      add_mem' := fun {A B} hA hB ↦ ⟨hA.1.add hB.1, by
        change P * (A + B) + (A + B) * P = A + B
        rw [Matrix.mul_add, Matrix.add_mul]
        calc P * A + P * B + (A * P + B * P) = (P * A + A * P) + (P * B + B * P) := by abel
          _ = A + B := by rw [hA.2, hB.2]⟩
      zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩ }
    (fun c {A} hA ↦ by
      change (frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A).IsSymm ∧
        P * frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A +
          frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A * P =
          frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A
      rw [frobenius_smul_eq]
      exact ⟨by rw [Matrix.IsSymm, Matrix.transpose_smul, hA.1.eq], by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hA.2]⟩)

/-- Definitional expansion of `Matrix.grassmannTangentSubspace`. -/
theorem grassmannTangentSubspace_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    (grassmannTangentSubspace P : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {H : Matrix (Fin n) (Fin n) ℝ | H.IsSymm ∧ P * H + H * P = H} := rfl

/-- Membership criterion for `Matrix.grassmannTangentSubspace`. -/
@[simp, grind =]
theorem mem_grassmannTangentSubspace_iff {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ grassmannTangentSubspace P ↔ H.IsSymm ∧ P * H + H * P = H := Iff.rfl

/-- `Matrix.grassmannTangentSubspace P` is closed and admits an orthogonal projection. -/
instance instHasOrthogonalProjectionGrassmannTangentSubspace {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) : (grassmannTangentSubspace P).HasOrthogonalProjection := by
  have hclosed : IsClosed (grassmannTangentSubspace P : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [grassmannTangentSubspace_def]
    exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (isClosed_eq ((continuous_const.matrix_mul continuous_id).add
        (continuous_id.matrix_mul continuous_const)) continuous_id)
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Matrix (Fin n) (Fin n) ℝ) _ _ _
    (grassmannTangentSubspace P) hclosed.completeSpace_coe

/-- For idempotent `P`, every `H ∈ grassmannTangentSubspace P` satisfies `P * H * P = 0`. -/
theorem mul_tangent_mul_eq_zero {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℝ} (hIdem : P * P = P)
    (hH : H ∈ grassmannTangentSubspace P) : P * H * P = 0 := by
  have h2 : (2 : ℝ) • (P * H * P) = P * H * P := calc
    (2 : ℝ) • (P * H * P) = (P * P) * H * P + P * H * (P * P) := by rw [two_smul, hIdem]
    _ = P * (P * H + H * P) * P := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = P * H * P := by rw [(mem_grassmannTangentSubspace_iff.mp hH).2]
  ext i j; have hij := congr_fun (congr_fun h2 i) j
  change (2 : ℝ) * (P * H * P) i j = (P * H * P) i j at hij
  simp only [Matrix.zero_apply]; linarith

/-- Every tangent matrix `H ∈ grassmannTangentSubspace P` at idempotent `P` is traceless. -/
theorem trace_eq_zero_of_mem_grassmannTangentSubspace {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : P * P = P) (hH : H ∈ grassmannTangentSubspace P) : H.trace = 0 := by
  have htr1 : (P * H).trace = 0 := calc
    (P * H).trace = (P * (P * H)).trace := by rw [← Matrix.mul_assoc, hIdem]
    _ = (P * H * P).trace := by rw [Matrix.trace_mul_comm P (P * H), Matrix.mul_assoc]
    _ = 0 := by rw [mul_tangent_mul_eq_zero hIdem hH, Matrix.trace_zero]
  rw [← (mem_grassmannTangentSubspace_iff.mp hH).2, Matrix.trace_add, htr1,
    (Matrix.trace_mul_comm H P).trans htr1, add_zero]

private noncomputable def stdGrassmannTangentEquiv {n r : ℕ} (hr : r ≤ n) :
    (Fin r → Fin (n - r) → ℝ) ≃ₗ[ℝ] ↥(grassmannTangentSubspace (stdGrassmannProj n r)) :=
  let mk (B : Fin r → Fin (n - r) → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : (i : ℕ) < r then if hj : (j : ℕ) < r then 0 else B ⟨i.1, hi⟩ ⟨j.1 - r, by omega⟩
    else if hj : (j : ℕ) < r then B ⟨j.1, hj⟩ ⟨i.1 - r, by omega⟩ else 0
  { toFun := fun B ↦ ⟨mk B, ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.transpose_apply, mk, Matrix.of_apply]
        by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp [hi, hj],
      Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, stdGrassmannProj_def, Matrix.diagonal_mul,
          Matrix.mul_diagonal, mk, Matrix.of_apply]
        by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp [hi, hj]⟩⟩
    invFun := fun H a b ↦ H.1 ⟨a.1, lt_of_lt_of_le a.2 hr⟩ ⟨r + b.1, by omega⟩
    left_inv := fun B ↦ by
      ext a b; have ha : (⟨a.1, lt_of_lt_of_le a.2 hr⟩ : Fin n).1 < r := a.2
      have hb : ¬ (⟨r + b.1, by omega⟩ : Fin n).1 < r := by dsimp; omega
      simp [mk, ha, hb]
    right_inv := fun H ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
      have hij := congr_fun (congr_fun (mem_grassmannTangentSubspace_iff.mp H.2).2 i) j
      simp only [Matrix.add_apply, stdGrassmannProj_def, Matrix.diagonal_mul,
        Matrix.mul_diagonal] at hij
      by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
      · simp only [mk, Matrix.of_apply, dite_eq_left, hi, hj]
        simp only [hi, hj, ↓reduceIte, one_mul, mul_one] at hij; linarith
      · have hj' : (⟨r + (j.1 - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp [mk, hi, hj, hj']
      · have hi' : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp only [mk, Matrix.of_apply, dite_eq_right, dite_eq_left, hi, hj, Fin.eta, hi',
          not_false_eq_true]
        exact congr_fun (congr_fun (mem_grassmannTangentSubspace_iff.mp H.2).1.eq i) j
      · simp only [mk, Matrix.of_apply, dite_eq_right, hi, hj, not_false_eq_true]
        simp only [hi, hj, ↓reduceIte, zero_mul, mul_zero, add_zero] at hij; exact hij
    map_add' := fun B₁ B₂ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
      simp only [Submodule.coe_add, Matrix.add_apply, mk, Matrix.of_apply, Pi.add_apply]
      by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp [hi, hj]
    map_smul' := fun c B ↦ Subtype.ext <| by
      rw [Submodule.coe_smul]
      change mk (c • B) = frobeniusInnerProductSpace.toNormedSpace.toModule.smul c (mk B)
      rw [frobenius_smul_eq]; refine Matrix.ext fun i j ↦ ?_
      simp only [mk, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp [hi, hj] }

private noncomputable def orthConjGrassmannTangentEquiv {n : ℕ}
    {P₀ P U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hPU : P = U * P₀ * Uᵀ) :
    ↥(grassmannTangentSubspace P₀) ≃ₗ[ℝ] ↥(grassmannTangentSubspace P) :=
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  { toFun := fun H ↦ ⟨U * H.1 * Uᵀ, ⟨by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (mem_grassmannTangentSubspace_iff.mp H.2).1.eq, Matrix.mul_assoc], by
        calc P * (U * H.1 * Uᵀ) + (U * H.1 * Uᵀ) * P
            = U * (P₀ * (Uᵀ * U) * H.1 + H.1 * (Uᵀ * U) * P₀) * Uᵀ := by
              rw [hPU, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
          _ = U * (P₀ * H.1 + H.1 * P₀) * Uᵀ := by rw [hUtU, Matrix.mul_one, Matrix.mul_one]
          _ = U * H.1 * Uᵀ := by rw [(mem_grassmannTangentSubspace_iff.mp H.2).2]⟩⟩
    invFun := fun H ↦ ⟨Uᵀ * H.1 * U, ⟨by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (mem_grassmannTangentSubspace_iff.mp H.2).1.eq, Matrix.mul_assoc], by
        have hP₀ : P₀ = Uᵀ * P * U := by
          rw [hPU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
            Matrix.mul_one]
        calc P₀ * (Uᵀ * H.1 * U) + (Uᵀ * H.1 * U) * P₀
            = Uᵀ * (P * (U * Uᵀ) * H.1 + H.1 * (U * Uᵀ) * P) * U := by
              rw [hP₀, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
          _ = Uᵀ * (P * H.1 + H.1 * P) * U := by rw [hUUt, Matrix.mul_one, Matrix.mul_one]
          _ = Uᵀ * H.1 * U := by rw [(mem_grassmannTangentSubspace_iff.mp H.2).2]⟩⟩
    left_inv := fun H ↦ Subtype.ext <| by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun H ↦ Subtype.ext <| by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul, Matrix.mul_one]
    map_add' := fun _ _ ↦ Subtype.ext <| by simp only [Submodule.coe_add, Matrix.mul_add,
      Matrix.add_mul]
    map_smul' := fun c H ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply]
      change U * frobeniusInnerProductSpace.toNormedSpace.toModule.smul c H.1 * Uᵀ =
        frobeniusInnerProductSpace.toNormedSpace.toModule.smul c (U * H.1 * Uᵀ)
      rw [frobenius_smul_eq, frobenius_smul_eq, Matrix.mul_smul, Matrix.smul_mul] }

/-- Dimension of `Matrix.grassmannTangentSubspace P` for `P ∈ Matrix.grassmannProjSet n r`. -/
theorem finrank_grassmannTangentSubspace {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ grassmannProjSet n r) :
    Module.finrank ℝ (grassmannTangentSubspace P) = r * (n - r) := by
  have hr : r ≤ n := (nonempty_grassmannProjSet_iff n r).mp ⟨P, hP⟩
  obtain ⟨U, hU, hPU⟩ := exists_orth_conj_stdProj_of_mem_grassmannProjSet hP
  have h1 : Module.finrank ℝ (Fin r → Fin (n - r) → ℝ) = r * (n - r) := by
    simp [Module.finrank_pi_fintype]
  rw [← h1, (stdGrassmannTangentEquiv hr).finrank_eq,
    (orthConjGrassmannTangentEquiv hU hPU).finrank_eq]

end GrassmannTangentSubspace

/-! ### 3. Adjoint operator and orthogonal tangent projection -/

section GrassmannTangentProj

/-- Lie-algebraic commutator $\mathrm{ad}_P(X) = P X - X P$ on square real matrices. -/
def grassmannAd {n : Type*} [Fintype n] (P X : Matrix n n ℝ) : Matrix n n ℝ := P * X - X * P

/-- Definitional expansion of `Matrix.grassmannAd`. -/
theorem grassmannAd_def {n : Type*} [Fintype n] (P X : Matrix n n ℝ) :
    grassmannAd P X = P * X - X * P := rfl

@[simp] theorem grassmannAd_zero_right {n : Type*} [Fintype n] (P : Matrix n n ℝ) :
    grassmannAd P 0 = 0 := by simp [grassmannAd_def]

@[simp] theorem grassmannAd_neg_right {n : Type*} [Fintype n] (P X : Matrix n n ℝ) :
    grassmannAd P (-X) = -grassmannAd P X := by
  simp only [grassmannAd_def, Matrix.mul_neg, Matrix.neg_mul]; abel

@[simp] theorem grassmannAd_add_right {n : Type*} [Fintype n] (P X Y : Matrix n n ℝ) :
    grassmannAd P (X + Y) = grassmannAd P X + grassmannAd P Y := by
  simp only [grassmannAd_def, Matrix.mul_add, Matrix.add_mul]; abel

@[simp] theorem grassmannAd_sub_right {n : Type*} [Fintype n] (P X Y : Matrix n n ℝ) :
    grassmannAd P (X - Y) = grassmannAd P X - grassmannAd P Y := by
  simp only [grassmannAd_def, Matrix.mul_sub, Matrix.sub_mul]; abel

@[simp] theorem grassmannAd_smul_right {n : Type*} [Fintype n] (P : Matrix n n ℝ) (c : ℝ)
    (X : Matrix n n ℝ) : grassmannAd P (c • X) = c • grassmannAd P X := by
  simp only [grassmannAd_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Transpose of `Matrix.grassmannAd P X`. -/
theorem transpose_grassmannAd {n : Type*} [Fintype n] (P X : Matrix n n ℝ) :
    (grassmannAd P X)ᵀ = Xᵀ * Pᵀ - Pᵀ * Xᵀ := by
  simp only [grassmannAd_def, Matrix.transpose_sub, Matrix.transpose_mul]

/-- When `P.IsSymm`, `Matrix.grassmannAd P` is Frobenius self-adjoint. -/
theorem inner_grassmannAd_left {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (A B : Matrix n n ℝ) : ⟪grassmannAd P A, B⟫_ℝ = ⟪A, grassmannAd P B⟫_ℝ := by
  rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, transpose_grassmannAd, hP.eq,
    grassmannAd_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc Aᵀ P B, Matrix.mul_assoc P Aᵀ B, Matrix.trace_mul_comm P (Aᵀ * B),
    ← Matrix.mul_assoc Aᵀ B P]

/-- Orthogonal projection onto the Grassmann tangent space at `P`:
$\mathrm{ad}_P^2(\mathrm{sym}(X))$. -/
noncomputable def grassmannTangentProj {n : Type*} [Fintype n] (P X : Matrix n n ℝ) :
    Matrix n n ℝ :=
  grassmannAd P (grassmannAd P (symPart X))

/-- Definitional expansion of `Matrix.grassmannTangentProj`. -/
theorem grassmannTangentProj_def {n : Type*} [Fintype n] (P X : Matrix n n ℝ) :
    grassmannTangentProj P X = grassmannAd P (grassmannAd P (symPart X)) := rfl

/-- When `X.IsSymm`, `grassmannTangentProj P X = grassmannAd P (grassmannAd P X)`. -/
theorem grassmannTangentProj_of_isSymm {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    grassmannTangentProj P X = grassmannAd P (grassmannAd P X) := by
  rw [grassmannTangentProj_def, (symPart_eq_self_iff X).mpr hX]

/-- Expansion `P * X + X * P - (2 : ℝ) • (P * X * P)` for idempotent `P` and symmetric `X`. -/
theorem grassmannTangentProj_eq_add_sub {n : Type*} [Fintype n] {P X : Matrix n n ℝ}
    (hIdem : P * P = P) (hX : X.IsSymm) :
    grassmannTangentProj P X = P * X + X * P - (2 : ℝ) • (P * X * P) := by
  rw [grassmannTangentProj_of_isSymm P hX, grassmannAd_def, grassmannAd_def, Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.mul_assoc P P X, Matrix.mul_assoc X P P, hIdem, two_smul,
    Matrix.mul_assoc P X P]; abel

@[simp] theorem grassmannTangentProj_zero_right {n : Type*} [Fintype n] (P : Matrix n n ℝ) :
    grassmannTangentProj P 0 = 0 := by simp [grassmannTangentProj_def]

@[simp] theorem grassmannTangentProj_neg_right {n : Type*} [Fintype n] (P X : Matrix n n ℝ) :
    grassmannTangentProj P (-X) = -grassmannTangentProj P X := by simp [grassmannTangentProj_def]

@[simp] theorem grassmannTangentProj_add_right {n : Type*} [Fintype n] (P X Y : Matrix n n ℝ) :
    grassmannTangentProj P (X + Y) = grassmannTangentProj P X + grassmannTangentProj P Y := by
  simp [grassmannTangentProj_def]

@[simp] theorem grassmannTangentProj_sub_right {n : Type*} [Fintype n] (P X Y : Matrix n n ℝ) :
    grassmannTangentProj P (X - Y) = grassmannTangentProj P X - grassmannTangentProj P Y := by
  simp [grassmannTangentProj_def]

@[simp] theorem grassmannTangentProj_smul_right {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    (c : ℝ) (X : Matrix n n ℝ) :
    grassmannTangentProj P (c • X) = c • grassmannTangentProj P X := by
  simp [grassmannTangentProj_def]

private lemma mul_add_mul_grassmannAd {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hIdem : P * P = P) (Y : Matrix n n ℝ) :
    P * grassmannAd P Y + grassmannAd P Y * P = grassmannAd P Y := by
  rw [grassmannAd_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P Y,
    Matrix.mul_assoc Y P P, hIdem, Matrix.mul_assoc P Y P]; abel

/-- `Matrix.grassmannTangentProj P X` lies in `Matrix.grassmannTangentSubspace P`. -/
theorem grassmannTangentProj_mem_grassmannTangentSubspace {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (X : Matrix (Fin n) (Fin n) ℝ) :
    grassmannTangentProj P X ∈ grassmannTangentSubspace P := by
  refine ⟨?_, mul_add_mul_grassmannAd hIdem _⟩
  rw [grassmannTangentProj_def, Matrix.IsSymm, transpose_grassmannAd, transpose_grassmannAd,
    hSymm.eq, (isSymm_symPart X).eq]
  simp only [grassmannAd_def, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- `Matrix.grassmannTangentProj P` fixes every element of `Matrix.grassmannTangentSubspace P`. -/
theorem grassmannTangentProj_eq_self_of_mem {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : P * P = P) (hH : H ∈ grassmannTangentSubspace P) :
    grassmannTangentProj P H = H := by
  rw [grassmannTangentProj_eq_add_sub hIdem (mem_grassmannTangentSubspace_iff.mp hH).1,
    (mem_grassmannTangentSubspace_iff.mp hH).2, mul_tangent_mul_eq_zero hIdem hH, smul_zero,
    sub_zero]

/-- `Submodule.starProjection` onto `Matrix.grassmannTangentSubspace P` equals
`Matrix.grassmannTangentProj P`. -/
theorem starProjection_grassmannTangentSubspace_apply {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (X : Matrix (Fin n) (Fin n) ℝ) :
    (grassmannTangentSubspace P).starProjection X = grassmannTangentProj P X := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (grassmannTangentProj_mem_grassmannTangentSubspace hSymm hIdem X) ?_
  rw [Submodule.mem_orthogonal']; intro H hH; rw [inner_sub_left, sub_eq_zero]
  have h1 : ⟪X, H⟫_ℝ = ⟪symPart X, H⟫_ℝ := by
    conv_lhs => rw [← symPart_add_skewPart X]
    have hskew : ⟪H, skewPart X⟫_ℝ = 0 := by
      rw [← (symPart_eq_self_iff H).mpr (mem_grassmannTangentSubspace_iff.mp hH).1]
      exact frobenius_inner_symPart_skewPart H X
    rw [inner_add_left, real_inner_comm H (skewPart X), hskew, add_zero]
  have h2 : ⟪grassmannTangentProj P X, H⟫_ℝ = ⟪symPart X, H⟫_ℝ := by
    rw [grassmannTangentProj_def, inner_grassmannAd_left hSymm, inner_grassmannAd_left hSymm,
      ← grassmannTangentProj_of_isSymm P (mem_grassmannTangentSubspace_iff.mp hH).1,
      grassmannTangentProj_eq_self_of_mem hIdem hH]
  exact h1.trans h2.symm

/-- Exact normal remainder `(Q - P) - grassmannTangentProj P (Q - P)` for projectors `P, Q`. -/
theorem sub_grassmannTangentProj_eq {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPs : P.IsSymm) (hQs : Q.IsSymm) :
    (Q - P) - grassmannTangentProj P (Q - P) =
      (1 - (2 : ℝ) • P) * (Q - P) * (Q - P) := by
  rw [grassmannTangentProj_eq_add_sub hP (hQs.sub hPs)]
  have hsq : (Q - P) * (Q - P) = Q - Q * P - P * Q + P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ, hP]; abel
  have hPsq : P * ((Q - P) * (Q - P)) = P - P * Q * P := by
    rw [hsq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, hP, ← Matrix.mul_assoc P P Q, hP,
      Matrix.mul_assoc P Q P]; abel
  calc (Q - P) - (P * (Q - P) + (Q - P) * P - (2 : ℝ) • (P * (Q - P) * P))
      = (Q - Q * P - P * Q + P) - (2 : ℝ) • (P - P * Q * P) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, hP, two_smul]; abel
    _ = (Q - P) * (Q - P) - (2 : ℝ) • (P * ((Q - P) * (Q - P))) := by rw [← hPsq, ← hsq]
    _ = (1 - (2 : ℝ) • P) * ((Q - P) * (Q - P)) := by
        rw [Matrix.sub_mul (1 : Matrix n n ℝ) ((2 : ℝ) • P), Matrix.one_mul, Matrix.smul_mul]
    _ = (1 - (2 : ℝ) • P) * (Q - P) * (Q - P) := (Matrix.mul_assoc _ _ _).symm

/-- Quadratic Frobenius bound on `(Q - P) - grassmannTangentProj P (Q - P)` for projectors. -/
theorem norm_sub_grassmannTangentProj_le {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPs : P.IsSymm) (hQs : Q.IsSymm) :
    ‖(Q - P) - grassmannTangentProj P (Q - P)‖ ≤ ‖Q - P‖ ^ 2 := by
  rw [sub_grassmannTangentProj_eq hP hQ hPs hQs, Matrix.mul_assoc]
  have hrefl : (1 - (2 : ℝ) • P)ᵀ * (1 - (2 : ℝ) • P) = 1 := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hPs.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hP]
    ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hnorm_refl : ∀ A : Matrix n n ℝ, ‖(1 - (2 : ℝ) • P) * A‖ = ‖A‖ := fun A ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (1 - (2 : ℝ) • P)ᵀ, hrefl, Matrix.one_mul]
  rw [hnorm_refl ((Q - P) * (Q - P)), sq]
  exact frobenius_norm_mul (Q - P) (Q - P)

end GrassmannTangentProj

/-! ### 4. Riemannian gradient, Hessian, Taylor bound, and second derivatives along curves -/

section RiemannianCalculus

/-- Riemannian gradient on `Matrix.grassmannProjSet`. -/
noncomputable def grassmannRiemGrad {n : Type*} [Fintype n] (P G : Matrix n n ℝ) :
    Matrix n n ℝ :=
  grassmannTangentProj P G

/-- Definitional expansion of `Matrix.grassmannRiemGrad`. -/
theorem grassmannRiemGrad_def {n : Type*} [Fintype n] (P G : Matrix n n ℝ) :
    grassmannRiemGrad P G = grassmannTangentProj P G := rfl

/-- `Matrix.grassmannRiemGrad P G` lies in `Matrix.grassmannTangentSubspace P`. -/
theorem grassmannRiemGrad_mem_grassmannTangentSubspace {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (G : Matrix (Fin n) (Fin n) ℝ) :
    grassmannRiemGrad P G ∈ grassmannTangentSubspace P :=
  grassmannTangentProj_mem_grassmannTangentSubspace hSymm hIdem G

/-- Inner product of `Matrix.grassmannRiemGrad P G` with `H ∈ grassmannTangentSubspace P`. -/
theorem inner_grassmannRiemGrad_eq {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (hH : H ∈ grassmannTangentSubspace P)
    (G : Matrix (Fin n) (Fin n) ℝ) :
    ⟪grassmannRiemGrad P G, H⟫_ℝ = ⟪G, H⟫_ℝ := by
  rw [grassmannRiemGrad_def, ← starProjection_grassmannTangentSubspace_apply hSymm hIdem G,
    Submodule.inner_starProjection_left_eq_right,
    starProjection_grassmannTangentSubspace_apply hSymm hIdem H,
    grassmannTangentProj_eq_self_of_mem hIdem hH]

/-- Helmke–Hüper–Trumpf Riemannian Hessian on `Matrix.grassmannProjSet`. -/
noncomputable def grassmannRiemHess {n : Type*} [Fintype n] (P G : Matrix n n ℝ)
    (H : Matrix n n ℝ → Matrix n n ℝ) (ΔP : Matrix n n ℝ) : Matrix n n ℝ :=
  grassmannTangentProj P (H ΔP) - grassmannAd P (grassmannAd (symPart G) ΔP)

/-- Definitional expansion of `Matrix.grassmannRiemHess`. -/
theorem grassmannRiemHess_def {n : Type*} [Fintype n] (P G : Matrix n n ℝ)
    (H : Matrix n n ℝ → Matrix n n ℝ) (ΔP : Matrix n n ℝ) :
    grassmannRiemHess P G H ΔP =
      grassmannTangentProj P (H ΔP) - grassmannAd P (grassmannAd (symPart G) ΔP) := rfl

/-- Helmke–Hüper–Trumpf symmetrized block formula for `Matrix.grassmannRiemHess`. -/
theorem grassmannRiemHess_eq_two_smul_symPart {n : Type*} [Fintype n] [DecidableEq n]
    {P G : Matrix n n ℝ} {H : Matrix n n ℝ → Matrix n n ℝ} {ΔP : Matrix n n ℝ}
    (hIdem : P * P = P) (hP : P.IsSymm) (hG : G.IsSymm) (hH : (H ΔP).IsSymm)
    (hΔ : ΔP.IsSymm) :
    grassmannRiemHess P G H ΔP =
      (2 : ℝ) • symPart ((1 - P) * H ΔP * P + G * ΔP * P - ΔP * G * P) := by
  have htr : ((1 - P) * H ΔP * P + G * ΔP * P - ΔP * G * P)ᵀ =
      P * H ΔP * (1 - P) + P * ΔP * G - P * G * ΔP := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_one, hP.eq, hH.eq, hG.eq, hΔ.eq, Matrix.mul_assoc]
  rw [grassmannRiemHess_def, grassmannTangentProj_eq_add_sub hIdem hH,
    (symPart_eq_self_iff G).mpr hG, grassmannAd_def, grassmannAd_def]
  ext i j
  rw [Matrix.smul_apply, symPart_def, Matrix.smul_apply, Matrix.add_apply, htr]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring

/-- `Matrix.grassmannRiemHess P G H ΔP` lies in `Matrix.grassmannTangentSubspace P`. -/
theorem grassmannRiemHess_mem_grassmannTangentSubspace {n : ℕ}
    {P G : Matrix (Fin n) (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {ΔP : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (hIdem : P * P = P) (hΔ : ΔP.IsSymm) :
    grassmannRiemHess P G H ΔP ∈ grassmannTangentSubspace P := by
  refine Submodule.sub_mem _ (grassmannTangentProj_mem_grassmannTangentSubspace hP hIdem (H ΔP))
    ⟨?_, mul_add_mul_grassmannAd hIdem _⟩
  rw [Matrix.IsSymm, transpose_grassmannAd, transpose_grassmannAd, hP.eq,
    (isSymm_symPart G).eq, hΔ.eq]
  simp only [grassmannAd_def, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- **Symmetry of the Riemannian Hessian** on `Matrix.grassmannTangentSubspace P`. -/
theorem isSymmetric_grassmannRiemHess {n : ℕ} {P G : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hIdem : P * P = P)
    (hH : ∀ A B : Matrix (Fin n) (Fin n) ℝ, ⟪A, H B⟫_ℝ = ⟪H A, B⟫_ℝ)
    {Δ₁ Δ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Δ₁ ∈ grassmannTangentSubspace P) (h₂ : Δ₂ ∈ grassmannTangentSubspace P) :
    ⟪Δ₁, grassmannRiemHess P G H Δ₂⟫_ℝ = ⟪grassmannRiemHess P G H Δ₁, Δ₂⟫_ℝ := by
  have hcomm : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      A ∈ grassmannTangentSubspace P → B ∈ grassmannTangentSubspace P → P * A * B = A * B * P :=
    fun A B hA hB ↦ by
      calc P * A * B = (A - A * P) * B := by
            rw [eq_sub_of_add_eq (mem_grassmannTangentSubspace_iff.mp hA).2]
        _ = A * B - A * (B - B * P) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc,
            eq_sub_of_add_eq (mem_grassmannTangentSubspace_iff.mp hB).2]
        _ = A * B * P := by rw [Matrix.mul_sub, Matrix.mul_assoc, sub_sub_cancel]
  have h1 : ⟪Δ₁, grassmannTangentProj P (H Δ₂)⟫_ℝ = ⟪grassmannTangentProj P (H Δ₁), Δ₂⟫_ℝ := by
    rw [← starProjection_grassmannTangentSubspace_apply hP hIdem (H Δ₂),
      ← starProjection_grassmannTangentSubspace_apply hP hIdem (H Δ₁),
      ← Submodule.inner_starProjection_left_eq_right,
      starProjection_grassmannTangentSubspace_apply hP hIdem Δ₁,
      grassmannTangentProj_eq_self_of_mem hIdem h₁, hH Δ₁ Δ₂,
      Submodule.inner_starProjection_left_eq_right,
      starProjection_grassmannTangentSubspace_apply hP hIdem Δ₂,
      grassmannTangentProj_eq_self_of_mem hIdem h₂]
  have h2 : ⟪Δ₁, grassmannAd P (grassmannAd (symPart G) Δ₂)⟫_ℝ =
      ⟪grassmannAd P (grassmannAd (symPart G) Δ₁), Δ₂⟫_ℝ := by
    let S := symPart G
    change ⟪Δ₁, grassmannAd P (grassmannAd S Δ₂)⟫_ℝ = ⟪grassmannAd P (grassmannAd S Δ₁), Δ₂⟫_ℝ
    rw [real_inner_comm Δ₂, frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace,
      (mem_grassmannTangentSubspace_iff.mp h₁).1.eq,
      (mem_grassmannTangentSubspace_iff.mp h₂).1.eq]
    simp only [grassmannAd_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have htr : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
        (A * (P * (S * B))).trace = (S * (B * A * P)).trace ∧
        (A * (P * (B * S))).trace = (S * (A * P * B)).trace ∧
        (A * (S * B * P)).trace = (S * (B * P * A)).trace ∧
        (A * (B * S * P)).trace = (S * (P * A * B)).trace := fun A B ↦
      ⟨by rw [← Matrix.mul_assoc A P, Matrix.trace_mul_comm (A * P)]; simp only [Matrix.mul_assoc],
       by rw [← Matrix.mul_assoc A P, ← Matrix.mul_assoc (A * P), Matrix.trace_mul_comm _ S],
       by rw [Matrix.trace_mul_comm A]; simp only [Matrix.mul_assoc],
       by rw [Matrix.trace_mul_comm A, Matrix.mul_assoc _ P A, Matrix.mul_assoc B S,
            Matrix.trace_mul_comm B]; simp only [Matrix.mul_assoc]⟩
    obtain ⟨ht1, ht2, ht3, ht4⟩ := htr Δ₁ Δ₂
    obtain ⟨hs1, hs2, hs3, hs4⟩ := htr Δ₂ Δ₁
    rw [ht1, ht2, ht3, ht4, hs1, hs2, hs3, hs4, hcomm Δ₁ Δ₂ h₁ h₂, hcomm Δ₂ Δ₁ h₂ h₁]; ring
  rw [grassmannRiemHess_def, grassmannRiemHess_def, inner_sub_right, inner_sub_left, h1, h2]

private lemma inner_gradient_tangentProj_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ⟪grassmannRiemGrad P (gradient f P), X⟫_ℝ = ⟪gradient f P, grassmannTangentProj P X⟫_ℝ := by
  rw [grassmannRiemGrad_def, ← starProjection_grassmannTangentSubspace_apply hSymm hIdem,
    Submodule.inner_starProjection_left_eq_right,
    starProjection_grassmannTangentSubspace_apply hSymm hIdem]

private noncomputable def frobNormedEquiv (n : ℕ) :
    @LinearIsometryEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
      frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
      frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
      frobeniusNormedSpace.toModule
      frobeniusInnerProductSpace.toModule :=
  let M₁ := frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  let S₁ := frobeniusNormedSpace (R := ℝ) (m := Fin n) (n := Fin n) (α := ℝ)
  let I₂ := frobeniusInnerProductSpace (m := Fin n) (n := Fin n) (𝕜 := ℝ) (E := ℝ)
  @LinearIsometryEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ _ _
    M₁.toSeminormedAddCommGroup M₁.toSeminormedAddCommGroup S₁.toModule I₂.toModule
    (@LinearEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ _ _
      M₁.toAddCommGroup.toAddCommMonoid M₁.toAddCommGroup.toAddCommMonoid S₁.toModule I₂.toModule
      (@LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) _ _
        M₁.toAddCommGroup.toAddCommMonoid M₁.toAddCommGroup.toAddCommMonoid S₁.toModule I₂.toModule
        (@AddHom.mk _ _ M₁.toAddCommGroup.toAddCommMonoid.toAdd
          M₁.toAddCommGroup.toAddCommMonoid.toAdd id fun _ _ ↦ rfl)
        (fun c A ↦ by change c • A = I₂.toModule.smul c A; exact (frobenius_smul_eq c A).symm))
      id (fun _ ↦ rfl) (fun _ ↦ rfl)) (fun _ ↦ rfl)

private lemma taylor_transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    {f : F → ℝ} (hf : ContDiffOn ℝ 2 (fun x : E ↦ f (e x)) U) (hne : S.Nonempty) :
    ∃ M₀ M₁ M₂ δ : ℝ, 0 < δ ∧
      (∀ P ∈ S, |f (e P)| ≤ M₀ ∧ ‖gradient f (e P)‖ ≤ M₁) ∧
      ∀ P ∈ S, ∀ Q ∈ S, ‖Q - P‖ ≤ δ →
        |f (e Q) - f (e P) - ⟪gradient f (e P), e Q - e P⟫_ℝ| ≤ M₂ * ‖Q - P‖ ^ 2 := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  let S' : Set F := e '' S; let U' : Set F := e.symm ⁻¹' U
  have hS'_comp : IsCompact S' := hS.image e.continuous
  have hU'_open : IsOpen U' := hU.preimage e.symm.continuous
  have hSU' : S' ⊆ U' := fun _ ⟨x, hx, hxe⟩ ↦ by
    change e.symm _ ∈ U; rw [← hxe, e.symm_apply_apply]; exact hSU hx
  have hf' : ContDiffOn ℝ 2 f U' := by
    simpa [Function.comp_def] using hf.comp e.symm.contDiff.contDiffOn fun _ h ↦ h
  obtain ⟨δ, hδ, hthick⟩ := hS'_comp.exists_cthickening_subset_open hU'_open hSU'
  let K : Set F := Metric.cthickening (δ / 2) S'
  have hK_sub : K ⊆ U' := (Metric.cthickening_mono (half_le_self hδ.le) _).trans hthick
  have hS'_ne : S'.Nonempty := hne.image e
  have hK_comp : IsCompact K := by
    obtain ⟨R, hR⟩ := hS'_comp.isBounded.subset_closedBall 0
    refine (isCompact_closedBall 0 (R + δ)).of_isClosed_subset Metric.isClosed_cthickening
      fun M hM ↦ ?_
    obtain ⟨P, hP, hdist⟩ := (Metric.infDist_lt_iff hS'_ne).1
      ((TauCeti.mem_cthickening_iff_infDist_le hS'_ne (half_pos hδ).le).1 hM |>.trans_lt
        (half_lt_self hδ))
    rw [Metric.mem_closedBall, dist_zero_right]
    have hP_norm : ‖P‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hP
    calc ‖M‖ = ‖P + (M - P)‖ := by abel_nf
      _ ≤ ‖P‖ + ‖M - P‖ := norm_add_le _ _
      _ ≤ R + δ := add_le_add hP_norm (by rw [← dist_eq_norm]; exact hdist.le)
  have hK_ne : K.Nonempty := let ⟨P, hP⟩ := hS'_ne; ⟨P, Metric.self_subset_cthickening S' hP⟩
  have hgrad_cont : ContinuousOn (fun M ↦ ‖gradient f M‖) K := ContinuousOn.norm fun M hM ↦
    ((InnerProductSpace.toDual ℝ F).symm.continuous.continuousAt.comp
      ((hf'.contDiffAt (hU'_open.mem_nhds (hK_sub hM))).fderiv_right
        (m := 1) le_rfl).continuousAt).continuousWithinAt
  have hhess_cont : ContinuousOn (fun M ↦ ‖fderiv ℝ (fderiv ℝ f) M‖) K :=
    ContinuousOn.norm fun M hM ↦ (((hf'.contDiffAt (hU'_open.mem_nhds (hK_sub hM))).fderiv_right
      (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  obtain ⟨M₀_pt, _, hM₀⟩ := hK_comp.exists_isMaxOn hK_ne (hf'.continuousOn.mono hK_sub).abs
  obtain ⟨M₁_pt, _, hM₁⟩ := hK_comp.exists_isMaxOn hK_ne hgrad_cont
  obtain ⟨M₂_pt, _, hM₂⟩ := hK_comp.exists_isMaxOn hK_ne hhess_cont
  let M₀ := |f M₀_pt|; let M₁ := ‖gradient f M₁_pt‖; let M₂ := ‖fderiv ℝ (fderiv ℝ f) M₂_pt‖
  refine ⟨M₀, M₁, M₂ / 2, δ / 2, half_pos hδ, fun P hP ↦ ?_, fun P hP Q hQ hclose ↦ ?_⟩
  · have hP_K : e P ∈ K := Metric.self_subset_cthickening S' (Set.mem_image_of_mem e hP)
    exact ⟨hM₀ hP_K, hM₁ hP_K⟩
  · have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, e P + t • (e Q - e P) ∈ K := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hdist : dist (e P + t • (e Q - e P)) (e P) ≤ δ / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
          ← map_sub, e.norm_map]
        exact (mul_le_mul ht.2 hclose (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (TauCeti.mem_cthickening_iff_infDist_le hS'_ne (half_pos hδ).le).2
        ((Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem e hP)).trans hdist)
    let g : ℝ → ℝ := fun t ↦ f (e P + t • (e Q - e P))
    have hg_cd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 g t := fun t ht ↦
      (hf'.contDiffAt (hU'_open.mem_nhds (hK_sub (hseg t ht)))).comp t
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hg_2nd : ∀ t ∈ Set.uIoo (0 : ℝ) 1, |iteratedDeriv 2 g t| ≤ M₂ * ‖Q - P‖ ^ 2 :=
      fun t ht ↦ by
      have ht' := Set.uIoo_subset_uIcc_self ht
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        (hf'.contDiffAt (hU'_open.mem_nhds (hK_sub (hseg t ht')))).deriv_deriv_comp_add_smul,
        ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ f) (e P + t • (e Q - e P)) (e Q - e P) (e Q - e P)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) (e P + t • (e Q - e P)) (e Q - e P)‖ * ‖e Q - e P‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) (e P + t • (e Q - e P))‖ * ‖e Q - e P‖) * ‖e Q - e P‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₂ * ‖e Q - e P‖) * ‖e Q - e P‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM₂ (hseg t ht')) (norm_nonneg _)) (norm_nonneg _)
        _ = M₂ * ‖Q - P‖ ^ 2 := by rw [← map_sub, e.norm_map]; ring
    have htay := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hg_cd hg_2nd
    have hpoly : taylorWithinEval g 1 univ 0 1 = f (e P) + ⟪gradient f (e P), e Q - e P⟫_ℝ := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        Nat.zero_add, iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, sub_zero, smul_eq_mul]
      have hfP : HasFDerivAt f (fderiv ℝ f (e P)) (e P + (0 : ℝ) • (e Q - e P)) := by
        simpa only [zero_smul, add_zero] using
          ((hf'.contDiffAt
            (hU'_open.mem_nhds (hK_sub (hseg 0 Set.left_mem_uIcc)))).differentiableAt
              two_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ e P + s • (e Q - e P)) (e Q - e P) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e Q - e P)).const_add (e P)
      have hcomp := (hfP.comp_hasDerivAt 0 hline).deriv
      change deriv g 0 = fderiv ℝ f (e P) (e Q - e P) at hcomp
      rw [hcomp, ← inner_gradient_left]; simp [g]
    simp only [sub_zero, abs_one, one_pow, mul_one, Nat.reduceAdd, Nat.factorial_two,
      Nat.cast_ofNat] at htay
    rw [hpoly] at htay
    simpa [g, sub_sub] using
      htay.trans_eq (show M₂ * ‖Q - P‖ ^ 2 / 2 = M₂ / 2 * ‖Q - P‖ ^ 2 by ring)

/-- **Quadratic first-order Taylor bound on compact `Matrix.grassmannProjSet`**. -/
theorem grassmann_taylor_bound {n r : ℕ} {U : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hU : IsOpen U) (hsub : grassmannProjSet n r ⊆ U)
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ grassmannProjSet n r, ∀ Q ∈ grassmannProjSet n r,
      |f Q - f P - ⟪grassmannRiemGrad P (gradient f P), Q - P⟫_ℝ| ≤ C * ‖Q - P‖ ^ 2 := by
  by_cases hne : (grassmannProjSet n r).Nonempty
  · let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := frobeniusNormedSpace
    obtain ⟨M₀, M₁, M₂, δ, hδ, hbdd, hclose_bd⟩ :=
      taylor_transfer (frobNormedEquiv n) (isCompact_grassmannProjSet n r) hU hsub hf hne
    let C₁ : ℝ := M₂ + M₁; let C₂ : ℝ := (2 * M₀ + M₁ * (2 * Real.sqrt r)) / δ ^ 2
    refine ⟨max 1 (max C₁ C₂), lt_of_lt_of_le one_pos (le_max_left _ _), fun P hP Q hQ ↦ ?_⟩
    have hP₀ : |f P| ≤ M₀ := (hbdd P hP).1; have hQ₀ : |f Q| ≤ M₀ := (hbdd Q hQ).1
    have hP₁ : ‖gradient f P‖ ≤ M₁ := (hbdd P hP).2
    have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hP₀
    have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans hP₁
    by_cases hclose : ‖Q - P‖ ≤ δ
    · have htay' : |f Q - f P - ⟪gradient f P, Q - P⟫_ℝ| ≤ M₂ * ‖Q - P‖ ^ 2 :=
        hclose_bd P hP Q hQ hclose
      have hrem : |⟪gradient f P, (Q - P) - grassmannTangentProj P (Q - P)⟫_ℝ| ≤
          M₁ * ‖Q - P‖ ^ 2 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hP₁
        (norm_sub_grassmannTangentProj_le hP.2.1 hQ.2.1 hP.1 hQ.1) (norm_nonneg _) hM₁)
      calc |f Q - f P - ⟪grassmannRiemGrad P (gradient f P), Q - P⟫_ℝ|
          = |(f Q - f P - ⟪gradient f P, Q - P⟫_ℝ) +
              ⟪gradient f P, (Q - P) - grassmannTangentProj P (Q - P)⟫_ℝ| := by
            congr 1
            rw [inner_gradient_tangentProj_eq hP.1 hP.2.1,
              inner_sub_right (gradient f P) (Q - P) (grassmannTangentProj P (Q - P))]
            ring
        _ ≤ C₁ * ‖Q - P‖ ^ 2 := (abs_add_le _ _).trans (by linear_combination htay' + hrem)
        _ ≤ max 1 (max C₁ C₂) * ‖Q - P‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
    · have hfar : δ < ‖Q - P‖ := lt_of_not_ge hclose
      have hP_norm : ‖P‖ ≤ Real.sqrt r := by
        rw [← Real.sqrt_sq (norm_nonneg P), frobenius_norm_sq_of_mem_grassmannProjSet hP]
      have hQ_norm : ‖Q‖ ≤ Real.sqrt r := by
        rw [← Real.sqrt_sq (norm_nonneg Q), frobenius_norm_sq_of_mem_grassmannProjSet hQ]
      have hnorm_PQ : ‖Q - P‖ ≤ 2 * Real.sqrt r :=
        (norm_sub_le Q P).trans (by linear_combination hQ_norm + hP_norm)
      have hgrad_le : ‖grassmannRiemGrad P (gradient f P)‖ ≤ M₁ := by
        rw [grassmannRiemGrad_def, ← starProjection_grassmannTangentSubspace_apply hP.1 hP.2.1]
        exact ((grassmannTangentSubspace P).norm_starProjection_apply_le _).trans hP₁
      have hbound : |f Q - f P - ⟪grassmannRiemGrad P (gradient f P), Q - P⟫_ℝ| ≤
          2 * M₀ + M₁ * (2 * Real.sqrt r) :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith [hQ₀, hP₀]))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul hgrad_le hnorm_PQ (norm_nonneg _) hM₁)))
      calc |f Q - f P - ⟪grassmannRiemGrad P (gradient f P), Q - P⟫_ℝ|
          ≤ C₂ * δ ^ 2 := hbound.trans_eq (by dsimp [C₂]; field_simp [hδ.ne'])
        _ ≤ C₂ * ‖Q - P‖ ^ 2 := mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ hδ.le (norm_nonneg _)).2 hfar.le) (div_nonneg (by positivity) (sq_nonneg _))
        _ ≤ max 1 (max C₁ C₂) * ‖Q - P‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact ⟨1, one_pos, fun P hP ↦ False.elim (hne ⟨P, hP⟩)⟩

private lemma second_deriv_transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {f : F → ℝ} {γ : ℝ → E} {t₀ : ℝ}
    (hγ_cd : ContDiffAt ℝ 2 γ t₀) (hf_cd : ContDiffAt ℝ 2 (fun x : E ↦ f (e x)) (γ t₀)) :
    deriv (deriv (fun t ↦ f (e (γ t)))) t₀ =
      ⟪gradient f (e (γ t₀)), e (deriv (deriv γ) t₀)⟫_ℝ +
        ⟪e (fderiv ℝ (fun x : E ↦ e.symm (gradient f (e x))) (γ t₀) (deriv γ t₀)),
          e (deriv γ t₀)⟫_ℝ := by
  let γ' : ℝ → F := fun t ↦ e (γ t)
  have hγ'_cd : ContDiffAt ℝ 2 γ' t₀ :=
    e.toContinuousLinearEquiv.contDiff.contDiffAt.comp t₀ hγ_cd
  have hf'_cd : ContDiffAt ℝ 2 f (γ' t₀) := by
    rw [← e.symm_apply_apply (γ t₀)] at hf_cd
    exact (hf_cd.comp (γ' t₀)
      e.symm.toContinuousLinearEquiv.contDiff.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
  have hderiv_comp :
      (deriv fun t ↦ f (γ' t)) =ᶠ[𝓝 t₀] fun t ↦ ⟪gradient f (γ' t), deriv γ' t⟫_ℝ := by
    filter_upwards [hγ'_cd.eventually (by simp),
      hγ'_cd.continuousAt.tendsto.eventually (hf'_cd.eventually (by simp))] with t hct hft
    change deriv (f ∘ γ') t = _
    rw [((hft.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hct.differentiableAt two_ne_zero).hasDerivAt).deriv, inner_gradient_left]
  have hgrad_cd : ContDiffAt ℝ 1 (gradient f) (γ' t₀) :=
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      (hf'_cd.fderiv_right (m := 1) le_rfl)
  have hd_diff : DifferentiableAt ℝ (deriv γ') t₀ :=
    ((hγ'_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hcomp_deriv : deriv (deriv (fun t ↦ f (γ' t))) t₀ =
      ⟪gradient f (γ' t₀), deriv (deriv γ') t₀⟫_ℝ +
        ⟪fderiv ℝ (gradient f) (γ' t₀) (deriv γ' t₀), deriv γ' t₀⟫_ℝ := by
    rw [hderiv_comp.deriv_eq]
    exact (((hgrad_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t₀
      (hγ'_cd.differentiableAt two_ne_zero).hasDerivAt).inner ℝ hd_diff.hasDerivAt).deriv
  have hderiv1 : (deriv γ') =ᶠ[𝓝 t₀] fun t ↦ e (deriv γ t) := by
    filter_upwards [hγ_cd.eventually (by simp)] with t hct
    exact (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hct.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hγ_d_diff : DifferentiableAt ℝ (deriv γ) t₀ :=
    ((hγ_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hderiv2 : deriv (deriv γ') t₀ = e (deriv (deriv γ) t₀) := by
    rw [hderiv1.deriv_eq]
    exact (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀
      hγ_d_diff.hasDerivAt).deriv
  have hcomp_grad : fderiv ℝ (fun x : E ↦ e.symm (gradient f (e x))) (γ t₀) =
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (gradient f) (γ' t₀))).comp e.toContinuousLinearEquiv.toContinuousLinearMap :=
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (γ t₀)
      ((hgrad_cd.differentiableAt one_ne_zero).hasFDerivAt.comp (γ t₀)
        e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv
  rw [hcomp_deriv, hderiv2, hderiv1.self_of_nhds, hcomp_grad]; simp [γ']

private lemma transpose_deriv_eq_of_eventuallyEq {n : ℕ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hγ_sym : ∀ᶠ t in 𝓝 t₀, (γ t)ᵀ = γ t) (hγ_cd : ContDiffAt ℝ 2 γ t₀) :
    (deriv γ t₀).IsSymm ∧ (deriv (deriv γ) t₀).IsSymm := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := frobeniusNormedSpace
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  have htr_deriv : ∀ᶠ t in 𝓝 t₀, (deriv γ t)ᵀ = deriv γ t := by
    filter_upwards [hγ_sym.eventually_nhds, hγ_cd.eventually (by simp)] with t ht hct
    have hdt := (hct.differentiableAt two_ne_zero).hasDerivAt
    exact (trCLM.hasFDerivAt.comp_hasDerivAt t hdt).unique (hdt.congr_of_eventuallyEq ht)
  have hd_diff : DifferentiableAt ℝ (deriv γ) t₀ :=
    ((hγ_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  exact ⟨htr_deriv.self_of_nhds, (trCLM.hasFDerivAt.comp_hasDerivAt t₀ hd_diff.hasDerivAt).unique
    (hd_diff.hasDerivAt.congr_of_eventuallyEq htr_deriv)⟩

private lemma inner_sym_refl_sq_eq_neg_ad {n : ℕ} {P G ΔP : Matrix (Fin n) (Fin n) ℝ}
    (hPs : P.IsSymm) (hΔs : ΔP.IsSymm) (hΔ_mem : ΔP ∈ grassmannTangentSubspace P)
    (hcomm_Δ2 : P * (ΔP * ΔP) = (ΔP * ΔP) * P) :
    ⟪G, (2 : ℝ) • ((1 - (2 : ℝ) • P) * (ΔP * ΔP))⟫_ℝ =
      ⟪-grassmannAd P (grassmannAd (symPart G) ΔP), ΔP⟫_ℝ := by
  let S := symPart G
  have hS_sym : S.IsSymm := isSymm_symPart G
  have hrefl_sym : ((1 - (2 : ℝ) • P) * (ΔP * ΔP)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, hPs.eq, Matrix.transpose_mul, hΔs.eq, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, ← hcomm_Δ2, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have h2sym : ((2 : ℝ) • ((1 - (2 : ℝ) • P) * (ΔP * ΔP))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hrefl_sym.eq]
  have hgrad_sym : ⟪G, (2 : ℝ) • ((1 - (2 : ℝ) • P) * (ΔP * ΔP))⟫_ℝ =
      ⟪S, (2 : ℝ) • ((1 - (2 : ℝ) • P) * (ΔP * ΔP))⟫_ℝ := by
    conv_lhs => rw [← symPart_add_skewPart G]
    rw [inner_add_left, real_inner_comm _ (skewPart G), ← (symPart_eq_self_iff _).mpr h2sym,
      frobenius_inner_symPart_skewPart, add_zero]
  change _ = ⟪-grassmannAd P (grassmannAd S ΔP), ΔP⟫_ℝ
  rw [hgrad_sym, inner_neg_left, inner_grassmannAd_left hPs, grassmannAd_def P ΔP,
    grassmannAd_def S ΔP, frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, hS_sym.eq]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, hS_sym.eq, hΔs.eq]
  have hadP : P * ΔP - ΔP * P = (2 : ℝ) • (P * ΔP) - ΔP := by
    have h := (mem_grassmannTangentSubspace_iff.mp hΔ_mem).2
    calc P * ΔP - ΔP * P = P * ΔP - (ΔP - P * ΔP) := by rw [eq_sub_of_add_eq' h]
      _ = (2 : ℝ) • (P * ΔP) - ΔP := by rw [two_smul]; abel
  have hΔPΔ : ΔP * P * ΔP = ΔP * ΔP - P * (ΔP * ΔP) := by
    calc ΔP * P * ΔP = (ΔP - P * ΔP) * ΔP := by
          rw [eq_sub_of_add_eq' (mem_grassmannTangentSubspace_iff.mp hΔ_mem).2]
      _ = ΔP * ΔP - P * (ΔP * ΔP) := by rw [Matrix.sub_mul, Matrix.mul_assoc]
  have htr1 : (ΔP * S * ΔP).trace = (S * (ΔP * ΔP)).trace := by
    rw [Matrix.trace_mul_comm (ΔP * S), ← Matrix.mul_assoc ΔP ΔP S, Matrix.trace_mul_comm _ S]
  have htr2 : (S * ΔP * (P * ΔP)).trace =
      (S * (ΔP * ΔP)).trace - (S * (P * (ΔP * ΔP))).trace := by
    rw [Matrix.mul_assoc S ΔP (P * ΔP), ← Matrix.mul_assoc ΔP P ΔP, hΔPΔ, Matrix.mul_sub,
      Matrix.trace_sub]
  have htr3 : (ΔP * S * (P * ΔP)).trace = (S * (P * (ΔP * ΔP))).trace := by
    rw [Matrix.mul_assoc ΔP S (P * ΔP), Matrix.trace_mul_comm ΔP, Matrix.mul_assoc S,
      Matrix.mul_assoc P ΔP ΔP]
  have hLHS : (S * ((2 : ℝ) • ((1 - (2 : ℝ) • P) * (ΔP * ΔP)))).trace =
      2 * (S * (ΔP * ΔP)).trace - 4 * (S * (P * (ΔP * ΔP))).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← Matrix.mul_assoc S P (ΔP * ΔP), Matrix.mul_assoc S P (ΔP * ΔP)]; ring
  have hRHS : ((S * ΔP - ΔP * S) * (P * ΔP - ΔP * P)).trace =
      2 * (S * (ΔP * ΔP)).trace - 4 * (S * (P * (ΔP * ΔP))).trace := by
    rw [hadP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr1, htr2, htr3, Matrix.mul_assoc S ΔP ΔP]; ring
  rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
  exact hLHS.trans hRHS.symm

/-- Second derivative identity along any `C²` curve `γ` on `Matrix.grassmannProjSet n r`. -/
theorem second_deriv_comp_curve_of_mem_grassmannProjSet_add {n r : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hγ_mem : ∀ᶠ t in 𝓝 t₀, γ t ∈ grassmannProjSet n r)
    (hγ_cd : ContDiffAt ℝ 2 γ t₀) (hf_cd : ContDiffAt ℝ 2 f (γ t₀)) :
    deriv (deriv (f ∘ γ)) t₀ =
      ⟪grassmannRiemHess (γ t₀) (gradient f (γ t₀)) (fderiv ℝ (gradient f) (γ t₀))
          (deriv γ t₀), deriv γ t₀⟫_ℝ +
        ⟪grassmannRiemGrad (γ t₀) (gradient f (γ t₀)), deriv (deriv γ) t₀⟫_ℝ := by
  let P := γ t₀; let ΔP := deriv γ t₀; let Γ'' := deriv (deriv γ) t₀
  have hP : P ∈ grassmannProjSet n r := hγ_mem.self_of_nhds
  have hcomp_deriv :
      deriv (deriv (f ∘ γ)) t₀ = ⟪gradient f P, Γ''⟫_ℝ + ⟪fderiv ℝ (gradient f) P ΔP, ΔP⟫_ℝ :=
    second_deriv_transfer (frobNormedEquiv n) hγ_cd hf_cd
  obtain ⟨hΔ_sym, hΓ''_sym⟩ :=
    transpose_deriv_eq_of_eventuallyEq (hγ_mem.mono fun t ht ↦ ht.1.eq) hγ_cd
  have hsq_deriv : ∀ᶠ t in 𝓝 t₀, deriv γ t * γ t + γ t * deriv γ t = deriv γ t := by
    filter_upwards [(hγ_mem.mono fun t ht ↦ ht.2.1).eventually_nhds,
      hγ_cd.eventually (by simp)] with t ht hct
    have hdt := (hct.differentiableAt two_ne_zero).hasDerivAt
    exact (hdt.mul hdt).unique (hdt.congr_of_eventuallyEq ht)
  have hΔ_mem : ΔP ∈ grassmannTangentSubspace P :=
    ⟨hΔ_sym, (add_comm _ _).trans hsq_deriv.self_of_nhds⟩
  have hγ'_diff : DifferentiableAt ℝ (deriv γ) t₀ :=
    ((hγ_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have h2nd_id : Γ'' * P + (2 : ℝ) • (ΔP * ΔP) + P * Γ'' = Γ'' := by
    have hd := ((hγ'_diff.hasDerivAt.mul (hγ_cd.differentiableAt two_ne_zero).hasDerivAt).add
      ((hγ_cd.differentiableAt two_ne_zero).hasDerivAt.mul hγ'_diff.hasDerivAt)).unique
      (hγ'_diff.hasDerivAt.congr_of_eventuallyEq hsq_deriv)
    calc Γ'' * P + (2 : ℝ) • (ΔP * ΔP) + P * Γ''
        = Γ'' * P + ΔP * ΔP + (ΔP * ΔP + P * Γ'') := by rw [two_smul]; abel
      _ = Γ'' := hd
  have hcomm_Δ2 : P * (ΔP * ΔP) = (ΔP * ΔP) * P := by
    have hΔP := (mem_grassmannTangentSubspace_iff.mp hΔ_mem).2
    calc P * (ΔP * ΔP) = (ΔP - ΔP * P) * ΔP := by rw [← Matrix.mul_assoc, eq_sub_of_add_eq hΔP]
      _ = ΔP * ΔP - ΔP * (ΔP - ΔP * P) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, eq_sub_of_add_eq hΔP]
      _ = (ΔP * ΔP) * P := by rw [Matrix.mul_sub, Matrix.mul_assoc, sub_sub_cancel]
  have hPΓ''P : P * Γ'' * P = (-2 : ℝ) • (P * (ΔP * ΔP)) := by
    have h1 : P * (ΔP * ΔP) * P = P * (ΔP * ΔP) := by
      rw [Matrix.mul_assoc, ← hcomm_Δ2, ← Matrix.mul_assoc, hP.2.1]
    have h2 : P * (Γ'' * P) * P = P * Γ'' * P := by
      rw [Matrix.mul_assoc P (Γ'' * P) P, Matrix.mul_assoc Γ'' P P, hP.2.1,
        ← Matrix.mul_assoc P Γ'' P]
    have h3 : P * (P * Γ'') * P = P * Γ'' * P := by rw [← Matrix.mul_assoc P P Γ'', hP.2.1]
    have hmul' : (2 : ℝ) • (P * Γ'' * P) + (2 : ℝ) • (P * (ΔP * ΔP)) = P * Γ'' * P := calc
      (2 : ℝ) • (P * Γ'' * P) + (2 : ℝ) • (P * (ΔP * ΔP))
          = P * (Γ'' * P) * P + P * ((2 : ℝ) • (ΔP * ΔP)) * P + P * (P * Γ'') * P := by
            rw [h2, h3, Matrix.mul_smul, Matrix.smul_mul, h1, two_smul]; abel
      _ = P * (Γ'' * P + (2 : ℝ) • (ΔP * ΔP) + P * Γ'') * P := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = P * Γ'' * P := by rw [h2nd_id]
    ext i j; have hij := congr_fun (congr_fun hmul' i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
  have hΓ''_split : Γ'' = grassmannTangentProj P Γ'' +
      (2 : ℝ) • ((1 - (2 : ℝ) • P) * (ΔP * ΔP)) := by
    rw [grassmannTangentProj_eq_add_sub hP.2.1 hΓ''_sym, hPΓ''P]
    have hlin : P * Γ'' + Γ'' * P = Γ'' - (2 : ℝ) • (ΔP * ΔP) := eq_sub_of_add_eq (by
      calc (P * Γ'' + Γ'' * P) + (2 : ℝ) • (ΔP * ΔP)
          = Γ'' * P + (2 : ℝ) • (ΔP * ΔP) + P * Γ'' := by abel
        _ = Γ'' := h2nd_id)
    rw [hlin, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hgrad_Γ'' : ⟪gradient f P, Γ''⟫_ℝ =
      ⟪grassmannRiemGrad P (gradient f P), Γ''⟫_ℝ +
        ⟪-grassmannAd P (grassmannAd (symPart (gradient f P)) ΔP), ΔP⟫_ℝ := by
    conv_lhs => rw [hΓ''_split]
    rw [inner_add_right, ← inner_gradient_tangentProj_eq hP.1 hP.2.1,
      inner_sym_refl_sq_eq_neg_ad hP.1 hΔ_sym hΔ_mem hcomm_Δ2]
  have hhess_proj : ⟪grassmannTangentProj P (fderiv ℝ (gradient f) P ΔP), ΔP⟫_ℝ =
      ⟪fderiv ℝ (gradient f) P ΔP, ΔP⟫_ℝ := by
    rw [← starProjection_grassmannTangentSubspace_apply hP.1 hP.2.1,
      Submodule.inner_starProjection_left_eq_right,
      starProjection_grassmannTangentSubspace_apply hP.1 hP.2.1,
      grassmannTangentProj_eq_self_of_mem hP.2.1 hΔ_mem]
  rw [hcomp_deriv, hgrad_Γ'', grassmannRiemHess_def, inner_sub_left, inner_neg_left,
    hhess_proj]; ring

/-- Second derivative along a `C²` curve `γ` on `Matrix.grassmannProjSet n r`
at a critical point. -/
theorem second_deriv_comp_curve_of_mem_grassmannProjSet {n r : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hγ_mem : ∀ᶠ t in 𝓝 t₀, γ t ∈ grassmannProjSet n r)
    (hγ_cd : ContDiffAt ℝ 2 γ t₀) (hf_cd : ContDiffAt ℝ 2 f (γ t₀))
    (hcrit : grassmannRiemGrad (γ t₀) (gradient f (γ t₀)) = 0) :
    deriv (deriv (f ∘ γ)) t₀ =
      ⟪grassmannRiemHess (γ t₀) (gradient f (γ t₀)) (fderiv ℝ (gradient f) (γ t₀))
          (deriv γ t₀), deriv γ t₀⟫_ℝ := by
  rw [second_deriv_comp_curve_of_mem_grassmannProjSet_add hγ_mem hγ_cd hf_cd, hcrit,
    inner_zero_left, add_zero]

/-- Concrete `n = 2, r = 1` witness on `Matrix.grassmannProjSet`, tangent subspace,
and Hessian. -/
theorem grassmannProjector_witness_fin2_fin1 :
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := stdGrassmannProj 2 1
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
    P₀ ∈ grassmannProjSet 2 1 ∧ P₀ ∉ grassmannProjSet 2 2 ∧
    Module.finrank ℝ (grassmannTangentSubspace P₀) = 1 ∧
    H₀ ∈ grassmannTangentSubspace P₀ ∧ H₀ ≠ 0 ∧ H₀.trace = 0 ∧
    grassmannTangentProj P₀ H₀ = H₀ ∧ grassmannTangentProj P₀ P₀ = 0 ∧
    grassmannRiemHess P₀ G₀ (fun _ ↦ 0) H₀ = !![0, -2; -2, 0] ∧
    ⟪H₀, grassmannRiemHess P₀ G₀ (fun _ ↦ 0) H₀⟫_ℝ = -4 := by
  intro P₀ H₀ G₀
  have hP₀ : P₀ ∈ grassmannProjSet 2 1 := stdGrassmannProj_mem_grassmannProjSet (by decide)
  have hnot2 : P₀ ∉ grassmannProjSet 2 2 := fun h ↦ by
    have ht := trace_eq_of_mem_grassmannProjSet h
    have ht1 := trace_stdGrassmannProj (n := 2) (r := 1) (by decide)
    norm_num [P₀] at ht ht1; linarith
  have hH₀ : H₀ ∈ grassmannTangentSubspace P₀ :=
    ⟨Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [H₀],
     Matrix.ext fun i j ↦ by
       fin_cases i <;> fin_cases j <;>
         simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, P₀, H₀,
           stdGrassmannProj_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           Fin.isValue] <;> norm_num⟩
  have hproj_P : grassmannTangentProj P₀ P₀ = 0 := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [grassmannTangentProj_eq_add_sub hP₀.2.1 hP₀.1, P₀, Matrix.mul_apply]; norm_num
  have hhess : grassmannRiemHess P₀ G₀ (fun _ ↦ 0) H₀ = !![0, -2; -2, 0] :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [grassmannRiemHess_def, grassmannTangentProj_zero_right, grassmannAd_def,
          symPart_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, P₀, G₀, H₀,
          stdGrassmannProj_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue] <;> norm_num
  have hquad : ⟪H₀, grassmannRiemHess P₀ G₀ (fun _ ↦ 0) H₀⟫_ℝ = -4 := by
    rw [hhess, frobenius_real_inner_eq_trace]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, H₀]; norm_num
  exact ⟨hP₀, hnot2, (finrank_grassmannTangentSubspace hP₀).trans (by decide), hH₀,
    fun h ↦ by simpa [H₀] using congr_fun (congr_fun h 0) 1,
    trace_eq_zero_of_mem_grassmannTangentSubspace hP₀.2.1 hH₀,
    grassmannTangentProj_eq_self_of_mem hP₀.2.1 hH₀, hproj_P, hhess, hquad⟩

end RiemannianCalculus

end Matrix
