module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gao's Quantum Union Bound for Sequential Projective Measurements

For orthogonal projections on an inner-product space over `𝕜` (`ℝ` or `ℂ`) and on
finite-dimensional matrix algebras `Matrix n n 𝕜`, this module establishes **Gao's Quantum Union
Bound** (J. Gao, *Phys. Rev. A* 92, 052331, 2015; elementary Hilbert-space proof following
R. O'Donnell and R. Venkateswaran, *SOSA*, 2022) under standard Lean axioms.

Given orthogonal projections `P₀, …, P_{m-1}` applied sequentially to a vector `x`, the
squared-norm loss satisfies
`‖x‖ ^ 2 - ‖P_{m-1} ⋯ P₀ x‖ ^ 2 ≤ 4 * ∑ k, ‖(1 - P_k) x‖ ^ 2`,
and for a positive semidefinite matrix `ρ` (specializing to `1 - Re Tr(M ρ Mᴴ)` on density
matrices `ρ` with `M = P_{m-1} ⋯ P₀`),
`Re Tr(ρ) - Re Tr(M ρ Mᴴ) ≤ 4 * ∑ k, Re Tr((1 - P_k) ρ)`.
When the projections pairwise commute, the factor `4` sharpens to the classical union-bound factor
`1`; an explicit two-dimensional non-commuting pure-state and rank-one projection witness shows
that the factor-`1` bound strictly fails without commutativity (`9 / 25 < 369 / 625`).

## Main declarations

- `InnerProductSpace.IsOrthogonalProj`, `InnerProductSpace.isOrthogonalProj_def`,
  `InnerProductSpace.isOrthogonalProj_iff`, `InnerProductSpace.IsOrthogonalProj.id`,
  `InnerProductSpace.IsOrthogonalProj.zero`, `InnerProductSpace.IsOrthogonalProj.one_sub`,
  `InnerProductSpace.IsOrthogonalProj.norm_sq_add_norm_one_sub_sq`,
  `InnerProductSpace.IsOrthogonalProj.norm_apply_le`.
- `InnerProductSpace.seqProjApply`, `InnerProductSpace.seqProjApply_def`,
  `InnerProductSpace.seqProjApply_nil`, `InnerProductSpace.seqProjApply_cons`,
  `InnerProductSpace.seqProjApply_append`.
- `InnerProductSpace.norm_sq_sub_norm_seqProjApply_sq_le`,
  `InnerProductSpace.norm_sq_sub_norm_seqProjOfFn_sq_le`,
  `InnerProductSpace.one_sub_norm_seqProjOfFn_sq_le`,
  `InnerProductSpace.norm_sq_sub_norm_seqProjApply_sq_le_of_commute`.
- `Matrix.IsOrthogonalProjection`, `Matrix.isOrthogonalProjection_def`,
  `Matrix.isOrthogonalProjection_iff`, `Matrix.isOrthogonalProjection_zero`,
  `Matrix.isOrthogonalProjection_one`, `Matrix.IsOrthogonalProjection.one_sub`,
  `Matrix.IsOrthogonalProjection.posSemidef`, `Matrix.IsOrthogonalProjection.isEffect`.
- `Matrix.seqProjListProd`, `Matrix.seqProjProd`, `Matrix.seqProjListProd_def`,
  `Matrix.seqProjListProd_nil`, `Matrix.seqProjListProd_cons`, `Matrix.seqProjListProd_append`,
  `Matrix.seqProjProd_def`, `Matrix.seqProjProd_zero`.
- `Matrix.PosSemidef.re_trace_sub_seqProjListProd_le`,
  `Matrix.PosSemidef.re_trace_sub_seqProjProd_le`,
  `Matrix.IsDensityMatrix.one_sub_re_trace_seqProjListProd_le`,
  `Matrix.IsDensityMatrix.one_sub_re_trace_seqProjProd_le`,
  `Matrix.PosSemidef.re_trace_sub_seqProjListProd_le_of_commute`,
  `Matrix.exists_noncommuting_fin_two_strict_gt_classical_union_bound`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace InnerProductSpace

/-! ### Section 1: Orthogonal Projections and Gao's Quantum Union Bound on Inner-Product Spaces -/

section HilbertSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A continuous linear operator `P : E →L[𝕜] E` on an inner-product space is an *orthogonal
projection* if it is symmetric (`⟪P x, y⟫_𝕜 = ⟪x, P y⟫_𝕜`) and idempotent (`P.comp P = P`). -/
def IsOrthogonalProj (P : E →L[𝕜] E) : Prop :=
  (∀ x y : E, ⟪P x, y⟫_𝕜 = ⟪x, P y⟫_𝕜) ∧ P.comp P = P

/-- Definitional expansion of `InnerProductSpace.IsOrthogonalProj`. -/
theorem isOrthogonalProj_def (P : E →L[𝕜] E) :
    IsOrthogonalProj P = ((∀ x y : E, ⟪P x, y⟫_𝕜 = ⟪x, P y⟫_𝕜) ∧ P.comp P = P) := by rfl

/-- Characterization of `InnerProductSpace.IsOrthogonalProj` by symmetry and idempotence. -/
@[simp, grind =]
theorem isOrthogonalProj_iff {P : E →L[𝕜] E} :
    IsOrthogonalProj P ↔ (∀ x y : E, ⟪P x, y⟫_𝕜 = ⟪x, P y⟫_𝕜) ∧ P.comp P = P := by rfl

private theorem IsOrthogonalProj.apply_apply {P : E →L[𝕜] E} (hP : IsOrthogonalProj P) (x : E) :
    P (P x) = P x := DFunLike.congr_fun hP.2 x

private theorem one_sub_clm_apply (P : E →L[𝕜] E) (x : E) : (1 - P) x = x - P x := by
  rw [ContinuousLinearMap.one_def]; rfl

/-- The identity continuous linear map is an orthogonal projection. -/
theorem IsOrthogonalProj.id : IsOrthogonalProj (ContinuousLinearMap.id 𝕜 E) :=
  ⟨fun _ _ ↦ rfl, ContinuousLinearMap.id_comp _⟩

/-- The zero continuous linear map is an orthogonal projection. -/
theorem IsOrthogonalProj.zero : IsOrthogonalProj (0 : E →L[𝕜] E) :=
  ⟨fun _ _ ↦ by simp, ContinuousLinearMap.zero_comp _⟩

/-- The complementary operator `1 - P` of an orthogonal projection `P` is an orthogonal
projection. -/
theorem IsOrthogonalProj.one_sub {P : E →L[𝕜] E} (hP : IsOrthogonalProj P) :
    IsOrthogonalProj (1 - P) := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · rw [one_sub_clm_apply, one_sub_clm_apply, inner_sub_left, inner_sub_right, hP.1 x y]
  · ext x
    rw [ContinuousLinearMap.comp_apply, one_sub_clm_apply, one_sub_clm_apply, map_sub,
      hP.apply_apply, sub_self, sub_zero]

/-- Pythagorean decomposition for an orthogonal projection:
`‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem IsOrthogonalProj.norm_sq_add_norm_one_sub_sq {P : E →L[𝕜] E} (hP : IsOrthogonalProj P)
    (x : E) : ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪P x, (1 - P) x⟫_𝕜 = 0 := by
    rw [hP.1, one_sub_clm_apply, map_sub, hP.apply_apply, sub_self, inner_zero_right]
  have hsum : P x + (1 - P) x = x := by rw [one_sub_clm_apply, add_sub_cancel]
  have hsq := norm_add_sq (𝕜 := 𝕜) (P x) ((1 - P) x)
  rw [hsum, horth, map_zero, mul_zero, add_zero] at hsq
  exact hsq.symm

/-- Every orthogonal projection is a norm contraction (`‖P x‖ ≤ ‖x‖`). -/
theorem IsOrthogonalProj.norm_apply_le {P : E →L[𝕜] E} (hP : IsOrthogonalProj P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  nlinarith [hP.norm_sq_add_norm_one_sub_sq x, sq_nonneg ‖(1 - P) x‖, norm_nonneg (P x),
    norm_nonneg x]

/-- Sequential left-to-right application `P_{m-1} (⋯ (P₀ x))` of a list of operators `P` to a
vector `x`. -/
def seqProjApply (P : List (E →L[𝕜] E)) (x : E) : E := P.foldl (fun v Q ↦ Q v) x

/-- Definitional expansion of `InnerProductSpace.seqProjApply`. -/
theorem seqProjApply_def (P : List (E →L[𝕜] E)) (x : E) :
    seqProjApply P x = P.foldl (fun v Q ↦ Q v) x := by rfl

/-- Applying the empty list of operators acts as the identity. -/
@[simp, grind =]
theorem seqProjApply_nil (x : E) : seqProjApply ([] : List (E →L[𝕜] E)) x = x := by rfl

/-- Applying `Q :: P` applies `Q` first and then `P` sequentially to `Q x`. -/
@[simp, grind =]
theorem seqProjApply_cons (Q : E →L[𝕜] E) (P : List (E →L[𝕜] E)) (x : E) :
    seqProjApply (Q :: P) x = seqProjApply P (Q x) := by rfl

/-- Sequential application across `P₁ ++ P₂` composes `P₁` followed by `P₂`. -/
theorem seqProjApply_append (P₁ P₂ : List (E →L[𝕜] E)) (x : E) :
    seqProjApply (P₁ ++ P₂) x = seqProjApply P₂ (seqProjApply P₁ x) := by
  simp only [seqProjApply_def, List.foldl_append]

/-- Key inductive inner-product estimate (following O'Donnell–Venkateswaran): decomposing
`y - seqProjApply P y = ∑ k, (1 - P_k) y_k` via `(1 - P_k)² = 1 - P_k`, Cauchy–Schwarz, and
`4 a b ≤ a² + 4 b²` bounds `4 * Re ⟪y - seqProjApply P y, z⟫_𝕜` by
`(‖y‖² - ‖seqProjApply P y‖²) + 4 * ∑ k, ‖(1 - P_k) z‖²`. -/
private theorem four_mul_re_inner_sub_seqProjApply_le {P : List (E →L[𝕜] E)}
    (hP : ∀ Q ∈ P, IsOrthogonalProj Q) (y z : E) :
    4 * RCLike.re ⟪y - seqProjApply P y, z⟫_𝕜 ≤
      (‖y‖ ^ 2 - ‖seqProjApply P y‖ ^ 2) + 4 * (P.map fun Q ↦ ‖(1 - Q) z‖ ^ 2).sum := by
  induction P generalizing y with
  | nil => simp
  | cons Q P ih =>
    have hQ : IsOrthogonalProj Q := hP Q List.mem_cons_self
    have hQc : IsOrthogonalProj (1 - Q) := hQ.one_sub
    have hP' : ∀ R ∈ P, IsOrthogonalProj R := fun R hR ↦ hP R (List.mem_cons_of_mem Q hR)
    have hsplit : y - seqProjApply (Q :: P) y = (1 - Q) y + (Q y - seqProjApply P (Q y)) := by
      rw [seqProjApply_cons, one_sub_clm_apply, sub_add_sub_cancel]
    have hinner : ⟪(1 - Q) y, z⟫_𝕜 = ⟪(1 - Q) y, (1 - Q) z⟫_𝕜 := by
      rw [← hQc.1, hQc.apply_apply]
    have hcs := re_inner_le_norm (𝕜 := 𝕜) ((1 - Q) y) ((1 - Q) z)
    have hamgm : 4 * (‖(1 - Q) y‖ * ‖(1 - Q) z‖) ≤ ‖(1 - Q) y‖ ^ 2 + 4 * ‖(1 - Q) z‖ ^ 2 := by
      linarith [sq_nonneg (‖(1 - Q) y‖ - 2 * ‖(1 - Q) z‖)]
    rw [hsplit, inner_add_left, map_add, hinner]
    simp only [seqProjApply_cons, List.map_cons, List.sum_cons]
    linarith [hQ.norm_sq_add_norm_one_sub_sq y, ih hP' (Q y)]

/-- **Gao's Quantum Union Bound** (list form): for any finite sequence `P` of orthogonal
projections and any vector `x : E`,
`‖x‖ ^ 2 - ‖seqProjApply P x‖ ^ 2 ≤ 4 * ∑_{Q ∈ P} ‖(1 - Q) x‖ ^ 2`. -/
theorem norm_sq_sub_norm_seqProjApply_sq_le {P : List (E →L[𝕜] E)}
    (hP : ∀ Q ∈ P, IsOrthogonalProj Q) (x : E) :
    ‖x‖ ^ 2 - ‖seqProjApply P x‖ ^ 2 ≤ 4 * (P.map fun Q ↦ ‖(1 - Q) x‖ ^ 2).sum := by
  have hnorm := norm_add_sq (𝕜 := 𝕜) (seqProjApply P x - x) x
  rw [sub_add_cancel] at hnorm
  have hre : RCLike.re ⟪seqProjApply P x - x, x⟫_𝕜 = -RCLike.re ⟪x - seqProjApply P x, x⟫_𝕜 := by
    rw [← neg_sub x (seqProjApply P x), inner_neg_left, map_neg]
  linarith [four_mul_re_inner_sub_seqProjApply_le hP x x, sq_nonneg ‖seqProjApply P x - x‖]

private theorem list_sum_ofFn_real {m : ℕ} (f : Fin m → ℝ) :
    (List.ofFn f).sum = ∑ k : Fin m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- **Gao's Quantum Union Bound** (`Fin m`-indexed form): for orthogonal projections
`P : Fin m → E →L[𝕜] E` and any `x : E`,
`‖x‖ ^ 2 - ‖seqProjApply (List.ofFn P) x‖ ^ 2 ≤ 4 * ∑ k : Fin m, ‖(1 - P k) x‖ ^ 2`. -/
theorem norm_sq_sub_norm_seqProjOfFn_sq_le {m : ℕ} {P : Fin m → E →L[𝕜] E}
    (hP : ∀ k, IsOrthogonalProj (P k)) (x : E) :
    ‖x‖ ^ 2 - ‖seqProjApply (List.ofFn P) x‖ ^ 2 ≤ 4 * ∑ k : Fin m, ‖(1 - P k) x‖ ^ 2 := by
  have hlist : ∀ Q ∈ List.ofFn P, IsOrthogonalProj Q := by
    intro Q hQ; rcases List.mem_ofFn.mp hQ with ⟨k, rfl⟩; exact hP k
  have hbound := norm_sq_sub_norm_seqProjApply_sq_le hlist x
  rw [List.map_ofFn] at hbound
  change ‖x‖ ^ 2 - ‖seqProjApply (List.ofFn P) x‖ ^ 2 ≤
    4 * (List.ofFn fun k ↦ ‖(1 - P k) x‖ ^ 2).sum at hbound
  rwa [list_sum_ofFn_real] at hbound

/-- **Gao's Quantum Union Bound for Unit Vectors**: if `‖x‖ = 1` and each `P k` is an orthogonal
projection, then `1 - ‖seqProjApply (List.ofFn P) x‖ ^ 2 ≤ 4 * ∑ k : Fin m, ‖(1 - P k) x‖ ^ 2`. -/
theorem one_sub_norm_seqProjOfFn_sq_le {m : ℕ} {P : Fin m → E →L[𝕜] E}
    (hP : ∀ k, IsOrthogonalProj (P k)) {x : E} (hx : ‖x‖ = 1) :
    1 - ‖seqProjApply (List.ofFn P) x‖ ^ 2 ≤ 4 * ∑ k : Fin m, ‖(1 - P k) x‖ ^ 2 := by
  simpa [hx] using norm_sq_sub_norm_seqProjOfFn_sq_le hP x

private theorem map_norm_one_sub_apply_sq_sum_le {P : List (E →L[𝕜] E)} {Q : E →L[𝕜] E}
    (hQ : IsOrthogonalProj Q) (hQP : ∀ R ∈ P, Q.comp R = R.comp Q) (x : E) :
    (P.map fun R ↦ ‖(1 - R) (Q x)‖ ^ 2).sum ≤ (P.map fun R ↦ ‖(1 - R) x‖ ^ 2).sum := by
  induction P with
  | nil => simp
  | cons R P ih =>
    have hQR : Q (R x) = R (Q x) := DFunLike.congr_fun (hQP R List.mem_cons_self) x
    have hcomm_sub : (1 - R) (Q x) = Q ((1 - R) x) := by
      rw [one_sub_clm_apply, one_sub_clm_apply, map_sub, hQR]
    have hle : ‖(1 - R) (Q x)‖ ≤ ‖(1 - R) x‖ := hcomm_sub ▸ hQ.norm_apply_le ((1 - R) x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    simp only [List.map_cons, List.sum_cons]
    linarith [ih fun S hS ↦ hQP S (List.mem_cons_of_mem R hS)]

/-- **Classical Factor-`1` Union Bound for Pairwise Commuting Orthogonal Projections**: when the
projections in `P` pairwise commute, the factor `4` sharpens to `1`:
`‖x‖ ^ 2 - ‖seqProjApply P x‖ ^ 2 ≤ ∑_{Q ∈ P} ‖(1 - Q) x‖ ^ 2`. -/
theorem norm_sq_sub_norm_seqProjApply_sq_le_of_commute {P : List (E →L[𝕜] E)}
    (hP : ∀ Q ∈ P, IsOrthogonalProj Q) (hcomm : P.Pairwise fun A B ↦ A.comp B = B.comp A)
    (x : E) : ‖x‖ ^ 2 - ‖seqProjApply P x‖ ^ 2 ≤ (P.map fun Q ↦ ‖(1 - Q) x‖ ^ 2).sum := by
  induction P generalizing x with
  | nil => simp
  | cons Q P ih =>
    rcases List.pairwise_cons.mp hcomm with ⟨hQP, hcomm'⟩
    have hQ : IsOrthogonalProj Q := hP Q List.mem_cons_self
    have hP' : ∀ R ∈ P, IsOrthogonalProj R := fun R hR ↦ hP R (List.mem_cons_of_mem Q hR)
    simp only [seqProjApply_cons, List.map_cons, List.sum_cons]
    linarith [hQ.norm_sq_add_norm_one_sub_sq x, ih hP' hcomm' (Q x),
      map_norm_one_sub_apply_sq_sum_le hQ hQP x]

end HilbertSpace

end InnerProductSpace

namespace Matrix

/-! ### Section 2: Matrix Orthogonal Projections and Quantum Union Bound for States -/

section OrthogonalProjectionNoDec

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- A square matrix `P : Matrix n n 𝕜` is an *orthogonal projection* if it is Hermitian (`Pᴴ = P`)
and idempotent (`P * P = P`). -/
def IsOrthogonalProjection (P : Matrix n n 𝕜) : Prop := P.IsHermitian ∧ P * P = P

/-- Definitional expansion of `Matrix.IsOrthogonalProjection`. -/
theorem isOrthogonalProjection_def (P : Matrix n n 𝕜) :
    P.IsOrthogonalProjection = (P.IsHermitian ∧ P * P = P) := by rfl

/-- Characterization of `Matrix.IsOrthogonalProjection` by Hermiticity and idempotence. -/
@[simp, grind =]
theorem isOrthogonalProjection_iff {P : Matrix n n 𝕜} :
    P.IsOrthogonalProjection ↔ P.IsHermitian ∧ P * P = P := by rfl

/-- The zero matrix is an orthogonal projection. -/
theorem isOrthogonalProjection_zero : (0 : Matrix n n 𝕜).IsOrthogonalProjection :=
  ⟨isHermitian_zero, mul_zero 0⟩

/-- Every matrix orthogonal projection is positive semidefinite (`P = Pᴴ * P ≥ 0`). -/
theorem IsOrthogonalProjection.posSemidef {P : Matrix n n 𝕜} (hP : P.IsOrthogonalProjection) :
    P.PosSemidef := by
  have hfac : Pᴴ * P = P := by rw [hP.1.eq, hP.2]
  exact hfac ▸ posSemidef_conjTranspose_mul_self P

end OrthogonalProjectionNoDec

section MatrixUnionBound

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The identity matrix is an orthogonal projection. -/
theorem isOrthogonalProjection_one : (1 : Matrix n n 𝕜).IsOrthogonalProjection :=
  ⟨isHermitian_one, mul_one 1⟩

/-- If `P` is an orthogonal projection matrix, then `1 - P` is also an orthogonal projection. -/
theorem IsOrthogonalProjection.one_sub {P : Matrix n n 𝕜} (hP : P.IsOrthogonalProjection) :
    (1 - P).IsOrthogonalProjection := by
  refine ⟨isHermitian_one.sub hP.1, ?_⟩
  rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hP.2, sub_self, sub_zero]

/-- Every orthogonal projection matrix is a POVM effect (`0 ≤ P ≤ 1`). -/
theorem IsOrthogonalProjection.isEffect {P : Matrix n n 𝕜} (hP : P.IsOrthogonalProjection) :
    P.IsEffect :=
  isEffect_iff.mpr ⟨hP.posSemidef, hP.one_sub.posSemidef⟩

/-- Sequential matrix product `P_{m-1} * ⋯ * P₀` accumulated from left to right along a list `P`
of matrices, corresponding to applying `P₀` first, then `P₁`, ..., then `P_{m-1}`. -/
def seqProjListProd (P : List (Matrix n n 𝕜)) : Matrix n n 𝕜 :=
  P.foldl (fun A Q ↦ Q * A) 1

/-- Sequential matrix product `P (m - 1) * ⋯ * P 0` of a family `P : Fin m → Matrix n n 𝕜` of
measurement operators. -/
def seqProjProd {m : ℕ} (P : Fin m → Matrix n n 𝕜) : Matrix n n 𝕜 :=
  seqProjListProd (List.ofFn P)

/-- Definitional expansion of `Matrix.seqProjListProd`. -/
theorem seqProjListProd_def (P : List (Matrix n n 𝕜)) :
    seqProjListProd P = P.foldl (fun A Q ↦ Q * A) 1 := by rfl

/-- The sequential product of the empty list of matrices is `1`. -/
@[simp, grind =]
theorem seqProjListProd_nil : seqProjListProd ([] : List (Matrix n n 𝕜)) = 1 := by rfl

private theorem foldl_mul_eq_seqProjListProd_mul (P : List (Matrix n n 𝕜)) (B : Matrix n n 𝕜) :
    P.foldl (fun A Q ↦ Q * A) B = seqProjListProd P * B := by
  induction P generalizing B with
  | nil => simp [seqProjListProd_def]
  | cons R P ih =>
    simp only [seqProjListProd_def, List.foldl_cons, mul_one] at ih ⊢
    rw [ih (R * B), ih R, Matrix.mul_assoc]

/-- Prepending `Q` to `P` right-multiplies `seqProjListProd P` by `Q` (`Q` acts first). -/
@[simp, grind =]
theorem seqProjListProd_cons (Q : Matrix n n 𝕜) (P : List (Matrix n n 𝕜)) :
    seqProjListProd (Q :: P) = seqProjListProd P * Q := by
  simp only [seqProjListProd_def, List.foldl_cons, mul_one]
  exact foldl_mul_eq_seqProjListProd_mul P Q

/-- Sequential product across `P₁ ++ P₂` multiplies `seqProjListProd P₂ * seqProjListProd P₁`. -/
theorem seqProjListProd_append (P₁ P₂ : List (Matrix n n 𝕜)) :
    seqProjListProd (P₁ ++ P₂) = seqProjListProd P₂ * seqProjListProd P₁ := by
  rw [seqProjListProd_def, List.foldl_append, ← seqProjListProd_def]
  exact foldl_mul_eq_seqProjListProd_mul P₂ (seqProjListProd P₁)

/-- Definitional expansion of `Matrix.seqProjProd`. -/
theorem seqProjProd_def {m : ℕ} (P : Fin m → Matrix n n 𝕜) :
    seqProjProd P = seqProjListProd (List.ofFn P) := by rfl

/-- The sequential product of an empty `Fin 0` family of matrices is `1`. -/
@[simp, grind =]
theorem seqProjProd_zero (P : Fin 0 → Matrix n n 𝕜) : seqProjProd P = 1 := by
  simp [seqProjProd_def]

private theorem isOrthogonalProj_toEuclideanCLM {Q : Matrix n n 𝕜}
    (hQ : Q.IsOrthogonalProjection) :
    InnerProductSpace.IsOrthogonalProj (toEuclideanCLM (n := n) (𝕜 := 𝕜) Q) := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have hadj : (toEuclideanCLM (n := n) (𝕜 := 𝕜) Q).adjoint =
        toEuclideanCLM (n := n) (𝕜 := 𝕜) Q := by
      rw [Matrix.adjoint_toEuclideanCLM, hQ.1.eq]
    calc
      ⟪toEuclideanCLM (n := n) (𝕜 := 𝕜) Q x, y⟫_𝕜 =
          ⟪(toEuclideanCLM (n := n) (𝕜 := 𝕜) Q).adjoint x, y⟫_𝕜 := by rw [hadj]
      _ = ⟪x, toEuclideanCLM (n := n) (𝕜 := 𝕜) Q y⟫_𝕜 :=
          ContinuousLinearMap.adjoint_inner_left _ y x
  · change toEuclideanCLM (n := n) (𝕜 := 𝕜) Q * toEuclideanCLM (n := n) (𝕜 := 𝕜) Q =
        toEuclideanCLM (n := n) (𝕜 := 𝕜) Q
    rw [← map_mul, hQ.2]

private theorem toEuclideanCLM_mul_apply (A B : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    toEuclideanCLM (n := n) (𝕜 := 𝕜) (A * B) x =
      toEuclideanCLM (n := n) (𝕜 := 𝕜) A (toEuclideanCLM (n := n) (𝕜 := 𝕜) B x) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private theorem toEuclideanCLM_seqProjListProd_apply (P : List (Matrix n n 𝕜))
    (x : EuclideanSpace 𝕜 n) :
    toEuclideanCLM (n := n) (𝕜 := 𝕜) (seqProjListProd P) x =
      InnerProductSpace.seqProjApply (P.map (toEuclideanCLM (n := n) (𝕜 := 𝕜))) x := by
  induction P generalizing x with
  | nil =>
    rw [seqProjListProd_nil, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      List.map_nil, InnerProductSpace.seqProjApply_nil]
  | cons Q P ih =>
    rw [seqProjListProd_cons, toEuclideanCLM_mul_apply, ih, List.map_cons,
      InnerProductSpace.seqProjApply_cons]

private theorem re_mul_star_self (z : 𝕜) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private theorem re_trace_mul_conjTranspose_eq_sum_norm_sq (A : Matrix n n 𝕜) :
    RCLike.re (A * Aᴴ).trace =
      ∑ j : n, ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hcol : ∀ j : n,
      ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A (EuclideanSpace.single j 1)‖ ^ 2 =
        ∑ i : n, ‖A i j‖ ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [EuclideanSpace.single, PiLp.single_apply]
  simp_rw [hcol]
  rw [Finset.sum_comm]
  change RCLike.re (∑ i : n, (A * Aᴴ) i i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, re_mul_star_self]

private theorem list_sum_map_finset_sum {α ι : Type*} [Fintype ι] (L : List α)
    (f : α → ι → ℝ) :
    (L.map fun a ↦ ∑ j : ι, f a j).sum = ∑ j : ι, (L.map fun a ↦ f a j).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem list_sum_ofFn_real {m : ℕ} (f : Fin m → ℝ) :
    (List.ofFn f).sum = ∑ k : Fin m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem posSemidef_re_trace_sub_seqProjListProd_le_of_vec_le {ρ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) {P : List (Matrix n n 𝕜)} (hP : ∀ Q ∈ P, Q.IsOrthogonalProjection)
    (c : ℝ)
    (hvec_bound : ∀ v : EuclideanSpace 𝕜 n,
      ‖v‖ ^ 2 -
          ‖InnerProductSpace.seqProjApply (P.map (toEuclideanCLM (n := n) (𝕜 := 𝕜))) v‖ ^ 2 ≤
        c * (P.map fun Q ↦ ‖(1 - toEuclideanCLM (n := n) (𝕜 := 𝕜) Q) v‖ ^ 2).sum) :
    RCLike.re ρ.trace - RCLike.re (seqProjListProd P * ρ * (seqProjListProd P)ᴴ).trace ≤
      c * (P.map fun Q ↦ RCLike.re ((1 - Q) * ρ).trace).sum := by
  let Φ := toEuclideanCLM (n := n) (𝕜 := 𝕜)
  let S : Matrix n n 𝕜 := CFC.sqrt ρ
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hfac : S * Sᴴ = ρ := by rw [hS.eq, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  let v : n → EuclideanSpace 𝕜 n := fun j ↦ Φ S (EuclideanSpace.single j 1)
  have htr_rho : RCLike.re ρ.trace = ∑ j : n, ‖v j‖ ^ 2 := by
    rw [← hfac, re_trace_mul_conjTranspose_eq_sum_norm_sq]
  have htr_seq : RCLike.re (seqProjListProd P * ρ * (seqProjListProd P)ᴴ).trace =
      ∑ j : n, ‖InnerProductSpace.seqProjApply (P.map Φ) (v j)‖ ^ 2 := by
    have hm : seqProjListProd P * ρ * (seqProjListProd P)ᴴ =
        (seqProjListProd P * S) * (seqProjListProd P * S)ᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc S Sᴴ, hfac]
    rw [hm, re_trace_mul_conjTranspose_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanCLM_mul_apply, toEuclideanCLM_seqProjListProd_apply]
  have htr_err : ∀ Q ∈ P, RCLike.re ((1 - Q) * ρ).trace =
      ∑ j : n, ‖(1 - Φ Q) (v j)‖ ^ 2 := fun Q hQmem ↦ by
    have hQc : (1 - Q).IsOrthogonalProjection := (hP Q hQmem).one_sub
    have hq : (((1 - Q) * S) * ((1 - Q) * S)ᴴ).trace = ((1 - Q) * ρ).trace := by
      calc
        (((1 - Q) * S) * ((1 - Q) * S)ᴴ).trace = (((1 - Q) * ρ) * (1 - Q)ᴴ).trace := by
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc S Sᴴ, hfac]
        _ = ((1 - Q)ᴴ * ((1 - Q) * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((1 - Q) * ρ).trace := by rw [hQc.1.eq, ← Matrix.mul_assoc, hQc.2]
    rw [← hq, re_trace_mul_conjTranspose_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanCLM_mul_apply, map_sub, map_one]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (j : n) _ ↦ hvec_bound (v j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← list_sum_map_finset_sum] at hsum
  rw [htr_rho, htr_seq, List.map_congr_left htr_err]
  exact hsum

/-- **Gao's Quantum Union Bound for Positive Semidefinite Matrices** (list form): for any
`ρ : Matrix n n 𝕜` with `ρ.PosSemidef` and any list `P` of orthogonal projection matrices,
`Re Tr(ρ) - Re Tr(M ρ Mᴴ) ≤ 4 * ∑_{Q ∈ P} Re Tr((1 - Q) ρ)` where `M = seqProjListProd P`. -/
theorem PosSemidef.re_trace_sub_seqProjListProd_le {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    {P : List (Matrix n n 𝕜)} (hP : ∀ Q ∈ P, Q.IsOrthogonalProjection) :
    RCLike.re ρ.trace - RCLike.re (seqProjListProd P * ρ * (seqProjListProd P)ᴴ).trace ≤
      4 * (P.map fun Q ↦ RCLike.re ((1 - Q) * ρ).trace).sum := by
  have hPL : ∀ T ∈ P.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)),
      InnerProductSpace.IsOrthogonalProj T := fun T hT ↦ by
    rcases List.mem_map.mp hT with ⟨Q, hQmem, rfl⟩
    exact isOrthogonalProj_toEuclideanCLM (hP Q hQmem)
  refine posSemidef_re_trace_sub_seqProjListProd_le_of_vec_le hρ hP 4 fun v ↦ ?_
  simpa [List.map_map, Function.comp_def] using
    InnerProductSpace.norm_sq_sub_norm_seqProjApply_sq_le hPL v

/-- **Gao's Quantum Union Bound for Positive Semidefinite Matrices** (`Fin m` form): for `ρ ≥ 0`
and orthogonal projections `P : Fin m → Matrix n n 𝕜`,
`Re Tr(ρ) - Re Tr(seqProjProd P * ρ * (seqProjProd P)ᴴ) ≤ 4 * ∑ k, Re Tr((1 - P k) * ρ)`. -/
theorem PosSemidef.re_trace_sub_seqProjProd_le {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) {m : ℕ}
    {P : Fin m → Matrix n n 𝕜} (hP : ∀ k, (P k).IsOrthogonalProjection) :
    RCLike.re ρ.trace - RCLike.re (seqProjProd P * ρ * (seqProjProd P)ᴴ).trace ≤
      4 * ∑ k : Fin m, RCLike.re ((1 - P k) * ρ).trace := by
  have hlist : ∀ Q ∈ List.ofFn P, Q.IsOrthogonalProjection := fun Q hQ ↦ by
    rcases List.mem_ofFn.mp hQ with ⟨k, rfl⟩; exact hP k
  have hbound := hρ.re_trace_sub_seqProjListProd_le hlist
  rw [← seqProjProd_def, List.map_ofFn] at hbound
  change RCLike.re ρ.trace - RCLike.re (seqProjProd P * ρ * (seqProjProd P)ᴴ).trace ≤
    4 * (List.ofFn fun k ↦ RCLike.re ((1 - P k) * ρ).trace).sum at hbound
  rwa [list_sum_ofFn_real] at hbound

/-- **Gao's Quantum Union Bound for Density Matrices** (list form): for a quantum state `ρ`
(`ρ.IsDensityMatrix`) and a list `P` of orthogonal projection matrices,
`1 - Re Tr(seqProjListProd P * ρ * (seqProjListProd P)ᴴ) ≤ 4 * ∑_{Q ∈ P} Re Tr((1 - Q) * ρ)`. -/
theorem IsDensityMatrix.one_sub_re_trace_seqProjListProd_le {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) {P : List (Matrix n n 𝕜)}
    (hP : ∀ Q ∈ P, Q.IsOrthogonalProjection) :
    1 - RCLike.re (seqProjListProd P * ρ * (seqProjListProd P)ᴴ).trace ≤
      4 * (P.map fun Q ↦ RCLike.re ((1 - Q) * ρ).trace).sum := by
  simpa [hρ.re_trace] using hρ.posSemidef.re_trace_sub_seqProjListProd_le hP

/-- **Gao's Quantum Union Bound for Density Matrices** (`Fin m` form): for a quantum state `ρ`
(`ρ.IsDensityMatrix`) and orthogonal projections `P : Fin m → Matrix n n 𝕜`,
`1 - Re Tr(seqProjProd P * ρ * (seqProjProd P)ᴴ) ≤ 4 * ∑ k : Fin m, Re Tr((1 - P k) * ρ)`. -/
theorem IsDensityMatrix.one_sub_re_trace_seqProjProd_le {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) {m : ℕ} {P : Fin m → Matrix n n 𝕜}
    (hP : ∀ k, (P k).IsOrthogonalProjection) :
    1 - RCLike.re (seqProjProd P * ρ * (seqProjProd P)ᴴ).trace ≤
      4 * ∑ k : Fin m, RCLike.re ((1 - P k) * ρ).trace := by
  simpa [hρ.re_trace] using hρ.posSemidef.re_trace_sub_seqProjProd_le hP

/-- **Classical Factor-`1` Matrix Union Bound for Pairwise Commuting Projections**: when the
orthogonal projection matrices in `P` pairwise commute, the factor `4` sharpens to `1`. -/
theorem PosSemidef.re_trace_sub_seqProjListProd_le_of_commute {ρ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) {P : List (Matrix n n 𝕜)} (hP : ∀ Q ∈ P, Q.IsOrthogonalProjection)
    (hcomm : P.Pairwise fun A B ↦ A * B = B * A) :
    RCLike.re ρ.trace - RCLike.re (seqProjListProd P * ρ * (seqProjListProd P)ᴴ).trace ≤
      (P.map fun Q ↦ RCLike.re ((1 - Q) * ρ).trace).sum := by
  have hPL : ∀ T ∈ P.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)),
      InnerProductSpace.IsOrthogonalProj T := fun T hT ↦ by
    rcases List.mem_map.mp hT with ⟨Q, hQmem, rfl⟩
    exact isOrthogonalProj_toEuclideanCLM (hP Q hQmem)
  have hcommL : (P.map (toEuclideanCLM (n := n) (𝕜 := 𝕜))).Pairwise
      fun A B ↦ A.comp B = B.comp A := by
    rw [List.pairwise_map]
    refine hcomm.imp fun {A B} hAB ↦ ?_
    change toEuclideanCLM (n := n) (𝕜 := 𝕜) A * toEuclideanCLM (n := n) (𝕜 := 𝕜) B =
      toEuclideanCLM (n := n) (𝕜 := 𝕜) B * toEuclideanCLM (n := n) (𝕜 := 𝕜) A
    rw [← map_mul, ← map_mul, hAB]
  simpa only [one_mul] using
    posSemidef_re_trace_sub_seqProjListProd_le_of_vec_le hρ hP 1 fun v ↦ by
      simpa [List.map_map, Function.comp_def] using
        InnerProductSpace.norm_sq_sub_norm_seqProjApply_sq_le_of_commute hPL hcommL v

end MatrixUnionBound

section NoncommutingSharpnessWitness

/-- **Failure of the Classical Factor-`1` Union Bound for Non-Commuting Projections**: on
`Matrix (Fin 2) (Fin 2) ℂ`, the pure state `ρ = |0⟩⟨0|` and the two non-commuting rank-one
orthogonal projections `P 0 = |ψ⟩⟨ψ|` (with `|ψ⟩ = (4/5, 3/5)`) and `P 1 = |0⟩⟨0|` satisfy
`∑ k : Fin 2, Re Tr((1 - P k) ρ) = 9 / 25 < 369 / 625 = 1 - Re Tr(M ρ Mᴴ)` for
`M = seqProjProd P`, demonstrating that a multiplicative constant strictly greater than `1` is
necessary when the measurements do not commute. -/
theorem exists_noncommuting_fin_two_strict_gt_classical_union_bound :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧
      (∀ k : Fin 2, (P k).IsOrthogonalProjection) ∧
      P 0 * P 1 ≠ P 1 * P 0 ∧
      ∑ k : Fin 2, RCLike.re ((1 - P k) * ρ).trace <
        1 - RCLike.re (seqProjProd P * ρ * (seqProjProd P)ᴴ).trace := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := !![16 / 25, 12 / 25; 12 / 25, 9 / 25]
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![P₀, ρ]
  have hρ_proj : ρ.IsOrthogonalProjection := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [ρ, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₀_proj : P₀.IsOrthogonalProjection := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [P₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hρ_dens : ρ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hρ_proj.posSemidef, ?_⟩
    simp [ρ, Matrix.trace_fin_two]
  have hP_proj : ∀ k : Fin 2, (P k).IsOrthogonalProjection := fun k ↦ by
    fin_cases k
    · exact hP₀_proj
    · exact hρ_proj
  have hnoncomm : P 0 * P 1 ≠ P 1 * P 0 := fun h ↦ by
    have h10 := congr_fun (congr_fun h 1) 0
    simp [P, P₀, ρ, Matrix.mul_apply, Fin.sum_univ_two] at h10
  refine ⟨ρ, P, hρ_dens, hP_proj, hnoncomm, ?_⟩
  have hofFn : List.ofFn P = [P₀, ρ] := by simp [List.ofFn_succ, P]
  have hM : seqProjProd P = ρ * P₀ := by
    rw [seqProjProd_def, hofFn, seqProjListProd_cons, seqProjListProd_cons,
      seqProjListProd_nil, one_mul]
  rw [hM, Fin.sum_univ_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, P, P₀, ρ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end NoncommutingSharpnessWitness

end Matrix
