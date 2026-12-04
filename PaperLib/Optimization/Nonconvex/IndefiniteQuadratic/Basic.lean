/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Optimization.Control.BoxQuadraticProgram
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Quadratic Programs, Generalized Fermat Optimality, and Spectral DC Splittings

Foundational definitions and spectral estimates for quadratic programs under convex constraints in
finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`, built directly on canonical shared
carriers:
- `Optimization.quadProgObjective` (and `Optimization.quadProgObjective_sub_eq`) from
  `PaperLib.Optimization.Control.BoxQuadraticProgram`,
- `Matrix.IsHermitian.minEigenvalue` and `Matrix.IsHermitian.maxEigenvalue` (with Rayleigh bounds)
  from `PaperLib.Analysis.Matrix.HermitianInverse`,
- `Matrix.symPart` and `Matrix.isHermitian_symPart` from `PaperLib.Analysis.Toeplitz.PosSemidef`,
- `GameTheory.IsVariationalInequalitySol` from
  `PaperLib.Optimization.GameTheory.VariationalInequality`.

## Main definitions

- `PaperLib.Optimization.isKKTPoint` (with `PaperLib.Optimization.isKKTPoint_iff`,
  `PaperLib.Optimization.isKKTPoint.mem`, `PaperLib.Optimization.isKKTPoint.inner_nonneg`) and
  `PaperLib.Optimization.kktPointSet` (with `PaperLib.Optimization.mem_kktPointSet_iff`):
  Karush–Kuhn–Tucker stationarity predicate and KKT point set for `Optimization.quadProgObjective`.

## Main results

- `PaperLib.Optimization.isKKTPoint_iff_isVariationalInequalitySol`: equivalence between KKT
  points and solutions of `GameTheory.IsVariationalInequalitySol`.
- `PaperLib.Optimization.isKKTPoint_of_isLocalMinOn`,
  `PaperLib.Optimization.isKKTPoint_of_isMinOn`: generalized Fermat optimality for local and global
  minimizers of `Optimization.quadProgObjective` over convex sets.
- `PaperLib.Optimization.posDef_smul_sub_of_maxEigenvalue_lt`,
  `PaperLib.Optimization.posDef_add_smul_of_neg_minEigenvalue_lt`: positive definiteness of
  shifted DC splitting matrices `ρ • 1 - Q` and `Q + ρ • 1`.
- `PaperLib.Optimization.inner_toEuclideanLin_symPart`,
  `PaperLib.Optimization.symPart_eq_self_of_isHermitian`,
  `PaperLib.Optimization.symPart_add_smul_inner_ge`: quadratic-form invariance, Hermitian
  idempotence, and spectral coercivity lower bound for `Matrix.symPart`.

## References

- Hoai An Le Thi and Tao Pham Dinh, *Solving a Class of Linearly Constrained Indefinite Quadratic
  Problems by D.C. Algorithms*, Journal of Global Optimization, 1997,
  DOI `10.1023/a:1008288411710`.
- Tao Pham Dinh and Hoai An Le Thi, *Convex analysis approach to d.c. programming: Theory,
  Algorithm and Applications*, Acta Mathematica Vietnamica, 1997.
- Hoai An Le Thi and Tao Pham Dinh, *The DC (Difference of Convex Functions) Programming and DCA
  Revisited with DC Models of Real World Nonconvex Optimization Problems*, Annals of Operations
  Research, 2005, DOI `10.1007/s10479-004-5022-1`.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
-/

public section

open Filter Matrix Optimization Set Topology
open scoped InnerProductSpace Matrix

namespace PaperLib.Optimization

section PrivateLinearHelpers

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanLin M x, y⟫_ℝ = dotProduct y.ofLp (M *ᵥ x.ofLp) := by
  rw [PiLp.inner_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

end PrivateLinearHelpers

/-! ### 1. KKT Points, Variational Inequalities, and Generalized Fermat Optimality -/

section QuadProgAndKKT

/-- A vector `xBar : EuclideanSpace ℝ ι` is a Karush–Kuhn–Tucker (KKT) point of minimizing
`Optimization.quadProgObjective Q q` over `C` if `xBar ∈ C` and
`0 ≤ ⟪Matrix.toEuclideanLin Q xBar + q, y - xBar⟫_ℝ` for all `y ∈ C`. -/
@[expose] def isKKTPoint {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι))
    (xBar : EuclideanSpace ℝ ι) : Prop :=
  xBar ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪Matrix.toEuclideanLin Q xBar + q, y - xBar⟫_ℝ

@[grind =]
lemma isKKTPoint_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι))
    (xBar : EuclideanSpace ℝ ι) :
    isKKTPoint Q q C xBar ↔
      xBar ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪Matrix.toEuclideanLin Q xBar + q, y - xBar⟫_ℝ :=
  Iff.rfl

lemma isKKTPoint.mem {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    {q : EuclideanSpace ℝ ι} {C : Set (EuclideanSpace ℝ ι)}
    {xBar : EuclideanSpace ℝ ι} (h : isKKTPoint Q q C xBar) : xBar ∈ C :=
  h.1

lemma isKKTPoint.inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    {q : EuclideanSpace ℝ ι} {C : Set (EuclideanSpace ℝ ι)}
    {xBar : EuclideanSpace ℝ ι} (h : isKKTPoint Q q C xBar)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    0 ≤ ⟪Matrix.toEuclideanLin Q xBar + q, y - xBar⟫_ℝ :=
  h.2 y hy

/-- The set `C_*` of all Karush–Kuhn–Tucker points of the quadratic program `(Q, q, C)`. -/
@[expose] def kktPointSet {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ ι) :=
  {x | isKKTPoint Q q C x}

@[simp, grind =]
lemma mem_kktPointSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    x ∈ kktPointSet Q q C ↔ isKKTPoint Q q C x :=
  Iff.rfl

/-- KKT points of `(Q, q, C)` coincide with solutions of the affine variational inequality
defined by `(Matrix.toEuclideanLin Q · + q)` on `C`. -/
theorem isKKTPoint_iff_isVariationalInequalitySol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι))
    (xBar : EuclideanSpace ℝ ι) :
    isKKTPoint Q q C xBar ↔
      GameTheory.IsVariationalInequalitySol C (fun x ↦ Matrix.toEuclideanLin Q x + q) xBar :=
  Iff.rfl

/-- **Generalized Fermat's rule for quadratic programs**: if `Q` is symmetric, `C` is convex, and
`xBar ∈ C` is a local minimizer of `Optimization.quadProgObjective Q q` on `C`, then `xBar` is a
KKT point. -/
theorem isKKTPoint_of_isLocalMinOn {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsHermitian) {q : EuclideanSpace ℝ ι} {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) {xBar : EuclideanSpace ℝ ι} (hxBar : xBar ∈ C)
    (hmin : IsLocalMinOn (quadProgObjective Q q) C xBar) :
    isKKTPoint Q q C xBar := by
  refine ⟨hxBar, fun y hy ↦ ?_⟩
  set L : ℝ := ⟪Matrix.toEuclideanLin Q xBar + q, y - xBar⟫_ℝ
  set M : ℝ := ⟪y - xBar, Matrix.toEuclideanLin Q (y - xBar)⟫_ℝ
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, xBar + t • (y - xBar) ∈ C := by
    intro t ht
    have hconv := hC hxBar hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert hconv using 1
    module
  have htend : Tendsto (fun t : ℝ ↦ xBar + t • (y - xBar)) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
    have hc : Continuous fun t : ℝ ↦ xBar + t • (y - xBar) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwithin :
      Tendsto (fun t : ℝ ↦ xBar + t • (y - xBar)) (𝓝[>] (0 : ℝ)) (𝓝[C] xBar) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact hmem t ⟨ht.1.le, ht.2.le⟩
  have hloc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      quadProgObjective Q q xBar ≤ quadProgObjective Q q (xBar + t • (y - xBar)) :=
    hwithin.eventually hmin
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ L + (1 / 2 : ℝ) * t * M := by
    filter_upwards [hloc, self_mem_nhdsWithin] with t ht htpos
    have ht0 : 0 < t := htpos
    have hdiff := quadProgObjective_sub_eq hQsymm q xBar (xBar + t • (y - xBar))
    have hsub : (xBar + t • (y - xBar)) - xBar = t • (y - xBar) := by abel
    have hquad_eq :
        quadProgObjective Q q (xBar + t • (y - xBar)) - quadProgObjective Q q xBar =
          t * (L + (1 / 2 : ℝ) * t * M) := by
      rw [hdiff, hsub]
      dsimp [L, M]
      simp only [inner_smul_right, map_smul, inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    have hpos : 0 ≤ t * (L + (1 / 2 : ℝ) * t * M) := by linarith [sub_nonneg.mpr ht]
    exact nonneg_of_mul_nonneg_right hpos ht0
  have hlim : Tendsto (fun t : ℝ ↦ L + (1 / 2 : ℝ) * t * M) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hc : Continuous fun t : ℝ ↦ L + (1 / 2 : ℝ) * t * M := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim hineq

/-- **Generalized Fermat's rule for global minimizers**: if `Q` is symmetric, `C` is convex, and
`xBar ∈ C` minimizes `Optimization.quadProgObjective Q q` over `C`, then `xBar` is a KKT point. -/
theorem isKKTPoint_of_isMinOn {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsHermitian) {q : EuclideanSpace ℝ ι} {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) {xBar : EuclideanSpace ℝ ι} (hxBar : xBar ∈ C)
    (hmin : IsMinOn (quadProgObjective Q q) C xBar) :
    isKKTPoint Q q C xBar :=
  isKKTPoint_of_isLocalMinOn hQ hC hxBar hmin.isLocalMinOn

end QuadProgAndKKT

/-! ### 2. Positive-Definite DC Matrix Splittings and Symmetric-Part Coercivity -/

section SpectralDCSplitting

/-- The shifted matrix `ρ • 1 - Q` is symmetric positive definite whenever
`hQ.maxEigenvalue < ρ`. -/
theorem posDef_smul_sub_of_maxEigenvalue_lt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) {ρ : ℝ} (hρ : hQ.maxEigenvalue < ρ) :
    (ρ • (1 : Matrix ι ι ℝ) - Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all ρ)).sub hQ) fun z hz ↦ ?_
  have hz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz
  have hray := hQ.dotProduct_le_maxEigenvalue_mul z
  have hdot :
      star z ⬝ᵥ (ρ • (1 : Matrix ι ι ℝ) - Q) *ᵥ z = ρ * (z ⬝ᵥ z) - z ⬝ᵥ Q *ᵥ z := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hdot]
  have hlt : hQ.maxEigenvalue * (z ⬝ᵥ z) < ρ * (z ⬝ᵥ z) := mul_lt_mul_of_pos_right hρ hz_pos
  linarith

/-- The shifted matrix `Q + ρ • 1` is symmetric positive definite whenever
`-hQ.minEigenvalue < ρ`. -/
theorem posDef_add_smul_of_neg_minEigenvalue_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) {ρ : ℝ}
    (hρ : -hQ.minEigenvalue < ρ) :
    (Q + ρ • (1 : Matrix ι ι ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hQ.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ρ))) fun z hz ↦ ?_
  have hz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz
  have hray := hQ.minEigenvalue_mul_dotProduct_le z
  have hdot :
      star z ⬝ᵥ (Q + ρ • (1 : Matrix ι ι ℝ)) *ᵥ z = z ⬝ᵥ Q *ᵥ z + ρ * (z ⬝ᵥ z) := by
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hdot]
  have hpos_eig : 0 < hQ.minEigenvalue + ρ := by linarith
  have hmul : 0 < (hQ.minEigenvalue + ρ) * (z ⬝ᵥ z) := mul_pos hpos_eig hz_pos
  linarith

/-- The quadratic form `⟪Matrix.toEuclideanLin Q x, x⟫_ℝ` depends only on `Matrix.symPart Q`. -/
lemma inner_toEuclideanLin_symPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x, x⟫_ℝ = ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  have hqt : dotProduct x.ofLp (Qᵀ *ᵥ x.ofLp) = dotProduct x.ofLp (Q *ᵥ x.ofLp) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp only [Matrix.symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, hqt]
  ring

/-- The symmetric part `Matrix.symPart Q` of a real Hermitian matrix equals `Q`. -/
lemma symPart_eq_self_of_isHermitian {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) :
    Matrix.symPart Q = Q := by
  have hQt : Qᵀ = Q := Matrix.isHermitian_iff_isSymm.mp hQ
  ext i j
  simp only [Matrix.symPart_def, Matrix.smul_apply, Matrix.add_apply, hQt, smul_eq_mul]
  ring

/-- Coercivity lower bound on `⟪Matrix.toEuclideanLin (Matrix.symPart Q) x + ρ • x, x⟫_ℝ` in terms
of `(Matrix.isHermitian_symPart Q).minEigenvalue`. -/
theorem symPart_add_smul_inner_ge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ ι) :
    (ρ + (Matrix.isHermitian_symPart Q).minEigenvalue) * ‖x‖ ^ 2 ≤
      ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x + ρ • x, x⟫_ℝ := by
  have hray := (Matrix.isHermitian_symPart Q).minEigenvalue_mul_norm_sq_le_re_inner x
  rw [RCLike.re_to_real, real_inner_comm] at hray
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
  linarith

end SpectralDCSplitting

end PaperLib.Optimization
