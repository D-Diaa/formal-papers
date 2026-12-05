module

public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.LogTorusDeriv
public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.JacobiDifferential
public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.StrataHasseForm
public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.TaylorJetDet
public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.JetWitnesses
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankLocus

/-!
# Hasse--Witt Jet Transversality and Strata Taylor Determinants on Unitary Deformation Spaces

Unified synthesis of formal Serre--Tate differential calculus, Frobenius-semilinear Verschiebung
matrix covariance, Katz's corank-$1$ Hasse--Witt differential, and Goldring--Koskivirta's partial-
rank strata Hasse invariants and order-$c$ Taylor jet determinants across PEL and unitary
Barsotti--Tate deformation spaces (J.-P. Serre and J. Tate 1968, *Ann. of Math.* (2) 88,
pp. 492--517, N. M. Katz 1973, Springer Lecture Notes in Mathematics 350, pp. 69--190, W. Goldring
and J.-S. Koskivirta 2019, *Invent. Math.* 217, pp. 887--984):

1. **Universal Hasse--Witt specialization, formal Verschiebung jet covariance, and iterated
   Hasse--Witt differentials** (`evalFormalMatrixAlgHom`,
   `universalHasseDet_irreducible_and_formal_jet`,
   `originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero`,
   `isUnit_originEval_serreTateDeriv_verschiebungConj_det_iff`,
   `serreTateDeriv_iterHasseMatrix_succ_det`,
   `originEval_serreTateDeriv_iterHasseMatrix_succ_eq_zero`): algebra specialization from the
   irreducible universal polynomial `universalHasseDet` to formal Serre--Tate determinants, Katz's
   weight-$(p - 1)$ transformation law for first-order Hasse--Witt jets along the non-ordinary
   locus, and characteristic-$p$ derivative Collapse $D_i(\det M^{[m + 1]}) = (\det M^{[m]})^p
   D_i(\det M)$ of iterated Hasse--Witt products.
2. **Unified corank-$1$ unitary Hasse--Witt jet transversality**
   (`unitaryCorankOne_jet_ne_zero_iff`, `unitaryCorankOne_verschiebungConj_jet`,
   `unitaryCorankOne_augIdeal_and_adjugate_of_transverse`,
   `unitaryCorankOne_kodairaSpencer_verschiebung_factorization`,
   `unitaryCorankOne_anchored_isUnit_jet_iff_transverse`): equivalence of `unitarySerreTateDeriv`
   nonvanishing, `adjugateTracePairing` nonvanishing, linear Taylor nonvanishing, separation from
   `serreTateAugIdeal ^ 2`, rank-$1$ Kodaira--Spencer bilinear factorization with weight-$(p - 1)$
   Verschiebung gauge covariance, and corank-$1$ Schur--Hasse jet invertibility.
3. **Goldring--Koskivirta rank-$m$, corank-$c$ strata Hasse invariants and order-$c$ Taylor jets**
   (`coeff_det_fromBlocks_eq_zero_of_anchored_of_degree_lt`,
   `originEval_serreTateDeriv_det_fromBlocks_eq_zero_of_two_le_corank`,
   `coeff_single_card_det_fromBlocks_of_anchored`,
   `originEval_serreTateMultiDeriv_single_card_det_fromBlocks_of_anchored`,
   `originEval_serreTateMultiDeriv_sliceMultiIndex_det_fromBlocks_of_anchored`,
   `originEval_serreTateMultiDeriv_det_fromBlocks_of_col_sliced_strata`,
   `originEval_serreTateMultiDeriv_strataHasseSeries_leviFrobGauge`,
   `isUnit_mixedJet_strataHasseSeries_leviFrobGauge_iff`,
   `originEval_serreTateMultiDeriv_strataHasseSeries_upperParabolic`): global-to-strata transfer of
   order-$\ge c$ vanishing, pure-ray degree-$c$ Taylor determinants, factorial-free squarefree
   mixed multi-derivatives, and Frobenius-Levi / upper-parabolic gauge covariance of order-$c$
   mixed jets.
4. **Master unitary signature $(r, s)$ and $(1, 1)$, $(2, 1)$, $(2, 2)$ headline syntheses**
   (`unitaryStrataHasse_orderC_transversality`, `unitarySignature11_headline_synthesis`,
   `unitarySignature21_headline_synthesis`, `unitarySignature22_headline_synthesis`): unified
   characteristic-$p$ theorems on `UnitarySerreTateIdx r s` and unconditional prime-field
   specializations.

## Main declarations

* `evalFormalMatrixAlgHom`, `universalHasseDet_irreducible_and_formal_jet`,
  `originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero`,
  `serreTateDeriv_iterHasseMatrix_succ_det`
* `unitaryCorankOne_kodairaSpencer_verschiebung_factorization`,
  `unitaryCorankOne_anchored_isUnit_jet_iff_transverse`
* `coeff_det_fromBlocks_eq_zero_of_anchored_of_degree_lt`,
  `coeff_single_card_det_fromBlocks_of_anchored`,
  `originEval_serreTateMultiDeriv_sliceMultiIndex_det_fromBlocks_of_anchored`,
  `originEval_serreTateMultiDeriv_strataHasseSeries_leviFrobGauge`,
  `originEval_serreTateMultiDeriv_strataHasseSeries_upperParabolic`
* `unitaryStrataHasse_orderC_transversality`, `unitarySignature11_headline_synthesis`,
  `unitarySignature21_headline_synthesis`, `unitarySignature22_headline_synthesis`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Finset Finsupp Matrix MvPowerSeries
open NumberTheory.UnitaryShimura.VerschiebungRankLocus

/-! ### Part 1: Universal Hasse--Witt Specialization, Verschiebung Jets & Iterated Products -/

local instance instCharPMvPowerSeriesHJT {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : MvPowerSeries σ R) = MvPowerSeries.C (n : R) := by
    rw [MvPowerSeries.c_eq_algebraMap, map_natCast]
  rw [hcast, ← map_zero MvPowerSeries.C, MvPowerSeries.C_inj]
  exact CharP.cast_eq_zero_iff R p n

section UniversalSpecializationAndVerschiebungJet

/-- Canonical $R$-algebra homomorphism specializing universal $n \times n$ polynomial entries in
`MvPolynomial (Fin n × Fin n) R` to the entries of a formal Serre--Tate matrix family
$M \in M_n(R[\![ X_\sigma ]\!])$. -/
noncomputable def evalFormalMatrixAlgHom {n : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ R)) :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPowerSeries σ R :=
  evalMatrixAlgHom M

theorem evalFormalMatrixAlgHom_def {n : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ R)) :
    evalFormalMatrixAlgHom M = evalMatrixAlgHom M := rfl

@[scoped simp] theorem evalFormalMatrixAlgHom_X {n : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ R)) (i j : Fin n) :
    evalFormalMatrixAlgHom M (MvPolynomial.X (i, j)) = M i j := by
  rw [evalFormalMatrixAlgHom_def, evalMatrixAlgHom_X]

/-- Specializing `universalHasseDet n R` along `evalFormalMatrixAlgHom M` yields the formal
Hasse--Witt determinant series `M.det`. -/
@[scoped simp] theorem evalFormalMatrixAlgHom_universalHasseDet {n : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ R)) :
    evalFormalMatrixAlgHom M (universalHasseDet n R) = M.det := by
  rw [evalFormalMatrixAlgHom_def, evalMatrixAlgHom_universalHasseDet]

/-- Composing `evalFormalMatrixAlgHom M` with `originEval` sends `universalHasseDet n R` to the
special-fiber Hasse--Witt determinant `(originEvalMatrix M).det`. -/
theorem originEval_evalFormalMatrixAlgHom_universalHasseDet {n : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ R)) :
    originEval (evalFormalMatrixAlgHom M (universalHasseDet n R)) =
      (originEvalMatrix M).det := by
  rw [evalFormalMatrixAlgHom_universalHasseDet, det_originEvalMatrix]

/-- **Universal Polynomial-to-Formal Serre--Tate Bridge**: over any field $k$ and $n \ge 1$, the
universal Hasse--Witt polynomial `universalHasseDet n k` is irreducible and squarefree, and for any
formal Serre--Tate deformation $M \in M_n(k[\![ X_\sigma ]\!])$ its specialized
first-order jet along $i \in \sigma$ equals $\mathrm{tr}(\mathrm{adj}(\mathrm{ev}_0 M)\,
\mathrm{ev}_0(D_i M))$. -/
theorem universalHasseDet_irreducible_and_formal_jet {n : ℕ} (hn : 1 ≤ n) {σ k : Type*}
    [Field k] (i : σ) (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ k)) :
    Irreducible (universalHasseDet n k) ∧
      Squarefree (universalHasseDet n k) ∧
      originEval (serreTateDeriv i (evalFormalMatrixAlgHom M (universalHasseDet n k))) =
        ((originEvalMatrix M).adjugate * serreTateMatrixJet i M).trace := by
  refine ⟨irreducible_universalHasseDet hn k, squarefree_universalHasseDet n k, ?_⟩
  rw [evalFormalMatrixAlgHom_universalHasseDet, originEval_serreTateDeriv_det]

/-- Global Serre--Tate Leibniz expansion of `(verschiebungConj p g M).det` in characteristic $p$. -/
theorem serreTateDeriv_verschiebungConj_det {σ R ι : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] [Fintype ι] [DecidableEq ι] (i : σ)
    (g : Matrix.GeneralLinearGroup ι (MvPowerSeries σ R))
    (M : Matrix ι ι (MvPowerSeries σ R)) :
    serreTateDeriv i (verschiebungConj p g M).det =
      serreTateDeriv i (g.val.det ^ (p - 1)) * M.det +
        g.val.det ^ (p - 1) * serreTateDeriv i M.det := by
  rw [verschiebungConj_det, serreTateDeriv_mul]

/-- **Katz's Weight-$(p - 1)$ Formal Verschiebung Differential Law**: along the non-ordinary locus
`(originEvalMatrix M).det = 0` in characteristic $p$, every formal Hodge basis change
$g \in \mathrm{GL}_\iota(R[\![ X_\sigma ]\!])$ scales the first-order Serre--Tate jet
of `M.det` purely by `(originEvalMatrix g.val).det ^ (p - 1)`, with zero logarithmic gauge
derivative correction. -/
theorem originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero {σ R ι : Type*}
    [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype ι] [DecidableEq ι] (i : σ)
    (g : Matrix.GeneralLinearGroup ι (MvPowerSeries σ R))
    {M : Matrix ι ι (MvPowerSeries σ R)} (hdet : (originEvalMatrix M).det = 0) :
    originEval (serreTateDeriv i (verschiebungConj p g M).det) =
      (originEvalMatrix g.val).det ^ (p - 1) * originEval (serreTateDeriv i M.det) := by
  have hM0 : originEval M.det = 0 := by
    rw [← det_originEvalMatrix, hdet]
  rw [serreTateDeriv_verschiebungConj_det, map_add, map_mul, map_mul, hM0, mul_zero, zero_add,
    map_pow, det_originEvalMatrix]

/-- Gauge invariance of vanishing of the first-order Serre--Tate Hasse--Witt jet under
`verschiebungConj p g` whenever `(originEvalMatrix M).det = 0`. -/
theorem originEval_serreTateDeriv_verschiebungConj_det_eq_zero_iff {σ R ι : Type*}
    [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype ι] [DecidableEq ι] (i : σ)
    (g : Matrix.GeneralLinearGroup ι (MvPowerSeries σ R))
    {M : Matrix ι ι (MvPowerSeries σ R)} (hdet : (originEvalMatrix M).det = 0) :
    originEval (serreTateDeriv i (verschiebungConj p g M).det) = 0 ↔
      originEval (serreTateDeriv i M.det) = 0 := by
  have hgu : IsUnit ((originEvalMatrix g.val).det ^ (p - 1)) := by
    apply IsUnit.pow (p - 1)
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  rw [originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero p i g hdet]
  exact hgu.mul_right_eq_zero

/-- Gauge invariance of unit invertibility of the first-order Serre--Tate Hasse--Witt jet under
`verschiebungConj p g` whenever `(originEvalMatrix M).det = 0`. -/
theorem isUnit_originEval_serreTateDeriv_verschiebungConj_det_iff {σ R ι : Type*}
    [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype ι] [DecidableEq ι] (i : σ)
    (g : Matrix.GeneralLinearGroup ι (MvPowerSeries σ R))
    {M : Matrix ι ι (MvPowerSeries σ R)} (hdet : (originEvalMatrix M).det = 0) :
    IsUnit (originEval (serreTateDeriv i (verschiebungConj p g M).det)) ↔
      IsUnit (originEval (serreTateDeriv i M.det)) := by
  have hgu : IsUnit ((originEvalMatrix g.val).det ^ (p - 1)) := by
    apply IsUnit.pow (p - 1)
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  rw [originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero p i g hdet, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hgu, h⟩⟩

/-- At a superspecial / completely vanishing origin (`originEvalMatrix M = 0`), the matrix-level
Serre--Tate tangent jet transforms under `verschiebungConj p g` without connection remainder:
$\mathrm{ev}_0(D_i(g \cdot_V M)) = (\mathrm{ev}_0 g)^{(p)} \cdot \mathrm{ev}_0(D_i M) \cdot
(\mathrm{ev}_0 g)^{-1}$. -/
theorem serreTateMatrixJet_verschiebungConj_of_originEvalMatrix_eq_zero {σ R ι : Type*}
    [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype ι] [DecidableEq ι] (i : σ)
    (g : Matrix.GeneralLinearGroup ι (MvPowerSeries σ R))
    {M : Matrix ι ι (MvPowerSeries σ R)} (hM₀ : originEvalMatrix M = 0) :
    serreTateMatrixJet i (verschiebungConj p g M) =
      frobMatrix p (originEvalMatrix g.val) * serreTateMatrixJet i M *
        originEvalMatrix g.inv := by
  rw [serreTateMatrixJet_def, verschiebungConj_def, serreTateMatrixDeriv_mul,
    serreTateMatrixDeriv_mul, serreTateMatrixDeriv_frobMatrix_eq_zero p i g.val,
    Matrix.zero_mul, zero_add, originEvalMatrix_add, originEvalMatrix_mul,
    originEvalMatrix_mul, originEvalMatrix_mul, originEvalMatrix_mul, hM₀,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, originEvalMatrix_frobMatrix,
    serreTateMatrixJet_def]

/-- **Characteristic-$p$ Iterated Hasse--Witt Differential Collapse**: because $D_i$ annihilates
$p$-th powers in characteristic $p$, the Serre--Tate derivative of the $(m + 1)$-st iterated
Hasse--Witt determinant collapses to $(\det M^{[m]})^p \cdot D_i(\det M)$. -/
theorem serreTateDeriv_iterHasseMatrix_succ_det {σ R ι : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] [Fintype ι] [DecidableEq ι] (m : ℕ) (i : σ)
    (M : Matrix ι ι (MvPowerSeries σ R)) :
    serreTateDeriv i (iterHasseMatrix p (m + 1) M).det =
      (iterHasseMatrix p m M).det ^ p * serreTateDeriv i M.det := by
  rw [iterHasseMatrix_succ, Matrix.det_mul, frobMatrix_det, mul_comm,
    serreTateDeriv_pow_charP_mul p i (iterHasseMatrix p m M).det M.det]

/-- Along the non-ordinary locus `(originEvalMatrix M).det = 0`, all higher iterated Hasse--Witt
determinants $\det(M^{[m + 1]})$ ($m \ge 1$) have identically zero first-order Serre--Tate jet at
the special fiber. -/
theorem originEval_serreTateDeriv_iterHasseMatrix_succ_eq_zero {σ R ι : Type*} [CommRing R]
    (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (i : σ)
    {M : Matrix ι ι (MvPowerSeries σ R)} (hdet : (originEvalMatrix M).det = 0) :
    originEval (serreTateDeriv i (iterHasseMatrix p (m + 1) M).det) = 0 := by
  have hpos : 0 < hasseGeomExp p m := hasseGeomExp_pos (Fact.out : p.Prime).one_le hm
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hM0 : originEval M.det = 0 := by
    rw [← det_originEvalMatrix, hdet]
  rw [serreTateDeriv_iterHasseMatrix_succ_det, map_mul, map_pow,
    det_iterHasseMatrix_hasseGeomExp, map_pow, hM0, zero_pow hpos.ne',
    zero_pow hp_pos.ne', zero_mul]

end UniversalSpecializationAndVerschiebungJet

/-! ### Part 2: Corank-1 Matrix Jet Transversality on Fin r × Fin s Coordinates -/

section UnitaryCorankOneTransversality

/-- Differential characterizations on `UnitarySerreTateIdx r s`-indexed formal power-series
matrices: nonvanishing of `originEval (unitarySerreTateDeriv r s a b M.det)` is equivalent both to
nonvanishing of `adjugateTracePairing (originEvalMatrix M) (serreTateMatrixJet (a, b) M)` and to
nonvanishing of the linear Taylor coefficient `MvPowerSeries.coeff (Finsupp.single (a, b) 1) M.det`.
-/
theorem unitaryCorankOne_jet_ne_zero_iff {r s : ℕ} {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (a : Fin r) (b : Fin s)
    (M : Matrix ι ι (MvPowerSeries (UnitarySerreTateIdx r s) R)) :
    (originEval (unitarySerreTateDeriv r s a b M.det) ≠ 0 ↔
        adjugateTracePairing (originEvalMatrix M) (serreTateMatrixJet (a, b) M) ≠ 0) ∧
      (originEval (unitarySerreTateDeriv r s a b M.det) ≠ 0 ↔
        MvPowerSeries.coeff (Finsupp.single (a, b) 1) M.det ≠ 0) := by
  rw [unitarySerreTateDeriv_def]
  exact ⟨originEval_serreTateDeriv_det_ne_zero_iff (a, b) M,
    by rw [originEval_serreTateDeriv]⟩

/-- Unitary weight-$(p - 1)$ covariance and nonvanishing invariance of `unitarySerreTateDeriv`
under formal Verschiebung gauge transformations along `(originEvalMatrix M).det = 0`. -/
theorem unitaryCorankOne_verschiebungConj_jet {r s : ℕ} {R ι : Type*} [CommRing R]
    (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (a : Fin r) (b : Fin s)
    (g : Matrix.GeneralLinearGroup ι (MvPowerSeries (UnitarySerreTateIdx r s) R))
    {M : Matrix ι ι (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    (hdet : (originEvalMatrix M).det = 0) :
    originEval (unitarySerreTateDeriv r s a b (verschiebungConj p g M).det) =
        (originEvalMatrix g.val).det ^ (p - 1) *
          originEval (unitarySerreTateDeriv r s a b M.det) ∧
      (originEval (unitarySerreTateDeriv r s a b (verschiebungConj p g M).det) ≠ 0 ↔
        originEval (unitarySerreTateDeriv r s a b M.det) ≠ 0) := by
  rw [unitarySerreTateDeriv_def]
  refine ⟨originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero p (a, b) g hdet,
    not_congr (originEval_serreTateDeriv_verschiebungConj_det_eq_zero_iff p (a, b) g hdet)⟩

/-- **Unitary Corank-$1$ Regularity Consequences**: if `(originEvalMatrix M).det = 0` and some
directional unitary Serre--Tate derivative of `M.det` is nonzero at the origin, then the special
fiber has nonzero adjugate (`(originEvalMatrix M).adjugate ≠ 0`), `M.det` lies in
`serreTateAugIdeal \ serreTateAugIdeal ^ 2`, and $X_{(a, b)}^2 \nmid \det M$. -/
theorem unitaryCorankOne_augIdeal_and_adjugate_of_transverse {r s : ℕ} {R ι : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] {a : Fin r} {b : Fin s}
    {M : Matrix ι ι (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    (hdet : (originEvalMatrix M).det = 0)
    (hjet : originEval (unitarySerreTateDeriv r s a b M.det) ≠ 0) :
    (originEvalMatrix M).adjugate ≠ 0 ∧
      M.det ∈ serreTateAugIdeal (UnitarySerreTateIdx r s) R ∧
      M.det ∉ serreTateAugIdeal (UnitarySerreTateIdx r s) R ^ 2 ∧
      ¬ ((MvPowerSeries.X (a, b) : MvPowerSeries (UnitarySerreTateIdx r s) R) ^ 2 ∣ M.det) := by
  have hpair : adjugateTracePairing (originEvalMatrix M) (serreTateMatrixJet (a, b) M) ≠ 0 :=
    (unitaryCorankOne_jet_ne_zero_iff a b M).1.mp hjet
  have hadj : (originEvalMatrix M).adjugate ≠ 0 := by
    intro hadj0
    rw [adjugateTracePairing_apply, hadj0, Matrix.zero_mul, Matrix.trace_zero] at hpair
    exact hpair rfl
  have hmem : M.det ∈ serreTateAugIdeal (UnitarySerreTateIdx r s) R := by
    rw [mem_serreTateAugIdeal_iff, ← det_originEvalMatrix, hdet]
  have hnotSq : M.det ∉ serreTateAugIdeal (UnitarySerreTateIdx r s) R ^ 2 := by
    intro hsq
    have hcf0 := coeff_single_one_eq_zero_of_mem_augIdeal_sq hsq (a, b)
    exact (unitaryCorankOne_jet_ne_zero_iff a b M).2.mp hjet hcf0
  exact ⟨hadj, hmem, hnotSq, not_X_sq_dvd_det_of_adjugateTracePairing_ne_zero hpair⟩

/-- **Corank-$1$ Adjugate Bilinear Factorization with Weight-$(p - 1)$ Verschiebung Covariance**:
over any field $k$ of characteristic $p$, if $M_0 \in M_\iota(k)$ satisfies $\det M_0 = 0$ and
$\mathrm{adj}(M_0) \ne 0$, there exist nonzero vectors $v, w \in k^\iota$ in $\ker(M_0)$ and
$\ker(M_0^T)$ with $\mathrm{adj}(M_0) = v w^T$ such that for every power-series matrix $M$ indexed
by `UnitarySerreTateIdx r s` with $\mathrm{ev}_0(M) = M_0$, every $(a, b)$, and every
$g \in \mathrm{GL}_\iota(k[\![ X ]\!])$, $\mathrm{ev}_0(D_{a,b}(\det(g \cdot_V M))) =$
$\det(\mathrm{ev}_0 g)^{p - 1} \cdot (w \bullet (\mathrm{ev}_0(D_{a,b} M) *_{\mathrm{v}} v))$. -/
theorem unitaryCorankOne_kodairaSpencer_verschiebung_factorization {r s : ℕ} {k ι : Type*}
    [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι k} (hdet : M₀.det = 0) (hadj : M₀.adjugate ≠ 0) :
    ∃ v w : ι → k,
      v ≠ 0 ∧
      w ≠ 0 ∧
      M₀ *ᵥ v = 0 ∧
      M₀ᵀ *ᵥ w = 0 ∧
      M₀.adjugate = Matrix.vecMulVec v w ∧
      ∀ (a : Fin r) (b : Fin s)
        (g : Matrix.GeneralLinearGroup ι (MvPowerSeries (UnitarySerreTateIdx r s) k))
        (M : Matrix ι ι (MvPowerSeries (UnitarySerreTateIdx r s) k)),
        originEvalMatrix M = M₀ →
        originEval (unitarySerreTateDeriv r s a b (verschiebungConj p g M).det) =
          (originEvalMatrix g.val).det ^ (p - 1) *
            dotProduct w (serreTateMatrixJet (a, b) M *ᵥ v) := by
  obtain ⟨v, w, hv, hw, hMv, hMw, hfact, hjet⟩ :=
    exists_rank_one_adjugate_factorization_of_corank_one hdet hadj
  refine ⟨v, w, hv, hw, hMv, hMw, hfact, ?_⟩
  intro a b g M hM₀
  have hdetM : (originEvalMatrix M).det = 0 := by
    rw [hM₀, hdet]
  rw [(unitaryCorankOne_verschiebungConj_jet p a b g hdetM).1, unitarySerreTateDeriv_def,
    hjet (a, b) M hM₀]

/-- **Equivalence of Global Corank-$1$ Hasse Jet Invertibility and Strata Jet Transversality**:
on an anchored corank-$1$ block family (`[Unique k]`, `IsAnchoredStrataBlock A B C D`), unit
invertibility of `originEval (unitarySerreTateDeriv r s a b (Matrix.fromBlocks A B C D).det)` is
equivalent to `IsTransverseSerreTateJet (fun _ : k ↦ (a, b)) (fun _ : k ↦ strataHasseSeries ...)`.
-/
theorem unitaryCorankOne_anchored_isUnit_jet_iff_transverse {r s : ℕ} {R m k : Type*}
    [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Unique k]
    (a : Fin r) (b : Fin s)
    {A : Matrix m m (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    {B : Matrix m k (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    {C : Matrix k m (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    {D : Matrix k k (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    (h : IsAnchoredStrataBlock A B C D) :
    IsUnit (originEval (unitarySerreTateDeriv r s a b (Matrix.fromBlocks A B C D).det)) ↔
      IsTransverseSerreTateJet (fun _ : k ↦ (a, b))
        (fun _ : k ↦ strataHasseSeries A B C D) := by
  rw [unitarySerreTateDeriv_def,
    originEval_serreTateDeriv_det_fromBlocks_of_strata (a, b) h,
    isTransverseSerreTateJet_iff, serreTateJacobianDet_unique, IsUnit.mul_iff]
  constructor
  · intro hu
    exact ⟨fun _ ↦ h.originEval_strataHasseSeries_eq_zero, hu.2⟩
  · intro ht
    exact ⟨h.1, ht.2⟩

end UnitaryCorankOneTransversality

/-! ### Part 3: Anchored Block Schur Series & Order-c Mixed Taylor Jets -/

section GoldringKoskivirtaOrderCStrataJets

/-- On any anchored rank-$m$, corank-$|k|$ block deformation, `strataHasseSeries A B C D` vanishes
in all total degrees strictly below `Fintype.card k`. -/
theorem coeff_strataHasseSeries_eq_zero_of_anchored_of_degree_lt {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D)
    {α : σ →₀ ℕ} (hlt : α.degree < Fintype.card k) :
    MvPowerSeries.coeff α (strataHasseSeries A B C D) = 0 := by
  rw [strataHasseSeries_def]
  exact coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt h.2 hlt

/-- **Global Order-$|k|$ Determinant Vanishing along Partial-Rank Strata**: for any anchored
rank-$m$, corank-$|k|$ block deformation (`IsAnchoredStrataBlock A B C D`), every multi-index
$\alpha$ of total degree $|\alpha| < |k|$ has
`MvPowerSeries.coeff α (Matrix.fromBlocks A B C D).det = 0`. -/
theorem coeff_det_fromBlocks_eq_zero_of_anchored_of_degree_lt {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D)
    {α : σ →₀ ℕ} (hlt : α.degree < Fintype.card k) :
    MvPowerSeries.coeff α (Matrix.fromBlocks A B C D).det = 0 := by
  rw [det_fromBlocks_eq_mul_strataHasseSeries h.1 B C D]
  exact coeff_mul_eq_zero_of_right_vanish_order A.det
    (fun _ hβ ↦ coeff_strataHasseSeries_eq_zero_of_anchored_of_degree_lt h hβ) hlt

/-- Whenever the corank satisfies $2 \le |k|$, every first-order Serre--Tate derivative of
`(Matrix.fromBlocks A B C D).det` vanishes at the special fiber on an anchored stratum. -/
theorem originEval_serreTateDeriv_det_fromBlocks_eq_zero_of_two_le_corank {σ R m k : Type*}
    [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) (hk : 2 ≤ Fintype.card k) :
    originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det) = 0 := by
  rw [originEval_serreTateDeriv]
  apply coeff_det_fromBlocks_eq_zero_of_anchored_of_degree_lt h
  rw [Finsupp.degree_single]
  omega

/-- **Global Pure-Ray Degree-$|k|$ Taylor Jet Factorization**: on an anchored partial-rank stratum
(`IsAnchoredStrataBlock A B C D`), the homogeneous degree-$|k|$ ray coefficient of
`(Matrix.fromBlocks A B C D).det` along $i \in \sigma$ equals $\det(\mathrm{ev}_0 A)$ times the
determinant of the Schur tangent matrix `serreTateMatrixJet i (strataSchurMatrix A B C D)`. -/
theorem coeff_single_card_det_fromBlocks_of_anchored {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    MvPowerSeries.coeff (Finsupp.single i (Fintype.card k))
        (Matrix.fromBlocks A B C D).det =
      (originEvalMatrix A).det *
        (serreTateMatrixJet i (strataSchurMatrix A B C D)).det := by
  have hdeg : (Finsupp.single i (Fintype.card k) : σ →₀ ℕ).degree = Fintype.card k :=
    Finsupp.degree_single i (Fintype.card k)
  rw [det_fromBlocks_eq_mul_strataHasseSeries h.1 B C D,
    coeff_mul_of_right_vanish_order A.det
      (fun β hβ ↦ coeff_strataHasseSeries_eq_zero_of_anchored_of_degree_lt h
        (by rwa [hdeg] at hβ)),
    det_originEvalMatrix, strataHasseSeries_def,
    coeff_single_card_det_eq_det_serreTateMatrixJet i h.2]

/-- Iterated pure-ray order-$|k|$ Serre--Tate derivative of `(Matrix.fromBlocks A B C D).det` on an
anchored partial-rank stratum. -/
theorem originEval_serreTateMultiDeriv_single_card_det_fromBlocks_of_anchored {σ R m k : Type*}
    [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateMultiDeriv (Finsupp.single i (Fintype.card k))
        (Matrix.fromBlocks A B C D).det) =
      (Nat.factorial (Fintype.card k) : R) *
        ((originEvalMatrix A).det *
          (serreTateMatrixJet i (strataSchurMatrix A B C D)).det) := by
  rw [originEval_serreTateMultiDeriv_single_of_vanish_order i (Fintype.card k)
      (fun _ hlt ↦ coeff_det_fromBlocks_eq_zero_of_anchored_of_degree_lt h hlt),
    coeff_single_card_det_fromBlocks_of_anchored i h]

/-- **Global Squarefree Mixed Order-$|k|$ Serre--Tate Jet Factorization**: for any injective
coordinate slice $\iota : k \to \sigma$ on an anchored stratum (`IsAnchoredStrataBlock A B C D`),
the mixed multi-derivative `originEval (serreTateMultiDeriv (sliceMultiIndex ι) ...)` of the full
block determinant equals `(originEvalMatrix A).det` times the mixed multi-derivative of
`strataHasseSeries A B C D`, and both are simultaneously units in $R$. -/
theorem originEval_serreTateMultiDeriv_sliceMultiIndex_det_fromBlocks_of_anchored
    {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {ι : k → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) (Matrix.fromBlocks A B C D).det) =
        (originEvalMatrix A).det *
          originEval (serreTateMultiDeriv (sliceMultiIndex ι) (strataHasseSeries A B C D)) ∧
      (IsUnit
          (originEval (serreTateMultiDeriv (sliceMultiIndex ι)
            (Matrix.fromBlocks A B C D).det)) ↔
        IsUnit
          (originEval (serreTateMultiDeriv (sliceMultiIndex ι)
            (strataHasseSeries A B C D)))) := by
  have hdeg : (sliceMultiIndex ι).degree = Fintype.card k := degree_sliceMultiIndex ι
  have hfac :
      originEval (serreTateMultiDeriv (sliceMultiIndex ι) (Matrix.fromBlocks A B C D).det) =
        (originEvalMatrix A).det *
          originEval (serreTateMultiDeriv (sliceMultiIndex ι) (strataHasseSeries A B C D)) := by
    rw [originEval_serreTateMultiDeriv_sliceMultiIndex hι,
      det_fromBlocks_eq_mul_strataHasseSeries h.1 B C D,
      coeff_mul_of_right_vanish_order A.det
        (fun β hβ ↦ coeff_strataHasseSeries_eq_zero_of_anchored_of_degree_lt h
          (by rwa [hdeg] at hβ)),
      det_originEvalMatrix, ← originEval_serreTateMultiDeriv_sliceMultiIndex hι]
  refine ⟨hfac, ?_⟩
  rw [hfac, IsUnit.mul_iff]
  exact ⟨fun hu ↦ hu.2, fun hu ↦ ⟨h.1, hu⟩⟩

/-- When `strataSchurMatrix A B C D` is column-sliced along an injective $\iota : k \to \sigma$,
the mixed order-$|k|$ Serre--Tate jet of `(Matrix.fromBlocks A B C D).det` reduces explicitly to
`(originEvalMatrix A).det` times the sliced Schur tangent determinant. -/
theorem originEval_serreTateMultiDeriv_det_fromBlocks_of_col_sliced_strata
    {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {ι : k → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D)
    (hcol : ∀ a b r : k, r ≠ b →
      originEval (serreTateDeriv (ι r) (strataSchurMatrix A B C D a b)) = 0) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det *
        (Matrix.of fun a b ↦
          originEval (serreTateDeriv (ι b) (strataSchurMatrix A B C D a b))).det := by
  rw [(originEval_serreTateMultiDeriv_sliceMultiIndex_det_fromBlocks_of_anchored hι h).1,
    strataHasseSeries_def, originEval_serreTateMultiDeriv_det_of_col_sliced hι h.2 hcol]

/-- Dual row-sliced global Hasse jet formula: when row $a$ of `strataSchurMatrix A B C D` varies
only along $X_{\iota(a)}$ at first order, the mixed order-$|k|$ Serre--Tate jet of
`(Matrix.fromBlocks A B C D).det` equals `(originEvalMatrix A).det` times the row-sliced Schur
tangent determinant. -/
theorem originEval_serreTateMultiDeriv_det_fromBlocks_of_row_sliced_strata
    {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {ι : k → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D)
    (hrow : ∀ a b r : k, r ≠ a →
      originEval (serreTateDeriv (ι r) (strataSchurMatrix A B C D a b)) = 0) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det *
        (Matrix.of fun a b ↦
          originEval (serreTateDeriv (ι a) (strataSchurMatrix A B C D a b))).det := by
  rw [(originEval_serreTateMultiDeriv_sliceMultiIndex_det_fromBlocks_of_anchored hι h).1,
    strataHasseSeries_def, originEval_serreTateMultiDeriv_det_of_row_sliced hι h.2 hrow]

/-- When an anchored corank-$c$ block family has diagonal Schur matrix `Matrix.diagonal f` whose
Serre--Tate Jacobian along an injective $\iota : \mathrm{Fin}\,c \to \sigma$ is upper-triangular,
the mixed order-$c$ Serre--Tate jet of `(Matrix.fromBlocks A B C D).det` equals
`(originEvalMatrix A).det * serreTateJacobianDet ι f`. -/
theorem originEval_serreTateMultiDeriv_det_fromBlocks_of_diagonal_upperTriangular
    {σ R m : Type*} [CommRing R] [Fintype m] [DecidableEq m] {c : ℕ}
    {ι : Fin c → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m (Fin c) (MvPowerSeries σ R)}
    {C : Matrix (Fin c) m (MvPowerSeries σ R)} {D : Matrix (Fin c) (Fin c) (MvPowerSeries σ R)}
    {f : Fin c → MvPowerSeries σ R}
    (h : IsAnchoredStrataBlock A B C D)
    (hdiag : strataSchurMatrix A B C D = Matrix.diagonal f)
    (hf₀ : ∀ a : Fin c, originEval (f a) = 0)
    (htri : ∀ a b : Fin c, b < a → serreTateJacobianMatrix ι f a b = 0) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι) (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det * serreTateJacobianDet ι f := by
  rw [(originEval_serreTateMultiDeriv_sliceMultiIndex_det_fromBlocks_of_anchored hι h).1,
    strataHasseSeries_def, hdiag,
    originEval_serreTateMultiDeriv_det_diagonal_upperTriangular hι hf₀ htri]

/-- **Order-$|k|$ Mixed Taylor Jet Covariance under Two-Sided Frobenius-Levi Gauge**:
in characteristic $p$, for any injective slice $\iota : k \to \sigma$ and anchored block family
`IsAnchoredStrataBlock A B C D`, applying a formal Frobenius-Levi gauge $(P_1, Q_1, P_2, Q_2)$
scales the mixed order-$|k|$ Serre--Tate jet of `strataHasseSeries` by the unit scalar
$\det(\mathrm{ev}_0 P_2)^p \cdot \det(\mathrm{ev}_0 Q_2^{-1})$. -/
theorem originEval_serreTateMultiDeriv_strataHasseSeries_leviFrobGauge
    {σ R m k : Type*} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {ι : k → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateMultiDeriv (sliceMultiIndex ι)
        (strataHasseSeries
          (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
          (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv))) =
      ((originEvalMatrix P₂.val).det ^ p * (originEvalMatrix Q₂.inv).det) *
        originEval (serreTateMultiDeriv (sliceMultiIndex ι) (strataHasseSeries A B C D)) := by
  have hdeg : (sliceMultiIndex ι).degree = Fintype.card k := degree_sliceMultiIndex ι
  have hmul :
      P₂.val.det ^ p * strataHasseSeries A B C D * Q₂.inv.det =
        (P₂.val.det ^ p * Q₂.inv.det) * strataHasseSeries A B C D := by
    ring
  rw [originEval_serreTateMultiDeriv_sliceMultiIndex hι,
    strataHasseSeries_leviFrobGauge p P₁ Q₁ P₂ Q₂ h.1, hmul,
    coeff_mul_of_right_vanish_order (P₂.val.det ^ p * Q₂.inv.det)
      (fun β hβ ↦ coeff_strataHasseSeries_eq_zero_of_anchored_of_degree_lt h
        (by rwa [hdeg] at hβ)),
    map_mul, map_pow, det_originEvalMatrix, det_originEvalMatrix,
    ← originEval_serreTateMultiDeriv_sliceMultiIndex hι]

/-- Gauge invariance of unit invertibility of the mixed order-$|k|$ Serre--Tate jet of
`strataHasseSeries` under two-sided Frobenius-Levi transformations. -/
theorem isUnit_mixedJet_strataHasseSeries_leviFrobGauge_iff
    {σ R m k : Type*} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {ι : k → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    IsUnit (originEval (serreTateMultiDeriv (sliceMultiIndex ι)
        (strataHasseSeries
          (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
          (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv)))) ↔
      IsUnit (originEval (serreTateMultiDeriv (sliceMultiIndex ι)
        (strataHasseSeries A B C D))) := by
  have hP : IsUnit ((originEvalMatrix P₂.val).det ^ p) := by
    apply IsUnit.pow p
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det P₂.val).mp P₂.isUnit
  have hQ : IsUnit (originEvalMatrix Q₂.inv).det := by
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det Q₂.inv).mp (Q₂⁻¹).isUnit
  rw [originEval_serreTateMultiDeriv_strataHasseSeries_leviFrobGauge p P₁ Q₁ P₂ Q₂ hι h,
    IsUnit.mul_iff]
  exact ⟨fun hu ↦ hu.2, fun hu ↦ ⟨hP.mul hQ, hu⟩⟩

/-- **Order-$|k|$ Mixed Taylor Jet Weight-$(p - 1)$ Law under Upper-Parabolic Verschiebung Gauge**:
for any formal upper-parabolic gauge $g = \mathrm{fromBlocksUpperGL}\,P_1\,N\,P_2$ acting on an
anchored block family with `originEvalMatrix C = 0`, the mixed order-$|k|$ Serre--Tate jet of the
transformed `strataHasseSeries` scales by `(originEvalMatrix P₂.val).det ^ (p - 1)`. -/
theorem originEval_serreTateMultiDeriv_strataHasseSeries_upperParabolic
    {σ R m k : Type*} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (N : Matrix m k (MvPowerSeries σ R))
    (P₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {ι : k → σ} (hι : Function.Injective ι)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) (hC₀ : originEvalMatrix C = 0) :
    let M' := verschiebungConj p (fromBlocksUpperGL P₁ N P₂) (Matrix.fromBlocks A B C D)
    originEval (serreTateMultiDeriv (sliceMultiIndex ι)
        (strataHasseSeries M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂)) =
      (originEvalMatrix P₂.val).det ^ (p - 1) *
        originEval (serreTateMultiDeriv (sliceMultiIndex ι) (strataHasseSeries A B C D)) := by
  intro M'
  obtain ⟨_, u, hu_ev, hu_eq⟩ :=
    strataHasseSeries_verschiebungConj_upperParabolic p P₁ N P₂ h.1 B hC₀ D
  have hdeg : (sliceMultiIndex ι).degree = Fintype.card k := degree_sliceMultiIndex ι
  change originEval (serreTateMultiDeriv (sliceMultiIndex ι)
    (strataHasseSeries M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂)) = _
  rw [hu_eq, originEval_serreTateMultiDeriv_sliceMultiIndex hι,
    coeff_mul_of_right_vanish_order (u : MvPowerSeries σ R)
      (fun β hβ ↦ coeff_strataHasseSeries_eq_zero_of_anchored_of_degree_lt h
        (by rwa [hdeg] at hβ)),
    hu_ev, ← originEval_serreTateMultiDeriv_sliceMultiIndex hι]

end GoldringKoskivirtaOrderCStrataJets

/-! ### Part 4: Block Jet Transversality & Concrete (1, 1), (2, 1), (2, 2) Witnesses -/

section UnitarySignatureMasterSynthesis

local instance instFactPrimeThreeHJT : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveHJT : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSevenHJT : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Order-$|k|$ Anchored Block Jet Transversality Theorem**: for any anchored block power-series
matrix $M = \mathrm{fromBlocks}\,A\,B\,C\,D$ over a nontrivial characteristic-$p$ ring $R$, indexed
by `UnitarySerreTateIdx r s`, whose diagonal Schur entries $(S_{a, a})_{a \in k}$ satisfy
`IsTransverseSerreTateJet` along $\iota : k \to \mathrm{UnitarySerreTateIdx}\,r\,s$:
1. $\iota$ is injective and the sliced cotangent map on $(S_{a, a})_{a \in k}$ is bijective with
   augmentation-square separation,
2. `M.det` vanishes in all multi-index degrees $< |k|$, and
3. unit invertibility of the mixed order-$|k|$ strata jet is invariant under all two-sided
   Frobenius-Levi gauges $(P_1, Q_1, P_2, Q_2)$. -/
theorem unitaryStrataHasse_orderC_transversality {r s : ℕ} {R m k : Type*}
    [CommRing R] [Nontrivial R] (p : ℕ) [CharP R p] [Fact p.Prime]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {ι : k → UnitarySerreTateIdx r s}
    {A : Matrix m m (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    {B : Matrix m k (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    {C : Matrix k m (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    {D : Matrix k k (MvPowerSeries (UnitarySerreTateIdx r s) R)}
    (hanch : IsAnchoredStrataBlock A B C D)
    (htr : IsTransverseSerreTateJet ι (fun a : k ↦ strataSchurMatrix A B C D a a)) :
    Function.Injective ι ∧
      Function.Bijective
        (serreTateCotangentMap ι (fun a : k ↦ strataSchurMatrix A B C D a a)) ∧
      (∀ c : k → R,
        ∑ a : k, c a • strataSchurMatrix A B C D a a ∈
          serreTateAugIdeal (UnitarySerreTateIdx r s) R ^ 2 ↔ c = 0) ∧
      (∀ α : UnitarySerreTateIdx r s →₀ ℕ, α.degree < Fintype.card k →
        MvPowerSeries.coeff α (Matrix.fromBlocks A B C D).det = 0) ∧
      (∀ P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries (UnitarySerreTateIdx r s) R),
        ∀ P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries (UnitarySerreTateIdx r s) R),
          IsUnit (originEval (serreTateMultiDeriv (sliceMultiIndex ι)
            (strataHasseSeries
              (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
              (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv)))) ↔
            IsUnit (originEval (serreTateMultiDeriv (sliceMultiIndex ι)
              (strataHasseSeries A B C D)))) := by
  have hι : Function.Injective ι := injective_slice_of_isUnit_serreTateJacobianDet htr.2
  have hbij :
      Function.Bijective
        (serreTateCotangentMap ι (fun a : k ↦ strataSchurMatrix A B C D a a)) :=
    ⟨serreTateCotangentMap_injective_of_isUnit htr.2,
      serreTateCotangentMap_surjective_of_isUnit htr.2⟩
  exact ⟨hι, hbij, sum_smul_mem_serreTateAugIdeal_sq_iff_eq_zero htr,
    fun _ hlt ↦ coeff_det_fromBlocks_eq_zero_of_anchored_of_degree_lt hanch hlt,
    fun P₁ Q₁ P₂ Q₂ ↦ isUnit_mixedJet_strataHasseSeries_leviFrobGauge_iff p P₁ Q₁ P₂ Q₂ hι hanch⟩

/-- Concrete `(1, 1)`-indexed power-series matrix witness over $\mathbb{Z}/p\mathbb{Z}$: the
explicit block matrix `sig11TorusBlockMatrix p` is an anchored block (`IsAnchoredStrataBlock`), has
`(0, 0)`-derivative of its determinant equal to `1` at the origin, has determinant outside the
square of the augmentation ideal, has vanishing first-order jet for all higher iterates
`iterHasseMatrix p (m + 1)` ($m \ge 1$), and preserves unit invertibility of its `(0, 0)`-jet under
all `verschiebungConj p g` transformations. -/
theorem unitarySignature11_headline_synthesis (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p) ∧
      originEval (unitarySerreTateDeriv 1 1 0 0 (sig11TorusBlockMatrix p).det) = 1 ∧
      (sig11TorusBlockMatrix p).det ∉
        serreTateAugIdeal (UnitarySerreTateIdx 1 1) (ZMod p) ^ 2 ∧
      (∀ {m : ℕ}, 1 ≤ m →
        originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
          (iterHasseMatrix p (m + 1) (sig11TorusBlockMatrix p)).det) = 0) ∧
      (∀ g : Matrix.GeneralLinearGroup (Unit ⊕ Unit)
          (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)),
        IsUnit (originEval (unitarySerreTateDeriv 1 1 0 0
          (verschiebungConj p g (sig11TorusBlockMatrix p)).det))) := by
  have hanch := sig11Torus_isAnchoredStrataBlock p
  have hcot := sig11Torus_cotangent_and_augIdeal p
  have hdet0 : (originEvalMatrix (sig11TorusBlockMatrix p)).det = 0 := by
    rw [det_originEvalMatrix, sig11TorusBlockMatrix_def]
    exact hanch.originEval_det_fromBlocks_eq_zero
  refine ⟨hanch, hcot.2.1, hcot.2.2.2.2, fun hm ↦ ?_, fun g ↦ ?_⟩
  · exact originEval_serreTateDeriv_iterHasseMatrix_succ_eq_zero p hm ((0 : Fin 1), (0 : Fin 1))
      hdet0
  · rw [unitarySerreTateDeriv_def,
      isUnit_originEval_serreTateDeriv_verschiebungConj_det_iff p ((0 : Fin 1), (0 : Fin 1)) g
        hdet0,
      ← unitarySerreTateDeriv_def, hcot.2.1]
    exact isUnit_one

/-- Concrete `(2, 1)`-indexed power-series matrix witnesses over $\mathbb{Z}/p\mathbb{Z}$:
`sig21CoupledBlockMatrix p` has `(0, 0)` and `(1, 0)` first-order determinant derivatives equal to
`1` at the origin, while `sig21CorankTwoBlockMatrix p` has vanishing first-order determinant
derivatives along both `(a, 0)` coordinates and mixed order-$2$ derivative along `sig21CoordSlice`
equal to `1` at the origin. -/
theorem unitarySignature21_headline_synthesis (p : ℕ) [Fact p.Prime] :
    originEval (unitarySerreTateDeriv 2 1 0 0 (sig21CoupledBlockMatrix p).det) = 1 ∧
      originEval (unitarySerreTateDeriv 2 1 1 0 (sig21CoupledBlockMatrix p).det) = 1 ∧
      (∀ a : Fin 2,
        originEval (unitarySerreTateDeriv 2 1 a 0 (sig21CorankTwoBlockMatrix p).det) = 0) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig21CoordSlice)
        (sig21CorankTwoBlockMatrix p).det) = 1 := by
  have hc2 := sig21CorankTwo_isAnchored_and_transverse p
  refine ⟨(sig21Coupled_isTransverse_firstRay p).2, (sig21Coupled_isTransverse_secondRay p).2,
    fun a ↦ ?_, hc2.2.2.2⟩
  rw [unitarySerreTateDeriv_def, sig21CorankTwoBlockMatrix_def]
  apply originEval_serreTateDeriv_det_fromBlocks_eq_zero_of_two_le_corank (a, 0) hc2.1
  rw [Fintype.card_fin]

/-- Concrete `(2, 2)`-indexed power-series matrix witness over $\mathbb{Z}/p\mathbb{Z}$: for
`sig22FullBlockMatrix p`, specializing `universalHasseDet 2 (ZMod p)` along
`sig22GenericLinearMatrix p` yields `strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
(1 + sig22GenericLinearMatrix p)`, all four first-order determinant derivatives vanish at the
origin, the mixed order-$2$ derivative along `sig22DiagSlice` equals `1` at the origin, and unit
invertibility of the mixed order-$2$ strata jet is preserved under all two-sided Frobenius-Levi
gauges. -/
theorem unitarySignature22_headline_synthesis (p : ℕ) [Fact p.Prime] :
    evalFormalMatrixAlgHom (sig22GenericLinearMatrix p) (universalHasseDet 2 (ZMod p)) =
        strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
          (1 + sig22GenericLinearMatrix p) ∧
      (∀ i j : Fin 2,
        originEval (unitarySerreTateDeriv 2 2 i j (sig22FullBlockMatrix p).det) = 0) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix p).det) = 1 ∧
      (∀ P₁ Q₁ P₂ Q₂ :
          Matrix.GeneralLinearGroup (Fin 2)
            (MvPowerSeries (UnitarySerreTateIdx 2 2) (ZMod p)),
        IsUnit (originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
          (strataHasseSeries
            (frobMatrix p P₁.val * sig22BlockAnchor p * Q₁.inv)
            (frobMatrix p P₁.val * sig22BlockAnchor p * Q₂.inv)
            (frobMatrix p P₂.val * 1 * Q₁.inv)
            (frobMatrix p P₂.val * (1 + sig22GenericLinearMatrix p) * Q₂.inv))))) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix 3).det) = 1 ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix 5).det) = 1 := by
  have hanch := (sig22FullBlock_isAnchoredStrataBlock p).1
  have htr := sig22FullBlock_diag_isTransverse p
  have hord := sig22FullBlock_orderTwo_and_mixedJet p
  have huniv := unitaryStrataHasse_orderC_transversality p hanch htr
  have heval :
      evalFormalMatrixAlgHom (sig22GenericLinearMatrix p) (universalHasseDet 2 (ZMod p)) =
        strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
          (1 + sig22GenericLinearMatrix p) := by
    rw [evalFormalMatrixAlgHom_universalHasseDet, strataHasseSeries_def,
      strataSchurMatrix_sig22FullBlock]
  refine ⟨heval, hord.2.1, hord.2.2.2, fun P₁ Q₁ P₂ Q₂ ↦ ?_,
    (sig22FullBlock_zmod3_and_zmod5_witnesses).2.2.1,
    (sig22FullBlock_zmod3_and_zmod5_witnesses).2.2.2⟩
  rw [huniv.2.2.2.2 P₁ Q₁ P₂ Q₂, hord.2.2.1]
  exact isUnit_one

end UnitarySignatureMasterSynthesis

/-! ### Part 5: Cross-Pillar Synthesis of Verschiebung Corank, Katz Weight & Igusa Legendre Jets -/

section CrossPillarIgusaAndCorankSynthesis

local instance instFactPrimeThreeIgusa : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveIgusa : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSevenIgusa : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance instCharPFq25Igusa : CharP Fq25Carrier 5 := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : Fq25Carrier) = QuadraticAlgebra.C (n : ZMod 5) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ]
      ext
      · rfl
      · exact add_zero 0
  rw [hcast, QuadraticAlgebra.C_eq_zero_iff]
  exact CharP.cast_eq_zero_iff (ZMod 5) 5 n

local instance instNontrivialFq25Igusa : Nontrivial Fq25Carrier :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩⟩

/-- Special-fiber origin evaluation commutes with univariate polynomial evaluation in
$R[\![ X_\sigma ]\!]$. -/
theorem originEval_aeval {σ R : Type*} [CommRing R] (f : MvPowerSeries σ R)
    (P : Polynomial R) :
    originEval (Polynomial.aeval f P) = Polynomial.eval (originEval f) P := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  · intro n c
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes,
      Polynomial.eval_monomial]
    rw [Algebra.algebraMap_self, RingHom.id_apply]

/-- Chain rule for `serreTateDeriv` composed with univariate polynomial evaluation
`Polynomial.aeval`: $D_i(P(f)) = P'(f) \cdot D_i(f)$. -/
theorem serreTateDeriv_aeval {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R)
    (P : Polynomial R) :
    serreTateDeriv i (Polynomial.aeval f P) =
      Polynomial.aeval f P.derivative * serreTateDeriv i f := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    rw [map_add, serreTateDeriv_add, Polynomial.derivative_add, map_add, add_mul, hp, hq]
  · intro n c
    cases n with
    | zero =>
      rw [Polynomial.monomial_zero_left, Polynomial.aeval_C, ← MvPowerSeries.c_eq_algebraMap,
        serreTateDeriv_C, Polynomial.derivative_C, map_zero, zero_mul]
    | succ m =>
      rw [Polynomial.aeval_monomial, ← MvPowerSeries.c_eq_algebraMap, serreTateDeriv_C_mul,
        serreTateDeriv_pow, Nat.add_sub_cancel, Polynomial.derivative_monomial,
        Nat.add_sub_cancel, Polynomial.aeval_monomial, ← MvPowerSeries.c_eq_algebraMap,
        map_mul, map_natCast]
      ring

/-- Formal $1 \times 1$ Serre--Tate deformation $\mathbf{A}_p^{\mathrm{form}}(\lambda) =
(H_p(\lambda + X_0))$ of the Deuring--Igusa--Katz Legendre Hasse--Witt matrix centered at
$\lambda \in R$. -/
noncomputable def legendreFormalMatrix (p : ℕ) {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (lam : R) : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin 1) R) :=
  Matrix.of fun _ _ ↦
    Polynomial.aeval (MvPowerSeries.C lam + MvPowerSeries.X (0 : Fin 1))
      ((legendreHassePoly p).map (algebraMap (ZMod p) R))

/-- Special fiber and first-order Katz--Serre--Tate jet of `legendreFormalMatrix p lam`:
$\mathrm{ev}_0(\mathbf{A}_p^{\mathrm{form}}(\lambda)) = \mathbf{A}_p(\lambda)$ and
$\mathrm{ev}_0(D_0 \det \mathbf{A}_p^{\mathrm{form}}(\lambda)) = H_p'(\lambda)$. -/
theorem legendreFormalMatrix_originEval_and_jet (p : ℕ) {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (lam : R) :
    originEvalMatrix (legendreFormalMatrix p lam) = legendreHasseMatrix p lam ∧
      originEval (serreTateDeriv (0 : Fin 1) (legendreFormalMatrix p lam).det) =
        Polynomial.aeval lam (legendreHassePoly p).derivative := by
  have hf0 :
      originEval (MvPowerSeries.C lam + MvPowerSeries.X (0 : Fin 1) :
        MvPowerSeries (Fin 1) R) = lam := by
    rw [map_add, originEval_C, originEval_X, add_zero]
  have hdf0 :
      originEval (serreTateDeriv (0 : Fin 1)
        (MvPowerSeries.C lam + MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) R)) = 1 := by
    rw [serreTateDeriv_add, serreTateDeriv_C, zero_add, serreTateDeriv_X_self,
      originEval_torusParam]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    rw [originEvalMatrix_apply, legendreFormalMatrix, Matrix.of_apply, originEval_aeval, hf0,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    rfl
  · rw [Matrix.det_fin_one, legendreFormalMatrix, Matrix.of_apply, serreTateDeriv_aeval,
      map_mul, originEval_aeval, hf0, hdf0, mul_one, Polynomial.derivative_map,
      Polynomial.eval_map, ← Polynomial.aeval_def]

/-- **Cross-Pillar Synthesis of Verschiebung Corank, Operator Bijectivity, Katz Modular Weight,
and Serre--Tate Jet Covariance**: over any perfect characteristic-$p$ field $K$:
1. vanishing special-fiber corank `verschiebungCorank (originEvalMatrix M) = 0` is equivalent both
   to bijectivity of `verschiebungAddHom p (originEvalMatrix M)` and to formal power-series unit
   invertibility `IsUnit M.det`,
2. `fun A : Matrix (Fin r) (Fin r) K ↦ A.det` is a Katz determinant-weight-$(p - 1)$ Verschiebung
   form (`IsVerschiebungWeightForm p (p - 1)`), and whenever the special fiber lies in the
   non-ordinary locus `1 ≤ verschiebungCorank (originEvalMatrix M)`, every formal gauge
   $g \in \mathrm{GL}_r(K[\![ X_\sigma ]\!])$ scales the directional Serre--Tate Hasse
   jet by `(originEvalMatrix g.val).det ^ (p - 1)`. -/
theorem verschiebungCorank_and_katzWeight_jet_synthesis (p : ℕ) [Fact p.Prime] {r : ℕ}
    {σ K : Type*} [Field K] [CharP K p] [PerfectRing K p] (i : σ)
    (M : Matrix (Fin r) (Fin r) (MvPowerSeries σ K)) :
    (verschiebungCorank (originEvalMatrix M) = 0 ↔
        Function.Bijective (verschiebungAddHom p (originEvalMatrix M))) ∧
      (verschiebungCorank (originEvalMatrix M) = 0 ↔ IsUnit M.det) ∧
      IsVerschiebungWeightForm p (p - 1) (fun A : Matrix (Fin r) (Fin r) K ↦ A.det) ∧
      (1 ≤ verschiebungCorank (originEvalMatrix M) →
        ∀ g : Matrix.GeneralLinearGroup (Fin r) (MvPowerSeries σ K),
          originEval (serreTateDeriv i (verschiebungConj p g M).det) =
            (originEvalMatrix g.val).det ^ (p - 1) *
              originEval (serreTateDeriv i M.det)) := by
  have heq := ordinary_locus_perfect_field_equivalence p (le_refl 1) 1 (originEvalMatrix M)
  refine ⟨heq.2.2.2.1.symm.trans heq.2.1, ?_, isVerschiebungWeightForm_det p, ?_⟩
  · rw [← heq.2.2.2.1, ← isUnit_iff_ne_zero, isUnit_det_iff_isUnit_det_originEvalMatrix]
  · intro hpos g
    have hdet0 : (originEvalMatrix M).det = 0 :=
      (verschiebungCorank_pos_iff_det_eq_zero (originEvalMatrix M)).mp hpos
    exact originEval_serreTateDeriv_verschiebungConj_det_of_det_eq_zero p i g hdet0

/-- **Igusa's Transverse Vanishing Theorem for Separable Legendre Hasse Invariants**:
whenever `legendreHassePoly p` is separable over $\mathbb{Z}/p\mathbb{Z}$, at every supersingular
parameter $H_p(\lambda) = 0$ in any nontrivial characteristic-$p$ commutative
$(\mathbb{Z}/p\mathbb{Z})$-algebra $R$, the special fiber vanishes and is Hasse--Witt nilpotent,
while the formal Legendre determinant $\det \mathbf{A}_p^{\mathrm{form}}(\lambda)$ has unit
first-order Serre--Tate jet $H_p'(\lambda) \in R^\times$, satisfies `IsTransverseSerreTateJet`, and
lies in $\mathfrak{m} \setminus \mathfrak{m}^2$. -/
theorem legendreSupersingular_igusa_jet_transversality (p : ℕ) [Fact p.Prime]
    (hsep : (legendreHassePoly p).Separable) {R : Type*} [CommRing R] [Nontrivial R]
    [CharP R p] [Algebra (ZMod p) R] {lam : R}
    (hss : Polynomial.aeval lam (legendreHassePoly p) = 0) :
    originEvalMatrix (legendreFormalMatrix p lam) = 0 ∧
      IsHasseNilpotent p (originEvalMatrix (legendreFormalMatrix p lam)) ∧
      IsUnit (originEval (serreTateDeriv (0 : Fin 1) (legendreFormalMatrix p lam).det)) ∧
      IsTransverseSerreTateJet (fun _ : Fin 1 ↦ (0 : Fin 1))
        (fun a : Fin 1 ↦ legendreFormalMatrix p lam a a) ∧
      (legendreFormalMatrix p lam).det ∈ serreTateAugIdeal (Fin 1) R ∧
      (legendreFormalMatrix p lam).det ∉ serreTateAugIdeal (Fin 1) R ^ 2 := by
  have hjet := legendreFormalMatrix_originEval_and_jet p lam
  have hA0 : originEvalMatrix (legendreFormalMatrix p lam) = 0 := by
    rw [hjet.1]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [legendreHasseMatrix_apply, hss, Matrix.zero_apply]
  have hnil : IsHasseNilpotent p (originEvalMatrix (legendreFormalMatrix p lam)) := by
    rw [hA0]
    exact isHasseNilpotent_zero p
  obtain ⟨u, v, huv⟩ : IsCoprime (legendreHassePoly p) (legendreHassePoly p).derivative := hsep
  have hmul1 :
      Polynomial.aeval lam v * Polynomial.aeval lam (legendreHassePoly p).derivative = 1 := by
    calc
      Polynomial.aeval lam v * Polynomial.aeval lam (legendreHassePoly p).derivative
        = Polynomial.aeval lam u * Polynomial.aeval lam (legendreHassePoly p) +
            Polynomial.aeval lam v *
              Polynomial.aeval lam (legendreHassePoly p).derivative := by
          rw [hss, mul_zero, zero_add]
      _ = Polynomial.aeval lam (u * legendreHassePoly p +
            v * (legendreHassePoly p).derivative) := by
          rw [map_add, map_mul, map_mul]
      _ = Polynomial.aeval lam (1 : Polynomial (ZMod p)) := by rw [huv]
      _ = 1 := map_one _
  have hunit :
      IsUnit (originEval (serreTateDeriv (0 : Fin 1) (legendreFormalMatrix p lam).det)) := by
    rw [hjet.2]
    exact ⟨⟨Polynomial.aeval lam (legendreHassePoly p).derivative, Polynomial.aeval lam v,
      (mul_comm _ _).trans hmul1, hmul1⟩, rfl⟩
  have hdet1 : (legendreFormalMatrix p lam).det = legendreFormalMatrix p lam 0 0 :=
    Matrix.det_fin_one _
  have htr :
      IsTransverseSerreTateJet (fun _ : Fin 1 ↦ (0 : Fin 1))
        (fun a : Fin 1 ↦ legendreFormalMatrix p lam a a) := by
    rw [isTransverseSerreTateJet_iff, serreTateJacobianDet_def, Matrix.det_fin_one,
      serreTateJacobianMatrix_apply]
    refine ⟨?_, ?_⟩
    · intro a
      fin_cases a
      have h00 := congrFun (congrFun hA0 0) 0
      rwa [originEvalMatrix_apply, Matrix.zero_apply] at h00
    · rwa [← hdet1]
  have hmem : (legendreFormalMatrix p lam).det ∈ serreTateAugIdeal (Fin 1) R := by
    rw [mem_serreTateAugIdeal_iff, ← det_originEvalMatrix, hA0, Matrix.det_zero]
  have hnotSq : (legendreFormalMatrix p lam).det ∉ serreTateAugIdeal (Fin 1) R ^ 2 := by
    intro hsq
    have hcf0 := coeff_single_one_eq_zero_of_mem_augIdeal_sq hsq (0 : Fin 1)
    rw [← originEval_serreTateDeriv] at hcf0
    rw [hcf0] at hunit
    exact not_isUnit_zero hunit
  exact ⟨hA0, hnil, hunit, htr, hmem, hnotSq⟩

/-- Concrete characteristic-$3$, $5$ (over $\mathbb{F}_{25}$), and $7$ supersingular Igusa jet
transversality witnesses uniting `LegendreWitness`, `VerschiebungRankLocus`, and
`HasseJetTransversality`. -/
theorem legendreThreeFiveSeven_formal_jet_witnesses :
    (verschiebungCorank (originEvalMatrix (legendreFormalMatrix 3 (2 : ZMod 3))) = 1 ∧
        originEval (serreTateDeriv (0 : Fin 1)
          (legendreFormalMatrix 3 (2 : ZMod 3)).det) = 1 ∧
        (legendreFormalMatrix 3 (2 : ZMod 3)).det ∉
          serreTateAugIdeal (Fin 1) (ZMod 3) ^ 2) ∧
      (IsHasseNilpotent 5 (originEvalMatrix
          (legendreFormalMatrix 5 fq25SupersingularPlus)) ∧
        IsTransverseSerreTateJet (fun _ : Fin 1 ↦ (0 : Fin 1))
          (fun a : Fin 1 ↦ legendreFormalMatrix 5 fq25SupersingularPlus a a) ∧
        (legendreFormalMatrix 5 fq25SupersingularPlus).det ∉
          serreTateAugIdeal (Fin 1) Fq25Carrier ^ 2) ∧
      (verschiebungCorank (originEvalMatrix (legendreFormalMatrix 7 (6 : ZMod 7))) = 1 ∧
        originEval (serreTateDeriv (0 : Fin 1)
          (legendreFormalMatrix 7 (6 : ZMod 7)).det) = 1 ∧
        (legendreFormalMatrix 7 (6 : ZMod 7)).det ∉
          serreTateAugIdeal (Fin 1) (ZMod 7) ^ 2) := by
  have h3_ss : Polynomial.aeval (2 : ZMod 3) (legendreHassePoly 3) = 0 := by
    simpa using legendreHassePoly_three_witnesses.1
  have h5_ss : Polynomial.aeval fq25SupersingularPlus (legendreHassePoly 5) = 0 :=
    fq25_supersingular_roots_legendreHassePoly_five.1
  have h7_ss : Polynomial.aeval (6 : ZMod 7) (legendreHassePoly 7) = 0 := by
    simpa using legendreHassePoly_seven_supersingular_witnesses.1
  have hig3 := legendreSupersingular_igusa_jet_transversality 3
    separable_legendreHassePoly_three h3_ss
  have hig5 := legendreSupersingular_igusa_jet_transversality 5
    separable_legendreHassePoly_five h5_ss
  have hig7 := legendreSupersingular_igusa_jet_transversality 7
    separable_legendreHassePoly_seven h7_ss
  have hcor3 :
      verschiebungCorank (originEvalMatrix (legendreFormalMatrix 3 (2 : ZMod 3))) = 1 := by
    have hpos :
        0 < verschiebungCorank (originEvalMatrix (legendreFormalMatrix 3 (2 : ZMod 3))) := by
      rw [verschiebungCorank_pos_iff_det_eq_zero, hig3.1, Matrix.det_zero]
    have hle := verschiebungCorank_le (originEvalMatrix (legendreFormalMatrix 3 (2 : ZMod 3)))
    omega
  have hcor7 :
      verschiebungCorank (originEvalMatrix (legendreFormalMatrix 7 (6 : ZMod 7))) = 1 := by
    have hpos :
        0 < verschiebungCorank (originEvalMatrix (legendreFormalMatrix 7 (6 : ZMod 7))) := by
      rw [verschiebungCorank_pos_iff_det_eq_zero, hig7.1, Matrix.det_zero]
    have hle := verschiebungCorank_le (originEvalMatrix (legendreFormalMatrix 7 (6 : ZMod 7)))
    omega
  have hj3 :
      originEval (serreTateDeriv (0 : Fin 1) (legendreFormalMatrix 3 (2 : ZMod 3)).det) = 1 := by
    rw [(legendreFormalMatrix_originEval_and_jet 3 (2 : ZMod 3)).2]
    simpa using legendreHassePoly_three_witnesses.2.1
  have hj7 :
      originEval (serreTateDeriv (0 : Fin 1) (legendreFormalMatrix 7 (6 : ZMod 7)).det) = 1 := by
    rw [(legendreFormalMatrix_originEval_and_jet 7 (6 : ZMod 7)).2]
    simpa using legendreHassePoly_seven_supersingular_witnesses.2.1
  exact ⟨⟨hcor3, hj3, hig3.2.2.2.2.2⟩, ⟨hig5.2.1, hig5.2.2.2.1, hig5.2.2.2.2.2⟩,
    ⟨hcor7, hj7, hig7.2.2.2.2.2⟩⟩

end CrossPillarIgusaAndCorankSynthesis

end NumberTheory.UnitaryShimura.HasseJetTransversality
