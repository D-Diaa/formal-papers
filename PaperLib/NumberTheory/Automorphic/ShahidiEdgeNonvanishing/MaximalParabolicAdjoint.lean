module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Maximal Parabolic Root-Height Grading and Shahidi Adjoint $L$-Factor Factorization

Maximal parabolic adjoint root-height grading on positive roots, exact factorization of the
unramified Gindikin–Karpelevich c-function ratio into ratios of Langlands–Shahidi adjoint
$L$-factors, reverse characteristic polynomial realization over $\mathrm{GL}_{d_j}(\mathbb{C})$,
and explicit root-coordinate realizations for $\mathrm{GL}_{n_1 + n_2}$ (Rankin–Selberg, $m = 1$),
$\mathrm{Sp}_{2n}$ Siegel parabolic via dual type $B_n$ ($m = 2$, $\mathrm{std}_n \oplus
\wedge^2 \mathrm{std}_n$), $\mathrm{SO}_{2n+1}$ Siegel-type parabolic via dual type $C_n$ ($m = 1$,
$\mathrm{Sym}^2 \mathrm{std}_n$), and exceptional group $G_2$ maximal parabolics ($4 + 1 = 5$
twisted symmetric-cube plus determinant, and $2 + 1 + 2 = 5$ three-step nilpotent), together with
concrete rational evaluations and truncation sharpness for $\mathrm{Sp}_4$, proved under standard
Lean axioms.

## References

- F. Shahidi, *On certain $L$-functions*, Amer. J. Math. Vol. 103, pp. 297–355 (1981), §§2 and 4.
- F. Shahidi, *Third symmetric power $L$-functions for $\mathrm{GL}(2)$*, Ann. of Math. (2)
  Vol. 127, pp. 547–584 (1988), §1.
- S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR 145 (1962), 252–255.
- R. P. Langlands, *Euler Products*, Yale Mathematical Monographs 1, Yale Univ. Press (1971).

## Main declarations

- `posRoots`, `leviPosRoots`, `unipotentPosRoots`, `adjointHeightRoots`, `unramifiedAdjointLFactor`
- `gindikinKarpelevichRatio`, `prod_unipotentPosRoots_eq_prod_adjointLFactor`, `adjointRootMatrix`
- `det_one_sub_smul_conj_diagonal`, `inv_det_one_sub_smul_conj_eq_adjointLFactor`, `upperPairs`
- `glBlockHeight`, `rankinSelbergLFactor`, `glBlock_gindikinKarpelevichRatio_eq`
- `BnPosRoot`, `bnSiegelHeight`, `standardLFactor`, `exteriorSquareLFactor`
- `CnPosRoot`, `cnSiegelHeight`, `symmetricSquareLFactor`, `bn_cn_duality_contrast`
- `G2PosRoot`, `twistedSymCubeLFactor`, `detTwoLFactor`, `spFour_siegelRatio_ne_heightOneRatio`
-/

@[expose] public section

namespace AutomorphicForm.LanglandsShahidi.AdjointRoots

/-! ### 1. General maximal-parabolic root-height grading on positive roots -/

section Grading

/-- Full finite set of positive roots indexed by `Φ`. -/
def posRoots (Φ : Type*) [Fintype Φ] : Finset Φ := Finset.univ

/-- Positive roots of height `0`, lying in the dual Levi Lie algebra `^L m`. -/
def leviPosRoots {Φ : Type*} [Fintype Φ] (parabolicHeight : Φ → ℕ) : Finset Φ :=
  Finset.univ.filter (fun β ↦ parabolicHeight β = 0)

/-- Positive roots of strictly positive height, spanning the dual unipotent radical `^L n`. -/
def unipotentPosRoots {Φ : Type*} [Fintype Φ] (parabolicHeight : Φ → ℕ) : Finset Φ :=
  Finset.univ.filter (fun β ↦ 0 < parabolicHeight β)

/-- Positive roots of exact height `j`, spanning the `j`-th adjoint summand `^L n_j`. -/
def adjointHeightRoots {Φ : Type*} [Fintype Φ] (parabolicHeight : Φ → ℕ) (j : ℕ) : Finset Φ :=
  Finset.univ.filter (fun β ↦ parabolicHeight β = j)

@[simp] theorem mem_posRoots {Φ : Type*} [Fintype Φ] (β : Φ) : β ∈ posRoots Φ :=
  Finset.mem_univ β

@[simp] theorem mem_leviPosRoots {Φ : Type*} [Fintype Φ] {parabolicHeight : Φ → ℕ} {β : Φ} :
    β ∈ leviPosRoots parabolicHeight ↔ parabolicHeight β = 0 := Finset.mem_filter_univ β

@[simp] theorem mem_unipotentPosRoots {Φ : Type*} [Fintype Φ] {parabolicHeight : Φ → ℕ} {β : Φ} :
    β ∈ unipotentPosRoots parabolicHeight ↔ 0 < parabolicHeight β := Finset.mem_filter_univ β

@[simp] theorem mem_adjointHeightRoots {Φ : Type*} [Fintype Φ] {parabolicHeight : Φ → ℕ} {j : ℕ}
    {β : Φ} : β ∈ adjointHeightRoots parabolicHeight j ↔ parabolicHeight β = j :=
  Finset.mem_filter_univ β

@[simp] theorem adjointHeightRoots_zero {Φ : Type*} [Fintype Φ] (parabolicHeight : Φ → ℕ) :
    adjointHeightRoots parabolicHeight 0 = leviPosRoots parabolicHeight := rfl

/-- Levi positive roots and unipotent positive roots are disjoint. -/
theorem disjoint_leviPosRoots_unipotentPosRoots {Φ : Type*} [Fintype Φ]
    (parabolicHeight : Φ → ℕ) :
    Disjoint (leviPosRoots parabolicHeight) (unipotentPosRoots parabolicHeight) := by
  rw [Finset.disjoint_left]
  intro β h0 hpos
  rw [mem_leviPosRoots] at h0
  rw [mem_unipotentPosRoots] at hpos
  omega

/-- Every positive root lies either in the Levi factor or in the unipotent radical. -/
theorem leviPosRoots_union_unipotentPosRoots {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (parabolicHeight : Φ → ℕ) :
    leviPosRoots parabolicHeight ∪ unipotentPosRoots parabolicHeight = posRoots Φ := by
  ext β
  simp only [Finset.mem_union, mem_leviPosRoots, mem_unipotentPosRoots, mem_posRoots, iff_true]
  omega

/-- Exact cardinality partition `#(leviPosRoots) + #(unipotentPosRoots) = card Φ`. -/
theorem card_leviPosRoots_add_card_unipotentPosRoots {Φ : Type*} [Fintype Φ]
    (parabolicHeight : Φ → ℕ) :
    (leviPosRoots parabolicHeight).card + (unipotentPosRoots parabolicHeight).card =
      Fintype.card Φ := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_leviPosRoots_unipotentPosRoots parabolicHeight)]
  rw [leviPosRoots_union_unipotentPosRoots]
  exact Finset.card_univ

/-- Distinct height fibers `adjointHeightRoots parabolicHeight j` are pairwise disjoint. -/
theorem pairwiseDisjoint_adjointHeightRoots {Φ : Type*} [Fintype Φ] (parabolicHeight : Φ → ℕ)
    (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (adjointHeightRoots parabolicHeight) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro β hi hj
  rw [mem_adjointHeightRoots] at hi hj
  exact hij (hi.symm.trans hj)

/-- Above the nilpotency bound `m`, all height fibers `adjointHeightRoots` are empty. -/
theorem adjointHeightRoots_eq_empty_of_gt {Φ : Type*} [Fintype Φ] {parabolicHeight : Φ → ℕ}
    {m : ℕ} (hm : ∀ β : Φ, parabolicHeight β ≤ m) {j : ℕ} (hj : m < j) :
    adjointHeightRoots parabolicHeight j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  rw [mem_adjointHeightRoots] at hβ
  have hle := hm β
  omega

/-- When `parabolicHeight ≤ m`, `unipotentPosRoots` is the disjoint union over `Icc 1 m` of
`adjointHeightRoots`. -/
theorem unipotentPosRoots_eq_biUnion_Icc {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {parabolicHeight : Φ → ℕ} {m : ℕ} (hm : ∀ β : Φ, parabolicHeight β ≤ m) :
    unipotentPosRoots parabolicHeight =
      (Finset.Icc 1 m).biUnion (adjointHeightRoots parabolicHeight) := by
  ext β
  simp only [mem_unipotentPosRoots, Finset.mem_biUnion, Finset.mem_Icc, mem_adjointHeightRoots]
  constructor
  · intro hpos
    refine ⟨parabolicHeight β, ⟨?_, hm β⟩, rfl⟩
    omega
  · rintro ⟨j, ⟨hj1, _⟩, rfl⟩
    omega

/-- Exact dimension sum `#(unipotentPosRoots) = ∑ j ∈ Icc 1 m, #(adjointHeightRoots j)`. -/
theorem card_unipotentPosRoots_eq_sum_Icc {Φ : Type*} [Fintype Φ]
    {parabolicHeight : Φ → ℕ} {m : ℕ} (hm : ∀ β : Φ, parabolicHeight β ≤ m) :
    (unipotentPosRoots parabolicHeight).card =
      ∑ j ∈ Finset.Icc 1 m, (adjointHeightRoots parabolicHeight j).card := by
  classical
  rw [unipotentPosRoots_eq_biUnion_Icc hm]
  exact Finset.card_biUnion (pairwiseDisjoint_adjointHeightRoots parabolicHeight (Finset.Icc 1 m))

end Grading

/-! ### 2. Shahidi adjoint $L$-factor decomposition & reverse characteristic polynomials -/

section ShahidiFactorization

/-- Unramified local Langlands–Shahidi adjoint Euler factor
`L_v(w, π_v, r_j) = (∏_{β ∈ Φ_j} (1 - χ(β) q^{-w}))⁻¹`. -/
noncomputable def unramifiedAdjointLFactor {Φ : Type*} [Fintype Φ]
    (parabolicHeight : Φ → ℕ) (j : ℕ) (q : ℂ) (χ : Φ → ℂ) (w : ℂ) : ℂ :=
  (∏ β ∈ adjointHeightRoots parabolicHeight j, (1 - χ β * q ^ (-w)))⁻¹

/-- Unramified Gindikin–Karpelevich c-function product across all unipotent positive roots. -/
noncomputable def gindikinKarpelevichRatio {Φ : Type*} [Fintype Φ]
    (parabolicHeight : Φ → ℕ) (q : ℂ) (χ : Φ → ℂ) (s : ℂ) : ℂ :=
  ∏ β ∈ unipotentPosRoots parabolicHeight,
    (1 - q ^ (-(1 + (parabolicHeight β : ℂ) * s)) * χ β) /
      (1 - q ^ (-((parabolicHeight β : ℂ) * s)) * χ β)

/-- Diagonal Satake matrix on the Chevalley root-vector basis of `^L n_j`. -/
def adjointRootMatrix {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (parabolicHeight : Φ → ℕ) (j : ℕ)
    (χ : Φ → ℂ) :
    Matrix (↥(adjointHeightRoots parabolicHeight j))
      (↥(adjointHeightRoots parabolicHeight j)) ℂ :=
  Matrix.diagonal (fun β ↦ χ β.1)

/-- Above the nilpotency bound `m`, the unramified adjoint $L$-factor equals `1`. -/
theorem unramifiedAdjointLFactor_eq_one_of_gt {Φ : Type*} [Fintype Φ]
    {parabolicHeight : Φ → ℕ} {m : ℕ} (hm : ∀ β : Φ, parabolicHeight β ≤ m) {j : ℕ}
    (hj : m < j) (q : ℂ) (χ : Φ → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor parabolicHeight j q χ w = 1 := by
  unfold unramifiedAdjointLFactor
  rw [adjointHeightRoots_eq_empty_of_gt hm hj]
  simp

/-- Nonvanishing of `unramifiedAdjointLFactor` whenever each single-root factor is non-zero. -/
theorem unramifiedAdjointLFactor_ne_zero {Φ : Type*} [Fintype Φ] {parabolicHeight : Φ → ℕ}
    {j : ℕ} {q : ℂ} {χ : Φ → ℂ} {w : ℂ}
    (h : ∀ β ∈ adjointHeightRoots parabolicHeight j, 1 - χ β * q ^ (-w) ≠ 0) :
    unramifiedAdjointLFactor parabolicHeight j q χ w ≠ 0 := by
  unfold unramifiedAdjointLFactor
  exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr h)

/-- Single-fiber Gindikin–Karpelevich product equals `L(j s, r_j) / L(1 + j s, r_j)`. -/
theorem prod_adjointHeightRoots_eq_adjointLFactor_div {Φ : Type*} [Fintype Φ]
    (parabolicHeight : Φ → ℕ) (j : ℕ) (q : ℂ) (χ : Φ → ℂ) (s : ℂ) :
    (∏ β ∈ adjointHeightRoots parabolicHeight j,
      (1 - q ^ (-(1 + (parabolicHeight β : ℂ) * s)) * χ β) /
        (1 - q ^ (-((parabolicHeight β : ℂ) * s)) * χ β)) =
      unramifiedAdjointLFactor parabolicHeight j q χ ((j : ℂ) * s) /
        unramifiedAdjointLFactor parabolicHeight j q χ (1 + (j : ℂ) * s) := by
  unfold unramifiedAdjointLFactor
  rw [inv_div_inv, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro β hβ
  rw [mem_adjointHeightRoots.mp hβ]
  ring

/-- **Shahidi's Adjoint $L$-Factor Decomposition Identity** (Shahidi 1981, §2 & §4). -/
theorem prod_unipotentPosRoots_eq_prod_adjointLFactor {Φ : Type*} [Fintype Φ]
    {parabolicHeight : Φ → ℕ} {m : ℕ} (hm : ∀ β : Φ, parabolicHeight β ≤ m)
    (q : ℂ) (χ : Φ → ℂ) (s : ℂ) :
    (∏ β ∈ unipotentPosRoots parabolicHeight,
      (1 - q ^ (-(1 + (parabolicHeight β : ℂ) * s)) * χ β) /
        (1 - q ^ (-((parabolicHeight β : ℂ) * s)) * χ β)) =
      ∏ j ∈ Finset.Icc 1 m,
        (unramifiedAdjointLFactor parabolicHeight j q χ ((j : ℂ) * s) /
          unramifiedAdjointLFactor parabolicHeight j q χ (1 + (j : ℂ) * s)) := by
  classical
  rw [unipotentPosRoots_eq_biUnion_Icc hm]
  rw [Finset.prod_biUnion (pairwiseDisjoint_adjointHeightRoots parabolicHeight (Finset.Icc 1 m))]
  refine Finset.prod_congr rfl ?_
  intro j _
  exact prod_adjointHeightRoots_eq_adjointLFactor_div parabolicHeight j q χ s

/-- Packaged Shahidi factorization for `gindikinKarpelevichRatio`. -/
theorem gindikinKarpelevichRatio_eq_prod_adjointLFactor {Φ : Type*} [Fintype Φ]
    {parabolicHeight : Φ → ℕ} {m : ℕ} (hm : ∀ β : Φ, parabolicHeight β ≤ m)
    (q : ℂ) (χ : Φ → ℂ) (s : ℂ) :
    gindikinKarpelevichRatio parabolicHeight q χ s =
      ∏ j ∈ Finset.Icc 1 m,
        (unramifiedAdjointLFactor parabolicHeight j q χ ((j : ℂ) * s) /
          unramifiedAdjointLFactor parabolicHeight j q χ (1 + (j : ℂ) * s)) :=
  prod_unipotentPosRoots_eq_prod_adjointLFactor hm q χ s

/-- Nonvanishing of `gindikinKarpelevichRatio` when numerator and denominator factors are
non-zero. -/
theorem gindikinKarpelevichRatio_ne_zero {Φ : Type*} [Fintype Φ] {parabolicHeight : Φ → ℕ}
    {q : ℂ} {χ : Φ → ℂ} {s : ℂ}
    (hnum : ∀ β ∈ unipotentPosRoots parabolicHeight,
      1 - q ^ (-(1 + (parabolicHeight β : ℂ) * s)) * χ β ≠ 0)
    (hden : ∀ β ∈ unipotentPosRoots parabolicHeight,
      1 - q ^ (-((parabolicHeight β : ℂ) * s)) * χ β ≠ 0) :
    gindikinKarpelevichRatio parabolicHeight q χ s ≠ 0 := by
  unfold gindikinKarpelevichRatio
  rw [Finset.prod_ne_zero_iff]
  intro β hβ
  exact div_ne_zero (hnum β hβ) (hden β hβ)

/-- Reverse characteristic polynomial `det(I - X • r_j(t_v)) = ∏_{β ∈ Φ_j} (1 - χ(β) X)`. -/
theorem det_one_sub_smul_adjointRootMatrix {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (parabolicHeight : Φ → ℕ) (j : ℕ) (χ : Φ → ℂ) (X : ℂ) :
    Matrix.det (1 - X • adjointRootMatrix parabolicHeight j χ) =
      ∏ β ∈ adjointHeightRoots parabolicHeight j, (1 - χ β * X) := by
  have hdiag :
      (1 : Matrix (↥(adjointHeightRoots parabolicHeight j))
          (↥(adjointHeightRoots parabolicHeight j)) ℂ) -
        X • adjointRootMatrix parabolicHeight j χ =
      Matrix.diagonal (fun β : ↥(adjointHeightRoots parabolicHeight j) ↦ 1 - χ β.1 * X) := by
    ext a b
    unfold adjointRootMatrix
    by_cases hab : a = b
    · subst hab
      simp [mul_comm]
    · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [hdiag, Matrix.det_diagonal]
  exact (adjointHeightRoots parabolicHeight j).prod_coe_sort (fun β ↦ 1 - χ β * X)

/-- Realization of `unramifiedAdjointLFactor` as `(det(I - q^{-w} • r_j(t_v)))⁻¹`. -/
theorem unramifiedAdjointLFactor_eq_inv_det {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (parabolicHeight : Φ → ℕ) (j : ℕ) (q : ℂ) (χ : Φ → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor parabolicHeight j q χ w =
      (Matrix.det (1 - (q ^ (-w)) • adjointRootMatrix parabolicHeight j χ))⁻¹ := by
  rw [det_one_sub_smul_adjointRootMatrix]
  rfl

/-- Similarity invariance and eigenvalue factorization of `det(I - X • (P * diag(eig) * P⁻¹))`
for any `P : GL (Fin d) ℂ`. -/
theorem det_one_sub_smul_conj_diagonal {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (eig : Fin d → ℂ) (X : ℂ) :
    Matrix.det (1 - X • (P.1 * Matrix.diagonal eig * (P⁻¹).1)) =
      ∏ i : Fin d, (1 - eig i * X) := by
  have hPmul : P.1 * (P⁻¹).1 = 1 := Units.mul_inv P
  have hconj :
      1 - X • (P.1 * Matrix.diagonal eig * (P⁻¹).1) =
        P.1 * Matrix.diagonal (fun i : Fin d ↦ 1 - eig i * X) * (P⁻¹).1 := by
    have hdiag :
        (1 : Matrix (Fin d) (Fin d) ℂ) - X • Matrix.diagonal eig =
          Matrix.diagonal (fun i : Fin d ↦ 1 - eig i * X) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [mul_comm]
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    rw [← hdiag]
    calc
      1 - X • (P.1 * Matrix.diagonal eig * (P⁻¹).1) =
          P.1 * (P⁻¹).1 - P.1 * (X • Matrix.diagonal eig) * (P⁻¹).1 := by
        rw [hPmul, Matrix.mul_smul, Matrix.smul_mul]
      _ = P.1 * (1 - X • Matrix.diagonal eig) * (P⁻¹).1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc
    Matrix.det P.1 * (∏ i : Fin d, (1 - eig i * X)) * Matrix.det (P⁻¹).1 =
        (Matrix.det P.1 * Matrix.det (P⁻¹).1) * ∏ i : Fin d, (1 - eig i * X) := by ring
    _ = Matrix.det (P.1 * (P⁻¹).1) * ∏ i : Fin d, (1 - eig i * X) := by rw [← Matrix.det_mul]
    _ = ∏ i : Fin d, (1 - eig i * X) := by rw [hPmul, Matrix.det_one, one_mul]

/-- Characteristic polynomial factorization `charpoly(diag(eig)) = ∏ i, (X - C(eig i))`. -/
theorem charpoly_diagonal_eq_prod {d : ℕ} (eig : Fin d → ℂ) :
    (Matrix.diagonal eig).charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (eig i)) :=
  Matrix.charpoly_diagonal eig

/-- Semisimple endomorphism realization `(det(I - q^{-w} • (P * diag(eig) * P⁻¹)))⁻¹` of
`unramifiedAdjointLFactor`. -/
theorem inv_det_one_sub_smul_conj_eq_adjointLFactor {Φ : Type*} [Fintype Φ] {d : ℕ}
    {parabolicHeight : Φ → ℕ} {j : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (eig : Fin d → ℂ) (e : Fin d ≃ ↥(adjointHeightRoots parabolicHeight j))
    (q : ℂ) (χ : Φ → ℂ) (heig : ∀ i : Fin d, eig i = χ (e i).1) (w : ℂ) :
    (Matrix.det (1 - (q ^ (-w)) • (P.1 * Matrix.diagonal eig * (P⁻¹).1)))⁻¹ =
      unramifiedAdjointLFactor parabolicHeight j q χ w := by
  rw [det_one_sub_smul_conj_diagonal]
  unfold unramifiedAdjointLFactor
  congr 1
  calc
    (∏ i : Fin d, (1 - eig i * q ^ (-w))) = ∏ i : Fin d, (1 - χ (e i).1 * q ^ (-w)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [heig i]
    _ = ∏ β : ↥(adjointHeightRoots parabolicHeight j), (1 - χ β.1 * q ^ (-w)) :=
      Equiv.prod_comp e (fun β : ↥(adjointHeightRoots parabolicHeight j) ↦ 1 - χ β.1 * q ^ (-w))
    _ = ∏ β ∈ adjointHeightRoots parabolicHeight j, (1 - χ β * q ^ (-w)) :=
      (adjointHeightRoots parabolicHeight j).prod_coe_sort (fun β ↦ 1 - χ β * q ^ (-w))

end ShahidiFactorization

/-! ### Private reindexing and root-lattice torus helpers -/

section Helpers

private theorem card_finset_of_equiv {α β : Type*} [Fintype α] {s : Finset β} (e : α ≃ ↥s) :
    s.card = Fintype.card α := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr e.symm

private theorem prod_finset_of_equiv {α β : Type*} [Fintype α] {s : Finset β} (e : α ≃ ↥s)
    (f : β → ℂ) :
    ∏ x ∈ s, f x = ∏ a : α, f (e a).1 := by
  rw [← s.prod_coe_sort f]
  exact (Equiv.prod_comp e (fun x : ↥s ↦ f x.1)).symm

private theorem prod_zpow_piSingle {n : ℕ} (α : Fin n → ℂ) (i : Fin n) (c : ℤ) :
    (∏ j : Fin n, (α j) ^ ((Pi.single i c : Fin n → ℤ) j)) = (α i) ^ c := by
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private theorem prod_zpow_two_single {n : ℕ} (α : Fin n → ℂ) {i k : Fin n} (hik : i ≠ k)
    (ci ck : ℤ) :
    (∏ j : Fin n,
        (α j) ^ (((Pi.single i ci : Fin n → ℤ) + (Pi.single k ck : Fin n → ℤ)) j)) =
      (α i) ^ ci * (α k) ^ ck := by
  have hmul :
      (∏ j : Fin n,
          (α j) ^ (((Pi.single i ci : Fin n → ℤ) + (Pi.single k ck : Fin n → ℤ)) j)) =
        (∏ j : Fin n, (α j) ^ ((Pi.single i ci : Fin n → ℤ) j)) *
          ∏ j : Fin n, (α j) ^ ((Pi.single k ck : Fin n → ℤ) j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    by_cases hj : j = i
    · subst hj
      simp [Pi.single_eq_of_ne hik]
    · simp [Pi.single_eq_of_ne hj]
  rw [hmul, prod_zpow_piSingle, prod_zpow_piSingle]

end Helpers

/-! ### 3. Upper-triangular pairs & Case 1: $\mathrm{GL}_{n_1 + n_2}$ block parabolic ($m = 1$) -/

section GLBlockParabolic

/-- Strictly upper-triangular index pairs `{(i, k) ∈ Fin n × Fin n | i < k}`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1 < p.2)

/-- Weakly upper-triangular index pairs `{(i, k) ∈ Fin n × Fin n | i ≤ k}`. -/
def upperEqPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1 ≤ p.2)

/-- Diagonal index pairs `{(i, i) | i ∈ Fin n}`. -/
def diagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1 = p.2)

@[simp] theorem mem_upperPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ upperPairs n ↔ p.1 < p.2 :=
  Finset.mem_filter_univ p

@[simp] theorem mem_upperEqPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ upperEqPairs n ↔ p.1 ≤ p.2 :=
  Finset.mem_filter_univ p

@[simp] theorem mem_diagPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ diagPairs n ↔ p.1 = p.2 :=
  Finset.mem_filter_univ p

/-- `upperEqPairs n` is the union of `upperPairs n` and `diagPairs n`. -/
theorem upperEqPairs_eq_union_diagPairs (n : ℕ) :
    upperEqPairs n = upperPairs n ∪ diagPairs n := by
  ext p
  simp only [mem_upperEqPairs, Finset.mem_union, mem_upperPairs, mem_diagPairs]
  exact le_iff_lt_or_eq

/-- `upperPairs n` and `diagPairs n` are disjoint. -/
theorem disjoint_upperPairs_diagPairs (n : ℕ) :
    Disjoint (upperPairs n) (diagPairs n) := by
  rw [Finset.disjoint_left]
  intro p hlt heq
  exact (ne_of_lt (mem_upperPairs.mp hlt)) (mem_diagPairs.mp heq)

/-- `diagPairs n` has cardinality `n`. -/
theorem card_diagPairs (n : ℕ) : (diagPairs n).card = n := by
  have e : Fin n ≃ ↥(diagPairs n) :=
    { toFun := fun i ↦ ⟨(i, i), mem_diagPairs.mpr rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨i, k⟩, hp⟩
        have hik : i = k := mem_diagPairs.mp hp
        subst hik
        rfl }
  rw [card_finset_of_equiv e, Fintype.card_fin]

/-- Exact cardinality `#(upperPairs n) = n * (n - 1) / 2`. -/
theorem card_upperPairs (n : ℕ) : (upperPairs n).card = n * (n - 1) / 2 := by
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  have hswap : ↥(upperPairs n) ≃ ↥lower :=
    { toFun := fun p ↦
        ⟨(p.1.2, p.1.1), (Finset.mem_filter_univ (p.1.2, p.1.1)).mpr (mem_upperPairs.mp p.2)⟩
      invFun := fun p ↦
        ⟨(p.1.2, p.1.1), mem_upperPairs.mpr ((Finset.mem_filter_univ p.1).mp p.2)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard_lower : lower.card = (upperPairs n).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr hswap.symm
  have hdisj_ul : Disjoint (upperPairs n ∪ diagPairs n) lower := by
    rw [Finset.disjoint_left]
    intro p hp hl
    have hlt : p.2 < p.1 := (Finset.mem_filter_univ p).mp hl
    rcases Finset.mem_union.mp hp with hu | hd
    · exact lt_asymm (mem_upperPairs.mp hu) hlt
    · exact (ne_of_lt hlt) (mem_diagPairs.mp hd).symm
  have hunion : (upperPairs n ∪ diagPairs n) ∪ lower = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_upperPairs, mem_diagPairs, Finset.mem_filter_univ,
      Finset.mem_univ, iff_true, lower]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr hgt
  have hsum : ((upperPairs n).card + (diagPairs n).card) + lower.card = n * n := by
    rw [← Finset.card_union_of_disjoint (disjoint_upperPairs_diagPairs n)]
    rw [← Finset.card_union_of_disjoint hdisj_ul, hunion]
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [card_diagPairs, hcard_lower] at hsum
  have hnn : n * (n - 1) + n = n * n := by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Exact cardinality `#(upperEqPairs n) = n * (n + 1) / 2`. -/
theorem card_upperEqPairs (n : ℕ) : (upperEqPairs n).card = n * (n + 1) / 2 := by
  rw [upperEqPairs_eq_union_diagPairs]
  rw [Finset.card_union_of_disjoint (disjoint_upperPairs_diagPairs n)]
  rw [card_upperPairs, card_diagPairs]
  cases n with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rcases Nat.even_mul_succ_self m with ⟨k, hk⟩
    have hm : (m + 1) * m = 2 * k := by linarith
    have hmp : (m + 1) * (m + 2) = 2 * (k + (m + 1)) := by linarith
    rw [hm, hmp]
    omega

/-- Parabolic height functional on `upperPairs (n₁ + n₂)` for `P_{(n₁, n₂)}`. -/
def glBlockHeight (n₁ n₂ : ℕ) (r : ↥(upperPairs (n₁ + n₂))) : ℕ :=
  if r.1.1.1 < n₁ ∧ n₁ ≤ r.1.2.1 then 1 else 0

/-- Block-diagonal Satake torus vector `(α, β) : Fin (n₁ + n₂) → ℂ`. -/
def glBlockTorus {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) (i : Fin (n₁ + n₂)) : ℂ :=
  if h : i.1 < n₁ then α ⟨i.1, h⟩ else β ⟨i.1 - n₁, by omega⟩

/-- Positive-root character `(e_i - e_k)(t) = t_i t_k⁻¹` on `upperPairs (n₁ + n₂)`. -/
noncomputable def glBlockRootChar {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (r : ↥(upperPairs (n₁ + n₂))) : ℂ :=
  glBlockTorus α β r.1.1 * (glBlockTorus α β r.1.2)⁻¹

/-- Unramified Rankin–Selberg Euler factor `(∏_{a, b} (1 - α_a β_b⁻¹ q^{-w}))⁻¹`. -/
noncomputable def rankinSelbergLFactor {n₁ n₂ : ℕ} (q : ℂ) (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (w : ℂ) : ℂ :=
  (∏ a : Fin n₁, ∏ b : Fin n₂, (1 - α a * (β b)⁻¹ * q ^ (-w)))⁻¹

/-- The block parabolic `P_{(n₁, n₂)}` has abelian unipotent radical (`glBlockHeight ≤ 1`). -/
theorem glBlockHeight_le_one (n₁ n₂ : ℕ) (r : ↥(upperPairs (n₁ + n₂))) :
    glBlockHeight n₁ n₂ r ≤ 1 := by
  unfold glBlockHeight
  split_ifs
  · decide
  · decide

/-- Coordinate bijection between `Fin n₁ × Fin n₂` and the height-`1` roots of `P_{(n₁, n₂)}`. -/
def glBlockHeightOneEquiv (n₁ n₂ : ℕ) :
    Fin n₁ × Fin n₂ ≃ ↥(adjointHeightRoots (glBlockHeight n₁ n₂) 1) where
  toFun ab :=
    ⟨⟨(Fin.castAdd n₂ ab.1, Fin.natAdd n₁ ab.2), by
        rw [mem_upperPairs, Fin.lt_def]
        dsimp
        omega⟩, by
      rw [mem_adjointHeightRoots]
      unfold glBlockHeight
      dsimp
      simp [ab.1.2, Nat.le_add_right n₁ ab.2.1]⟩
  invFun r :=
    have hr : r.1.1.1.1 < n₁ ∧ n₁ ≤ r.1.1.2.1 := by
      have h1 : glBlockHeight n₁ n₂ r.1 = 1 := mem_adjointHeightRoots.mp r.2
      unfold glBlockHeight at h1
      by_contra hnot
      simp [hnot] at h1
    (⟨r.1.1.1.1, hr.1⟩, ⟨r.1.1.2.1 - n₁, by omega⟩)
  left_inv ab := by
    ext
    · rfl
    · dsimp
      omega
  right_inv r := by
    have hr : r.1.1.1.1 < n₁ ∧ n₁ ≤ r.1.1.2.1 := by
      have h1 : glBlockHeight n₁ n₂ r.1 = 1 := mem_adjointHeightRoots.mp r.2
      unfold glBlockHeight at h1
      by_contra hnot
      simp [hnot] at h1
    ext1
    ext1
    ext
    · rfl
    · dsimp
      omega

/-- Exact count `#(adjointHeightRoots (glBlockHeight n₁ n₂) 1) = n₁ * n₂`. -/
theorem card_glBlock_adjointHeightRoots_one (n₁ n₂ : ℕ) :
    (adjointHeightRoots (glBlockHeight n₁ n₂) 1).card = n₁ * n₂ := by
  rw [card_finset_of_equiv (glBlockHeightOneEquiv n₁ n₂)]
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Exact count `#(unipotentPosRoots (glBlockHeight n₁ n₂)) = n₁ * n₂`. -/
theorem card_glBlock_unipotentPosRoots (n₁ n₂ : ℕ) :
    (unipotentPosRoots (glBlockHeight n₁ n₂)).card = n₁ * n₂ := by
  rw [card_unipotentPosRoots_eq_sum_Icc (glBlockHeight_le_one n₁ n₂)]
  simp [card_glBlock_adjointHeightRoots_one]

/-- Exact Levi positive-root count `n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2`. -/
theorem card_glBlock_leviPosRoots (n₁ n₂ : ℕ) :
    (leviPosRoots (glBlockHeight n₁ n₂)).card =
      n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2 := by
  have hpart := card_leviPosRoots_add_card_unipotentPosRoots (glBlockHeight n₁ n₂)
  rw [card_glBlock_unipotentPosRoots, Fintype.card_coe, card_upperPairs] at hpart
  have htwo : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    intro m
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
      have hkt : (k + 1) * k = 2 * t := by linarith
      rw [hkt]
      omega
  have ha := htwo n₁
  have hb := htwo n₂
  have hab := htwo (n₁ + n₂)
  have hid :
      (n₁ + n₂) * (n₁ + n₂ - 1) = n₁ * (n₁ - 1) + n₂ * (n₂ - 1) + 2 * (n₁ * n₂) := by
    cases n₁ with
    | zero => simp
    | succ k₁ =>
      have hsub : k₁ + 1 + n₂ - 1 = k₁ + n₂ := by omega
      rw [hsub]
      cases n₂ with
      | zero => simp
      | succ k₂ =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

@[simp]
theorem glBlockRootChar_apply_equiv {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (ab : Fin n₁ × Fin n₂) :
    glBlockRootChar α β (glBlockHeightOneEquiv n₁ n₂ ab).1 = α ab.1 * (β ab.2)⁻¹ := by
  unfold glBlockRootChar glBlockTorus glBlockHeightOneEquiv
  dsimp
  have hnot : ¬ n₁ + ab.2.1 < n₁ := by omega
  simp only [ab.1.2, ↓reduceDIte, hnot]
  have hb : (⟨n₁ + ab.2.1 - n₁, by omega⟩ : Fin n₂) = ab.2 := by
    ext
    dsimp
    omega
  rw [hb]

/-- For `P_{(n₁, n₂)}`, the `j = 1` adjoint $L$-factor equals `rankinSelbergLFactor q α β s`. -/
theorem glBlock_unramifiedAdjointLFactor_one {n₁ n₂ : ℕ} (q : ℂ) (α : Fin n₁ → ℂ)
    (β : Fin n₂ → ℂ) (s : ℂ) :
    unramifiedAdjointLFactor (glBlockHeight n₁ n₂) 1 q (glBlockRootChar α β) s =
      rankinSelbergLFactor q α β s := by
  unfold unramifiedAdjointLFactor rankinSelbergLFactor
  congr 1
  rw [prod_finset_of_equiv (glBlockHeightOneEquiv n₁ n₂), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro a _
  refine Finset.prod_congr rfl ?_
  intro b _
  rw [glBlockRootChar_apply_equiv]

/-- Exact Rankin–Selberg Gindikin–Karpelevich factorization for `P_{(n₁, n₂)}`. -/
theorem glBlock_gindikinKarpelevichRatio_eq {n₁ n₂ : ℕ} (q : ℂ) (α : Fin n₁ → ℂ)
    (β : Fin n₂ → ℂ) (s : ℂ) :
    gindikinKarpelevichRatio (glBlockHeight n₁ n₂) q (glBlockRootChar α β) s =
      rankinSelbergLFactor q α β s / rankinSelbergLFactor q α β (1 + s) := by
  rw [gindikinKarpelevichRatio_eq_prod_adjointLFactor (glBlockHeight_le_one n₁ n₂)]
  simp [glBlock_unramifiedAdjointLFactor_one]

end GLBlockParabolic

/-! ### 4. Case 2: $\mathrm{Sp}_{2n}$ Siegel parabolic via dual type $B_n$ ($m = 2$) -/

section BnSiegelParabolic

/-- Positive roots of dual type `B_n` (`^L G = SO_{2n+1}(ℂ)`): Levi difference roots `e_i - e_k`,
short roots `e_i`, and long sum roots `e_i + e_k`. -/
inductive BnPosRoot (n : ℕ) : Type
  | diffRoot (p : ↥(upperPairs n)) : BnPosRoot n
  | shortRoot (i : Fin n) : BnPosRoot n
  | sumRoot (p : ↥(upperPairs n)) : BnPosRoot n
  deriving DecidableEq

/-- Canonical equivalence `BnPosRoot n ≃ upperPairs n ⊕ Fin n ⊕ upperPairs n`. -/
def bnPosRootEquiv (n : ℕ) : BnPosRoot n ≃ ↥(upperPairs n) ⊕ Fin n ⊕ ↥(upperPairs n) where
  toFun
    | .diffRoot p => Sum.inl p
    | .shortRoot i => Sum.inr (Sum.inl i)
    | .sumRoot p => Sum.inr (Sum.inr p)
  invFun
    | Sum.inl p => .diffRoot p
    | Sum.inr (Sum.inl i) => .shortRoot i
    | Sum.inr (Sum.inr p) => .sumRoot p
  left_inv
    | .diffRoot _ => rfl
    | .shortRoot _ => rfl
    | .sumRoot _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

instance instFintypeBnPosRoot (n : ℕ) : Fintype (BnPosRoot n) :=
  Fintype.ofEquiv _ (bnPosRootEquiv n).symm

/-- Euclidean root-lattice vector in `ℤ^n` of a positive root of type `B_n`. -/
def bnRootVec {n : ℕ} : BnPosRoot n → Fin n → ℤ
  | .diffRoot p => (Pi.single p.1.1 1 : Fin n → ℤ) + Pi.single p.1.2 (-1)
  | .shortRoot i => Pi.single i 1
  | .sumRoot p => (Pi.single p.1.1 1 : Fin n → ℤ) + Pi.single p.1.2 1

/-- Siegel parabolic height on `BnPosRoot n` (`0` on `diffRoot`, `1` on `shortRoot`, `2` on
`sumRoot`). -/
def bnSiegelHeight {n : ℕ} : BnPosRoot n → ℕ
  | .diffRoot _ => 0
  | .shortRoot _ => 1
  | .sumRoot _ => 2

/-- Unramified root character evaluation on `BnPosRoot n` at `α : Fin n → ℂ`. -/
noncomputable def bnRootChar {n : ℕ} (α : Fin n → ℂ) : BnPosRoot n → ℂ
  | .diffRoot p => α p.1.1 * (α p.1.2)⁻¹
  | .shortRoot i => α i
  | .sumRoot p => α p.1.1 * α p.1.2

/-- Standard unramified Euler factor `L(w, π, std_n) = (∏_i (1 - α_i q^{-w}))⁻¹`. -/
noncomputable def standardLFactor {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (w : ℂ) : ℂ :=
  (∏ i : Fin n, (1 - α i * q ^ (-w)))⁻¹

/-- Exterior-square Euler factor `L(w, π, ∧² std_n) = (∏_{i < k} (1 - α_i α_k q^{-w}))⁻¹`. -/
noncomputable def exteriorSquareLFactor {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (w : ℂ) : ℂ :=
  (∏ p ∈ upperPairs n, (1 - α p.1 * α p.2 * q ^ (-w)))⁻¹

@[simp] theorem bnSiegelHeight_diffRoot {n : ℕ} (p : ↥(upperPairs n)) :
    bnSiegelHeight (BnPosRoot.diffRoot p) = 0 := rfl

@[simp] theorem bnSiegelHeight_shortRoot {n : ℕ} (i : Fin n) :
    bnSiegelHeight (BnPosRoot.shortRoot i) = 1 := rfl

@[simp] theorem bnSiegelHeight_sumRoot {n : ℕ} (p : ↥(upperPairs n)) :
    bnSiegelHeight (BnPosRoot.sumRoot p) = 2 := rfl

/-- Coordinate-lattice verification: `bnSiegelHeight β` equals `∑ j, bnRootVec β j`. -/
theorem coe_bnSiegelHeight_eq_sum_bnRootVec {n : ℕ} (β : BnPosRoot n) :
    (bnSiegelHeight β : ℤ) = ∑ j : Fin n, bnRootVec β j := by
  cases β with
  | diffRoot p => simp [bnRootVec, Finset.sum_add_distrib]
  | shortRoot i => simp [bnRootVec]
  | sumRoot p =>
    simp only [bnSiegelHeight_sumRoot, bnRootVec, Pi.add_apply, Finset.sum_add_distrib]
    simp

/-- Algebraic torus character verification: `bnRootChar α β = ∏ j, (α j) ^ (bnRootVec β j)`. -/
theorem bnRootChar_eq_prod_zpow {n : ℕ} (α : Fin n → ℂ) (β : BnPosRoot n) :
    bnRootChar α β = ∏ j : Fin n, (α j) ^ (bnRootVec β j) := by
  cases β with
  | diffRoot p =>
    unfold bnRootChar bnRootVec
    rw [prod_zpow_two_single α (ne_of_lt (mem_upperPairs.mp p.2)), zpow_one, zpow_neg_one]
  | shortRoot i =>
    unfold bnRootChar bnRootVec
    rw [prod_zpow_piSingle, zpow_one]
  | sumRoot p =>
    unfold bnRootChar bnRootVec
    rw [prod_zpow_two_single α (ne_of_lt (mem_upperPairs.mp p.2)), zpow_one, zpow_one]

/-- Two-step nilpotent height bound `bnSiegelHeight β ≤ 2`. -/
theorem bnSiegelHeight_le_two {n : ℕ} (β : BnPosRoot n) : bnSiegelHeight β ≤ 2 := by
  cases β with
  | diffRoot _ => simp
  | shortRoot _ => simp
  | sumRoot _ => simp

/-- Equivalence `upperPairs n ≃ leviPosRoots (@bnSiegelHeight n)`. -/
def bnLeviEquiv (n : ℕ) : ↥(upperPairs n) ≃ ↥(leviPosRoots (@bnSiegelHeight n)) where
  toFun p := ⟨.diffRoot p, mem_leviPosRoots.mpr rfl⟩
  invFun
    | ⟨.diffRoot p, _⟩ => p
    | ⟨.shortRoot _, hr⟩ => absurd (mem_leviPosRoots.mp hr) (by simp)
    | ⟨.sumRoot _, hr⟩ => absurd (mem_leviPosRoots.mp hr) (by simp)
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨p | i | p, hr⟩
    · rfl
    · exact absurd (mem_leviPosRoots.mp hr) (by simp)
    · exact absurd (mem_leviPosRoots.mp hr) (by simp)

/-- Equivalence `Fin n ≃ adjointHeightRoots (@bnSiegelHeight n) 1`. -/
def bnHeightOneEquiv (n : ℕ) : Fin n ≃ ↥(adjointHeightRoots (@bnSiegelHeight n) 1) where
  toFun i := ⟨.shortRoot i, mem_adjointHeightRoots.mpr rfl⟩
  invFun
    | ⟨.shortRoot i, _⟩ => i
    | ⟨.diffRoot _, hr⟩ => absurd (mem_adjointHeightRoots.mp hr) (by simp)
    | ⟨.sumRoot _, hr⟩ => absurd (mem_adjointHeightRoots.mp hr) (by simp)
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨p | i | p, hr⟩
    · exact absurd (mem_adjointHeightRoots.mp hr) (by simp)
    · rfl
    · exact absurd (mem_adjointHeightRoots.mp hr) (by simp)

/-- Equivalence `upperPairs n ≃ adjointHeightRoots (@bnSiegelHeight n) 2`. -/
def bnHeightTwoEquiv (n : ℕ) : ↥(upperPairs n) ≃ ↥(adjointHeightRoots (@bnSiegelHeight n) 2) where
  toFun p := ⟨.sumRoot p, mem_adjointHeightRoots.mpr rfl⟩
  invFun
    | ⟨.sumRoot p, _⟩ => p
    | ⟨.diffRoot _, hr⟩ => absurd (mem_adjointHeightRoots.mp hr) (by simp)
    | ⟨.shortRoot _, hr⟩ => absurd (mem_adjointHeightRoots.mp hr) (by simp)
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨p | i | p, hr⟩
    · exact absurd (mem_adjointHeightRoots.mp hr) (by simp)
    · exact absurd (mem_adjointHeightRoots.mp hr) (by simp)
    · rfl

/-- Exact Levi positive-root count `#(leviPosRoots) = n * (n - 1) / 2` in type `B_n`. -/
theorem card_bn_leviPosRoots (n : ℕ) :
    (leviPosRoots (@bnSiegelHeight n)).card = n * (n - 1) / 2 := by
  rw [card_finset_of_equiv (bnLeviEquiv n), Fintype.card_coe, card_upperPairs]

/-- Exact height-`1` root count `#(adjointHeightRoots 1) = n` in type `B_n`. -/
theorem card_bn_adjointHeightRoots_one (n : ℕ) :
    (adjointHeightRoots (@bnSiegelHeight n) 1).card = n := by
  rw [card_finset_of_equiv (bnHeightOneEquiv n), Fintype.card_fin]

/-- Exact height-`2` root count `#(adjointHeightRoots 2) = n * (n - 1) / 2` in type `B_n`. -/
theorem card_bn_adjointHeightRoots_two (n : ℕ) :
    (adjointHeightRoots (@bnSiegelHeight n) 2).card = n * (n - 1) / 2 := by
  rw [card_finset_of_equiv (bnHeightTwoEquiv n), Fintype.card_coe, card_upperPairs]

/-- Exact total unipotent root count `#(unipotentPosRoots) = n * (n + 1) / 2` in type `B_n`. -/
theorem card_bn_unipotentPosRoots (n : ℕ) :
    (unipotentPosRoots (@bnSiegelHeight n)).card = n * (n + 1) / 2 := by
  rw [card_unipotentPosRoots_eq_sum_Icc (@bnSiegelHeight_le_two n)]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  rw [card_bn_adjointHeightRoots_one, card_bn_adjointHeightRoots_two]
  rw [← card_upperEqPairs, upperEqPairs_eq_union_diagPairs]
  rw [Finset.card_union_of_disjoint (disjoint_upperPairs_diagPairs n)]
  rw [card_upperPairs, card_diagPairs, add_comm]

/-- In type `B_n`, the `j = 1` adjoint $L$-factor equals `standardLFactor q α w`. -/
theorem bn_unramifiedAdjointLFactor_one {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor (@bnSiegelHeight n) 1 q (bnRootChar α) w =
      standardLFactor q α w := by
  unfold unramifiedAdjointLFactor standardLFactor
  congr 1
  rw [prod_finset_of_equiv (bnHeightOneEquiv n)]
  simp [bnHeightOneEquiv, bnRootChar]

/-- In type `B_n`, the `j = 2` adjoint $L$-factor equals `exteriorSquareLFactor q α w`. -/
theorem bn_unramifiedAdjointLFactor_two {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor (@bnSiegelHeight n) 2 q (bnRootChar α) w =
      exteriorSquareLFactor q α w := by
  unfold unramifiedAdjointLFactor exteriorSquareLFactor
  congr 1
  rw [prod_finset_of_equiv (bnHeightTwoEquiv n)]
  simp only [bnHeightTwoEquiv, bnRootChar]
  exact (upperPairs n).prod_coe_sort (fun p ↦ 1 - α p.1 * α p.2 * q ^ (-w))

/-- **Siegel Gindikin–Karpelevich Factorization for $\mathrm{Sp}_{2n}$** (dual type `B_n`). -/
theorem bn_siegel_gindikinKarpelevichRatio_eq {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (s : ℂ) :
    gindikinKarpelevichRatio (@bnSiegelHeight n) q (bnRootChar α) s =
      (standardLFactor q α s / standardLFactor q α (s + 1)) *
        (exteriorSquareLFactor q α (2 * s) / exteriorSquareLFactor q α (2 * s + 1)) := by
  rw [gindikinKarpelevichRatio_eq_prod_adjointLFactor (@bnSiegelHeight_le_two n)]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide)]
  rw [bn_unramifiedAdjointLFactor_one, bn_unramifiedAdjointLFactor_one]
  rw [bn_unramifiedAdjointLFactor_two, bn_unramifiedAdjointLFactor_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, add_comm (1 : ℂ)]

end BnSiegelParabolic

/-! ### 5. Case 3A: $\mathrm{SO}_{2n+1}$ dual type $C_n$ ($m = 1$) & $B_n$–$C_n$ contrast -/

section CnSiegelParabolic

/-- Positive roots of dual type `C_n` (`^L G = Sp_{2n}(ℂ)`): Levi difference roots `e_i - e_k`,
short sum roots `e_i + e_k`, and long roots `2 e_i`. -/
inductive CnPosRoot (n : ℕ) : Type
  | diffRoot (p : ↥(upperPairs n)) : CnPosRoot n
  | sumRoot (p : ↥(upperPairs n)) : CnPosRoot n
  | longRoot (i : Fin n) : CnPosRoot n
  deriving DecidableEq

/-- Canonical equivalence `CnPosRoot n ≃ upperPairs n ⊕ upperPairs n ⊕ Fin n`. -/
def cnPosRootEquiv (n : ℕ) : CnPosRoot n ≃ ↥(upperPairs n) ⊕ ↥(upperPairs n) ⊕ Fin n where
  toFun
    | .diffRoot p => Sum.inl p
    | .sumRoot p => Sum.inr (Sum.inl p)
    | .longRoot i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl p => .diffRoot p
    | Sum.inr (Sum.inl p) => .sumRoot p
    | Sum.inr (Sum.inr i) => .longRoot i
  left_inv
    | .diffRoot _ => rfl
    | .sumRoot _ => rfl
    | .longRoot _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

instance instFintypeCnPosRoot (n : ℕ) : Fintype (CnPosRoot n) :=
  Fintype.ofEquiv _ (cnPosRootEquiv n).symm

/-- Euclidean root-lattice vector in `ℤ^n` of a positive root of type `C_n`. -/
def cnRootVec {n : ℕ} : CnPosRoot n → Fin n → ℤ
  | .diffRoot p => (Pi.single p.1.1 1 : Fin n → ℤ) + Pi.single p.1.2 (-1)
  | .sumRoot p => (Pi.single p.1.1 1 : Fin n → ℤ) + Pi.single p.1.2 1
  | .longRoot i => Pi.single i 2

/-- Siegel-type height on `CnPosRoot n` (coefficient along `2 e_{n-1}`). -/
def cnSiegelHeight {n : ℕ} : CnPosRoot n → ℕ
  | .diffRoot _ => 0
  | .sumRoot _ => 1
  | .longRoot _ => 1

/-- Unramified root character evaluation on `CnPosRoot n` at `α : Fin n → ℂ`. -/
noncomputable def cnRootChar {n : ℕ} (α : Fin n → ℂ) : CnPosRoot n → ℂ
  | .diffRoot p => α p.1.1 * (α p.1.2)⁻¹
  | .sumRoot p => α p.1.1 * α p.1.2
  | .longRoot i => α i * α i

/-- Symmetric-square Euler factor `L(w, π, Sym² std_n) = (∏_{i ≤ k} (1 - α_i α_k q^{-w}))⁻¹`. -/
noncomputable def symmetricSquareLFactor {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (w : ℂ) : ℂ :=
  (∏ p ∈ upperEqPairs n, (1 - α p.1 * α p.2 * q ^ (-w)))⁻¹

@[simp] theorem cnSiegelHeight_diffRoot {n : ℕ} (p : ↥(upperPairs n)) :
    cnSiegelHeight (CnPosRoot.diffRoot p) = 0 := rfl

@[simp] theorem cnSiegelHeight_sumRoot {n : ℕ} (p : ↥(upperPairs n)) :
    cnSiegelHeight (CnPosRoot.sumRoot p) = 1 := rfl

@[simp] theorem cnSiegelHeight_longRoot {n : ℕ} (i : Fin n) :
    cnSiegelHeight (CnPosRoot.longRoot i) = 1 := rfl

/-- Coordinate-sum identity `∑ j, cnRootVec β j = 2 * cnSiegelHeight β`, proving both `e_i + e_k`
and `2 e_i` have coefficient `1` along `2 e_{n-1}`. -/
theorem sum_cnRootVec_eq_two_mul_cnSiegelHeight {n : ℕ} (β : CnPosRoot n) :
    (∑ j : Fin n, cnRootVec β j) = 2 * (cnSiegelHeight β : ℤ) := by
  cases β with
  | diffRoot p => simp [cnRootVec, Finset.sum_add_distrib]
  | sumRoot p =>
    simp only [cnSiegelHeight_sumRoot, cnRootVec, Pi.add_apply, Finset.sum_add_distrib]
    simp
  | longRoot i => simp [cnRootVec]

/-- Algebraic torus character verification: `cnRootChar α β = ∏ j, (α j) ^ (cnRootVec β j)`. -/
theorem cnRootChar_eq_prod_zpow {n : ℕ} (α : Fin n → ℂ) (β : CnPosRoot n) :
    cnRootChar α β = ∏ j : Fin n, (α j) ^ (cnRootVec β j) := by
  cases β with
  | diffRoot p =>
    unfold cnRootChar cnRootVec
    rw [prod_zpow_two_single α (ne_of_lt (mem_upperPairs.mp p.2)), zpow_one, zpow_neg_one]
  | sumRoot p =>
    unfold cnRootChar cnRootVec
    rw [prod_zpow_two_single α (ne_of_lt (mem_upperPairs.mp p.2)), zpow_one, zpow_one]
  | longRoot i =>
    unfold cnRootChar cnRootVec
    rw [prod_zpow_piSingle]
    norm_cast
    exact (sq (α i)).symm

/-- Abelian height bound `cnSiegelHeight β ≤ 1` (`m = 1`). -/
theorem cnSiegelHeight_le_one {n : ℕ} (β : CnPosRoot n) : cnSiegelHeight β ≤ 1 := by
  cases β with
  | diffRoot _ => simp
  | sumRoot _ => simp
  | longRoot _ => simp

/-- Equivalence `upperPairs n ≃ leviPosRoots (@cnSiegelHeight n)`. -/
def cnLeviEquiv (n : ℕ) : ↥(upperPairs n) ≃ ↥(leviPosRoots (@cnSiegelHeight n)) where
  toFun p := ⟨.diffRoot p, mem_leviPosRoots.mpr rfl⟩
  invFun
    | ⟨.diffRoot p, _⟩ => p
    | ⟨.sumRoot _, hr⟩ => absurd (mem_leviPosRoots.mp hr) (by simp)
    | ⟨.longRoot _, hr⟩ => absurd (mem_leviPosRoots.mp hr) (by simp)
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨p | p | i, hr⟩
    · rfl
    · exact absurd (mem_leviPosRoots.mp hr) (by simp)
    · exact absurd (mem_leviPosRoots.mp hr) (by simp)

/-- Bijection `upperEqPairs n ≃ adjointHeightRoots (@cnSiegelHeight n) 1`. -/
def cnHeightOneEquiv (n : ℕ) : ↥(upperEqPairs n) ≃ ↥(adjointHeightRoots (@cnSiegelHeight n) 1) where
  toFun p :=
    if hlt : p.1.1 < p.1.2 then
      ⟨.sumRoot ⟨p.1, mem_upperPairs.mpr hlt⟩, mem_adjointHeightRoots.mpr rfl⟩
    else
      ⟨.longRoot p.1.1, mem_adjointHeightRoots.mpr rfl⟩
  invFun
    | ⟨.sumRoot p, _⟩ => ⟨p.1, mem_upperEqPairs.mpr (le_of_lt (mem_upperPairs.mp p.2))⟩
    | ⟨.longRoot i, _⟩ => ⟨(i, i), mem_upperEqPairs.mpr le_rfl⟩
    | ⟨.diffRoot _, hr⟩ => absurd (mem_adjointHeightRoots.mp hr) (by simp)
  left_inv p := by
    by_cases hlt : p.1.1 < p.1.2
    · simp [hlt]
    · have heq : p.1.1 = p.1.2 := le_antisymm (mem_upperEqPairs.mp p.2) (not_lt.mp hlt)
      simp only [hlt, ↓reduceDIte]
      ext1
      dsimp
      exact Prod.ext rfl heq
  right_inv r := by
    rcases r with ⟨p | p | i, hr⟩
    · exact absurd (mem_adjointHeightRoots.mp hr) (by simp)
    · simp [mem_upperPairs.mp p.2]
    · simp

/-- Exact Levi positive-root count `#(leviPosRoots) = n * (n - 1) / 2` in type `C_n`. -/
theorem card_cn_leviPosRoots (n : ℕ) : (leviPosRoots (@cnSiegelHeight n)).card = n * (n - 1) / 2 :=
  by rw [card_finset_of_equiv (cnLeviEquiv n), Fintype.card_coe, card_upperPairs]

/-- Exact height-`1` root count `#(adjointHeightRoots 1) = n * (n + 1) / 2` in type `C_n`. -/
theorem card_cn_adjointHeightRoots_one (n : ℕ) :
    (adjointHeightRoots (@cnSiegelHeight n) 1).card = n * (n + 1) / 2 := by
  rw [card_finset_of_equiv (cnHeightOneEquiv n), Fintype.card_coe, card_upperEqPairs]

/-- Vanishing `#(adjointHeightRoots 2) = 0` in type `C_n`. -/
theorem card_cn_adjointHeightRoots_two (n : ℕ) :
    (adjointHeightRoots (@cnSiegelHeight n) 2).card = 0 := by
  rw [adjointHeightRoots_eq_empty_of_gt (@cnSiegelHeight_le_one n) (by decide)]
  rfl

/-- Exact total unipotent root count `#(unipotentPosRoots) = n * (n + 1) / 2` in type `C_n`. -/
theorem card_cn_unipotentPosRoots (n : ℕ) :
    (unipotentPosRoots (@cnSiegelHeight n)).card = n * (n + 1) / 2 := by
  rw [card_unipotentPosRoots_eq_sum_Icc (@cnSiegelHeight_le_one n)]
  simp [card_cn_adjointHeightRoots_one]

/-- In type `C_n`, the `j = 1` adjoint $L$-factor equals `symmetricSquareLFactor q α w`. -/
theorem cn_unramifiedAdjointLFactor_one {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor (@cnSiegelHeight n) 1 q (cnRootChar α) w =
      symmetricSquareLFactor q α w := by
  unfold unramifiedAdjointLFactor symmetricSquareLFactor
  congr 1
  rw [prod_finset_of_equiv (cnHeightOneEquiv n)]
  rw [← (upperEqPairs n).prod_coe_sort (fun p ↦ 1 - α p.1 * α p.2 * q ^ (-w))]
  refine Finset.prod_congr rfl ?_
  intro p _
  unfold cnHeightOneEquiv
  dsimp
  by_cases hlt : p.1.1 < p.1.2
  · simp [hlt, cnRootChar]
  · have heq : p.1.1 = p.1.2 := le_antisymm (mem_upperEqPairs.mp p.2) (not_lt.mp hlt)
    simp [cnRootChar, ← heq]

/-- **Siegel-Type Factorization for $\mathrm{SO}_{2n+1}$** (dual type `C_n`). -/
theorem cn_siegel_gindikinKarpelevichRatio_eq {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (s : ℂ) :
    gindikinKarpelevichRatio (@cnSiegelHeight n) q (cnRootChar α) s =
      symmetricSquareLFactor q α s / symmetricSquareLFactor q α (s + 1) := by
  rw [gindikinKarpelevichRatio_eq_prod_adjointLFactor (@cnSiegelHeight_le_one n)]
  simp only [Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, one_mul]
  rw [cn_unramifiedAdjointLFactor_one, cn_unramifiedAdjointLFactor_one, add_comm 1 s]

/-- Tensor-square Euler-factor decomposition `L(w, Sym²) * L(w, ∧²) = L(w, std × std)`. -/
theorem symmetricSquareLFactor_mul_exteriorSquareLFactor {n : ℕ} (q : ℂ) (α : Fin n → ℂ)
    (w : ℂ) :
    symmetricSquareLFactor q α w * exteriorSquareLFactor q α w =
      rankinSelbergLFactor q α (fun i ↦ (α i)⁻¹) w := by
  unfold symmetricSquareLFactor exteriorSquareLFactor rankinSelbergLFactor
  rw [← mul_inv]
  congr 1
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  have hdisj : Disjoint (upperEqPairs n) lower := by
    rw [Finset.disjoint_left]
    intro p hle hlt
    exact not_lt_of_ge (mem_upperEqPairs.mp hle) ((Finset.mem_filter_univ p).mp hlt)
  have hunion : upperEqPairs n ∪ lower = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_upperEqPairs, Finset.mem_filter_univ, Finset.mem_univ,
      iff_true, lower]
    exact le_or_gt p.1 p.2
  have hswap :
      (∏ p ∈ upperPairs n, (1 - α p.1 * α p.2 * q ^ (-w))) =
        ∏ p ∈ lower, (1 - α p.1 * α p.2 * q ^ (-w)) := by
    refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter_univ (p.2, p.1)).mpr (mem_upperPairs.mp hp)
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro p hp
      exact ⟨(p.2, p.1), mem_upperPairs.mpr ((Finset.mem_filter_univ p).mp hp), rfl⟩
    · intro p _
      dsimp
      ring
  rw [hswap, ← Finset.prod_union hdisj, hunion, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro i _
  refine Finset.prod_congr rfl ?_
  intro k _
  rw [inv_inv]

/-- **Langlands–Shahidi $B_n$–$C_n$ Duality Contrast Theorem**. -/
theorem bn_cn_duality_contrast (n : ℕ) :
    (leviPosRoots (@bnSiegelHeight n)).card = (leviPosRoots (@cnSiegelHeight n)).card ∧
      (unipotentPosRoots (@bnSiegelHeight n)).card =
        (unipotentPosRoots (@cnSiegelHeight n)).card ∧
      (adjointHeightRoots (@bnSiegelHeight n) 1).card = n ∧
      (adjointHeightRoots (@bnSiegelHeight n) 2).card = n * (n - 1) / 2 ∧
      (adjointHeightRoots (@cnSiegelHeight n) 1).card = n * (n + 1) / 2 ∧
      (adjointHeightRoots (@cnSiegelHeight n) 2).card = 0 :=
  ⟨by rw [card_bn_leviPosRoots, card_cn_leviPosRoots],
    by rw [card_bn_unipotentPosRoots, card_cn_unipotentPosRoots],
    card_bn_adjointHeightRoots_one n,
    card_bn_adjointHeightRoots_two n,
    card_cn_adjointHeightRoots_one n,
    card_cn_adjointHeightRoots_two n⟩

end CnSiegelParabolic

/-! ### 6. Case 3B: Exceptional group $G_2$ maximal parabolics ($4 + 1 = 5$ and $2 + 1 + 2 = 5$) -/

section G2Parabolics

/-- The six positive roots of `G_2` in its simple-root basis `(β₁, β₂)` (`β₁` short, `β₂` long). -/
inductive G2PosRoot : Type
  | shortSimple : G2PosRoot
  | longSimple : G2PosRoot
  | shortSum : G2PosRoot
  | shortTwoOne : G2PosRoot
  | longThreeOne : G2PosRoot
  | longThreeTwo : G2PosRoot
  deriving DecidableEq

instance instFintypeG2PosRoot : Fintype G2PosRoot where
  elems := {.shortSimple, .longSimple, .shortSum, .shortTwoOne, .longThreeOne, .longThreeTwo}
  complete
    | .shortSimple => by decide
    | .longSimple => by decide
    | .shortSum => by decide
    | .shortTwoOne => by decide
    | .longThreeOne => by decide
    | .longThreeTwo => by decide

/-- Parabolic height on `G2PosRoot` for the short-root maximal parabolic `P₁` of `G₂`. -/
def g2ShortParabolicHeight : G2PosRoot → ℕ
  | .shortSimple => 0
  | .longSimple => 1
  | .shortSum => 1
  | .shortTwoOne => 1
  | .longThreeOne => 1
  | .longThreeTwo => 2

/-- Parabolic height on `G2PosRoot` for the long-root maximal parabolic `P₂` of `G₂` (`m = 3`). -/
def g2LongParabolicHeight : G2PosRoot → ℕ
  | .longSimple => 0
  | .shortSimple => 1
  | .shortSum => 1
  | .shortTwoOne => 2
  | .longThreeOne => 3
  | .longThreeTwo => 3

/-- Unimodular `GL₂` character-lattice coordinates `Fin 2 → ℤ` of `G2PosRoot`. -/
def g2WeightVec : G2PosRoot → Fin 2 → ℤ
  | .shortSimple => ![1, -1]
  | .longSimple => ![-1, 2]
  | .shortSum => ![0, 1]
  | .shortTwoOne => ![1, 0]
  | .longThreeOne => ![2, -1]
  | .longThreeTwo => ![1, 1]

/-- Algebraic torus character evaluation on `G2PosRoot` at `α : Fin 2 → ℂ`. -/
noncomputable def g2RootChar (α : Fin 2 → ℂ) (β : G2PosRoot) : ℂ :=
  ∏ j : Fin 2, (α j) ^ (g2WeightVec β j)

/-- Twisted symmetric-cube Euler factor `L(w, π, Sym³ std₂ ⊗ det⁻¹)` for `GL₂`. -/
noncomputable def twistedSymCubeLFactor (q : ℂ) (α : Fin 2 → ℂ) (w : ℂ) : ℂ :=
  ((1 - (α 0)⁻¹ * (α 1) ^ 2 * q ^ (-w)) * (1 - α 1 * q ^ (-w)) *
    (1 - α 0 * q ^ (-w)) * (1 - (α 0) ^ 2 * (α 1)⁻¹ * q ^ (-w)))⁻¹

/-- Determinant Euler factor `L(w, ω_π) = (1 - α₀ α₁ q^{-w})⁻¹` for `GL₂`. -/
noncomputable def detTwoLFactor (q : ℂ) (α : Fin 2 → ℂ) (w : ℂ) : ℂ :=
  (1 - α 0 * α 1 * q ^ (-w))⁻¹

/-- Height bound `g2ShortParabolicHeight ≤ 2`. -/
theorem g2ShortParabolicHeight_le_two : ∀ β : G2PosRoot, g2ShortParabolicHeight β ≤ 2 := by
  decide

/-- Exact root counts `1, 4, 1, 5` for `P₁` of `G₂`. -/
theorem card_g2Short_root_pieces :
    (leviPosRoots g2ShortParabolicHeight).card = 1 ∧
      (adjointHeightRoots g2ShortParabolicHeight 1).card = 4 ∧
      (adjointHeightRoots g2ShortParabolicHeight 2).card = 1 ∧
      (unipotentPosRoots g2ShortParabolicHeight).card = 5 := by
  decide

/-- Homogeneous symmetric-cube product form of `twistedSymCubeLFactor` when `α 0, α 1 ≠ 0`. -/
theorem twistedSymCubeLFactor_eq_prod_fin_four (q : ℂ) {α : Fin 2 → ℂ} (hα₀ : α 0 ≠ 0)
    (hα₁ : α 1 ≠ 0) (w : ℂ) :
    twistedSymCubeLFactor q α w =
      (∏ k : Fin 4, (1 - (α 0) ^ k.1 * (α 1) ^ (3 - k.1) * (α 0 * α 1)⁻¹ * q ^ (-w)))⁻¹ := by
  unfold twistedSymCubeLFactor
  congr 1
  rw [Fin.prod_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, pow_zero, pow_one]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  field_simp [hα₀, hα₁]
  ring

/-- On `P₁` of `G₂`, the `j = 1` adjoint $L$-factor equals `twistedSymCubeLFactor q α w`. -/
theorem g2_shortParabolic_unramifiedAdjointLFactor_one (q : ℂ) (α : Fin 2 → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor g2ShortParabolicHeight 1 q (g2RootChar α) w =
      twistedSymCubeLFactor q α w := by
  unfold unramifiedAdjointLFactor twistedSymCubeLFactor
  have hset :
      adjointHeightRoots g2ShortParabolicHeight 1 =
        {.longSimple, .shortSum, .shortTwoOne, .longThreeOne} := by decide
  congr 1
  rw [hset]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  unfold g2RootChar g2WeightVec
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg_one,
    zpow_zero, zpow_one, one_mul, mul_one]
  have hz2 : ∀ z : ℂ, z ^ (2 : ℤ) = z ^ 2 := fun z ↦ zpow_natCast z 2
  rw [hz2, hz2]
  ring

/-- On `P₁` of `G₂`, the `j = 2` adjoint $L$-factor equals `detTwoLFactor q α w`. -/
theorem g2_shortParabolic_unramifiedAdjointLFactor_two (q : ℂ) (α : Fin 2 → ℂ) (w : ℂ) :
    unramifiedAdjointLFactor g2ShortParabolicHeight 2 q (g2RootChar α) w =
      detTwoLFactor q α w := by
  unfold unramifiedAdjointLFactor detTwoLFactor
  have hset : adjointHeightRoots g2ShortParabolicHeight 2 = {.longThreeTwo} := by decide
  congr 1
  rw [hset, Finset.prod_singleton]
  unfold g2RootChar g2WeightVec
  simp [Fin.prod_univ_two]

/-- **Shahidi's $G_2$ Short-Root Parabolic Factorization** (`4 + 1 = 5` roots). -/
theorem g2_shortParabolic_gindikinKarpelevichRatio_eq (q : ℂ) (α : Fin 2 → ℂ) (s : ℂ) :
    gindikinKarpelevichRatio g2ShortParabolicHeight q (g2RootChar α) s =
      (twistedSymCubeLFactor q α s / twistedSymCubeLFactor q α (s + 1)) *
        (detTwoLFactor q α (2 * s) / detTwoLFactor q α (2 * s + 1)) := by
  rw [gindikinKarpelevichRatio_eq_prod_adjointLFactor g2ShortParabolicHeight_le_two]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide)]
  rw [g2_shortParabolic_unramifiedAdjointLFactor_one]
  rw [g2_shortParabolic_unramifiedAdjointLFactor_one]
  rw [g2_shortParabolic_unramifiedAdjointLFactor_two]
  rw [g2_shortParabolic_unramifiedAdjointLFactor_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, add_comm (1 : ℂ)]

/-- Height bound `g2LongParabolicHeight ≤ 3` (`m = 3`). -/
theorem g2LongParabolicHeight_le_three : ∀ β : G2PosRoot, g2LongParabolicHeight β ≤ 3 := by
  decide

/-- Exact root counts `1, 2, 1, 2, 5` for `P₂` of `G₂`. -/
theorem card_g2Long_root_pieces :
    (leviPosRoots g2LongParabolicHeight).card = 1 ∧
      (adjointHeightRoots g2LongParabolicHeight 1).card = 2 ∧
      (adjointHeightRoots g2LongParabolicHeight 2).card = 1 ∧
      (adjointHeightRoots g2LongParabolicHeight 3).card = 2 ∧
      (unipotentPosRoots g2LongParabolicHeight).card = 5 := by
  decide

/-- Three-step (`m = 3`) Shahidi adjoint $L$-factor decomposition for `P₂` of `G₂`. -/
theorem g2_longParabolic_gindikinKarpelevichRatio_eq (q : ℂ) (χ : G2PosRoot → ℂ) (s : ℂ) :
    gindikinKarpelevichRatio g2LongParabolicHeight q χ s =
      (unramifiedAdjointLFactor g2LongParabolicHeight 1 q χ s /
          unramifiedAdjointLFactor g2LongParabolicHeight 1 q χ (s + 1)) *
        (unramifiedAdjointLFactor g2LongParabolicHeight 2 q χ (2 * s) /
          unramifiedAdjointLFactor g2LongParabolicHeight 2 q χ (2 * s + 1)) *
        (unramifiedAdjointLFactor g2LongParabolicHeight 3 q χ (3 * s) /
          unramifiedAdjointLFactor g2LongParabolicHeight 3 q χ (3 * s + 1)) := by
  rw [gindikinKarpelevichRatio_eq_prod_adjointLFactor g2LongParabolicHeight_le_three]
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, add_comm (1 : ℂ), mul_assoc]

end G2Parabolics

/-! ### 7. $\mathrm{Sp}_4$ truncation sharpness and unconditional concrete witnesses -/

section SharpnessAndWitnesses

/-- Explicit single-root quotient formula for the `j = 2` exterior-square ratio of `Sp₄`. -/
theorem spFour_exteriorSquareRatio_eq (q : ℂ) (α : Fin 2 → ℂ) (s : ℂ) :
    exteriorSquareLFactor q α (2 * s) / exteriorSquareLFactor q α (2 * s + 1) =
      (1 - α 0 * α 1 * q ^ (-(2 * s + 1))) / (1 - α 0 * α 1 * q ^ (-2 * s)) := by
  unfold exteriorSquareLFactor
  rw [inv_div_inv]
  have hup : upperPairs 2 = {(0, 1)} := by decide
  rw [hup, Finset.prod_singleton, Finset.prod_singleton]
  have hexp : -(2 * s) = -2 * s := by ring
  rw [hexp]

/-- **Sharpness of the `j = 2` Exterior-Square Factor for $\mathrm{Sp}_4$**. -/
theorem spFour_exteriorSquareRatio_ne_one {q : ℝ} (hq : 1 < q) {α : Fin 2 → ℂ}
    (hα : α 0 * α 1 ≠ 0) (s : ℂ) :
    exteriorSquareLFactor (q : ℂ) α (2 * s) /
        exteriorSquareLFactor (q : ℂ) α (2 * s + 1) ≠ 1 := by
  rw [spFour_exteriorSquareRatio_eq]
  intro heq
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hq))
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hq)
  have hden : 1 - α 0 * α 1 * (q : ℂ) ^ (-2 * s) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at heq
    exact zero_ne_one heq
  rw [div_eq_one_iff_eq hden] at heq
  have hpow : (q : ℂ) ^ (-(2 * s + 1)) = (q : ℂ) ^ (-2 * s) * (q : ℂ)⁻¹ := by
    rw [show -(2 * s + 1) = -2 * s + (-1 : ℂ) by ring]
    rw [Complex.cpow_add _ _ hq0, Complex.cpow_neg_one]
  rw [hpow] at heq
  have hdiff : (α 0 * α 1) * (q : ℂ) ^ (-2 * s) * (1 - (q : ℂ)⁻¹) = 0 := by
    linear_combination heq
  have hu : (q : ℂ) ^ (-2 * s) ≠ 0 := by
    intro hz
    exact hq0 ((Complex.cpow_eq_zero_iff (q : ℂ) (-2 * s)).mp hz).1
  have hqinv : 1 - (q : ℂ)⁻¹ ≠ 0 := by
    intro hz
    exact hq1 (inv_eq_one.mp (sub_eq_zero.mp hz).symm)
  exact mul_ne_zero (mul_ne_zero hα hu) hqinv hdiff

/-- **$\mathrm{Sp}_4$ Truncation Sharpness Theorem**. -/
theorem spFour_siegelRatio_ne_heightOneRatio {q : ℝ} (hq : 1 < q) {α : Fin 2 → ℂ}
    (hα : α 0 * α 1 ≠ 0) {s : ℂ}
    (hstd0 : ∀ i : Fin 2, 1 - α i * (q : ℂ) ^ (-s) ≠ 0)
    (hstd1 : ∀ i : Fin 2, 1 - α i * (q : ℂ) ^ (-(s + 1)) ≠ 0) :
    gindikinKarpelevichRatio (@bnSiegelHeight 2) (q : ℂ) (bnRootChar α) s ≠
      unramifiedAdjointLFactor (@bnSiegelHeight 2) 1 (q : ℂ) (bnRootChar α) s /
        unramifiedAdjointLFactor (@bnSiegelHeight 2) 1 (q : ℂ) (bnRootChar α) (1 + s) := by
  rw [bn_siegel_gindikinKarpelevichRatio_eq]
  rw [bn_unramifiedAdjointLFactor_one, bn_unramifiedAdjointLFactor_one, add_comm 1 s]
  have hR1 : standardLFactor (q : ℂ) α s / standardLFactor (q : ℂ) α (s + 1) ≠ 0 := by
    unfold standardLFactor
    rw [inv_div_inv]
    exact div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hstd1 i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hstd0 i))
  intro heq
  have hmul :
      (standardLFactor (q : ℂ) α s / standardLFactor (q : ℂ) α (s + 1)) *
        (exteriorSquareLFactor (q : ℂ) α (2 * s) /
          exteriorSquareLFactor (q : ℂ) α (2 * s + 1) - 1) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact hR1 h0
  · exact spFour_exteriorSquareRatio_ne_one hq hα s (sub_eq_zero.mp h1)

/-- Concrete rational evaluations `21 / 8`, `9 / 4`, `27 / 8` at `(q, α, s) = (2, ![1, 1], 1)`. -/
theorem spFour_siegelRatio_eval_two_one :
    gindikinKarpelevichRatio (@bnSiegelHeight 2) 2 (bnRootChar ![1, 1]) 1 = 21 / 8 ∧
      standardLFactor 2 ![1, 1] 1 / standardLFactor 2 ![1, 1] (1 + 1) = 9 / 4 ∧
      gindikinKarpelevichRatio (@cnSiegelHeight 2) 2 (cnRootChar ![1, 1]) 1 = 27 / 8 := by
  have hp1 : (2 : ℂ) ^ (-(1 : ℂ)) = 1 / 2 := by
    rw [Complex.cpow_neg_one]
    norm_num
  have hp2 : (2 : ℂ) ^ (-(2 : ℂ)) = 1 / 4 := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  have hp3 : (2 : ℂ) ^ (-(3 : ℂ)) = 1 / 8 := by
    rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  have hstd : standardLFactor 2 ![1, 1] 1 / standardLFactor 2 ![1, 1] (1 + 1) = 9 / 4 := by
    unfold standardLFactor
    rw [inv_div_inv, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [show (1 : ℂ) + 1 = 2 by norm_num, hp1, hp2]
    norm_num
  have hext :
      exteriorSquareLFactor 2 ![1, 1] (2 * 1) /
          exteriorSquareLFactor 2 ![1, 1] (2 * 1 + 1) = 7 / 6 := by
    rw [spFour_exteriorSquareRatio_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [show -((2 : ℂ) * 1 + 1) = -(3 : ℂ) by norm_num]
    rw [show -(2 : ℂ) * 1 = -(2 : ℂ) by norm_num, hp2, hp3]
    norm_num
  refine ⟨?_, hstd, ?_⟩
  · rw [bn_siegel_gindikinKarpelevichRatio_eq, hstd, hext]
    norm_num
  · rw [cn_siegel_gindikinKarpelevichRatio_eq]
    unfold symmetricSquareLFactor
    rw [inv_div_inv]
    have hueq : upperEqPairs 2 = {(0, 0), (0, 1), (1, 1)} := by decide
    rw [hueq, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [show (1 : ℂ) + 1 = 2 by norm_num, hp1, hp2]
    norm_num

/-- Unconditional negation of the `m = 1` truncation equality for `Sp₄`. -/
theorem not_forall_spFour_siegelRatio_eq_heightOne :
    ¬ ∀ (q : ℝ) (α : Fin 2 → ℂ) (s : ℂ),
        1 < q →
        α 0 * α 1 ≠ 0 →
        gindikinKarpelevichRatio (@bnSiegelHeight 2) (q : ℂ) (bnRootChar α) s =
          unramifiedAdjointLFactor (@bnSiegelHeight 2) 1 (q : ℂ) (bnRootChar α) s /
            unramifiedAdjointLFactor (@bnSiegelHeight 2) 1 (q : ℂ) (bnRootChar α) (1 + s) := by
  intro hall
  have hinst := hall 2 ![1, 1] 1 (by norm_num) (by simp)
  rw [bn_unramifiedAdjointLFactor_one, bn_unramifiedAdjointLFactor_one] at hinst
  push_cast at hinst
  rw [spFour_siegelRatio_eval_two_one.1, spFour_siegelRatio_eval_two_one.2.1] at hinst
  norm_num at hinst

/-- Unconditional joint non-vacuity and duality-separation witness for `Sp₄` (`B₂`) vs `SO₅`
(`C₂`). -/
theorem exists_spFour_bn_cn_distinct_witness :
    ∃ (q : ℝ) (α : Fin 2 → ℂ) (s : ℂ),
      1 < q ∧
      α 0 * α 1 ≠ 0 ∧
      gindikinKarpelevichRatio (@bnSiegelHeight 2) (q : ℂ) (bnRootChar α) s ≠ 0 ∧
      gindikinKarpelevichRatio (@bnSiegelHeight 2) (q : ℂ) (bnRootChar α) s ≠
        standardLFactor (q : ℂ) α s / standardLFactor (q : ℂ) α (s + 1) ∧
      gindikinKarpelevichRatio (@bnSiegelHeight 2) (q : ℂ) (bnRootChar α) s ≠
        gindikinKarpelevichRatio (@cnSiegelHeight 2) (q : ℂ) (cnRootChar α) s := by
  refine ⟨2, ![1, 1], 1, by norm_num, by simp, ?_, ?_, ?_⟩
  · push_cast
    rw [spFour_siegelRatio_eval_two_one.1]
    norm_num
  · push_cast
    rw [spFour_siegelRatio_eval_two_one.1, spFour_siegelRatio_eval_two_one.2.1]
    norm_num
  · push_cast
    rw [spFour_siegelRatio_eval_two_one.1, spFour_siegelRatio_eval_two_one.2.2]
    norm_num

end SharpnessAndWitnesses

end AutomorphicForm.LanglandsShahidi.AdjointRoots

end
