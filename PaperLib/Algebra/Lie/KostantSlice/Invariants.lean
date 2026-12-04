module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Algebra.Lie.KostantSlice.InvariantsBase
public import PaperLib.Algebra.Lie.KostantSlice.StationaryDS
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Sl2.Killing
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Jacobian
import TauCeti.RepresentationTheory.SymmetricAlgebra.Jacobian

/-!
# The Chevalley--Kostant Isomorphism and Shifted Residue Equivalence

Building on `PaperLib.Algebra.Lie.KostantSlice.InvariantsBase` and
`PaperLib.Algebra.Lie.KostantSlice.StationaryDS`, this module establishes the complete
Chevalley--Kostant isomorphism (`\label{thm:kostant-isomorphism}` parts (1)--(5)) and the concrete
type `A₁` (`sl₂`) non-vacuity witness (`\label{ex:kostant-sl2}`):

1. **Abstract Chevalley--Kostant isomorphism**: for any polynomial map `c : ι → MvPolynomial ι K`
   satisfying `F_a(c(x)) = (-1)^{d_a} I_a(x + ρ^∨)`, the shifted Kostant weights `{e_j + 1}` and
   Chevalley degrees `{d_a}` coincide as multisets, `F = b.kostantSlicePoly` admits an explicit
   two-sided polynomial composition inverse, and `c(x) = c(y)` iff `I_a(x + ρ^∨) = I_a(y + ρ^∨)`.
2. **Instantiation on stationary Drinfeld--Sokolov coordinates**
   (`\label{thm:kostant-isomorphism}`):
   proves `F_a(c(x)) = (-1)^{d_a} I_a(x + ρ^∨)` for `c_a(x) = b.stationaryDSCoord a x` and
   `b.stationaryDSCoordPoly`, yielding the unconditional multiset equality
   `{b.kostantExponent j + 1} = {b.chevalleyDegree a}`, polynomial invertibility and bijectivity
   of `b.kostantSlicePoly`, and the three-way shifted residue equivalence
   `(∀ a, b.stationaryDSCoord a x = b.stationaryDSCoord a y) ↔
    (∀ a, b.chevalleyEval a (x + ρ^∨) = b.chevalleyEval a (y + ρ^∨)) ↔
    ∃ w ∈ W, y + ρ^∨ = w • (x + ρ^∨)`.
3. **Type `A₁` (`sl₂`) witness**: `TauCeti.slTwoKostantBasis` and
   `TauCeti.slTwo_kostant_isomorphism_witness`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace LieAlgebra.Basis

universe u v w

/-! ### Section 1: Abstract Chevalley--Kostant isomorphism -/

section KostantIsomorphism

private theorem le_weightedTotalDegree_of_pderiv_ne_zero
    {R σ : Type*} [CommSemiring R] {w : σ → ℕ} {j : σ} {p : MvPolynomial σ R}
    (h : MvPolynomial.pderiv j p ≠ 0) : w j ≤ p.weightedTotalDegree w := by
  classical
  obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty).mpr h
  have hm' := MvPolynomial.mem_support_iff.mp hm; rw [MvPolynomial.coeff_pderiv] at hm'
  have hle := MvPolynomial.le_weightedTotalDegree w
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'))
  rw [map_add, Finsupp.weight_single, one_smul] at hle; omega

private theorem apply_eq_zero_of_mem_support_of_lt_weight
    {R σ : Type*} [CommSemiring R] {w : σ → ℕ} {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.weightedTotalDegree w ≤ d) {m : σ →₀ ℕ} (hm : m ∈ p.support) {j : σ}
    (hj : d < w j) : m j = 0 := by
  by_contra hmj
  have h1 : 1 ≤ m j := Nat.pos_of_ne_zero hmj
  have hle1 : m j • w j ≤ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.single_le_sum (f := fun a ↦ m a • w a) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hmj)
  rw [smul_eq_mul] at hle1
  have hle2 := (MvPolynomial.le_weightedTotalDegree w hm).trans hp; nlinarith

private theorem eq_single_one_of_mem_support_of_weight_eq
    {R σ : Type*} [CommSemiring R] {w : σ → ℕ} (hw2 : ∀ k, 2 ≤ w k)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.weightedTotalDegree w ≤ d)
    {m : σ →₀ ℕ} (hm : m ∈ p.support) {j : σ} (hdj : w j = d) (hmj : m j ≠ 0) :
    m = Finsupp.single j 1 := by
  classical
  have hle_wt : Finsupp.weight w m ≤ d := (MvPolynomial.le_weightedTotalDegree w hm).trans hp
  have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
  have hmj1 : m j = 1 := by
    by_contra hne1; have hge2 : 2 ≤ m j := by omega
    have h1 : m j • w j ≤ Finsupp.weight w m := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun a ↦ m a • w a) (fun _ _ ↦ Nat.zero_le _) hj_mem
    rw [smul_eq_mul] at h1; have := hw2 j; nlinarith
  ext k; rcases eq_or_ne k j with rfl | hkj
  · simp [hmj1]
  · rw [Finsupp.single_eq_of_ne hkj]; by_contra hmk
    have hsum : m j • w j + m k • w k ≤ Finsupp.weight w m := by
      rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hj_mem]
      have hsub := Finset.single_le_sum (f := fun a ↦ m a • w a) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hkj, Finsupp.mem_support_iff.mpr hmk⟩)
      omega
    rw [smul_eq_mul, smul_eq_mul] at hsum
    have := hw2 k; have := Nat.pos_of_ne_zero hmk; nlinarith

private theorem nonsing_inv_eq_zero_of_block_diag
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (B : Matrix ι ι R)
    (hB : IsUnit B.det) (hdiag : ∀ i j, w i ≠ w j → B i j = 0) {i j : ι} (hij : w i ≠ w j) :
    B⁻¹ i j = 0 := by
  let P : Matrix ι ι R := Matrix.diagonal fun k ↦ if w k = w j then 1 else 0
  have hcomm : P * B = B * P := by
    ext a c; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases eq_or_ne (w a) (w c) with h | h <;> simp [h, hdiag a c, mul_comm]
  have hinv_comm : B⁻¹ * P = P * B⁻¹ := by
    calc B⁻¹ * P = B⁻¹ * P * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hB, mul_one]
      _ = B⁻¹ * (P * B) * B⁻¹ := by simp only [mul_assoc]
      _ = (B⁻¹ * B) * P * B⁻¹ := by rw [hcomm]; simp only [mul_assoc]
      _ = P * B⁻¹ := by rw [Matrix.nonsing_inv_mul _ hB, one_mul]
  have hentry := congrFun (congrFun hinv_comm i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry; simpa [P, hij] using hentry

private theorem aeval_eq_of_support_apply_eq
    {R σ A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {f g : σ → A} {p : MvPolynomial σ R} (h : ∀ m ∈ p.support, ∀ k, m k ≠ 0 → f k = g k) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]; congr 1
  exact Finset.prod_congr rfl fun k hk ↦
    congrArg (· ^ m k) (h m hm k (Finsupp.mem_support_iff.mp hk))

private theorem sum_C_mul_sum_C_mul {R ι : Type*} [CommRing R] [Fintype ι]
    (A B : Matrix ι ι R) (v : ι → MvPolynomial ι R) (i : ι) :
    ∑ l : ι, MvPolynomial.C (A i l) * (∑ j : ι, MvPolynomial.C (B l j) * v j) =
      ∑ j : ι, MvPolynomial.C ((A * B) i j) * v j := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, map_sum, Finset.sum_mul]

private theorem exists_triangular_poly_inverse
    {K ι : Type*} [CommRing K] [Finite ι] (w : ι → ℕ) (H_poly R_poly : ι → MvPolynomial ι K)
    (hH : ∀ i, H_poly i = MvPolynomial.X i + R_poly i)
    (hR : ∀ i, ∀ m ∈ (R_poly i).support, ∀ k, m k ≠ 0 → w k < w i) :
    ∃ K_inv : ι → MvPolynomial ι K,
      (∀ i, MvPolynomial.aeval K_inv (H_poly i) = MvPolynomial.X i) ∧
      (∀ i, MvPolynomial.aeval H_poly (K_inv i) = MvPolynomial.X i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let step : ℕ → (ι → MvPolynomial ι K) := fun n ↦
    Nat.recOn n (fun _ ↦ 0) (fun _ prev i ↦ MvPolynomial.X i - MvPolynomial.aeval prev (R_poly i))
  have hstab : ∀ (m : ℕ) (i : ι), w i < m → ∀ n, m ≤ n → step n i = step m i := by
    intro m; induction m with
    | zero => intro _ hi; omega
    | succ m ih =>
      intro i hi n hn; obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      change MvPolynomial.X i - MvPolynomial.aeval (step n') (R_poly i) =
        MvPolynomial.X i - MvPolynomial.aeval (step m) (R_poly i)
      exact congrArg _ <| aeval_eq_of_support_apply_eq fun u hu k huk ↦
        ih k (lt_of_lt_of_le (hR i u hu k huk) (by omega)) n' (by omega)
  let Wmax : ℕ := Finset.univ.sup w + 1
  let K_inv : ι → MvPolynomial ι K := step Wmax
  have hfp : ∀ i : ι, K_inv i = MvPolynomial.X i - MvPolynomial.aeval K_inv (R_poly i) := fun i ↦
    (hstab Wmax i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
      (Wmax + 1) (Nat.le_succ _)).symm
  refine ⟨K_inv, fun i ↦ by rw [hH i, map_add, MvPolynomial.aeval_X, hfp i, sub_add_cancel], ?_⟩
  suffices ∀ (m : ℕ) (i : ι), w i < m → MvPolynomial.aeval H_poly (K_inv i) = MvPolynomial.X i from
    fun i ↦ this Wmax i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  intro m; induction m with
  | zero => intro _ hi; omega
  | succ m ih =>
    intro i hi
    rw [hfp i, map_sub, MvPolynomial.aeval_X, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hR_id : MvPolynomial.aeval (fun k ↦ MvPolynomial.aeval H_poly (K_inv k)) (R_poly i) =
        R_poly i :=
      (aeval_eq_of_support_apply_eq fun u hu k huk ↦
        ih k (lt_of_lt_of_le (hR i u hu k huk) (by omega))).trans
        (MvPolynomial.aeval_X_left_apply _)
    rw [hR_id, hH i, add_sub_cancel_right]

variable {K : Type u} {L : Type v} {ι : Type w} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
  (b : LieAlgebra.Basis ι H)

/-- Given any polynomial Cartan-to-slice coordinate map `c : ι → MvPolynomial ι K` satisfying
`F_a(c(x)) = (-1)^{d_a} I_a(x + ρ^∨)` for all `x ∈ H`, there is a permutation `σ : Equiv.Perm ι`
matching `b.kostantSliceWeight (σ a) = b.chevalleyDegree a`, and the Jacobian determinant of `F`
is nonzero at some point `t₀`. -/
theorem exists_perm_kostantSliceWeight_eq_chevalleyDegree
    {c : ι → MvPolynomial ι K}
    (hc : ∀ (x : H) (a : ι),
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (c j))
        (b.kostantSlicePoly a) =
        (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot)) :
    (∃ σ : Equiv.Perm ι, ∀ a : ι, b.kostantSliceWeight (σ a) = b.chevalleyDegree a) ∧
      ∃ t₀ : ι → K,
        ∀ [DecidableEq ι], (TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀).det ≠ 0 := by
  let := b.isCartanSubalgebra; let := b.isTriangularizable; classical
  let P := IsKilling.rootSystem H
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Finite P.weylGroup.op := Finite.of_equiv P.weylGroup (Subgroup.equivOp P.weylGroup)
  let B := b.cartanBasis
  let Ipoly : ι → MvPolynomial ι K := fun a ↦
    SymmetricAlgebra.equivMvPolynomial B.dualBasis
      (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H))
  let ρvec : ι → K := B.equivFun b.principalCoroot
  let shiftSubst : ι → MvPolynomial ι K := fun i ↦ MvPolynomial.X i + MvPolynomial.C (ρvec i)
  let Ishift : ι → MvPolynomial ι K := fun a ↦ MvPolynomial.aeval shiftSubst (Ipoly a)
  have hIshift_eval : ∀ (v : ι → K) (a : ι), MvPolynomial.eval v (Ishift a) =
      b.chevalleyEval a (B.equivFun.symm v + b.principalCoroot) := fun v a ↦ by
    rw [b.chevalleyEval_def, B.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis,
      map_add, LinearEquiv.apply_symm_apply]
    change MvPolynomial.eval v (MvPolynomial.aeval shiftSubst (Ipoly a)) = _
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 2; ext i; simp [shiftSubst, ρvec]
  have hcomp_poly : ∀ a : ι, MvPolynomial.aeval c (b.kostantSlicePoly a) =
      MvPolynomial.C ((-1 : K) ^ b.chevalleyDegree a) * Ishift a := fun a ↦
    MvPolynomial.funext fun v ↦ by
      rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        MvPolynomial.aeval_eq_eval, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, MvPolynomial.aeval_eq_eval, hIshift_eval v a]
      have hcv := hc (B.equivFun.symm v) a
      rw [B.equivFun.apply_symm_apply v] at hcv
      simpa only [MvPolynomial.aeval_eq_eval] using hcv
  have hjac_symm := P.weylGroupCorootRep.dual.jacobian_ne_zero_of_surjective_aeval B.dualBasis
    b.bijective_aeval_chevalleyGenerator.2
  let Jpoly : MvPolynomial ι K := (Matrix.of fun a j : ι ↦ MvPolynomial.pderiv j (Ipoly a)).det
  have hJpoly_ne : Jpoly ≠ 0 := fun h0 ↦ hjac_symm <|
    (SymmetricAlgebra.equivMvPolynomial B.dualBasis).injective <| by
      rw [map_zero, SymmetricAlgebra.jacobian_def, AlgEquiv.map_det]
      have hmat : (SymmetricAlgebra.equivMvPolynomial B.dualBasis).mapMatrix
            (SymmetricAlgebra.jacobianMatrix B.dualBasis
              (fun a ↦ (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)))) =
          Matrix.of fun a j : ι ↦ MvPolynomial.pderiv j (Ipoly a) := by
        ext a j; simp [SymmetricAlgebra.jacobianMatrix_apply,
          SymmetricAlgebra.equivMvPolynomial_pderiv_coord, Ipoly]
      rw [hmat]; exact h0
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ι → K, MvPolynomial.eval u₀ Jpoly ≠ 0 := by
    by_contra! hall; exact hJpoly_ne (MvPolynomial.funext fun u ↦ by simpa using hall u)
  let v₀ : ι → K := u₀ - ρvec
  have hdet_Ishift : (TauCeti.jacobiMatrixAt Ishift v₀).det ≠ 0 := by
    have hmat : TauCeti.jacobiMatrixAt Ishift v₀ = TauCeti.jacobiMatrixAt Ipoly u₀ := by
      ext a j; rw [TauCeti.jacobiMatrixAt_apply, TauCeti.jacobiMatrixAt_apply]
      change MvPolynomial.eval v₀ (MvPolynomial.pderiv j (MvPolynomial.aeval shiftSubst _)) = _
      rw [MvPolynomial.pderiv_aeval, map_sum]
      have hp : ∀ k : ι, MvPolynomial.eval v₀ (MvPolynomial.pderiv j (shiftSubst k)) =
          if k = j then 1 else 0 := fun k ↦ by
        dsimp [shiftSubst]; rw [map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, add_zero,
          Pi.single_apply]; split_ifs <;> simp
      have hev : ∀ k : ι, MvPolynomial.eval v₀
          (MvPolynomial.aeval shiftSubst (MvPolynomial.pderiv k (Ipoly a))) =
          MvPolynomial.eval u₀ (MvPolynomial.pderiv k (Ipoly a)) := fun k ↦ by
        rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
          MvPolynomial.comp_aeval]
        congr 2; ext i; simp [shiftSubst, v₀]
      simp_rw [map_mul, hp, hev]; simp
    rw [hmat]
    have hdet_eval : MvPolynomial.eval u₀ Jpoly = (TauCeti.jacobiMatrixAt Ipoly u₀).det := by
      dsimp only [Jpoly]; rw [RingHom.map_det]; congr 1
      ext a j; simp [TauCeti.jacobiMatrixAt_apply]
    rwa [← hdet_eval]
  let t₀ : ι → K := fun j ↦ MvPolynomial.eval v₀ (c j)
  have hchain : TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀ * TauCeti.jacobiMatrixAt c v₀ =
      Matrix.diagonal (fun a ↦ (-1 : K) ^ b.chevalleyDegree a) *
        TauCeti.jacobiMatrixAt Ishift v₀ := by
    ext a j
    have hd := congrArg (fun p ↦ MvPolynomial.eval v₀ (MvPolynomial.pderiv j p)) (hcomp_poly a)
    rw [MvPolynomial.pderiv_aeval, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_C] at hd
    rw [Matrix.diagonal_mul, TauCeti.jacobiMatrixAt_apply, ← hd, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, TauCeti.jacobiMatrixAt_apply, TauCeti.jacobiMatrixAt_apply]; congr 1
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 2
  have hdet_rhs : (Matrix.diagonal (fun a ↦ (-1 : K) ^ b.chevalleyDegree a) *
      TauCeti.jacobiMatrixAt Ishift v₀).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (by norm_num))
      hdet_Ishift
  have hdet_F : (TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀).det ≠ 0 := fun h0 ↦
    hdet_rhs (by rw [← hchain, Matrix.det_mul, h0, zero_mul])
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : Equiv.Perm ι, ∀ a : ι,
      MvPolynomial.pderiv a (b.kostantSlicePoly (σ a)) ≠ 0 := by
    by_contra! hall; apply hdet_F; rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨a, ha⟩ := hall σ
    have h0 : ∏ x : ι, TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀ (σ x) x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [TauCeti.jacobiMatrixAt_apply, ha])
    rw [h0, smul_zero]
  let σ : Equiv.Perm ι := σ₀⁻¹
  have hle_wt : ∀ a : ι, b.kostantSliceWeight (σ a) ≤ b.chevalleyDegree a := fun a ↦
    (le_weightedTotalDegree_of_pderiv_ne_zero (by simpa [σ] using hσ₀ (σ a))).trans
      (b.weightedTotalDegree_kostantSlicePoly_le a)
  have hsum_eq : ∑ a : ι, b.kostantSliceWeight (σ a) = ∑ a : ι, b.chevalleyDegree a := by
    have hlhs : ∑ a : ι, b.kostantSliceWeight (σ a) = b.cardPosRoots + Fintype.card ι := by
      rw [Equiv.Perm.sum_comp σ Finset.univ _ (by simp)]
      simp only [kostantSliceWeight_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one, b.sum_kostantExponent_eq_card_posRoots]
    have hrhs : ∑ a : ι, b.chevalleyDegree a = b.cardPosRoots + Fintype.card ι := by
      have h1 : ∀ a : ι, b.chevalleyDegree a = (b.chevalleyDegree a - 1) + 1 := fun a ↦ by
        have := b.one_le_chevalleyDegree a; omega
      calc ∑ a : ι, b.chevalleyDegree a = ∑ a : ι, ((b.chevalleyDegree a - 1) + 1) :=
            Finset.sum_congr rfl fun a _ ↦ h1 a
        _ = (∑ a : ι, (b.chevalleyDegree a - 1)) + Fintype.card ι := by
            simp [Finset.sum_add_distrib]
        _ = b.cardPosRoots + Fintype.card ι := by rw [b.sum_chevalleyDegree_sub_one]
    exact hlhs.trans hrhs.symm
  refine ⟨⟨σ, fun a ↦ (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun x _ ↦ hle_wt x).mp
    hsum_eq a (Finset.mem_univ a)⟩, t₀, fun {_} ↦ ?_⟩
  convert hdet_F

/-- **Equality of multisets `{e_j + 1} = {d_a}`**: shifted Kostant exponents equal fundamental
Chevalley degrees as multisets. -/
theorem multiset_kostantSliceWeight_eq_chevalleyDegree {c : ι → MvPolynomial ι K}
    (hc : ∀ (x : H) (a : ι),
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (c j))
        (b.kostantSlicePoly a) =
        (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot)) :
    Finset.univ.val.map b.kostantSliceWeight = Finset.univ.val.map b.chevalleyDegree := by
  obtain ⟨⟨σ, hσ⟩, -⟩ := b.exists_perm_kostantSliceWeight_eq_chevalleyDegree hc
  have hfun : b.chevalleyDegree = b.kostantSliceWeight ∘ σ := funext fun a ↦ (hσ a).symm
  rw [hfun, ← Multiset.map_map]; congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv σ).symm

/-- **Triangular polynomial inverse of the Kostant slice map**: `b.kostantSlicePoly` admits an
explicit two-sided `MvPolynomial` composition inverse `G : ι → MvPolynomial ι K`. -/
theorem exists_aeval_inverse_kostantSlicePoly {c : ι → MvPolynomial ι K}
    (hc : ∀ (x : H) (a : ι),
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (c j))
        (b.kostantSlicePoly a) =
        (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot)) :
    ∃ G : ι → MvPolynomial ι K,
      (∀ a : ι, MvPolynomial.aeval G (b.kostantSlicePoly a) = MvPolynomial.X a) ∧
      (∀ j : ι, MvPolynomial.aeval b.kostantSlicePoly (G j) = MvPolynomial.X j) := by
  classical
  obtain ⟨⟨σ, hσ⟩, t₀, hdet_t₀⟩ := b.exists_perm_kostantSliceWeight_eq_chevalleyDegree hc
  let M : Matrix ι ι K := Matrix.of fun a j ↦
    if b.kostantSliceWeight j = b.chevalleyDegree a then
      (b.kostantSlicePoly a).coeff (Finsupp.single j 1)
    else 0
  let Lpart : ι → MvPolynomial ι K := fun a ↦ ∑ j : ι, MvPolynomial.C (M a j) * MvPolynomial.X j
  let Qpart : ι → MvPolynomial ι K := fun a ↦ b.kostantSlicePoly a - Lpart a
  have hQ_supp : ∀ (a : ι), ∀ m ∈ (Qpart a).support, ∀ k : ι,
      m k ≠ 0 → b.kostantSliceWeight k < b.chevalleyDegree a := by
    intro a m hm k hmk; by_contra! hge
    have hcoeff_ne := MvPolynomial.mem_support_iff.mp hm
    have hL_coeff : (Lpart a).coeff m =
        ∑ j : ι, M a j * (if Finsupp.single j 1 = m then 1 else 0) := by
      dsimp only [Lpart]; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hL_of_F0 : (b.kostantSlicePoly a).coeff m = 0 → (Lpart a).coeff m = 0 := fun hF0 ↦ by
      rw [hL_coeff]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hms
      · subst hms
        have hkj : k = j := by
          by_contra hne; exact hmk (Finsupp.single_eq_of_ne (show k ≠ j from hne))
        subst hkj; simp only [M, Matrix.of_apply, hF0, ite_self, zero_mul]
      · ring
    rcases lt_or_eq_of_le hge with hgt | heq
    · have hF0 : (b.kostantSlicePoly a).coeff m = 0 := by
        by_contra hFne
        exact hmk (apply_eq_zero_of_mem_support_of_lt_weight
          (b.weightedTotalDegree_kostantSlicePoly_le a) (MvPolynomial.mem_support_iff.mpr hFne) hgt)
      exact hcoeff_ne (by simp [Qpart, hF0, hL_of_F0 hF0])
    · by_cases hmF : m ∈ (b.kostantSlicePoly a).support
      · have hms := eq_single_one_of_mem_support_of_weight_eq b.two_le_kostantSliceWeight
          (b.weightedTotalDegree_kostantSlicePoly_le a) hmF heq.symm hmk
        subst hms
        have hLk : (Lpart a).coeff (Finsupp.single k 1) =
            (b.kostantSlicePoly a).coeff (Finsupp.single k 1) := by
          rw [hL_coeff, Finset.sum_eq_single k]
          · simp [M, heq.symm]
          · intro j _ hjk
            have hne_s : Finsupp.single j (1 : ℕ) ≠ Finsupp.single k 1 := fun hs ↦ by
              have h1 := DFunLike.congr_fun hs k
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjk.symm] at h1
              exact zero_ne_one h1
            simp [hne_s]
          · simp
        exact hcoeff_ne (by simp [Qpart, hLk])
      · have hF0 := MvPolynomial.notMem_support_iff.mp hmF
        exact hcoeff_ne (by simp [Qpart, hF0, hL_of_F0 hF0])
  have hpderiv_eq : ∀ (a j : ι), b.kostantSliceWeight j = b.chevalleyDegree a →
      MvPolynomial.pderiv j (b.kostantSlicePoly a) = MvPolynomial.C (M a j) := fun a j hja ↦ by
    have hQ0 : MvPolynomial.pderiv j (Qpart a) = 0 := by
      ext m; rw [MvPolynomial.coeff_pderiv]; change _ = (0 : K)
      by_cases hm : m + Finsupp.single j 1 ∈ (Qpart a).support
      · exact absurd (hQ_supp a _ hm j (by simp)) (by omega)
      · rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [show b.kostantSlicePoly a = Lpart a + Qpart a by simp [Qpart], map_add, hQ0, add_zero]
    dsimp only [Lpart]; rw [map_sum]
    trans ∑ k : ι, if k = j then MvPolynomial.C (M a k) else 0
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, MvPolynomial.pderiv_X,
        Pi.single_apply, smul_eq_mul]; split_ifs with h <;> simp [h]
    · simp
  have hM_det : M.det = (TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀).det := by
    rw [Matrix.det_apply, Matrix.det_apply]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases hle : ∀ a : ι, b.kostantSliceWeight a ≤ b.chevalleyDegree (π a)
    · have hsum_eq : ∑ a : ι, b.kostantSliceWeight a = ∑ a : ι, b.chevalleyDegree (π a) := by
        rw [Equiv.Perm.sum_comp π Finset.univ _ (by simp),
          ← Equiv.Perm.sum_comp σ Finset.univ _ (by simp)]
        exact Finset.sum_congr rfl fun a _ ↦ hσ a
      have heq_all : ∀ a : ι, b.kostantSliceWeight a = b.chevalleyDegree (π a) := fun a ↦
        (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun x _ ↦ hle x).mp hsum_eq a
          (Finset.mem_univ a)
      congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [TauCeti.jacobiMatrixAt_apply, hpderiv_eq (π a) a (heq_all a), MvPolynomial.eval_C]
    · push Not at hle; obtain ⟨a, ha⟩ := hle
      have hM0 : M (π a) a = 0 := by simp [M, ne_of_gt ha]
      have hJ0 : TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀ (π a) a = 0 := by
        rw [TauCeti.jacobiMatrixAt_apply]
        have hp0 : MvPolynomial.pderiv a (b.kostantSlicePoly (π a)) = 0 := by
          by_contra hpne
          have := (le_weightedTotalDegree_of_pderiv_ne_zero hpne).trans
            (b.weightedTotalDegree_kostantSlicePoly_le (π a)); omega
        simp [hp0]
      have hprodM : (∏ x : ι, M (π x) x) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) hM0
      have hprodJ : (∏ x : ι, TauCeti.jacobiMatrixAt b.kostantSlicePoly t₀ (π x) x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) hJ0
      exact congrArg (Equiv.Perm.sign π • ·) (hprodM.trans hprodJ.symm)
  let Bmat : Matrix ι ι K := M.submatrix (⇑(σ⁻¹ : Equiv.Perm ι)) id
  have hB_diag : ∀ i j : ι, b.kostantSliceWeight i ≠ b.kostantSliceWeight j → Bmat i j = 0 := by
    intro i j hij
    have hd : b.chevalleyDegree (σ⁻¹ i) = b.kostantSliceWeight i := hσ (σ⁻¹ i) ▸ by simp
    have hne : b.kostantSliceWeight j ≠ b.chevalleyDegree (σ⁻¹ i) := by omega
    simp only [Bmat, M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hne, ↓reduceIte]
  have hB_det : IsUnit Bmat.det := by
    rw [isUnit_iff_ne_zero]; change (M.submatrix (⇑(σ⁻¹ : Equiv.Perm ι)) id).det ≠ 0
    rw [Matrix.det_permute, hM_det]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hdet_t₀
  let H_poly : ι → MvPolynomial ι K := fun i ↦
    ∑ l : ι, MvPolynomial.C (Bmat⁻¹ i l) * b.kostantSlicePoly (σ⁻¹ l)
  let R_poly : ι → MvPolynomial ι K := fun i ↦
    ∑ l : ι, MvPolynomial.C (Bmat⁻¹ i l) * Qpart (σ⁻¹ l)
  have hH_decomp : ∀ i : ι, H_poly i = MvPolynomial.X i + R_poly i := fun i ↦ by
    have hlin : ∑ l : ι, MvPolynomial.C (Bmat⁻¹ i l) * Lpart (σ⁻¹ l) = MvPolynomial.X i := by
      change ∑ l : ι, MvPolynomial.C (Bmat⁻¹ i l) *
        (∑ j : ι, MvPolynomial.C (Bmat l j) * MvPolynomial.X j) = _
      rw [sum_C_mul_sum_C_mul, Matrix.nonsing_inv_mul _ hB_det]; simp [Matrix.one_apply]
    calc H_poly i = ∑ l : ι, (MvPolynomial.C (Bmat⁻¹ i l) * Lpart (σ⁻¹ l) +
          MvPolynomial.C (Bmat⁻¹ i l) * Qpart (σ⁻¹ l)) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [show b.kostantSlicePoly (σ⁻¹ l) =
            Lpart (σ⁻¹ l) + Qpart (σ⁻¹ l) by simp [Qpart], mul_add]
      _ = MvPolynomial.X i + R_poly i := by rw [Finset.sum_add_distrib, hlin]
  have hR_supp : ∀ i : ι, ∀ m ∈ (R_poly i).support, ∀ k : ι,
      m k ≠ 0 → b.kostantSliceWeight k < b.kostantSliceWeight i := by
    intro i m hm k hmk; have hne := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨l, -, hl_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_C_mul] at hl_ne
    have hwil : b.kostantSliceWeight i = b.kostantSliceWeight l := by
      by_contra hne_w
      exact left_ne_zero_of_mul hl_ne
        (nonsing_inv_eq_zero_of_block_diag b.kostantSliceWeight Bmat hB_det hB_diag hne_w)
    have hlt := hQ_supp (σ⁻¹ l) m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hl_ne))
      k hmk
    have hdl : b.chevalleyDegree (σ⁻¹ l) = b.kostantSliceWeight l := by
      simpa using (hσ (σ⁻¹ l)).symm
    omega
  obtain ⟨K_inv, hK_left, hK_right⟩ :=
    exists_triangular_poly_inverse b.kostantSliceWeight H_poly R_poly hH_decomp hR_supp
  let Y_lin : ι → MvPolynomial ι K := fun l ↦
    ∑ m : ι, MvPolynomial.C (Bmat⁻¹ l m) * MvPolynomial.X (σ⁻¹ m)
  let G : ι → MvPolynomial ι K := fun j ↦ MvPolynomial.aeval Y_lin (K_inv j)
  have hF_from_H : ∀ a : ι,
      b.kostantSlicePoly a = ∑ l : ι, MvPolynomial.C (Bmat (σ a) l) * H_poly l := fun a ↦ by
    symm; rw [show (∑ l : ι, MvPolynomial.C (Bmat (σ a) l) * H_poly l) =
      ∑ m : ι, MvPolynomial.C ((Bmat * Bmat⁻¹) (σ a) m) * b.kostantSlicePoly (σ⁻¹ m) from
        sum_C_mul_sum_C_mul Bmat Bmat⁻¹ (fun m ↦ b.kostantSlicePoly (σ⁻¹ m)) (σ a),
      Matrix.mul_nonsing_inv _ hB_det]; simp [Matrix.one_apply]
  have haeval_Y_F : (fun l ↦ MvPolynomial.aeval b.kostantSlicePoly (Y_lin l)) = H_poly := by
    ext l; simp [Y_lin, H_poly, map_sum]
  refine ⟨G, fun a ↦ ?_, fun j ↦ ?_⟩
  · rw [hF_from_H a, map_sum]
    have hHG : ∀ l : ι, MvPolynomial.aeval G (H_poly l) = Y_lin l := fun l ↦ by
      change MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval Y_lin (K_inv j)) (H_poly l) = Y_lin l
      rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, hK_left l, MvPolynomial.aeval_X]
    have hstep : ∑ l : ι, (MvPolynomial.aeval G) (MvPolynomial.C (Bmat (σ a) l) * H_poly l) =
        ∑ l : ι, MvPolynomial.C (Bmat (σ a) l) * Y_lin l :=
      Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hHG l, MvPolynomial.aeval_C]; rfl
    rw [hstep, show (∑ l : ι, MvPolynomial.C (Bmat (σ a) l) * Y_lin l) =
      ∑ m : ι, MvPolynomial.C ((Bmat * Bmat⁻¹) (σ a) m) * MvPolynomial.X (σ⁻¹ m) from
        sum_C_mul_sum_C_mul Bmat Bmat⁻¹ (fun m ↦ MvPolynomial.X (σ⁻¹ m)) (σ a),
      Matrix.mul_nonsing_inv _ hB_det]; simp [Matrix.one_apply]
  · change MvPolynomial.aeval b.kostantSlicePoly (MvPolynomial.aeval Y_lin (K_inv j)) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, haeval_Y_F, hK_right j]

/-- **Bijectivity of the Kostant slice map `F : (ι → K) → (ι → K)`**. -/
theorem bijective_eval_kostantSlicePoly {c : ι → MvPolynomial ι K}
    (hc : ∀ (x : H) (a : ι),
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (c j))
        (b.kostantSlicePoly a) =
        (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot)) :
    Function.Bijective (fun (t : ι → K) (a : ι) ↦ MvPolynomial.eval t (b.kostantSlicePoly a)) := by
  obtain ⟨G, hFG, hGF⟩ := b.exists_aeval_inverse_kostantSlicePoly hc
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun (u : ι → K) (j : ι) ↦ MvPolynomial.eval u (G j), fun t ↦ ?_, fun u ↦ ?_⟩
  · ext j; have h := congrArg (MvPolynomial.eval t) (hGF j)
    rw [MvPolynomial.eval_X, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval] at h; simpa [MvPolynomial.aeval_eq_eval] using h
  · ext a; have h := congrArg (MvPolynomial.eval u) (hFG a)
    rw [MvPolynomial.eval_X, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval] at h; simpa [MvPolynomial.aeval_eq_eval] using h

/-- **Shifted residue equivalence (coordinates vs. Chevalley invariants)**:
`c(x) = c(y)` iff `I_a(x + ρ^∨) = I_a(y + ρ^∨)` for every `a : ι`. -/
theorem forall_eval_eq_iff_chevalleyEval_add_principalCoroot_eq {c : ι → MvPolynomial ι K}
    (hc : ∀ (x : H) (a : ι),
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (c j))
        (b.kostantSlicePoly a) =
        (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot)) (x y : H) :
    (∀ a : ι, MvPolynomial.eval (b.cartanBasis.equivFun x) (c a) =
        MvPolynomial.eval (b.cartanBasis.equivFun y) (c a)) ↔
      (∀ a : ι, b.chevalleyEval a (x + b.principalCoroot) =
        b.chevalleyEval a (y + b.principalCoroot)) := by
  have hbij := b.bijective_eval_kostantSlicePoly hc
  set cx : ι → K := fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (c j)
  set cy : ι → K := fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun y) (c j)
  calc (∀ a : ι, cx a = cy a) ↔ cx = cy := funext_iff.symm
    _ ↔ (fun a ↦ MvPolynomial.eval cx (b.kostantSlicePoly a)) =
          (fun a ↦ MvPolynomial.eval cy (b.kostantSlicePoly a)) := hbij.injective.eq_iff.symm
    _ ↔ ∀ a : ι, MvPolynomial.eval cx (b.kostantSlicePoly a) =
          MvPolynomial.eval cy (b.kostantSlicePoly a) := funext_iff
    _ ↔ ∀ a : ι, b.chevalleyEval a (x + b.principalCoroot) =
          b.chevalleyEval a (y + b.principalCoroot) := forall_congr' fun a ↦ by
        rw [hc x a, hc y a]; exact mul_right_inj' (pow_ne_zero _ (by norm_num))

end KostantIsomorphism

/-! ### Section 2: Instantiation on stationary Drinfeld--Sokolov coordinates -/

section StationaryDSKostant

variable {K : Type u} {L : Type v} {ι : Type w} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
  (b : LieAlgebra.Basis ι H)

/-- **Kostant slice evaluation on stationary Drinfeld--Sokolov coordinates**
(`\label{thm:kostant-isomorphism}(1)`):
`F_a(c(x)) = (-1)^{d_a} I_a(x + ρ^∨)` for all `x : H` and `a : ι`. -/
theorem eval_kostantSlicePoly_stationaryDSCoord (x : H) (a : ι) :
    MvPolynomial.eval (fun j ↦ b.stationaryDSCoord j x) (b.kostantSlicePoly a) =
      (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot) := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  have hpt : b.kostantSlicePoint (fun j ↦ b.stationaryDSCoord j x) =
      b.principalF - (b.principalCoroot : L) + b.stationaryDSSlice x := by
    rw [b.kostantSlicePoint_def, b.sum_stationaryDSCoord_smul x]
  have hnil : IsNilpotent (ad K L (b.stationaryDSGauge x)) :=
    b.isNilpotent_ad_of_mem_posNilradical (b.stationaryDSGauge_mem x)
  rw [b.eval_kostantSlicePoly, hpt, ← b.expAd_stationaryDSGauge x,
    b.chevalleyLiftEval_expAd hnil]
  have hsub : b.principalF - (x : L) - (b.principalCoroot : L) =
      b.principalF + ((-(x + b.principalCoroot) : H) : L) := by
    have hneg : ((-(x + b.principalCoroot) : H) : L) = -(x : L) - (b.principalCoroot : L) := by
      change H.incl (-(x + b.principalCoroot)) = _
      rw [map_neg, map_add]; abel
    rw [hneg]; abel
  rw [hsub, b.chevalleyLiftEval_principalF_add_coe, b.chevalleyEval_neg]

private theorem eval_kostantSlicePoly_stationaryDSCoordPoly (x : H) (a : ι) :
    MvPolynomial.eval
        (fun j ↦ MvPolynomial.eval (b.cartanBasis.equivFun x) (b.stationaryDSCoordPoly j))
        (b.kostantSlicePoly a) =
      (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a (x + b.principalCoroot) := by
  simpa only [b.eval_stationaryDSCoordPoly] using b.eval_kostantSlicePoly_stationaryDSCoord x a

/-- **Equality of multisets `{e_j + 1} = {d_a}`** (`\label{thm:kostant-isomorphism}(3)`):
unconditional instantiation using `b.stationaryDSCoordPoly`. -/
theorem multiset_kostantSliceWeight_eq_chevalleyDegree_stationaryDS :
    Finset.univ.val.map b.kostantSliceWeight = Finset.univ.val.map b.chevalleyDegree :=
  b.multiset_kostantSliceWeight_eq_chevalleyDegree b.eval_kostantSlicePoly_stationaryDSCoordPoly

/-- **Polynomial inverse of the Kostant slice map** (`\label{thm:kostant-isomorphism}(4)`):
`b.kostantSlicePoly` admits a two-sided `MvPolynomial` composition inverse. -/
theorem exists_aeval_inverse_kostantSlicePoly_stationaryDS :
    ∃ G : ι → MvPolynomial ι K,
      (∀ a : ι, MvPolynomial.aeval G (b.kostantSlicePoly a) = MvPolynomial.X a) ∧
      (∀ j : ι, MvPolynomial.aeval b.kostantSlicePoly (G j) = MvPolynomial.X j) :=
  b.exists_aeval_inverse_kostantSlicePoly b.eval_kostantSlicePoly_stationaryDSCoordPoly

/-- **Bijectivity of the Kostant slice map** (`\label{thm:kostant-isomorphism}(4)`):
`t ↦ (F_a(t))_{a ∈ ι}` is a bijection `(ι → K) → (ι → K)`. -/
theorem bijective_eval_kostantSlicePoly_stationaryDS :
    Function.Bijective (fun (t : ι → K) (a : ι) ↦ MvPolynomial.eval t (b.kostantSlicePoly a)) :=
  b.bijective_eval_kostantSlicePoly b.eval_kostantSlicePoly_stationaryDSCoordPoly

/-- **Shifted residue equivalence (coordinates vs. Chevalley invariants)**
(`\label{thm:kostant-isomorphism}(5)`):
`c_a(x) = c_a(y)` for all `a` iff `I_a(x + ρ^∨) = I_a(y + ρ^∨)` for all `a`. -/
theorem forall_stationaryDSCoord_eq_iff_chevalleyEval_add_principalCoroot_eq (x y : H) :
    (∀ a : ι, b.stationaryDSCoord a x = b.stationaryDSCoord a y) ↔
      (∀ a : ι, b.chevalleyEval a (x + b.principalCoroot) =
        b.chevalleyEval a (y + b.principalCoroot)) := by
  simpa only [b.eval_stationaryDSCoordPoly] using
    b.forall_eval_eq_iff_chevalleyEval_add_principalCoroot_eq
      b.eval_kostantSlicePoly_stationaryDSCoordPoly x y

/-- **Shifted residue equivalence (coordinates vs. shifted Weyl orbits)**
(`\label{thm:kostant-isomorphism}(5)`):
`c_a(x) = c_a(y)` for all `a` iff `∃ w ∈ W, y + ρ^∨ = w • (x + ρ^∨)`. -/
theorem forall_stationaryDSCoord_eq_iff_exists_weylGroup
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (x y : H) :
    (∀ a : ι, b.stationaryDSCoord a x = b.stationaryDSCoord a y) ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        y + b.principalCoroot =
          (w : (IsKilling.rootSystem H).Aut).coweightEquiv (x + b.principalCoroot) :=
  (b.forall_stationaryDSCoord_eq_iff_chevalleyEval_add_principalCoroot_eq x y).trans
    (b.chevalleyEval_add_principalCoroot_eq_iff_exists_weylGroup x y)

end StationaryDSKostant

end LieAlgebra.Basis

/-! ### Section 3: Concrete `[Nontrivial]` witness in type `A₁` (`sl₂`) -/

namespace TauCeti

section SlTwoWitness

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] [CharZero K]

/-- Standard Chevalley--Serre `LieAlgebra.Basis` on `SpecialLinear.sl (Fin 2) K`. -/
noncomputable def slTwoKostantBasis : LieAlgebra.Basis Unit (slTwoDiagonalCartan K) where
  A := Matrix.of fun _ _ ↦ 2
  h _ := SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K)
  e _ := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K)
  f _ := SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)
  cartan_eq_lieSpan := le_antisymm
    (fun _ hx ↦ let ⟨a, ha⟩ := mem_slTwoDiagonalCartan_iff.mp hx
      ha ▸ LieSubalgebra.smul_mem _ a (LieSubalgebra.subset_lieSpan ⟨(), rfl⟩))
    (LieSubalgebra.lieSpan_le.mpr <| Set.range_subset_iff.mpr fun _ ↦
      singleSubSingle_mem_slTwoDiagonalCartan 1)
  span_ef := by
    let e₀ := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K)
    let f₀ := SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)
    let S := LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K)
      ((Set.range fun _ : Unit ↦ e₀) ∪ Set.range fun _ : Unit ↦ f₀)
    refine top_unique fun x _ ↦ ?_
    rw [eq_smul_single_add_smul_single_add_smul_singleSubSingle x (zero_ne_one' (Fin 2)),
      ← lie_single_single_eq_singleSubSingle (zero_ne_one' (Fin 2)) (1 : K)]
    have he : e₀ ∈ S := LieSubalgebra.subset_lieSpan (Or.inl ⟨(), rfl⟩)
    have hf : f₀ ∈ S := LieSubalgebra.subset_lieSpan (Or.inr ⟨(), rfl⟩)
    exact add_mem (add_mem (S.smul_mem _ he) (S.smul_mem _ hf)) (S.smul_mem _ (S.lie_mem he hf))
  linInd := Fintype.linearIndependent_iff.mpr fun g hg _ ↦ by
    rw [Fintype.sum_unique] at hg
    exact (smul_eq_zero.mp hg).resolve_right
      (isSl2Triple_single (R := K) (zero_ne_one' (Fin 2))).h_ne_zero
  nondegen := by rw [Matrix.nondegenerate_iff_det_ne_zero]; simp [Matrix.det_unique]
  sl2 _ := isSl2Triple_single (R := K) (zero_ne_one' (Fin 2))
  lie_h_h _ _ := lie_self _
  lie_h_e _ _ := by
    have h := (isSl2Triple_single (R := K) (zero_ne_one' (Fin 2))).lie_h_e_nsmul
    simp [two_smul] at h ⊢
  lie_h_f _ _ := by
    have h := (isSl2Triple_single (R := K) (zero_ne_one' (Fin 2))).lie_h_f_nsmul
    simp [two_smul] at h ⊢
  lie_e_f_ne _ _ h := (h rfl).elim

/-- The Lie algebra `SpecialLinear.sl (Fin 2) K` is nontrivial. -/
instance instNontrivialSlFinTwo : Nontrivial (SpecialLinear.sl (Fin 2) K) :=
  ⟨SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K), 0,
    (isSl2Triple_single (R := K) (zero_ne_one' (Fin 2))).h_ne_zero⟩

/-- `sl₂` has `1` positive root (`|Φ⁺| = 1`). -/
@[simp]
theorem cardPosRoots_slTwoKostantBasis : (slTwoKostantBasis K).cardPosRoots = 1 := by
  classical
  let b := slTwoKostantBasis K; let _ := b.isCartanSubalgebra; let _ := b.isTriangularizable
  let P := IsKilling.rootSystem (slTwoDiagonalCartan K); rw [b.cardPosRoots_eq]
  have hcard : Nat.card (slTwoDiagonalCartan K).root = 2 := by
    rw [Nat.card_eq_fintype_card]
    have hneq : slTwoRootIndex K ≠ P.reflectionPerm (slTwoRootIndex K) (slTwoRootIndex K) :=
      fun h ↦ P.ne_zero (slTwoRootIndex K) <| by
        have hr := congrArg P.root h
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self] at hr
        have h2 : (2 : K) • P.root (slTwoRootIndex K) = 0 := by
          rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hr
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have huniv : (Finset.univ : Finset (slTwoDiagonalCartan K).root) =
        {slTwoRootIndex K, P.reflectionPerm (slTwoRootIndex K) (slTwoRootIndex K)} := by
      ext i; rw [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ eq_slTwoRootIndex_or_eq_reflectionPerm i, fun _ ↦ Finset.mem_univ i⟩
    rw [← Finset.card_univ, huniv, Finset.card_pair hneq]
  rw [TauCeti.card_posRootsFinset, TauCeti.ncard_posRoots_eq_natCard_div_two, hcard]

/-- The single Kostant exponent of `sl₂` is `1`. -/
@[simp]
theorem kostantExponent_slTwoKostantBasis : (slTwoKostantBasis K).kostantExponent () = 1 := by
  simpa [cardPosRoots_slTwoKostantBasis] using
    (slTwoKostantBasis K).sum_kostantExponent_eq_card_posRoots

/-- Concrete non-vacuity witness for the Chevalley--Kostant isomorphism on `sl₂`
(`\label{ex:kostant-sl2}`). -/
theorem slTwo_kostant_isomorphism_witness [IsAlgClosed K] :
    Nontrivial (SpecialLinear.sl (Fin 2) K) ∧
      (slTwoKostantBasis K).chevalleyDegree () = 2 ∧
      (∀ (x : slTwoDiagonalCartan K) (a : Unit),
        MvPolynomial.eval (fun j ↦ (slTwoKostantBasis K).stationaryDSCoord j x)
          ((slTwoKostantBasis K).kostantSlicePoly a) =
          (-1 : K) ^ (slTwoKostantBasis K).chevalleyDegree a *
            (slTwoKostantBasis K).chevalleyEval a
              (x + (slTwoKostantBasis K).principalCoroot)) ∧
      Function.Bijective (fun (t : Unit → K) (a : Unit) ↦
        MvPolynomial.eval t ((slTwoKostantBasis K).kostantSlicePoly a)) := by
  let b := slTwoKostantBasis K
  have hd : b.chevalleyDegree () = 2 := by
    have hsum := b.sum_chevalleyDegree_sub_one
    have hge := b.one_le_chevalleyDegree ()
    rw [Fintype.sum_unique, cardPosRoots_slTwoKostantBasis] at hsum
    change b.chevalleyDegree () - 1 = 1 at hsum
    change 1 ≤ b.chevalleyDegree () at hge
    omega
  exact ⟨inferInstance, hd, b.eval_kostantSlicePoly_stationaryDSCoord,
    b.bijective_eval_kostantSlicePoly_stationaryDS⟩

end SlTwoWitness

end TauCeti
