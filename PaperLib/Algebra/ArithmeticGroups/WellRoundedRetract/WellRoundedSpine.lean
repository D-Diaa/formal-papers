module

public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.VoronoiRetract
public import Mathlib.Topology.Instances.Matrix

import PaperLib.LinearAlgebra.Matrix.IwasawaDecomposition
import Mathlib.Algebra.Order.Round

/-!
# The Ash–Voronoi Well-Rounded Spine and Equivariant Retraction

This module formalizes the unit-determinant Ash–Voronoi well-rounded spine `wellRoundedSpine n`
inside positive-definite real symmetric `n × n` matrices, proves Hadamard's systole floor
(`1 ≤ spineArithMin Q`), topological closedness (`IsClosed (wellRoundedSpine n)`), and
unconditional `SL(n, ℤ)`-cocompactness (`exists_compact_fundamental_set_wellRoundedSpine`) via
inductive Hermite–Siegel reduction, packages the `SL(n, ℤ)`-equivariant Soulé–Ash retraction
`souleAshRetract`, and establishes rank-`2` hexagonal and stretched-diagonal witnesses.

## Main declarations

* `Algebra.ArithmeticGroups.WellRoundedSpine.wellRoundedSpine`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.mem_wellRoundedSpine_conj_sl_iff`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.one_mem_wellRoundedSpine`: the unit-determinant
  well-rounded spine, `SL(n, ℤ)`-invariance, and membership of the identity matrix.
* `Algebra.ArithmeticGroups.WellRoundedSpine.one_le_spineArithMin_of_mem_wellRoundedSpine`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.isClosed_wellRoundedSpine`: Hadamard systole floor
  `1 ≤ spineArithMin Q` and closedness in `Matrix (Fin n) (Fin n) ℝ`.
* `Algebra.ArithmeticGroups.WellRoundedSpine.exists_compact_fundamental_set_wellRoundedSpine`:
  compact fundamental set `K ⊆ wellRoundedSpine n` meeting every `SL(n, ℤ)`-orbit for all `n : ℕ`.
* `Algebra.ArithmeticGroups.WellRoundedSpine.souleAshRetract`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.souleAshRetract_eq_self_of_mem`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.souleAshRetract_conj_sl`: the `SL(n, ℤ)`-equivariant
  retraction onto `wellRoundedSpine n` and its retraction and equivariance identities.
* `Algebra.ArithmeticGroups.WellRoundedSpine.hexSpine2`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.hexSpine2_mem_wellRoundedSpine`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.spineArithMin_diagonal_pair`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.notMem_wellRoundedSpine_diagonal_pair`,
  `Algebra.ArithmeticGroups.WellRoundedSpine.souleAshRetract_diagonal_pair`: rank-`2` hexagonal
  witness and stretched-diagonal sharpness and retraction evaluation.
-/

@[expose] public section

open Algebra.ArithmeticGroups.VoronoiRetract
open scoped BigOperators Matrix MatrixGroups

namespace Algebra.ArithmeticGroups.WellRoundedSpine

/-! ### 1. The Ash–Voronoi spine, Hadamard systole floor, and closedness -/

/-- The **Ash–Voronoi well-rounded spine** of unit-determinant well-rounded forms. -/
def wellRoundedSpine (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | IsWellRoundedForm Q ∧ Q.det = 1}

theorem mem_wellRoundedSpine_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Q ∈ wellRoundedSpine n ↔ IsWellRoundedForm Q ∧ Q.det = 1 :=
  Iff.rfl

/-- Membership in `wellRoundedSpine n` is invariant under `SL(n, ℤ)`-conjugation. -/
theorem mem_wellRoundedSpine_conj_sl_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 ∈ wellRoundedSpine n ↔
      Q ∈ wellRoundedSpine n := by
  have hdet :
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1).det = Q.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).2, one_mul, mul_one]
  rw [mem_wellRoundedSpine_iff, mem_wellRoundedSpine_iff, isWellRoundedForm_conj_sl_iff, hdet]

/-- The identity matrix belongs to `wellRoundedSpine n` for every `n : ℕ`. -/
@[scoped simp]
theorem one_mem_wellRoundedSpine (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ wellRoundedSpine n :=
  ⟨isWellRoundedForm_one n, Matrix.det_one⟩

private lemma exists_factor_self_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ * B = Q ∧ B.det ^ 2 = Q.det := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hQ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hspec, _⟩ := spectral_decomp_of_posDef hQ
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (hQ.1.eigenvalues i)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s * Uᵀ
  have hs_sq : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal hQ.1.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [s, ← sq, Real.sq_sqrt (hQ.eigenvalues_pos i).le]
    · simp [hij]
  have hBtB : Bᵀ * B = Q := by
    calc
      Bᵀ * B = (U * (Matrix.diagonal s)ᵀ) * (Matrix.diagonal s * Uᵀ) := by
        simp [B, Matrix.transpose_mul]
      _ = U * (Matrix.diagonal s * Matrix.diagonal s) * Uᵀ := by
        rw [Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
      _ = Q := by rw [hs_sq, ← hspec]
  refine ⟨B, hBtB, ?_⟩
  calc
    B.det ^ 2 = Bᵀ.det * B.det := by rw [Matrix.det_transpose, sq]
    _ = (Bᵀ * B).det := (Matrix.det_mul Bᵀ B).symm
    _ = Q.det := by rw [hBtB]

private lemma exists_basis_minVectors {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hspan : minimalVectorSpan Q = ⊤) :
    ∃ v : Fin n → Fin n → ℤ,
      (∀ j : Fin n, v j ∈ spineMinVectors Q) ∧
        IsUnit (Matrix.of fun i j : Fin n ↦ (v j i : ℝ)).det := by
  let S : Set (Fin n → ℝ) := (fun (w : Fin n → ℤ) (i : Fin n) ↦ (w i : ℝ)) '' spineMinVectors Q
  have htop : ⊤ ≤ Submodule.span ℝ S := hspan.symm.le
  let Idx := (linearIndepOn_empty ℝ _root_.id).extend (Set.empty_subset S)
  let b₀ : Module.Basis Idx ℝ (Fin n → ℝ) := Module.Basis.ofSpan htop
  have hb₀_sub : Set.range b₀ ⊆ S := Module.Basis.ofSpan_subset htop
  have _hfin : Finite Idx :=
    b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ (Fin n → ℝ))
  let _instFin : Fintype Idx := Fintype.ofFinite Idx
  have hcard : Fintype.card Idx = n :=
    (Module.finrank_eq_card_basis b₀).symm.trans (Module.finrank_fin_fun ℝ)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    b₀.reindex (Fintype.equivFinOfCardEq hcard)
  have hb_mem : ∀ j : Fin n, ∃ w ∈ spineMinVectors Q, (fun i : Fin n ↦ (w i : ℝ)) = b j := by
    intro j
    refine hb₀_sub ⟨(Fintype.equivFinOfCardEq hcard).symm j, ?_⟩
    simp [b]
  choose v hv_mem hv_eq using hb_mem
  refine ⟨v, hv_mem, ?_⟩
  have hmat : (Matrix.of fun i j : Fin n ↦ (v j i : ℝ)) = (Pi.basisFun ℝ (Fin n)).toMatrix b := by
    ext i j
    simp [Module.Basis.toMatrix_apply, congrFun (hv_eq j) i]
  rw [hmat]
  have hmul := congrArg Matrix.det ((Pi.basisFun ℝ (Fin n)).toMatrix_mul_toMatrix_flip b)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- **Hadamard Systole Floor Theorem** (Ash 1984, §2): every `Q ∈ wellRoundedSpine n` (`n ≥ 1`)
has arithmetic minimum at least `1`. -/
theorem one_le_spineArithMin_of_mem_wellRoundedSpine {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ wellRoundedSpine n) :
    1 ≤ spineArithMin Q := by
  obtain ⟨⟨hPos, hSpan⟩, hDet⟩ := hQ
  obtain ⟨v, hv_min, hv_unit⟩ := exists_basis_minVectors hSpan
  let V : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ v j i
  let VR : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix V
  have hVR_eq : VR = Matrix.of fun i j : Fin n ↦ (v j i : ℝ) := by
    ext i j
    simp [VR, V]
  have hV_det_cast : VR.det = (V.det : ℝ) := by
    simpa [VR] using (RingHom.map_det (Int.castRingHom ℝ) V).symm
  have hV_det_ne : V.det ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero, hVR_eq] at hV_det_cast
    exact hv_unit.ne_zero hV_det_cast
  have hVR_sq_ge : (1 : ℝ) ≤ VR.det ^ 2 := by
    rw [hV_det_cast]
    have h1 : (1 : ℤ) ≤ V.det ^ 2 := by
      have habs : (1 : ℤ) ≤ |V.det| := Int.one_le_abs hV_det_ne
      nlinarith [sq_abs V.det]
    exact_mod_cast h1
  obtain ⟨B, hBtB, hB_det_sq⟩ := exists_factor_self_of_posDef hPos
  let M : Matrix (Fin n) (Fin n) ℝ := B * VR
  have hM_sq_ge : (1 : ℝ) ≤ M.det ^ 2 := by
    calc
      (1 : ℝ) ≤ 1 * VR.det ^ 2 := by linarith
      _ = B.det ^ 2 * VR.det ^ 2 := by rw [hB_det_sq, hDet]
      _ = M.det ^ 2 := by simp [M, Matrix.det_mul, mul_pow]
  have hM_ne : M.det ≠ 0 := by
    intro h0
    rw [h0] at hM_sq_ge
    norm_num at hM_sq_ge
  have hIwa := Matrix.isIwasawaDecomposition_of_isUnit_det (Ne.isUnit hM_ne)
  let R := Matrix.iwasawaOrthogonal M
  let d := Matrix.iwasawaDiag M
  let Z := Matrix.iwasawaUnipotent M
  have hR_orth : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hIwa.orthogonal_mem
  have hR_det_sq : R.det ^ 2 = 1 := by
    calc
      R.det ^ 2 = Rᵀ.det * R.det := by rw [Matrix.det_transpose, sq]
      _ = (Rᵀ * R).det := (Matrix.det_mul Rᵀ R).symm
      _ = 1 := by rw [hR_orth, Matrix.det_one]
  have hM_det_sq : M.det ^ 2 = ∏ j : Fin n, (d j) ^ 2 := by
    rw [hIwa.det_eq_mul_prod, mul_pow, hR_det_sq, one_mul, Finset.prod_pow]
  have hd_le : ∀ j : Fin n, (d j) ^ 2 ≤ spineArithMin Q := by
    intro j
    have hM_eq : M = R * (Matrix.diagonal d * Z) := by
      rw [← Matrix.mul_assoc]
      exact hIwa.eq_mul
    have hfac : VRᵀ * Q * VR = (Matrix.diagonal d * Z)ᵀ * (Matrix.diagonal d * Z) := by
      calc
        VRᵀ * Q * VR = VRᵀ * (Bᵀ * B) * VR := by rw [hBtB]
        _ = Mᵀ * M := by simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (R * (Matrix.diagonal d * Z))ᵀ * (R * (Matrix.diagonal d * Z)) := by rw [← hM_eq]
        _ = (Matrix.diagonal d * Z)ᵀ * (Rᵀ * R) * (Matrix.diagonal d * Z) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Matrix.diagonal d * Z)ᵀ * (Matrix.diagonal d * Z) := by rw [hR_orth, Matrix.mul_one]
    have hlhs : (VRᵀ * Q * VR) j j = spineArithMin Q := by
      rw [← spineQuadVal_eq_spineArithMin_of_mem (hv_min j), spineQuadVal_def]
      simp only [VR, V, Matrix.mul_apply, Matrix.transpose_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast, Matrix.mulVec,
        dotProduct, Function.comp_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ((Matrix.diagonal d * Z)ᵀ * (Matrix.diagonal d * Z)) j j =
        ∑ i : Fin n, (d i * Z i j) ^ 2 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.diagonal_mul, sq]
    rw [← hlhs, hfac, hrhs]
    have hZjj : Z j j = 1 := hIwa.unipotent.apply_diag j
    have hjj : (d j) ^ 2 = (d j * Z j j) ^ 2 := by rw [hZjj, mul_one]
    rw [hjj]
    exact Finset.single_le_sum (f := fun i : Fin n ↦ (d i * Z i j) ^ 2)
      (fun i _ ↦ sq_nonneg (d i * Z i j)) (Finset.mem_univ j)
  have hpow : (1 : ℝ) ≤ (spineArithMin Q) ^ n := by
    calc
      (1 : ℝ) ≤ M.det ^ 2 := hM_sq_ge
      _ = ∏ j : Fin n, (d j) ^ 2 := hM_det_sq
      _ ≤ ∏ _ : Fin n, spineArithMin Q := by
        gcongr with j _
        exact hd_le j
      _ = (spineArithMin Q) ^ n := by simp
  by_contra hlt
  push Not at hlt
  linarith [pow_lt_one₀ (spineArithMin_pos_of_posDef hPos).le hlt (NeZero.ne n)]

private lemma abs_spineQuadVal_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    |spineQuadVal A v - spineQuadVal B v| ≤
      (∑ i : Fin n, ∑ j : Fin n, |A i j - B i j|) * (∑ r : Fin n, (v r : ℝ) ^ 2) := by
  let x : Fin n → ℝ := Int.cast ∘ v
  have hmul_le : ∀ i j : Fin n, |x i| * |x j| ≤ ∑ r : Fin n, (x r) ^ 2 := by
    intro i j
    have hi : (x i) ^ 2 ≤ ∑ r : Fin n, (x r) ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ sq_nonneg (x r)) (Finset.mem_univ i)
    have hj : (x j) ^ 2 ≤ ∑ r : Fin n, (x r) ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ sq_nonneg (x r)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  have hdiff : spineQuadVal A v - spineQuadVal B v =
      ∑ i : Fin n, ∑ j : Fin n, x i * (A i j - B i j) * x j := by
    rw [spineQuadVal_def, spineQuadVal_def]
    simp only [x, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  calc
    |∑ i : Fin n, ∑ j : Fin n, x i * (A i j - B i j) * x j| ≤
        ∑ i : Fin n, ∑ j : Fin n, |x i * (A i j - B i j) * x j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j| * (∑ r : Fin n, (x r) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have habs : |x i * (A i j - B i j) * x j| = |A i j - B i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]
        ring
      rw [habs]
      exact mul_le_mul_of_nonneg_left (hmul_le i j) (abs_nonneg _)
    _ = (∑ i : Fin n, ∑ j : Fin n, |A i j - B i j|) * (∑ r : Fin n, (x r) ^ 2) := by
      simp_rw [← Finset.sum_mul]

private lemma continuous_spineQuadVal {n : ℕ} (v : Fin n → ℤ) :
    Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ spineQuadVal Q v) := by
  have hexp : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ spineQuadVal Q v) =
      fun Q ↦ ∑ i : Fin n, (v i : ℝ) * ∑ j : Fin n, Q i j * (v j : ℝ) := by
    ext Q
    simp [spineQuadVal_def, dotProduct, Matrix.mulVec]
  rw [hexp]
  fun_prop

/-- The well-rounded spine `wellRoundedSpine n` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_wellRoundedSpine (n : ℕ) :
    IsClosed (wellRoundedSpine n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · convert isClosed_univ
    ext Q
    simp [Subsingleton.elim Q 1, one_mem_wellRoundedSpine 0]
  · have _hne : NeZero n := ⟨hn.ne'⟩
    rw [← closure_subset_iff_isClosed]
    intro Q₀ hQ₀_cl
    have hclosed_base : IsClosed {Q : Matrix (Fin n) (Fin n) ℝ | Q.PosSemidef ∧ Q.det = 1} :=
      isClosed_setOfPred_posSemidef.inter (isClosed_eq continuous_id.matrix_det continuous_const)
    have hsub_base : wellRoundedSpine n ⊆
        {Q : Matrix (Fin n) (Fin n) ℝ | Q.PosSemidef ∧ Q.det = 1} :=
      fun _ hQ ↦ ⟨hQ.1.1.posSemidef, hQ.2⟩
    have hQ₀_base : Q₀.PosSemidef ∧ Q₀.det = 1 :=
      (closure_minimal hsub_base hclosed_base) hQ₀_cl
    have hQ₀_pos : Q₀.PosDef :=
      hQ₀_base.1.posDef_iff_det_ne_zero.mpr (hQ₀_base.2.symm ▸ one_ne_zero)
    refine ⟨⟨hQ₀_pos, ?_⟩, hQ₀_base.2⟩
    obtain ⟨c, hc_pos, hcoerc⟩ := exists_coercive_of_posDef hQ₀_pos
    obtain ⟨v₀, hv₀⟩ := nonempty_spineMinVectors_of_posDef hQ₀_pos
    let Rmax : ℝ := 2 * (|Q₀ 0 0| + 1) / c
    let F : Set (Fin n → ℤ) := {v : Fin n → ℤ | v ≠ 0 ∧ ∑ r : Fin n, (v r : ℝ) ^ 2 ≤ Rmax}
    let Fbad : Set (Fin n → ℤ) := {v ∈ F | v ∉ spineMinVectors Q₀}
    have hF_fin : F.Finite := (finite_setOf_sum_sq_le Rmax).subset fun _ hv ↦ hv.2
    have hFbad_fin : Fbad.Finite := hF_fin.subset fun _ hv ↦ hv.1
    let W₁ : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Q | (∑ i : Fin n, ∑ j : Fin n, |Q i j - Q₀ i j|) < c / 2}
    let W₂ : Set (Matrix (Fin n) (Fin n) ℝ) := {Q | Q 0 0 < |Q₀ 0 0| + 1}
    let W₃ : Set (Matrix (Fin n) (Fin n) ℝ) :=
      ⋂ v ∈ Fbad, {Q | spineQuadVal Q v₀ < spineQuadVal Q v}
    have hW_open : IsOpen (W₁ ∩ W₂ ∩ W₃) :=
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (continuous_id.matrix_elem 0 0) continuous_const)).inter
        (hFbad_fin.isOpen_biInter fun v _ ↦
          isOpen_lt (continuous_spineQuadVal v₀) (continuous_spineQuadVal v))
    have hQ₀_W : Q₀ ∈ W₁ ∩ W₂ ∩ W₃ := by
      refine ⟨⟨?_, ?_⟩, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
      · change (∑ i : Fin n, ∑ j : Fin n, |Q₀ i j - Q₀ i j|) < c / 2
        simp [hc_pos]
      · change Q₀ 0 0 < |Q₀ 0 0| + 1
        linarith [le_abs_self (Q₀ 0 0)]
      · change spineQuadVal Q₀ v₀ < spineQuadVal Q₀ v
        by_contra hge
        push Not at hge
        exact hv.2 ⟨hv.1.1, fun w hw ↦ hge.trans (hv₀.2 w hw)⟩
    obtain ⟨Q, hQ_W, hQ_sp⟩ := mem_closure_iff.mp hQ₀_cl (W₁ ∩ W₂ ∩ W₃) hW_open hQ₀_W
    have hmin_sub : spineMinVectors Q ⊆ spineMinVectors Q₀ := by
      intro v hv
      have he₀_ne : (Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) ≠ 0 :=
        fun h0 ↦ by simpa using congrFun h0 0
      have hv_top : spineQuadVal Q v < |Q₀ 0 0| + 1 := by
        have hle := hv.2 (Pi.single (0 : Fin n) (1 : ℤ)) he₀_ne
        rw [spineQuadVal_single_one] at hle
        exact hle.trans_lt hQ_W.1.2
      have hv_low : (c / 2) * (∑ r : Fin n, (v r : ℝ) ^ 2) ≤ spineQuadVal Q v := by
        have hdiff := (abs_le.mp (abs_spineQuadVal_sub_le Q Q₀ v)).1
        have hsum_le :
            (∑ i : Fin n, ∑ j : Fin n, |Q i j - Q₀ i j|) * (∑ r : Fin n, (v r : ℝ) ^ 2) ≤
              (c / 2) * (∑ r : Fin n, (v r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hQ_W.1.1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hQ₀_low : c * (∑ r : Fin n, (v r : ℝ) ^ 2) ≤ spineQuadVal Q₀ v := by
          rw [spineQuadVal_def]
          exact hcoerc (Int.cast ∘ v)
        linarith
      have hv_F : v ∈ F := ⟨hv.1, (le_div_iff₀ hc_pos).mpr (by linarith)⟩
      by_contra hv_not
      exact not_le_of_gt (Set.mem_iInter₂.mp hQ_W.2 v ⟨hv_F, hv_not⟩) (hv.2 v₀ hv₀.1)
    have hspan_le : minimalVectorSpan Q ≤ minimalVectorSpan Q₀ :=
      Submodule.span_mono (Set.image_mono hmin_sub)
    rw [hQ_sp.1.2] at hspan_le
    exact top_unique hspan_le

/-! ### 2. Hermite–Siegel reduction and Ash–Soulé `SL(n, ℤ)`-cocompactness -/

private abbrev slRealMat {n : ℕ} (γ : SL(n, ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1

private def hermiteBlockLift {m : ℕ} (q : Fin m → ℤ) (γs : SL(m, ℤ)) : SL(m + 1, ℤ) :=
  ⟨Matrix.of (Fin.cases (Fin.cases 1 (fun j ↦ -q j)) (fun i ↦ Fin.cases 0 (fun j ↦ γs.1 i j))), by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
    · have hsub :
          (Matrix.of (Fin.cases (Fin.cases 1 (fun j ↦ -q j))
            (fun i ↦ Fin.cases 0 (fun j ↦ γs.1 i j)))).submatrix
            Fin.succ Fin.succ = γs.1 := by
        ext i j
        simp
      simp only [Fin.val_zero, pow_zero, Matrix.of_apply, Fin.cases_zero, one_mul,
        Fin.succAbove_zero, hsub, γs.2]
    · intro i _ hi0
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      simp
    · intro h0
      exact absurd (Finset.mem_univ 0) h0⟩

private lemma slRealMat_hermiteBlockLift_mulVec {m : ℕ} (q : Fin m → ℤ) (γs : SL(m, ℤ))
    (x : Fin (m + 1) → ℝ) :
    (slRealMat (hermiteBlockLift q γs)).mulVec x =
      (Fin.cons (x 0 - ∑ j : Fin m, (q j : ℝ) * x j.succ)
        ((slRealMat γs).mulVec (fun j ↦ x j.succ)) : Fin (m + 1) → ℝ) := by
  ext r
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · have h00 : slRealMat (hermiteBlockLift q γs) 0 0 = 1 := by
      change (((hermiteBlockLift q γs).1 0 0 : ℤ) : ℝ) = 1
      simp [hermiteBlockLift]
    have h0s : ∀ j : Fin m, slRealMat (hermiteBlockLift q γs) 0 j.succ = -(q j : ℝ) := by
      intro j
      change (((hermiteBlockLift q γs).1 0 j.succ : ℤ) : ℝ) = -(q j : ℝ)
      simp [hermiteBlockLift]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h00, h0s, one_mul, neg_mul,
      Finset.sum_neg_distrib, Fin.cons_zero]
    ring
  · have hs0 : slRealMat (hermiteBlockLift q γs) i.succ 0 = 0 := by
      change (((hermiteBlockLift q γs).1 i.succ 0 : ℤ) : ℝ) = 0
      simp [hermiteBlockLift]
    have hss : ∀ j : Fin m, slRealMat (hermiteBlockLift q γs) i.succ j.succ = slRealMat γs i j :=
      fun _ ↦ rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hs0, hss, zero_mul, zero_add,
      Fin.cons_succ]

private def hermiteUnipotentLift {m : ℕ} (u : Fin m → ℝ) (Zs : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases 1 u) (fun i ↦ Fin.cases 0 (fun j ↦ Zs i j)))

private lemma hermiteUnipotentLift_mulVec_zero {m : ℕ} (u : Fin m → ℝ)
    (Zs : Matrix (Fin m) (Fin m) ℝ) (x : Fin (m + 1) → ℝ) :
    (hermiteUnipotentLift u Zs).mulVec x 0 = x 0 + ∑ j : Fin m, u j * x j.succ := by
  simp [hermiteUnipotentLift, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma hermiteUnipotentLift_mulVec_succ {m : ℕ} (u : Fin m → ℝ)
    (Zs : Matrix (Fin m) (Fin m) ℝ) (x : Fin (m + 1) → ℝ) (i : Fin m) :
    (hermiteUnipotentLift u Zs).mulVec x i.succ = Zs.mulVec (fun j ↦ x j.succ) i := by
  simp [hermiteUnipotentLift, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma isUnipotentUpperTriangular_hermiteUnipotentLift {m : ℕ} (u : Fin m → ℝ)
    {Zs : Matrix (Fin m) (Fin m) ℝ} (hZs : Zs.IsUnipotentUpperTriangular) :
    (hermiteUnipotentLift u Zs).IsUnipotentUpperTriangular := by
  rw [Matrix.isUnipotentUpperTriangular_def]
  refine ⟨fun i j hij ↦ ?_, Fin.cases (by simp [hermiteUnipotentLift]) (fun i ↦ ?_)⟩
  · refine Fin.cases (fun hlt ↦ absurd hlt (Fin.not_lt_zero j)) (fun i' hlt ↦ ?_) i hij
    refine Fin.cases (fun _ ↦ by simp [hermiteUnipotentLift]) (fun j' hlt' ↦ ?_) j hlt
    simpa [hermiteUnipotentLift] using hZs.apply_of_lt (Fin.succ_lt_succ_iff.mp hlt')
  · simpa [hermiteUnipotentLift] using hZs.apply_diag i

private def hermiteSwap01 {m : ℕ} (hm : 0 < m) : SL(m + 1, ℤ) :=
  let j₁ : Fin (m + 1) := Fin.succ ⟨0, hm⟩
  ⟨Matrix.transvection j₁ 0 1 * Matrix.transvection 0 j₁ (-1) * Matrix.transvection j₁ 0 1, by
    rw [Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transvection_of_ne (Fin.succ ⟨0, hm⟩) 0 (Fin.succ_ne_zero _) 1,
      Matrix.det_transvection_of_ne 0 (Fin.succ ⟨0, hm⟩) (Fin.succ_ne_zero _).symm (-1),
      mul_one, mul_one]⟩

private lemma hermiteSwap01_mulVec_e0 {m : ℕ} (hm : 0 < m) :
    (hermiteSwap01 hm).1.mulVec (Pi.single 0 1) = Pi.single (Fin.succ ⟨0, hm⟩) 1 := by
  let j₀ : Fin (m + 1) := 0
  let j₁ : Fin (m + 1) := Fin.succ ⟨0, hm⟩
  have hj0 : j₁ ≠ j₀ := Fin.succ_ne_zero _
  let T₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.transvection j₁ j₀ 1
  let S₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.transvection j₀ j₁ (-1)
  let T₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := S₀ * T₁
  have hT₁_0 : T₁ j₀ j₀ = 1 := by simp [T₁, Matrix.transvection, hj0]
  have hT₁_1 : T₁ j₁ j₀ = 1 := by simp [T₁, Matrix.transvection, hj0]
  have hT₂_0 : T₂ j₀ j₀ = 0 := by
    dsimp [T₂, S₀]
    rw [Matrix.transvection_mul_apply_same, hT₁_0, hT₁_1]
    ring
  have hT₂_1 : T₂ j₁ j₀ = 1 := by
    dsimp [T₂, S₀]
    rw [Matrix.transvection_mul_apply_of_ne j₀ j₁ j₁ j₀ hj0, hT₁_1]
  rw [Matrix.mulVec_single_one]
  ext r
  let e₁ : Fin (m + 1) → ℤ := Pi.single j₁ 1
  change (T₁ * S₀ * T₁) r j₀ = e₁ r
  rw [Matrix.mul_assoc]
  change (T₁ * T₂) r j₀ = e₁ r
  by_cases hr1 : r = j₁
  · subst hr1
    rw [Matrix.transvection_mul_apply_same, hT₂_1, hT₂_0]
    simp [e₁]
  · by_cases hr0 : r = j₀
    · subst hr0
      rw [Matrix.transvection_mul_apply_of_ne j₁ j₀ j₀ j₀ hj0.symm, hT₂_0]
      simp [e₁, hj0.symm]
    · rw [Matrix.transvection_mul_apply_of_ne j₁ j₀ r j₀ hr1]
      dsimp [T₂, S₀]
      rw [Matrix.transvection_mul_apply_of_ne j₀ j₁ r j₀ hr0]
      have hT₁_r : T₁ r j₀ = 0 := by simp [T₁, Matrix.transvection, hr0, Ne.symm hr1]
      rw [hT₁_r]
      simp [e₁, hr1]

private lemma eq_of_isSymm_of_quad_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hq : ∀ x : Fin n → ℝ, dotProduct x (A.mulVec x) = dotProduct x (B.mulVec x)) :
    A = B := by
  ext i j
  have hpol : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M →
      dotProduct (Pi.single i 1 + Pi.single j 1) (M.mulVec (Pi.single i 1 + Pi.single j 1)) -
        dotProduct (Pi.single i 1) (M.mulVec (Pi.single i 1)) -
        dotProduct (Pi.single j 1) (M.mulVec (Pi.single j 1)) = 2 * M i j := by
    intro M hM
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one,
      single_dotProduct, one_mul, Matrix.col_apply]
    have hji : M j i = M i j := congrFun (congrFun hM i) j
    linarith [hji]
  linarith [hpol A hA, hpol B hB, hq (Pi.single i 1 + Pi.single j 1),
    hq (Pi.single i 1), hq (Pi.single j 1)]

private lemma quad_ut_diag_ut {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (x : Fin n → ℝ) :
    dotProduct x ((Zᵀ * Matrix.diagonal w * Z).mulVec x) =
      ∑ k : Fin n, w k * (Z.mulVec x k) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_succ_split {m : ℕ} {Q₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ₁ : Q₁ᵀ = Q₁) (y₀ : ℝ) (u : Fin m → ℝ) :
    let a : ℝ := Q₁ 0 0
    let b : Fin m → ℝ := fun j ↦ Q₁ 0 j.succ
    let Qsub : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Q₁ i.succ j.succ - a⁻¹ * b i * b j
    dotProduct (Fin.cons y₀ u : Fin (m + 1) → ℝ) (Q₁.mulVec (Fin.cons y₀ u : Fin (m + 1) → ℝ)) =
      a * y₀ ^ 2 + 2 * y₀ * dotProduct b u +
        (dotProduct u (Qsub.mulVec u) + a⁻¹ * (dotProduct b u) ^ 2) := by
  intro a b Qsub
  have hcol0 : ∀ i : Fin m, Q₁ i.succ 0 = b i := fun i ↦ congrFun (congrFun hQ₁ 0) i.succ
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hcol0,
    Qsub, Matrix.of_apply, a, b]
  have hmid : ∑ i : Fin m, u i * (Q₁ 0 i.succ * y₀ + ∑ j : Fin m, Q₁ i.succ j.succ * u j) =
      y₀ * ∑ i : Fin m, Q₁ 0 i.succ * u i +
        ∑ i : Fin m, u i * ∑ j : Fin m, Q₁ i.succ j.succ * u j := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq_sum : (Q₁ 0 0)⁻¹ * (∑ i : Fin m, Q₁ 0 i.succ * u i) ^ 2 =
      ∑ i : Fin m, u i * ∑ j : Fin m, (Q₁ 0 0)⁻¹ * Q₁ 0 i.succ * Q₁ 0 j.succ * u j := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : ∑ i : Fin m, u i * ∑ j : Fin m,
        (Q₁ i.succ j.succ - (Q₁ 0 0)⁻¹ * Q₁ 0 i.succ * Q₁ 0 j.succ) * u j =
      (∑ i : Fin m, u i * ∑ j : Fin m, Q₁ i.succ j.succ * u j) -
        (Q₁ 0 0)⁻¹ * (∑ i : Fin m, Q₁ 0 i.succ * u i) ^ 2 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hsq_sum]
  rw [hmid, hsub]
  ring

private lemma schur_posDef {m : ℕ} {Q₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ₁ : Q₁.PosDef) :
    (Matrix.of fun i j : Fin m ↦
      Q₁ i.succ j.succ - (Q₁ 0 0)⁻¹ * Q₁ 0 i.succ * Q₁ 0 j.succ).PosDef := by
  have ha_ne : Q₁ 0 0 ≠ 0 := hQ₁.diag_pos.ne'
  have hsym : Q₁ᵀ = Q₁ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ₁.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    have hij : Q₁ j.succ i.succ = Q₁ i.succ j.succ := congrFun (congrFun hsym i.succ) j.succ
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hij]
    ring
  · let b : Fin m → ℝ := fun j ↦ Q₁ 0 j.succ
    let y₀ : ℝ := -(Q₁ 0 0)⁻¹ * dotProduct b x
    let y : Fin (m + 1) → ℝ := Fin.cons y₀ x
    have hy_ne : y ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      exact fun h0 ↦ hj (by simpa [y] using congrFun h0 j.succ)
    have hpos := hQ₁.dotProduct_mulVec_pos hy_ne
    have hsplit := quad_succ_split hsym y₀ x
    have hzero : Q₁ 0 0 * y₀ ^ 2 + 2 * y₀ * dotProduct b x + (Q₁ 0 0)⁻¹ * (dotProduct b x) ^ 2 =
        0 := by
      simp only [y₀]
      field_simp [ha_ne]
      ring
    rw [star_trivial] at hpos ⊢
    change dotProduct y (Q₁.mulVec y) > 0 at hpos
    dsimp only [y] at hpos
    linarith

private lemma exists_hermite_siegel_reduction (n : ℕ) :
    ∀ {Q : Matrix (Fin n) (Fin n) ℝ}, Q.PosDef →
      ∃ (γ : SL(n, ℤ)) (w : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
        (∀ i, 0 < w i) ∧
        Z.IsUnipotentUpperTriangular ∧
        (∀ i j : Fin n, i < j → |Z i j| ≤ 1 / 2) ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n), (3 / 4 : ℝ) * w i ≤ w ⟨i.1 + 1, hi⟩) ∧
        (slRealMat γ)ᵀ * Q * slRealMat γ = Zᵀ * Matrix.diagonal w * Z := by
  induction n with
  | zero =>
    intro Q _
    exact ⟨1, Fin.elim0, 1, fun i ↦ i.elim0, Matrix.isUnipotentUpperTriangular_one,
      fun i ↦ i.elim0, fun i ↦ i.elim0, Subsingleton.elim _ _⟩
  | succ m ih =>
    intro Q hQ
    let e₀ : Fin (m + 1) → ℤ := Pi.single 0 1
    let Orb : Set (Fin (m + 1) → ℤ) :=
      {v | (∃ γ : SL(m + 1, ℤ), γ.1.mulVec e₀ = v) ∧ spineQuadVal Q v ≤ spineQuadVal Q e₀}
    have hOrb_fin : Orb.Finite :=
      (finite_setOf_spineQuadVal_le hQ (spineQuadVal Q e₀)).subset fun _ hv ↦ hv.2
    obtain ⟨v₁, hv₁_tf, hv₁_min⟩ := Finset.exists_min_image hOrb_fin.toFinset (spineQuadVal Q)
      ((Set.Finite.toFinset_nonempty hOrb_fin).mpr ⟨e₀, ⟨1, by simp⟩, le_rfl⟩)
    obtain ⟨⟨γ₁, hγ₁_e₀⟩, hv₁_le⟩ := (Set.Finite.mem_toFinset hOrb_fin).mp hv₁_tf
    let Q₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (slRealMat γ₁)ᵀ * Q * slRealMat γ₁
    have hQ₁_pos : Q₁.PosDef := (posDef_conj_sl_iff Q γ₁).mpr hQ
    have hQ₁_symm : Q₁ᵀ = Q₁ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ₁_pos.1
    have hQ₁_min : ∀ δ : SL(m + 1, ℤ), Q₁ 0 0 ≤ spineQuadVal Q₁ (δ.1.mulVec e₀) := by
      intro δ
      have h00 : Q₁ 0 0 = spineQuadVal Q v₁ := by
        rw [← spineQuadVal_single_one Q₁ 0, spineQuadVal_conj_sl, hγ₁_e₀]
      have hδ : spineQuadVal Q₁ (δ.1.mulVec e₀) = spineQuadVal Q ((γ₁ * δ).1.mulVec e₀) := by
        rw [spineQuadVal_conj_sl, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]
      rw [h00, hδ]
      by_cases hle : spineQuadVal Q ((γ₁ * δ).1.mulVec e₀) ≤ spineQuadVal Q e₀
      · exact hv₁_min _ ((Set.Finite.mem_toFinset hOrb_fin).mpr ⟨⟨γ₁ * δ, rfl⟩, hle⟩)
      · push Not at hle
        exact hv₁_le.trans hle.le
    let a : ℝ := Q₁ 0 0
    have ha_pos : 0 < a := hQ₁_pos.diag_pos
    let b : Fin m → ℝ := fun j ↦ Q₁ 0 j.succ
    let Qsub : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Q₁ i.succ j.succ - a⁻¹ * b i * b j
    obtain ⟨γs, ws, Zs, hws_pos, hZs_uni, hZs_le, hws_adj, hQsub_eq⟩ := ih (schur_posDef hQ₁_pos)
    let b' : Fin m → ℝ := (slRealMat γs)ᵀ.mulVec b
    let q : Fin m → ℤ := fun j ↦ round (a⁻¹ * b' j)
    let uZ : Fin m → ℝ := fun j ↦ a⁻¹ * b' j - (q j : ℝ)
    let Γ : SL(m + 1, ℤ) := hermiteBlockLift q γs
    let w : Fin (m + 1) → ℝ := Fin.cons a ws
    let Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hermiteUnipotentLift uZ Zs
    have hw_pos : ∀ i, 0 < w i := Fin.cases ha_pos hws_pos
    have hZ_uni : Z.IsUnipotentUpperTriangular :=
      isUnipotentUpperTriangular_hermiteUnipotentLift uZ hZs_uni
    have hZ_le : ∀ i j : Fin (m + 1), i < j → |Z i j| ≤ 1 / 2 := by
      intro i j hij
      refine Fin.cases (fun hlt ↦ ?_) (fun i' hlt ↦ ?_) i hij
      · refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl 0)) (fun j' _ ↦ ?_) j hlt
        simpa [Z, hermiteUnipotentLift, uZ, q] using abs_sub_round (a⁻¹ * b' j')
      · refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero _)) (fun j' hlt' ↦ ?_) j hlt
        simpa [Z, hermiteUnipotentLift] using hZs_le i' j' (Fin.succ_lt_succ_iff.mp hlt')
    have hfac : (slRealMat (γ₁ * Γ))ᵀ * Q * slRealMat (γ₁ * Γ) = Zᵀ * Matrix.diagonal w * Z := by
      have hstep1 : (slRealMat (γ₁ * Γ))ᵀ * Q * slRealMat (γ₁ * Γ) =
          (slRealMat Γ)ᵀ * Q₁ * slRealMat Γ := by
        have hmul_sl : slRealMat (γ₁ * Γ) = slRealMat γ₁ * slRealMat Γ := by simp [slRealMat]
        rw [hmul_sl]
        simp [Q₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hstep1]
      apply eq_of_isSymm_of_quad_eq
      · simp [Matrix.transpose_mul, hQ₁_symm, Matrix.mul_assoc]
      · simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      · intro x
        let xs : Fin m → ℝ := fun j ↦ x j.succ
        let u : Fin m → ℝ := (slRealMat γs).mulVec xs
        let t : ℝ := x 0 - ∑ j : Fin m, (q j : ℝ) * xs j
        have hΓx : (slRealMat Γ).mulVec x = (Fin.cons t u : Fin (m + 1) → ℝ) :=
          slRealMat_hermiteBlockLift_mulVec q γs x
        have hbu : ∑ j : Fin m, b' j * xs j = dotProduct b u := by
          change dotProduct b' xs = dotProduct b ((slRealMat γs).mulVec xs)
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        have hZx_zero : Z.mulVec x 0 = t + a⁻¹ * dotProduct b u := by
          dsimp only [Z]
          rw [hermiteUnipotentLift_mulVec_zero]
          have hsum_uZ : ∑ j : Fin m, uZ j * x j.succ =
              a⁻¹ * dotProduct b u - ∑ j : Fin m, (q j : ℝ) * xs j := by
            simp only [uZ, sub_mul, Finset.sum_sub_distrib, xs]
            congr 1
            rw [← hbu, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_uZ]
          dsimp only [t]
          ring
        have hZx_succ : ∀ i : Fin m, Z.mulVec x i.succ = Zs.mulVec xs i :=
          hermiteUnipotentLift_mulVec_succ uZ Zs x
        have hlhs_q : dotProduct x (((slRealMat Γ)ᵀ * Q₁ * slRealMat Γ).mulVec x) =
            a * t ^ 2 + 2 * t * dotProduct b u +
              (dotProduct u (Qsub.mulVec u) + a⁻¹ * (dotProduct b u) ^ 2) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hΓx]
          exact quad_succ_split hQ₁_symm t u
        have hrhs_q : dotProduct x ((Zᵀ * Matrix.diagonal w * Z).mulVec x) =
            a * (t + a⁻¹ * dotProduct b u) ^ 2 + dotProduct u (Qsub.mulVec u) := by
          rw [quad_ut_diag_ut, Fin.sum_univ_succ]
          simp only [w, Fin.cons_zero, Fin.cons_succ, hZx_zero, hZx_succ]
          congr 1
          rw [← quad_ut_diag_ut, ← hQsub_eq]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hlhs_q, hrhs_q]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        field_simp [ha_ne]
        ring
    have hw_adj : ∀ (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1),
        (3 / 4 : ℝ) * w i ≤ w ⟨i.1 + 1, hi⟩ := by
      intro i hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · have hm : 0 < m := Nat.lt_of_succ_lt_succ hi
        let j₁ : Fin (m + 1) := Fin.succ ⟨0, hm⟩
        have hj₁_eq : (⟨(0 : Fin (m + 1)).1 + 1, hi⟩ : Fin (m + 1)) = j₁ := rfl
        rw [hj₁_eq]
        have ha_le : a ≤ ((slRealMat (γ₁ * Γ))ᵀ * Q * slRealMat (γ₁ * Γ)) j₁ j₁ := by
          have h11 := hQ₁_min (Γ * hermiteSwap01 hm)
          rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
            hermiteSwap01_mulVec_e0 hm, ← spineQuadVal_conj_sl, spineQuadVal_single_one] at h11
          have hmul : slRealMat (γ₁ * Γ) = slRealMat γ₁ * slRealMat Γ := by simp [slRealMat]
          simpa [a, Q₁, j₁, hmul, Matrix.transpose_mul, Matrix.mul_assoc] using h11
        rw [hfac] at ha_le
        have h11_val : (Zᵀ * Matrix.diagonal w * Z) j₁ j₁ =
            a * (Z 0 j₁) ^ 2 + ws ⟨0, hm⟩ := by
          have hq1 := quad_ut_diag_ut Z w (Pi.single j₁ 1)
          have hdiag_j₁ : dotProduct (Pi.single j₁ (1 : ℝ))
              ((Zᵀ * Matrix.diagonal w * Z).mulVec (Pi.single j₁ 1)) =
              (Zᵀ * Matrix.diagonal w * Z) j₁ j₁ := by simp
          rw [hdiag_j₁, Fin.sum_univ_succ] at hq1
          rw [hq1]
          simp only [w, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec_single_one, Matrix.col_apply]
          congr 1
          rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
          · have hZ1 : Z j₁ j₁ = 1 := hZ_uni.apply_diag j₁
            change ws ⟨0, hm⟩ * (Z j₁ j₁) ^ 2 = ws ⟨0, hm⟩
            rw [hZ1]
            ring
          · intro x _ hxk
            have hlt : j₁ < x.succ := by
              change 1 < x.1 + 1
              have hx0 : x.1 ≠ 0 := fun h0 ↦ hxk (Fin.ext h0)
              omega
            rw [hZ_uni.apply_of_lt hlt]
            ring
          · intro h0
            exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) h0
        rw [h11_val] at ha_le
        have hZ01_sq : (Z 0 j₁) ^ 2 ≤ 1 / 4 := by
          have hsq := sq_le_sq.mpr
            (show |Z 0 j₁| ≤ |1 / 2| by simpa using hZ_le 0 j₁ (Fin.succ_pos _))
          norm_num at hsq
          exact hsq
        change (3 / 4 : ℝ) * a ≤ ws ⟨0, hm⟩
        nlinarith
      · exact hws_adj k (Nat.lt_of_succ_lt_succ hi)
    exact ⟨γ₁ * Γ, w, Z, hw_pos, hZ_uni, hZ_le, hw_adj, hfac⟩

/-- **Ash–Soulé `SL(n, ℤ)`-Cocompactness Theorem** (Ash 1984, §2): for every `n : ℕ`, there exists
a compact subset `K ⊆ wellRoundedSpine n` meeting every `SL(n, ℤ)`-orbit in `wellRoundedSpine n`. -/
theorem exists_compact_fundamental_set_wellRoundedSpine (n : ℕ) :
    ∃ K : Set (Matrix (Fin n) (Fin n) ℝ),
      IsCompact K ∧ K ⊆ wellRoundedSpine n ∧
        ∀ Q ∈ wellRoundedSpine n, ∃ γ : SL(n, ℤ),
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 ∈ K := by
  let Bn : ℝ := (n : ℝ) * (4 / 3 : ℝ) ^ (n ^ 2)
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := wellRoundedSpine n ∩ (Set.Icc (-Bn) Bn).matrix
  refine ⟨K, (isCompact_Icc.matrix).inter_left (isClosed_wellRoundedSpine n),
    Set.inter_subset_left, fun Q hQ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, (mem_wellRoundedSpine_conj_sl_iff Q 1).mpr hQ, fun i ↦ i.elim0⟩
  · have _hne : NeZero n := ⟨hn.ne'⟩
    obtain ⟨γ, w, Z, hw_pos, hZ_uni, hZ_le, hw_adj, hfac⟩ :=
      exists_hermite_siegel_reduction n hQ.1.1
    let Q' : Matrix (Fin n) (Fin n) ℝ := (slRealMat γ)ᵀ * Q * slRealMat γ
    have hQ'_sp : Q' ∈ wellRoundedSpine n := (mem_wellRoundedSpine_conj_sl_iff Q γ).mpr hQ
    refine ⟨γ, hQ'_sp, fun a b ↦ ?_⟩
    have hw_prod : ∏ i : Fin n, w i = 1 := by
      have hdet := congrArg Matrix.det hfac
      change Q'.det = (Zᵀ * Matrix.diagonal w * Z).det at hdet
      rw [hQ'_sp.2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hZ_uni.det_eq_one,
        Matrix.det_diagonal, one_mul, mul_one] at hdet
      exact hdet.symm
    have hw0_ge : 1 ≤ w 0 := by
      have he0_ne : (Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) ≠ 0 :=
        fun h0 ↦ by simpa using congrFun h0 0
      have h00_ge : 1 ≤ Q' 0 0 := by
        rw [← spineQuadVal_single_one Q' 0]
        exact (one_le_spineArithMin_of_mem_wellRoundedSpine hQ'_sp).trans
          (spineArithMin_le_spineQuadVal hQ'_sp.1.1 he0_ne)
      have h00_eq : Q' 0 0 = w 0 := by
        have hq0 := quad_ut_diag_ut Z w (Pi.single 0 1)
        have hdiag0 : dotProduct (Pi.single (0 : Fin n) (1 : ℝ))
            ((Zᵀ * Matrix.diagonal w * Z).mulVec (Pi.single 0 1)) = Q' 0 0 := by
          change _ = ((slRealMat γ)ᵀ * Q * slRealMat γ) 0 0
          rw [hfac]
          simp
        rw [hdiag0, Finset.sum_eq_single 0] at hq0
        · simpa [hZ_uni.apply_diag 0] using hq0
        · intro k _ hk0
          have hZk0 : Z k 0 = 0 := hZ_uni.apply_of_lt (Fin.pos_iff_ne_zero.mpr hk0)
          simp [hZk0]
        · intro h0
          exact absurd (Finset.mem_univ 0) h0
      rwa [← h00_eq]
    have hw_low : ∀ i : Fin n, (3 / 4 : ℝ) ^ n ≤ w i := by
      have hstep : ∀ k : ℕ, (hk : k < n) → (3 / 4 : ℝ) ^ k ≤ w ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk
          simpa using hw0_ge
        | succ k ihk =>
          intro hk
          have hk' : k < n := Nat.lt_of_succ_lt hk
          rw [pow_succ']
          linarith [hw_adj ⟨k, hk'⟩ hk, ihk hk']
      exact fun i ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num) i.2.le).trans (hstep i.1 i.2)
    have hw_up : ∀ j : Fin n, w j ≤ (4 / 3 : ℝ) ^ (n ^ 2) := by
      intro j
      have herase : ((3 / 4 : ℝ) ^ n) ^ (n - 1) ≤ ∏ i ∈ Finset.univ.erase j, w i := by
        have hcard : (Finset.univ.erase j).card = n - 1 := by simp
        rw [← hcard, ← Finset.prod_const]
        gcongr with i _
        exact hw_low i
      have hexp_le : (3 / 4 : ℝ) ^ (n ^ 2) ≤ ((3 / 4 : ℝ) ^ n) ^ (n - 1) := by
        rw [← pow_mul]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        rw [sq]
        exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hmul_one : w j * (3 / 4 : ℝ) ^ (n ^ 2) ≤ 1 := by
        calc
          w j * (3 / 4 : ℝ) ^ (n ^ 2) ≤ w j * ∏ i ∈ Finset.univ.erase j, w i :=
            mul_le_mul_of_nonneg_left (hexp_le.trans herase) (hw_pos j).le
          _ = ∏ i : Fin n, w i := Finset.mul_prod_erase Finset.univ w (Finset.mem_univ j)
          _ = 1 := hw_prod
      have hinv : (3 / 4 : ℝ) ^ (n ^ 2) * (4 / 3 : ℝ) ^ (n ^ 2) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        w j = w j * ((3 / 4 : ℝ) ^ (n ^ 2) * (4 / 3 : ℝ) ^ (n ^ 2)) := by rw [hinv, mul_one]
        _ = (w j * (3 / 4 : ℝ) ^ (n ^ 2)) * (4 / 3 : ℝ) ^ (n ^ 2) := by ring
        _ ≤ 1 * (4 / 3 : ℝ) ^ (n ^ 2) := mul_le_mul_of_nonneg_right hmul_one (by positivity)
        _ = (4 / 3 : ℝ) ^ (n ^ 2) := one_mul _
    have hZ_abs : ∀ r c : Fin n, |Z r c| ≤ 1 := by
      intro r c
      rcases lt_trichotomy r c with hrc | rfl | hrc
      · exact (hZ_le r c hrc).trans (by norm_num)
      · rw [hZ_uni.apply_diag r]
        norm_num
      · rw [hZ_uni.apply_of_lt hrc]
        norm_num
    have hentry : Q' a b = ∑ i : Fin n, Z i a * w i * Z i b := by
      change ((slRealMat γ)ᵀ * Q * slRealMat γ) a b = _
      rw [hfac, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Matrix.transpose_apply]
      · intro l _ hli
        rw [Matrix.diagonal_apply_ne _ hli, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    change Q' a b ∈ Set.Icc (-Bn) Bn
    rw [Set.mem_Icc, ← abs_le, hentry]
    calc
      |∑ i : Fin n, Z i a * w i * Z i b| ≤ ∑ i : Fin n, |Z i a * w i * Z i b| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (4 / 3 : ℝ) ^ (n ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (hw_pos i)]
        have h1 : |Z i a| * w i ≤ (4 / 3 : ℝ) ^ (n ^ 2) := by
          calc
            |Z i a| * w i ≤ 1 * (4 / 3 : ℝ) ^ (n ^ 2) :=
              mul_le_mul (hZ_abs i a) (hw_up i) (hw_pos i).le zero_le_one
            _ = (4 / 3 : ℝ) ^ (n ^ 2) := one_mul _
        calc
          |Z i a| * w i * |Z i b| ≤ (4 / 3 : ℝ) ^ (n ^ 2) * 1 :=
            mul_le_mul h1 (hZ_abs i b) (abs_nonneg _) (by positivity)
          _ = (4 / 3 : ℝ) ^ (n ^ 2) := mul_one _
      _ = Bn := by simp [Bn]

/-! ### 3. The `SL(n, ℤ)`-equivariant Soulé–Ash retraction onto `wellRoundedSpine n` -/

/-- The **Soulé–Ash `SL(n, ℤ)`-equivariant retraction** from unit-determinant positive-definite
symmetric real matrices onto `wellRoundedSpine n`, obtained by iterating `souleCriticalStep` `n`
times. -/
noncomputable def souleAshRetract (n : ℕ)
    (Q : {Q : Matrix (Fin n) (Fin n) ℝ // Q.PosDef ∧ Q.det = 1}) : wellRoundedSpine n :=
  ⟨souleCriticalStep^[n] Q.1,
    let h := isWellRoundedForm_iterate_souleCriticalStep Q.2.1
    ⟨h.1, h.2.trans Q.2.2⟩⟩

/-- `souleAshRetract n` lands in `wellRoundedSpine n`. -/
theorem souleAshRetract_mem (n : ℕ)
    (Q : {Q : Matrix (Fin n) (Fin n) ℝ // Q.PosDef ∧ Q.det = 1}) :
    (souleAshRetract n Q).1 ∈ wellRoundedSpine n :=
  (souleAshRetract n Q).2

/-- **Retraction identity**: `souleAshRetract n` restricts to the identity on
`wellRoundedSpine n`. -/
theorem souleAshRetract_eq_self_of_mem (n : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef ∧ Q.det = 1) (hmem : Q ∈ wellRoundedSpine n) :
    (souleAshRetract n ⟨Q, hQ⟩).1 = Q := by
  have hit : ∀ t : ℕ, souleCriticalStep^[t] Q = Q := by
    intro t
    induction t with
    | zero => rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply', iht, souleCriticalStep_of_isWellRoundedForm hmem.1]
  exact hit n

/-- **Strict `SL(n, ℤ)`-equivariance**: `souleAshRetract n` commutes with conjugation by every
`γ : SL(n, ℤ)`. -/
theorem souleAshRetract_conj_sl (n : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef ∧ Q.det = 1) (γ : SL(n, ℤ)) :
    (souleAshRetract n
      ⟨(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1,
        ⟨(posDef_conj_sl_iff Q γ).mpr hQ.1, by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).2, hQ.2, one_mul, mul_one]⟩⟩).1 =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ *
        (souleAshRetract n ⟨Q, hQ⟩).1 *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 := by
  have hit : ∀ t : ℕ,
      souleCriticalStep^[t]
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) =
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ *
          (souleCriticalStep^[t] Q) *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht]
      exact souleCriticalStep_conj_sl (souleCriticalStep^[t] Q) γ
  exact hit n

/-! ### 4. Rank-`2` witnesses and stretched-diagonal sharpness counterexample -/

/-- The unit-determinant positive-definite hexagonal (`A_2`) form in rank `2`, with diagonal
entries `2 / √3` and off-diagonal entries `1 / √3`. -/
noncomputable def hexSpine2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 / Real.sqrt 3 else 1 / Real.sqrt 3

private lemma hexSpine2_diag (i : Fin 2) : hexSpine2 i i = 2 / Real.sqrt 3 := by
  simp [hexSpine2]

private lemma hexSpine2_zero_one : hexSpine2 0 1 = 1 / Real.sqrt 3 := by
  simp [hexSpine2, (by decide : (0 : Fin 2) ≠ 1)]

private lemma hexSpine2_one_zero : hexSpine2 1 0 = 1 / Real.sqrt 3 := by
  simp [hexSpine2, (by decide : (1 : Fin 2) ≠ 0)]

/-- `hexSpine2` has unit determinant. -/
theorem det_hexSpine2 : hexSpine2.det = 1 := by
  rw [Matrix.det_fin_two, hexSpine2_diag 0, hexSpine2_diag 1, hexSpine2_zero_one,
    hexSpine2_one_zero]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith

/-- `hexSpine2` is positive-definite. -/
theorem posDef_hexSpine2 : hexSpine2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · simp [Matrix.conjTranspose_apply, hexSpine2_zero_one, hexSpine2_one_zero]
    · fin_cases j
      · simp [Matrix.conjTranspose_apply, hexSpine2_zero_one, hexSpine2_one_zero]
      · rfl
  · have hquad : dotProduct (star x) (hexSpine2.mulVec x) =
        (Real.sqrt 3)⁻¹ * (2 * (x 0 + x 1 / 2) ^ 2 + (3 / 2 : ℝ) * (x 1) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        hexSpine2_diag, hexSpine2_zero_one, hexSpine2_one_zero]
      ring
    rw [hquad]
    refine mul_pos (by positivity) ?_
    by_contra hle
    push Not at hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2)]
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1

private lemma hexSpine2_quad_ge (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    2 / Real.sqrt 3 ≤ spineQuadVal hexSpine2 v := by
  have hquad : spineQuadVal hexSpine2 v =
      (2 / Real.sqrt 3) * (((v 0) ^ 2 + v 0 * v 1 + (v 1) ^ 2 : ℤ) : ℝ) := by
    rw [spineQuadVal_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      hexSpine2_diag, hexSpine2_zero_one, hexSpine2_one_zero, Function.comp_apply, Int.cast_add,
      Int.cast_mul, Int.cast_pow]
    ring
  have hint_pos : (1 : ℤ) ≤ (v 0) ^ 2 + v 0 * v 1 + (v 1) ^ 2 := by
    have h4 : 4 * ((v 0) ^ 2 + v 0 * v 1 + (v 1) ^ 2) = (2 * v 0 + v 1) ^ 2 + 3 * (v 1) ^ 2 := by
      ring
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        · exact h0
        · exact hv1
      have habs : (1 : ℤ) ≤ |v 0| := Int.one_le_abs hv0
      rw [hv1]
      nlinarith [sq_abs (v 0)]
    · have habs : (1 : ℤ) ≤ |v 1| := Int.one_le_abs hv1
      have hsq1 : (1 : ℤ) ≤ (v 1) ^ 2 := by nlinarith [sq_abs (v 1)]
      nlinarith [sq_nonneg (2 * v 0 + v 1)]
  have hR : (1 : ℝ) ≤ (((v 0) ^ 2 + v 0 * v 1 + (v 1) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint_pos
  rw [hquad]
  exact le_mul_of_one_le_right (by positivity) hR

/-- `hexSpine2` has arithmetic minimum `2 / √3` (`> 1`). -/
theorem spineArithMin_hexSpine2 : spineArithMin hexSpine2 = 2 / Real.sqrt 3 := by
  have he0_mem : Pi.single (0 : Fin 2) (1 : ℤ) ∈ spineMinVectors hexSpine2 := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, fun w hw ↦ ?_⟩
    rw [spineQuadVal_single_one, hexSpine2_diag]
    exact hexSpine2_quad_ge w hw
  rw [← spineQuadVal_eq_spineArithMin_of_mem he0_mem, spineQuadVal_single_one, hexSpine2_diag]

/-- `hexSpine2` belongs to `wellRoundedSpine 2` and satisfies `hexSpine2 ≠ 1`. -/
theorem hexSpine2_mem_wellRoundedSpine :
    hexSpine2 ∈ wellRoundedSpine 2 ∧ hexSpine2 ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨⟨⟨posDef_hexSpine2, ?_⟩, det_hexSpine2⟩, ?_⟩
  · refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    rw [← (Pi.basisFun ℝ (Fin 2)).sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hi_min : Pi.single i (1 : ℤ) ∈ spineMinVectors hexSpine2 := by
      refine ⟨fun h0 ↦ by simpa using congrFun h0 i, fun w hw ↦ ?_⟩
      rw [spineQuadVal_single_one, hexSpine2_diag]
      exact hexSpine2_quad_ge w hw
    refine Submodule.subset_span ⟨Pi.single i 1, hi_min, ?_⟩
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hexSpine2_zero_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    linarith

/-- Concrete non-diagonal ground witness `hexSpine2` for `IsWellRoundedForm`. -/
theorem isWellRoundedForm_hexSpine2 : IsWellRoundedForm hexSpine2 :=
  hexSpine2_mem_wellRoundedSpine.1.1

/-- For `1 < a`, the stretched diagonal matrix `Matrix.diagonal ![a, a⁻¹]` is positive-definite
with determinant `1`. -/
theorem posDef_and_det_diagonal_pair {a : ℝ} (ha : 1 < a) :
    (Matrix.diagonal ![a, a⁻¹]).PosDef ∧ (Matrix.diagonal ![a, a⁻¹]).det = 1 := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  refine ⟨Matrix.PosDef.diagonal fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa using ha_pos
    · simpa using inv_pos.mpr ha_pos
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [mul_inv_cancel₀ ha_pos.ne']

private lemma minVectors_diagonal_pair {a : ℝ} (ha : 1 < a) :
    spineMinVectors (Matrix.diagonal ![a, a⁻¹]) = {![0, 1], ![0, -1]} := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hainv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hval : ∀ v : Fin 2 → ℤ,
      spineQuadVal (Matrix.diagonal ![a, a⁻¹]) v = a * (v 0 : ℝ) ^ 2 + a⁻¹ * (v 1 : ℝ) ^ 2 := by
    intro v
    rw [spineQuadVal_def]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_apply]
    ring
  ext v
  constructor
  · intro hv
    have he1_ne : (![0, 1] : Fin 2 → ℤ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
    have hle := hv.2 ![0, 1] he1_ne
    rw [hval v, hval ![0, 1]] at hle
    simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, one_pow, mul_one, zero_add] at hle
    have hv0_zero : v 0 = 0 := by
      by_contra hv0
      have h1 : (1 : ℝ) ≤ (v 0 : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |v 0| := Int.one_le_abs hv0
        have hsq : (1 : ℤ) ≤ (v 0) ^ 2 := by nlinarith [sq_abs (v 0)]
        exact_mod_cast hsq
      have hnonneg : 0 ≤ a⁻¹ * (v 1 : ℝ) ^ 2 := by positivity
      nlinarith
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1
      apply hv.1
      ext i
      fin_cases i
      · exact hv0_zero
      · exact hv1
    have hv1_sq : (v 1) ^ 2 = 1 := by
      rw [hv0_zero] at hle
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at hle
      have hsq_le : (v 1 : ℝ) ^ 2 ≤ 1 := by
        have hinv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
        nlinarith
      have hsq_z_le : (v 1) ^ 2 ≤ 1 := by exact_mod_cast hsq_le
      have habs : (1 : ℤ) ≤ |v 1| := Int.one_le_abs hv1_ne
      nlinarith [sq_abs (v 1)]
    rcases sq_eq_one_iff.mp hv1_sq with hv1_eq | hv1_eq
    · left
      ext i
      fin_cases i
      · exact hv0_zero
      · exact hv1_eq
    · right
      ext i
      fin_cases i
      · exact hv0_zero
      · exact hv1_eq
  · intro hv_mem
    have hv_val : v ≠ 0 ∧ spineQuadVal (Matrix.diagonal ![a, a⁻¹]) v = a⁻¹ := by
      rcases hv_mem with rfl | rfl
      · refine ⟨fun h0 ↦ by simpa using congrFun h0 1, ?_⟩
        rw [hval]
        simp
      · refine ⟨fun h0 ↦ by simpa using congrFun h0 1, ?_⟩
        rw [hval]
        simp
    refine ⟨hv_val.1, fun w hw ↦ ?_⟩
    rw [hv_val.2, hval w]
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := by
        intro h1
        apply hw
        ext i
        fin_cases i
        · exact hw0
        · exact h1
      have h1 : (1 : ℝ) ≤ (w 1 : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |w 1| := Int.one_le_abs hw1
        have hsq : (1 : ℤ) ≤ (w 1) ^ 2 := by nlinarith [sq_abs (w 1)]
        exact_mod_cast hsq
      have hinv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
      nlinarith [sq_nonneg (w 0 : ℝ)]
    · have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |w 0| := Int.one_le_abs hw0
        have hsq : (1 : ℤ) ≤ (w 0) ^ 2 := by nlinarith [sq_abs (w 0)]
        exact_mod_cast hsq
      have hnonneg : 0 ≤ a⁻¹ * (w 1 : ℝ) ^ 2 := by positivity
      nlinarith

/-- **Sharpness of Hadamard's Systole Floor**: for `1 < a`, the unit-determinant positive-definite
matrix `Matrix.diagonal ![a, a⁻¹]` has `spineArithMin = a⁻¹ < 1`. -/
theorem spineArithMin_diagonal_pair {a : ℝ} (ha : 1 < a) :
    spineArithMin (Matrix.diagonal ![a, a⁻¹]) = a⁻¹ ∧ a⁻¹ < 1 := by
  have hmem : (![0, 1] : Fin 2 → ℤ) ∈ spineMinVectors (Matrix.diagonal ![a, a⁻¹]) := by
    rw [minVectors_diagonal_pair ha]
    simp
  refine ⟨?_, inv_lt_one_of_one_lt₀ ha⟩
  rw [← spineQuadVal_eq_spineArithMin_of_mem hmem, spineQuadVal_def]
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]

private lemma minimalVectorSpan_diagonal_pair {a : ℝ} (ha : 1 < a) :
    minimalVectorSpan (Matrix.diagonal ![a, a⁻¹]) = Submodule.span ℝ {![0, (1 : ℝ)]} := by
  rw [minimalVectorSpan_def, minVectors_diagonal_pair ha]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl
    · refine Submodule.subset_span ?_
      ext i
      fin_cases i
      · simp
      · simp
    · have hneg : (fun i : Fin 2 ↦ ((![0, -1] : Fin 2 → ℤ) i : ℝ)) = -![0, (1 : ℝ)] := by
        ext i
        fin_cases i
        · simp
        · simp
      dsimp only
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨![0, 1], by simp, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp

/-- For `1 < a`, `minimalVectorSpan (Matrix.diagonal ![a, a⁻¹])` has dimension `1`, so
`Matrix.diagonal ![a, a⁻¹] ∉ wellRoundedSpine 2`. -/
theorem notMem_wellRoundedSpine_diagonal_pair {a : ℝ} (ha : 1 < a) :
    Module.finrank ℝ (minimalVectorSpan (Matrix.diagonal ![a, a⁻¹])) = 1 ∧
      Matrix.diagonal ![a, a⁻¹] ∉ wellRoundedSpine 2 := by
  have hdim : Module.finrank ℝ (minimalVectorSpan (Matrix.diagonal ![a, a⁻¹])) = 1 := by
    rw [minimalVectorSpan_diagonal_pair ha]
    refine finrank_span_singleton ?_
    intro h0
    simpa using congrFun h0 1
  refine ⟨hdim, fun hmem ↦ ?_⟩
  have htop := hmem.1.2
  have h2 : Module.finrank ℝ (minimalVectorSpan (Matrix.diagonal ![a, a⁻¹])) = 2 := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  omega

/-- The Soulé–Ash retraction `souleAshRetract 2` maps `Matrix.diagonal ![a, a⁻¹]` (`1 < a`) to the
identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem souleAshRetract_diagonal_pair {a : ℝ} (ha : 1 < a) :
    (souleAshRetract 2 ⟨Matrix.diagonal ![a, a⁻¹], posDef_and_det_diagonal_pair ha⟩).1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  let Qa : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, a⁻¹]
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hQa : Qa.PosDef := (posDef_and_det_diagonal_pair ha).1
  have hnot_wr : ¬ IsWellRoundedForm Qa := fun hwr ↦
    (notMem_wellRoundedSpine_diagonal_pair ha).2 ⟨hwr, (posDef_and_det_diagonal_pair ha).2⟩
  let P0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' (Matrix.diagonal ![0, (1 : ℝ)])
  have hP0_apply : ∀ x : Fin 2 → ℝ, P0 x = ![0, x 1] := by
    intro x
    ext i
    fin_cases i
    · simp [P0, Matrix.mulVec_diagonal]
    · simp [P0, Matrix.mulVec_diagonal]
  have hproj_eq : qOrthProj Qa hQa = P0 := by
    symm
    apply qOrthProj_unique hQa
    · intro x
      rw [minimalVectorSpan_diagonal_pair ha, hP0_apply]
      have hx : ![0, x 1] = x 1 • ![0, (1 : ℝ)] := by
        ext i
        fin_cases i
        · simp
        · simp
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · intro x
      rw [mem_qOrthCompl_iff, minimalVectorSpan_diagonal_pair ha, hP0_apply]
      intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp only [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, sub_self, mul_zero, zero_mul, add_zero]
  have hmin_a : spineArithMin Qa = a⁻¹ := (spineArithMin_diagonal_pair ha).1
  let pVal := fun w : Fin 2 → ℤ ↦
    dotProduct (qOrthProj Qa hQa (Int.cast ∘ w)) (Qa.mulVec (qOrthProj Qa hQa (Int.cast ∘ w)))
  let qVal := fun w : Fin 2 → ℤ ↦
    dotProduct ((Int.cast ∘ w) - qOrthProj Qa hQa (Int.cast ∘ w))
      (Qa.mulVec ((Int.cast ∘ w) - qOrthProj Qa hQa (Int.cast ∘ w)))
  let cand : Set (Fin 2 → ℤ) :=
    {w | (Int.cast ∘ w : Fin 2 → ℝ) ∉ minimalVectorSpan Qa ∧ pVal w < spineArithMin Qa}
  let rat := fun w : Fin 2 → ℤ ↦ qVal w / (spineArithMin Qa - pVal w)
  have he0_cand : (![1, 0] : Fin 2 → ℤ) ∈ cand := by
    refine ⟨?_, ?_⟩
    · rw [minimalVectorSpan_diagonal_pair ha]
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h0 := congrFun hc 0
      simp at h0
    · dsimp only [pVal]
      rw [hproj_eq, hP0_apply, hmin_a]
      simp [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, inv_pos.mpr ha_pos]
  have hrat_e0 : rat ![1, 0] = a ^ 2 := by
    have hq_e0 : qVal ![1, 0] = a := by
      dsimp only [qVal]
      rw [hproj_eq, hP0_apply]
      let d0 : Fin 2 → ℝ := (Int.cast ∘ (![1, 0] : Fin 2 → ℤ)) - ![0, (Int.cast ∘ ![1, 0]) 1]
      have hd0 : d0 0 = 1 := by
        simp only [d0, Pi.sub_apply, Function.comp_apply, Fin.isValue, Matrix.cons_val_zero,
          Int.cast_one, sub_zero]
      have hd1 : d0 1 = 0 := by
        simp only [d0, Pi.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_self]
      change dotProduct d0 (Qa.mulVec d0) = a
      simp [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hd0, hd1]
    have hp_e0 : pVal ![1, 0] = 0 := by
      dsimp only [pVal]
      rw [hproj_eq, hP0_apply]
      simp [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    dsimp only [rat]
    rw [hq_e0, hp_e0, hmin_a, sub_zero, div_inv_eq_mul, sq]
  have hrat_ge : ∀ w ∈ cand, a ^ 2 ≤ rat w := by
    intro w hw
    have hw_notV := hw.1
    rw [minimalVectorSpan_diagonal_pair ha] at hw_notV
    have hw0_ne : w 0 ≠ 0 := by
      intro hw0
      refine hw_notV (Submodule.mem_span_singleton.mpr ⟨(w 1 : ℝ), ?_⟩)
      ext i
      fin_cases i
      · simp [hw0]
      · simp
    have hw_proj_lt := hw.2
    dsimp only [pVal] at hw_proj_lt
    rw [hproj_eq, hP0_apply, hmin_a] at hw_proj_lt
    simp only [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Function.comp_apply, zero_add] at hw_proj_lt
    have hw1_zero : w 1 = 0 := by
      by_contra hw1
      have habs : (1 : ℤ) ≤ |w 1| := Int.one_le_abs hw1
      have hsq : (1 : ℤ) ≤ (w 1) ^ 2 := by nlinarith [sq_abs (w 1)]
      have h1 : (1 : ℝ) ≤ (w 1 : ℝ) ^ 2 := by exact_mod_cast hsq
      have hinv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
      nlinarith [mul_comm (w 1 : ℝ) (a⁻¹ * (w 1 : ℝ)), sq (w 1 : ℝ)]
    have hw0_sq : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |w 0| := Int.one_le_abs hw0_ne
      have hsq : (1 : ℤ) ≤ (w 0) ^ 2 := by nlinarith [sq_abs (w 0)]
      exact_mod_cast hsq
    have hq_w : qVal w = a * (w 0 : ℝ) ^ 2 := by
      dsimp only [qVal]
      rw [hproj_eq, hP0_apply]
      let dw : Fin 2 → ℝ := (Int.cast ∘ w) - ![0, (Int.cast ∘ w) 1]
      have hdw0 : dw 0 = (w 0 : ℝ) := by
        simp only [dw, Pi.sub_apply, Function.comp_apply, Fin.isValue, Matrix.cons_val_zero,
          sub_zero]
      have hdw1 : dw 1 = 0 := by
        simp only [dw, Pi.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_self]
      change dotProduct dw (Qa.mulVec dw) = a * (w 0 : ℝ) ^ 2
      simp only [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hdw0, hdw1]
      ring
    have hp_w : pVal w = 0 := by
      dsimp only [pVal]
      rw [hproj_eq, hP0_apply]
      simp [Qa, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hw1_zero]
    dsimp only [rat]
    rw [hq_w, hp_w, hmin_a, sub_zero, div_inv_eq_mul]
    nlinarith
  have hinf_eq : sInf (rat '' cand) = a ^ 2 := by
    refine IsLeast.csInf_eq ⟨⟨![1, 0], he0_cand, hrat_e0⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hrat_ge w hw
  have htime : souleCriticalTime Qa hQa = Real.log a := by
    have hdef : souleCriticalTime Qa hQa = ((2 : ℝ))⁻¹ * Real.log (sInf (rat '' cand)) := rfl
    rw [hdef, hinf_eq, Real.log_pow]
    push_cast
    ring
  have hstep1 : souleCriticalStep Qa = 1 := by
    have hk_dim : Module.finrank ℝ (minimalVectorSpan Qa) = 1 :=
      (notMem_wellRoundedSpine_diagonal_pair ha).1
    let b : ℝ := Real.exp (Real.log a / 2)
    have hmat_T : LinearMap.toMatrix' (souleScaleLin Qa hQa (Real.log a)) =
        Matrix.diagonal ![b⁻¹, b] := by
      have hlin2 : souleScaleLin Qa hQa (Real.log a) =
          Matrix.toLin' (Matrix.diagonal ![b⁻¹, b]) := by
        refine LinearMap.ext fun x ↦ ?_
        have hexp_pos : Real.exp (((2 - 1 : ℕ) : ℝ) * (Real.log a / 2)) = b := by
          dsimp [b]
          congr 1
          norm_num
        have hexp_neg : Real.exp (-(1 : ℝ) * (Real.log a / 2)) = b⁻¹ := by
          dsimp [b]
          rw [← Real.exp_neg]
          congr 1
          ring
        rw [souleScaleLin_apply, hk_dim]
        simp only [Nat.cast_one, hexp_pos, hexp_neg, hproj_eq, hP0_apply]
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            Matrix.cons_val_zero, smul_eq_mul, mul_zero, sub_zero, zero_add, Matrix.toLin'_apply,
            Matrix.mulVec_diagonal]
        · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, sub_self, mul_zero,
            add_zero, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      rw [hlin2, LinearMap.toMatrix'_toLin']
    rw [souleCriticalStep_of_not_isWellRoundedForm hQa hnot_wr, htime,
      souleScaleFlow_of_posDef hQa, hmat_T, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    have hsq : b * b = a := by
      dsimp [b]
      rw [← Real.exp_add, add_halves, Real.exp_log ha_pos]
    have hb_ne : b ≠ 0 := (Real.exp_pos _).ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    fin_cases i
    · fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
          Matrix.one_apply_eq]
        field_simp [hb_ne, ha_ne]
        linarith
      · simp
    · fin_cases j
      · simp
      · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.one_apply_eq]
        field_simp [hb_ne, ha_ne]
        linarith
  change souleCriticalStep (souleCriticalStep Qa) = 1
  rw [hstep1]
  exact souleCriticalStep_of_isWellRoundedForm (isWellRoundedForm_one 2)

end Algebra.ArithmeticGroups.WellRoundedSpine
