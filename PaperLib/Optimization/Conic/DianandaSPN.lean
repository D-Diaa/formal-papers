module

public import PaperLib.Optimization.Conic.SPNDecomposable

/-!
# Diananda's Copositive–SPN Coincidence (`n ≤ 4`) and Dimension-Five Horn Separation

Characterization of equality between symmetric copositive matrices and SPN-decomposable matrices
($\mathcal{COP}_\iota = \mathcal{SPN}_\iota$) in terms of index cardinality:

1. **Diananda's theorem (`Fintype.card ι ≤ 4`)**: every symmetric copositive matrix
   `C : Matrix ι ι ℝ` on a finite index set of cardinality at most `4` is SPN-decomposable
   (`Matrix.IsCopositive.isSPNDecomposable_of_card_le_four`), proved via low-rank and
   rank-reduction complete positivity of doubly nonnegative matrices combined with SPN–DNN bipolar
   duality.
2. **Dimension-five Horn–Hall separation**: Horn's circulant matrix `Matrix.hornMatrix5` and
   `Matrix.hallGram5 = Matrix.hallFactor5 * Matrix.hallFactor5ᵀ` satisfy
   `(hornMatrix5 * hallGram5).trace = -140 < 0`, certifying strict separation
   $\mathcal{SPN}_5 \subsetneq \mathcal{COP}_5$ (and non-decomposability of `hallGram5` as a
   nonnegative outer-product sum) and embedding into every finite index type `ι` with
   `5 ≤ Fintype.card ι`.
3. **Exact threshold characterization**:
   `Matrix.forall_isCopositive_iff_isSPNDecomposable_of_isSymm_iff_card_le_four` proves that
   symmetric copositive matrices coincide with SPN-decomposable matrices on `ι` if and only if
   `Fintype.card ι ≤ 4`.

## Main declarations

- `Matrix.IsCopositive.isSPNDecomposable_of_card_le_four`,
  `Matrix.isCopositive_iff_isSPNDecomposable_of_isSymm_of_card_le_four`.
- `Matrix.hornMatrix5`, `Matrix.hornMatrix5_def`, `Matrix.hornMatrix5_apply`,
  `Matrix.hallFactor5`, `Matrix.hallFactor5_def`, `Matrix.hallFactor5_apply`,
  `Matrix.hallGram5`, `Matrix.hallGram5_def`, `Matrix.hallGram5_apply`,
  `Matrix.isSymm_hornMatrix5`, `Matrix.isCopositive_hornMatrix5`,
  `Matrix.posSemidef_hallGram5`, `Matrix.isEntrywiseNonneg_hallGram5`,
  `Matrix.trace_hornMatrix5_mul_hallGram5`, `Matrix.not_isSPNDecomposable_hornMatrix5`,
  `Matrix.not_exists_sum_vecMulVec_nonneg_hallGram5`.
- `Matrix.exists_isSymm_isCopositive_not_isSPNDecomposable_fin_five`,
  `Matrix.exists_isSymm_isCopositive_not_isSPNDecomposable_of_five_le_card`,
  `Matrix.forall_isCopositive_iff_isSPNDecomposable_of_isSymm_iff_card_le_four`.
-/

public section

namespace Matrix

/-! ### Private doubly nonnegative / complete positivity infrastructure for `card ≤ 4` -/

section PrivateMaxfieldMinc

private def IsDnnAux {ι : Type*} (X : Matrix ι ι ℝ) : Prop :=
  X.PosSemidef ∧ X.IsEntrywiseNonneg

private lemma isDnnAux_isSymm {ι : Type*} {X : Matrix ι ι ℝ} (hX : IsDnnAux X) : X.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian

private lemma isDnnAux_add {ι : Type*} {X₁ X₂ : Matrix ι ι ℝ}
    (h₁ : IsDnnAux X₁) (h₂ : IsDnnAux X₂) : IsDnnAux (X₁ + X₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

private lemma isDnnAux_submatrix {ι κ : Type*} {X : Matrix ι ι ℝ}
    (hX : IsDnnAux X) (e : κ → ι) : IsDnnAux (X.submatrix e e) :=
  ⟨hX.1.submatrix e, fun i j ↦ hX.2 (e i) (e j)⟩

private lemma posSemidef_vecMulVec_real {ι : Type*} (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec v v i j * xj) =
        (x.sum fun i xi ↦ xi * v i) ^ 2 := by
      rw [sq, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp [Matrix.vecMulVec_apply]
      ring
    rw [hsum]
    exact sq_nonneg _

private lemma isDnnAux_vecMulVec {ι : Type*} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsDnnAux (Matrix.vecMulVec v v) :=
  ⟨posSemidef_vecMulVec_real v, fun i j ↦ mul_nonneg (hv i) (hv j)⟩

private lemma isDnnAux_congr_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : IsDnnAux X) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsDnnAux (Matrix.diagonal d * X * Matrix.diagonal d) := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.diagonal_transpose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hX.1.conjTranspose_mul_mul_same (Matrix.diagonal d)
  · exact ((IsEntrywiseNonneg.diagonal hd).mul hX.2).mul (IsEntrywiseNonneg.diagonal hd)

private def IsCpAux {ι : Type*} (X : Matrix ι ι ℝ) : Prop :=
  ∃ (m : ℕ) (V : Fin m → ι → ℝ), (∀ k i, 0 ≤ V k i) ∧ X = ∑ k, Matrix.vecMulVec (V k) (V k)

private lemma isCpAux_vecMulVec {ι : Type*} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsCpAux (Matrix.vecMulVec v v) :=
  ⟨1, fun _ ↦ v, fun _ i ↦ hv i, by simp⟩

private lemma isCpAux_add {ι : Type*} {X₁ X₂ : Matrix ι ι ℝ}
    (h₁ : IsCpAux X₁) (h₂ : IsCpAux X₂) : IsCpAux (X₁ + X₂) := by
  obtain ⟨m₁, V₁, hV₁, rfl⟩ := h₁
  obtain ⟨m₂, V₂, hV₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append V₁ V₂, fun k i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simpa only [Fin.append_left] using hV₁ a i
    · simpa only [Fin.append_right] using hV₂ b i
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_; simp [Fin.append_right]

private lemma isCpAux_smul {ι : Type*} {X : Matrix ι ι ℝ}
    (hX : IsCpAux X) {c : ℝ} (hc : 0 ≤ c) : IsCpAux (c • X) := by
  obtain ⟨m, V, hV, rfl⟩ := hX
  refine ⟨m, fun k i ↦ √c * V k i, fun k i ↦ mul_nonneg (Real.sqrt_nonneg c) (hV k i), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  calc
    c * (V k i * V k j) = (√c * √c) * (V k i * V k j) := by rw [Real.mul_self_sqrt hc]
    _ = (√c * V k i) * (√c * V k j) := by ring

private lemma posSemidef_abs_apply_le_half_diag_priv {ι : Type*} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (i j : ι) : |P i j| ≤ (P i i + P j j) / 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := P.submatrix ![i, j] ![i, j]
  have hQ : Q.PosSemidef := hP.submatrix ![i, j]
  have hsymm : P j i = P i j := by
    have h := congrFun (congrFun hP.isHermitian i) j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have hpos := hQ.dotProduct_mulVec_nonneg ![1, 1]
  have hneg := hQ.dotProduct_mulVec_nonneg ![1, -1]
  simp only [Q, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at hpos hneg
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma mulVec_single_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j i : ι) :
    (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by simp

private lemma single_one_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (v : ι → ℝ) : dotProduct (Pi.single j (1 : ℝ)) v = v j := by simp

private lemma dotProduct_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (j : ι) : dotProduct v (Pi.single j (1 : ℝ)) = v j := by simp

private lemma isSymm_apply_eq {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) (i j : ι) :
    A i j = A j i := by
  simpa only [Matrix.transpose_apply] using congrFun (congrFun hA j) i

private lemma posSemidef_apply_eq_zero_of_diag_eq_zero {ι : Type*}
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {i : ι} (hi : P i i = 0) (j : ι) :
    P i j = 0 ∧ P j i = 0 := by
  have hsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  let Q : Matrix (Fin 2) (Fin 2) ℝ := P.submatrix ![i, j] ![i, j]
  have hQ : Q.PosSemidef := hP.submatrix ![i, j]
  have hquad : star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Q *ᵥ ![1, 0]) = 0 := by
    simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hi]
  have hcol : Q *ᵥ ![1, 0] = 0 := hQ.dotProduct_mulVec_zero_iff.mp hquad
  have hji : P j i = 0 := by
    have h1 := congrFun hcol 1
    simpa [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  exact ⟨(isSymm_apply_eq hsymm i j).trans hji, hji⟩

private lemma posSemidef_eq_zero_of_forall_diag_eq_zero {ι : Type*}
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hdiag : ∀ i, P i i = 0) :
    P = 0 := by
  ext i j
  exact (posSemidef_apply_eq_zero_of_diag_eq_zero hP (hdiag i) j).1

private lemma rank_pos_of_ne_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A ≠ 0) :
    0 < A.rank := by
  classical
  by_contra! hr0
  have hzero : Module.finrank ℝ (LinearMap.range A.mulVecLin) = 0 := Nat.le_zero.mp hr0
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hzero
  apply hA
  ext i j
  have hmem : A *ᵥ Pi.single j (1 : ℝ) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hij := congrFun hmem i
  rwa [mulVec_single_one_apply, Pi.zero_apply] at hij

private lemma unit_diag_rank_le_two_decomp {S : Type*} [Fintype S] [Nonempty S]
    {A : Matrix S S ℝ} (hA : IsDnnAux A) (hdiag : ∀ i, A i i = 1) (hr : A.rank ≤ 2) :
    (A.rank = 1 ∧ ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧ A = Matrix.vecMulVec x x) ∨
      (A.rank = 2 ∧
        ∃ x y : S → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
          A = Matrix.vecMulVec x x + Matrix.vecMulVec y y) := by
  classical
  obtain ⟨⟨p, q⟩, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun pq : S × S ↦ A pq.1 pq.2) Finset.univ_nonempty
  set c : ℝ := A p q
  have hc_nonneg : 0 ≤ c := hA.2 p q
  have hbound : ∀ i j : S, A i j ≤ 1 := fun i j ↦ by
    have habs := posSemidef_abs_apply_le_half_diag_priv hA.1 i j
    rw [hdiag i, hdiag j] at habs
    linarith [le_abs_self (A i j)]
  have hc_le_one : c ≤ 1 := hbound p q
  rcases eq_or_lt_of_le hc_le_one with hc1 | hc_lt
  · left
    have hA_one : A = Matrix.vecMulVec (fun _ : S ↦ (1 : ℝ)) (fun _ : S ↦ (1 : ℝ)) := by
      ext i j
      simp only [Matrix.vecMulVec_apply, mul_one]
      linarith [hc1 ▸ hmin (i, j) (Finset.mem_univ _), hbound i j]
    have hAne : A ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty S›
      exact fun h0 ↦ one_ne_zero (hdiag i₀ ▸ congrFun (congrFun h0 i₀) i₀)
    have hr_le_one : A.rank ≤ 1 := hA_one ▸ Matrix.rank_vecMulVec_le _ _
    have hr_pos : 0 < A.rank := rank_pos_of_ne_zero hAne
    exact ⟨by omega, fun _ ↦ 1, fun _ ↦ zero_le_one, hA_one⟩
  · right
    have hc_sq_lt : c ^ 2 < 1 := by nlinarith
    have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
    set s : ℝ := Real.sqrt (1 - c ^ 2)
    have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    let f₁ : S → ℝ := Pi.single p 1
    let f₂ : S → ℝ := s⁻¹ • (Pi.single q 1 - c • Pi.single p 1)
    let x : S → ℝ := A *ᵥ f₁
    let y : S → ℝ := A *ᵥ f₂
    have hx_apply : ∀ k : S, x k = A k p := fun k ↦ mulVec_single_one_apply A p k
    have hy_apply : ∀ k : S, y k = s⁻¹ * (A k q - c * A k p) := fun k ↦ by
      simp only [y, f₂, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, mulVec_single_one_apply]
    have hsymm : A.IsSymm := isDnnAux_isSymm hA
    have hqp : A q p = c := isSymm_apply_eq hsymm q p
    have hf₁_dot : ∀ v : S → ℝ, dotProduct f₁ v = v p := fun v ↦ single_one_dotProduct p v
    have hf₂_dot : ∀ v : S → ℝ, dotProduct f₂ v = s⁻¹ * (v q - c * v p) := fun v ↦ by
      simp only [f₂, smul_dotProduct, sub_dotProduct, single_one_dotProduct, smul_eq_mul]
    have hf₁x : dotProduct f₁ x = 1 := by rw [hf₁_dot, hx_apply, hdiag p]
    have hf₁y : dotProduct f₁ y = 0 := by
      rw [hf₁_dot, hy_apply, hdiag p]; change s⁻¹ * (c - c * 1) = 0; ring
    have hf₂x : dotProduct f₂ x = 0 := by rw [hf₂_dot, hx_apply, hx_apply, hqp, hdiag p]; ring
    have hf₂y : dotProduct f₂ y = 1 := by
      rw [hf₂_dot, hy_apply, hy_apply, hdiag q, hqp, hdiag p]
      have hstep : s⁻¹ * (s⁻¹ * (1 - c * c) - c * (s⁻¹ * (c - c * 1))) = (1 - c ^ 2) / s ^ 2 := by
        ring
      rw [hstep, hs_sq, div_self (by linarith)]
    let g : Fin 2 → LinearMap.range A.mulVecLin := ![⟨x, f₁, rfl⟩, ⟨y, f₂, rfl⟩]
    have hg_indep : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum k
      have hxy : coeff 0 • x + coeff 1 • y = 0 := by
        simpa only [Fin.sum_univ_two, g, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_zero] using
          congrArg Subtype.val hsum
      have hc0 : coeff 0 = 0 := by
        have h := congrArg (dotProduct f₁) hxy
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          smul_eq_mul, hf₁x, hf₁y] at h
        linarith
      have hc1 : coeff 1 = 0 := by
        have h := congrArg (dotProduct f₂) hxy
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          smul_eq_mul, hf₂x, hf₂y] at h
        linarith
      fin_cases k <;> assumption
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = 2 := by
      rw [finrank_span_eq_card hg_indep, Fintype.card_fin]
    have hr_eq : A.rank = 2 :=
      le_antisymm hr (hfin_span ▸ Submodule.finrank_le (Submodule.span ℝ (Set.range g)))
    have hspan_top : Submodule.span ℝ (Set.range g) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hfin_span.trans hr_eq.symm)
    have hrange_pair : Set.range g = {g 0, g 1} := by ext z; simp [Fin.exists_fin_two, eq_comm]
    have hA_eq : A = Matrix.vecMulVec x x + Matrix.vecMulVec y y := by
      ext i j
      let colj : LinearMap.range A.mulVecLin := ⟨A *ᵥ Pi.single j 1, Pi.single j 1, rfl⟩
      have hmem : colj ∈ Submodule.span ℝ {g 0, g 1} := by rw [← hrange_pair, hspan_top]; trivial
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
      have hab_val : a • x + b • y = A *ᵥ Pi.single j 1 := by
        simpa only [g, Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.cons_val_zero,
          Matrix.cons_val_one, colj] using congrArg Subtype.val hab
      have ha : a = x j := by
        have h := congrArg (dotProduct f₁) hab_val
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hf₁x, hf₁y, hf₁_dot, mulVec_single_one_apply, isSymm_apply_eq hsymm p j,
          ← hx_apply] at h
        linarith
      have hb : b = y j := by
        have h := congrArg (dotProduct f₂) hab_val
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hf₂x, hf₂y, hf₂_dot, mulVec_single_one_apply, mulVec_single_one_apply,
          isSymm_apply_eq hsymm q j, isSymm_apply_eq hsymm p j, ← hy_apply] at h
        linarith
      have hij := congrFun hab_val i
      rw [ha, hb, mulVec_single_one_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at hij
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply]; linarith
    have hx_nonneg : ∀ k : S, 0 ≤ x k := fun k ↦ hx_apply k ▸ hA.2 k p
    have hy_nonneg : ∀ k : S, 0 ≤ y k := fun k ↦ by
      have hkk := congrFun (congrFun hA_eq k) k
      rw [hdiag k, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at hkk
      have hx_le_one : x k ≤ 1 := by nlinarith [hx_nonneg k, sq_nonneg (y k)]
      have hcx_le : c * x k ≤ A k q :=
        (mul_le_of_le_one_right hc_nonneg hx_le_one).trans (hmin (k, q) (Finset.mem_univ _))
      rw [hy_apply, ← hx_apply]
      exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (sub_nonneg.mpr hcx_le)
    exact ⟨hr_eq, x, y, hx_nonneg, hy_nonneg, hA_eq⟩

private lemma exists_sum_vecMulVec_of_rank_le_two {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : IsDnnAux X) (hr : X.rank ≤ 2) :
    ∃ V : Fin X.rank → ι → ℝ, (∀ k i, 0 ≤ V k i) ∧ X = ∑ k, Matrix.vecMulVec (V k) (V k) := by
  classical
  let S := {i : ι // 0 < X i i}
  by_cases hS : Nonempty S
  · let d : S → ℝ := fun i ↦ (Real.sqrt (X i.1 i.1))⁻¹
    have hd_nonneg : ∀ i : S, 0 ≤ d i := fun i ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    let A : Matrix S S ℝ :=
      Matrix.diagonal d * X.submatrix Subtype.val Subtype.val * Matrix.diagonal d
    have hA_dnn : IsDnnAux A :=
      isDnnAux_congr_diagonal (isDnnAux_submatrix hX Subtype.val) hd_nonneg
    have hA_apply : ∀ a b : S, A a b = d a * X a.1 b.1 * d b := fun a b ↦ by
      simp [A, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
    have hA_diag : ∀ a : S, A a a = 1 := fun a ↦ by
      rw [hA_apply]
      have hpos : 0 < X a.1 a.1 := a.2
      have hsq : Real.sqrt (X a.1 a.1) * Real.sqrt (X a.1 a.1) = X a.1 a.1 :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (X a.1 a.1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      dsimp only [d]
      field_simp [hne]
      linarith
    have hrA_le_X : A.rank ≤ X.rank :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le X Subtype.val Subtype.val))
    have hzero_off : ∀ i j : ι, ¬ 0 < X i i → X i j = 0 ∧ X j i = 0 := fun i j hi ↦ by
      have hii : X i i = 0 := le_antisymm (not_lt.mp hi) (hX.2 i i)
      exact posSemidef_apply_eq_zero_of_diag_eq_zero hX.1 hii j
    let liftVec : (S → ℝ) → (ι → ℝ) := fun z i ↦
      if hi : 0 < X i i then Real.sqrt (X i i) * z ⟨i, hi⟩ else 0
    have hlift_nonneg : ∀ {z : S → ℝ}, (∀ a, 0 ≤ z a) → ∀ i, 0 ≤ liftVec z i := fun hz i ↦ by
      dsimp only [liftVec]; split_ifs with hi
      · exact mul_nonneg (Real.sqrt_nonneg _) (hz ⟨i, hi⟩)
      · exact le_rfl
    have hlift_sum : ∀ (m : ℕ) (w : Fin m → S → ℝ),
        A = ∑ k, Matrix.vecMulVec (w k) (w k) →
        X = ∑ k, Matrix.vecMulVec (liftVec (w k)) (liftVec (w k)) := fun m w hAw ↦ by
      ext i j
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, liftVec]
      by_cases hi : 0 < X i i
      · by_cases hj : 0 < X j j
        · simp only [hi, hj, ↓reduceDIte]
          have hAij := congrFun (congrFun hAw ⟨i, hi⟩) ⟨j, hj⟩
          rw [hA_apply, Matrix.sum_apply] at hAij
          simp only [Matrix.vecMulVec_apply, d] at hAij
          have hsi : Real.sqrt (X i i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
          have hsj : Real.sqrt (X j j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
          calc X i j
            _ = Real.sqrt (X i i) *
                  ((Real.sqrt (X i i))⁻¹ * X i j * (Real.sqrt (X j j))⁻¹) *
                  Real.sqrt (X j j) := by field_simp [hsi, hsj]
            _ = Real.sqrt (X i i) * (∑ k, w k ⟨i, hi⟩ * w k ⟨j, hj⟩) * Real.sqrt (X j j) := by
                rw [hAij]
            _ = ∑ k, Real.sqrt (X i i) * w k ⟨i, hi⟩ * (Real.sqrt (X j j) * w k ⟨j, hj⟩) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
        · simp [(hzero_off j i hj).2, hj]
      · simp [(hzero_off i j hi).1, hi]
    rcases unit_diag_rank_le_two_decomp hA_dnn hA_diag (hrA_le_X.trans hr) with
      ⟨_, x, hx, hAx⟩ | ⟨hrA2, x, y, hx, hy, hAxy⟩
    · have hX_eq : X = Matrix.vecMulVec (liftVec x) (liftVec x) := by
        simpa only [Fin.sum_univ_one] using
          hlift_sum 1 (fun _ ↦ x) (by simpa only [Fin.sum_univ_one] using hAx)
      have hX_ne : X ≠ 0 := by
        obtain ⟨a₀⟩ := hS
        exact fun h0 ↦ a₀.2.ne' (by simpa using congrFun (congrFun h0 a₀.1) a₀.1)
      have hrX : X.rank = 1 :=
        le_antisymm (hX_eq ▸ Matrix.rank_vecMulVec_le _ _) (rank_pos_of_ne_zero hX_ne)
      refine ⟨fun _ ↦ liftVec x, fun _ i ↦ hlift_nonneg hx i, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrX, one_smul]
      exact hX_eq
    · have hrX : X.rank = 2 := le_antisymm hr (hrA2 ▸ hrA_le_X)
      let W : Fin 2 → S → ℝ := ![x, y]
      have hX_eq : X = ∑ k : Fin 2, Matrix.vecMulVec (liftVec (W k)) (liftVec (W k)) :=
        hlift_sum 2 W (by simpa only [Fin.sum_univ_two, W, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hAxy)
      have hW_nonneg : ∀ k i, 0 ≤ liftVec (W k) i := fun k i ↦ by
        fin_cases k
        · exact hlift_nonneg hx i
        · exact hlift_nonneg hy i
      let e : Fin X.rank ≃ Fin 2 := finCongr hrX
      refine ⟨fun k ↦ liftVec (W (e k)), fun k i ↦ hW_nonneg (e k) i, ?_⟩
      rw [Equiv.sum_comp e fun k ↦ Matrix.vecMulVec (liftVec (W k)) (liftVec (W k))]
      exact hX_eq
  · have hdiag0 : ∀ i : ι, X i i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hpos ↦ hS ⟨⟨i, hpos⟩⟩) (hX.2 i i)
    have hX0 : X = 0 := posSemidef_eq_zero_of_forall_diag_eq_zero hX.1 hdiag0
    subst hX0
    refine ⟨fun k ↦ (Fin.cast Matrix.rank_zero k).elim0,
      fun k ↦ (Fin.cast Matrix.rank_zero k).elim0, ?_⟩
    have : IsEmpty (Fin (0 : Matrix ι ι ℝ).rank) := by rw [Matrix.rank_zero]; infer_instance
    simp

private lemma isCpAux_of_rank_le_two {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : IsDnnAux X) (hr : X.rank ≤ 2) : IsCpAux X := by
  obtain ⟨V, hV, hX_eq⟩ := exists_sum_vecMulVec_of_rank_le_two hX hr
  exact ⟨X.rank, V, hV, hX_eq⟩

private lemma mem_range_mulVecLin_iff_forall_ker_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) (v : ι → ℝ) :
    v ∈ LinearMap.range X.mulVecLin ↔ ∀ w ∈ LinearMap.ker X.mulVecLin, dotProduct w v = 0 := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  have hinner : ∀ a b : ι → ℝ, inner ℝ (e a) (e b) = dotProduct a b := fun a b ↦ by
    simp only [e, WithLp.linearEquiv_symm_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, mul_comm]
    rfl
  have horth_fwd : ∀ u ∈ LinearMap.range X.mulVecLin, ∀ w ∈ LinearMap.ker X.mulVecLin,
      dotProduct w u = 0 := by
    rintro _ ⟨s, rfl⟩ w hw
    change X *ᵥ w = 0 at hw
    calc dotProduct w (X *ᵥ s)
      _ = dotProduct (w ᵥ* X) s := Matrix.dotProduct_mulVec w X s
      _ = dotProduct (Xᵀ *ᵥ w) s := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (X *ᵥ w) s := by rw [hX]
      _ = 0 := by rw [hw, zero_dotProduct]
  refine ⟨fun hv w hw ↦ horth_fwd v hv w hw, fun hv ↦ ?_⟩
  let Rsub : Submodule ℝ (EuclideanSpace ℝ ι) := (LinearMap.range X.mulVecLin).map e.toLinearMap
  let Ksub : Submodule ℝ (EuclideanSpace ℝ ι) := (LinearMap.ker X.mulVecLin).map e.toLinearMap
  have hR_le : Rsub ≤ Ksubᗮ := fun a ha ↦ by
    rw [Submodule.mem_orthogonal]; rintro b ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := ha
    simp only [LinearEquiv.coe_coe]; rw [hinner]; exact horth_fwd u hu w hw
  have hdim_RK : Module.finrank ℝ Rsub + Module.finrank ℝ Ksub =
      Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, ← e.finrank_eq]
    exact LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hdim_orth := Submodule.finrank_add_finrank_orthogonal Ksub
  have hR_eq : Rsub = Ksubᗮ := Submodule.eq_of_le_of_finrank_eq hR_le (by omega)
  have hev_mem : e v ∈ Ksubᗮ := by
    rw [Submodule.mem_orthogonal]; rintro a ⟨w, hw, rfl⟩
    simp only [LinearEquiv.coe_coe]; rw [hinner]; exact hv w hw
  rw [← hR_eq] at hev_mem
  obtain ⟨u, hu, heu⟩ := hev_mem
  simp only [LinearEquiv.coe_coe] at heu
  rwa [← e.injective heu]

private lemma exists_sub_smul_vecMulVec_of_mem_range {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : IsDnnAux X) {s v : ι → ℝ}
    (hv_eq : X *ᵥ s = v) (hv_nonneg : ∀ i, 0 ≤ v i) (hv_ne : v ≠ 0)
    (hsupp : ∀ i j, 0 < v i → 0 < v j → 0 < X i j) :
    0 < dotProduct s (X *ᵥ s) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ (dotProduct s (X *ᵥ s))⁻¹ ∧
        IsDnnAux (X - t • Matrix.vecMulVec v v) ∧
        LinearMap.ker X.mulVecLin ≤ LinearMap.ker (X - t • Matrix.vecMulVec v v).mulVecLin ∧
        (X - t • Matrix.vecMulVec v v).rank ≤ X.rank ∧
        (∀ i j, 0 < (X - t • Matrix.vecMulVec v v) i j → 0 < X i j) ∧
        ((t = (dotProduct s (X *ᵥ s))⁻¹ ∧
            s ∈ LinearMap.ker (X - t • Matrix.vecMulVec v v).mulVecLin ∧
            s ∉ LinearMap.ker X.mulVecLin ∧
            (X - t • Matrix.vecMulVec v v).rank < X.rank) ∨
          ∃ i j, 0 < v i ∧ 0 < v j ∧ 0 < X i j ∧ (X - t • Matrix.vecMulVec v v) i j = 0) := by
  classical
  set α : ℝ := dotProduct s (X *ᵥ s)
  have hα_nonneg : 0 ≤ α := by
    simpa only [α, star_trivial] using hX.1.dotProduct_mulVec_nonneg s
  have hα_ne : α ≠ 0 := fun h0 ↦ hv_ne (hv_eq.symm.trans
    (hX.1.dotProduct_mulVec_zero_iff.mp (by simpa only [α, star_trivial] using h0)))
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg hα_ne.symm
  refine ⟨hα_pos, ?_⟩
  have hex_pos : ∃ i₀ : ι, 0 < v i₀ := by
    by_contra! hall; exact hv_ne (funext fun i ↦ le_antisymm (hall i) (hv_nonneg i))
  obtain ⟨i₀, hi₀⟩ := hex_pos
  let Sv : Finset (ι × ι) := Finset.univ.filter fun pq ↦ 0 < v pq.1 ∧ 0 < v pq.2
  have hSv_ne : Sv.Nonempty := ⟨(i₀, i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, hi₀⟩⟩
  obtain ⟨⟨p₀, q₀⟩, hpq₀_mem, hpq₀_min⟩ :=
    Finset.exists_min_image Sv (fun pq ↦ X pq.1 pq.2 / (v pq.1 * v pq.2)) hSv_ne
  obtain ⟨-, hvp₀, hvq₀⟩ := Finset.mem_filter.mp hpq₀_mem
  set t₂ : ℝ := X p₀ q₀ / (v p₀ * v q₀)
  have ht₂_pos : 0 < t₂ := div_pos (hsupp p₀ q₀ hvp₀ hvq₀) (mul_pos hvp₀ hvq₀)
  set t : ℝ := min α⁻¹ t₂
  have ht_pos : 0 < t := lt_min (inv_pos.mpr hα_pos) ht₂_pos
  have ht_le_inv : t ≤ α⁻¹ := min_le_left _ _
  have ht_le_t₂ : t ≤ t₂ := min_le_right _ _
  have hsymm : X.IsSymm := isDnnAux_isSymm hX
  have hsXz : ∀ z : ι → ℝ, dotProduct s (X *ᵥ z) = dotProduct z v := fun z ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hv_eq, dotProduct_comm]
  have hvec_mulVec : ∀ z : ι → ℝ, Matrix.vecMulVec v v *ᵥ z = (dotProduct v z) • v := fun z ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  have hpsd_t1 : (X - α⁻¹ • Matrix.vecMulVec v v).PosSemidef := by
    have hv_symm : (Matrix.vecMulVec v v).IsSymm := Matrix.transpose_vecMulVec v v
    have hH : (X - α⁻¹ • Matrix.vecMulVec v v).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (hsymm.sub (hv_symm.smul α⁻¹))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
    rw [star_trivial]
    let u : ι → ℝ := z - ((dotProduct z v) / α) • s
    have hu : 0 ≤ dotProduct u (X *ᵥ u) := by
      simpa only [star_trivial] using hX.1.dotProduct_mulVec_nonneg u
    have hexpand : dotProduct u (X *ᵥ u) =
        dotProduct z ((X - α⁻¹ • Matrix.vecMulVec v v) *ᵥ z) := by
      simp only [u, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
        sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hvec_mulVec, hsXz z, hv_eq, dotProduct_comm v z]
      have hαs : dotProduct s v = α := by rw [← hv_eq]
      rw [hαs]; field_simp [hα_ne]; ring
    rwa [← hexpand]
  set X' : Matrix ι ι ℝ := X - t • Matrix.vecMulVec v v
  have hX'_psd : X'.PosSemidef := by
    have hsplit : X' = (X - α⁻¹ • Matrix.vecMulVec v v) + (α⁻¹ - t) • Matrix.vecMulVec v v := by
      dsimp only [X']; module
    rw [hsplit]
    exact hpsd_t1.add ((isDnnAux_vecMulVec hv_nonneg).1.smul (sub_nonneg.mpr ht_le_inv))
  have hX'_nn : X'.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun i j ↦ by
    simp only [X', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rcases eq_or_lt_of_le (hv_nonneg i) with hvi0 | hvi
    · rw [← hvi0]; simp [hX.2 i j]
    · rcases eq_or_lt_of_le (hv_nonneg j) with hvj0 | hvj
      · rw [← hvj0]; simp [hX.2 i j]
      · have hij_mem : (i, j) ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi, hvj⟩
        have hle : t ≤ X i j / (v i * v j) := ht_le_t₂.trans (hpq₀_min (i, j) hij_mem)
        linarith [(le_div_iff₀ (mul_pos hvi hvj)).mp hle]
  have hX'_dnn : IsDnnAux X' := ⟨hX'_psd, hX'_nn⟩
  have hker : LinearMap.ker X.mulVecLin ≤ LinearMap.ker X'.mulVecLin := fun z hz ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
    have hvz : dotProduct v z = 0 := by rw [dotProduct_comm, ← hsXz z, hz, dotProduct_zero]
    simp [X', Matrix.sub_mulVec, Matrix.smul_mulVec, hz, hvec_mulVec, hvz]
  have hdim_X := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hdim_X' := LinearMap.finrank_range_add_finrank_ker X'.mulVecLin
  have hker_dim_le := Submodule.finrank_mono hker
  have hrank_le : X'.rank ≤ X.rank := by rw [Matrix.rank, Matrix.rank]; omega
  have hpos_mono : ∀ i j, 0 < X' i j → 0 < X i j := fun i j hpos ↦ by
    simp only [X', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply] at hpos
    linarith [mul_nonneg ht_pos.le (mul_nonneg (hv_nonneg i) (hv_nonneg j))]
  refine ⟨t, ht_pos, ht_le_inv, hX'_dnn, hker, hrank_le, hpos_mono, ?_⟩
  have ht_cases : t = α⁻¹ ∨ t = t₂ := min_choice α⁻¹ t₂
  rcases ht_cases with ht_eq1 | ht_eq2
  · left
    have hs_not_ker : s ∉ LinearMap.ker X.mulVecLin := fun hs ↦
      hv_ne (hv_eq.symm.trans (LinearMap.mem_ker.mp hs))
    have hs_ker' : s ∈ LinearMap.ker X'.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hvs : dotProduct v s = α := by rw [dotProduct_comm, ← hv_eq]
      change (X - t • Matrix.vecMulVec v v) *ᵥ s = 0
      rw [ht_eq1, Matrix.sub_mulVec, Matrix.smul_mulVec, hv_eq, hvec_mulVec, hvs,
        smul_smul, inv_mul_cancel₀ hα_ne, one_smul, sub_self]
    have hker_dim_lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hker fun hEq ↦ hs_not_ker (hEq ▸ hs_ker'))
    have hrank_lt : X'.rank < X.rank := by rw [Matrix.rank, Matrix.rank]; omega
    exact ⟨ht_eq1, hs_ker', hs_not_ker, hrank_lt⟩
  · right
    refine ⟨p₀, q₀, hvp₀, hvq₀, hsupp p₀ q₀ hvp₀ hvq₀, ?_⟩
    change X p₀ q₀ - t * (v p₀ * v q₀) = 0
    rw [ht_eq2]; dsimp only [t₂]
    field_simp [(mul_pos hvp₀ hvq₀).ne']; ring

private lemma exists_mem_range_support_le_two_of_card_le_four {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : IsDnnAux X) (hι : Fintype.card ι ≤ 4) (hr : 3 ≤ X.rank) :
    ∃ (s v : ι → ℝ) (supp : Finset ι),
      X *ᵥ s = v ∧ (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ supp.card ≤ 2 ∧
        (∀ k, k ∈ supp ↔ 0 < v k) ∧ (∀ i ∈ supp, ∀ j ∈ supp, 0 < X i j) := by
  classical
  have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hr; omega
  have hex_diag : ∃ i₀ : ι, 0 < X i₀ i₀ := by
    by_contra! hall
    exact hX_ne (posSemidef_eq_zero_of_forall_diag_eq_zero hX.1 fun i ↦
      le_antisymm (hall i) (hX.2 i i))
  obtain ⟨i₀, hi₀⟩ := hex_diag
  have hsymm : X.IsSymm := isDnnAux_isSymm hX
  have hunit_witness : ∀ k : ι, 0 < X k k → (∀ w ∈ LinearMap.ker X.mulVecLin, w k = 0) →
      ∃ (s v : ι → ℝ) (supp : Finset ι),
        X *ᵥ s = v ∧ (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ supp.card ≤ 2 ∧
          (∀ j, j ∈ supp ↔ 0 < v j) ∧ (∀ i ∈ supp, ∀ j ∈ supp, 0 < X i j) := by
    intro k hkk hker_zero
    let v : ι → ℝ := Pi.single k 1
    have hv_range : v ∈ LinearMap.range X.mulVecLin := by
      rw [mem_range_mulVecLin_iff_forall_ker_dotProduct_eq_zero hsymm]
      exact fun w hw ↦ (dotProduct_single_one w k).trans (hker_zero w hw)
    obtain ⟨s, hs⟩ := hv_range
    refine ⟨s, v, {k}, hs, fun j ↦ ?_, fun hv0 ↦ by simpa [v] using congrFun hv0 k,
      by simp, fun j ↦ ?_, fun i hi j hj ↦ ?_⟩
    · by_cases hjk : j = k <;> simp [v, hjk]
    · by_cases hjk : j = k <;> simp [v, hjk]
    · rwa [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
  have hdim := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hker_le_one : Module.finrank ℝ (LinearMap.ker X.mulVecLin) ≤ 1 := by
    rw [Matrix.rank] at hr; omega
  interval_cases hker_dim : Module.finrank ℝ (LinearMap.ker X.mulVecLin)
  · have hker_bot : LinearMap.ker X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker_dim
    exact hunit_witness i₀ hi₀ fun w hw ↦ by rw [hker_bot, Submodule.mem_bot] at hw; simp [hw]
  · obtain ⟨⟨w₀, hw₀_ker⟩, hw₀_ne, hw₀_span⟩ := finrank_eq_one_iff'.mp hker_dim
    by_cases hex_zero : ∃ k : ι, 0 < X k k ∧ w₀ k = 0
    · obtain ⟨k, hkk, hw₀k⟩ := hex_zero
      refine hunit_witness k hkk fun z hz ↦ ?_
      obtain ⟨c, hc⟩ := hw₀_span ⟨z, hz⟩
      have hzc : c • w₀ = z := congrArg Subtype.val hc
      rw [← hzc, Pi.smul_apply, smul_eq_mul, hw₀k, mul_zero]
    · push Not at hex_zero
      have hw₀_i₀ : w₀ i₀ ≠ 0 := hex_zero i₀ hi₀
      let u : ι → ℝ := if 0 < w₀ i₀ then w₀ else -w₀
      have hu_i₀ : 0 < u i₀ := by
        dsimp only [u]; split_ifs with hpos
        · exact hpos
        · simp only [Pi.neg_apply]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hw₀_i₀]
      have hu_ker : u ∈ LinearMap.ker X.mulVecLin := by
        dsimp only [u]; split_ifs; exacts [hw₀_ker, neg_mem hw₀_ker]
      have hu_span : ∀ z ∈ LinearMap.ker X.mulVecLin, ∃ c : ℝ, c • u = z := fun z hz ↦ by
        obtain ⟨c, hc⟩ := hw₀_span ⟨z, hz⟩
        have hzc : c • w₀ = z := congrArg Subtype.val hc
        dsimp only [u]; split_ifs
        · exact ⟨c, hzc⟩
        · exact ⟨-c, by rw [neg_smul_neg, hzc]⟩
      have hXu_i₀ : ∑ j : ι, X i₀ j * u j = 0 := by
        have hXu : X *ᵥ u = 0 := LinearMap.mem_ker.mp hu_ker
        simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hXu i₀
      have hex_neg : ∃ j₀ : ι, X i₀ j₀ * u j₀ < 0 := by
        by_contra! hall
        linarith [Finset.sum_pos' (fun j _ ↦ hall j)
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ hu_i₀⟩]
      obtain ⟨j₀, hj₀_neg⟩ := hex_neg
      have hX_i₀j₀ : 0 < X i₀ j₀ := by
        rcases eq_or_lt_of_le (hX.2 i₀ j₀) with h0 | hpos
        · rw [← h0, zero_mul] at hj₀_neg; linarith
        · exact hpos
      have hu_j₀ : u j₀ < 0 := by nlinarith
      have hij_ne : i₀ ≠ j₀ := fun hEq ↦ by linarith [hEq ▸ hu_i₀]
      have hX_j₀i₀ : 0 < X j₀ i₀ := by rwa [isSymm_apply_eq hsymm j₀ i₀]
      have hX_j₀j₀ : 0 < X j₀ j₀ := by
        rcases eq_or_lt_of_le (hX.2 j₀ j₀) with h0 | hpos
        · linarith [(posSemidef_apply_eq_zero_of_diag_eq_zero hX.1 h0.symm i₀).2]
        · exact hpos
      let v : ι → ℝ := (-u j₀) • Pi.single i₀ 1 + (u i₀) • Pi.single j₀ 1
      have hv_i₀ : v i₀ = -u j₀ := by simp [v, hij_ne]
      have hv_j₀ : v j₀ = u i₀ := by simp [v, hij_ne.symm]
      have hv_other : ∀ k : ι, k ≠ i₀ → k ≠ j₀ → v k = 0 := fun k hki hkj ↦ by simp [v, hki, hkj]
      have hv_nonneg : ∀ k : ι, 0 ≤ v k := fun k ↦ by
        by_cases hki : k = i₀
        · rw [hki, hv_i₀]; linarith
        · by_cases hkj : k = j₀
          · rw [hkj, hv_j₀]; exact hu_i₀.le
          · rw [hv_other k hki hkj]
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        have h0j := congrFun hv0 j₀
        rw [hv_j₀, Pi.zero_apply] at h0j
        linarith
      have hv_range : v ∈ LinearMap.range X.mulVecLin := by
        rw [mem_range_mulVecLin_iff_forall_ker_dotProduct_eq_zero hsymm]
        intro z hz
        obtain ⟨c, rfl⟩ := hu_span z hz
        have huv : dotProduct u v = 0 := by
          simp only [v, dotProduct_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul]; ring
        rw [smul_dotProduct, smul_eq_mul, huv, mul_zero]
      obtain ⟨s, hs⟩ := hv_range
      refine ⟨s, v, {i₀, j₀}, hs, hv_nonneg, hv_ne, Finset.card_le_two, fun k ↦ ?_,
        fun a ha b hb ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
        · rcases hk with rfl | rfl
          · rw [hv_i₀]; linarith
          · rw [hv_j₀]; exact hu_i₀
        · by_contra! hnot; exact lt_irrefl 0 (hv_other k hnot.1 hnot.2 ▸ hk)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hi₀
        · exact hX_i₀j₀
        · exact hX_j₀i₀
        · exact hX_j₀j₀

private lemma isCpAux_of_card_le_four {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : IsDnnAux X) (hι : Fintype.card ι ≤ 4) :
    IsCpAux X := by
  classical
  let posCount : Matrix ι ι ℝ → ℕ := fun M ↦
    (Finset.univ.filter fun pq : ι × ι ↦ 0 < M pq.1 pq.2).card
  suffices hmain : ∀ μ : ℕ, ∀ Y : Matrix ι ι ℝ,
      IsDnnAux Y → Y.rank + posCount Y ≤ μ → IsCpAux Y from
    hmain (X.rank + posCount X) X hX le_rfl
  intro μ
  induction μ with
  | zero =>
    intro Y hY hμ
    exact isCpAux_of_rank_le_two hY (by omega)
  | succ μ ih =>
    intro Y hY hμ
    by_cases hr : Y.rank ≤ 2
    · exact isCpAux_of_rank_le_two hY hr
    · obtain ⟨s, v, supp, hv_eq, hv_nn, hv_ne, -, hv_supp, hsupp_pos⟩ :=
        exists_mem_range_support_le_two_of_card_le_four hY hι (by omega)
      have hsupp' : ∀ i j, 0 < v i → 0 < v j → 0 < Y i j := fun i j hvi hvj ↦
        hsupp_pos i ((hv_supp i).mpr hvi) j ((hv_supp j).mpr hvj)
      obtain ⟨-, t, ht_pos, -, hY'_dnn, -, hrank_le, hpos_sub, hdec⟩ :=
        exists_sub_smul_vecMulVec_of_mem_range hY hv_eq hv_nn hv_ne hsupp'
      set Y' : Matrix ι ι ℝ := Y - t • Matrix.vecMulVec v v
      have hsub_finset :
          Finset.univ.filter (fun pq : ι × ι ↦ 0 < Y' pq.1 pq.2) ⊆
            Finset.univ.filter (fun pq : ι × ι ↦ 0 < Y pq.1 pq.2) := fun pq hpq ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_sub pq.1 pq.2 (Finset.mem_filter.mp hpq).2⟩
      have hpos_le : posCount Y' ≤ posCount Y := Finset.card_le_card hsub_finset
      have hμ' : Y'.rank + posCount Y' ≤ μ := by
        rcases hdec with ⟨-, -, -, hrank_lt⟩ | ⟨p₀, q₀, -, -, hY_pos, hY'_zero⟩
        · omega
        · have hssub :
              Finset.univ.filter (fun pq : ι × ι ↦ 0 < Y' pq.1 pq.2) ⊂
                Finset.univ.filter (fun pq : ι × ι ↦ 0 < Y pq.1 pq.2) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_finset, fun hEq ↦ ?_⟩
            have hmemY : (p₀, q₀) ∈ Finset.univ.filter (fun pq : ι × ι ↦ 0 < Y pq.1 pq.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY_pos⟩
            rw [← hEq, Finset.mem_filter] at hmemY
            linarith [hmemY.2]
          have hpos_lt : posCount Y' < posCount Y := Finset.card_lt_card hssub
          omega
      have hsum : Y = Y' + t • Matrix.vecMulVec v v := by dsimp only [Y']; abel
      rw [hsum]
      exact isCpAux_add (ih Y' hY'_dnn hμ') (isCpAux_smul (isCpAux_vecMulVec hv_nn) ht_pos.le)

end PrivateMaxfieldMinc

/-! ### Diananda's copositive–SPN coincidence (`Fintype.card ι ≤ 4`) -/

section DianandaFour

/-- **Diananda's theorem (1962, forward direction)**: on any finite index type `ι` of cardinality
at most `4`, every symmetric copositive matrix `C : Matrix ι ι ℝ` is SPN-decomposable
(`PSD + NN`). -/
theorem IsCopositive.isSPNDecomposable_of_card_le_four {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hCop : C.IsCopositive) (hCs : C.IsSymm) (hι : Fintype.card ι ≤ 4) :
    C.IsSPNDecomposable :=
  isSPNDecomposable_of_isCopositive_of_forall_sum_vecMulVec
    (fun _ hXp hXn ↦ isCpAux_of_card_le_four ⟨hXp, hXn⟩ hι) hCs hCop

/-- **Diananda's theorem (1962)**: for any finite index type `ι` with `Fintype.card ι ≤ 4`, a
symmetric real matrix `C : Matrix ι ι ℝ` is copositive if and only if it is SPN-decomposable
(`PSD + NN`). -/
theorem isCopositive_iff_isSPNDecomposable_of_isSymm_of_card_le_four {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ 4) {C : Matrix ι ι ℝ} (hCs : C.IsSymm) :
    C.IsCopositive ↔ C.IsSPNDecomposable :=
  ⟨fun hCop ↦ hCop.isSPNDecomposable_of_card_le_four hCs hι, IsSPNDecomposable.isCopositive⟩

end DianandaFour

/-! ### Dimension-five Horn–Hall separation and exact sharpness at `Fintype.card ι ≤ 4` -/

section HornHallFive

/-- **Horn's `5 × 5` circulant copositive matrix** with `1` on the diagonal and at cyclic distances
`2, 3`, and `-1` at cyclic distances `1, 4`. -/
@[expose] def hornMatrix5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i - j = 1 ∨ i - j = 4 then -1 else 1

/-- Definitional formula for `Matrix.hornMatrix5`. -/
lemma hornMatrix5_def :
    hornMatrix5 = Matrix.of fun i j ↦ if i - j = 1 ∨ i - j = 4 then -1 else 1 := rfl

/-- Entry evaluation lemma for `Matrix.hornMatrix5`. -/
@[simp, grind =] lemma hornMatrix5_apply (i j : Fin 5) :
    hornMatrix5 i j = if i - j = 1 ∨ i - j = 4 then -1 else 1 := rfl

/-- Integer `5 × 3` factor matrix with rows `(10, 10, 0)`, `(10, 3, 10)`, `(10, -8, 6)`,
`(10, -8, -6)`, and `(10, 3, -10)` generating `Matrix.hallGram5`. -/
@[expose] def hallFactor5 : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 10 else if j = 1 then 10 else 0)
    else if i = 1 then (if j = 0 then 10 else if j = 1 then 3 else 10)
    else if i = 2 then (if j = 0 then 10 else if j = 1 then -8 else 6)
    else if i = 3 then (if j = 0 then 10 else if j = 1 then -8 else -6)
    else (if j = 0 then 10 else if j = 1 then 3 else -10)

/-- Definitional formula for `Matrix.hallFactor5`. -/
lemma hallFactor5_def :
    hallFactor5 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 10 else if j = 1 then 10 else 0)
      else if i = 1 then (if j = 0 then 10 else if j = 1 then 3 else 10)
      else if i = 2 then (if j = 0 then 10 else if j = 1 then -8 else 6)
      else if i = 3 then (if j = 0 then 10 else if j = 1 then -8 else -6)
      else (if j = 0 then 10 else if j = 1 then 3 else -10) := rfl

/-- Entry evaluation lemma for `Matrix.hallFactor5`. -/
@[simp, grind =] lemma hallFactor5_apply (i : Fin 5) (j : Fin 3) :
    hallFactor5 i j =
      if i = 0 then (if j = 0 then 10 else if j = 1 then 10 else 0)
      else if i = 1 then (if j = 0 then 10 else if j = 1 then 3 else 10)
      else if i = 2 then (if j = 0 then 10 else if j = 1 then -8 else 6)
      else if i = 3 then (if j = 0 then 10 else if j = 1 then -8 else -6)
      else (if j = 0 then 10 else if j = 1 then 3 else -10) := rfl

/-- **Dimension-five Hall-type doubly nonnegative Gram matrix** `hallFactor5 * hallFactor5ᵀ`. -/
@[expose] def hallGram5 : Matrix (Fin 5) (Fin 5) ℝ := hallFactor5 * hallFactor5ᵀ

/-- Definitional formula for `Matrix.hallGram5`. -/
lemma hallGram5_def : hallGram5 = hallFactor5 * hallFactor5ᵀ := rfl

/-- Entry evaluation lemma for `Matrix.hallGram5`. -/
@[simp, grind =] lemma hallGram5_apply (i j : Fin 5) :
    hallGram5 i j = ∑ r : Fin 3, hallFactor5 i r * hallFactor5 j r := by
  simp [hallGram5_def, Matrix.mul_apply, Matrix.transpose_apply]

private lemma hornMatrix5_apply_decide (i j : Fin 5) :
    hornMatrix5 i j = if decide (i - j = 1 ∨ i - j = 4) then -1 else 1 := by
  simp only [hornMatrix5_apply, decide_eq_true_eq]

private lemma fin5_neg_eq :
    (-1 : Fin 5) = 4 ∧ (-2 : Fin 5) = 3 ∧ (-3 : Fin 5) = 2 ∧ (-4 : Fin 5) = 1 := by decide

/-- `Matrix.hornMatrix5` is symmetric. -/
theorem isSymm_hornMatrix5 : hornMatrix5.IsSymm := by
  ext i j
  have hcond : decide (j - i = 1 ∨ j - i = 4) = decide (i - j = 1 ∨ i - j = 4) := by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.transpose_apply, hornMatrix5_apply_decide, hcond]

/-- **Horn's matrix `Matrix.hornMatrix5` is copositive** on `Fin 5`. -/
theorem isCopositive_hornMatrix5 : hornMatrix5.IsCopositive := by
  intro x hx
  obtain ⟨k, -, hk_min⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  let y : Fin 5 → ℝ := fun i ↦ x (i + k)
  have hy_nonneg : ∀ i : Fin 5, 0 ≤ y i := fun i ↦ hx (i + k)
  have hy0_le_y1 : y 0 ≤ y 1 := by simpa only [y, zero_add] using hk_min (1 + k) (Finset.mem_univ _)
  have hshift : dotProduct y (hornMatrix5 *ᵥ y) = dotProduct x (hornMatrix5 *ᵥ x) := by
    have hmul : ∀ i : Fin 5, (hornMatrix5 *ᵥ y) i = (hornMatrix5 *ᵥ x) (i + k) := fun i ↦ by
      simp only [y, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (Equiv.addRight k) (fun j ↦ hornMatrix5 (i + k) j * x j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change hornMatrix5 i j * x (j + k) = hornMatrix5 (i + k) (j + k) * x (j + k)
      simp only [hornMatrix5_apply, add_sub_add_right_eq_sub]
    simp only [dotProduct, hmul]
    exact Equiv.sum_comp (Equiv.addRight k) (fun a ↦ x a * (hornMatrix5 *ᵥ x) a)
  have hid : dotProduct y (hornMatrix5 *ᵥ y) =
      (y 0 - y 1 + y 2 - y 3 + y 4) ^ 2 + 4 * y 0 * y 3 + 4 * (y 1 - y 0) * y 4 := by
    obtain ⟨hn1, hn2, hn3, hn4⟩ := fin5_neg_eq
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, hornMatrix5_apply]
    norm_num; rw [hn1, hn2, hn3, hn4]; norm_num; ring
  rw [← hshift, hid]
  linarith [sq_nonneg (y 0 - y 1 + y 2 - y 3 + y 4),
    mul_nonneg (hy_nonneg 0) (hy_nonneg 3),
    mul_nonneg (sub_nonneg.mpr hy0_le_y1) (hy_nonneg 4)]

/-- `Matrix.hallGram5` is positive semidefinite. -/
theorem posSemidef_hallGram5 : hallGram5.PosSemidef := by
  simpa only [hallGram5_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose hallFactor5

/-- `Matrix.hallGram5` is entrywise nonnegative (in fact every entry is at least `9`). -/
theorem isEntrywiseNonneg_hallGram5 : hallGram5.IsEntrywiseNonneg :=
  isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      (simp only [hallGram5_apply, Fin.sum_univ_three, hallFactor5_apply]; norm_num)

/-- Exact Frobenius trace pairing `(hornMatrix5 * hallGram5).trace = -140`. -/
theorem trace_hornMatrix5_mul_hallGram5 : (hornMatrix5 * hallGram5).trace = -140 := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := fin5_neg_eq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_five,
    Fin.sum_univ_three, hornMatrix5_apply, hallGram5_apply, hallFactor5_apply]
  norm_num; rw [hn1, hn2, hn3, hn4]; norm_num

/-- **Horn's matrix `Matrix.hornMatrix5` is not SPN-decomposable** (`H₅ ∈ COP₅ \ SPN₅`). -/
theorem not_isSPNDecomposable_hornMatrix5 : ¬ hornMatrix5.IsSPNDecomposable := fun hspn ↦ by
  linarith [hspn.trace_mul_nonneg posSemidef_hallGram5 isEntrywiseNonneg_hallGram5,
    trace_hornMatrix5_mul_hallGram5]

private lemma trace_mul_vecMulVec_priv {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (v : ι → ℝ) :
    (C * Matrix.vecMulVec v v).trace = dotProduct v (C *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **`Matrix.hallGram5` is not completely positive** (`X₅ ∈ DNN₅ \ CP₅`). -/
theorem not_exists_sum_vecMulVec_nonneg_hallGram5 :
    ¬ ∃ (m : ℕ) (V : Fin m → Fin 5 → ℝ),
      (∀ k i, 0 ≤ V k i) ∧ hallGram5 = ∑ k, Matrix.vecMulVec (V k) (V k) := by
  rintro ⟨m, V, hV, hEq⟩
  have htr : 0 ≤ (hornMatrix5 * hallGram5).trace := by
    rw [hEq, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [trace_mul_vecMulVec_priv]
    exact isCopositive_hornMatrix5 (V k) (hV k)
  linarith [trace_hornMatrix5_mul_hallGram5]

/-- Strict cone separation `SPN₅ ⊊ COP₅` on `Fin 5`: there exists a `5 × 5` symmetric copositive
matrix that is not SPN-decomposable. -/
theorem exists_isSymm_isCopositive_not_isSPNDecomposable_fin_five :
    ∃ C : Matrix (Fin 5) (Fin 5) ℝ, C.IsSymm ∧ C.IsCopositive ∧ ¬ C.IsSPNDecomposable :=
  ⟨hornMatrix5, isSymm_hornMatrix5, isCopositive_hornMatrix5, not_isSPNDecomposable_hornMatrix5⟩

private lemma exists_congr_indicator_of_five_le_card {ι : Type*} [Fintype ι]
    (hι : 5 ≤ Fintype.card ι) (A : Matrix (Fin 5) (Fin 5) ℝ) :
    ∃ (e : Fin 5 ↪ ι) (M : Matrix (Fin 5) ι ℝ),
      M.IsEntrywiseNonneg ∧ (Mᵀ * A * M).submatrix e e = A := by
  classical
  let e : Fin 5 ↪ ι := (Fin.castLEEmb hι).trans (Fintype.equivFin ι).symm.toEmbedding
  let M : Matrix (Fin 5) ι ℝ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hM : M.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun i j ↦ by
    by_cases hij : e i = j <;> simp [M, hij]
  refine ⟨e, M, hM, ?_⟩
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, M,
    Matrix.of_apply, e.injective.eq_iff]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hra; simp [hra]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro r _ hrb; simp [hrb]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

/-- For every finite index type `ι` with `5 ≤ Fintype.card ι`, there exists a symmetric copositive
matrix on `ι` that is not SPN-decomposable. -/
theorem exists_isSymm_isCopositive_not_isSPNDecomposable_of_five_le_card {ι : Type*} [Fintype ι]
    (hι : 5 ≤ Fintype.card ι) :
    ∃ C : Matrix ι ι ℝ, C.IsSymm ∧ C.IsCopositive ∧ ¬ C.IsSPNDecomposable := by
  obtain ⟨e, M, hM, hsub⟩ := exists_congr_indicator_of_five_le_card hι hornMatrix5
  have hsym : (Mᵀ * hornMatrix5 * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      isSymm_hornMatrix5, Matrix.mul_assoc]
  have hcop : (Mᵀ * hornMatrix5 * M).IsCopositive := fun v hv ↦ by
    have hMv : ∀ i, 0 ≤ (M *ᵥ v) i := fun i ↦ hM.mulVec_nonneg hv i
    have hquad : dotProduct v ((Mᵀ * hornMatrix5 * M) *ᵥ v) =
        dotProduct (M *ᵥ v) (hornMatrix5 *ᵥ (M *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [hquad]
    exact isCopositive_hornMatrix5 (M *ᵥ v) hMv
  exact ⟨Mᵀ * hornMatrix5 * M, hsym, hcop,
    fun hspn ↦ not_isSPNDecomposable_hornMatrix5 (hsub ▸ hspn.submatrix e)⟩

/-- **Exact dimension threshold for Diananda's theorem**: on a finite index type `ι`, symmetric
copositive matrices coincide with SPN-decomposable matrices if and only if
`Fintype.card ι ≤ 4`. -/
theorem forall_isCopositive_iff_isSPNDecomposable_of_isSymm_iff_card_le_four
    (ι : Type*) [Fintype ι] :
    (∀ C : Matrix ι ι ℝ, C.IsSymm → (C.IsCopositive ↔ C.IsSPNDecomposable)) ↔
      Fintype.card ι ≤ 4 := by
  refine ⟨fun hall ↦ ?_, fun hι C hCs ↦
    isCopositive_iff_isSPNDecomposable_of_isSymm_of_card_le_four hι hCs⟩
  by_contra! hgt
  obtain ⟨C, hCs, hCcop, hCnspn⟩ :=
    exists_isSymm_isCopositive_not_isSPNDecomposable_of_five_le_card hgt
  exact hCnspn ((hall C hCs).mp hCcop)

end HornHallFive

end Matrix
