module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.FiniteDeterminant
public import PaperLib.NumberTheory.QSeries.A2Determinant

/-!
# Analytic Gessel--Krattenthaler Determinant Limit and Rank-Three Bridge

Analytic $L \to \infty$ limit of the Gessel--Krattenthaler cylindric determinant formula on the
open complex unit disk $\lVert q \rVert < 1$, together with its rank-$3$ specialization bridging
`PaperLib.CylindricPartition.gkBounded` directly to Warnaar's auxiliary $\mathrm{A}_2^{(1)}$
determinant sum `QSeries.A2Rational.sAux`.

## Main declarations

- `PaperLib.CylindricPartition.gkInfMat`,
  `PaperLib.CylindricPartition.det_gkInfMat_eq_zero_of_not_mem`,
  `PaperLib.CylindricPartition.gkBounded_eq_sum_det_box`,
  `PaperLib.CylindricPartition.gkBounded_eq_sum_det`:
  the $L \to \infty$ analytic determinant formula for `gkBounded c N q` over $\mathbb{C}$ when
  $q \ne 0$ and $\lVert q \rVert < 1$.
- `PaperLib.CylindricPartition.gkRank3InfMat`,
  `PaperLib.CylindricPartition.profileRho_eq_profileTail`,
  `PaperLib.CylindricPartition.gkBounded_rank3_eq_det`: rank-$3$ determinant specialization via
  `QSeries.A2Rational.prefExp` and `QSeries.A2Rational.profileRho`.
- `PaperLib.CylindricPartition.tendsto_sAux_eq_gkBounded`: exact $M \to \infty$ analytic bridge
  $(q; q)_\infty^3 S_{M, N} \to \mathrm{GK}_{(c_0, c_1, c_2), N}(q)$.
- `PaperLib.CylindricPartition.gkBounded_zero_maxPart`,
  `PaperLib.CylindricPartition.gkBounded_ones_zero_half`:
  base evaluation at $N = 0$ and concrete non-vacuity witness for $c = (1, 1, 1)$ at $q = 1 / 2$.
-/

public section

namespace PaperLib.CylindricPartition

/-! ### Analytic $L \to \infty$ Determinant Formula for `gkBounded` -/

section AnalyticDeterminant

variable {r : ℕ}

private theorem tendsto_finset_sum' {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

private theorem tendsto_finset_prod' {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (nhds (∏ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s hi ih =>
    simp_rw [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- The `r × r` matrix in the `L → ∞` Gessel--Krattenthaler cylindric determinant formula for
`gkBounded c N q`. -/
@[expose] def gkInfMat {K : Type*} [Field K] (c : Fin r → ℕ) (N : ℕ) (q : K) (k : Fin r → ℤ) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j ↦
    q ^ gkDetExp c k i j *
      QSeries.A2Bailey.invQPoch q ((N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - (j.val : ℤ))

@[simp, grind =]
theorem gkInfMat_apply {K : Type*} [Field K] (c : Fin r → ℕ) (N : ℕ) (q : K)
    (k : Fin r → ℤ) (i j : Fin r) :
    gkInfMat c N q k i j =
      q ^ gkDetExp c k i j *
        QSeries.A2Bailey.invQPoch q ((N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - (j.val : ℤ)) := rfl

/-- Helper limit: for `q : ℂ` with `‖q‖ < 1` and any integers `B c_A : ℤ`, as `L → ∞` in `ℕ`,
`qBinomZ q (B + (L + c_A)) (L + c_A)` converges to `QSeries.A2Bailey.invQPoch q B`. -/
private theorem tendsto_qBinomZ_add_atTop {q : ℂ} (hq : ‖q‖ < 1) (B c_A : ℤ) :
    Filter.Tendsto
      (fun L : ℕ ↦ qBinomZ q (B + ((L : ℤ) + c_A)) ((L : ℤ) + c_A))
      Filter.atTop (nhds (QSeries.A2Bailey.invQPoch q B)) := by
  by_cases hB : 0 ≤ B
  · have hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := fun m hm ↦ by
      have heq : q ^ (m + 1) = 1 := (sub_eq_zero.mp hm).symm
      have hlt : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hne_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    let s : ℕ := c_A.natAbs
    have htend_a : Filter.Tendsto
        (fun L : ℕ ↦ TauCeti.qPochhammer q q (((L : ℤ) + c_A).toNat))
        Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) := by
      have hshift := (TauCeti.tendsto_qPochhammer hq q).comp
        (Filter.tendsto_add_atTop_nat (c_A + (s : ℤ)).toNat)
      have hsub := hshift.comp (Filter.tendsto_sub_atTop_nat s)
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop s] with L hL
      dsimp only [Function.comp_def]
      congr 1; omega
    have htend_top : Filter.Tendsto
        (fun L : ℕ ↦ TauCeti.qPochhammer q q (B.toNat + ((L : ℤ) + c_A).toNat))
        Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) := by
      have hshift := (TauCeti.tendsto_qPochhammer hq q).comp
        (Filter.tendsto_add_atTop_nat (B.toNat + (c_A + (s : ℤ)).toNat))
      have hsub := hshift.comp (Filter.tendsto_sub_atTop_nat s)
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop s] with L hL
      dsimp only [Function.comp_def]
      congr 1; omega
    have hquot : Filter.Tendsto
        (fun L : ℕ ↦
          TauCeti.qPochhammer q q (B.toNat + ((L : ℤ) + c_A).toNat) *
            (TauCeti.qPochhammer q q (((L : ℤ) + c_A).toNat))⁻¹ *
            QSeries.A2Bailey.invQPoch q B)
        Filter.atTop (nhds (QSeries.A2Bailey.invQPoch q B)) := by
      have h1 := (htend_top.mul (htend_a.inv₀ hne_inf)).mul_const (QSeries.A2Bailey.invQPoch q B)
      rwa [mul_inv_cancel₀ hne_inf, one_mul] at h1
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop s] with L hL
    have ha_nn : 0 ≤ (L : ℤ) + c_A := by omega
    have htop_nn : 0 ≤ B + ((L : ℤ) + c_A) := by omega
    rw [qBinomZ_of_nonneg q htop_nn ha_nn]
    have htoNat : (B + ((L : ℤ) + c_A)).toNat = B.toNat + ((L : ℤ) + c_A).toNat := by omega
    rw [htoNat, QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hq1]
    have hdiff : ((B.toNat + ((L : ℤ) + c_A).toNat : ℕ) : ℤ) -
        (((L : ℤ) + c_A).toNat : ℤ) = B := by omega
    rw [hdiff, QSeries.A2Bailey.invQPoch_natCast]
  · have hBneg : B < 0 := not_le.mp hB
    rw [QSeries.A2Bailey.invQPoch_of_neg q hBneg]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with L
    exact (qBinomZ_of_lt q (by omega)).symm

variable [NeZero r]

/-- Whenever `k : Fin r → ℤ` has `∑ i, k i = 0` and falls outside `zeroSumBox r N`, the infinite
determinant `(gkInfMat c N q k).det` vanishes. -/
theorem det_gkInfMat_eq_zero_of_not_mem {K : Type*} [Field K] (c : Fin r → ℕ) (N : ℕ)
    (q : K) {k : Fin r → ℤ} (hsum : ∑ i : Fin r, k i = 0)
    (hout : k ∉ zeroSumBox r (N : ℤ)) :
    (gkInfMat c N q k).det = 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hneg : ∃ i : Fin r,
      (N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - ((σ i).val : ℤ) < 0 := by
    by_contra hall; push Not at hall
    exact hout (mem_zeroSumBox.mpr ⟨winding_bound_of_nonneg hsum hall, hsum⟩)
  obtain ⟨i, hi⟩ := hneg
  have hzero : (gkInfMat c N q k).transpose (σ i) i = 0 := by
    simp only [Matrix.transpose_apply, gkInfMat_apply, QSeries.A2Bailey.invQPoch_of_neg q hi,
      mul_zero]
  rw [Finset.prod_eq_zero (f := fun j ↦ (gkInfMat c N q k).transpose (σ j) j)
    (Finset.mem_univ i) hzero, mul_zero]

/-- Analytic cylindric determinant formula (`L → ∞` limit) over any zero-sum box `B ≥ N`:
for `q : ℂ` with `q ≠ 0` and `‖q‖ < 1`, `gkBounded c N q` equals the finite sum over
`k ∈ zeroSumBox r B` of `(gkInfMat c N q k).det`. -/
theorem gkBounded_eq_sum_det_box {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (c : Fin r → ℕ) (N : ℕ) {B : ℤ} (hB : (N : ℤ) ≤ B) :
    gkBounded c N q = ∑ k ∈ zeroSumBox r B, (gkInfMat c N q k).det := by
  have hentry : ∀ (k : Fin r → ℤ) (i j : Fin r),
      Filter.Tendsto (fun L : ℕ ↦ gkFiniteMat c N L q k i j) Filter.atTop
        (nhds (gkInfMat c N q k i j)) := fun k i j ↦ by
    simp only [gkFiniteMat_apply, gkInfMat_apply]
    refine Filter.Tendsto.const_mul _ ?_
    let B_ij : ℤ := (N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - (j.val : ℤ)
    let c_ij : ℤ := -(profileTail c j : ℤ) - ((profileSum c + r : ℕ) : ℤ) * k i +
      (j.val : ℤ) - (i.val : ℤ)
    refine (tendsto_qBinomZ_add_atTop hq B_ij c_ij).congr fun L ↦ ?_
    congr 1 <;> [dsimp only [B_ij, c_ij]; dsimp only [c_ij]] <;> push_cast <;> ring
  have hdet : ∀ k : Fin r → ℤ,
      Filter.Tendsto (fun L : ℕ ↦ (gkFiniteMat c N L q k).det) Filter.atTop
        (nhds (gkInfMat c N q k).det) := fun k ↦ by
    simp_rw [Matrix.det_apply']
    refine tendsto_finset_sum' _ fun σ _ ↦ ?_
    simpa only [Units.smul_def, zsmul_eq_mul] using
      (tendsto_finset_prod' _ fun i _ ↦ hentry k (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hsum : Filter.Tendsto
      (fun L : ℕ ↦ ∑ k ∈ zeroSumBox r B, (gkFiniteMat c N L q k).det)
      Filter.atTop (nhds (∑ k ∈ zeroSumBox r B, (gkInfMat c N q k).det)) := by
    classical
    exact tendsto_finset_sum' _ fun k _ ↦ hdet k
  have hpoly : Filter.Tendsto (fun L : ℕ ↦ gkBoundedPoly c N L q) Filter.atTop
      (nhds (∑ k ∈ zeroSumBox r B, (gkInfMat c N q k).det)) := by
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (profileTail c ⟨0, NeZero.pos r⟩)] with L hL
    exact (gkBoundedPoly_eq_sum_det_box hq0 c N L hL hB).symm
  exact tendsto_nhds_unique (tendsto_gkBoundedPoly c N hq) hpoly

/-- Analytic cylindric determinant formula over the canonical box `zeroSumBox r N`. -/
theorem gkBounded_eq_sum_det {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c : Fin r → ℕ) (N : ℕ) :
    gkBounded c N q = ∑ k ∈ zeroSumBox r (N : ℤ), (gkInfMat c N q k).det :=
  gkBounded_eq_sum_det_box hq0 hq c N le_rfl

end AnalyticDeterminant

/-! ### Rank-$3$ Specialization and Bridge to `QSeries.A2Rational.sAux` -/

section RankThree

/-- The `3 × 3` matrix in the rank-$3$ Gessel--Krattenthaler determinant formula with entries
`q ^ ((ρ i - ρ j) * (3 * l i - (i + 1))) / (q; q)_{N - 3 * l i + i - j}`. -/
@[expose] def gkRank3InfMat {K : Type*} [Field K] (q : K) (ρ : Fin 3 → ℤ) (N : ℕ)
    (l : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1))) *
      QSeries.A2Bailey.invQPoch q ((N : ℤ) - 3 * l i + (i.val : ℤ) - (j.val : ℤ))

@[simp, grind =]
theorem gkRank3InfMat_apply {K : Type*} [Field K] (q : K) (ρ : Fin 3 → ℤ) (N : ℕ)
    (l : Fin 3 → ℤ) (i j : Fin 3) :
    gkRank3InfMat q ρ N l i j =
      q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1))) *
        QSeries.A2Bailey.invQPoch q ((N : ℤ) - 3 * l i + (i.val : ℤ) - (j.val : ℤ)) := rfl

/-- Exact relation `ρ_j = ν_j + 3 - (j + 1)` between `QSeries.A2Rational.profileRho c₁ c₂` and
`profileTail ![c₀, c₁, c₂]`. -/
theorem profileRho_eq_profileTail (c₀ c₁ c₂ : ℕ) (j : Fin 3) :
    QSeries.A2Rational.profileRho c₁ c₂ j =
      (profileTail (![c₀, c₁, c₂] : Fin 3 → ℕ) j : ℤ) + 3 - ((j.val : ℤ) + 1) := by
  let c : Fin 3 → ℕ := ![c₀, c₁, c₂]
  have h2 : profileTail c 2 = 0 := profileTail_last c
  have h1 : profileTail c 1 = c 2 + profileTail c 2 :=
    profileTail_eq_add_succ c (i := 1) (by decide)
  have h0 : profileTail c 0 = c 1 + profileTail c 1 :=
    profileTail_eq_add_succ c (i := 0) (by decide)
  have hc1 : c 1 = c₁ := rfl
  have hc2 : c 2 = c₂ := rfl
  fin_cases j
  · change QSeries.A2Rational.profileRho c₁ c₂ 0 = (profileTail c 0 : ℤ) + 3 - (0 + 1)
    rw [QSeries.A2Rational.profileRho_zero, h0, h1, h2, hc1, hc2]; push_cast; ring
  · change QSeries.A2Rational.profileRho c₁ c₂ 1 = (profileTail c 1 : ℤ) + 3 - (1 + 1)
    rw [QSeries.A2Rational.profileRho_one, h1, h2, hc2]; push_cast; ring
  · change QSeries.A2Rational.profileRho c₁ c₂ 2 = (profileTail c 2 : ℤ) + 3 - (2 + 1)
    rw [QSeries.A2Rational.profileRho_two, h2]; ring

/-- Algebraic exponent identity transforming `(gkInfMat ![c₀, c₁, c₂] N q (-l)).det` into
`q ^ prefExp d ρ l * (gkRank3InfMat q ρ N l).det` for any zero-sum triple `l = lVec l₀ l₁`. -/
private theorem det_gkInfMat_rank3_eq {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (c₀ c₁ c₂ N : ℕ) (l₀ l₁ : ℤ) :
    (gkInfMat (![c₀, c₁, c₂] : Fin 3 → ℕ) N q (-QSeries.A2Rational.lVec l₀ l₁)).det =
      q ^ QSeries.A2Rational.prefExp ((c₀ + c₁ + c₂ : ℕ) : ℤ)
          (QSeries.A2Rational.profileRho c₁ c₂) (QSeries.A2Rational.lVec l₀ l₁) *
        (gkRank3InfMat q (QSeries.A2Rational.profileRho c₁ c₂) N
          (QSeries.A2Rational.lVec l₀ l₁)).det := by
  set c : Fin 3 → ℕ := ![c₀, c₁, c₂]
  set d : ℤ := ((c₀ + c₁ + c₂ : ℕ) : ℤ)
  set ρ : Fin 3 → ℤ := QSeries.A2Rational.profileRho c₁ c₂
  set l : Fin 3 → ℤ := QSeries.A2Rational.lVec l₀ l₁
  have hd : (profileSum c : ℤ) = d := by
    simp only [profileSum_def, Fin.sum_univ_three, c, d]; push_cast; ring
  have hnu : ∀ j : Fin 3, (profileTail c j : ℤ) - ((j.val : ℤ) + 1) = ρ j - 3 := fun j ↦ by
    have := profileRho_eq_profileTail c₀ c₁ c₂ j
    dsimp only [c, ρ] at this ⊢; linarith
  rw [← Matrix.det_transpose (gkInfMat c N q (-l)), Matrix.det_apply',
    ← Matrix.det_transpose (gkRank3InfMat q ρ N l), Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin 3, gkInfMat c N q (-l) i (σ i) =
    q ^ QSeries.A2Rational.prefExp d ρ l *
      (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin 3, gkRank3InfMat q ρ N l i (σ i))
  rw [mul_left_comm (q ^ QSeries.A2Rational.prefExp d ρ l)]
  congr 1
  simp only [gkInfMat_apply, gkRank3InfMat_apply, Pi.neg_apply, Nat.cast_ofNat,
    Finset.prod_mul_distrib]
  have hpoch : (∏ i : Fin 3,
      QSeries.A2Bailey.invQPoch q ((N : ℤ) + 3 * -l i + (i.val : ℤ) - ((σ i).val : ℤ))) =
      ∏ i : Fin 3,
        QSeries.A2Bailey.invQPoch q ((N : ℤ) - 3 * l i + (i.val : ℤ) - ((σ i).val : ℤ)) :=
    Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  rw [hpoch, ← mul_assoc]
  congr 1
  simp only [Fin.prod_univ_three, ← zpow_add₀ hq0]
  congr 1
  have hsum_σval : ∑ i : Fin 3, ((σ i).val : ℤ) = ∑ i : Fin 3, (i.val : ℤ) :=
    Fintype.sum_equiv σ (fun i ↦ ((σ i).val : ℤ)) (fun i ↦ (i.val : ℤ)) (fun _ ↦ rfl)
  have hsum_σρ : ∑ i : Fin 3, ((σ i).val : ℤ) * ρ (σ i) = ∑ i : Fin 3, (i.val : ℤ) * ρ i :=
    Fintype.sum_equiv σ (fun i ↦ ((σ i).val : ℤ) * ρ (σ i))
      (fun i ↦ (i.val : ℤ) * ρ i) (fun _ ↦ rfl)
  have hsum_ρ : ∑ i : Fin 3, ρ (σ i) = ∑ i : Fin 3, ρ i :=
    Fintype.sum_equiv σ (fun i ↦ ρ (σ i)) (fun i ↦ ρ i) (fun _ ↦ rfl)
  simp only [Fin.sum_univ_three] at hsum_σval hsum_σρ hsum_ρ
  simp only [QSeries.A2Rational.prefExp_def, gkDetExp_def, Fin.sum_univ_three, Pi.neg_apply,
    hnu (σ 0), hnu (σ 1), hnu (σ 2)]
  have hps : ((profileSum c + 3 : ℕ) : ℤ) = d + 3 := by push_cast; linarith
  rw [hps]
  have htri : ∀ x : ℤ, (-x) * (-x - 1) / 2 = x * (x - 1) / 2 + x := fun x ↦ by
    have h1 := Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self (-x)))
    have h2 := Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self x))
    linarith
  rw [htri (l 0), htri (l 1), htri (l 2)]
  have hl_sum : l 0 + l 1 + l 2 = 0 := QSeries.A2Rational.lVec_sum l₀ l₁
  have hρ2 : ρ 2 = 0 := QSeries.A2Rational.profileRho_two c₁ c₂
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hsum_σval hsum_σρ ⊢
  linear_combination
    3 * hsum_σval - hsum_σρ - hsum_ρ +
      (3 * (d + 3) + 9) * hl_sum - 3 * l 2 * hρ2

/-- Rank-$3$ cylindric determinant formula: for any rank-$3$ profile `(c₀, c₁, c₂)`, bound `N : ℕ`,
and `q : ℂ` with `q ≠ 0` and `‖q‖ < 1`, `gkBounded ![c₀, c₁, c₂] N q` equals the finite double sum
over `l₀, l₁ ∈ [-N - 2, N + 2]` of `q ^ prefExp d ρ l * (gkRank3InfMat q ρ N l).det`. -/
theorem gkBounded_rank3_eq_det {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c₀ c₁ c₂ N : ℕ) :
    gkBounded (![c₀, c₁, c₂] : Fin 3 → ℕ) N q =
      ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
        ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
          q ^ QSeries.A2Rational.prefExp ((c₀ + c₁ + c₂ : ℕ) : ℤ)
              (QSeries.A2Rational.profileRho c₁ c₂) (QSeries.A2Rational.lVec l₀ l₁) *
            (gkRank3InfMat q (QSeries.A2Rational.profileRho c₁ c₂) N
              (QSeries.A2Rational.lVec l₀ l₁)).det := by
  let B : ℤ := 2 * ((N : ℤ) + 2)
  rw [gkBounded_eq_sum_det_box hq0 hq (![c₀, c₁, c₂] : Fin 3 → ℕ) N (B := B) (by omega)]
  let I : Finset ℤ := Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2)
  rw [← Finset.sum_product']
  let emb : ℤ × ℤ → (Fin 3 → ℤ) := fun p ↦ -QSeries.A2Rational.lVec p.1 p.2
  have hsub : (I ×ˢ I).image emb ⊆ zeroSumBox 3 B := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨l₀, l₁⟩, hmem, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hmem
    rw [mem_zeroSumBox]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change -B ≤ -QSeries.A2Rational.lVec l₀ l₁ 0 ∧ -QSeries.A2Rational.lVec l₀ l₁ 0 ≤ B
        rw [QSeries.A2Rational.lVec_zero]; dsimp only [B]; omega
      · change -B ≤ -QSeries.A2Rational.lVec l₀ l₁ 1 ∧ -QSeries.A2Rational.lVec l₀ l₁ 1 ≤ B
        rw [QSeries.A2Rational.lVec_one]; dsimp only [B]; omega
      · change -B ≤ -QSeries.A2Rational.lVec l₀ l₁ 2 ∧ -QSeries.A2Rational.lVec l₀ l₁ 2 ≤ B
        rw [QSeries.A2Rational.lVec_two]; dsimp only [B]; omega
    · simp only [emb, Pi.neg_apply, Fin.sum_univ_three, QSeries.A2Rational.lVec_zero,
        QSeries.A2Rational.lVec_one, QSeries.A2Rational.lVec_two]; ring
  have hvanish : ∀ k ∈ zeroSumBox 3 B, k ∉ (I ×ˢ I).image emb →
      (gkInfMat (![c₀, c₁, c₂] : Fin 3 → ℕ) N q k).det = 0 := by
    intro k hk hnot
    refine det_gkInfMat_eq_zero_of_not_mem _ N q (mem_zeroSumBox.mp hk).2 fun hkN ↦ hnot ?_
    rw [mem_zeroSumBox] at hkN
    refine Finset.mem_image.mpr ⟨(-k 0, -k 1), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have h0 := hkN.1 0; have h1 := hkN.1 1
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · ext i
      have hksum : k 0 + k 1 + k 2 = 0 := by simpa [Fin.sum_univ_three] using hkN.2
      fin_cases i
      · change -QSeries.A2Rational.lVec (-k 0) (-k 1) 0 = k 0
        rw [QSeries.A2Rational.lVec_zero]; omega
      · change -QSeries.A2Rational.lVec (-k 0) (-k 1) 1 = k 1
        rw [QSeries.A2Rational.lVec_one]; omega
      · change -QSeries.A2Rational.lVec (-k 0) (-k 1) 2 = k 2
        rw [QSeries.A2Rational.lVec_two]; omega
  rw [← Finset.sum_subset hsub hvanish, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ⟨l₀, l₁⟩ _ ↦ det_gkInfMat_rank3_eq hq0 c₀ c₁ c₂ N l₀ l₁
  · intro ⟨a₀, a₁⟩ _ ⟨b₀, b₁⟩ _ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [emb, Pi.neg_apply, QSeries.A2Rational.lVec_zero,
      QSeries.A2Rational.lVec_one] at h0 h1
    exact Prod.ext (by omega) (by omega)

/-- Analytic bridge to `QSeries.A2Rational.sAux`: for any rank-$3$ profile `(c₀, c₁, c₂)`, bound
`N : ℕ`, and `q : ℂ` with `q ≠ 0` and `‖q‖ < 1`,
`(q; q)_∞^3 * S_{M, N} → GK_{(c₀, c₁, c₂), N}(q)` as `M → ∞`. -/
theorem tendsto_sAux_eq_gkBounded {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c₀ c₁ c₂ N : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (TauCeti.qPochhammerInf q q) ^ 3 * QSeries.A2Rational.sAux q c₀ c₁ c₂ M N)
      Filter.atTop
      (nhds (gkBounded (![c₀, c₁, c₂] : Fin 3 → ℕ) N q)) := by
  have hne_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hinv_shift : ∀ s : ℤ,
      Filter.Tendsto (fun M : ℕ ↦ QSeries.A2Bailey.invQPoch q ((M : ℤ) + s))
        Filter.atTop (nhds (TauCeti.qPochhammerInf q q)⁻¹) := fun s ↦ by
    let m₀ : ℕ := s.natAbs
    have hshift := (TauCeti.tendsto_qPochhammer hq q).comp
      (Filter.tendsto_add_atTop_nat (s + (m₀ : ℤ)).toNat)
    have hsub := (hshift.comp (Filter.tendsto_sub_atTop_nat m₀)).inv₀ hne_inf
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m₀] with M hM
    dsimp only [Function.comp_def]
    rw [QSeries.A2Bailey.invQPoch_of_nonneg q (by omega)]
    congr 2; omega
  set d : ℤ := ((c₀ + c₁ + c₂ : ℕ) : ℤ)
  set ρ : Fin 3 → ℤ := QSeries.A2Rational.profileRho c₁ c₂
  have hterm : ∀ l₀ l₁ : ℤ,
      Filter.Tendsto
        (fun M : ℕ ↦
          (TauCeti.qPochhammerInf q q) ^ 3 *
            (q ^ QSeries.A2Rational.prefExp d ρ (QSeries.A2Rational.lVec l₀ l₁) *
              QSeries.A2Rational.detTerm q ρ M N (QSeries.A2Rational.lVec l₀ l₁)))
        Filter.atTop
        (nhds
          (q ^ QSeries.A2Rational.prefExp d ρ (QSeries.A2Rational.lVec l₀ l₁) *
            (gkRank3InfMat q ρ N (QSeries.A2Rational.lVec l₀ l₁)).det)) := fun l₀ l₁ ↦ by
    set l := QSeries.A2Rational.lVec l₀ l₁
    have hdet_M :
        Filter.Tendsto
          (fun M : ℕ ↦ (TauCeti.qPochhammerInf q q) ^ 3 * QSeries.A2Rational.detTerm q ρ M N l)
          Filter.atTop (nhds (gkRank3InfMat q ρ N l).det) := by
      simp_rw [QSeries.A2Rational.detTerm_def, Matrix.det_apply', Finset.mul_sum]
      refine tendsto_finset_sum' _ fun σ _ ↦ ?_
      have hprod :
          Filter.Tendsto
            (fun M : ℕ ↦ ∏ i : Fin 3, QSeries.A2Rational.detMat q ρ M N l (σ i) i)
            Filter.atTop
            (nhds (((TauCeti.qPochhammerInf q q)⁻¹) ^ 3 *
              ∏ i : Fin 3, gkRank3InfMat q ρ N l (σ i) i)) := by
        have hp := tendsto_finset_prod'
          (f := fun i M ↦ QSeries.A2Rational.detMat q ρ M N l (σ i) i)
          Finset.univ fun i _ ↦ by
            simp only [QSeries.A2Rational.detMat_apply]
            exact (((hinv_shift (3 * l (σ i) + (i.val : ℤ) - ((σ i).val : ℤ))).const_mul
              (q ^ ((ρ (σ i) - ρ i) * (3 * l (σ i) - (((σ i).val : ℤ) + 1))))).mul_const
              (QSeries.A2Bailey.invQPoch q
                ((N : ℤ) - 3 * l (σ i) + ((σ i).val : ℤ) - (i.val : ℤ)))).congr
              fun M ↦ by congr 3; omega
        refine hp.trans (le_of_eq (congrArg nhds ?_))
        simp only [gkRank3InfMat_apply, Fin.prod_univ_three]
        ring
      have hsmul := (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)).const_mul
        ((TauCeti.qPochhammerInf q q) ^ 3)
      have heq_lim :
          (TauCeti.qPochhammerInf q q) ^ 3 *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (((TauCeti.qPochhammerInf q q)⁻¹) ^ 3 *
                ∏ i : Fin 3, gkRank3InfMat q ρ N l (σ i) i)) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 3, gkRank3InfMat q ρ N l (σ i) i := by
        have hcancel :
            (TauCeti.qPochhammerInf q q) ^ 3 * ((TauCeti.qPochhammerInf q q)⁻¹) ^ 3 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hne_inf, one_pow]
        linear_combination
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 3, gkRank3InfMat q ρ N l (σ i) i) * hcancel
      rw [heq_lim] at hsmul
      exact hsmul.congr fun _ ↦ rfl
    exact (hdet_M.const_mul (q ^ QSeries.A2Rational.prefExp d ρ l)).congr fun M ↦ by ring
  rw [gkBounded_rank3_eq_det hq0 hq c₀ c₁ c₂ N]
  simp_rw [QSeries.A2Rational.sAux_def, QSeries.A2Rational.sDetSum_def, Finset.mul_sum]
  exact tendsto_finset_sum' _ fun l₀ _ ↦ tendsto_finset_sum' _ fun l₁ _ ↦ hterm l₀ l₁

end RankThree

/-! ### Non-Vacuity Witnesses -/

section Examples

/-- At maximum part bound `N = 0`, `gkBounded c 0 q = 1` for every profile `c` and complex `q`. -/
theorem gkBounded_zero_maxPart {r : ℕ} [NeZero r] (c : Fin r → ℕ) (q : ℂ) :
    gkBounded c 0 q = 1 := by
  rw [gkBounded_def, tsum_eq_single 0]
  · simp [gkBoundedCount_zero_maxPart]
  · intro n hn; simp [gkBoundedCount_zero_maxPart, hn]

/-- Concrete non-vacuity witness for the analytic `L → ∞` cylindric determinant formula and
`tendsto_sAux_eq_gkBounded` at `N = 0`, profile `c = (1, 1, 1)`, and `q = 1 / 2 ∈ ℂ`:
both the infinite determinant sum and the `M → ∞` limit of `(q; q)_∞^3 * sAux` equal `1`. -/
theorem gkBounded_ones_zero_half :
    ∑ k ∈ zeroSumBox 3 (0 : ℤ),
      (gkInfMat (![1, 1, 1] : Fin 3 → ℕ) 0 (1 / 2 : ℂ) k).det = 1 ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ)) ^ 3 *
          QSeries.A2Rational.sAux (1 / 2 : ℂ) 1 1 1 M 0)
      Filter.atTop (nhds (1 : ℂ)) := by
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hgk0 : gkBounded (![1, 1, 1] : Fin 3 → ℕ) 0 (1 / 2 : ℂ) = 1 :=
    gkBounded_zero_maxPart (![1, 1, 1] : Fin 3 → ℕ) (1 / 2 : ℂ)
  refine ⟨?_, ?_⟩
  · have hdet := gkBounded_eq_sum_det hq0 hq (![1, 1, 1] : Fin 3 → ℕ) 0
    simp only [Nat.cast_zero] at hdet
    rw [← hdet, hgk0]
  · have htend := tendsto_sAux_eq_gkBounded hq0 hq 1 1 1 0
    rwa [hgk0] at htend

end Examples

end PaperLib.CylindricPartition
