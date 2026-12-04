module

public import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.MordellWeilBounds
public import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.SilvermanSiegel
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Rank

import PaperLib.AlgebraicGeometry.EllipticCurve.CanonicalHeightCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Point-Denominator Bounds and Rank-One Coordinate Inclusions

Combining the Mordell–Weil quadratic height bounds (`MordellWeilBounds`) with Siegel's
quantitative height bound (`SilvermanSiegel`), this module establishes the asymptotic
point-denominator bounds on rational elliptic curves `E : WeierstrassCurve ℤ`:

1. **Two-sided exponential denominator comparison**: for any Mordell–Weil free basis
   `P : Fin R → E(ℚ)` (`R ≥ 1`), there exist `0 < c < C₀` and `N₂ ≥ 1` such that
   `exp (c ‖n‖²) < pointDenom E (n · P + S) < exp (C₀ ‖n‖²)` for all `‖n‖² > N₂` and `S ∈ T`.
2. **General-rank asymptotic counting bounds**: in every rank `R ≥ 0`,
   `denomCount E Z ≤ K (Real.log Z) ^ (R / 2)` for all `Z ≥ 3`, and when `R ≥ 1` a matching lower
   bound `c_R (Real.log Z) ^ (R / 2) ≤ denomCount E Z` holds for all `Z ≥ 3`.
3. **Rank-one quadratic coordinate inclusions and global minimality witness**: when
   `E(ℚ) ≃+ T × ℤ` (or `E(ℚ) ≃+ ℤ`), every point with `pointDenom E P ≤ Z` (`Z ≥ 3`) has free
   coordinate `|n| ≤ A √(Real.log Z)`, alongside global minimality of
   `TauCeti.WorkedExamples.curveX3SubXAddOne` (`y² = x³ - x + 1`).

## Main declarations

- `PaperLib.WeierstrassCurve.exists_exp_lt_pointDenom_lt_exp_of_basis`,
  `PaperLib.WeierstrassCurve.exists_mordellWeil_basis_exp_lt_pointDenom_lt_exp`: two-sided
  exponential bounds on `pointDenom E (n · P + S)`.
- `PaperLib.WeierstrassCurve.exists_denomCount_le_mul_log_pow`,
  `PaperLib.WeierstrassCurve.exists_denomCount_ge_mul_log_pow_of_rank_pos`: general-rank upper and
  lower bounds `c_R (Real.log Z) ^ (R / 2) ≤ denomCount E Z ≤ K (Real.log Z) ^ (R / 2)`.
- `PaperLib.WeierstrassCurve.exists_rankOneWithTorsion_pointDenom_le_subset`,
  `PaperLib.WeierstrassCurve.exists_rankOne_pointDenom_le_subset_zsmul`: rank-one quadratic
  coordinate inclusions.
- `PaperLib.WeierstrassCurve.isGlobalMinimal_curveX3SubXAddOne`: global minimality of
  `y² = x³ - x + 1`.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Two-Sided Exponential Denominator Comparison -/

section TwoSidedExponential

/-- **Two-sided exponential point-denominator bounds on a given Mordell–Weil free basis**: there
exist `0 < c < C₀` and `N₂ ≥ 1` such that
`Real.exp (c * ∑ i, (n i)²) < pointDenom E ((∑ i, n i • P i) + S.1) < Real.exp (C₀ * ∑ i, (n i)²)`
whenever `N₂ < ∑ i, (n i)²` and `S` is torsion. -/
theorem exists_exp_lt_pointDenom_lt_exp_of_basis (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic]
    {P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point}
    (hP : IsMordellWeilFreeBasis E P) :
    ∃ (c C₀ N₂ : ℝ), 0 < c ∧ c < C₀ ∧ 1 ≤ N₂ ∧
      ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
        (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
        N₂ < (∑ i, (n i : ℝ) ^ 2) →
        Real.exp (c * ∑ i, (n i : ℝ) ^ 2) <
            (pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) ∧
          (pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) <
            Real.exp (C₀ * ∑ i, (n i : ℝ) ^ 2) := by
  obtain ⟨c_h, C_h, hc_h_pos, -, hQuad⟩ :=
    exists_canonicalHeight_quadratic_bounds_of_basis E hP
  obtain ⟨C₀, hC₀_pos, hUpper⟩ := exists_pointDenom_lt_exp_of_basis E hP
  obtain ⟨C', _, hSiegel⟩ := canonicalHeight_le_three_mul_log_pointDenom E
  let c : ℝ := min (c_h / 6) (C₀ / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_lt : c < C₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc_le : c ≤ c_h / 6 := min_le_left _ _
  let N₂ : ℝ := max 1 (2 * C' / c_h + 1)
  have hN₂_ge : 1 ≤ N₂ := le_max_left _ _
  refine ⟨c, C₀, N₂, hc_pos, hc_lt, hN₂_ge, fun n S hn ↦ ?_⟩
  have hn1 : 1 ≤ ∑ i, (n i : ℝ) ^ 2 := (le_trans hN₂_ge hn.le)
  have hgt : 2 * C' / c_h + 1 < ∑ i, (n i : ℝ) ^ 2 :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hsum_pos : 0 < ∑ i, (n i : ℝ) ^ 2 := lt_of_lt_of_le one_pos hn1
  have hc_mul : c * ∑ i, (n i : ℝ) ^ 2 ≤ (c_h / 6) * ∑ i, (n i : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hc_le hsum_pos.le
  have hC'_lt : C' / 3 < (c_h / 6) * ∑ i, (n i : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hgt hc_h_pos
    rw [mul_add, mul_div_cancel₀ _ hc_h_pos.ne'] at hmul
    linarith
  let Q := (∑ i, n i • P i) + S.1
  have hQ_pos : (0 : ℝ) < (pointDenom E Q : ℝ) := Nat.cast_pos.mpr (pointDenom_pos E Q)
  have hlog_gt : c * ∑ i, (n i : ℝ) ^ 2 < Real.log (pointDenom E Q : ℝ) := by
    have h1 := (hQuad n S).1
    have h2 := hSiegel Q
    linarith
  refine ⟨?_, hUpper n S hn1⟩
  rw [← Real.exp_log hQ_pos]
  exact Real.exp_lt_exp.mpr hlog_gt

/-- **Existence of a Mordell–Weil free basis with two-sided exponential denominator bounds**. -/
theorem exists_mordellWeil_basis_exp_lt_pointDenom_lt_exp (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ (P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
        (E.baseChange ℚ).toAffine.Point) (c C₀ N₂ : ℝ),
      IsMordellWeilFreeBasis E P ∧ 0 < c ∧ c < C₀ ∧ 1 ≤ N₂ ∧
      ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
        (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
        N₂ < (∑ i, (n i : ℝ) ^ 2) →
        Real.exp (c * ∑ i, (n i : ℝ) ^ 2) <
            (pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) ∧
          (pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) <
            Real.exp (C₀ * ∑ i, (n i : ℝ) ^ 2) := by
  obtain ⟨P, hP⟩ := exists_isMordellWeilFreeBasis E
  obtain ⟨c, C₀, N₂, hc, hlt, hN₂, hbounds⟩ := exists_exp_lt_pointDenom_lt_exp_of_basis E hP
  exact ⟨P, c, C₀, N₂, hP, hc, hlt, hN₂, hbounds⟩

end TwoSidedExponential

/-! ### 2. General-Rank Asymptotic Counting Bounds -/

section GeneralRankCounting

private lemma one_lt_log_of_three_le {Z : ℝ} (hZ : 3 ≤ Z) : 1 < Real.log Z := by
  have hexp : Real.exp 1 < Z := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hZ
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

private lemma sqrt_pow_eq_rpow_div_two {x : ℝ} (hx : 0 ≤ x) (R : ℕ) :
    Real.sqrt x ^ R = x ^ ((R : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- **General-rank asymptotic upper bound on `denomCount E Z`**: in any rank
`R = Module.finrank ℤ E(ℚ) ≥ 0`, there exists `K > 0` such that
`denomCount E Z ≤ K * (Real.log Z) ^ (R / 2)` for all `Z ≥ 3`. -/
theorem exists_denomCount_le_mul_log_pow (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ K : ℝ, 0 < K ∧ ∀ Z : ℝ, 3 ≤ Z →
      (denomCount E Z : ℝ) ≤
        K * (Real.log Z) ^
          ((Module.finrank ℤ (E.baseChange ℚ).toAffine.Point : ℝ) / 2) := by
  obtain ⟨δ, hδ_pos, hgap⟩ := exists_pos_canonicalHeight_gap E
  obtain ⟨C', hC'_nonneg, hcard⟩ := exists_ncard_pointDenom_le_bound E hδ_pos hgap
  let G := (E.baseChange ℚ).toAffine.Point
  let R : ℕ := Module.finrank ℤ G
  let M : ℝ := 1 + 2 * Real.sqrt ((3 + C') / δ)
  have hM_pos : 0 < M := by positivity
  have htor_fin : Finite (AddCommGroup.torsion G) :=
    ((Northcott.finite_le
      (h := Affine.Point.canonicalHeight (W := (E.baseChange ℚ).toAffine)) 0).subset
        fun x hx ↦ by
          simp [Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder hx]).to_subtype
  have htor_pos : 0 < Nat.card (AddCommGroup.torsion G) := Nat.card_pos
  let K : ℝ := (Nat.card (AddCommGroup.torsion G) : ℝ) * M ^ R
  have hK_pos : 0 < K := mul_pos (Nat.cast_pos.mpr htor_pos) (pow_pos hM_pos R)
  refine ⟨K, hK_pos, fun Z hZ ↦ ?_⟩
  have hlog1 : 1 < Real.log Z := one_lt_log_of_three_le hZ
  have hlog_pos : 0 < Real.log Z := lt_trans one_pos hlog1
  have hsqrt_ge : 1 ≤ Real.sqrt (Real.log Z) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog1.le
  have hnum_le : 3 * Real.log Z + C' ≤ (3 + C') * Real.log Z := by
    have hC'_le : C' ≤ C' * Real.log Z := by
      simpa using mul_le_mul_of_nonneg_left hlog1.le hC'_nonneg
    linarith
  have hdiv_le : (3 * Real.log Z + C') / δ ≤ ((3 + C') / δ) * Real.log Z := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum_le hδ_pos.le
  have hsqrt_le : Real.sqrt ((3 * Real.log Z + C') / δ) ≤
      Real.sqrt ((3 + C') / δ) * Real.sqrt (Real.log Z) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hdiv_le
  have hbase_le : 1 + 2 * Real.sqrt ((3 * Real.log Z + C') / δ) ≤
      M * Real.sqrt (Real.log Z) := by
    calc 1 + 2 * Real.sqrt ((3 * Real.log Z + C') / δ)
        ≤ Real.sqrt (Real.log Z) + 2 * (Real.sqrt ((3 + C') / δ) * Real.sqrt (Real.log Z)) := by
          linarith
      _ = M * Real.sqrt (Real.log Z) := by
          dsimp only [M]
          ring
  have hpow_le : (1 + 2 * Real.sqrt ((3 * Real.log Z + C') / δ)) ^ R ≤
      M ^ R * (Real.log Z) ^ ((R : ℝ) / 2) := by
    have hpow := pow_le_pow_left₀ (by positivity) hbase_le R
    rwa [mul_pow, sqrt_pow_eq_rpow_div_two hlog_pos.le R] at hpow
  have hZ1 : 1 ≤ Z := by linarith
  have hcardZ := hcard Z hZ1
  rw [denomCount_def]
  calc ({P : G | (pointDenom E P : ℝ) ≤ Z}.ncard : ℝ)
      ≤ (Nat.card (AddCommGroup.torsion G) : ℝ) *
          (1 + 2 * Real.sqrt ((3 * Real.log Z + C') / δ)) ^ R := hcardZ
    _ ≤ (Nat.card (AddCommGroup.torsion G) : ℝ) *
          (M ^ R * (Real.log Z) ^ ((R : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    _ = K * (Real.log Z) ^ ((R : ℝ) / 2) := by
        dsimp only [K]
        ring

/-- **General-rank asymptotic lower bound on `denomCount E Z` when `1 ≤ rank E(ℚ)`**: there exists
`c_R > 0` such that `c_R * (Real.log Z) ^ (R / 2) ≤ denomCount E Z` for all `Z ≥ 3`. -/
theorem exists_denomCount_ge_mul_log_pow_of_rank_pos (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic]
    (hR : 1 ≤ Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) :
    ∃ c_R : ℝ, 0 < c_R ∧ ∀ Z : ℝ, 3 ≤ Z →
      c_R * (Real.log Z) ^
        ((Module.finrank ℤ (E.baseChange ℚ).toAffine.Point : ℝ) / 2) ≤
        (denomCount E Z : ℝ) := by
  classical
  let R : ℕ := Module.finrank ℤ (E.baseChange ℚ).toAffine.Point
  obtain ⟨P, C₀, hP, hC₀_pos, hbound⟩ := exists_mordellWeil_basis_pointDenom_lt_exp E
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  let a : ℝ := (Real.sqrt (C₀ * R))⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hC₀_pos hR_pos))
  let c_R : ℝ := a ^ R
  have hcR_pos : 0 < c_R := pow_pos ha_pos R
  refine ⟨c_R, hcR_pos, fun Z hZ ↦ ?_⟩
  have hZ_pos : 0 < Z := by linarith
  have hlog_pos : 0 < Real.log Z := lt_trans one_pos (one_lt_log_of_three_le hZ)
  let M : ℝ := a * Real.sqrt (Real.log Z)
  have hM_pos : 0 < M := mul_pos ha_pos (Real.sqrt_pos.mpr hlog_pos)
  let k : ℕ := ⌊M⌋₊
  let box : Finset (Fin R → ℤ) :=
    Fintype.piFinset (fun _ : Fin R ↦ Finset.Icc (-(k : ℤ)) (k : ℤ))
  let φ : (Fin R → ℤ) → (E.baseChange ℚ).toAffine.Point := fun n ↦ ∑ i, n i • P i
  have hφ_inj : Function.Injective φ := hP.injective_sum_zsmul
  have hbox_mem : ∀ n ∈ box, (pointDenom E (φ n) : ℝ) ≤ Z := by
    intro n hn
    rw [Fintype.mem_piFinset] at hn
    by_cases hn0 : n = 0
    · subst hn0
      simp only [φ, Pi.zero_apply, zero_zsmul, Finset.sum_const_zero, pointDenom_zero,
        Nat.cast_one]
      linarith
    · have hsum_ge : (1 : ℝ) ≤ ∑ i, (n i : ℝ) ^ 2 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn0
        dsimp only [Pi.zero_apply] at hi₀
        have hint : (1 : ℤ) ≤ ∑ i : Fin R, n i ^ 2 := by
          have hi_sq : (1 : ℤ) ≤ n i₀ ^ 2 := by
            rcases lt_or_gt_of_ne hi₀ with hlt | hgt <;> nlinarith
          exact hi_sq.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j))
            (Finset.mem_univ i₀))
        exact_mod_cast hint
      have hcoord_sq : ∀ i : Fin R, (n i : ℝ) ^ 2 ≤ M ^ 2 := fun i ↦ by
        have hi := Finset.mem_Icc.mp (hn i)
        have habs : |(n i : ℝ)| ≤ M :=
          (abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩).trans
            (Nat.floor_le hM_pos.le)
        rw [← sq_abs (n i : ℝ)]
        exact sq_le_sq' (by linarith [abs_nonneg (n i : ℝ)]) habs
      have hM_sq : M ^ 2 = Real.log Z / (C₀ * R) := by
        simp only [M, a, mul_pow, inv_pow, Real.sq_sqrt (mul_pos hC₀_pos hR_pos).le,
          Real.sq_sqrt hlog_pos.le]
        ring
      have hsum_le : C₀ * (∑ i, (n i : ℝ) ^ 2) ≤ Real.log Z := by
        have hsum_box : (∑ i : Fin R, (n i : ℝ) ^ 2) ≤ R * M ^ 2 := by
          calc (∑ i : Fin R, (n i : ℝ) ^ 2)
              ≤ ∑ _i : Fin R, M ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord_sq i
            _ = R * M ^ 2 := by simp [R]
        rw [hM_sq] at hsum_box
        have hmul := mul_le_mul_of_nonneg_left hsum_box hC₀_pos.le
        have hcancel : C₀ * (R * (Real.log Z / (C₀ * R))) = Real.log Z := by
          have hC₀_ne : C₀ ≠ 0 := hC₀_pos.ne'
          have hR_ne : (R : ℝ) ≠ 0 := hR_pos.ne'
          field_simp
        rwa [hcancel] at hmul
      have hlt_exp := hbound n 0 hsum_ge
      simp only [ZeroMemClass.coe_zero, add_zero] at hlt_exp
      exact (lt_of_lt_of_le hlt_exp
        ((Real.exp_le_exp.mpr hsum_le).trans_eq (Real.exp_log hZ_pos))).le
  have hsub : ↑(box.image φ) ⊆
      {Q : (E.baseChange ℚ).toAffine.Point | (pointDenom E Q : ℝ) ≤ Z} := by
    rintro Q hQ
    rw [Finset.coe_image, Set.mem_image] at hQ
    obtain ⟨n, hn, rfl⟩ := hQ
    exact hbox_mem n hn
  have hcard_le : (box.image φ).card ≤ denomCount E Z := by
    rw [denomCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (finite_pointDenom_le E Z)
  have himg_card : (box.image φ).card = (2 * k + 1) ^ R := by
    rw [Finset.card_image_of_injective box hφ_inj]
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hIcc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hIcc]
  have hM_le : M ≤ 2 * (k : ℝ) + 1 := by
    have hlt : M < (k : ℝ) + 1 := Nat.lt_floor_add_one M
    linarith
  have hpow_le : M ^ R ≤ ((box.image φ).card : ℝ) := by
    rw [himg_card]
    push_cast
    exact pow_le_pow_left₀ hM_pos.le hM_le R
  have hMR_eq : M ^ R = c_R * (Real.log Z) ^ ((R : ℝ) / 2) := by
    simp only [M, mul_pow, c_R, sqrt_pow_eq_rpow_div_two hlog_pos.le R]
  rw [← hMR_eq]
  exact hpow_le.trans (by exact_mod_cast hcard_le)

end GeneralRankCounting

/-! ### 3. Rank-One Quadratic Coordinate Inclusions -/

section RankOneCoordinateInclusion

/-- **Rank-one quadratic inclusion with arbitrary torsion**: if `E(ℚ) ≃+ T × ℤ`, then there
exists `A > 0` such that every rational point `P` with `pointDenom E P ≤ Z` (`Z ≥ 3`) has
free integer coordinate `|n| ≤ A * Real.sqrt (Real.log Z)`. -/
theorem exists_rankOneWithTorsion_pointDenom_le_subset (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic]
    (e : (E.baseChange ℚ).toAffine.Point ≃+
      AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point × ℤ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Z : ℝ, 3 ≤ Z →
      ∀ P : (E.baseChange ℚ).toAffine.Point, (pointDenom E P : ℝ) ≤ Z →
        ∃ (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) (n : ℤ),
          |(n : ℝ)| ≤ A * Real.sqrt (Real.log Z) ∧ P = e.symm (S, n) := by
  let G := (E.baseChange ℚ).toAffine.Point
  let Q : G := e.symm (0, 1)
  have hQ_inf : ¬ IsOfFinAddOrder Q := by
    intro hfin
    obtain ⟨m, hm, hmQ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have h0 := congrArg (fun x ↦ (e x).2) hmQ
    simp only [Q, map_nsmul, AddEquiv.apply_symm_apply, Prod.smul_snd, nsmul_eq_mul, mul_one,
      map_zero, Prod.snd_zero, Nat.cast_eq_zero] at h0
    omega
  have hQ_pos : 0 < Q.canonicalHeight := by
    have hne : Q.canonicalHeight ≠ 0 :=
      fun h ↦ hQ_inf ((Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder (P := Q)).mp h)
    exact lt_of_le_of_ne Q.canonicalHeight_nonneg hne.symm
  obtain ⟨C', hC'_nonneg, hSiegel⟩ := canonicalHeight_le_three_mul_log_pointDenom E
  let A : ℝ := Real.sqrt ((3 + C') / Q.canonicalHeight)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  refine ⟨A, hA_pos, fun Z hZ P hPZ ↦ ?_⟩
  let S : AddCommGroup.torsion G := (e P).1
  let n : ℤ := (e P).2
  refine ⟨S, n, ?_, ?_⟩
  · have hlog1 : 1 < Real.log Z := one_lt_log_of_three_le hZ
    have hlog_pos : 0 < Real.log Z := lt_trans one_pos hlog1
    have hP_pos : (0 : ℝ) < (pointDenom E P : ℝ) := Nat.cast_pos.mpr (pointDenom_pos E P)
    have hlog_le : Real.log (pointDenom E P : ℝ) ≤ Real.log Z := Real.log_le_log hP_pos hPZ
    have hP_eq : P = n • Q + e.symm (S, 0) := by
      apply e.injective
      ext
      · simp [S, Q]
      · simp [n, Q]
    have htor_symm : IsOfFinAddOrder (e.symm (S, 0)) := by
      obtain ⟨m, hm, hmS⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp S.2
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, e.injective ?_⟩
      rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
      ext
      · simpa using hmS
      · simp
    have hcanon_eq : P.canonicalHeight = (n : ℝ) ^ 2 * Q.canonicalHeight := by
      rw [hP_eq, AddCommGroup.quadratic_add_of_isOfFinAddOrder
        Affine.Point.canonicalHeight_parallelogram_law Affine.Point.canonicalHeight_nsmul
        (n • Q) htor_symm, Affine.Point.canonicalHeight_zsmul]
    have hnsq_le : (n : ℝ) ^ 2 ≤ A ^ 2 * Real.log Z := by
      have h1 : (n : ℝ) ^ 2 * Q.canonicalHeight ≤ (3 + C') * Real.log Z := by
        have hS := hSiegel P
        have hC'_le : C' ≤ C' * Real.log Z := by
          simpa using mul_le_mul_of_nonneg_left hlog1.le hC'_nonneg
        linarith
      have hA_sq : A ^ 2 = (3 + C') / Q.canonicalHeight := Real.sq_sqrt (by positivity)
      rw [hA_sq, div_mul_eq_mul_div, le_div_iff₀ hQ_pos]
      linarith
    have hsq_eq : (A * Real.sqrt (Real.log Z)) ^ 2 = A ^ 2 * Real.log Z := by
      rw [mul_pow, Real.sq_sqrt hlog_pos.le]
    rw [← hsq_eq] at hnsq_le
    exact abs_le.mpr (abs_le_of_sq_le_sq' hnsq_le (by positivity))
  · apply e.injective
    ext <;> simp [S, n]

/-- **Rank-one torsion-free quadratic inclusion**: if `e : E(ℚ) ≃+ ℤ` and `Q = e.symm 1`, then
there exists `A > 0` such that every rational point `P` with `pointDenom E P ≤ Z` (`Z ≥ 3`) has
the form `P = n • Q` with `|n| ≤ A * Real.sqrt (Real.log Z)`. -/
theorem exists_rankOne_pointDenom_le_subset_zsmul (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] (e : (E.baseChange ℚ).toAffine.Point ≃+ ℤ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Z : ℝ, 3 ≤ Z →
      ∀ P : (E.baseChange ℚ).toAffine.Point, (pointDenom E P : ℝ) ≤ Z →
        ∃ n : ℤ, |(n : ℝ)| ≤ A * Real.sqrt (Real.log Z) ∧ P = n • e.symm 1 := by
  let G := (E.baseChange ℚ).toAffine.Point
  let Q : G := e.symm 1
  have hQ_inf : ¬ IsOfFinAddOrder Q := by
    intro hfin
    obtain ⟨m, hm, hmQ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have h0 := congrArg e hmQ
    simp only [Q, map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one, map_zero,
      Nat.cast_eq_zero] at h0
    omega
  have hQ_pos : 0 < Q.canonicalHeight := by
    have hne : Q.canonicalHeight ≠ 0 :=
      fun h ↦ hQ_inf ((Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder (P := Q)).mp h)
    exact lt_of_le_of_ne Q.canonicalHeight_nonneg hne.symm
  obtain ⟨C', hC'_nonneg, hSiegel⟩ := canonicalHeight_le_three_mul_log_pointDenom E
  let A : ℝ := Real.sqrt ((3 + C') / Q.canonicalHeight)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  refine ⟨A, hA_pos, fun Z hZ P hPZ ↦ ?_⟩
  let n : ℤ := e P
  have hP_eq : P = n • Q := by
    apply e.injective
    simp [n, Q]
  refine ⟨n, ?_, hP_eq⟩
  have hlog1 : 1 < Real.log Z := one_lt_log_of_three_le hZ
  have hlog_pos : 0 < Real.log Z := lt_trans one_pos hlog1
  have hP_pos : (0 : ℝ) < (pointDenom E P : ℝ) := Nat.cast_pos.mpr (pointDenom_pos E P)
  have hlog_le : Real.log (pointDenom E P : ℝ) ≤ Real.log Z := Real.log_le_log hP_pos hPZ
  have hcanon_eq : P.canonicalHeight = (n : ℝ) ^ 2 * Q.canonicalHeight := by
    rw [hP_eq, Affine.Point.canonicalHeight_zsmul]
  have hnsq_le : (n : ℝ) ^ 2 ≤ A ^ 2 * Real.log Z := by
    have h1 : (n : ℝ) ^ 2 * Q.canonicalHeight ≤ (3 + C') * Real.log Z := by
      have hS := hSiegel P
      have hC'_le : C' ≤ C' * Real.log Z := by
        simpa using mul_le_mul_of_nonneg_left hlog1.le hC'_nonneg
      linarith
    have hA_sq : A ^ 2 = (3 + C') / Q.canonicalHeight := Real.sq_sqrt (by positivity)
    rw [hA_sq, div_mul_eq_mul_div, le_div_iff₀ hQ_pos]
    linarith
  have hsq_eq : (A * Real.sqrt (Real.log Z)) ^ 2 = A ^ 2 * Real.log Z := by
    rw [mul_pow, Real.sq_sqrt hlog_pos.le]
  rw [← hsq_eq] at hnsq_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hnsq_le (by positivity))

end RankOneCoordinateInclusion

/-! ### 4. Concrete Rank-One Minimal Curve Witness (`y² = x³ - x + 1`) -/

section WorkedExample

/-- **Global minimality of `y² = x³ - x + 1`**: since `Δ(y² = x³ - x + 1) = -368` has
`(-368).natAbs = 368 < 4096`, the model is globally minimal over `ℤ`. -/
theorem isGlobalMinimal_curveX3SubXAddOne :
    IsGlobalMinimal ℤ (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ) := by
  refine isGlobalMinimal_baseChange_of_natAbs_Δ_lt _ ?_
  rw [TauCeti.WorkedExamples.Δ_curveX3SubXAddOne]
  decide

end WorkedExample

end PaperLib.WeierstrassCurve

end
