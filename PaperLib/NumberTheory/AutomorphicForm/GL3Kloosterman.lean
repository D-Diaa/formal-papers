module

public import PaperLib.NumberTheory.AutomorphicForm.ZetaLineBound
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.Automorphic.HyperPrimePow
import PaperLib.NumberTheory.Kloosterman.StationaryPhase
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound

/-!
# $\mathrm{GL}_3$ Kloosterman Sums, Structural Reductions, and Reciprocal Zeta Bounds

Reusable automorphic analytic infrastructure for $\mathrm{GL}_3$ Kuznetsov trace formulas and
Kloosterman sums,
re-exporting the reciprocal Riemann zeta line-bound module
`PaperLib.NumberTheory.AutomorphicForm.ZetaLineBound`:
* **Additive character and short-Weyl $\mathrm{GL}_3$ Kloosterman sum**:
  `AutomorphicForm.eExp`, `AutomorphicForm.kloostermanTilde`, trivial bound, exact structural
  reduction to $\mathrm{GL}_2$ Kloosterman sums
  (`AutomorphicForm.kloostermanTilde_eq_zero_of_not_dvd` and
  `AutomorphicForm.kloostermanTilde_eq_mul_sum_kloostermanSum`), unconditional Ramanujan
  evaluations and Larsen bounds at $D_1 = 1$ and $D_1 = D_2$, Weil square-root saving on prime
  quotients (`AutomorphicForm.norm_kloostermanTilde_prime_quot_le`), canonical Larsen bound
  factor and pointwise predicate (`AutomorphicForm.larsenGcdFactor`,
  `AutomorphicForm.SatisfiesLarsenKloostermanBoundAt`), and Larsen's published $\mathrm{GL}_3$
  Kloosterman bound (`AutomorphicForm.larsen_gl3_kloosterman_bound`,
  `AutomorphicForm.satisfiesLarsenKloostermanBoundAt_of_larsen`);
* **Long-Weyl congruence $\mathrm{GL}_3$ Kloosterman sum**: explicit Bézout witnesses
  `AutomorphicForm.bezoutY`, `AutomorphicForm.bezoutZ`, `AutomorphicForm.kloostermanLong`,
  Bézout-choice independence (`AutomorphicForm.bezout_kloostermanLong_wellDefined`), base-case
  evaluation, trivial bound, and base-case/sharpness verification of the Blomer--Buttcane--Maga
  pointwise inequality.

## Main definitions

- Re-exported from `PaperLib.NumberTheory.AutomorphicForm.ZetaLineBound`:
  `AutomorphicForm.invNormSqZeta`
- `AutomorphicForm.eExp`, `AutomorphicForm.kloostermanTilde`, `AutomorphicForm.larsenGcdFactor`,
  `AutomorphicForm.SatisfiesLarsenKloostermanBoundAt`
- `AutomorphicForm.bezoutY`, `AutomorphicForm.bezoutZ`, `AutomorphicForm.kloostermanLong`

## Main results

- Re-exported from `PaperLib.NumberTheory.AutomorphicForm.ZetaLineBound`:
  `AutomorphicForm.invNormSqZeta_zero`, `AutomorphicForm.invNormSqZeta_nonneg`,
  `AutomorphicForm.invNormSqZeta_pos_of_ne_zero`, `AutomorphicForm.invNormSqZeta_neg`,
  `AutomorphicForm.exists_invNormSqZeta_le_rpow`
- `AutomorphicForm.norm_eExp`, `AutomorphicForm.eExp_add`, `AutomorphicForm.eExp_int_eq_one`,
  `AutomorphicForm.norm_kloostermanTilde_le`,
  `AutomorphicForm.kloostermanTilde_eq_zero_of_not_dvd`,
  `AutomorphicForm.kloostermanTilde_eq_mul_sum_kloostermanSum`,
  `AutomorphicForm.kloostermanTilde_one_left`, `AutomorphicForm.norm_kloostermanTilde_one_left_le`,
  `AutomorphicForm.kloostermanTilde_self`, `AutomorphicForm.norm_kloostermanTilde_self_le`,
  `AutomorphicForm.norm_kloostermanTilde_prime_quot_le`
- `AutomorphicForm.satisfiesLarsenKloostermanBoundAt_one_left`,
  `AutomorphicForm.satisfiesLarsenKloostermanBoundAt_self`,
  `AutomorphicForm.not_satisfiesLarsenKloostermanBoundAt_half`,
  `AutomorphicForm.not_larsen_gl3_kloosterman_bound_half`,
  `AutomorphicForm.larsen_gl3_kloosterman_bound`,
  `AutomorphicForm.satisfiesLarsenKloostermanBoundAt_of_larsen`
- `AutomorphicForm.bezoutY_mul_add_bezoutZ_mul_modEq`,
  `AutomorphicForm.bezout_kloostermanLong_wellDefined`, `AutomorphicForm.kloostermanLong_one_one`,
  `AutomorphicForm.norm_kloostermanLong_le`, `AutomorphicForm.bbm_pointwise_one_one`,
  `AutomorphicForm.not_bbm_pointwise_half_one_one`

## References

- D. Bump, S. Friedberg, and D. Goldfeld, *Poincaré series and Kloosterman sums for
  $\mathrm{SL}(3, \mathbb{Z})$*, Acta Arith. **50** (1988), no. 1, 31–89.
  DOI: `10.4064/aa-50-1-31-89`.
- V. Blomer, J. Buttcane, and P. Maga, *Applications of the Kuznetsov formula on $\mathrm{GL}(3)$
  II: the level aspect*, Math. Ann. **369** (2017), no. 1–2, 723–759.
  DOI: `10.1007/s00208-017-1558-7`.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge University Press, 2006.
-/

@[expose] public section

open Complex Finset

namespace AutomorphicForm

/-! ### 1. Additive Character, Short-Weyl $\mathrm{GL}_3$ Kloosterman Sum, and Larsen Bounds -/
section KloostermanTildeSection

/-- Additive character $e(x) = \exp(2\pi i x)$. -/
noncomputable def eExp (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Unfolding formula for `AutomorphicForm.eExp`. -/
lemma eExp_def (x : ℝ) : eExp x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := rfl

/-- Unit modulus $|e(x)| = 1$ for every real argument $x$. -/
@[simp, grind =]
theorem norm_eExp (x : ℝ) : ‖eExp x‖ = 1 := by rw [eExp_def, Complex.norm_exp]; simp

/-- Additivity $e(x + y) = e(x) e(y)$. -/
theorem eExp_add (x y : ℝ) : eExp (x + y) = eExp x * eExp y := by
  rw [eExp_def, eExp_def, eExp_def, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Periodicity $e(k) = 1$ at every integer $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem eExp_int_eq_one (k : ℤ) : eExp (k : ℝ) = 1 := by
  rw [eExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
    (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma eExp_div_eq_stdExpChar {c : ℕ} (n : ℤ) :
    eExp ((n : ℝ) / (c : ℝ)) = ZMod.stdExpChar c (n : ZMod c) := by
  rw [ZMod.stdExpChar_intCast, CircleMethod.stdExp_def, eExp_def]

/-- Short-Weyl $\mathrm{GL}_3$ Kloosterman sum $\widetilde{S}(n_1, n_2, m_1; D_1, D_2)$ for
$D_1 \mid D_2$ (zero outside $0 < D_1, 0 < D_2, D_1 \mid D_2$). -/
noncomputable def kloostermanTilde (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) : ℂ :=
  if D₁ = 0 ∨ D₂ = 0 ∨ ¬ D₁ ∣ D₂ then 0
  else ∑ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁),
    ∑ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦ Nat.Coprime C₂ (D₂ / D₁)),
      eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ) +
        (n₁ : ℝ) * (C₁ : ℝ) / D₁)

/-- Unfolding formula for `AutomorphicForm.kloostermanTilde`. -/
lemma kloostermanTilde_def (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) : kloostermanTilde n₁ n₂ m₁ D₁ D₂ =
    if D₁ = 0 ∨ D₂ = 0 ∨ ¬ D₁ ∣ D₂ then 0
    else ∑ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁),
      ∑ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦ Nat.Coprime C₂ (D₂ / D₁)),
        eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
          (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ) +
          (n₁ : ℝ) * (C₁ : ℝ) / D₁) := rfl

/-- Trivial bound $|\widetilde{S}(n_1, n_2, m_1; D_1, D_2)| \le D_1 D_2$. -/
theorem norm_kloostermanTilde_le (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) :
    ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖ ≤ (D₁ : ℝ) * (D₂ : ℝ) := by
  rw [kloostermanTilde_def]; split_ifs
  · simp only [norm_zero]; positivity
  · refine (norm_sum_le _ _).trans ?_
    have hcard1 : (((Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁)).card : ℝ) ≤ (D₁ : ℝ) :=
      by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range D₁)
    calc _ ≤ ∑ _C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁), (D₂ : ℝ) :=
          Finset.sum_le_sum fun C₁ _ ↦ (norm_sum_le _ _).trans (by
            simp only [norm_eExp, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range D₂))
      _ = (((Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁)).card : ℝ) * (D₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D₁ : ℝ) * (D₂ : ℝ) := mul_le_mul_of_nonneg_right hcard1 (Nat.cast_nonneg D₂)

private lemma sum_range_eExp_mul_div_coprime {D₁ w : ℕ} [NeZero D₁]
    (hw : Nat.Coprime w D₁) (a : ℤ) :
    (∑ k ∈ Finset.range D₁, eExp (((a * (w : ℤ) * (k : ℤ) : ℤ) : ℝ) / (D₁ : ℝ))) =
      if (D₁ : ℤ) ∣ a then (D₁ : ℂ) else 0 := by
  have hsum_zmod : (∑ k ∈ Finset.range D₁,
      eExp (((a * (w : ℤ) * (k : ℤ) : ℤ) : ℝ) / (D₁ : ℝ))) =
      ∑ x : ZMod D₁, ZMod.stdExpChar D₁ (((a * (w : ℤ) : ℤ) : ZMod D₁) * x) := by
    refine Finset.sum_nbij (fun k : ℕ ↦ (k : ZMod D₁)) (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun x _ ↦ ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr x.val_lt),
        ZMod.natCast_zmod_val x⟩)
      (fun k _ ↦ by rw [eExp_div_eq_stdExpChar]; push_cast; rfl)
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] using
      congrArg ZMod.val h
  rw [hsum_zmod, ZMod.sum_stdExpChar_intCast_mul D₁ (a * (w : ℤ))]
  have hcopZ : IsCoprime (D₁ : ℤ) (w : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hw.symm)
  have hdvd_iff : (D₁ : ℤ) ∣ a * (w : ℤ) ↔ (D₁ : ℤ) ∣ a :=
    ⟨fun h ↦ hcopZ.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h _⟩
  simp only [hdvd_iff]

private lemma inner_sum_C₂_eq {D₁ D₂ C₁ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hdvd : D₁ ∣ D₂)
    (hC₁ : Nat.Coprime C₁ D₁) (n₂ m₁ : ℤ) :
    (∑ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦ Nat.Coprime C₂ (D₂ / D₁)),
      eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ))) =
    if (D₁ : ℤ) ∣ n₂ * (D₂ / D₁ : ℕ) then
      (D₁ : ℂ) * Int.kloostermanSum
        (n₂ * (D₂ / D₁ : ℕ) / (D₁ : ℤ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) : ℤ)) m₁ (D₂ / D₁)
    else 0 := by
  set q : ℕ := D₂ / D₁
  have hqD : D₁ * q = D₂ := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ hD₂.ne' (by rw [← hqD, h0, mul_zero])
  have : NeZero D₁ := ⟨hD₁.ne'⟩; have : NeZero q := ⟨hq_pos.ne'⟩
  set w : ℕ := ZMod.val ((C₁ : ZMod D₁)⁻¹)
  have hw_cop : Nat.Coprime w D₁ := by
    have hu : (((ZMod.unitOfCoprime C₁ hC₁)⁻¹ : (ZMod D₁)ˣ) : ZMod D₁) = (C₁ : ZMod D₁)⁻¹ := by
      have hmul : (C₁ : ZMod D₁) * (((ZMod.unitOfCoprime C₁ hC₁)⁻¹ : (ZMod D₁)ˣ) : ZMod D₁) = 1 :=
        by rw [← ZMod.coe_unitOfCoprime C₁ hC₁, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact (ZMod.inv_eq_of_mul_eq_one D₁ _ _ hmul).symm
    simpa [w, hu] using ZMod.val_coe_unit_coprime (ZMod.unitOfCoprime C₁ hC₁)⁻¹
  let rq : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  have hbij : (∑ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦ Nat.Coprime C₂ q),
      eExp ((n₂ : ℝ) * ((w : ℝ) * (C₂ : ℝ)) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod q)⁻¹) : ℝ) / (q : ℝ))) =
    ∑ r ∈ rq, ∑ k ∈ Finset.range D₁,
      eExp ((n₂ : ℝ) * ((w : ℝ) * ((r + q * k : ℕ) : ℝ)) / D₁ +
        (m₁ : ℝ) * (ZMod.val (((r + q * k : ℕ) : ZMod q)⁻¹) : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 + q * p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro p hp
      obtain ⟨hr, hk⟩ := Finset.mem_product.mp hp
      obtain ⟨hr_lt, hr_cop⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr_lt hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩
      simpa [Nat.Coprime, Nat.add_mul_mod_self_left] using hr_cop
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨hr₁, _⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hr₂, _⟩ := Finset.mem_product.mp hp₂
      have h1 : p₁.1 < q := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : p₂.1 < q := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hmod := congrArg (· % q) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      rw [hmod] at heq
      exact Prod.ext hmod (Nat.eq_of_mul_eq_mul_left hq_pos (Nat.add_left_cancel heq))
    · intro C₂ hC₂
      obtain ⟨hC₂_lt, hC₂_cop⟩ := Finset.mem_filter.mp hC₂
      rw [Finset.mem_range] at hC₂_lt
      have hmod_cop : (C₂ % q).Coprime q := by
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hC₂_cop
      refine ⟨(C₂ % q, C₂ / q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), hmod_cop⟩,
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq_pos).mpr (hqD ▸ hC₂_lt))⟩,
        Nat.mod_add_div C₂ q⟩
  rw [hbij]
  have hsplit_rk : ∀ r ∈ rq, (∑ k ∈ Finset.range D₁,
      eExp ((n₂ : ℝ) * ((w : ℝ) * ((r + q * k : ℕ) : ℝ)) / D₁ +
        (m₁ : ℝ) * (ZMod.val (((r + q * k : ℕ) : ZMod q)⁻¹) : ℝ) / (q : ℝ))) =
      eExp ((n₂ : ℝ) * ((w : ℝ) * (r : ℝ)) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((r : ZMod q)⁻¹) : ℝ) / (q : ℝ)) *
      ∑ k ∈ Finset.range D₁,
        eExp (((n₂ * (q : ℤ) * (w : ℤ) * (k : ℤ) : ℤ) : ℝ) / (D₁ : ℝ)) := by
    intro r _
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((r + q * k : ℕ) : ZMod q) = (r : ZMod q) := by push_cast; simp
    rw [hcast, ← eExp_add]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hsplit_rk, ← Finset.sum_mul,
    sum_range_eExp_mul_div_coprime hw_cop (n₂ * (q : ℤ))]
  split_ifs with hdvd_n
  · rw [mul_comm _ (D₁ : ℂ)]; congr 1
    set u : ℤ := n₂ * (q : ℤ) / (D₁ : ℤ)
    have hu_eq : (D₁ : ℤ) * u = n₂ * (q : ℤ) := Int.mul_ediv_cancel' hdvd_n
    have hu_real : (n₂ : ℝ) / (D₁ : ℝ) = (u : ℝ) / (q : ℝ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast (mul_comm (D₁ : ℤ) u ▸ hu_eq).symm
    rw [Int.kloostermanSum_eq_sum]
    refine Finset.sum_nbij (fun r : ℕ ↦ if h : r ∈ rq then
          ZMod.unitOfCoprime r (Finset.mem_filter.mp h).2 else 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun α _ ↦ ⟨α.val.val, ?_, ?_⟩) (fun r hr ↦ ?_)
    · rw [Finset.mem_coe] at hr₁ hr₂
      dsimp only at h
      simp only [dite_eq_left hr₁, dite_eq_left hr₂] at h
      have h1 : r₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hval := congrArg (fun x : (ZMod q)ˣ ↦ x.val.val) h
      simpa [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2] using hval
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr α.val.val_lt, ZMod.val_coe_unit_coprime α⟩)
    · have hmem : α.val.val ∈ rq := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr α.val.val_lt, ZMod.val_coe_unit_coprime α⟩
      dsimp only
      rw [dite_eq_left hmem]; ext; simp [ZMod.coe_unitOfCoprime]
    · rw [dite_eq_left hr]
      have hunit_val : ((ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2 : (ZMod q)ˣ) : ZMod q) =
          (r : ZMod q) := ZMod.coe_unitOfCoprime r _
      have hunit_inv : (((ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2)⁻¹ : (ZMod q)ˣ) :
          ZMod q) = (r : ZMod q)⁻¹ := by
        have hmul : (r : ZMod q) *
            (((ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2)⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          rw [← hunit_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        exact (ZMod.inv_eq_of_mul_eq_one q _ _ hmul).symm
      have harg : (n₂ : ℝ) * ((w : ℝ) * (r : ℝ)) / D₁ +
          (m₁ : ℝ) * (ZMod.val ((r : ZMod q)⁻¹) : ℝ) / (q : ℝ) =
          (((u * (w : ℤ) * (r : ℤ) + m₁ * (ZMod.val ((r : ZMod q)⁻¹) : ℤ) : ℤ) : ℝ) /
            (q : ℝ)) := by
        have h1 : (n₂ : ℝ) * ((w : ℝ) * (r : ℝ)) / D₁ =
            ((n₂ : ℝ) / (D₁ : ℝ)) * ((w : ℝ) * (r : ℝ)) := by ring
        rw [h1, hu_real]; push_cast; ring
      rw [harg, eExp_div_eq_stdExpChar, hunit_val, hunit_inv]; congr 1
      push_cast; rw [ZMod.natCast_zmod_val, mul_assoc]
  · exact mul_zero _

/-- Vanishing of $\widetilde{S}(n_1, n_2, m_1; D_1, D_2)$ when $D_1 \nmid n_2 (D_2 / D_1)$. -/
theorem kloostermanTilde_eq_zero_of_not_dvd {n₁ n₂ m₁ : ℤ} {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hdvd : D₁ ∣ D₂)
    (hndvd : ¬ (D₁ : ℤ) ∣ n₂ * (D₂ / D₁ : ℕ)) :
    kloostermanTilde n₁ n₂ m₁ D₁ D₂ = 0 := by
  rw [kloostermanTilde_def, ite_eq_right (by simp [hD₁.ne', hD₂.ne', hdvd])]
  refine Finset.sum_eq_zero fun C₁ hC₁ ↦ ?_
  have hfac : ∀ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦ Nat.Coprime C₂ (D₂ / D₁)),
      eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ) +
        (n₁ : ℝ) * (C₁ : ℝ) / D₁) =
      eExp ((n₁ : ℝ) * (C₁ : ℝ) / D₁) *
      eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ)) := fun C₂ _ ↦ by
    rw [← eExp_add]; congr 1; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum,
    inner_sum_C₂_eq hD₁ hD₂ hdvd (Finset.mem_filter.mp hC₁).2 n₂ m₁,
    ite_eq_right hndvd, mul_zero]

/-- Exact structural reduction of $\widetilde{S}(n_1, n_2, m_1; D_1, D_2)$ to $\mathrm{GL}_2$
Kloosterman sums when $D_1 \mid n_2 (D_2 / D_1)$. -/
theorem kloostermanTilde_eq_mul_sum_kloostermanSum {n₁ n₂ m₁ : ℤ} {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hdvd : D₁ ∣ D₂)
    (hdvd_n : (D₁ : ℤ) ∣ n₂ * (D₂ / D₁ : ℕ)) :
    kloostermanTilde n₁ n₂ m₁ D₁ D₂ =
      (D₁ : ℂ) * ∑ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁),
        eExp ((n₁ : ℝ) * (C₁ : ℝ) / D₁) * Int.kloostermanSum
          (n₂ * (D₂ / D₁ : ℕ) / (D₁ : ℤ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) : ℤ)) m₁ (D₂ / D₁) := by
  rw [kloostermanTilde_def, ite_eq_right (by simp [hD₁.ne', hD₂.ne', hdvd]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ hC₁ ↦ ?_
  have hfac : ∀ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦ Nat.Coprime C₂ (D₂ / D₁)),
      eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ) +
        (n₁ : ℝ) * (C₁ : ℝ) / D₁) =
      eExp ((n₁ : ℝ) * (C₁ : ℝ) / D₁) *
      eExp ((n₂ : ℝ) * (ZMod.val ((C₁ : ZMod D₁)⁻¹) * C₂ : ℝ) / D₁ +
        (m₁ : ℝ) * (ZMod.val ((C₂ : ZMod (D₂ / D₁))⁻¹) : ℝ) / (D₂ / D₁ : ℕ)) := fun C₂ _ ↦ by
    rw [← eExp_add]; congr 1; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum,
    inner_sum_C₂_eq hD₁ hD₂ hdvd (Finset.mem_filter.mp hC₁).2 n₂ m₁, ite_eq_left hdvd_n]
  ring

private lemma norm_kloostermanSum_zero_right_le_gcd (u : ℤ) {q : ℕ} (hq : 0 < q) :
    ‖Int.kloostermanSum u 0 q‖ ≤ (Nat.gcd u.natAbs q : ℝ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact absurd hq (lt_irrefl 0)
  | prime_pow p k hp =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero, Int.kloostermanSum_eq_sum]; simp
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [Int.kloostermanSum_zero_right_prime_pow_eq hp hk u]
      split_ifs with h1 h2
      · have hpk1 : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1)
        rw [Nat.gcd_eq_right h1, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hpk1,
          Complex.norm_natCast]
        exact_mod_cast Nat.sub_le (p ^ k) (p ^ (k - 1))
      · rw [norm_neg, ← Nat.cast_pow, Complex.norm_natCast]
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos k))
          (Nat.dvd_gcd h2 (Nat.pow_dvd_pow p (Nat.sub_le k 1)))
      · simp only [norm_zero]; positivity
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [Int.kloostermanSum_zero_right_mul_of_coprime hcop u, norm_mul, hcop.gcd_mul u.natAbs,
      Nat.cast_mul]
    exact mul_le_mul (iha ha0) (ihb hb0) (norm_nonneg _) (Nat.cast_nonneg _)

/-- Exact evaluation at $D_1 = 1$: $\widetilde{S}(n_1, n_2, m_1; 1, D_2) = S(m_1, 0; D_2)$ is a
Ramanujan sum. -/
theorem kloostermanTilde_one_left (n₁ n₂ m₁ : ℤ) {D₂ : ℕ} (hD₂ : 0 < D₂) :
    kloostermanTilde n₁ n₂ m₁ 1 D₂ = Int.kloostermanSum m₁ 0 D₂ := by
  rw [kloostermanTilde_eq_mul_sum_kloostermanSum zero_lt_one hD₂ (one_dvd D₂) (one_dvd _)]
  have hfilt : (Finset.range 1).filter (fun C₁ ↦ Nat.Coprime C₁ 1) = {0} := by decide
  rw [hfilt, Finset.sum_singleton, Nat.div_one, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
    zero_div, eExp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Int.kloostermanSum_comm]
  refine Int.kloostermanSum_congr Int.ModEq.rfl ?_
  have hz : (((0 : ℕ) : ZMod 1)⁻¹).val = 0 := by
    rw [Subsingleton.elim (((0 : ℕ) : ZMod 1)⁻¹) 0, ZMod.val_zero]
  rw [hz]; simp

/-- Unconditional Ramanujan bound at $D_1 = 1$:
$|\widetilde{S}(n_1, n_2, m_1; 1, D_2)| \le \gcd(|m_1|, D_2)$. -/
theorem norm_kloostermanTilde_one_left_le (n₁ n₂ m₁ : ℤ) {D₂ : ℕ} (hD₂ : 0 < D₂) :
    ‖kloostermanTilde n₁ n₂ m₁ 1 D₂‖ ≤ (Nat.gcd m₁.natAbs D₂ : ℝ) := by
  rw [kloostermanTilde_one_left n₁ n₂ m₁ hD₂]
  exact norm_kloostermanSum_zero_right_le_gcd m₁ hD₂

/-- Exact evaluation on the diagonal $D_1 = D_2 = D$:
$\widetilde{S}(n_1, n_2, m_1; D, D)$ equals $D \cdot S(n_1, 0; D)$ when $D \mid n_2$ and $0$
otherwise. -/
theorem kloostermanTilde_self (n₁ n₂ m₁ : ℤ) {D : ℕ} (hD : 0 < D) :
    kloostermanTilde n₁ n₂ m₁ D D =
      if (D : ℤ) ∣ n₂ then (D : ℂ) * Int.kloostermanSum n₁ 0 D else 0 := by
  have : NeZero D := ⟨hD.ne'⟩
  have hdiv : D / D = 1 := Nat.div_self hD
  split_ifs with hdvd_n
  · have hdvd' : (D : ℤ) ∣ n₂ * (D / D : ℕ) := by simpa [hdiv] using hdvd_n
    rw [kloostermanTilde_eq_mul_sum_kloostermanSum hD hD dvd_rfl hdvd', hdiv]
    congr 1
    have hkl1 : ∀ a b : ℤ, Int.kloostermanSum a b 1 = 1 := fun a b ↦ by
      rw [Int.kloostermanSum_eq_sum]; simp
    simp_rw [hkl1, mul_one]
    rw [Int.kloostermanSum_zero_right_eq_sum]
    refine Finset.sum_nbij (fun C₁ : ℕ ↦ if h : C₁.Coprime D then ZMod.unitOfCoprime C₁ h else 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb h ↦ ?_)
      (fun α _ ↦ ⟨α.val.val, ?_, ?_⟩) (fun C₁ hC₁ ↦ ?_)
    · rw [Finset.mem_coe] at ha hb
      dsimp only at h
      simp only [dite_eq_left (Finset.mem_filter.mp ha).2,
        dite_eq_left (Finset.mem_filter.mp hb).2] at h
      have h1 : a < D := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have h2 : b < D := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hval := congrArg (fun x : (ZMod D)ˣ ↦ x.val.val) h
      simpa [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2] using hval
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr α.val.val_lt, ZMod.val_coe_unit_coprime α⟩)
    · dsimp only
      rw [dite_eq_left (ZMod.val_coe_unit_coprime α)]; ext; simp [ZMod.coe_unitOfCoprime]
    · rw [dite_eq_left (Finset.mem_filter.mp hC₁).2]
      have harg : (n₁ : ℝ) * (C₁ : ℝ) / (D : ℝ) = ((n₁ * (C₁ : ℤ) : ℤ) : ℝ) / (D : ℝ) := by
        push_cast; rfl
      rw [harg, eExp_div_eq_stdExpChar, ZMod.coe_unitOfCoprime]; push_cast; rfl
  · refine kloostermanTilde_eq_zero_of_not_dvd hD hD dvd_rfl ?_
    simpa [hdiv] using hdvd_n

/-- Unconditional Ramanujan bound on the diagonal $D_1 = D_2 = D$:
$|\widetilde{S}(n_1, n_2, m_1; D, D)| \le \gcd(\gcd(|n_1|, |n_2|), D) \cdot D$. -/
theorem norm_kloostermanTilde_self_le (n₁ n₂ m₁ : ℤ) {D : ℕ} (hD : 0 < D) :
    ‖kloostermanTilde n₁ n₂ m₁ D D‖ ≤ (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D * D : ℕ) := by
  rw [kloostermanTilde_self n₁ n₂ m₁ hD]
  split_ifs with hdvd_n
  · rw [norm_mul, Complex.norm_natCast, Nat.cast_mul, mul_comm (D : ℝ)]
    have hD2 : D ∣ n₂.natAbs := Int.natCast_dvd.mp hdvd_n
    have hgcd_eq : Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D = Nat.gcd n₁.natAbs D := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right hD2]
    rw [hgcd_eq]
    exact mul_le_mul_of_nonneg_right (norm_kloostermanSum_zero_right_le_gcd n₁ hD)
      (Nat.cast_nonneg D)
  · simp only [norm_zero]; positivity

/-- Weil square-root saving for prime quotient $D_2 / D_1 = p$:
$|\widetilde{S}(n_1, n_2, m_1; D_1, p D_1)| \le 2\varphi(D_1) D_1 \sqrt{\gcd(|m_1|, p)}\sqrt{p}$. -/
theorem norm_kloostermanTilde_prime_quot_le (n₁ n₂ m₁ : ℤ) (D₁ : ℕ) {p : ℕ} (hp : p.Prime) :
    ‖kloostermanTilde n₁ n₂ m₁ D₁ (p * D₁)‖ ≤
      2 * (Nat.totient D₁ : ℝ) * (D₁ : ℝ) *
        Real.sqrt (Nat.gcd m₁.natAbs p) * Real.sqrt p := by
  rcases Nat.eq_zero_or_pos D₁ with rfl | hD₁
  · simp [kloostermanTilde_def]
  · have hD₂ : 0 < p * D₁ := Nat.mul_pos hp.pos hD₁
    have hdiv : (p * D₁) / D₁ = p := Nat.mul_div_cancel p hD₁
    by_cases hdvd : (D₁ : ℤ) ∣ n₂ * ((p * D₁) / D₁ : ℕ)
    · rw [kloostermanTilde_eq_mul_sum_kloostermanSum hD₁ hD₂ (dvd_mul_left D₁ p) hdvd, hdiv,
        norm_mul, Complex.norm_natCast]
      have hterm : ∀ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁),
          ‖eExp ((n₁ : ℝ) * (C₁ : ℝ) / D₁) *
            Int.kloostermanSum ((n₂ * (p : ℤ) / (D₁ : ℤ)) *
              (ZMod.val ((C₁ : ZMod D₁)⁻¹) : ℤ)) m₁ p‖ ≤
            2 * Real.sqrt (Nat.gcd m₁.natAbs p) * Real.sqrt p := fun C₁ _ ↦ by
        rw [norm_mul, norm_eExp, one_mul]
        refine (Int.norm_kloostermanSum_prime_le_two_mul_sqrt_gcd hp _ m₁).trans ?_
        gcongr
        exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp.pos)
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ p).trans
            (Int.natCast_dvd.mp (Int.gcd_dvd_right _ m₁)))
            (Nat.gcd_dvd_right _ p))
      have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have htot : ((Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁)).card =
          Nat.totient D₁ := by
        rw [Nat.totient_eq_card_coprime]; congr 1; ext C₁; simp [Nat.coprime_comm]
      rw [htot] at hsum
      calc (D₁ : ℝ) * ‖∑ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.Coprime C₁ D₁),
              eExp ((n₁ : ℝ) * (C₁ : ℝ) / D₁) *
                Int.kloostermanSum ((n₂ * (p : ℤ) / (D₁ : ℤ)) *
                  (ZMod.val ((C₁ : ZMod D₁)⁻¹) : ℤ)) m₁ p‖
          ≤ (D₁ : ℝ) * ((Nat.totient D₁ : ℝ) *
              (2 * Real.sqrt (Nat.gcd m₁.natAbs p) * Real.sqrt p)) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D₁)
        _ = 2 * (Nat.totient D₁ : ℝ) * (D₁ : ℝ) *
              Real.sqrt (Nat.gcd m₁.natAbs p) * Real.sqrt p := by ring
    · rw [kloostermanTilde_eq_zero_of_not_dvd hD₁ hD₂ (dvd_mul_left D₁ p) hdvd, norm_zero]
      positivity

/-- The arithmetic greatest-common-divisor factor appearing in Larsen's bound for
$\widetilde{S}(n_1, n_2, m_1; D_1, D_2)$:
$\gcd(\gcd(|m_1|, D_2 / D_1) \cdot D_1^2, \gcd(|n_1|, |n_2|, D_1) \cdot D_2)$. -/
def larsenGcdFactor (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) : ℕ :=
  Nat.gcd (Nat.gcd m₁.natAbs (D₂ / D₁) * D₁ ^ 2)
    (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁ * D₂)

/-- Unfolding formula for `AutomorphicForm.larsenGcdFactor`. -/
lemma larsenGcdFactor_def (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) :
    larsenGcdFactor n₁ n₂ m₁ D₁ D₂ =
      Nat.gcd (Nat.gcd m₁.natAbs (D₂ / D₁) * D₁ ^ 2)
        (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁ * D₂) := rfl

/-- Pointwise Larsen short-Weyl $\mathrm{GL}_3$ Kloosterman bound at $(n_1, n_2, m_1; D_1, D_2)$
with exponent $\varepsilon$ and constant $C > 0$. -/
def SatisfiesLarsenKloostermanBoundAt (ε C : ℝ) (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) : Prop :=
  0 < C ∧ ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖ ≤
    C * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) * ((D₁ * D₂ : ℕ) : ℝ) ^ ε

/-- Unfolding formula for `AutomorphicForm.SatisfiesLarsenKloostermanBoundAt`. -/
lemma satisfiesLarsenKloostermanBoundAt_def (ε C : ℝ) (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) :
    SatisfiesLarsenKloostermanBoundAt ε C n₁ n₂ m₁ D₁ D₂ ↔
      0 < C ∧ ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖ ≤
        C * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) * ((D₁ * D₂ : ℕ) : ℝ) ^ ε := Iff.rfl

/-- Characterization of `AutomorphicForm.SatisfiesLarsenKloostermanBoundAt`. -/
@[simp, grind =]
theorem satisfiesLarsenKloostermanBoundAt_iff (ε C : ℝ) (n₁ n₂ m₁ : ℤ) (D₁ D₂ : ℕ) :
    SatisfiesLarsenKloostermanBoundAt ε C n₁ n₂ m₁ D₁ D₂ ↔
      0 < C ∧ ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖ ≤
        C * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) * ((D₁ * D₂ : ℕ) : ℝ) ^ ε := Iff.rfl

private lemma larsenGcdFactor_mul_quot {D₁ q : ℕ} (hD₁ : 0 < D₁) (n₁ n₂ m₁ : ℤ) :
    larsenGcdFactor n₁ n₂ m₁ D₁ (D₁ * q) * q =
      hyper3Gcd (n₁ * (q : ℤ)) (n₂ * (q : ℤ)) (m₁ * (D₁ : ℤ)) (D₁ * q) * (D₁ * q) := by
  rw [larsenGcdFactor_def, Nat.mul_div_cancel_left q hD₁, ← Nat.gcd_mul_right]
  have h1 : Nat.gcd m₁.natAbs q * D₁ ^ 2 * q =
      Nat.gcd ((m₁ * (D₁ : ℤ)).natAbs) (D₁ * q) * (D₁ * q) := by
    have habs : (m₁ * (D₁ : ℤ)).natAbs = m₁.natAbs * D₁ := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc Nat.gcd m₁.natAbs q * D₁ ^ 2 * q
        = (Nat.gcd m₁.natAbs q * D₁) * (D₁ * q) := by ring
      _ = Nat.gcd (m₁.natAbs * D₁) (q * D₁) * (D₁ * q) := by rw [← Nat.gcd_mul_right]
      _ = Nat.gcd ((m₁ * (D₁ : ℤ)).natAbs) (D₁ * q) * (D₁ * q) := by rw [habs, mul_comm q D₁]
  have h2 : Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁ * (D₁ * q) * q =
      Nat.gcd (Nat.gcd ((n₁ * (q : ℤ)).natAbs) ((n₂ * (q : ℤ)).natAbs)) (D₁ * q) * (D₁ * q) := by
    have habs1 : (n₁ * (q : ℤ)).natAbs = n₁.natAbs * q := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have habs2 : (n₂ * (q : ℤ)).natAbs = n₂.natAbs * q := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁ * (D₁ * q) * q
        = (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁ * q) * (D₁ * q) := by ring
      _ = Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs * q) (D₁ * q) * (D₁ * q) := by
            rw [← Nat.gcd_mul_right]
      _ = Nat.gcd (Nat.gcd (n₁.natAbs * q) (n₂.natAbs * q)) (D₁ * q) * (D₁ * q) := by
            rw [← Nat.gcd_mul_right n₁.natAbs q n₂.natAbs]
      _ = _ := by rw [habs1, habs2]
  rw [h1, h2, Nat.gcd_mul_right]
  congr 1
  rw [hyper3Gcd_def]
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.dvd_gcd
      (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _))

private lemma mul_eq_of_castHom_eq {d₁ d₂ M : ℕ} (hmul : d₁ * d₂ = M) (hd₁ : d₁ ∣ M)
    {x : ZMod M} {c : ℕ} (hxc : ZMod.castHom hd₁ (ZMod d₁) x = (c : ZMod d₁)) :
    (d₂ : ZMod M) * x = (d₂ : ZMod M) * (c : ZMod M) := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (x - (c : ZMod M))
  have hz0 : (z : ZMod d₁) = 0 := by
    rw [← ZMod.cast_intCast hd₁, hz, ← ZMod.castHom_apply (h := hd₁), map_sub, map_natCast, hxc,
      sub_self]
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z d₁).mp hz0
  have hsub : x = (c : ZMod M) + (d₁ : ZMod M) * (k : ZMod M) := by
    have hz' : x - (c : ZMod M) = (d₁ : ZMod M) * (k : ZMod M) := by rw [← hz]; push_cast; rfl
    linear_combination hz'
  have hd0 : (d₂ : ZMod M) * (d₁ : ZMod M) = 0 := by
    have h0 : ((d₂ * d₁ : ℕ) : ZMod M) = 0 := by rw [mul_comm, hmul, ZMod.natCast_self]
    simpa using h0
  rw [hsub, mul_add, ← mul_assoc, hd0, zero_mul, add_zero]

private lemma sum_comp_surjective_zmodUnits {G H : Type*} [Group G] [Fintype G] [Group H]
    [Fintype H] {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℂ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℂ) * ∑ h : H, f h := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  obtain ⟨g₀, rfl⟩ := hφ h
  have hcard : #{g : G | φ g = φ g₀} = Nat.card φ.ker := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
    · rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hg).2, inv_mul_cancel]
    · rintro ⟨k, hk⟩ _
      exact ⟨g₀ * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩, by simp⟩
  rw [hcard, nsmul_eq_mul]

private lemma mul_kloostermanTilde_prime_pow_eq_hyper3Sum {p j l : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (hl : 1 ≤ l) [NeZero (p ^ (j + l))] (n₁ n₂ m₁ : ℤ) :
    ((p ^ l : ℕ) : ℂ) * kloostermanTilde n₁ n₂ m₁ (p ^ j) (p ^ (j + l)) =
      hyper3Sum (n₁ * ((p ^ l : ℕ) : ℤ)) (n₂ * ((p ^ l : ℕ) : ℤ))
        (m₁ * ((p ^ j : ℕ) : ℤ)) (p ^ (j + l)) := by
  let D₁ := p ^ j; let q := p ^ l; let D₂ := p ^ (j + l)
  have : NeZero D₁ := ⟨pow_ne_zero j hp.ne_zero⟩
  have : NeZero q := ⟨pow_ne_zero l hp.ne_zero⟩
  have hD₁_pos : 0 < D₁ := pow_pos hp.pos j; have hq_pos : 0 < q := pow_pos hp.pos l
  have hD₂_pos : 0 < D₂ := pow_pos hp.pos (j + l)
  have hmul_D : D₁ * q = D₂ := (pow_add p j l).symm
  have hdvd : D₁ ∣ D₂ := ⟨q, hmul_D.symm⟩
  have hq_dvd : q ∣ D₂ := ⟨D₁, by rw [← hmul_D, mul_comm]⟩
  have hdiv : D₂ / D₁ = q := by rw [← hmul_D, Nat.mul_div_cancel_left q hD₁_pos]
  have hreidx : hyper3Sum (n₁ * (q : ℤ)) (n₂ * (q : ℤ)) (m₁ * (D₁ : ℤ)) D₂ =
      ∑ u₁ : (ZMod D₂)ˣ, ∑ v₂ : (ZMod D₂)ˣ, ZMod.stdExpChar D₂
        (((n₁ * (q : ℤ) : ℤ) : ZMod D₂) * (u₁ : ZMod D₂) +
          ((n₂ * (q : ℤ) : ℤ) : ZMod D₂) * ((u₁⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) * (v₂ : ZMod D₂) +
          ((m₁ * (D₁ : ℤ) : ℤ) : ZMod D₂) * ((v₂⁻¹ : (ZMod D₂)ˣ) : ZMod D₂)) := by
    rw [hyper3Sum_def, ← Fintype.sum_prod_type']
    let e : (ZMod D₂)ˣ × (ZMod D₂)ˣ ≃ (ZMod D₂)ˣ × (ZMod D₂)ˣ :=
      { toFun := fun uv ↦ (uv.1, uv.1 * uv.2), invFun := fun uv ↦ (uv.1, uv.1⁻¹ * uv.2)
        left_inv := fun ⟨u₁, u₂⟩ ↦ Prod.ext rfl (inv_mul_cancel_left u₁ u₂)
        right_inv := fun ⟨u₁, v₂⟩ ↦ Prod.ext rfl (mul_inv_cancel_left u₁ v₂) }
    refine Fintype.sum_equiv e _ _ fun ⟨u₁, u₂⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [mul_assoc ((n₂ * (q : ℤ) : ℤ) : ZMod D₂), ← Units.val_mul, inv_mul_cancel_left]
  rw [hreidx]
  let g₁ : (ZMod D₁)ˣ → ℂ := fun w₁ ↦ ∑ v₂ : (ZMod D₂)ˣ,
    eExp ((n₂ : ℝ) * ((ZMod.val (((w₁ : ZMod D₁).val : ZMod D₁)⁻¹) : ℝ) *
          ((v₂ : ZMod D₂).val : ℝ)) / (D₁ : ℝ) +
      (m₁ : ℝ) * (ZMod.val (((v₂ : ZMod D₂).val : ZMod q)⁻¹) : ℝ) / (q : ℝ) +
      (n₁ : ℝ) * ((w₁ : ZMod D₁).val : ℝ) / (D₁ : ℝ))
  have hterm (u₁ : (ZMod D₂)ˣ) :
      (∑ v₂ : (ZMod D₂)ˣ, ZMod.stdExpChar D₂
        (((n₁ * (q : ℤ) : ℤ) : ZMod D₂) * (u₁ : ZMod D₂) +
          ((n₂ * (q : ℤ) : ℤ) : ZMod D₂) * ((u₁⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) * (v₂ : ZMod D₂) +
          ((m₁ * (D₁ : ℤ) : ℤ) : ZMod D₂) * ((v₂⁻¹ : (ZMod D₂)ˣ) : ZMod D₂))) =
      g₁ (ZMod.unitsMap hdvd u₁) := by
    dsimp only [g₁]; refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    let w₁ := ZMod.unitsMap hdvd u₁; let C₁ := (w₁ : ZMod D₁).val; let C₂ := (v₂ : ZMod D₂).val
    let C₁bar := ZMod.val ((C₁ : ZMod D₁)⁻¹); let C₂bar := ZMod.val ((C₂ : ZMod q)⁻¹)
    have hC₁_cast : (C₁ : ZMod D₁) = (w₁ : ZMod D₁) := ZMod.natCast_zmod_val _
    have hu₁_eq : (q : ZMod D₂) * (u₁ : ZMod D₂) = (q : ZMod D₂) * (C₁ : ZMod D₂) :=
      mul_eq_of_castHom_eq hmul_D hdvd hC₁_cast.symm
    have hu₁_inv_eq : (q : ZMod D₂) * ((u₁⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) =
        (q : ZMod D₂) * (C₁bar : ZMod D₂) := by
      refine mul_eq_of_castHom_eq hmul_D hdvd ?_
      change (ZMod.unitsMap hdvd u₁⁻¹ : ZMod D₁) = (C₁bar : ZMod D₁)
      rw [map_inv, show (C₁bar : ZMod D₁) = ((C₁ : ZMod D₁)⁻¹) from ZMod.natCast_zmod_val _,
        hC₁_cast, ZMod.inv_eq_of_mul_eq_one D₁ _ _ w₁.val_inv]; rfl
    have hv₂_inv_eq : (D₁ : ZMod D₂) * ((v₂⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) =
        (D₁ : ZMod D₂) * (C₂bar : ZMod D₂) := by
      refine mul_eq_of_castHom_eq (mul_comm D₁ q ▸ hmul_D) hq_dvd ?_
      change (ZMod.unitsMap hq_dvd v₂⁻¹ : ZMod q) = (C₂bar : ZMod q)
      have hmap_C₂ : (C₂ : ZMod q) = (ZMod.unitsMap hq_dvd v₂ : ZMod q) := by
        rw [ZMod.unitsMap_val, ← ZMod.cast_natCast hq_dvd, ZMod.natCast_zmod_val]
      rw [map_inv, show (C₂bar : ZMod q) = ((C₂ : ZMod q)⁻¹) from ZMod.natCast_zmod_val _,
        hmap_C₂, ZMod.inv_eq_of_mul_eq_one q _ _ (ZMod.unitsMap hq_dvd v₂).val_inv]; rfl
    have hv₂_val : (v₂ : ZMod D₂) = (C₂ : ZMod D₂) := (ZMod.natCast_zmod_val _).symm
    have hsum_cast :
        (((n₁ * (q : ℤ) : ℤ) : ZMod D₂) * (u₁ : ZMod D₂) +
          ((n₂ * (q : ℤ) : ℤ) : ZMod D₂) * ((u₁⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) * (v₂ : ZMod D₂) +
          ((m₁ * (D₁ : ℤ) : ℤ) : ZMod D₂) * ((v₂⁻¹ : (ZMod D₂)ˣ) : ZMod D₂)) =
        (((n₁ * (q : ℤ) * (C₁ : ℤ) + n₂ * (q : ℤ) * (C₁bar : ℤ) * (C₂ : ℤ) +
            m₁ * (D₁ : ℤ) * (C₂bar : ℤ) : ℤ)) : ZMod D₂) := by
      push_cast; linear_combination
        (n₁ : ZMod D₂) * hu₁_eq + (n₂ : ZMod D₂) * (v₂ : ZMod D₂) * hu₁_inv_eq +
          (n₂ : ZMod D₂) * (q : ZMod D₂) * (C₁bar : ZMod D₂) * hv₂_val +
          (m₁ : ZMod D₂) * hv₂_inv_eq
    rw [hsum_cast, ← eExp_div_eq_stdExpChar]; congr 1
    have hD₁r : (D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁_pos.ne'
    have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [show (D₂ : ℝ) = (D₁ : ℝ) * (q : ℝ) by exact_mod_cast hmul_D.symm]
    push_cast; field_simp [hD₁r, hqr]; ring
  simp_rw [hterm]
  rw [sum_comp_surjective_zmodUnits (ZMod.unitsMap_surjective hdvd) g₁,
    ZMod.card_ker_unitsMap_prime_pow_sub hp hj (by omega : j ≤ j + l),
    show j + l - j = l by omega]
  congr 1
  rw [kloostermanTilde_def,
    ite_eq_right (fun h ↦ h.elim hD₁_pos.ne' (fun h ↦ h.elim hD₂_pos.ne' fun h ↦ h hdvd)), hdiv]
  refine (Finset.sum_nbij (fun w₁ : (ZMod D₁)ˣ ↦ (w₁ : ZMod D₁).val)
    (fun w₁ _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (w₁ : ZMod D₁).val_lt, ZMod.val_coe_unit_coprime w₁⟩))
    (fun w₁ _ w₂ _ h ↦ Units.ext (ZMod.val_injective D₁ h))
    (fun C₁ hC₁ ↦ ?_) (fun w₁ _ ↦ ?_)).symm
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hC₁
    refine ⟨ZMod.unitOfCoprime C₁ hC₁.2, Finset.mem_univ _, ?_⟩
    dsimp only; rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hC₁.1]
  · dsimp only [g₁]
    refine Finset.sum_nbij (fun v₂ : (ZMod D₂)ˣ ↦ (v₂ : ZMod D₂).val)
      (fun v₂ _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (v₂ : ZMod D₂).val_lt,
          (ZMod.val_coe_unit_coprime v₂).coprime_dvd_right hq_dvd⟩))
      (fun v₁ _ v₂ _ h ↦ Units.ext (ZMod.val_injective D₂ h))
      (fun C₂ hC₂ ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hC₂
    have hcop_D₂ : Nat.Coprime C₂ D₂ :=
      (hC₂.2.coprime_dvd_right (dvd_pow_self p (by omega : l ≠ 0))).pow_right (j + l)
    refine ⟨ZMod.unitOfCoprime C₂ hcop_D₂, Finset.mem_univ _, ?_⟩
    dsimp only; rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hC₂.1]

private lemma norm_kloostermanTilde_prime_pow_le {p j k : ℕ} (hp : p.Prime)
    (hjk : j ≤ k) (hk : 1 ≤ k) (n₁ n₂ m₁ : ℤ) :
    ‖kloostermanTilde n₁ n₂ m₁ (p ^ j) (p ^ k)‖ ≤
      (if p ≤ 3 then 9 else 3) * (larsenGcdFactor n₁ n₂ m₁ (p ^ j) (p ^ k) : ℝ) := by
  have hc1 : (1 : ℝ) ≤ (if p ≤ 3 then 9 else 3) := by split_ifs <;> norm_num
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [pow_zero]
    have hg : larsenGcdFactor n₁ n₂ m₁ 1 (p ^ k) = Nat.gcd m₁.natAbs (p ^ k) := by
      simp only [larsenGcdFactor_def, Nat.div_one, one_pow, mul_one, Nat.gcd_one_right, one_mul]
      exact Nat.gcd_eq_left (Nat.gcd_dvd_right m₁.natAbs (p ^ k))
    refine (norm_kloostermanTilde_one_left_le n₁ n₂ m₁ (pow_pos hp.pos k)).trans ?_
    rw [hg]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (Nat.gcd m₁.natAbs (p ^ k)))
  · rcases eq_or_lt_of_le hjk with rfl | hj_lt
    · have hpj : 0 < p ^ j := pow_pos hp.pos j
      have hg : larsenGcdFactor n₁ n₂ m₁ (p ^ j) (p ^ j) =
          Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) (p ^ j) * p ^ j := by
        rw [larsenGcdFactor_def, Nat.div_self hpj, Nat.gcd_one_right, one_mul, sq]
        exact Nat.gcd_eq_right (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) _)
      refine (norm_kloostermanTilde_self_le n₁ n₂ m₁ hpj).trans ?_
      rw [hg]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg _)
    · obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by omega⟩
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hl1 : 1 ≤ l := by omega
      have : NeZero (p ^ (j + l)) := ⟨pow_ne_zero (j + l) hp.ne_zero⟩
      have hid := mul_kloostermanTilde_prime_pow_eq_hyper3Sum hp hj1 hl1 n₁ n₂ m₁
      have hnorm_id : ((p ^ l : ℕ) : ℝ) * ‖kloostermanTilde n₁ n₂ m₁ (p ^ j) (p ^ (j + l))‖ =
          ‖hyper3Sum (n₁ * ((p ^ l : ℕ) : ℤ)) (n₂ * ((p ^ l : ℕ) : ℤ))
            (m₁ * ((p ^ j : ℕ) : ℤ)) (p ^ (j + l))‖ := by
        rw [← Complex.norm_natCast (p ^ l), ← norm_mul, hid]
      have hhyp := norm_hyper3Sum_prime_pow_le hp (by omega : 1 ≤ j + l)
        (n₁ * ((p ^ l : ℕ) : ℤ)) (n₂ * ((p ^ l : ℕ) : ℤ)) (m₁ * ((p ^ j : ℕ) : ℤ))
      have hgcd_eq := larsenGcdFactor_mul_quot (pow_pos hp.pos j) (q := p ^ l) n₁ n₂ m₁
      rw [← pow_add] at hgcd_eq
      have hrhs : ((p ^ (j + l) : ℕ) : ℝ) *
            (hyper3Gcd (n₁ * ((p ^ l : ℕ) : ℤ)) (n₂ * ((p ^ l : ℕ) : ℤ))
              (m₁ * ((p ^ j : ℕ) : ℤ)) (p ^ (j + l)) : ℝ) =
          ((p ^ l : ℕ) : ℝ) * (larsenGcdFactor n₁ n₂ m₁ (p ^ j) (p ^ (j + l)) : ℝ) := by
        have hcast : ((larsenGcdFactor n₁ n₂ m₁ (p ^ j) (p ^ (j + l)) * p ^ l : ℕ) : ℝ) =
            ((hyper3Gcd (n₁ * ((p ^ l : ℕ) : ℤ)) (n₂ * ((p ^ l : ℕ) : ℤ))
              (m₁ * ((p ^ j : ℕ) : ℤ)) (p ^ (j + l)) * p ^ (j + l) : ℕ) : ℝ) := by
          exact_mod_cast hgcd_eq
        push_cast at hcast ⊢; linarith
      have hpl_pos : (0 : ℝ) < ((p ^ l : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos l
      refine le_of_mul_le_mul_left ?_ hpl_pos
      calc ((p ^ l : ℕ) : ℝ) * ‖kloostermanTilde n₁ n₂ m₁ (p ^ j) (p ^ (j + l))‖
          ≤ (if p ≤ 3 then 9 else 3) * (((p ^ (j + l) : ℕ) : ℝ) *
              (hyper3Gcd (n₁ * ((p ^ l : ℕ) : ℤ)) (n₂ * ((p ^ l : ℕ) : ℤ))
                (m₁ * ((p ^ j : ℕ) : ℤ)) (p ^ (j + l)) : ℝ)) := by
            rw [hnorm_id, ← mul_assoc]; exact hhyp
        _ = ((p ^ l : ℕ) : ℝ) *
              ((if p ≤ 3 then 9 else 3) *
                (larsenGcdFactor n₁ n₂ m₁ (p ^ j) (p ^ (j + l)) : ℝ)) := by
            rw [hrhs]; ring

private lemma gcd_mul_gcd_of_coprime {a₁ b₁ a₂ b₂ : ℕ}
    (ha : Nat.Coprime a₁ a₂) (h12 : Nat.Coprime a₁ b₂)
    (h21 : Nat.Coprime b₁ a₂) (hb : Nat.Coprime b₁ b₂) :
    Nat.gcd (a₁ * a₂) (b₁ * b₂) = Nat.gcd a₁ b₁ * Nat.gcd a₂ b₂ := by
  rw [hb.gcd_mul (a₁ * a₂)]
  have hf1 : Nat.gcd (a₁ * a₂) b₁ = Nat.gcd a₁ b₁ := by
    rw [Nat.gcd_comm, ha.gcd_mul b₁, (h21 : Nat.gcd b₁ a₂ = 1), mul_one, Nat.gcd_comm]
  have hf2 : Nat.gcd (a₁ * a₂) b₂ = Nat.gcd a₂ b₂ := by
    rw [Nat.gcd_comm, ha.gcd_mul b₂, (h12.symm : Nat.gcd b₂ a₁ = 1), one_mul, Nat.gcd_comm]
  rw [hf1, hf2]

private lemma gcd_mul_coprime_nat {u g m : ℕ} (hu : Nat.Coprime u m) :
    Nat.gcd (u * g) m = Nat.gcd g m := by
  rw [mul_comm u g]
  refine Nat.dvd_antisymm
    (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _))
  exact (hu.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
    (Nat.gcd_dvd_left _ _)

private lemma coprime_natAbs_of_bezout {a d : ℕ} {u v : ℤ}
    (h : (a : ℤ) * u + (d : ℤ) * v = 1) : Nat.Coprime u.natAbs d := by
  refine Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ?_)
  have hd_u : ((Nat.gcd u.natAbs d : ℕ) : ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_d : ((Nat.gcd u.natAbs d : ℕ) : ℤ) ∣ (d : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  simpa [← h] using dvd_add (hd_u.mul_left (a : ℤ)) (hd_d.mul_right v)

private lemma larsenGcdFactor_mul_of_coprime {D₁' D₂' D₁'' D₂'' : ℕ}
    (hD₁' : 0 < D₁') (hD₁'' : 0 < D₁'')
    (hdvd' : D₁' ∣ D₂') (hdvd'' : D₁'' ∣ D₂'') (hcop : Nat.Coprime D₂' D₂'')
    {u₁ u₂ v₁ v₂ : ℤ} (hu : (D₁'' : ℤ) * u₁ + (D₁' : ℤ) * u₂ = 1)
    (hv : ((D₂'' / D₁'' : ℕ) : ℤ) * v₁ + ((D₂' / D₁' : ℕ) : ℤ) * v₂ = 1) (n₁ n₂ m₁ : ℤ) :
    larsenGcdFactor (u₁ * n₁) (u₁ * n₂) (v₁ * m₁) D₁' D₂' *
      larsenGcdFactor (u₂ * n₁) (u₂ * n₂) (v₂ * m₁) D₁'' D₂'' =
    larsenGcdFactor n₁ n₂ m₁ (D₁' * D₁'') (D₂' * D₂'') := by
  set q' := D₂' / D₁'; set q'' := D₂'' / D₁''
  have hmul' : D₁' * q' = D₂' := Nat.mul_div_cancel' hdvd'
  have hmul'' : D₁'' * q'' = D₂'' := Nat.mul_div_cancel' hdvd''
  have hq_dvd' : q' ∣ D₂' := ⟨D₁', by rw [← hmul', mul_comm]⟩
  have hq_dvd'' : q'' ∣ D₂'' := ⟨D₁'', by rw [← hmul'', mul_comm]⟩
  have hdiv_prod : (D₂' * D₂'') / (D₁' * D₁'') = q' * q'' := by
    have hprod : (D₁' * D₁'') * (q' * q'') = D₂' * D₂'' := by
      calc (D₁' * D₁'') * (q' * q'') = (D₁' * q') * (D₁'' * q'') := by ring
        _ = D₂' * D₂'' := by rw [hmul', hmul'']
    rw [← hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hD₁' hD₁'')]
  have hcop_u₁ : Nat.Coprime u₁.natAbs D₁' := coprime_natAbs_of_bezout hu
  have hcop_u₂ : Nat.Coprime u₂.natAbs D₁'' :=
    coprime_natAbs_of_bezout (by linear_combination hu : (D₁' : ℤ) * u₂ + (D₁'' : ℤ) * u₁ = 1)
  have hcop_v₁ : Nat.Coprime v₁.natAbs q' := coprime_natAbs_of_bezout hv
  have hcop_v₂ : Nat.Coprime v₂.natAbs q'' :=
    coprime_natAbs_of_bezout (by linear_combination hv : (q' : ℤ) * v₂ + (q'' : ℤ) * v₁ = 1)
  have hcop_D₁ : Nat.Coprime D₁' D₁'' := (hcop.coprime_dvd_left hdvd').coprime_dvd_right hdvd''
  have hcop_q : Nat.Coprime q' q'' := (hcop.coprime_dvd_left hq_dvd').coprime_dvd_right hq_dvd''
  simp only [larsenGcdFactor_def, Int.natAbs_mul]
  rw [Nat.gcd_mul_left u₁.natAbs, Nat.gcd_mul_left u₂.natAbs, hdiv_prod,
    gcd_mul_coprime_nat hcop_v₁, gcd_mul_coprime_nat hcop_v₂,
    gcd_mul_coprime_nat hcop_u₁, gcd_mul_coprime_nat hcop_u₂]
  set A₁ := Nat.gcd m₁.natAbs q' * D₁' ^ 2; set A₂ := Nat.gcd m₁.natAbs q'' * D₁'' ^ 2
  set B₁ := Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁' * D₂'
  set B₂ := Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D₁'' * D₂''
  have hA₁_dvd : A₁ ∣ D₂' ^ 3 := by
    rw [pow_succ', sq]; exact mul_dvd_mul ((Nat.gcd_dvd_right _ _).trans hq_dvd')
      (by rw [← sq]; exact pow_dvd_pow_of_dvd hdvd' 2)
  have hB₁_dvd : B₁ ∣ D₂' ^ 2 := by
    rw [sq]; exact mul_dvd_mul ((Nat.gcd_dvd_right _ _).trans hdvd') dvd_rfl
  have hA₂_dvd : A₂ ∣ D₂'' ^ 3 := by
    rw [pow_succ', sq]; exact mul_dvd_mul ((Nat.gcd_dvd_right _ _).trans hq_dvd'')
      (by rw [← sq]; exact pow_dvd_pow_of_dvd hdvd'' 2)
  have hB₂_dvd : B₂ ∣ D₂'' ^ 2 := by
    rw [sq]; exact mul_dvd_mul ((Nat.gcd_dvd_right _ _).trans hdvd'') dvd_rfl
  have hcAA : Nat.Coprime A₁ A₂ :=
    ((hcop.pow_left 3).pow_right 3).coprime_dvd_left hA₁_dvd |>.coprime_dvd_right hA₂_dvd
  have hcAB : Nat.Coprime A₁ B₂ :=
    ((hcop.pow_left 3).pow_right 2).coprime_dvd_left hA₁_dvd |>.coprime_dvd_right hB₂_dvd
  have hcBA : Nat.Coprime B₁ A₂ :=
    ((hcop.pow_left 2).pow_right 3).coprime_dvd_left hB₁_dvd |>.coprime_dvd_right hA₂_dvd
  have hcBB : Nat.Coprime B₁ B₂ :=
    ((hcop.pow_left 2).pow_right 2).coprime_dvd_left hB₁_dvd |>.coprime_dvd_right hB₂_dvd
  rw [← gcd_mul_gcd_of_coprime hcAA hcAB hcBA hcBB]
  have hAmul : A₁ * A₂ = Nat.gcd m₁.natAbs (q' * q'') * (D₁' * D₁'') ^ 2 := by
    rw [hcop_q.gcd_mul m₁.natAbs]; dsimp only [A₁, A₂]; ring
  have hBmul : B₁ * B₂ =
      Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) (D₁' * D₁'') * (D₂' * D₂'') := by
    rw [hcop_D₁.gcd_mul]; dsimp only [B₁, B₂]; ring
  rw [hAmul, hBmul]

private lemma sum_crt_range_filter {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : Nat.Coprime m₁ m₂) {P P₁ P₂ : ℕ → Prop}
    [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂]
    (hP : ∀ x, P x ↔ P₁ (x % m₁) ∧ P₂ (x % m₂)) (f : ℕ → ℂ) :
    (∑ x ∈ (Finset.range (m₁ * m₂)).filter P, f x) =
      ∑ a ∈ (Finset.range m₁).filter P₁, ∑ b ∈ (Finset.range m₂).filter P₂,
        f (Nat.chineseRemainder hcop a b).1 := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun x ↦ (x % m₁, x % m₂))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun ab hab ↦ ?_) (fun x hx ↦ ?_)
  · rw [Finset.mem_filter] at hx
    obtain ⟨hp1, hp2⟩ := (hP x).mp hx.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm₁), hp1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm₂), hp2⟩⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 : x₁ ≡ x₂ [MOD m₁] := (Prod.mk.inj heq).1
    have h2 : x₁ ≡ x₂ [MOD m₂] := (Prod.mk.inj heq).2
    have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at h12
  · rw [Finset.mem_coe, Finset.mem_product] at hab
    obtain ⟨ha, hb⟩ := hab
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    let cr := Nat.chineseRemainder hcop ab.1 ab.2
    have hlt : cr.1 < m₁ * m₂ := Nat.chineseRemainder_lt_mul hcop ab.1 ab.2 hm₁.ne' hm₂.ne'
    have hmod1 : cr.1 % m₁ = ab.1 := by
      have hm := cr.2.1; rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1] at hm
    have hmod2 : cr.1 % m₂ = ab.2 := by
      have hm := cr.2.2; rwa [Nat.ModEq, Nat.mod_eq_of_lt hb.1] at hm
    exact ⟨cr.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, (hP cr.1).mpr (by rw [hmod1, hmod2]; exact ⟨ha.2, hb.2⟩)⟩),
      Prod.ext hmod1 hmod2⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hx
    let cr := Nat.chineseRemainder hcop (x % m₁) (x % m₂)
    have hlt : cr.1 < m₁ * m₂ := Nat.chineseRemainder_lt_mul hcop _ _ hm₁.ne' hm₂.ne'
    have h1 : x ≡ cr.1 [MOD m₁] := by have hm := cr.2.1.symm; rwa [Nat.ModEq, Nat.mod_mod] at hm
    have h2 : x ≡ cr.1 [MOD m₂] := by have hm := cr.2.2.symm; rwa [Nat.ModEq, Nat.mod_mod] at hm
    have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hlt] at h12
    exact congrArg f h12

private lemma mul_val_inv_modEq_one {k n : ℕ} (hn : 0 < n) (hk : Nat.Coprime k n) :
    k * ZMod.val ((k : ZMod n)⁻¹) ≡ 1 [MOD n] := by
  have : NeZero n := ⟨hn.ne'⟩
  let u := ZMod.unitOfCoprime k hk
  have hmul : (k : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [← ZMod.coe_unitOfCoprime k hk, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcast : ((k * ZMod.val ((k : ZMod n)⁻¹) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.inv_eq_of_mul_eq_one n _ _ hmul, hmul,
      Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ n).mp hcast

private lemma modInv_modEq_of_modEq {x a m M : ℕ} (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M)
    (hx : Nat.Coprime x M) (hxa : x ≡ a [MOD m]) :
    ZMod.val ((x : ZMod M)⁻¹) ≡ ZMod.val ((a : ZMod m)⁻¹) [MOD m] := by
  have hcop1 : Nat.Coprime a m := by
    rw [Nat.Coprime, ← Nat.ModEq.gcd_eq hxa]; exact hx.coprime_dvd_right hdvd
  have hm_prod := mul_val_inv_modEq_one hM hx
  have hm1 : a * ZMod.val ((x : ZMod M)⁻¹) ≡ 1 [MOD m] :=
    (hxa.symm.mul_right _).trans (hm_prod.of_dvd hdvd)
  have hm2 := mul_val_inv_modEq_one hm hcop1
  have hmul := hm1.mul_left (ZMod.val ((a : ZMod m)⁻¹))
  rw [← mul_assoc, mul_comm (ZMod.val ((a : ZMod m)⁻¹)) a] at hmul
  have hlhs := (hm2.mul_right (ZMod.val ((x : ZMod M)⁻¹))).symm.trans hmul
  rwa [one_mul, mul_one] at hlhs

private lemma dvd_crt_linear_sub {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {u₁ u₂ Z Z₁ Z₂ : ℤ}
    (hbez : (m₂ : ℤ) * u₁ + (m₁ : ℤ) * u₂ = 1)
    (h1 : Z ≡ Z₁ [ZMOD (m₁ : ℤ)]) (h2 : Z ≡ Z₂ [ZMOD (m₂ : ℤ)]) :
    ((m₁ * m₂ : ℕ) : ℤ) ∣ Z - (m₂ : ℤ) * (u₁ * Z₁) - (m₁ : ℤ) * (u₂ * Z₂) := by
  rw [Nat.cast_mul, ← Int.modEq_zero_iff_dvd,
    ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)]
  have hu₁ : (m₂ : ℤ) * u₁ ≡ 1 [ZMOD (m₁ : ℤ)] := Int.modEq_iff_dvd.mpr ⟨u₂, by linarith⟩
  have hu₂ : (m₁ : ℤ) * u₂ ≡ 1 [ZMOD (m₂ : ℤ)] := Int.modEq_iff_dvd.mpr ⟨u₁, by linarith⟩
  refine ⟨?_, ?_⟩
  · have ht1 : (m₂ : ℤ) * (u₁ * Z₁) ≡ 1 * Z₁ [ZMOD (m₁ : ℤ)] := by
      rw [← mul_assoc]; exact hu₁.mul_right Z₁
    have ht2 : (m₁ : ℤ) * (u₂ * Z₂) ≡ 0 [ZMOD (m₁ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa using (h1.sub ht1).sub ht2
  · have ht1 : (m₂ : ℤ) * (u₁ * Z₁) ≡ 0 [ZMOD (m₂ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have ht2 : (m₁ : ℤ) * (u₂ * Z₂) ≡ 1 * Z₂ [ZMOD (m₂ : ℤ)] := by
      rw [← mul_assoc]; exact hu₂.mul_right Z₂
    simpa using (h2.sub ht1).sub ht2

private lemma kloostermanTilde_mul_of_coprime {D₁' D₂' D₁'' D₂'' : ℕ}
    (hD₁' : 0 < D₁') (hD₂' : 0 < D₂') (hdvd' : D₁' ∣ D₂')
    (hD₁'' : 0 < D₁'') (hD₂'' : 0 < D₂'') (hdvd'' : D₁'' ∣ D₂'')
    (hcop : Nat.Coprime D₂' D₂'') {u₁ u₂ v₁ v₂ : ℤ}
    (hu : (D₁'' : ℤ) * u₁ + (D₁' : ℤ) * u₂ = 1)
    (hv : ((D₂'' / D₁'' : ℕ) : ℤ) * v₁ + ((D₂' / D₁' : ℕ) : ℤ) * v₂ = 1)
    (n₁ n₂ m₁ : ℤ) :
    kloostermanTilde n₁ n₂ m₁ (D₁' * D₁'') (D₂' * D₂'') =
      kloostermanTilde (u₁ * n₁) (u₁ * n₂) (v₁ * m₁) D₁' D₂' *
        kloostermanTilde (u₂ * n₁) (u₂ * n₂) (v₂ * m₁) D₁'' D₂'' := by
  set q' := D₂' / D₁'
  set q'' := D₂'' / D₁''
  have hmul' : D₁' * q' = D₂' := Nat.mul_div_cancel' hdvd'
  have hmul'' : D₁'' * q'' = D₂'' := Nat.mul_div_cancel' hdvd''
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ hD₂'.ne' (by rw [← hmul', h0, mul_zero])
  have hq''_pos : 0 < q'' := Nat.pos_of_ne_zero fun h0 ↦ hD₂''.ne' (by rw [← hmul'', h0, mul_zero])
  have hq_dvd' : q' ∣ D₂' := ⟨D₁', by rw [← hmul', mul_comm]⟩
  have hq_dvd'' : q'' ∣ D₂'' := ⟨D₁'', by rw [← hmul'', mul_comm]⟩
  have hdvd_prod : D₁' * D₁'' ∣ D₂' * D₂'' := mul_dvd_mul hdvd' hdvd''
  have hdiv_prod : (D₂' * D₂'') / (D₁' * D₁'') = q' * q'' := by
    have hprod : (D₁' * D₁'') * (q' * q'') = D₂' * D₂'' := by
      calc (D₁' * D₁'') * (q' * q'') = (D₁' * q') * (D₁'' * q'') := by ring
        _ = D₂' * D₂'' := by rw [hmul', hmul'']
    rw [← hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hD₁' hD₁'')]
  have hcop_D₁ : Nat.Coprime D₁' D₁'' := (hcop.coprime_dvd_left hdvd').coprime_dvd_right hdvd''
  have hcop_q : Nat.Coprime q' q'' := (hcop.coprime_dvd_left hq_dvd').coprime_dvd_right hq_dvd''
  rw [kloostermanTilde_def, kloostermanTilde_def, kloostermanTilde_def,
    ite_eq_right (by simp [(Nat.mul_pos hD₁' hD₁'').ne', (Nat.mul_pos hD₂' hD₂'').ne', hdvd_prod]),
    ite_eq_right (by simp [hD₁'.ne', hD₂'.ne', hdvd']),
    ite_eq_right (by simp [hD₁''.ne', hD₂''.ne', hdvd'']), hdiv_prod]
  have hP₁ (C₁ : ℕ) : Nat.Coprime C₁ (D₁' * D₁'') ↔
      Nat.Coprime (C₁ % D₁') D₁' ∧ Nat.Coprime (C₁ % D₁'') D₁'' := by
    rw [Nat.coprime_mul_iff_right, Nat.Coprime, ← (Nat.mod_modEq C₁ D₁').gcd_eq,
      Nat.Coprime, ← (Nat.mod_modEq C₁ D₁'').gcd_eq]
  have hP₂ (C₂ : ℕ) : Nat.Coprime C₂ (q' * q'') ↔
      Nat.Coprime (C₂ % D₂') q' ∧ Nat.Coprime (C₂ % D₂'') q'' := by
    rw [Nat.coprime_mul_iff_right]
    have hm1 : C₂ % D₂' ≡ C₂ [MOD q'] := (Nat.mod_modEq C₂ D₂').of_dvd hq_dvd'
    have hm2 : C₂ % D₂'' ≡ C₂ [MOD q''] := (Nat.mod_modEq C₂ D₂'').of_dvd hq_dvd''
    rw [Nat.Coprime, ← hm1.gcd_eq, Nat.Coprime, ← hm2.gcd_eq]
  rw [sum_crt_range_filter hD₁' hD₁'' hcop_D₁
    (P₁ := (Nat.Coprime · D₁')) (P₂ := (Nat.Coprime · D₁'')) hP₁]
  simp_rw [sum_crt_range_filter hD₂' hD₂'' hcop
    (P₁ := (Nat.Coprime · q')) (P₂ := (Nat.Coprime · q'')) hP₂]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun C₁' hC₁' ↦ Finset.sum_congr rfl fun C₁'' hC₁'' ↦ ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun C₂' hC₂' ↦ Finset.sum_congr rfl fun C₂'' hC₂'' ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hC₁' hC₁'' hC₂' hC₂''
  let C₁ := (Nat.chineseRemainder hcop_D₁ C₁' C₁'').1
  let C₂ := (Nat.chineseRemainder hcop C₂' C₂'').1
  have hC₁_mod' : C₁ ≡ C₁' [MOD D₁'] := (Nat.chineseRemainder hcop_D₁ C₁' C₁'').2.1
  have hC₁_mod'' : C₁ ≡ C₁'' [MOD D₁''] := (Nat.chineseRemainder hcop_D₁ C₁' C₁'').2.2
  have hC₂_modD' : C₂ ≡ C₂' [MOD D₂'] := (Nat.chineseRemainder hcop C₂' C₂'').2.1
  have hC₂_modD'' : C₂ ≡ C₂'' [MOD D₂''] := (Nat.chineseRemainder hcop C₂' C₂'').2.2
  have hC₁_cop : Nat.Coprime C₁ (D₁' * D₁'') := (hP₁ C₁).mpr
    ⟨by rw [Eq.trans hC₁_mod' (Nat.mod_eq_of_lt hC₁'.1)]; exact hC₁'.2,
     by rw [Eq.trans hC₁_mod'' (Nat.mod_eq_of_lt hC₁''.1)]; exact hC₁''.2⟩
  have hC₂_cop : Nat.Coprime C₂ (q' * q'') := (hP₂ C₂).mpr
    ⟨by rw [Eq.trans hC₂_modD' (Nat.mod_eq_of_lt hC₂'.1)]; exact hC₂'.2,
     by rw [Eq.trans hC₂_modD'' (Nat.mod_eq_of_lt hC₂''.1)]; exact hC₂''.2⟩
  let w₁ := ZMod.val ((C₁ : ZMod (D₁' * D₁''))⁻¹)
  let w₁' := ZMod.val ((C₁' : ZMod D₁')⁻¹); let w₁'' := ZMod.val ((C₁'' : ZMod D₁'')⁻¹)
  let w₂ := ZMod.val ((C₂ : ZMod (q' * q''))⁻¹)
  let w₂' := ZMod.val ((C₂' : ZMod q')⁻¹); let w₂'' := ZMod.val ((C₂'' : ZMod q'')⁻¹)
  have hw₁' : w₁ ≡ w₁' [MOD D₁'] :=
    modInv_modEq_of_modEq hD₁' (Nat.mul_pos hD₁' hD₁'') (dvd_mul_right D₁' D₁'') hC₁_cop hC₁_mod'
  have hw₁'' : w₁ ≡ w₁'' [MOD D₁''] :=
    modInv_modEq_of_modEq hD₁'' (Nat.mul_pos hD₁' hD₁'') (dvd_mul_left D₁'' D₁') hC₁_cop hC₁_mod''
  have hw₂' : w₂ ≡ w₂' [MOD q'] :=
    modInv_modEq_of_modEq hq'_pos (Nat.mul_pos hq'_pos hq''_pos) (dvd_mul_right q' q'') hC₂_cop
      (hC₂_modD'.of_dvd hq_dvd')
  have hw₂'' : w₂ ≡ w₂'' [MOD q''] :=
    modInv_modEq_of_modEq hq''_pos (Nat.mul_pos hq'_pos hq''_pos) (dvd_mul_left q'' q') hC₂_cop
      (hC₂_modD''.of_dvd hq_dvd'')
  let Z : ℤ := n₂ * (w₁ : ℤ) * (C₂ : ℤ) + n₁ * (C₁ : ℤ)
  let Z₁ : ℤ := n₂ * (w₁' : ℤ) * (C₂' : ℤ) + n₁ * (C₁' : ℤ)
  let Z₂ : ℤ := n₂ * (w₁'' : ℤ) * (C₂'' : ℤ) + n₁ * (C₁'' : ℤ)
  have hZ1 : Z ≡ Z₁ [ZMOD (D₁' : ℤ)] := by
    have h1 := ((Int.natCast_modEq_iff.mpr hw₁').mul
      (Int.natCast_modEq_iff.mpr (hC₂_modD'.of_dvd hdvd'))).mul_left n₂
    simpa only [Z, Z₁, mul_assoc] using h1.add ((Int.natCast_modEq_iff.mpr hC₁_mod').mul_left n₁)
  have hZ2 : Z ≡ Z₂ [ZMOD (D₁'' : ℤ)] := by
    have h1 := ((Int.natCast_modEq_iff.mpr hw₁'').mul
      (Int.natCast_modEq_iff.mpr (hC₂_modD''.of_dvd hdvd''))).mul_left n₂
    simpa only [Z, Z₂, mul_assoc] using h1.add ((Int.natCast_modEq_iff.mpr hC₁_mod'').mul_left n₁)
  obtain ⟨kX, hkX⟩ := dvd_crt_linear_sub hcop_D₁ hu hZ1 hZ2
  obtain ⟨kY, hkY⟩ := dvd_crt_linear_sub hcop_q hv
    ((Int.natCast_modEq_iff.mpr hw₂').mul_left m₁) ((Int.natCast_modEq_iff.mpr hw₂'').mul_left m₁)
  have hkXr : (Z : ℝ) - (D₁'' : ℝ) * ((u₁ : ℝ) * (Z₁ : ℝ)) - (D₁' : ℝ) * ((u₂ : ℝ) * (Z₂ : ℝ)) =
      (D₁' : ℝ) * (D₁'' : ℝ) * (kX : ℝ) := by exact_mod_cast hkX
  have hkYr : ((m₁ * (w₂ : ℤ) : ℤ) : ℝ) - (q'' : ℝ) * ((v₁ : ℝ) * ((m₁ * (w₂' : ℤ) : ℤ) : ℝ)) -
        (q' : ℝ) * ((v₂ : ℝ) * ((m₁ * (w₂'' : ℤ) : ℤ) : ℝ)) =
      (q' : ℝ) * (q'' : ℝ) * (kY : ℝ) := by exact_mod_cast hkY
  have hD₁'r : (D₁' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁'.ne'
  have hD₁''r : (D₁'' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁''.ne'
  have hq'r : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
  have hq''r : (q'' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq''_pos.ne'
  rw [← eExp_add]
  have hphase : ((n₂ : ℝ) * ((w₁ : ℝ) * (C₂ : ℝ)) / ((D₁' * D₁'' : ℕ) : ℝ) +
        (m₁ : ℝ) * (w₂ : ℝ) / ((q' * q'' : ℕ) : ℝ) +
        (n₁ : ℝ) * (C₁ : ℝ) / ((D₁' * D₁'' : ℕ) : ℝ)) =
      (((u₁ * n₂ : ℤ) : ℝ) * ((w₁' : ℝ) * (C₂' : ℝ)) / (D₁' : ℝ) +
        ((v₁ * m₁ : ℤ) : ℝ) * (w₂' : ℝ) / (q' : ℝ) +
        ((u₁ * n₁ : ℤ) : ℝ) * (C₁' : ℝ) / (D₁' : ℝ) +
        (((u₂ * n₂ : ℤ) : ℝ) * ((w₁'' : ℝ) * (C₂'' : ℝ)) / (D₁'' : ℝ) +
          ((v₂ * m₁ : ℤ) : ℝ) * (w₂'' : ℝ) / (q'' : ℝ) +
          ((u₂ * n₁ : ℤ) : ℝ) * (C₁'' : ℝ) / (D₁'' : ℝ))) + ((kX + kY : ℤ) : ℝ) := by
    dsimp only [Z, Z₁, Z₂] at hkXr; push_cast at hkXr hkYr ⊢
    field_simp [hD₁'r, hD₁''r, hq'r, hq''r]
    linear_combination (q' : ℝ) * (q'' : ℝ) * hkXr + (D₁' : ℝ) * (D₁'' : ℝ) * hkYr
  change eExp ((n₂ : ℝ) * ((w₁ : ℝ) * (C₂ : ℝ)) / ((D₁' * D₁'' : ℕ) : ℝ) +
      (m₁ : ℝ) * (w₂ : ℝ) / ((q' * q'' : ℕ) : ℝ) +
      (n₁ : ℝ) * (C₁ : ℝ) / ((D₁' * D₁'' : ℕ) : ℝ)) = _
  rw [hphase, eExp_add, eExp_int_eq_one, mul_one]

private lemma primeFactorConst_mul_of_coprime {p q₁ q₂ : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime q₁ q₂) :
    (if p ∣ q₁ * q₂ then (3 : ℝ) else 1) =
      (if p ∣ q₁ then (3 : ℝ) else 1) * (if p ∣ q₂ then (3 : ℝ) else 1) := by
  by_cases d1 : p ∣ q₁ <;> by_cases d2 : p ∣ q₂
  · exact absurd hcop (Nat.not_coprime_of_dvd_of_dvd hp.one_lt d1 d2)
  all_goals simp [hp.dvd_mul, d1, d2]

private lemma norm_kloostermanTilde_le_three_pow_primeFactors
    {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hdvd : D₁ ∣ D₂) (n₁ n₂ m₁ : ℤ) :
    ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖ ≤
      (if 2 ∣ D₂ then 3 else 1) * (if 3 ∣ D₂ then 3 else 1) *
        (3 : ℝ) ^ D₂.primeFactors.card * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) := by
  classical
  induction D₂ using Nat.recOnPrimeCoprime generalizing D₁ n₁ n₂ m₁ with
  | zero => omega
  | prime_pow p k hp =>
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain rfl : D₁ = 1 := Nat.eq_one_of_dvd_one hdvd
      have hb := norm_kloostermanTilde_one_left_le n₁ n₂ m₁ zero_lt_one
      have hg1 : larsenGcdFactor n₁ n₂ m₁ 1 1 = 1 := by simp [larsenGcdFactor_def]
      simpa [pow_zero, Nat.primeFactors_one, hg1, (by decide : ¬ 2 ∣ 1),
        (by decide : ¬ 3 ∣ 1)] using hb
    · obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      rw [Nat.primeFactors_prime_pow hk0 hp, Finset.card_singleton, pow_one]
      have hpp := norm_kloostermanTilde_prime_pow_le hp hjk (Nat.one_le_iff_ne_zero.mpr hk0)
        n₁ n₂ m₁
      have hc_eq : (if 2 ∣ p ^ k then (3 : ℝ) else 1) *
            (if 3 ∣ p ^ k then (3 : ℝ) else 1) * 3 = (if p ≤ 3 then (9 : ℝ) else 3) := by
        rcases eq_or_ne p 2 with rfl | hp2
        · have hd3 : ¬ 3 ∣ 2 ^ k := fun h ↦
            absurd ((Nat.prime_dvd_prime_iff_eq (by decide) Nat.prime_two).mp
              ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)) (by decide)
          simp [dvd_pow_self 2 hk0, hd3]; norm_num
        · rcases eq_or_ne p 3 with rfl | hp3
          · have hd2 : ¬ 2 ∣ 3 ^ k := fun h ↦
              absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (by decide)).mp
                (Nat.prime_two.dvd_of_dvd_pow h)) (by decide)
            simp [hd2, dvd_pow_self 3 hk0]; norm_num
          · have hp_gt3 : ¬ p ≤ 3 := by have := hp.two_le; omega
            have hd2 : ¬ 2 ∣ p ^ k := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
              (Nat.prime_two.dvd_of_dvd_pow h)).symm
            have hd3 : ¬ 3 ∣ p ^ k := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
              ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)).symm
            simp [hd2, hd3, hp_gt3]
      rwa [hc_eq]
  | coprime D₂' D₂'' h1' h1'' hcop ih' ih'' =>
    let D₁' := Nat.gcd D₁ D₂'; let D₁'' := Nat.gcd D₁ D₂''
    have hD₁_mul : D₁' * D₁'' = D₁ := (hcop.gcd_mul D₁).symm.trans (Nat.gcd_eq_left hdvd)
    have hD₁'_pos : 0 < D₁' := Nat.gcd_pos_of_pos_left _ hD₁
    have hD₁''_pos : 0 < D₁'' := Nat.gcd_pos_of_pos_left _ hD₁
    have hdvd' : D₁' ∣ D₂' := Nat.gcd_dvd_right _ _
    have hdvd'' : D₁'' ∣ D₂'' := Nat.gcd_dvd_right _ _
    have hD₂'_pos : 0 < D₂' := by omega
    have hD₂''_pos : 0 < D₂'' := by omega
    have hcop_D₁ : Nat.Coprime D₁' D₁'' := (hcop.coprime_dvd_left hdvd').coprime_dvd_right hdvd''
    have hq_dvd' : D₂' / D₁' ∣ D₂' := ⟨D₁', by rw [mul_comm, Nat.mul_div_cancel' hdvd']⟩
    have hq_dvd'' : D₂'' / D₁'' ∣ D₂'' := ⟨D₁'', by rw [mul_comm, Nat.mul_div_cancel' hdvd'']⟩
    have hcop_q : Nat.Coprime (D₂' / D₁') (D₂'' / D₁'') :=
      (hcop.coprime_dvd_left hq_dvd').coprime_dvd_right hq_dvd''
    obtain ⟨u₁, u₂, hu⟩ : ∃ u₁ u₂ : ℤ, (D₁'' : ℤ) * u₁ + (D₁' : ℤ) * u₂ = 1 :=
      ⟨Nat.gcdA D₁'' D₁', Nat.gcdB D₁'' D₁', by
        have h := Nat.gcd_eq_gcd_ab D₁'' D₁'; rw [hcop_D₁.symm, Nat.cast_one] at h; exact h.symm⟩
    obtain ⟨v₁, v₂, hv⟩ :
        ∃ v₁ v₂ : ℤ, ((D₂'' / D₁'' : ℕ) : ℤ) * v₁ + ((D₂' / D₁' : ℕ) : ℤ) * v₂ = 1 :=
      ⟨Nat.gcdA (D₂'' / D₁'') (D₂' / D₁'), Nat.gcdB (D₂'' / D₁'') (D₂' / D₁'), by
        have h := Nat.gcd_eq_gcd_ab (D₂'' / D₁'') (D₂' / D₁')
        rw [hcop_q.symm, Nat.cast_one] at h; exact h.symm⟩
    rw [← hD₁_mul, kloostermanTilde_mul_of_coprime hD₁'_pos hD₂'_pos hdvd' hD₁''_pos hD₂''_pos
      hdvd'' hcop hu hv n₁ n₂ m₁, norm_mul,
      ← larsenGcdFactor_mul_of_coprime hD₁'_pos hD₁''_pos hdvd' hdvd'' hcop hu hv]
    have hprod := mul_le_mul (ih' hD₁'_pos hD₂'_pos hdvd' (u₁ * n₁) (u₁ * n₂) (v₁ * m₁))
      (ih'' hD₁''_pos hD₂''_pos hdvd'' (u₂ * n₁) (u₂ * n₂) (v₂ * m₁)) (norm_nonneg _)
      (by positivity)
    rw [primeFactorConst_mul_of_coprime Nat.prime_two hcop,
      primeFactorConst_mul_of_coprime (by decide : Nat.Prime 3) hcop,
      hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      pow_add, Nat.cast_mul]
    exact hprod.trans_eq (by ring)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (ε : ℝ) :
    (∏ i ∈ s, f i) ^ ε = ∏ i ∈ s, f i ^ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma three_pow_primeFactors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (3 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  classical
  let P : ℕ := ⌈(3 : ℝ) ^ (1 / ε)⌉₊ + 1
  refine ⟨(3 : ℝ) ^ P, by positivity, fun n hn ↦ ?_⟩
  let S := n.primeFactors.filter (· < P); let T := n.primeFactors.filter (fun p ↦ ¬ p < P)
  have hcard : n.primeFactors.card = S.card + T.card :=
    (Finset.card_filter_add_card_filter_not (s := n.primeFactors) (· < P)).symm
  have hS_le : S.card ≤ P :=
    (Finset.card_le_card (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans_eq
      (Finset.card_range P)
  have hS_pow : (3 : ℝ) ^ S.card ≤ (3 : ℝ) ^ P := pow_le_pow_right₀ (by norm_num) hS_le
  have hT_pow : (3 : ℝ) ^ T.card ≤ (n : ℝ) ^ ε := by
    have h3_le_p : ∀ p ∈ T, (3 : ℝ) ≤ (p : ℝ) ^ ε := fun p hp ↦ by
      have hpP : P ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
      have hbase : (3 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans ((by exact_mod_cast le_trans (Nat.le_succ _) hpP))
      calc (3 : ℝ) = ((3 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hbase hε.le
    have hprod_dvd : (∏ p ∈ T, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset T n.primeFactors id
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    have hprod_le : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hn hprod_dvd
    calc (3 : ℝ) ^ T.card = ∏ _p ∈ T, (3 : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ T, (p : ℝ) ^ ε := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) h3_le_p
      _ = (∏ p ∈ T, (p : ℝ)) ^ ε :=
          (finset_prod_rpow_nonneg T (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p) ε).symm
      _ = ((∏ p ∈ T, p : ℕ) : ℝ) ^ ε := by rw [Nat.cast_prod]
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hprod_le hε.le
  rw [hcard, pow_add]; exact mul_le_mul hS_pow hT_pow (by positivity) (by positivity)

/-- **Larsen's $\mathrm{GL}_3$ Kloosterman sum bound** (M. Larsen, Appendix, Theorem 1, in D. Bump,
S. Friedberg, and D. Goldfeld, *Poincaré series and Kloosterman sums for $\mathrm{SL}(3,
\mathbb{Z})$*, *Acta Arith.* **50** (1988), 31–89): for every $\varepsilon > 0$ there exists
$C > 0$ such that for all positive integers $D_1 \mid D_2$ and all nonzero integers
$n_1, n_2, m_1 \in \mathbb{Z}$,
$|\widetilde{S}(n_1, n_2, m_1; D_1, D_2)| \le
C \gcd(\gcd(|m_1|, D_2/D_1) D_1^2, \gcd(|n_1|, |n_2|, D_1) D_2) (D_1 D_2)^\varepsilon$. -/
theorem larsen_gl3_kloosterman_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (D₁ D₂ : ℕ) (n₁ n₂ m₁ : ℤ),
      0 < D₁ → 0 < D₂ → D₁ ∣ D₂ → n₁ ≠ 0 → n₂ ≠ 0 → m₁ ≠ 0 →
      ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖ ≤
        C * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) * ((D₁ * D₂ : ℕ) : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ := three_pow_primeFactors_le_rpow hε
  refine ⟨9 * C₀, by positivity, fun D₁ D₂ n₁ n₂ m₁ hD₁ hD₂ hdvd _ _ _ ↦ ?_⟩
  have hmain := norm_kloostermanTilde_le_three_pow_primeFactors hD₁ hD₂ hdvd n₁ n₂ m₁
  have hc9 : (if 2 ∣ D₂ then (3 : ℝ) else 1) * (if 3 ∣ D₂ then (3 : ℝ) else 1) ≤ 9 := by
    split_ifs <;> norm_num
  have h3pow := hC₀_bd D₂ hD₂
  have hD₂_le : (D₂ : ℝ) ^ ε ≤ ((D₁ * D₂ : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg D₂)
      (by exact_mod_cast Nat.le_mul_of_pos_left D₂ hD₁) hε.le
  calc ‖kloostermanTilde n₁ n₂ m₁ D₁ D₂‖
      ≤ 9 * (3 : ℝ) ^ D₂.primeFactors.card * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) :=
        hmain.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc9 (by positivity)) (Nat.cast_nonneg _))
    _ ≤ 9 * (C₀ * (D₂ : ℝ) ^ ε) * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3pow (by norm_num))
          (Nat.cast_nonneg _)
    _ = (9 * C₀) * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) * (D₂ : ℝ) ^ ε := by ring
    _ ≤ (9 * C₀) * (larsenGcdFactor n₁ n₂ m₁ D₁ D₂ : ℝ) * ((D₁ * D₂ : ℕ) : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hD₂_le (by positivity)

/-- Uniform pointwise Larsen bound `AutomorphicForm.SatisfiesLarsenKloostermanBoundAt` for any
$\varepsilon > 0$, deduced from `AutomorphicForm.larsen_gl3_kloosterman_bound`. -/
theorem satisfiesLarsenKloostermanBoundAt_of_larsen {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (D₁ D₂ : ℕ) (n₁ n₂ m₁ : ℤ),
      0 < D₁ → 0 < D₂ → D₁ ∣ D₂ → n₁ ≠ 0 → n₂ ≠ 0 → m₁ ≠ 0 →
      SatisfiesLarsenKloostermanBoundAt ε C n₁ n₂ m₁ D₁ D₂ := by
  obtain ⟨C, hC_pos, hbd⟩ := larsen_gl3_kloosterman_bound ε hε
  exact ⟨C, fun D₁ D₂ n₁ n₂ m₁ hD₁ hD₂ hdvd hn₁ hn₂ hm₁ ↦
    ⟨hC_pos, hbd D₁ D₂ n₁ n₂ m₁ hD₁ hD₂ hdvd hn₁ hn₂ hm₁⟩⟩

/-- Unconditional verification of Larsen's bound at $D_1 = 1$ with constant $C = 1$ and any
$\varepsilon \ge 0$. -/
theorem satisfiesLarsenKloostermanBoundAt_one_left {ε : ℝ} (hε : 0 ≤ ε)
    (n₁ n₂ m₁ : ℤ) {D₂ : ℕ} (hD₂ : 0 < D₂) :
    SatisfiesLarsenKloostermanBoundAt ε 1 n₁ n₂ m₁ 1 D₂ := by
  refine ⟨zero_lt_one, ?_⟩
  have hg : larsenGcdFactor n₁ n₂ m₁ 1 D₂ = Nat.gcd m₁.natAbs D₂ := by
    simp only [larsenGcdFactor_def, Nat.div_one, one_pow, mul_one, Nat.gcd_one_right, one_mul]
    exact Nat.gcd_eq_left (Nat.gcd_dvd_right m₁.natAbs D₂)
  rw [hg, one_mul, one_mul]
  have h1 : (1 : ℝ) ≤ (D₂ : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hD₂) hε
  calc ‖kloostermanTilde n₁ n₂ m₁ 1 D₂‖
      ≤ (Nat.gcd m₁.natAbs D₂ : ℝ) := norm_kloostermanTilde_one_left_le n₁ n₂ m₁ hD₂
    _ = (Nat.gcd m₁.natAbs D₂ : ℝ) * 1 := (mul_one _).symm
    _ ≤ (Nat.gcd m₁.natAbs D₂ : ℝ) * (D₂ : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- Unconditional verification of Larsen's bound on the diagonal $D_1 = D_2 = D$ with constant
$C = 1$ and any $\varepsilon \ge 0$. -/
theorem satisfiesLarsenKloostermanBoundAt_self {ε : ℝ} (hε : 0 ≤ ε)
    (n₁ n₂ m₁ : ℤ) {D : ℕ} (hD : 0 < D) :
    SatisfiesLarsenKloostermanBoundAt ε 1 n₁ n₂ m₁ D D := by
  refine ⟨zero_lt_one, ?_⟩
  have hg : larsenGcdFactor n₁ n₂ m₁ D D = Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D * D := by
    rw [larsenGcdFactor_def, Nat.div_self hD, Nat.gcd_one_right, one_mul, sq]
    exact Nat.gcd_eq_right (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ D) D)
  rw [hg, one_mul]
  have h1 : (1 : ℝ) ≤ ((D * D : ℕ) : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hD hD) hε
  calc ‖kloostermanTilde n₁ n₂ m₁ D D‖
      ≤ (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D * D : ℕ) :=
        norm_kloostermanTilde_self_le n₁ n₂ m₁ hD
    _ = (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D * D : ℕ) * 1 := (mul_one _).symm
    _ ≤ (Nat.gcd (Nat.gcd n₁.natAbs n₂.natAbs) D * D : ℕ) * ((D * D : ℕ) : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- Unit witness: $\widetilde{S}(1, 1, 1; 1, 1) = 1$. -/
theorem kloostermanTilde_one_one : kloostermanTilde 1 1 1 1 1 = 1 := by
  rw [kloostermanTilde_one_left 1 1 1 zero_lt_one, Int.kloostermanSum_eq_sum]; simp

/-- Non-trivial sign witness: $\widetilde{S}(1, 1, 1; 1, 2) = -1$. -/
theorem kloostermanTilde_one_two : kloostermanTilde 1 1 1 1 2 = -1 := by
  rw [kloostermanTilde_one_left 1 1 1 (by decide : 0 < 2)]
  have h := Int.kloostermanSum_zero_right_prime_pow_eq Nat.prime_two le_rfl (1 : ℤ)
  simpa using h

/-- Sharpness witness for `AutomorphicForm.SatisfiesLarsenKloostermanBoundAt`: constant $C = 1/2$
fails at $(1, 1, 1; 1, 1)$ for every exponent $\varepsilon \in \mathbb{R}$. -/
theorem not_satisfiesLarsenKloostermanBoundAt_half (ε : ℝ) :
    ¬ SatisfiesLarsenKloostermanBoundAt ε (1 / 2) 1 1 1 1 1 := by
  rw [satisfiesLarsenKloostermanBoundAt_iff, kloostermanTilde_one_one]
  have hg : larsenGcdFactor 1 1 1 1 1 = 1 := by decide
  rw [hg]; norm_num

/-- Constant sharpness for `AutomorphicForm.larsen_gl3_kloosterman_bound`: no constant $C \le 1/2$
satisfies the bound uniformly, even at $(D_1, D_2) = (1, 1)$ and $(n_1, n_2, m_1) = (1, 1, 1)$. -/
theorem not_larsen_gl3_kloosterman_bound_half (ε : ℝ) :
    ¬ (‖kloostermanTilde 1 1 1 1 1‖ ≤ (1 / 2 : ℝ) * (larsenGcdFactor 1 1 1 1 1 : ℝ) *
      ((1 * 1 : ℕ) : ℝ) ^ ε) :=
  fun h ↦ not_satisfiesLarsenKloostermanBoundAt_half ε ⟨by norm_num, h⟩

end KloostermanTildeSection

/-! ### 3. Long-Weyl Congruence $\mathrm{GL}_3$ Kloosterman Sum and BBM Bounds -/
section KloostermanLongSection

/-- Explicit first Bézout witness $Y$ for $\gcd(B, C, D) = 1$. -/
def bezoutY (B C D : ℕ) : ℤ := Nat.gcdA (Nat.gcd B C) D * Nat.gcdA B C

/-- Unfolding formula for `AutomorphicForm.bezoutY`. -/
lemma bezoutY_def (B C D : ℕ) : bezoutY B C D = Nat.gcdA (Nat.gcd B C) D * Nat.gcdA B C := rfl

/-- Explicit second Bézout witness $Z$ for $\gcd(B, C, D) = 1$. -/
def bezoutZ (B C D : ℕ) : ℤ := Nat.gcdA (Nat.gcd B C) D * Nat.gcdB B C

/-- Unfolding formula for `AutomorphicForm.bezoutZ`. -/
lemma bezoutZ_def (B C D : ℕ) : bezoutZ B C D = Nat.gcdA (Nat.gcd B C) D * Nat.gcdB B C := rfl

/-- Whenever $\gcd(\gcd(B, C), D) = 1$, `bezoutY` and `bezoutZ` satisfy
$Y B + Z C \equiv 1 \pmod{D}$. -/
theorem bezoutY_mul_add_bezoutZ_mul_modEq {B C D : ℕ} (h : Nat.gcd (Nat.gcd B C) D = 1) :
    bezoutY B C D * (B : ℤ) + bezoutZ B C D * (C : ℤ) ≡ 1 [ZMOD (D : ℤ)] := by
  rw [Int.modEq_iff_dvd, bezoutY_def, bezoutZ_def]
  have h1 := Nat.gcd_eq_gcd_ab B C; have h2 := Nat.gcd_eq_gcd_ab (Nat.gcd B C) D
  rw [h, Nat.cast_one] at h2
  exact ⟨Nat.gcdB (Nat.gcd B C) D, by linear_combination h2 + Nat.gcdA (Nat.gcd B C) D * h1⟩

/-- Long-Weyl congruence $\mathrm{GL}_3$ Kloosterman sum $S^{(N)}(n_1, n_2, m_1, m_2; D_1, D_2)$
for $N \mid D_1, D_2$ (zero outside $0 < D_1, 0 < D_2, N \mid D_1, N \mid D_2$). -/
noncomputable def kloostermanLong (N : ℕ) (n₁ n₂ m₁ m₂ : ℤ) (D₁ D₂ : ℕ) : ℂ :=
  if D₁ = 0 ∨ D₂ = 0 ∨ ¬ N ∣ D₁ ∨ ¬ N ∣ D₂ then 0
  else ∑ B₁ ∈ (Finset.range D₁).filter (fun B₁ ↦ N ∣ B₁),
    ∑ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.gcd (Nat.gcd B₁ C₁) D₁ = 1),
      ∑ B₂ ∈ Finset.range D₂, ∑ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦
        Nat.gcd (Nat.gcd B₂ C₂) D₂ = 1 ∧ (D₁ : ℤ) * (C₂ : ℤ) + (B₁ : ℤ) * (B₂ : ℤ) +
          (D₂ : ℤ) * (C₁ : ℤ) ≡ 0 [ZMOD ((D₁ * D₂ : ℕ) : ℤ)]),
        eExp (((n₁ * (B₁ : ℤ) + m₁ * (bezoutY B₁ C₁ D₁ * (D₂ : ℤ) -
            bezoutZ B₁ C₁ D₁ * (B₂ : ℤ)) : ℤ) : ℝ) / (D₁ : ℝ) +
          ((n₂ * (B₂ : ℤ) + m₂ * (bezoutY B₂ C₂ D₂ * (D₁ : ℤ) -
            bezoutZ B₂ C₂ D₂ * (B₁ : ℤ)) : ℤ) : ℝ) / (D₂ : ℝ))

/-- Unfolding formula for `AutomorphicForm.kloostermanLong`. -/
lemma kloostermanLong_def (N : ℕ) (n₁ n₂ m₁ m₂ : ℤ) (D₁ D₂ : ℕ) :
    kloostermanLong N n₁ n₂ m₁ m₂ D₁ D₂ = if D₁ = 0 ∨ D₂ = 0 ∨ ¬ N ∣ D₁ ∨ ¬ N ∣ D₂ then 0
      else ∑ B₁ ∈ (Finset.range D₁).filter (fun B₁ ↦ N ∣ B₁),
        ∑ C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.gcd (Nat.gcd B₁ C₁) D₁ = 1),
          ∑ B₂ ∈ Finset.range D₂, ∑ C₂ ∈ (Finset.range D₂).filter (fun C₂ ↦
            Nat.gcd (Nat.gcd B₂ C₂) D₂ = 1 ∧ (D₁ : ℤ) * (C₂ : ℤ) + (B₁ : ℤ) * (B₂ : ℤ) +
              (D₂ : ℤ) * (C₁ : ℤ) ≡ 0 [ZMOD ((D₁ * D₂ : ℕ) : ℤ)]),
            eExp (((n₁ * (B₁ : ℤ) + m₁ * (bezoutY B₁ C₁ D₁ * (D₂ : ℤ) -
                bezoutZ B₁ C₁ D₁ * (B₂ : ℤ)) : ℤ) : ℝ) / (D₁ : ℝ) +
              ((n₂ * (B₂ : ℤ) + m₂ * (bezoutY B₂ C₂ D₂ * (D₁ : ℤ) -
                bezoutZ B₂ C₂ D₂ * (B₁ : ℤ)) : ℤ) : ℝ) / (D₂ : ℝ)) := rfl

private lemma dvd_bezout_diff {D₁ D₂ : ℕ} {B₁ C₁ B₂ C₂ Y₁ Z₁ Y₁' Z₁' : ℤ}
    (hcong : (D₁ : ℤ) * C₂ + B₁ * B₂ + (D₂ : ℤ) * C₁ ≡ 0 [ZMOD ((D₁ * D₂ : ℕ) : ℤ)])
    (h1 : Y₁ * B₁ + Z₁ * C₁ ≡ 1 [ZMOD (D₁ : ℤ)])
    (h1' : Y₁' * B₁ + Z₁' * C₁ ≡ 1 [ZMOD (D₁ : ℤ)]) :
    (D₁ : ℤ) ∣ (Y₁ * (D₂ : ℤ) - Z₁ * B₂) - (Y₁' * (D₂ : ℤ) - Z₁' * B₂) := by
  rw [Int.modEq_zero_iff_dvd] at hcong; rcases hcong with ⟨q, hq⟩
  rw [Int.modEq_iff_dvd] at h1 h1'; rcases h1 with ⟨s, hs⟩; rcases h1' with ⟨s', hs'⟩
  have hr : (Y₁ - Y₁') * B₁ + (Z₁ - Z₁') * C₁ = (D₁ : ℤ) * (s' - s) := by
    linear_combination hs' - hs
  refine ⟨Y₁ * ((s' - s) * (D₂ : ℤ) - (Z₁ - Z₁') * (D₂ : ℤ) * q + (Z₁ - Z₁') * C₂) +
      Z₁ * ((Y₁ - Y₁') * (D₂ : ℤ) * q - (s' - s) * B₂ - (Y₁ - Y₁') * C₂) +
      s * ((Y₁ - Y₁') * (D₂ : ℤ) - (Z₁ - Z₁') * B₂), ?_⟩
  push_cast at hq; linear_combination ((Y₁ - Y₁') * (D₂ : ℤ) - (Z₁ - Z₁') * B₂) * hs +
    (Y₁ * (D₂ : ℤ) - Z₁ * B₂) * hr + (Z₁ * (Y₁ - Y₁') - Y₁ * (Z₁ - Z₁')) * hq

/-- Well-definedness of the phase in `AutomorphicForm.kloostermanLong`: on every valid tuple
$(B_1, C_1, B_2, C_2)$ satisfying $D_1 C_2 + B_1 B_2 + D_2 C_1 \equiv 0 \pmod{D_1 D_2}$, the
exponential summand is independent of the Bézout witnesses $(Y_j, Z_j)$ satisfying
$Y_j B_j + Z_j C_j \equiv 1 \pmod{D_j}$. -/
theorem bezout_kloostermanLong_wellDefined {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {n₁ n₂ m₁ m₂ B₁ C₁ B₂ C₂ Y₁ Z₁ Y₁' Z₁' Y₂ Z₂ Y₂' Z₂' : ℤ}
    (hcong : (D₁ : ℤ) * C₂ + B₁ * B₂ + (D₂ : ℤ) * C₁ ≡ 0 [ZMOD ((D₁ * D₂ : ℕ) : ℤ)])
    (h1 : Y₁ * B₁ + Z₁ * C₁ ≡ 1 [ZMOD (D₁ : ℤ)]) (h1' : Y₁' * B₁ + Z₁' * C₁ ≡ 1 [ZMOD (D₁ : ℤ)])
    (h2 : Y₂ * B₂ + Z₂ * C₂ ≡ 1 [ZMOD (D₂ : ℤ)]) (h2' : Y₂' * B₂ + Z₂' * C₂ ≡ 1 [ZMOD (D₂ : ℤ)]) :
    eExp (((n₁ * B₁ + m₁ * (Y₁ * (D₂ : ℤ) - Z₁ * B₂) : ℤ) : ℝ) / (D₁ : ℝ) +
        ((n₂ * B₂ + m₂ * (Y₂ * (D₁ : ℤ) - Z₂ * B₁) : ℤ) : ℝ) / (D₂ : ℝ)) =
      eExp (((n₁ * B₁ + m₁ * (Y₁' * (D₂ : ℤ) - Z₁' * B₂) : ℤ) : ℝ) / (D₁ : ℝ) +
        ((n₂ * B₂ + m₂ * (Y₂' * (D₁ : ℤ) - Z₂' * B₁) : ℤ) : ℝ) / (D₂ : ℝ)) := by
  obtain ⟨k₁, hk₁⟩ := dvd_bezout_diff hcong h1 h1'
  have hcong' : (D₂ : ℤ) * C₁ + B₂ * B₁ + (D₁ : ℤ) * C₂ ≡ 0 [ZMOD ((D₂ * D₁ : ℕ) : ℤ)] := by
    rw [mul_comm D₂ D₁]; convert hcong using 1; ring
  obtain ⟨k₂, hk₂⟩ := dvd_bezout_diff hcong' h2 h2'
  have hD₁r : (D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁.ne'
  have hD₂r : (D₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₂.ne'
  have hk₁r : ((Y₁ * (D₂ : ℤ) - Z₁ * B₂ : ℤ) : ℝ) - ((Y₁' * (D₂ : ℤ) - Z₁' * B₂ : ℤ) : ℝ) =
      (D₁ : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂r : ((Y₂ * (D₁ : ℤ) - Z₂ * B₁ : ℤ) : ℝ) - ((Y₂' * (D₁ : ℤ) - Z₂' * B₁ : ℤ) : ℝ) =
      (D₂ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
  have hdiff : (((n₁ * B₁ + m₁ * (Y₁ * (D₂ : ℤ) - Z₁ * B₂) : ℤ) : ℝ) / (D₁ : ℝ) +
        ((n₂ * B₂ + m₂ * (Y₂ * (D₁ : ℤ) - Z₂ * B₁) : ℤ) : ℝ) / (D₂ : ℝ)) =
      (((n₁ * B₁ + m₁ * (Y₁' * (D₂ : ℤ) - Z₁' * B₂) : ℤ) : ℝ) / (D₁ : ℝ) +
        ((n₂ * B₂ + m₂ * (Y₂' * (D₁ : ℤ) - Z₂' * B₁) : ℤ) : ℝ) / (D₂ : ℝ)) +
        ((m₁ * k₁ + m₂ * k₂ : ℤ) : ℝ) := by
    push_cast at hk₁r hk₂r ⊢; field_simp [hD₁r, hD₂r]
    linear_combination (m₁ : ℝ) * (D₂ : ℝ) * hk₁r + (m₂ : ℝ) * (D₁ : ℝ) * hk₂r
  rw [hdiff, eExp_add, eExp_int_eq_one, mul_one]

/-- Base-case evaluation: $S^{(1)}(n_1, n_2, m_1, m_2; 1, 1) = 1$ for all $n_1, n_2, m_1, m_2$. -/
@[simp, grind =]
theorem kloostermanLong_one_one (n₁ n₂ m₁ m₂ : ℤ) :
    kloostermanLong 1 n₁ n₂ m₁ m₂ 1 1 = 1 := by
  rw [kloostermanLong_def]; simp only [Int.modEq_zero_iff_dvd]; simp [← Int.cast_add]

/-- Trivial bound $|S^{(N)}(n_1, n_2, m_1, m_2; D_1, D_2)| \le D_1^2 D_2^2$. -/
theorem norm_kloostermanLong_le (N : ℕ) (n₁ n₂ m₁ m₂ : ℤ) (D₁ D₂ : ℕ) :
    ‖kloostermanLong N n₁ n₂ m₁ m₂ D₁ D₂‖ ≤ (D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2 := by
  rw [kloostermanLong_def]; split_ifs
  · simp only [norm_zero]; positivity
  · have hcf : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
        ((s.filter p).card : ℝ) ≤ (s.card : ℝ) := fun s p _ ↦ by
      exact_mod_cast Finset.card_filter_le s p
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _B₁ ∈ (Finset.range D₁).filter (fun B₁ ↦ N ∣ B₁),
            ((D₁ : ℝ) * (D₂ : ℝ) ^ 2) := Finset.sum_le_sum fun B₁ _ ↦
          (norm_sum_le _ _).trans <| by
            calc _ ≤ ∑ _C₁ ∈ (Finset.range D₁).filter (fun C₁ ↦ Nat.gcd (Nat.gcd B₁ C₁) D₁ = 1),
                    (D₂ : ℝ) ^ 2 := Finset.sum_le_sum fun C₁ _ ↦
                  (norm_sum_le _ _).trans <| by
                    calc _ ≤ ∑ _B₂ ∈ Finset.range D₂, (D₂ : ℝ) := Finset.sum_le_sum fun B₂ _ ↦
                          (norm_sum_le _ _).trans <| by
                            simp only [norm_eExp, Finset.sum_const, nsmul_eq_mul, mul_one]
                            exact (hcf (Finset.range D₂) _).trans_eq (by simp)
                      _ = (D₂ : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range,
                          nsmul_eq_mul, sq]
              _ = (((Finset.range D₁).filter _).card : ℝ) * (D₂ : ℝ) ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (D₁ : ℝ) * (D₂ : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right ((hcf (Finset.range D₁) _).trans_eq (by simp))
                    (by positivity)
      _ = (((Finset.range D₁).filter _).card : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D₁ : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ((hcf (Finset.range D₁) _).trans_eq (by simp)) (by positivity)
      _ = (D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2 := by ring

/-- Unconditional base-case verification of the BBM pointwise inequality at $N = D_1 = D_2 = 1$
with constant $C = 1$. -/
theorem bbm_pointwise_one_one (ε : ℝ) (n₁ n₂ m₁ m₂ : ℤ) :
    ‖kloostermanLong 1 n₁ n₂ m₁ m₂ 1 1‖ ≤ 1 * ((1 * 1 : ℕ) : ℝ) ^ (1 / 2 + ε) *
      ((Nat.gcd 1 1 * Nat.gcd (n₁ * m₁).natAbs (Nat.lcm 1 1) *
        Nat.gcd (n₂ * m₂).natAbs (Nat.lcm 1 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  simp

/-- Non-tautology sharpness witness for the BBM pointwise bound: $C = 1/2$ fails at
$N = D_1 = D_2 = 1$ for every exponent $\varepsilon \in \mathbb{R}$. -/
theorem not_bbm_pointwise_half_one_one (ε : ℝ) (n₁ n₂ m₁ m₂ : ℤ) :
    ¬ (‖kloostermanLong 1 n₁ n₂ m₁ m₂ 1 1‖ ≤ (1 / 2 : ℝ) * ((1 * 1 : ℕ) : ℝ) ^ (1 / 2 + ε) *
      ((Nat.gcd 1 1 * Nat.gcd (n₁ * m₁).natAbs (Nat.lcm 1 1) *
        Nat.gcd (n₂ * m₂).natAbs (Nat.lcm 1 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
  simp; norm_num

end KloostermanLongSection

end AutomorphicForm
