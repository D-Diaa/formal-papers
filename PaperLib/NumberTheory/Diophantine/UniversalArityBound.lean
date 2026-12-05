module

public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import PaperLib.NumberTheory.Diophantine.DPRM
public import PaperLib.NumberTheory.Diophantine.KroneckerMasking
public import PaperLib.NumberTheory.Diophantine.RelationCombining

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.Tactic

/-!
# Universal Fixed-Arity Diophantine Compression over `ℕ` and `ℤ`

Unconditional universal fixed-arity polynomial compression of existential Diophantine equations and
computably enumerable predicates over `ℕ` and `ℤ`, together with fixed-arity undecidability
corollaries for Hilbert's Tenth Problem.

## Main declarations

- **Part 1 (`expArity = 13`)**: `UniversalArityBound.expArity`, `UniversalArityBound.expKernelPoly`,
  `UniversalArityBound.exists_eval_expKernelPoly_eq_zero_iff`.
- **Part 2 (`kummerArity = 47`)**: `UniversalArityBound.choose_eq_div_pow_mod_of_two_pow_lt`,
  `UniversalArityBound.dvd_two_pow_iff_odd_choose_two_mul_sub_one`,
  `UniversalArityBound.odd_choose_iff_odd_choose_double_succ`, `UniversalArityBound.kummerArity`,
  `UniversalArityBound.kummerKernelPoly`,
  `UniversalArityBound.exists_eval_kummerKernelPoly_eq_zero_iff`.
- **Part 3 (`universalNatArity = 52`)**: `UniversalArityBound.padPoly`,
  `UniversalArityBound.universalNatArity`, `UniversalArityBound.compressNatPoly`,
  `UniversalArityBound.exists_eval_compressNatPoly_eq_zero_iff`,
  `UniversalArityBound.exists_fixedArity_nat_of_rePred`,
  `UniversalArityBound.rePred_iff_exists_fixedArity_nat`.
- **Part 4 (`universalIntNonzeroArity = 210`, `universalIntArity = 211`)**:
  `UniversalArityBound.combineEqSquaresNonnegNonzeroPoly`,
  `UniversalArityBound.exists_int_nonzero_of_poly_squares_nonneg`,
  `UniversalArityBound.combineEqSquaresNonnegPoly`,
  `UniversalArityBound.exists_int_of_poly_squares_nonneg`,
  `UniversalArityBound.elimLastNonzeroPoly`,
  `UniversalArityBound.exists_eval_elimLastNonzeroPoly_eq_zero_iff`,
  `UniversalArityBound.universalIntNonzeroArity`, `UniversalArityBound.universalIntArity`,
  `UniversalArityBound.compressIntNonzeroPoly`, `UniversalArityBound.compressIntPoly`,
  `UniversalArityBound.rePred_iff_exists_fixedArity_int_nonzero`,
  `UniversalArityBound.rePred_iff_exists_fixedArity_int`.
- **Part 5 (Undecidability & Sharpness)**: `UniversalArityBound.specializeParam`,
  `UniversalArityBound.computable_specializeParam_nat`,
  `UniversalArityBound.not_computablePred_exists_eval_fin_nat_universal`,
  `UniversalArityBound.not_computablePred_exists_eval_fin_int_nonzero_universal`,
  `UniversalArityBound.not_computablePred_exists_eval_fin_int_universal`,
  `UniversalArityBound.not_exists_fixedArity_nat_diagonalHaltingCompl`,
  `UniversalArityBound.not_exists_fixedArity_int_diagonalHaltingCompl`.

## References

- M. Davis, H. Putnam, and J. Robinson (1961), *The decision problem for exponential Diophantine
  equations*, Ann. of Math. (2) **74**, 425--436.
- Yu. V. Matiyasevich and J. Robinson (1975), *Reduction of an arbitrary Diophantine equation to
  one in 13 unknowns*, Acta Arith. **27**, 521--553.
- J. P. Jones (1982), *Universal Diophantine equation*, J. Symbolic Logic **47**(3), 549--571.
- Yu. V. Matiyasevich (1993), *Hilbert's Tenth Problem*, MIT Press.
-/

public section

namespace UniversalArityBound

/-! ### 1. Explicit Fixed-Arity Pell--Matiyasevich Exponential Kernel -/

/-- Number of existential natural-number unknowns (`13`) in `expKernelPoly`. -/
@[expose] public def expArity : ℕ := 13

/-- Explicit numeral value `expArity = 13`. -/
@[scoped simp] public theorem expArity_eq : expArity = 13 := by rfl

private def expIdx (r : Fin 13) : Fin expArity := r

private def packExp (s : Fin 13 → ℕ) : Fin expArity → ℕ := s

private lemma nat_pell_iff_int_pell (x d y : ℕ) :
    x * x - d * y * y = 1 ↔ (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 := by
  rw [show (x * x - d * y * y = 1) ↔ x * x = d * y * y + 1 by omega]
  constructor
  · intro heq
    have hcast : ((x * x : ℕ) : ℤ) = ((d * y * y + 1 : ℕ) : ℤ) := congrArg Nat.cast heq
    push_cast at hcast
    linarith [hcast, sq (x : ℤ), sq (y : ℤ)]
  · intro hz
    have hcast : ((x * x : ℕ) : ℤ) = ((d * y * y + 1 : ℕ) : ℤ) := by
      push_cast
      linarith [hz, sq (x : ℤ), sq (y : ℤ)]
    exact Int.ofNat.inj hcast

private lemma nat_pell_disc_cast {a : ℕ} (ha : 1 ≤ a) :
    ((a * a - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 - 1 := by
  rw [Int.ofNat_sub (by nlinarith : 1 ≤ a * a)]
  push_cast
  ring

private lemma exists_add_mul_of_modEq {r u z : ℕ} (hru : r ≤ u) (hz : 0 < z)
    (hmod : z ≡ r [MOD u]) : ∃ q : ℕ, z = r + u * q := by
  rcases lt_or_eq_of_le hru with hlt | rfl
  · refine ⟨z / u, ?_⟩
    have hrem : z % u = r := Eq.trans hmod (Nat.mod_eq_of_lt hlt)
    have hdiv := Nat.div_add_mod z u
    omega
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero (Eq.trans hmod (Nat.mod_self r))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hz
    refine ⟨k - 1, ?_⟩
    rw [Nat.mul_sub_one]
    have hr_le : r ≤ r * k := Nat.le_mul_of_pos_right r hk
    omega

private lemma sum_seven_sq_eq_zero_iff (e₁ e₂ e₃ e₄ e₅ e₆ e₇ : ℤ) :
    e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2 + e₅ ^ 2 + e₆ ^ 2 + e₇ ^ 2 = 0 ↔
      e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ e₄ = 0 ∧ e₅ = 0 ∧ e₆ = 0 ∧ e₇ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ by simp [h1, h2, h3, h4, h5, h6, h7]⟩
  have hnn : 0 ≤ e₁ ^ 2 ∧ 0 ≤ e₂ ^ 2 ∧ 0 ≤ e₃ ^ 2 ∧ 0 ≤ e₄ ^ 2 ∧ 0 ≤ e₅ ^ 2 ∧ 0 ≤ e₆ ^ 2 ∧
      0 ≤ e₇ ^ 2 := ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _,
    sq_nonneg _, sq_nonneg _⟩
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith)⟩

/-- **Explicit Fixed-Arity Pell--Matiyasevich Exponential Kernel**: integer polynomial in `3`
parameters `(b, e, m)` and `expArity = 13` natural-number unknowns cutting out `b ^ e = m` for all
`b ≥ 2` and `e ≥ 1`. -/
public noncomputable def expKernelPoly : MvPolynomial (Fin 3 ⊕ Fin expArity) ℤ :=
  let bP := MvPolynomial.X (Sum.inl 0)
  let eP := MvPolynomial.X (Sum.inl 1)
  let mP := MvPolynomial.X (Sum.inl 2)
  let wSum := bP + eP
  let aP := MvPolynomial.X (Sum.inr (expIdx 0)) + 2
  let tMod := mP + 1 + MvPolynomial.X (Sum.inr (expIdx 2))
  let xP := MvPolynomial.X (Sum.inr (expIdx 3))
  let yP := eP + MvPolynomial.X (Sum.inr (expIdx 4))
  let q1P := MvPolynomial.X (Sum.inr (expIdx 5)) - MvPolynomial.X (Sum.inr (expIdx 6))
  let uP := MvPolynomial.X (Sum.inr (expIdx 7))
  let vP := yP ^ 2 * (MvPolynomial.X (Sum.inr (expIdx 8)) + 1)
  let bpP := 4 * yP * (MvPolynomial.X (Sum.inr (expIdx 9)) + 1) + 1
  let spP := xP + uP * MvPolynomial.X (Sum.inr (expIdx 11))
  let tpP := eP + 4 * yP * MvPolynomial.X (Sum.inr (expIdx 12))
  (aP ^ 2 - ((wSum + 1) ^ 2 - 1) * (wSum * MvPolynomial.X (Sum.inr (expIdx 1))) ^ 2 - 1) ^ 2 +
    (2 * aP * bP - bP ^ 2 - 1 - tMod) ^ 2 + (yP * (aP - bP) + mP - xP - tMod * q1P) ^ 2 +
    (xP ^ 2 - (aP ^ 2 - 1) * yP ^ 2 - 1) ^ 2 + (uP ^ 2 - (aP ^ 2 - 1) * vP ^ 2 - 1) ^ 2 +
    (bpP - (aP + uP * MvPolynomial.X (Sum.inr (expIdx 10)))) ^ 2 +
    (spP ^ 2 - (bpP ^ 2 - 1) * tpP ^ 2 - 1) ^ 2

/-- `expKernelPoly` evaluates to a non-negative integer at every integer assignment. -/
public theorem eval_expKernelPoly_nonneg (p : Fin 3 → ℤ) (w : Fin expArity → ℤ) :
    0 ≤ MvPolynomial.eval (Sum.elim p w) expKernelPoly := by
  unfold expKernelPoly
  simp only [map_add, map_pow]
  positivity

private lemma eval_expKernelPoly_eq_zero_unpack (b e m : ℤ) (w : Fin expArity → ℤ) :
    MvPolynomial.eval (Sum.elim ![b, e, m] w) expKernelPoly = 0 ↔
      (w (expIdx 0) + 2) ^ 2 - ((b + e + 1) ^ 2 - 1) * ((b + e) * w (expIdx 1)) ^ 2 - 1 = 0 ∧
        2 * (w (expIdx 0) + 2) * b - b ^ 2 - 1 - (m + 1 + w (expIdx 2)) = 0 ∧
        (e + w (expIdx 4)) * (w (expIdx 0) + 2 - b) + m - w (expIdx 3) -
          (m + 1 + w (expIdx 2)) * (w (expIdx 5) - w (expIdx 6)) = 0 ∧
        (w (expIdx 3)) ^ 2 - ((w (expIdx 0) + 2) ^ 2 - 1) * (e + w (expIdx 4)) ^ 2 - 1 = 0 ∧
        (w (expIdx 7)) ^ 2 - ((w (expIdx 0) + 2) ^ 2 - 1) *
          ((e + w (expIdx 4)) ^ 2 * (w (expIdx 8) + 1)) ^ 2 - 1 = 0 ∧
        4 * (e + w (expIdx 4)) * (w (expIdx 9) + 1) + 1 -
          (w (expIdx 0) + 2 + w (expIdx 7) * w (expIdx 10)) = 0 ∧
        (w (expIdx 3) + w (expIdx 7) * w (expIdx 11)) ^ 2 -
          ((4 * (e + w (expIdx 4)) * (w (expIdx 9) + 1) + 1) ^ 2 - 1) *
            (e + 4 * (e + w (expIdx 4)) * w (expIdx 12)) ^ 2 - 1 = 0 := by
  unfold expKernelPoly
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp2 : (![b, e, m] : Fin 3 → ℤ) 2 = m := rfl
  rw [hp2]
  exact sum_seven_sq_eq_zero_iff _ _ _ _ _ _ _

/-- **Fixed-Arity Pell--Matiyasevich Exponential Theorem**: for all `b, e, m : ℕ` with `2 ≤ b` and
`1 ≤ e`, `b ^ e = m` holds iff `expKernelPoly` vanishes at `(b, e, m)` on `Fin expArity → ℕ`. -/
public theorem exists_eval_expKernelPoly_eq_zero_iff {b e m : ℕ} (hb : 2 ≤ b) (he : 1 ≤ e) :
    b ^ e = m ↔ ∃ w : Fin expArity → ℕ,
      MvPolynomial.eval (Sum.elim ![(b : ℤ), (e : ℤ), (m : ℤ)] (fun i ↦ (w i : ℤ)))
        expKernelPoly = 0 := by
  constructor
  · rintro rfl
    set wNat : ℕ := b + e
    have hw1 : 1 < wNat + 1 := by omega
    set a : ℕ := Pell.xn hw1 wNat
    have ha1 : 1 < a := Pell.strictMono_x hw1 (by omega : 0 < wNat)
    obtain ⟨z, hz⟩ : wNat ∣ Pell.yn hw1 wNat := Nat.modEq_zero_iff_dvd.mp
      ((Pell.yn_modEq_a_sub_one hw1 wNat).trans dvd_rfl.modEq_zero_nat)
    have hzp_nat : a * a - ((wNat + 1) * (wNat + 1) - 1) * (wNat * z) * (wNat * z) = 1 :=
      hz ▸ Pell.pell_eq hw1 wNat
    have hbe_lt_a : b ^ e < a := calc
      b ^ e ≤ b ^ wNat := Nat.pow_le_pow_right (by omega) (by omega)
      _ < (wNat + 1) ^ wNat := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ a := Pell.xn_ge_a_pow hw1 wNat
    have hnt := Pell.eq_pow_of_pell_lem (by omega) (by omega) hbe_lt_a
    rw [← sq (b : ℤ), Nat.cast_pow] at hnt
    set tInt : ℤ := 2 * (a : ℤ) * (b : ℤ) - (b : ℤ) ^ 2 - 1
    set dm : ℕ := (tInt - (b : ℤ) ^ e - 1).toNat
    have hdm_eq : (b : ℤ) ^ e + 1 + (dm : ℤ) = tInt := by
      have hto := Int.toNat_of_nonneg (by linarith : 0 ≤ tInt - (b : ℤ) ^ e - 1)
      dsimp only [dm]
      linarith
    set x : ℕ := Pell.xn ha1 e
    set y : ℕ := Pell.yn ha1 e
    have hey : e ≤ y := Pell.yn_ge_n ha1 e
    have hy1 : 1 ≤ y := le_trans he hey
    obtain ⟨q1, hq1⟩ : (2 * (a : ℤ) * (b : ℤ) - (b : ℤ) * (b : ℤ) - 1) ∣
        (y : ℤ) * ((a : ℤ) - (b : ℤ)) + ((b ^ e : ℕ) : ℤ) - (x : ℤ) := Pell.x_sub_y_dvd_pow ha1 b e
    rw [← sq (b : ℤ), Nat.cast_pow] at hq1
    have hq1_t : (y : ℤ) * ((a : ℤ) - (b : ℤ)) + (b : ℤ) ^ e - (x : ℤ) = tInt * q1 := hq1
    set q1Pos : ℕ := q1.toNat
    set q1Neg : ℕ := (-q1).toNat
    have hq1_diff : (q1Pos : ℤ) - (q1Neg : ℤ) = q1 := by
      dsimp only [q1Pos, q1Neg]
      omega
    obtain ⟨-, -, hmat⟩ := (Pell.matiyasevic (a := a) (k := e) (x := x) (y := y)).mp ⟨ha1, rfl, rfl⟩
    rcases hmat with ⟨_, hy0⟩ | ⟨u, v, sp, tp, bp, hxy, huv, hst, hb1, hbm1, hba, hvp, hyv, hsx,
      htk⟩
    · omega
    · rcases hyv with ⟨kv, hkv⟩
      have hkv_pos : 1 ≤ kv := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hkv, hk0] at hvp
      set v0 : ℕ := kv - 1
      have hv_eq : v = y ^ 2 * (v0 + 1) := by rw [hkv, sq, Nat.sub_add_cancel hkv_pos]
      have hbm1_rem : bp % (4 * y) = 1 := Eq.trans hbm1 (Nat.mod_eq_of_lt (by omega))
      set qbp : ℕ := bp / (4 * y)
      have hbp_div : 4 * y * qbp + 1 = bp := by
        have hdiv := Nat.div_add_mod bp (4 * y)
        change 4 * y * qbp + bp % (4 * y) = bp at hdiv
        omega
      have hqbp_pos : 1 ≤ qbp := Nat.pos_of_ne_zero fun hq0 ↦ by
        rw [hq0, mul_zero, zero_add] at hbp_div
        omega
      set qb : ℕ := qbp - 1
      have hbp_eq : bp = 4 * y * (qb + 1) + 1 := by
        rw [Nat.sub_add_cancel hqbp_pos]
        exact hbp_div.symm
      have htk_rem : tp % (4 * y) = e := Eq.trans htk (Nat.mod_eq_of_lt (by omega))
      set qt : ℕ := tp / (4 * y)
      have htp_eq : tp = e + 4 * y * qt := by
        have hdiv := Nat.div_add_mod tp (4 * y)
        change 4 * y * qt + tp % (4 * y) = tp at hdiv
        omega
      obtain ⟨nP, hu_eq, hv_yn⟩ := Pell.eq_pell ha1 huv
      have hnP_pos : 1 ≤ nP := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hv_yn, hn0] at hvp
      have ha_le_u : a ≤ u := calc
        a = Pell.xn ha1 1 := (Pell.xn_one ha1).symm
        _ ≤ Pell.xn ha1 nP := (Pell.strictMono_x ha1).monotone hnP_pos
        _ = u := hu_eq.symm
      have he_dvd_nP : e ∣ nP :=
        (Pell.y_dvd_iff ha1 e nP).mp (hv_yn ▸ dvd_of_mul_left_dvd ⟨kv, hkv⟩)
      have hx_le_u : x ≤ u :=
        hu_eq ▸ (Pell.strictMono_x ha1).monotone (Nat.le_of_dvd (by omega) he_dvd_nP)
      obtain ⟨qba, hqba⟩ := exists_add_mul_of_modEq ha_le_u (by omega : 0 < bp) hba
      have hsp_pos : 0 < sp := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hst
      obtain ⟨qsx, hqsx⟩ := exists_add_mul_of_modEq hx_le_u hsp_pos hsx
      refine ⟨packExp ![a - 2, z, dm, x, y - e, q1Pos, q1Neg, u, v0, qb, qba, qsx, qt], ?_⟩
      rw [eval_expKernelPoly_eq_zero_unpack]
      dsimp [packExp, expIdx]
      rw [show ((a - 2 : ℕ) : ℤ) + 2 = (a : ℤ) by omega,
        show (e : ℤ) + ((y - e : ℕ) : ℤ) = (y : ℤ) by omega, hq1_diff]
      have hp1 : (a : ℤ) ^ 2 - (((b : ℤ) + (e : ℤ) + 1) ^ 2 - 1) *
          (((b : ℤ) + (e : ℤ)) * (z : ℤ)) ^ 2 = 1 := by
        have h1 := (nat_pell_iff_int_pell a ((wNat + 1) * (wNat + 1) - 1) (wNat * z)).mp hzp_nat
        rw [nat_pell_disc_cast (by omega : 1 ≤ wNat + 1)] at h1
        push_cast [wNat] at h1
        exact h1
      have hp4 : (x : ℤ) ^ 2 - ((a : ℤ) ^ 2 - 1) * (y : ℤ) ^ 2 = 1 := by
        have h4 := (nat_pell_iff_int_pell x (a * a - 1) y).mp hxy
        rwa [nat_pell_disc_cast (by omega : 1 ≤ a)] at h4
      have hp5 : (u : ℤ) ^ 2 - ((a : ℤ) ^ 2 - 1) * ((y : ℤ) ^ 2 * ((v0 : ℤ) + 1)) ^ 2 = 1 := by
        have h5 := (nat_pell_iff_int_pell u (a * a - 1) v).mp huv
        rw [nat_pell_disc_cast (by omega : 1 ≤ a), hv_eq] at h5
        push_cast at h5
        exact h5
      have hp7 : ((x : ℤ) + (u : ℤ) * (qsx : ℤ)) ^ 2 -
          ((4 * (y : ℤ) * ((qb : ℤ) + 1) + 1) ^ 2 - 1) *
          ((e : ℤ) + 4 * (y : ℤ) * (qt : ℤ)) ^ 2 = 1 := by
        have h7 := (nat_pell_iff_int_pell sp (bp * bp - 1) tp).mp hst
        rw [nat_pell_disc_cast (by omega : 1 ≤ bp), hqsx, hbp_eq, htp_eq] at h7
        push_cast at h7
        exact h7
      have hp6 : 4 * (y : ℤ) * ((qb : ℤ) + 1) + 1 - ((a : ℤ) + (u : ℤ) * (qba : ℤ)) = 0 := by
        have hcast : (bp : ℤ) = (a : ℤ) + (u : ℤ) * (qba : ℤ) := by exact_mod_cast hqba
        have hbp_z : (bp : ℤ) = 4 * (y : ℤ) * ((qb : ℤ) + 1) + 1 := by exact_mod_cast hbp_eq
        linarith
      refine ⟨by linarith [hp1], by linarith [hdm_eq], ?_, by linarith [hp4], by linarith [hp5],
        hp6, by linarith [hp7]⟩
      rw [hdm_eq]
      linarith [hq1_t]
  · rintro ⟨w, hw⟩
    rw [eval_expKernelPoly_eq_zero_unpack] at hw
    generalize w (expIdx 0) = a0, w (expIdx 1) = z, w (expIdx 2) = dm, w (expIdx 3) = x,
      w (expIdx 4) = dy, w (expIdx 5) = q1p, w (expIdx 6) = q1n, w (expIdx 7) = u,
      w (expIdx 8) = v0, w (expIdx 9) = qb, w (expIdx 10) = qba, w (expIdx 11) = qsx,
      w (expIdx 12) = qt at hw
    rcases hw with ⟨heq1, heq2, heq3, heq4, heq5, heq6, heq7⟩
    set wNat : ℕ := b + e
    set a : ℕ := a0 + 2
    set tMod : ℕ := m + 1 + dm
    set y : ℕ := e + dy
    set v : ℕ := y ^ 2 * (v0 + 1)
    set bp : ℕ := 4 * y * (qb + 1) + 1
    set sp : ℕ := x + u * qsx
    set tp : ℕ := e + 4 * y * qt
    have ha1 : 1 < a := Nat.lt_add_of_pos_left (Nat.zero_lt_succ a0)
    have hy1 : 1 ≤ y := le_trans he (Nat.le_add_right e dy)
    have hb1 : 1 < bp :=
      Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hy1) (Nat.succ_pos qb))
    have hzp_nat : a * a - ((wNat + 1) * (wNat + 1) - 1) * (wNat * z) * (wNat * z) = 1 := by
      clear heq2 heq3 heq4 heq5 heq6 heq7
      rw [nat_pell_iff_int_pell, nat_pell_disc_cast (Nat.le_add_left 1 wNat)]
      push_cast [a, wNat]
      linarith [heq1]
    have hxy_nat : x * x - (a * a - 1) * y * y = 1 := by
      clear heq1 heq2 heq3 heq5 heq6 heq7 hzp_nat
      rw [nat_pell_iff_int_pell, nat_pell_disc_cast (le_of_lt ha1)]
      push_cast [a, y]
      linarith [heq4]
    have huv_nat : u * u - (a * a - 1) * v * v = 1 := by
      clear heq1 heq2 heq3 heq4 heq6 heq7 hzp_nat hxy_nat
      rw [nat_pell_iff_int_pell, nat_pell_disc_cast (le_of_lt ha1)]
      push_cast [a, v, y]
      linarith [heq5]
    have hst_nat : sp * sp - (bp * bp - 1) * tp * tp = 1 := by
      clear heq1 heq2 heq3 heq4 heq5 heq6 hzp_nat hxy_nat huv_nat
      rw [nat_pell_iff_int_pell, nat_pell_disc_cast (le_of_lt hb1)]
      push_cast [sp, bp, tp, y]
      linarith [heq7]
    have hbm1 : bp ≡ 1 [MOD 4 * y] := by
      change (4 * y * (qb + 1) + 1) % (4 * y) = 1 % (4 * y)
      rw [show 4 * y * (qb + 1) + 1 = 1 + (qb + 1) * (4 * y) by ring, Nat.add_mul_mod_self_right]
    have hba_eq : bp = a + u * qba := by
      have hz_eq : (bp : ℤ) = (a : ℤ) + (u : ℤ) * (qba : ℤ) := by
        clear heq1 heq2 heq3 heq4 heq5 heq7 hzp_nat hxy_nat huv_nat hst_nat
        push_cast [bp, a, y]
        linarith [heq6]
      exact_mod_cast hz_eq
    have hba : bp ≡ a [MOD u] := by
      rw [hba_eq, Nat.mul_comm u qba]
      exact Nat.add_mul_mod_self_right a qba u
    have hsx : sp ≡ x [MOD u] := by
      change (x + u * qsx) % u = x % u
      rw [Nat.mul_comm u qsx, Nat.add_mul_mod_self_right]
    have htk : tp ≡ e [MOD 4 * y] := by
      change (e + 4 * y * qt) % (4 * y) = e % (4 * y)
      rw [Nat.mul_comm (4 * y) qt, Nat.add_mul_mod_self_right]
    obtain ⟨_, hx_eq, hy_eq⟩ := (Pell.matiyasevic (a := a) (k := e) (x := x) (y := y)).mpr
      ⟨ha1, Nat.le_add_right e dy, Or.inr ⟨u, v, sp, tp, bp, hxy_nat, huv_nat, hst_nat, hb1,
        hbm1, hba, Nat.mul_pos (pow_pos hy1 2) (Nat.succ_pos v0), ⟨v0 + 1, by ring⟩, hsx, htk⟩⟩
    have hw1 : 1 < wNat + 1 := Nat.lt_succ_of_le (le_trans (by decide : 1 ≤ 2)
      (le_trans hb (Nat.le_add_right b e)))
    obtain ⟨j, hjx, -⟩ := Pell.eq_pell hw1 hzp_nat
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by
      rw [hj0, Pell.xn_zero] at hjx
      exact absurd hjx (Nat.ne_of_gt ha1)
    have hb_le_a : b ≤ a := le_trans (Nat.le_add_right b e) (le_trans (Nat.le_succ wNat) (calc
      wNat + 1 = (wNat + 1) ^ 1 := (pow_one _).symm
      _ ≤ (wNat + 1) ^ j := Nat.pow_le_pow_right (Nat.zero_lt_succ wNat) hj_pos
      _ ≤ Pell.xn hw1 j := Pell.xn_ge_a_pow hw1 j
      _ = a := hjx.symm))
    have hta : 2 * a * b = tMod + (b * b + 1) := by
      have hz_ta : ((2 * a * b : ℕ) : ℤ) = ((tMod + (b * b + 1) : ℕ) : ℤ) := by
        have h2 := sub_eq_zero.mp heq2
        push_cast [a, tMod]
        calc
          2 * ((a0 : ℤ) + 2) * (b : ℤ) =
              (2 * ((a0 : ℤ) + 2) * (b : ℤ) - (b : ℤ) ^ 2 - 1) + ((b : ℤ) * (b : ℤ) + 1) := by
            ring
          _ = ((m : ℤ) + 1 + (dm : ℤ)) + ((b : ℤ) * (b : ℤ) + 1) := by rw [h2]
      exact Int.ofNat.inj hz_ta
    have htm : Pell.xn ha1 e ≡ Pell.yn ha1 e * (a - b) + m [MOD tMod] := by
      rw [hx_eq, hy_eq, ← Int.natCast_modEq_iff]
      clear heq1 heq2 heq4 heq5 heq6 heq7 hxy_nat huv_nat hst_nat hzp_nat hba_eq hta hx_eq hy_eq hjx
      refine Int.modEq_iff_dvd.mpr ⟨(q1p : ℤ) - (q1n : ℤ), ?_⟩
      push_cast
      rw [Int.ofNat_sub hb_le_a]
      push_cast [a, y, tMod]
      linarith [heq3]
    exact Pell.eq_pow_of_pell.mpr (Or.inr ⟨lt_of_lt_of_le Nat.zero_lt_one he,
      Or.inr ⟨lt_of_lt_of_le Nat.zero_lt_two hb,
        ⟨wNat, a, tMod, z, ha1, htm, hta,
          Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) dm),
          Nat.le_add_right b e, Nat.le_add_left e b, hzp_nat⟩⟩⟩)

/-- Concrete positive witness: `2 ^ 3 = 8` admits a natural-number root of `expKernelPoly`. -/
public theorem exists_eval_expKernelPoly_two_cubed :
    ∃ w : Fin expArity → ℕ,
      MvPolynomial.eval (Sum.elim ![(2 : ℤ), 3, 8] (fun i ↦ (w i : ℤ))) expKernelPoly = 0 :=
  (exists_eval_expKernelPoly_eq_zero_iff (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)).mp (by decide)

/-- Concrete negative refutation: `2 ^ 3 ≠ 9`, so `expKernelPoly` has no root at `(2, 3, 9)`. -/
public theorem not_exists_eval_expKernelPoly_two_cubed_nine :
    ¬ ∃ w : Fin expArity → ℕ,
      MvPolynomial.eval (Sum.elim ![(2 : ℤ), 3, 9] (fun i ↦ (w i : ℤ))) expKernelPoly = 0 := by
  intro hex
  have hpow :=
    (exists_eval_expKernelPoly_eq_zero_iff (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)).mpr hex
  norm_num at hpow

/-! ### 2. General Radix Binomial Extraction and Kummer Parity Kernel -/

private lemma sum_range_pred_mul_pow_add_one {B : ℕ} (hB : 1 ≤ B) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, (B - 1) * B ^ j + 1 = B ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_right_comm, sum_range_pred_mul_pow_add_one hB k, pow_succ']
    have hmul : (B - 1) * B ^ k + B ^ k = B * B ^ k := calc
      (B - 1) * B ^ k + B ^ k = (B - 1 + 1) * B ^ k := by ring
      _ = B * B ^ k := by rw [Nat.sub_add_cancel hB]
    omega

/-- **General Radix Binomial Extraction**: for any `n, k, B : ℕ` with `2 ^ n < B`, the binomial
coefficient `n.choose k` equals the `k`-th base-`B` digit `((B + 1) ^ n / B ^ k) % B`. -/
public theorem choose_eq_div_pow_mod_of_two_pow_lt (n k B : ℕ) (hB : 2 ^ n < B) :
    n.choose k = ((B + 1) ^ n / B ^ k) % B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Nat.two_pow_pos n) (le_of_lt hB)
  have hchoose_le : ∀ j : ℕ, n.choose j ≤ B - 1 := fun j ↦ by
    have hle_pow : n.choose j ≤ 2 ^ n := by
      by_cases hj : j ≤ n
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans_eq (Nat.sum_range_choose n)
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]
        exact Nat.zero_le _
    omega
  have hexp : (B + 1) ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * B ^ j := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have htail_lt : ∀ m : ℕ, ∑ j ∈ Finset.range m, n.choose j * B ^ j < B ^ m := fun m ↦ by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) ↦
      Nat.mul_le_mul_right (B ^ j) (hchoose_le j)
    have hsum := sum_range_pred_mul_pow_add_one (by omega : 1 ≤ B) m
    omega
  rw [hexp]
  by_cases hk : k ≤ n
  · have hsplit : ∑ j ∈ Finset.range (n + 1), n.choose j * B ^ j =
        ∑ j ∈ Finset.range k, n.choose j * B ^ j +
          (n.choose k + (∑ i ∈ Finset.range (n - k), n.choose (k + 1 + i) * B ^ i) * B) *
            B ^ k := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hk)]
      congr 1
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hk)]
      have h3 : ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j * B ^ j =
          (∑ i ∈ Finset.range (n - k), n.choose (k + 1 + i) * B ^ i) * B * B ^ k := by
        rw [Finset.sum_Ico_eq_sum_range, show n + 1 - (k + 1) = n - k by omega,
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add, pow_add, pow_one]
        ring
      rw [h3]
      ring
    rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos hB_pos k), Nat.div_eq_of_lt (htail_lt k),
      zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (hchoose_le k) (by omega))]
  · have hlt : ∑ j ∈ Finset.range (n + 1), n.choose j * B ^ j < B ^ k :=
      (htail_lt (n + 1)).trans_le (Nat.pow_le_pow_right hB_pos (Nat.lt_of_not_ge hk))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- **Power-of-Two Divisibility Characterization**: for `2 ≤ U` and `U ≤ K`, `2 ^ K` is a positive
multiple of `U` if and only if `(2 * U - 1).choose U` is odd. -/
public theorem dvd_two_pow_iff_odd_choose_two_mul_sub_one {U K : ℕ} (hU : 2 ≤ U) (hUK : U ≤ K) :
    (∃ q : ℕ, 2 ^ K = U * (q + 1)) ↔ Odd ((2 * U - 1).choose U) := by
  rw [KroneckerMasking.odd_choose_two_mul_sub_one_iff (by omega : 1 ≤ U)]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨q + 1, hq⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 (le_trans (le_of_lt Nat.lt_two_pow_self) hUK)
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have h2K : 0 < 2 ^ K := Nat.two_pow_pos K
      simp [hk, hk0] at h2K
    exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk_pos]⟩

/-- Doubling and incrementing both indices preserves the parity of `Nat.choose`. -/
public theorem odd_choose_iff_odd_choose_double_succ (M W : ℕ) :
    Odd (M.choose W) ↔ Odd ((2 * M + 1).choose (2 * W + 1)) := by
  rw [Nat.odd_iff, Nat.odd_iff, KroneckerMasking.choose_two_mul_add_one_two_mul_add_one_mod_two]

/-- Number of existential natural-number unknowns (`47`) in `kummerKernelPoly`. -/
@[expose] public def kummerArity : ℕ := 8 + (expArity + (expArity + expArity))

/-- Explicit numeral value `kummerArity = 47`. -/
@[scoped simp] public theorem kummerArity_eq : kummerArity = 47 := by rfl

private lemma eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ)
    (v : τ → ℤ) : MvPolynomial.eval v (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval v (f s)) P := MvPolynomial.aeval_bind₁ v f P

private noncomputable def substExpKernel {σ : Type*} (b e m : MvPolynomial σ ℤ)
    (w : Fin expArity → MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  MvPolynomial.bind₁ (Sum.elim ![b, e, m] w) expKernelPoly

private lemma eval_substExpKernel {σ : Type*} (b e m : MvPolynomial σ ℤ)
    (w : Fin expArity → MvPolynomial σ ℤ) (v : σ → ℤ) :
    MvPolynomial.eval v (substExpKernel b e m w) = MvPolynomial.eval
      (Sum.elim ![MvPolynomial.eval v b, MvPolynomial.eval v e, MvPolynomial.eval v m]
        (fun i ↦ MvPolynomial.eval v (w i))) expKernelPoly := by
  unfold substExpKernel
  rw [eval_bind₁_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g expKernelPoly) (funext fun idx ↦ ?_)
  rcases idx with i | j
  · fin_cases i
    · rfl
    · rfl
    · rfl
  · rfl

private def kumScalIdx (r : Fin 8) : Fin kummerArity :=
  Fin.castAdd (expArity + (expArity + expArity)) r

private def kumBlock0 (i : Fin expArity) : Fin kummerArity :=
  Fin.natAdd 8 (Fin.castAdd (expArity + expArity) i)

private def kumBlock1 (i : Fin expArity) : Fin kummerArity :=
  Fin.natAdd 8 (Fin.natAdd expArity (Fin.castAdd expArity i))

private def kumBlock2 (i : Fin expArity) : Fin kummerArity :=
  Fin.natAdd 8 (Fin.natAdd expArity (Fin.natAdd expArity i))

private def packKummer (s : Fin 8 → ℕ) (w0 w1 w2 : Fin expArity → ℕ) : Fin kummerArity → ℕ :=
  Fin.append s (Fin.append w0 (Fin.append w1 w2))

private lemma packKummer_scal (s : Fin 8 → ℕ) (w0 w1 w2 : Fin expArity → ℕ) (r : Fin 8) :
    packKummer s w0 w1 w2 (kumScalIdx r) = s r := by simp only [packKummer, kumScalIdx,
      Fin.append_left]

private lemma packKummer_b0 (s : Fin 8 → ℕ) (w0 w1 w2 : Fin expArity → ℕ) (i : Fin expArity) :
    packKummer s w0 w1 w2 (kumBlock0 i) = w0 i := by
  simp only [packKummer, kumBlock0, Fin.append_right, Fin.append_left]

private lemma packKummer_b1 (s : Fin 8 → ℕ) (w0 w1 w2 : Fin expArity → ℕ) (i : Fin expArity) :
    packKummer s w0 w1 w2 (kumBlock1 i) = w1 i := by
  simp only [packKummer, kumBlock1, Fin.append_right, Fin.append_left]

private lemma packKummer_b2 (s : Fin 8 → ℕ) (w0 w1 w2 : Fin expArity → ℕ) (i : Fin expArity) :
    packKummer s w0 w1 w2 (kumBlock2 i) = w2 i := by
  simp only [packKummer, kumBlock2, Fin.append_right]

private lemma sum_six_sq_eq_zero_iff (e₁ e₂ e₃ e₄ e₅ e₆ : ℤ) :
    e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2 + e₅ ^ 2 + e₆ ^ 2 = 0 ↔
      e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ e₄ = 0 ∧ e₅ = 0 ∧ e₆ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by simp [h1, h2, h3, h4, h5, h6]⟩
  have hnn : 0 ≤ e₁ ^ 2 ∧ 0 ≤ e₂ ^ 2 ∧ 0 ≤ e₃ ^ 2 ∧ 0 ≤ e₄ ^ 2 ∧ 0 ≤ e₅ ^ 2 ∧ 0 ≤ e₆ ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩

/-- **Explicit Fixed-Arity Kummer Binomial-Parity & Power-of-Two Kernel**: integer polynomial in
`3` parameters `(U, M, W)` and `kummerArity = 47` natural-number unknowns encoding
`Odd ((2 * U - 1).choose U) ∧ Odd (M.choose W)` for all `U ≥ 2`. -/
public noncomputable def kummerKernelPoly : MvPolynomial (Fin 3 ⊕ Fin kummerArity) ℤ :=
  let uP := MvPolynomial.X (Sum.inl 0)
  let mOdd := 2 * MvPolynomial.X (Sum.inl 1) + 1
  let wOdd := 2 * MvPolynomial.X (Sum.inl 2) + 1
  let e0P := uP * (MvPolynomial.X (Sum.inr (kumScalIdx 0)) + 1)
  let e1P := MvPolynomial.X (Sum.inr (kumScalIdx 1))
  let e2P := MvPolynomial.X (Sum.inr (kumScalIdx 2))
  let rDivP := MvPolynomial.X (Sum.inr (kumScalIdx 3))
  let qOddP := MvPolynomial.X (Sum.inr (kumScalIdx 6))
  let qDivP := MvPolynomial.X (Sum.inr (kumScalIdx 5)) * (e0P + 1) + (2 * qOddP + 1)
  (substExpKernel 2 (mOdd + uP) e0P (fun i ↦ MvPolynomial.X (Sum.inr (kumBlock0 i)))) ^ 2 +
    (substExpKernel (e0P + 2) mOdd e1P (fun i ↦ MvPolynomial.X (Sum.inr (kumBlock1 i)))) ^ 2 +
    (substExpKernel (e0P + 1) wOdd e2P (fun i ↦ MvPolynomial.X (Sum.inr (kumBlock2 i)))) ^ 2 +
    (e1P - (qDivP * e2P + rDivP)) ^ 2 +
    (rDivP + 1 + MvPolynomial.X (Sum.inr (kumScalIdx 4)) - e2P) ^ 2 +
    (2 * qOddP + 2 + MvPolynomial.X (Sum.inr (kumScalIdx 7)) - (e0P + 1)) ^ 2

/-- `kummerKernelPoly` evaluates to a non-negative integer at every integer assignment. -/
public theorem eval_kummerKernelPoly_nonneg (p : Fin 3 → ℤ) (y : Fin kummerArity → ℤ) :
    0 ≤ MvPolynomial.eval (Sum.elim p y) kummerKernelPoly := by
  unfold kummerKernelPoly
  simp only [map_add, map_pow]
  positivity

private lemma kummer_vec3_eq (U M W qU e1 e2 : ℕ) :
    ![(2 : ℤ), 2 * (M : ℤ) + 1 + (U : ℤ), (U : ℤ) * ((qU : ℤ) + 1)] =
      ![((2 : ℕ) : ℤ), (((2 * M + 1) + U : ℕ) : ℤ), ((U * (qU + 1) : ℕ) : ℤ)] ∧
    ![(U : ℤ) * ((qU : ℤ) + 1) + 2, 2 * (M : ℤ) + 1, (e1 : ℤ)] =
      ![((U * (qU + 1) + 2 : ℕ) : ℤ), ((2 * M + 1 : ℕ) : ℤ), (e1 : ℤ)] ∧
    ![(U : ℤ) * ((qU : ℤ) + 1) + 1, 2 * (W : ℤ) + 1, (e2 : ℤ)] =
      ![((U * (qU + 1) + 1 : ℕ) : ℤ), ((2 * W + 1 : ℕ) : ℤ), (e2 : ℤ)] := by
  refine ⟨List.ofFn_inj.mp ?_, List.ofFn_inj.mp ?_, List.ofFn_inj.mp ?_⟩
  · simp
  · simp
  · simp

/-- **Fixed-Arity Kummer Binomial-Parity & Power-of-Two Theorem**: for all `U, M, W : ℕ` with
`2 ≤ U`, both `(2 * U - 1).choose U` and `M.choose W` are odd iff `kummerKernelPoly` vanishes at
`(U, M, W)` for some `47`-tuple `y : Fin kummerArity → ℕ`. -/
public theorem exists_eval_kummerKernelPoly_eq_zero_iff {U M W : ℕ} (hU : 2 ≤ U) :
    (Odd ((2 * U - 1).choose U) ∧ Odd (M.choose W)) ↔ ∃ y : Fin kummerArity → ℕ,
      MvPolynomial.eval (Sum.elim ![(U : ℤ), (M : ℤ), (W : ℤ)] (fun i ↦ (y i : ℤ)))
        kummerKernelPoly = 0 := by
  set mOdd : ℕ := 2 * M + 1
  set wOdd : ℕ := 2 * W + 1
  constructor
  · rintro ⟨hU_odd, hMW_odd⟩
    obtain ⟨qU, hqU⟩ :=
      (dvd_two_pow_iff_odd_choose_two_mul_sub_one hU (by omega : U ≤ mOdd + U)).mpr hU_odd
    set e0 : ℕ := U * (qU + 1)
    set e1 : ℕ := (e0 + 2) ^ mOdd
    set e2 : ℕ := (e0 + 1) ^ wOdd
    obtain ⟨w0, hw0⟩ :=
      (exists_eval_expKernelPoly_eq_zero_iff (by decide : 2 ≤ 2) (by omega : 1 ≤ mOdd + U)).mp hqU
    obtain ⟨w1, hw1⟩ :=
      (exists_eval_expKernelPoly_eq_zero_iff (by omega : 2 ≤ e0 + 2) (by omega : 1 ≤ mOdd)).mp rfl
    have he0_ge4 : 4 ≤ e0 :=
      hqU ▸ Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ mOdd + U)
    obtain ⟨w2, hw2⟩ :=
      (exists_eval_expKernelPoly_eq_zero_iff (by omega : 2 ≤ e0 + 1) (by omega : 1 ≤ wOdd)).mp rfl
    have h2m_lt : 2 ^ mOdd < e0 + 1 := by
      have hle := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : mOdd ≤ mOdd + U)
      omega
    have hchoose_eq := choose_eq_div_pow_mod_of_two_pow_lt mOdd wOdd (e0 + 1) h2m_lt
    have hodd_mOdd : Odd (mOdd.choose wOdd) :=
      (odd_choose_iff_odd_choose_double_succ M W).mp hMW_odd
    set qDiv : ℕ := e1 / e2
    set rDiv : ℕ := e1 % e2
    have hrDiv_lt : rDiv < e2 := Nat.mod_lt e1 (pow_pos (by omega) wOdd)
    set dR : ℕ := e2 - (rDiv + 1)
    have hq_eq : mOdd.choose wOdd = qDiv % (e0 + 1) := by
      simpa only [show e0 + 1 + 1 = e0 + 2 by omega] using hchoose_eq
    rw [hq_eq] at hodd_mOdd
    rcases hodd_mOdd with ⟨qOdd, hqOdd⟩
    set qMod : ℕ := qDiv / (e0 + 1)
    have hqDiv_eq : qDiv = qMod * (e0 + 1) + (2 * qOdd + 1) := by
      have hdiv := Nat.div_add_mod qDiv (e0 + 1)
      rw [hqOdd, Nat.mul_comm (e0 + 1) qMod] at hdiv
      exact hdiv.symm
    have hrem_lt : 2 * qOdd + 1 < e0 + 1 := hqOdd ▸ Nat.mod_lt qDiv (by omega)
    set dQ : ℕ := (e0 + 1) - (2 * qOdd + 2)
    refine ⟨packKummer ![qU, e1, e2, rDiv, dR, qMod, qOdd, dQ] w0 w1 w2, ?_⟩
    unfold kummerKernelPoly
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    rw [sum_six_sq_eq_zero_iff, eval_substExpKernel, eval_substExpKernel, eval_substExpKernel]
    have hp2 : (![(U : ℤ), (M : ℤ), (W : ℤ)] : Fin 3 → ℤ) 2 = (W : ℤ) := rfl
    simp only [map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, hp2,
      packKummer_scal, packKummer_b0, packKummer_b1, packKummer_b2]
    dsimp
    obtain ⟨hc1, hc2, hc3⟩ := kummer_vec3_eq U M W qU e1 e2
    rw [hc1, hc2, hc3]
    have he1_div : e1 = qDiv * e2 + rDiv := by
      have hdiv := Nat.div_add_mod e1 e2
      rw [Nat.mul_comm e2 qDiv] at hdiv
      exact hdiv.symm
    have heq4 : (e1 : ℤ) - (((qMod : ℤ) * ((U : ℤ) * ((qU : ℤ) + 1) + 1) + (2 * (qOdd : ℤ) + 1)) *
        (e2 : ℤ) + (rDiv : ℤ)) = 0 := by
      have hz : (e1 : ℤ) = (((qMod * (e0 + 1) + (2 * qOdd + 1)) * e2 + rDiv : ℕ) : ℤ) := by
        exact_mod_cast (hqDiv_eq ▸ he1_div)
      push_cast [e0] at hz
      linarith
    have heq5 : (rDiv : ℤ) + 1 + (dR : ℤ) - (e2 : ℤ) = 0 := by
      have hz := congrArg (Nat.cast (R := ℤ)) (show rDiv + 1 + dR = e2 by omega)
      push_cast at hz
      linarith
    have heq6 : 2 * (qOdd : ℤ) + 2 + (dQ : ℤ) - ((U : ℤ) * ((qU : ℤ) + 1) + 1) = 0 := by
      have hz := congrArg (Nat.cast (R := ℤ)) (show 2 * qOdd + 2 + dQ = e0 + 1 by omega)
      push_cast [e0] at hz
      linarith
    exact ⟨hw0, hw1, hw2, heq4, heq5, heq6⟩
  · rintro ⟨y, hy⟩
    unfold kummerKernelPoly at hy
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hy
    rw [sum_six_sq_eq_zero_iff, eval_substExpKernel, eval_substExpKernel, eval_substExpKernel] at hy
    have hp2 : (![(U : ℤ), (M : ℤ), (W : ℤ)] : Fin 3 → ℤ) 2 = (W : ℤ) := rfl
    simp only [map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, hp2] at hy
    rcases hy with ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩
    set qU : ℕ := y (kumScalIdx 0)
    set e0 : ℕ := U * (qU + 1)
    set e1 : ℕ := y (kumScalIdx 1)
    set e2 : ℕ := y (kumScalIdx 2)
    set rDiv : ℕ := y (kumScalIdx 3)
    set dR : ℕ := y (kumScalIdx 4)
    set qMod : ℕ := y (kumScalIdx 5)
    set qOdd : ℕ := y (kumScalIdx 6)
    set dQ : ℕ := y (kumScalIdx 7)
    obtain ⟨hc1, hc2, hc3⟩ := kummer_vec3_eq U M W qU e1 e2
    rw [hc1] at hk1
    rw [hc2] at hk2
    rw [hc3] at hk3
    have he0_pow : 2 ^ (mOdd + U) = e0 :=
      (exists_eval_expKernelPoly_eq_zero_iff (by decide : 2 ≤ 2) (by omega : 1 ≤ mOdd + U)).mpr
        ⟨fun i ↦ y (kumBlock0 i), hk1⟩
    have hU_odd : Odd ((2 * U - 1).choose U) :=
      (dvd_two_pow_iff_odd_choose_two_mul_sub_one hU (by omega : U ≤ mOdd + U)).mp ⟨qU, he0_pow⟩
    have he1_pow : (e0 + 2) ^ mOdd = e1 :=
      (exists_eval_expKernelPoly_eq_zero_iff (by omega : 2 ≤ e0 + 2) (by omega : 1 ≤ mOdd)).mpr
        ⟨fun i ↦ y (kumBlock1 i), hk2⟩
    have he0_pos : 1 ≤ e0 := Nat.mul_pos (by omega) (Nat.succ_pos qU)
    have he2_pow : (e0 + 1) ^ wOdd = e2 :=
      (exists_eval_expKernelPoly_eq_zero_iff (by omega : 2 ≤ e0 + 1) (by omega : 1 ≤ wOdd)).mpr
        ⟨fun i ↦ y (kumBlock2 i), hk3⟩
    have hrDiv_nat : rDiv + 1 + dR = e2 := by
      have hz : ((rDiv + 1 + dR : ℕ) : ℤ) = (e2 : ℤ) := by
        push_cast
        linarith [hk5]
      exact_mod_cast hz
    have hdQ_nat : 2 * qOdd + 2 + dQ = e0 + 1 := by
      have hz : ((2 * qOdd + 2 + dQ : ℕ) : ℤ) = ((e0 + 1 : ℕ) : ℤ) := by
        push_cast [e0]
        linarith [hk6]
      exact_mod_cast hz
    set qDiv : ℕ := qMod * (e0 + 1) + (2 * qOdd + 1)
    have he1_div_nat : e1 = qDiv * e2 + rDiv := by
      have hz : (e1 : ℤ) = ((qDiv * e2 + rDiv : ℕ) : ℤ) := by
        push_cast [qDiv, e0]
        linarith [hk4]
      exact_mod_cast hz
    have hqDiv_eq : e1 / e2 = qDiv := by
      rw [he1_div_nat, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < e2),
        Nat.div_eq_of_lt (by omega : rDiv < e2), zero_add]
    have hmod_eq : (e1 / e2) % (e0 + 1) = 2 * qOdd + 1 := by
      rw [hqDiv_eq]
      dsimp only [qDiv]
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 * qOdd + 1 < e0 + 1)]
    have h2m_lt : 2 ^ mOdd < e0 + 1 := by
      have hle := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : mOdd ≤ mOdd + U)
      omega
    have hchoose_eq := choose_eq_div_pow_mod_of_two_pow_lt mOdd wOdd (e0 + 1) h2m_lt
    rw [show e0 + 1 + 1 = e0 + 2 by omega, he1_pow, he2_pow, hmod_eq] at hchoose_eq
    exact ⟨hU_odd, (odd_choose_iff_odd_choose_double_succ M W).mpr ⟨qOdd, hchoose_eq⟩⟩

/-- Concrete positive witness: at `U = 4`, `M = 3`, `W = 1`, `kummerKernelPoly` admits a root. -/
public theorem exists_eval_kummerKernelPoly_four_three_one :
    ∃ y : Fin kummerArity → ℕ,
      MvPolynomial.eval (Sum.elim ![(4 : ℤ), 3, 1] (fun i ↦ (y i : ℤ))) kummerKernelPoly = 0 :=
  (exists_eval_kummerKernelPoly_eq_zero_iff (by decide : 2 ≤ 4)).mp ⟨by decide, by decide⟩

/-- Concrete negative refutation: at `U = 6`, `kummerKernelPoly` has no root at `(6, 7, 1)`. -/
public theorem not_exists_eval_kummerKernelPoly_six_seven_one :
    ¬ ∃ y : Fin kummerArity → ℕ,
      MvPolynomial.eval (Sum.elim ![(6 : ℤ), 7, 1] (fun i ↦ (y i : ℤ))) kummerKernelPoly = 0 := by
  intro hex
  obtain ⟨hodd, -⟩ := (exists_eval_kummerKernelPoly_eq_zero_iff (by decide : 2 ≤ 6)).mpr hex
  exact absurd hodd (by decide)

/-! ### 3. Universal Fixed-Arity Compression over `ℕ` -/

/-- Pads `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ` with one unused trailing unknown in `Fin (m + 1)`. -/
public noncomputable def padPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1 ⊕ Fin (m + 1)) ℤ :=
  MvPolynomial.rename (Sum.map id Fin.castSucc) P

/-- Evaluating `padPoly P` ignores the last coordinate `Fin.last m`. -/
@[scoped simp] public theorem eval_padPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    (x : Fin (m + 1) → ℤ) :
    MvPolynomial.eval (Sum.elim ![a] x) (padPoly P) =
      MvPolynomial.eval (Sum.elim ![a] (fun j : Fin m ↦ x j.castSucc)) P := by
  unfold padPoly
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun s ↦ ?_)
  rcases s with i | j
  · rfl
  · rfl

/-- Existential natural-number solvability of `padPoly P` is equivalent to that of `P`. -/
public theorem exists_eval_padPoly_eq_zero_iff {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℕ) :
    (∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
      ∃ x' : Fin (m + 1) → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x' j : ℤ))) (padPoly P) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Fin.snoc x 0, ?_⟩
    rw [eval_padPoly]
    simpa only [Fin.snoc_castSucc] using hx
  · rintro ⟨x', hx'⟩
    rw [eval_padPoly] at hx'
    exact ⟨fun j ↦ x' j.castSucc, hx'⟩

/-- Universal existential natural-number arity (`5 + kummerArity = 52`). -/
@[expose] public def universalNatArity : ℕ := 5 + kummerArity

/-- Explicit numeral value `universalNatArity = 52`. -/
@[scoped simp] public theorem universalNatArity_eq : universalNatArity = 52 := by rfl

private def natHeadIdx (r : Fin 5) : Fin universalNatArity := Fin.castAdd kummerArity r

private def natKumIdx (i : Fin kummerArity) : Fin universalNatArity := Fin.natAdd 5 i

private def packNat (s : Fin 5 → ℕ) (yk : Fin kummerArity → ℕ) : Fin universalNatArity → ℕ :=
  Fin.append s yk

private lemma packNat_head (s : Fin 5 → ℕ) (yk : Fin kummerArity → ℕ) (r : Fin 5) :
    packNat s yk (natHeadIdx r) = s r := by simp only [packNat, natHeadIdx, Fin.append_left]

private lemma packNat_kum (s : Fin 5 → ℕ) (yk : Fin kummerArity → ℕ) (i : Fin kummerArity) :
    packNat s yk (natKumIdx i) = yk i := by simp only [packNat, natKumIdx, Fin.append_right]

private lemma eval_bind₁_fin1 {σ : Type*} (u : MvPolynomial σ ℤ) (Q : MvPolynomial (Fin 1) ℤ)
    (v : σ → ℤ) : MvPolynomial.eval v (MvPolynomial.bind₁ ![u] Q) =
      MvPolynomial.eval ![MvPolynomial.eval v u] Q := by
  rw [eval_bind₁_eq]
  exact congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun i ↦ Fin.eq_zero i ▸ rfl)

private lemma eval_bind₁_fin4 {σ : Type*} (u0 u1 u2 u3 : MvPolynomial σ ℤ)
    (Q : MvPolynomial (Fin 4) ℤ) (v : σ → ℤ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ ![u0, u1, u2, u3] Q) = MvPolynomial.eval
      ![MvPolynomial.eval v u0, MvPolynomial.eval v u1,
        MvPolynomial.eval v u2, MvPolynomial.eval v u3] Q := by
  rw [eval_bind₁_eq]
  exact congrArg (fun g ↦ MvPolynomial.eval g Q) (List.ofFn_inj.mp (by simp))

private lemma eval_bind₁_kummer {σ : Type*} (u m w : MvPolynomial σ ℤ)
    (ys : Fin kummerArity → MvPolynomial σ ℤ) (v : σ → ℤ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ (Sum.elim ![u, m, w] ys) kummerKernelPoly) =
      MvPolynomial.eval (Sum.elim ![MvPolynomial.eval v u, MvPolynomial.eval v m,
        MvPolynomial.eval v w] (fun i ↦ MvPolynomial.eval v (ys i))) kummerKernelPoly := by
  rw [eval_bind₁_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g kummerKernelPoly) (funext fun idx ↦ ?_)
  rcases idx with i | j
  · fin_cases i
    · rfl
    · rfl
    · rfl
  · rfl

/-- **Universal `ℕ`-Compression Polynomial**: compresses an arbitrary `m`-unknown polynomial `P`
into `universalNatArity = 52` natural-number unknowns via `KroneckerMasking` and
`kummerKernelPoly`. -/
public noncomputable def compressNatPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ :=
  let P' := padPoly P
  let aP := MvPolynomial.X (Sum.inl 0)
  let uP := MvPolynomial.bind₁ ![aP] (KroneckerMasking.radixBoundPoly P') +
    MvPolynomial.X (Sum.inr (natHeadIdx 0))
  let w0P := MvPolynomial.X (Sum.inr (natHeadIdx 1))
  let h1P := MvPolynomial.X (Sum.inr (natHeadIdx 2)) - MvPolynomial.X (Sum.inr (natHeadIdx 3))
  let mMaskP := MvPolynomial.bind₁ ![uP] (KroneckerMasking.maskTargetPoly P')
  let remP := MvPolynomial.bind₁ ![aP, uP, w0P, h1P] (KroneckerMasking.convRemPoly P')
  let winP := MvPolynomial.bind₁ ![uP] (KroneckerMasking.windowBoundPoly P')
  (MvPolynomial.bind₁ (Sum.elim ![uP, mMaskP, w0P] (fun i ↦ MvPolynomial.X (Sum.inr (natKumIdx i))))
    kummerKernelPoly) ^ 2 +
    (4 * remP ^ 2 + 1 + MvPolynomial.X (Sum.inr (natHeadIdx 4)) - winP) ^ 2

/-- `compressNatPoly P` evaluates to a non-negative integer at every integer assignment. -/
public theorem eval_compressNatPoly_nonneg {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    (w : Fin universalNatArity → ℤ) :
    0 ≤ MvPolynomial.eval (Sum.elim ![a] w) (compressNatPoly P) := by
  unfold compressNatPoly
  simp only [map_add, map_pow]
  positivity

/-- **Universal Fixed-Arity Compression Theorem over `ℕ`**: for every `m : ℕ`, every
`P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ`, and every `a : ℕ`, `P(a, x) = 0` is solvable in `Fin m → ℕ`
iff `(compressNatPoly P)(a, w) = 0` is solvable in `Fin universalNatArity → ℕ`. -/
public theorem exists_eval_compressNatPoly_eq_zero_iff {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℕ) :
    (∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
      ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) (compressNatPoly P) = 0 := by
  rw [exists_eval_padPoly_eq_zero_iff P a,
    KroneckerMasking.exists_eval_eq_zero_iff_kronecker_mask (padPoly P) a]
  set P' := padPoly P
  have hB_ge2 : 2 ≤ MvPolynomial.eval ![(a : ℤ)] (KroneckerMasking.radixBoundPoly P') :=
    KroneckerMasking.two_le_eval_radixBoundPoly P' (a : ℤ)
  constructor
  · rintro ⟨U, W₀, MNat, H₁, hbound, hU_odd, hM_eq, hMW_odd, hwin⟩
    have hU_ge2 : 2 ≤ U := by exact_mod_cast le_trans hB_ge2 hbound
    set dU : ℕ := (U - MvPolynomial.eval ![(a : ℤ)] (KroneckerMasking.radixBoundPoly P')).toNat
    have hdU_eq :
        MvPolynomial.eval ![(a : ℤ)] (KroneckerMasking.radixBoundPoly P') + (dU : ℤ) = (U : ℤ) := by
      have hto := Int.toNat_of_nonneg (by linarith : 0 ≤ (U : ℤ) -
        MvPolynomial.eval ![(a : ℤ)] (KroneckerMasking.radixBoundPoly P'))
      dsimp only [dU]
      linarith
    set hPos : ℕ := H₁.toNat
    set hNeg : ℕ := (-H₁).toNat
    have hh_diff : (hPos : ℤ) - (hNeg : ℤ) = H₁ := by
      dsimp only [hPos, hNeg]
      omega
    set remVal : ℤ := MvPolynomial.eval ![(a : ℤ), (U : ℤ), (W₀ : ℤ), H₁]
      (KroneckerMasking.convRemPoly P')
    set winVal : ℤ := MvPolynomial.eval ![(U : ℤ)] (KroneckerMasking.windowBoundPoly P')
    set dWin : ℕ := (winVal - 4 * remVal ^ 2 - 1).toNat
    have hdWin_eq : 4 * remVal ^ 2 + 1 + (dWin : ℤ) - winVal = 0 := by
      have hto := Int.toNat_of_nonneg (by linarith : 0 ≤ winVal - 4 * remVal ^ 2 - 1)
      dsimp only [dWin]
      linarith
    obtain ⟨yKum, hyKum⟩ :=
      (exists_eval_kummerKernelPoly_eq_zero_iff hU_ge2).mp ⟨hU_odd, hMW_odd⟩
    refine ⟨packNat ![dU, W₀, hPos, hNeg, dWin] yKum, ?_⟩
    unfold compressNatPoly
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      eval_bind₁_kummer, eval_bind₁_fin4, eval_bind₁_fin1, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, packNat_head, packNat_kum]
    dsimp
    rw [hh_diff, hdU_eq, ← hM_eq]
    exact ⟨hyKum, hdWin_eq⟩
  · rintro ⟨w, hw⟩
    unfold compressNatPoly at hw
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero] at hw
    rcases hw with ⟨hkum, hwin_eq⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      eval_bind₁_kummer, eval_bind₁_fin4, eval_bind₁_fin1, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at hkum hwin_eq
    set uInt : ℤ := MvPolynomial.eval ![(a : ℤ)] (KroneckerMasking.radixBoundPoly P') +
      (w (natHeadIdx 0) : ℤ)
    have huInt_ge2 : 2 ≤ uInt := by
      have hnn : (0 : ℤ) ≤ (w (natHeadIdx 0) : ℤ) := Nat.cast_nonneg _
      linarith
    set U : ℕ := uInt.toNat
    have hU_cast : (U : ℤ) = uInt := Int.toNat_of_nonneg (by linarith)
    have hU_ge2 : 2 ≤ U := by exact_mod_cast (hU_cast.symm ▸ huInt_ge2 : 2 ≤ (U : ℤ))
    have hbound : MvPolynomial.eval ![(a : ℤ)] (KroneckerMasking.radixBoundPoly P') ≤ (U : ℤ) := by
      have hnn : (0 : ℤ) ≤ (w (natHeadIdx 0) : ℤ) := Nat.cast_nonneg _
      linarith [hU_cast]
    set MNat : ℕ := KroneckerMasking.radixMask P'.totalDegree _ U
    have hM_eq : (MNat : ℤ) = MvPolynomial.eval ![(U : ℤ)] (KroneckerMasking.maskTargetPoly P') :=
      (KroneckerMasking.eval_maskTargetPoly P' (by omega : 1 ≤ U)).symm
    rw [← hU_cast, ← hM_eq] at hkum
    obtain ⟨hU_odd, hMW_odd⟩ := (exists_eval_kummerKernelPoly_eq_zero_iff hU_ge2).mpr
      ⟨fun i ↦ w (natKumIdx i), hkum⟩
    rw [← hU_cast] at hwin_eq
    have hdWin_nn : (0 : ℤ) ≤ (w (natHeadIdx 4) : ℤ) := Nat.cast_nonneg _
    exact ⟨U, w (natHeadIdx 1), MNat, (w (natHeadIdx 2) : ℤ) - (w (natHeadIdx 3) : ℤ),
      hbound, hU_odd, hM_eq, hMW_odd, by linarith [hwin_eq]⟩

/-- **Universal Fixed-Arity DPRM Theorem over `ℕ`**: every computably enumerable subset `S ⊆ ℕ`
is defined by a single polynomial equation in `universalNatArity = 52` natural-number unknowns. -/
public theorem exists_fixedArity_nat_of_rePred {S : Set ℕ} (hS : REPred (· ∈ S)) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 := by
  have hS₁ : REPred (· ∈ ({v : Fin 1 → ℕ | v 0 ∈ S})) := REPred.of_manyOneReducible
    ⟨fun v : Fin 1 → ℕ ↦ v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
      fun _ ↦ Iff.rfl⟩ hS
  obtain ⟨m, P₀, hP₀⟩ :=
    MvPolynomial.isNatDiophantine_iff.mp (MvPolynomial.isNatDiophantine_of_rePred hS₁)
  refine ⟨compressNatPoly P₀, fun a ↦ ?_⟩
  have hcast : (fun i : Fin 1 ↦ ((![a] i : ℕ) : ℤ)) = ![(a : ℤ)] :=
    funext fun i ↦ Fin.eq_zero i ▸ rfl
  exact (hP₀ ![a]).trans (hcast ▸ exists_eval_compressNatPoly_eq_zero_iff P₀ a)

private lemma primrec_singleton_nat : Primrec fun a : ℕ ↦ (![a] : Fin 1 → ℕ) :=
  Primrec.fin_curry.mpr (Primrec.fst.of_eq fun p ↦ Fin.eq_zero p.2 ▸ rfl)

private lemma primrec_singleton_int_of_nat : Primrec fun a : ℕ ↦ (![(a : ℤ)] : Fin 1 → ℤ) :=
  Primrec.fin_curry.mpr ((Computability.primrec_int_ofNat.comp Primrec.fst).of_eq fun p ↦
    Fin.eq_zero p.2 ▸ rfl)

/-- Exact fixed-arity characterization of computably enumerable subsets `S ⊆ ℕ` over `ℕ`. -/
public theorem rePred_iff_exists_fixedArity_nat (S : Set ℕ) :
    REPred (· ∈ S) ↔ ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 := by
  refine ⟨exists_fixedArity_nat_of_rePred, fun ⟨P, hP⟩ ↦ ?_⟩
  have hD : MvPolynomial.IsNatDiophantine {v : Fin 1 → ℕ | v 0 ∈ S} := by
    refine MvPolynomial.isNatDiophantine_iff.mpr ⟨universalNatArity, P, fun v ↦ ?_⟩
    have hv : (fun i : Fin 1 ↦ (v i : ℤ)) = ![(v 0 : ℤ)] := List.ofFn_inj.mp rfl
    simpa only [Set.mem_ofPred_eq, hv] using hP (v 0)
  exact REPred.of_manyOneReducible ⟨fun a ↦ ![a], primrec_singleton_nat.to_comp, fun _ ↦ Iff.rfl⟩
    hD.rePred

/-! ### 4. Mixed-Constraint `RelationCombining` Compression and Universal `ℤ` Bounds -/

private noncomputable def liftOrigFin {n m extra : ℕ}
    (Q : MvPolynomial (Fin n ⊕ Fin m) ℤ) : MvPolynomial (Fin n ⊕ Fin (m + extra)) ℤ :=
  MvPolynomial.rename (Sum.map id (Fin.castAdd extra)) Q

private lemma eval_liftOrigFin {n m extra : ℕ} (Q : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (x : Fin n → ℤ) (y : Fin (m + extra) → ℤ) :
    MvPolynomial.eval (Sum.elim x y) (liftOrigFin Q) =
      MvPolynomial.eval (Sum.elim x fun i : Fin m ↦ y (Fin.castAdd extra i)) Q := by
  unfold liftOrigFin
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun s ↦ ?_)
  rcases s with i | j
  · rfl
  · rfl

private def lagrFinIdx {m r tail : ℕ} (j : Fin r) (t : Fin 3) : Fin (m + (r * 3 + tail)) :=
  Fin.natAdd m (Fin.castAdd tail (finProdFinEquiv (j, t)))

private def mixedTailIdx {m r tail : ℕ} (c : Fin tail) : Fin (m + (r * 3 + tail)) :=
  Fin.natAdd m (Fin.natAdd (r * 3) c)

private def packMixed {m r tail : ℕ} (z : Fin m → ℤ) (U : Fin r → Fin 3 → ℤ)
    (tl : Fin tail → ℤ) : Fin (m + (r * 3 + tail)) → ℤ :=
  Fin.append z (Fin.append (fun p ↦ U (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) tl)

private lemma packMixed_orig {m r tail : ℕ} (z : Fin m → ℤ) (U : Fin r → Fin 3 → ℤ)
    (tl : Fin tail → ℤ) : (fun i : Fin m ↦ packMixed z U tl (Fin.castAdd (r * 3 + tail) i)) = z :=
  funext fun i ↦ by simp only [packMixed, Fin.append_left]

private lemma packMixed_lagr {m r tail : ℕ} (z : Fin m → ℤ) (U : Fin r → Fin 3 → ℤ)
    (tl : Fin tail → ℤ) (j : Fin r) (t : Fin 3) :
    packMixed z U tl (lagrFinIdx j t) = U j t := by
  simp only [packMixed, lagrFinIdx, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]

private lemma packMixed_tail {m r tail : ℕ} (z : Fin m → ℤ) (U : Fin r → Fin 3 → ℤ)
    (tl : Fin tail → ℤ) (c : Fin tail) :
    packMixed z U tl (mixedTailIdx c) = tl c := by
  simp only [packMixed, mixedTailIdx, Fin.append_right]

private lemma eval_mixedAppend {n m k r tail : ℕ} (B : Fin k → MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (G : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) (x : Fin n → ℤ)
    (y : Fin (m + (r * 3 + tail)) → ℤ) :
    (fun idx : Fin (k + r) ↦ MvPolynomial.eval (Sum.elim x y)
      (Fin.append (fun i ↦ liftOrigFin (B i))
        (fun j ↦ liftOrigFin (G j) -
          (MvPolynomial.X (Sum.inr (lagrFinIdx j 0))) ^ 2 -
          (MvPolynomial.X (Sum.inr (lagrFinIdx j 1))) ^ 2 -
          (MvPolynomial.X (Sum.inr (lagrFinIdx j 2))) ^ 2) idx)) =
      Fin.append (fun i ↦ MvPolynomial.eval (Sum.elim x fun i' ↦ y (Fin.castAdd _ i')) (B i))
        (fun j ↦ MvPolynomial.eval (Sum.elim x fun i' ↦ y (Fin.castAdd _ i')) (G j) -
          (y (lagrFinIdx j 0)) ^ 2 - (y (lagrFinIdx j 1)) ^ 2 - (y (lagrFinIdx j 2)) ^ 2) := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [Fin.append_left, eval_liftOrigFin]
  · simp only [Fin.append_right, map_sub, map_pow, eval_liftOrigFin, MvPolynomial.eval_X,
      Sum.elim_inr]

/-- **Mixed Equation + `k`-Square + `r`-Non-Negativity Combiner (Nonzero Last Unknown)**:
combines `E = 0`, `∀ i, IsSquare (B i)`, and `∀ j, 0 ≤ G j` into one polynomial equation in
`m + (r * 3 + 2)` integer unknowns with nonzero last unknown. -/
public noncomputable def combineEqSquaresNonnegNonzeroPoly {n m k r : ℕ}
    (E : MvPolynomial (Fin n ⊕ Fin m) ℤ) (B : Fin k → MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (G : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    MvPolynomial (Fin n ⊕ Fin (m + (r * 3 + 2))) ℤ :=
  let bLift : Fin k → MvPolynomial (Fin n ⊕ Fin (m + (r * 3 + 2))) ℤ := fun i ↦ liftOrigFin (B i)
  let gLift : Fin r → MvPolynomial (Fin n ⊕ Fin (m + (r * 3 + 2))) ℤ := fun j ↦ liftOrigFin (G j) -
    (MvPolynomial.X (Sum.inr (lagrFinIdx j 0))) ^ 2 -
    (MvPolynomial.X (Sum.inr (lagrFinIdx j 1))) ^ 2 -
    (MvPolynomial.X (Sum.inr (lagrFinIdx j 2))) ^ 2
  let mVar := MvPolynomial.X (Sum.inr (mixedTailIdx (0 : Fin 2)))
  let sVar := MvPolynomial.X (Sum.inr (mixedTailIdx (1 : Fin 2)))
  (liftOrigFin E) ^ 2 +
    (RelationCombining.substCombinePoly (Fin.append bLift gLift) sVar 0 mVar) ^ 2

private lemma mixedTail_one_eq_last (m r : ℕ) :
    mixedTailIdx (m := m) (r := r) (1 : Fin 2) = Fin.last (m + (r * 3 + 1)) := by
  ext
  simp only [mixedTailIdx, Fin.val_natAdd, Fin.val_last]
  rfl

/-- **Simultaneous Equation, Square, and Non-Negativity Compression Theorem (`z_last ≠ 0`)**:
over `ℤ`, `E(x, z) = 0 ∧ (∀ i, IsSquare (B_i(x, z))) ∧ (∀ j, 0 ≤ G_j(x, z))` is solvable in
`z : Fin m → ℤ` iff `combineEqSquaresNonnegNonzeroPoly E B G` vanishes with nonzero last unknown. -/
public theorem exists_int_nonzero_of_poly_squares_nonneg {n m k r : ℕ}
    (E : MvPolynomial (Fin n ⊕ Fin m) ℤ) (B : Fin k → MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (G : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) (x : Fin n → ℤ) :
    (∃ z : Fin m → ℤ, MvPolynomial.eval (Sum.elim x z) E = 0 ∧
        (∀ i : Fin k, IsSquare (MvPolynomial.eval (Sum.elim x z) (B i))) ∧
        ∀ j : Fin r, 0 ≤ MvPolynomial.eval (Sum.elim x z) (G j)) ↔
      ∃ y : Fin (m + (r * 3 + 2)) → ℤ,
        MvPolynomial.eval (Sum.elim x y) (combineEqSquaresNonnegNonzeroPoly E B G) = 0 ∧
          y (Fin.last (m + (r * 3 + 1))) ≠ 0 := by
  constructor
  · rintro ⟨z, hE, hB, hG⟩
    obtain ⟨U, M, hcomb⟩ := (RelationCombining.exists_eval_combinePoly_squares_nonneg_iff
      (fun i ↦ MvPolynomial.eval (Sum.elim x z) (B i))
      (fun j ↦ MvPolynomial.eval (Sum.elim x z) (G j))
      (by decide : (1 : ℤ) ≠ 0)).mpr ⟨hB, hG, dvd_zero 1⟩
    refine ⟨packMixed z U ![M, 1], ?_, ?_⟩
    · unfold combineEqSquaresNonnegNonzeroPoly
      rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, eval_liftOrigFin,
        RelationCombining.eval_substCombinePoly, eval_mixedAppend]
      simp only [packMixed_orig, packMixed_lagr, packMixed_tail, MvPolynomial.eval_X, Sum.elim_inr,
        map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, hE]
      exact ⟨trivial, hcomb⟩
    · rw [← mixedTail_one_eq_last, packMixed_tail, Matrix.cons_val_one]
      decide
  · rintro ⟨y, hy0, hlast_ne⟩
    unfold combineEqSquaresNonnegNonzeroPoly at hy0
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, eval_liftOrigFin,
      RelationCombining.eval_substCombinePoly, eval_mixedAppend] at hy0
    rcases hy0 with ⟨hE0, hcomb0⟩
    simp only [MvPolynomial.eval_X, Sum.elim_inr, map_zero, mixedTail_one_eq_last] at hcomb0
    obtain ⟨hB, hG, -⟩ := (RelationCombining.exists_eval_combinePoly_squares_nonneg_iff
      (fun i ↦ MvPolynomial.eval (Sum.elim x fun i' ↦ y (Fin.castAdd _ i')) (B i))
      (fun j ↦ MvPolynomial.eval (Sum.elim x fun i' ↦ y (Fin.castAdd _ i')) (G j)) hlast_ne).mp
      ⟨fun j t ↦ y (lagrFinIdx j t), y (mixedTailIdx (0 : Fin 2)), hcomb0⟩
    exact ⟨fun i ↦ y (Fin.castAdd _ i), hE0, hB, hG⟩

/-- **Mixed Equation + `k`-Square + `r`-Non-Negativity Combiner (Unrestricted `ℤ` Unknowns)**:
replaces `T = 0` by `(2 * R + 1) * (3 * R + 1)` in `+ 1` variable `R`, eliminating `z_last ≠ 0`. -/
public noncomputable def combineEqSquaresNonnegPoly {n m k r : ℕ}
    (E : MvPolynomial (Fin n ⊕ Fin m) ℤ) (B : Fin k → MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (G : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    MvPolynomial (Fin n ⊕ Fin (m + (r * 3 + 3))) ℤ :=
  let bLift : Fin k → MvPolynomial (Fin n ⊕ Fin (m + (r * 3 + 3))) ℤ := fun i ↦ liftOrigFin (B i)
  let gLift : Fin r → MvPolynomial (Fin n ⊕ Fin (m + (r * 3 + 3))) ℤ := fun j ↦ liftOrigFin (G j) -
    (MvPolynomial.X (Sum.inr (lagrFinIdx j 0))) ^ 2 -
    (MvPolynomial.X (Sum.inr (lagrFinIdx j 1))) ^ 2 -
    (MvPolynomial.X (Sum.inr (lagrFinIdx j 2))) ^ 2
  let rVar := MvPolynomial.X (Sum.inr (mixedTailIdx (0 : Fin 3)))
  let mVar := MvPolynomial.X (Sum.inr (mixedTailIdx (1 : Fin 3)))
  let sVar := MvPolynomial.X (Sum.inr (mixedTailIdx (2 : Fin 3)))
  (liftOrigFin E) ^ 2 +
    (RelationCombining.substCombinePoly (Fin.append bLift gLift) sVar
      ((2 * rVar + 1) * (3 * rVar + 1)) mVar) ^ 2

/-- **Unconditional Equation, Square, and Non-Negativity Compression Theorem over `ℤ`**:
`E(x, z) = 0 ∧ (∀ i, IsSquare (B_i(x, z))) ∧ (∀ j, 0 ≤ G_j(x, z))` is solvable in `z : Fin m → ℤ`
iff `combineEqSquaresNonnegPoly E B G` vanishes at some `y : Fin (m + (r * 3 + 3)) → ℤ`. -/
public theorem exists_int_of_poly_squares_nonneg {n m k r : ℕ}
    (E : MvPolynomial (Fin n ⊕ Fin m) ℤ) (B : Fin k → MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (G : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) (x : Fin n → ℤ) :
    (∃ z : Fin m → ℤ, MvPolynomial.eval (Sum.elim x z) E = 0 ∧
        (∀ i : Fin k, IsSquare (MvPolynomial.eval (Sum.elim x z) (B i))) ∧
        ∀ j : Fin r, 0 ≤ MvPolynomial.eval (Sum.elim x z) (G j)) ↔
      ∃ y : Fin (m + (r * 3 + 3)) → ℤ,
        MvPolynomial.eval (Sum.elim x y) (combineEqSquaresNonnegPoly E B G) = 0 := by
  constructor
  · rintro ⟨z, hE, hB, hG⟩
    obtain ⟨U, R, M, hcomb⟩ := (RelationCombining.exists_eval_combinePoly_squares_nonneg_nonzero_iff
      (fun i ↦ MvPolynomial.eval (Sum.elim x z) (B i))
      (fun j ↦ MvPolynomial.eval (Sum.elim x z) (G j)) (1 : ℤ)).mpr ⟨hB, hG, by decide⟩
    refine ⟨packMixed z U ![R, M, 1], ?_⟩
    unfold combineEqSquaresNonnegPoly
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, eval_liftOrigFin,
      RelationCombining.eval_substCombinePoly, eval_mixedAppend]
    have ht2 : (![R, M, (1 : ℤ)] : Fin 3 → ℤ) 2 = 1 := rfl
    simp only [packMixed_orig, packMixed_lagr, packMixed_tail, map_mul, map_add, map_one,
      map_ofNat, MvPolynomial.eval_X, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      ht2, hE]
    exact ⟨trivial, hcomb⟩
  · rintro ⟨y, hy0⟩
    unfold combineEqSquaresNonnegPoly at hy0
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, eval_liftOrigFin,
      RelationCombining.eval_substCombinePoly, eval_mixedAppend] at hy0
    rcases hy0 with ⟨hE0, hcomb0⟩
    simp only [map_mul, map_add, map_one, map_ofNat, MvPolynomial.eval_X, Sum.elim_inr] at hcomb0
    obtain ⟨hB, hG, -⟩ := (RelationCombining.exists_eval_combinePoly_squares_nonneg_nonzero_iff
      (fun i ↦ MvPolynomial.eval (Sum.elim x fun i' ↦ y (Fin.castAdd _ i')) (B i))
      (fun j ↦ MvPolynomial.eval (Sum.elim x fun i' ↦ y (Fin.castAdd _ i')) (G j))
      (y (mixedTailIdx (2 : Fin 3)))).mp
      ⟨fun j t ↦ y (lagrFinIdx j t), y (mixedTailIdx (0 : Fin 3)),
        y (mixedTailIdx (1 : Fin 3)), hcomb0⟩
    exact ⟨fun i ↦ y (Fin.castAdd _ i), hE0, hB, hG⟩

/-- **Standalone Nonzero-Constraint Elimination over `ℤ`**: eliminates `z (Fin.last m) ≠ 0` from
any polynomial `F : MvPolynomial (Fin n ⊕ Fin (m + 1)) ℤ` using `+ 2` integer unknowns `(R, M)`. -/
public noncomputable def elimLastNonzeroPoly {n m : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin (m + 1)) ℤ) : MvPolynomial (Fin n ⊕ Fin ((m + 1) + 2)) ℤ :=
  let sVar := MvPolynomial.X (Sum.inr (Fin.castAdd 2 (Fin.last m)))
  let rVar := MvPolynomial.X (Sum.inr (Fin.natAdd (m + 1) (0 : Fin 2)))
  let mVar := MvPolynomial.X (Sum.inr (Fin.natAdd (m + 1) (1 : Fin 2)))
  (liftOrigFin F) ^ 2 +
    (RelationCombining.substCombinePoly Fin.elim0 sVar ((2 * rVar + 1) * (3 * rVar + 1)) mVar) ^ 2

/-- Any nonzero-last-unknown Diophantine equation in `m + 1` integer unknowns reduces equivalently
to an unrestricted integer equation in `(m + 1) + 2` unknowns via `elimLastNonzeroPoly`. -/
public theorem exists_eval_elimLastNonzeroPoly_eq_zero_iff {n m : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin (m + 1)) ℤ) (x : Fin n → ℤ) :
    (∃ z : Fin (m + 1) → ℤ, MvPolynomial.eval (Sum.elim x z) F = 0 ∧ z (Fin.last m) ≠ 0) ↔
      ∃ y : Fin ((m + 1) + 2) → ℤ,
        MvPolynomial.eval (Sum.elim x y) (elimLastNonzeroPoly F) = 0 := by
  constructor
  · rintro ⟨z, hF, hz_ne⟩
    obtain ⟨R, M, hcomb⟩ :=
      (RelationCombining.exists_eval_combinePoly_coprimeLinear_iff Fin.elim0 (z (Fin.last m))).mpr
        ⟨fun i ↦ Fin.elim0 i, hz_ne⟩
    let y : Fin ((m + 1) + 2) → ℤ := Fin.append z ![R, M]
    refine ⟨y, ?_⟩
    unfold elimLastNonzeroPoly
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, eval_liftOrigFin,
      RelationCombining.eval_substCombinePoly]
    have hy_orig : (fun i : Fin (m + 1) ↦ y (Fin.castAdd 2 i)) = z := funext fun i ↦ by simp [y]
    have hempty : (fun i : Fin 0 ↦ MvPolynomial.eval (Sum.elim x y) (Fin.elim0 i)) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    rw [hy_orig, hF]
    refine ⟨rfl, ?_⟩
    simpa only [map_mul, map_add, map_one, map_ofNat, MvPolynomial.eval_X, Sum.elim_inr,
      hempty, y, Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      using hcomb
  · rintro ⟨y, hy0⟩
    unfold elimLastNonzeroPoly at hy0
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, eval_liftOrigFin,
      RelationCombining.eval_substCombinePoly] at hy0
    rcases hy0 with ⟨hF0, hcomb0⟩
    have hempty : (fun i : Fin 0 ↦ MvPolynomial.eval (Sum.elim x y) (Fin.elim0 i)) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    simp only [map_mul, map_add, map_one, map_ofNat, MvPolynomial.eval_X, Sum.elim_inr,
      hempty] at hcomb0
    obtain ⟨-, hs_ne⟩ := (RelationCombining.exists_eval_combinePoly_coprimeLinear_iff Fin.elim0
      (y (Fin.castAdd 2 (Fin.last m)))).mp
      ⟨y (Fin.natAdd (m + 1) 0), y (Fin.natAdd (m + 1) 1), hcomb0⟩
    exact ⟨fun i ↦ y (Fin.castAdd 2 i), hF0, hs_ne⟩

/-- Universal existential integer arity (`210`) with nonzero last unknown (`z_last ≠ 0`). -/
@[expose] public def universalIntNonzeroArity : ℕ :=
  universalNatArity + (universalNatArity * 3 + 2)

/-- Explicit numeral value `universalIntNonzeroArity = 210`. -/
@[scoped simp] public theorem universalIntNonzeroArity_eq : universalIntNonzeroArity = 210 := by rfl

/-- Universal unrestricted existential integer arity (`211`). -/
@[expose] public def universalIntArity : ℕ := universalNatArity + (universalNatArity * 3 + 3)

/-- Explicit numeral value `universalIntArity = 211`. -/
@[scoped simp] public theorem universalIntArity_eq : universalIntArity = 211 := by rfl

/-- **Universal Nonzero-Constrained `ℤ`-Compression Polynomial** (`210` integer unknowns). -/
public noncomputable def compressIntNonzeroPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1 ⊕ Fin universalIntNonzeroArity) ℤ :=
  combineEqSquaresNonnegNonzeroPoly (compressNatPoly P) Fin.elim0
    fun j : Fin universalNatArity ↦ MvPolynomial.X (Sum.inr j)

/-- **Universal Unrestricted `ℤ`-Compression Polynomial** (`211` unrestricted integer unknowns). -/
public noncomputable def compressIntPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1 ⊕ Fin universalIntArity) ℤ :=
  combineEqSquaresNonnegPoly (compressNatPoly P) Fin.elim0
    fun j : Fin universalNatArity ↦ MvPolynomial.X (Sum.inr j)

private lemma exists_nat_eval_iff_int_nonneg {N : ℕ} (Q : MvPolynomial (Fin 1 ⊕ Fin N) ℤ) (a : ℕ) :
    (∃ w : Fin N → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) Q = 0) ↔
      ∃ z : Fin N → ℤ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) Q = 0 ∧
        (∀ i : Fin 0, IsSquare (MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (Fin.elim0 i))) ∧
        ∀ j : Fin N, 0 ≤ MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (MvPolynomial.X (Sum.inr j)) :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨fun j ↦ (w j : ℤ), hw, fun i ↦ Fin.elim0 i, fun j ↦ by
      simp only [MvPolynomial.eval_X, Sum.elim_inr]
      exact Nat.cast_nonneg (w j)⟩,
   fun ⟨z, hz, _, hnn⟩ ↦ ⟨fun j ↦ (z j).toNat, by
      have hcast : (fun j : Fin N ↦ (((z j).toNat : ℕ) : ℤ)) = z := funext fun j ↦ by
        have hj := hnn j
        simp only [MvPolynomial.eval_X, Sum.elim_inr] at hj
        exact Int.toNat_of_nonneg hj
      rwa [hcast]⟩⟩

/-- **Universal Fixed-Arity Compression over `ℤ` (`z_last ≠ 0`)**: every `ℕ`-Diophantine equation
`P(a, x) = 0` compresses equivalently to `(compressIntNonzeroPoly P)(a, z) = 0 ∧ z_last ≠ 0`. -/
public theorem exists_eval_compressIntNonzeroPoly_eq_zero_iff {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℕ) :
    (∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
      ∃ z : Fin universalIntNonzeroArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (compressIntNonzeroPoly P) = 0 ∧
          z (Fin.last _) ≠ 0 := by
  rw [exists_eval_compressNatPoly_eq_zero_iff P a,
    exists_nat_eval_iff_int_nonneg (compressNatPoly P) a]
  exact exists_int_nonzero_of_poly_squares_nonneg (compressNatPoly P) Fin.elim0
    (fun j : Fin universalNatArity ↦ MvPolynomial.X (Sum.inr j)) ![(a : ℤ)]

/-- **Universal Fixed-Arity Compression over `ℤ` (Unrestricted)**: every `ℕ`-Diophantine equation
`P(a, x) = 0` compresses equivalently to `(compressIntPoly P)(a, z) = 0` in `211` `ℤ`-unknowns. -/
public theorem exists_eval_compressIntPoly_eq_zero_iff {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℕ) :
    (∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
      ∃ z : Fin universalIntArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (compressIntPoly P) = 0 := by
  rw [exists_eval_compressNatPoly_eq_zero_iff P a,
    exists_nat_eval_iff_int_nonneg (compressNatPoly P) a]
  exact exists_int_of_poly_squares_nonneg (compressNatPoly P) Fin.elim0
    (fun j : Fin universalNatArity ↦ MvPolynomial.X (Sum.inr j)) ![(a : ℤ)]

/-- **Universal Fixed-Arity DPRM Theorem over `ℤ` (`z_last ≠ 0`)** (`210` integer unknowns). -/
public theorem exists_fixedArity_int_nonzero_of_rePred {S : Set ℕ} (hS : REPred (· ∈ S)) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntNonzeroArity) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin universalIntNonzeroArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z (Fin.last _) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := exists_fixedArity_nat_of_rePred hS
  exact ⟨compressIntNonzeroPoly Q, fun a ↦
    (hQ a).trans (exists_eval_compressIntNonzeroPoly_eq_zero_iff Q a)⟩

/-- Exact nonzero-constrained fixed-arity `ℤ`-characterization of computably enumerable `S ⊆ ℕ`. -/
public theorem rePred_iff_exists_fixedArity_int_nonzero (S : Set ℕ) :
    REPred (· ∈ S) ↔ ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntNonzeroArity) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin universalIntNonzeroArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z (Fin.last _) ≠ 0 := by
  refine ⟨exists_fixedArity_int_nonzero_of_rePred, fun ⟨P, hP⟩ ↦ ?_⟩
  have hInt : MvPolynomial.IsIntDiophantine {x : Fin 1 → ℤ |
      ∃ z : Fin universalIntNonzeroArity → ℤ,
        MvPolynomial.eval (Sum.elim x z) P = 0 ∧ z (Fin.last _) ≠ 0} :=
    MvPolynomial.isIntDiophantine_iff.mpr ⟨universalIntNonzeroArity + 2,
      elimLastNonzeroPoly P, fun x ↦ exists_eval_elimLastNonzeroPoly_eq_zero_iff P x⟩
  exact REPred.of_manyOneReducible
    ⟨fun a ↦ ![(a : ℤ)], primrec_singleton_int_of_nat.to_comp, fun a ↦ hP a⟩ hInt.rePred

/-- **Universal Fixed-Arity DPRM Theorem over `ℤ` (Unrestricted)** (`211` integer unknowns). -/
public theorem exists_fixedArity_int_of_rePred {S : Set ℕ} (hS : REPred (· ∈ S)) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntArity) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin universalIntArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 := by
  obtain ⟨Q, hQ⟩ := exists_fixedArity_nat_of_rePred hS
  exact ⟨compressIntPoly Q, fun a ↦ (hQ a).trans (exists_eval_compressIntPoly_eq_zero_iff Q a)⟩

/-- Exact unrestricted fixed-arity `ℤ`-characterization of computably enumerable subsets `S ⊆ ℕ`. -/
public theorem rePred_iff_exists_fixedArity_int (S : Set ℕ) :
    REPred (· ∈ S) ↔ ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntArity) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin universalIntArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 := by
  refine ⟨exists_fixedArity_int_of_rePred, fun ⟨P, hP⟩ ↦ ?_⟩
  have hInt : MvPolynomial.IsIntDiophantine {x : Fin 1 → ℤ |
      ∃ z : Fin universalIntArity → ℤ, MvPolynomial.eval (Sum.elim x z) P = 0} :=
    MvPolynomial.isIntDiophantine_iff.mpr ⟨universalIntArity, P, fun _ ↦ Iff.rfl⟩
  exact REPred.of_manyOneReducible
    ⟨fun a ↦ ![(a : ℤ)], primrec_singleton_int_of_nat.to_comp, fun a ↦ hP a⟩ hInt.rePred

/-! ### 5. Fixed-Arity Hilbert's Tenth Problem Corollaries and Hypothesis Sharpness -/

/-- Specializes parameter `Sum.inl 0` of `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ` at `a : ℤ`. -/
public noncomputable def specializeParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    MvPolynomial (Fin m) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ MvPolynomial.C a) MvPolynomial.X) P

/-- Evaluating `specializeParam P a` at `x` agrees with evaluating `P` at `Sum.elim ![a] x`. -/
@[scoped simp] public theorem eval_specializeParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℤ) (x : Fin m → ℤ) :
    MvPolynomial.eval x (specializeParam P a) = MvPolynomial.eval (Sum.elim ![a] x) P := by
  unfold specializeParam
  change ((MvPolynomial.eval x).comp
    (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ MvPolynomial.C a) MvPolynomial.X))) P =
    MvPolynomial.eval (Sum.elim ![a] x) P
  congr 1
  apply MvPolynomial.ringHom_ext'
  · ext r
    simp
  · rintro (i | j)
    · rw [Fin.eq_zero i]
      simp
    · simp

/-- `specializeParam` preserves constant polynomials `MvPolynomial.C c`. -/
@[scoped simp] public theorem specializeParam_C {m : ℕ} (c a : ℤ) :
    specializeParam (MvPolynomial.C c : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) a = MvPolynomial.C c := by
  simp [specializeParam]

/-- `specializeParam` maps the parameter variable `Sum.inl i` to `MvPolynomial.C a`. -/
@[scoped simp] public theorem specializeParam_X_inl {m : ℕ} (i : Fin 1) (a : ℤ) :
    specializeParam (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) a =
      MvPolynomial.C a := by simp [specializeParam]

/-- `specializeParam` maps each unknown variable `Sum.inr j` to `MvPolynomial.X j`. -/
@[scoped simp] public theorem specializeParam_X_inr {m : ℕ} (j : Fin m) (a : ℤ) :
    specializeParam (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) a =
      MvPolynomial.X j := by simp [specializeParam]

/-- For every fixed `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ`, `a ↦ specializeParam P (a : ℤ)` is
computable from `ℕ` into `MvPolynomial (Fin m) ℤ`. -/
public theorem computable_specializeParam_nat {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    Computable fun a : ℕ ↦ specializeParam P (a : ℤ) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact (Computable.const (MvPolynomial.C c)).of_eq fun a ↦
      (specializeParam_C c (a : ℤ)).symm
  | add p q ihp ihq => exact (ihp.add ihq).of_eq fun a ↦ by simp [specializeParam]
  | mul_X p s ih =>
    rcases s with i | j
    · exact (ih.mul ((MvPolynomial.computable_C_fin m).comp
        Computability.primrec_int_ofNat.to_comp)).of_eq fun a ↦ by simp [specializeParam]
    · exact (ih.mul (Computable.const (MvPolynomial.X j))).of_eq fun a ↦ by simp [specializeParam]

/-- **Fixed-Arity Undecidable Parametric Equation over `ℕ`** (`52` natural-number unknowns). -/
public theorem exists_noncomputable_rePred_fixedArity_nat :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ,
      ¬ ComputablePred fun a : ℕ ↦ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 := by
  obtain ⟨P, hP⟩ :=
    exists_fixedArity_nat_of_rePred Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  exact ⟨P, fun hcomp ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
      (hcomp.of_eq fun a ↦ (hP a).symm)⟩

/-- **Fixed-Arity Hilbert's Tenth Problem over `ℕ`**: deciding natural-number solvability of
polynomials in `MvPolynomial (Fin universalNatArity) ℤ` (`52` unknowns) is undecidable. -/
public theorem not_computablePred_exists_eval_fin_nat_universal :
    ¬ ComputablePred fun F : MvPolynomial (Fin universalNatArity) ℤ ↦
      ∃ w : Fin universalNatArity → ℕ, MvPolynomial.eval (fun j ↦ (w j : ℤ)) F = 0 := by
  intro hcomp
  obtain ⟨P, hP_undec⟩ := exists_noncomputable_rePred_fixedArity_nat
  refine hP_undec (ComputablePred.computable_of_manyOneReducible
    ⟨fun a : ℕ ↦ specializeParam P (a : ℤ), computable_specializeParam_nat P, fun a ↦ ?_⟩ hcomp)
  simp only [eval_specializeParam]

/-- **Fixed-Arity Undecidable Parametric Equation over `ℤ` (`z_last ≠ 0`)** (`210` unknowns). -/
public theorem exists_noncomputable_rePred_fixedArity_int_nonzero :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntNonzeroArity) ℤ,
      ¬ ComputablePred fun a : ℕ ↦ ∃ z : Fin universalIntNonzeroArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z (Fin.last _) ≠ 0 := by
  obtain ⟨P, hP⟩ :=
    exists_fixedArity_int_nonzero_of_rePred Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  exact ⟨P, fun hcomp ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
      (hcomp.of_eq fun a ↦ (hP a).symm)⟩

/-- **Fixed-Arity Hilbert's Tenth Problem over `ℤ` (`z_last ≠ 0`)**: deciding solvability with
nonzero last unknown in `MvPolynomial (Fin universalIntNonzeroArity) ℤ` (`210` unknowns) is
undecidable. -/
public theorem not_computablePred_exists_eval_fin_int_nonzero_universal :
    ¬ ComputablePred fun F : MvPolynomial (Fin universalIntNonzeroArity) ℤ ↦
      ∃ z : Fin universalIntNonzeroArity → ℤ, MvPolynomial.eval z F = 0 ∧ z (Fin.last _) ≠ 0 := by
  intro hcomp
  obtain ⟨P, hP_undec⟩ := exists_noncomputable_rePred_fixedArity_int_nonzero
  refine hP_undec (ComputablePred.computable_of_manyOneReducible
    ⟨fun a : ℕ ↦ specializeParam P (a : ℤ), computable_specializeParam_nat P, fun a ↦ ?_⟩ hcomp)
  simp only [eval_specializeParam]

/-- **Fixed-Arity Undecidable Parametric Equation over `ℤ` (Unrestricted)** (`211` unknowns). -/
public theorem exists_noncomputable_rePred_fixedArity_int :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntArity) ℤ,
      ¬ ComputablePred fun a : ℕ ↦ ∃ z : Fin universalIntArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 := by
  obtain ⟨P, hP⟩ :=
    exists_fixedArity_int_of_rePred Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  exact ⟨P, fun hcomp ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
      (hcomp.of_eq fun a ↦ (hP a).symm)⟩

/-- **Fixed-Arity Hilbert's Tenth Problem over `ℤ` (Unrestricted)**: deciding integer solvability
of polynomials in `MvPolynomial (Fin universalIntArity) ℤ` (`211` unknowns) is undecidable. -/
public theorem not_computablePred_exists_eval_fin_int_universal :
    ¬ ComputablePred fun F : MvPolynomial (Fin universalIntArity) ℤ ↦
      ∃ z : Fin universalIntArity → ℤ, MvPolynomial.eval z F = 0 := by
  intro hcomp
  obtain ⟨P, hP_undec⟩ := exists_noncomputable_rePred_fixedArity_int
  refine hP_undec (ComputablePred.computable_of_manyOneReducible
    ⟨fun a : ℕ ↦ specializeParam P (a : ℤ), computable_specializeParam_nat P, fun a ↦ ?_⟩ hcomp)
  simp only [eval_specializeParam]

/-- **Sharpness of `REPred` over `ℕ`**: `(diagonalHaltingSet)ᶜ` admits no Diophantine
representation at `universalNatArity`. -/
public theorem not_exists_fixedArity_nat_diagonalHaltingCompl :
    ¬ ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ, ∀ a : ℕ,
      a ∈ (Nat.Partrec.diagonalHaltingSet)ᶜ ↔ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 := by
  intro hex
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not
    ((rePred_iff_exists_fixedArity_nat (Nat.Partrec.diagonalHaltingSet)ᶜ).mpr hex)

/-- **Sharpness of `REPred` over `ℤ` (`z_last ≠ 0`)**: `(diagonalHaltingSet)ᶜ` admits no
nonzero-constrained integer Diophantine representation at `universalIntNonzeroArity`. -/
public theorem not_exists_fixedArity_int_nonzero_diagonalHaltingCompl :
    ¬ ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntNonzeroArity) ℤ, ∀ a : ℕ,
      a ∈ (Nat.Partrec.diagonalHaltingSet)ᶜ ↔ ∃ z : Fin universalIntNonzeroArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z (Fin.last _) ≠ 0 := by
  intro hex
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not
    ((rePred_iff_exists_fixedArity_int_nonzero (Nat.Partrec.diagonalHaltingSet)ᶜ).mpr hex)

/-- **Sharpness of `REPred` over `ℤ` (Unrestricted)**: `(diagonalHaltingSet)ᶜ` admits no
unrestricted integer Diophantine representation at `universalIntArity`. -/
public theorem not_exists_fixedArity_int_diagonalHaltingCompl :
    ¬ ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntArity) ℤ, ∀ a : ℕ,
      a ∈ (Nat.Partrec.diagonalHaltingSet)ᶜ ↔ ∃ z : Fin universalIntArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 := by
  intro hex
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not
    ((rePred_iff_exists_fixedArity_int (Nat.Partrec.diagonalHaltingSet)ᶜ).mpr hex)

/-- Concrete ground witness: `∅ : Set ℕ` is represented at `universalNatArity` by `1`. -/
public theorem exists_fixedArity_nat_empty :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ, ∀ a : ℕ,
      a ∈ (∅ : Set ℕ) ↔ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 :=
  ⟨1, fun _ ↦ by simp⟩

/-- Concrete ground witness: `Set.univ : Set ℕ` is represented at `universalNatArity` by `0`. -/
public theorem exists_fixedArity_nat_univ :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ, ∀ a : ℕ,
      a ∈ (Set.univ : Set ℕ) ↔ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 :=
  ⟨0, fun _ ↦ ⟨fun _ ↦ ⟨fun _ ↦ 0, by simp⟩, fun _ ↦ trivial⟩⟩

/-- Concrete ground witness over `ℕ`: every `s : Finset ℕ` is represented at `universalNatArity`. -/
public theorem exists_fixedArity_nat_finset (s : Finset ℕ) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalNatArity) ℤ, ∀ a : ℕ,
      a ∈ (s : Set ℕ) ↔ ∃ w : Fin universalNatArity → ℕ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 := by
  refine ⟨∏ b ∈ s, (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C (b : ℤ)), fun a ↦ ?_⟩
  simp only [Finset.mem_coe, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Sum.elim_inl, Matrix.cons_val_zero, Finset.prod_eq_zero_iff, sub_eq_zero]
  exact ⟨fun ha ↦ ⟨fun _ ↦ 0, a, ha, rfl⟩, fun ⟨_, b, hb, hab⟩ ↦ (Int.ofNat.inj hab) ▸ hb⟩

/-- Concrete ground witness over `ℤ`: every `s : Finset ℕ` is represented at `universalIntArity`. -/
public theorem exists_fixedArity_int_finset (s : Finset ℕ) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin universalIntArity) ℤ, ∀ a : ℕ,
      a ∈ (s : Set ℕ) ↔ ∃ z : Fin universalIntArity → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 := by
  refine ⟨∏ b ∈ s, (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C (b : ℤ)), fun a ↦ ?_⟩
  simp only [Finset.mem_coe, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Sum.elim_inl, Matrix.cons_val_zero, Finset.prod_eq_zero_iff, sub_eq_zero]
  exact ⟨fun ha ↦ ⟨fun _ ↦ 0, a, ha, rfl⟩, fun ⟨_, b, hb, hab⟩ ↦ (Int.ofNat.inj hab) ▸ hb⟩

end UniversalArityBound

end
