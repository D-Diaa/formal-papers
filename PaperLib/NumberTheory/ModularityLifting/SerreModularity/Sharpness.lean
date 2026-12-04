module

public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs
public import Mathlib.FieldTheory.KrullTopology

import PaperLib.NumberTheory.ModularityLifting.SerreModularity.BaseCases
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Serre Modularity: Sharpness and Hypothesis-Necessity Counterexamples (under standard Lean axioms)

This module establishes sharpness under standard Lean axioms obstructions demonstrating the
necessity of the total
oddness hypothesis in Serre's modularity conjecture (Khare–Wintenberger, 2009):

1. **General determinant-$1$ obstruction**: in odd characteristic $p \ne 2$, no $2$-dimensional
   representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$
   whose determinant is identically $1$ can be modular modulo $p$
   (`Matrix.GeneralLinearGroup.not_isModularModP_of_det_eq_one`). In particular, the trivial
   representation is neither totally odd (`not_isTotallyOddRep_one`) nor modular modulo $p$
   (`not_isModularModP_one`).
2. **Even irreducible $S_3$-counterexample**: the mod-$5$ $S_3$-representation attached to the
   totally real cubic $X^3 - 4X + 1$ (discriminant $229 \equiv 1 \pmod 4$) is continuous and
   absolutely irreducible, yet even ($\det \rho(c) = 1$) and not modular modulo $5$
   (`Matrix.GeneralLinearGroup.exists_even_absIrreducible_not_isModularModP_zmod_five`).

## Main declarations

- `Matrix.GeneralLinearGroup.not_isModularModP_of_det_eq_one`,
  `Matrix.GeneralLinearGroup.not_isTotallyOddRep_one`,
  `Matrix.GeneralLinearGroup.not_isModularModP_one`,
  `Matrix.GeneralLinearGroup.exists_even_absIrreducible_not_isModularModP_zmod_five`.
-/

public section

open scoped MatrixGroups NumberField Polynomial

namespace Matrix.GeneralLinearGroup

/-- Local primality witness for $5$, enabling the canonical `Field (ZMod 5)` instance in the
mod-$5$ sharpness counterexample. -/
local instance instFactPrimeFiveSharpness : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

section StandardAxiomsSharpness

/-- Helper: if `(ℓ : ℤ) ≡ -1 [ZMOD M]` and `d ∣ M`, then `(ℓ : ZMod d) = -1`. -/
private theorem zmod_eq_neg_one_of_intModEq {ℓ M d : ℕ}
    (hℓ : (ℓ : ℤ) ≡ -1 [ZMOD (M : ℕ)]) (hd : d ∣ M) : (ℓ : ZMod d) = -1 := by
  have h1 : (ℓ : ℤ) ≡ -1 [ZMOD (d : ℕ)] := hℓ.of_dvd (Int.natCast_dvd_natCast.mpr hd)
  have h2 := (ZMod.intCast_eq_intCast_iff (ℓ : ℤ) (-1) d).mpr h1
  simpa using h2

/-- Helper: if `(ℓ : ZMod p) = -1` and `(ℓ : ZMod N) = -1` for a prime `ℓ` with
`ℓ.Coprime (p * N)`, then the modular determinant right-hand side `λ (χ(ℓ)) * ℓ^(w - 1)` evaluates
to `-1` in `AlgebraicClosure k` whenever `[CharP k p]` and `2 ≤ w`. -/
private theorem modular_det_rhs_eq_neg_one {p N w : ℕ} [NeZero N] (hw : 2 ≤ w)
    {k : Type*} [Field k] [CharP k p]
    (f : HeckeRing.GL2.Newform N (w : ℤ))
    (lam : NumberField.RingOfIntegers (TauCeti.CoefficientField f) →+* AlgebraicClosure k)
    {ℓ : ℕ} (hℓpN : ℓ.Coprime (p * N))
    (hℓp : (ℓ : ZMod p) = -1) (hℓN : (ℓ : ZMod N) = -1) :
    lam (newformCharInt f
      (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
      (ℓ : AlgebraicClosure k) ^ (w - 1) = -1 := by
  have hu : ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)) = -1 := by
    apply Units.ext
    simpa [ZMod.coe_unitOfCoprime] using hℓN
  rw [hu, newformCharInt_neg_one, map_pow, map_neg, map_one]
  have hℓk : (ℓ : AlgebraicClosure k) = -1 := by
    have hdvd : p ∣ ℓ + 1 := by
      have h0 : ((ℓ + 1 : ℕ) : ZMod p) = 0 := by simp [hℓp]
      exact (ZMod.natCast_eq_zero_iff (ℓ + 1) p).mp h0
    have h0' : ((ℓ + 1 : ℕ) : AlgebraicClosure k) = 0 :=
      (CharP.cast_eq_zero_iff (AlgebraicClosure k) p (ℓ + 1)).mpr hdvd
    push_cast at h0'
    exact eq_neg_of_add_eq_zero_left h0'
  rw [hℓk, ← pow_add]
  have hodd : Odd (w + (w - 1)) := ⟨w - 1, by omega⟩
  exact hodd.neg_one_pow

/-- Sharpness (under standard Lean axioms) obstruction: in odd characteristic $p \ne 2$, no
$2$-dimensional
representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$ whose
determinant is identically $1$ can be modular modulo $p$. -/
theorem not_isModularModP_of_det_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hdet1 : ∀ σ, ((ρ σ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = 1) :
    ¬ IsModularModP p ρ := by
  intro hmod
  rcases isModularModP_iff.mp hmod with
    ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩
  have hM0 : p * N ≠ 0 := mul_ne_zero hp.ne_zero (NeZero.ne N)
  have hcop : IsCoprime (-1 : ℤ) (p * N : ℕ) := ⟨-1, 0, by ring⟩
  obtain ⟨ℓ, hℓgt, hℓ, hℓeq⟩ := Nat.forall_exists_prime_gt_and_zmodEq (p * N) hM0 hcop
  have hℓpN : ℓ.Coprime (p * N) :=
    hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦
      not_le.mpr hℓgt (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hdvd)
  have hℓp : (ℓ : ZMod p) = -1 := zmod_eq_neg_one_of_intModEq hℓeq (dvd_mul_right p N)
  have hℓN : (ℓ : ZMod N) = -1 := zmod_eq_neg_one_of_intModEq hℓeq (dvd_mul_left N p)
  obtain ⟨Q, hQprime, hQlies, σ, hσ⟩ := exists_prime_and_isArithFrobAt_above L hℓ
  obtain ⟨_, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  obtain ⟨_, hdet⟩ := hmatch σ hσ
  obtain ⟨σBar, hσBar⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
    (E := AlgebraicClosure ℚ) σ
  have hdetL : ((det (ρL σ) : kˣ) : k) = 1 := by
    rw [← hσBar]
    change ((ρL (AlgEquiv.restrictNormal σBar L) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = 1
    rw [← hfac σBar]
    exact hdet1 σBar
  rw [hdetL, map_one, modular_det_rhs_eq_neg_one hw f lam hℓpN hℓp hℓN] at hdet
  have h2zero : ((2 : ℕ) : AlgebraicClosure k) = 0 := by
    have : (1 : AlgebraicClosure k) + 1 = 0 := by linear_combination hdet
    simpa [one_add_one_eq_two] using this
  have hp2dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (AlgebraicClosure k) p 2).mp h2zero
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2dvd)

/-- In odd characteristic $p \ne 2$, the trivial representation is not totally odd. -/
theorem not_isTotallyOddRep_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p] :
    ¬ IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _)
        (1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) := by
  intro hodd
  obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
  have h1 := hodd ⟨c, hc⟩
  simp only [MonoidHom.one_apply, Units.val_one, Matrix.det_one] at h1
  have h2zero : ((2 : ℕ) : k) = 0 := by
    have : (1 : k) + 1 = 0 := by linear_combination h1
    simpa [one_add_one_eq_two] using this
  have hp2dvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h2zero
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2dvd)

/-- In odd characteristic $p \ne 2$, the trivial representation is not modular modulo $p$. -/
theorem not_isModularModP_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p] :
    ¬ IsModularModP p (1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :=
  not_isModularModP_of_det_eq_one hp hp2 1 fun _ ↦ by simp

private theorem irreducible_x3_sub_4x_add_1 :
    Irreducible (Polynomial.X ^ 3 + Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 1) := by
  refine irreducible_cubic_of_no_rat_root (natDegree_depressed_cubic (-4 : ℚ) 1) fun x hx ↦ ?_
  have hrat : x ^ 3 - 4 * x + 1 = 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C] at hx
    linarith
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hq : (x.num : ℚ) ^ 3 - 4 * (x.num : ℚ) * (x.den : ℚ) ^ 2 + (x.den : ℚ) ^ 3 = 0 := by
    have hx' : ((x.num : ℚ) / (x.den : ℚ)) ^ 3 - 4 * ((x.num : ℚ) / (x.den : ℚ)) + 1 = 0 := by
      rwa [Rat.num_div_den]
    have hmul := congr_arg (· * (x.den : ℚ) ^ 3) hx'
    field_simp [hden0] at hmul
    linarith
  have hint : x.num ^ 3 - 4 * x.num * (x.den : ℤ) ^ 2 + (x.den : ℤ) ^ 3 = 0 := by exact_mod_cast hq
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have hnum_dvd : x.num ∣ (x.den : ℤ) ^ 3 := ⟨4 * (x.den : ℤ) ^ 2 - x.num ^ 2, by linarith⟩
  have hden_dvd : (x.den : ℤ) ∣ x.num ^ 3 :=
    ⟨4 * x.num * (x.den : ℤ) - (x.den : ℤ) ^ 2, by linarith⟩
  have hnum_unit : IsUnit x.num :=
    isUnit_of_dvd_one ((hcop.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hnum_dvd))
  have hden_unit : IsUnit (x.den : ℤ) :=
    isUnit_of_dvd_one ((hcop.symm.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hden_dvd))
  have hden1 : (x.den : ℤ) = 1 := (Int.isUnit_iff.mp hden_unit).resolve_right (by omega)
  rcases Int.isUnit_iff.mp hnum_unit with h1 | h1 <;> (rw [h1, hden1] at hint; norm_num at hint)

private theorem sq_ne_229_rat (q : ℚ) : q ^ 2 ≠ (229 : ℚ) := by
  intro hq
  have h229_prime : Nat.Prime 229 := by norm_num
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq' : (q.num : ℚ) ^ 2 = 229 * (q.den : ℚ) ^ 2 := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 229 := by rwa [Rat.num_div_den]
    rwa [div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at h1
  have hint : q.num ^ 2 = 229 * (q.den : ℤ) ^ 2 := by exact_mod_cast hq'
  have h229_int : Prime (229 : ℤ) := Nat.prime_iff_prime_int.mp h229_prime
  obtain ⟨k, hk⟩ : (229 : ℤ) ∣ q.num := h229_int.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 2, hint⟩
  have h229den : (229 : ℤ) ∣ (q.den : ℤ) :=
    h229_int.dvd_of_dvd_pow (n := 2)
      ⟨k ^ 2, by
        have hsq : 229 * (229 * k ^ 2) = 229 * (q.den : ℤ) ^ 2 := by
          rw [hk] at hint; linear_combination hint
        linarith⟩
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
  obtain ⟨u, v, huv⟩ := hcop
  have h229dvd1 : (229 : ℤ) ∣ 1 := by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ⟨k, hk⟩ u) (dvd_mul_of_dvd_right h229den v)
  norm_num at h229dvd1

private theorem legendreSym_229_eq_one {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓne2 : ℓ ≠ 2) (hℓne229 : ℓ ≠ 229) (hℓ229 : (ℓ : ZMod 229) = -1) :
    legendreSym ℓ (229 : ℤ) = 1 := by
  have : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  have hrec := legendreSym.quadratic_reciprocity hℓne2 (by decide : (229 : ℕ) ≠ 2) hℓne229
  have hpow1 : (-1 : ℤ) ^ (ℓ / 2 * (229 / 2)) = 1 :=
    Even.neg_one_pow (Even.mul_left (⟨57, by decide⟩ : Even ((229 : ℕ) / 2)) (ℓ / 2))
  rw [hpow1] at hrec
  have hmod229 : legendreSym 229 (ℓ : ℤ) = legendreSym 229 (-1) := by
    change quadraticChar (ZMod 229) (ℓ : ℤ) = quadraticChar (ZMod 229) (-1 : ℤ)
    rw [Int.cast_natCast, hℓ229, Int.cast_neg, Int.cast_one]
  have hneg1 : legendreSym 229 (-1) = 1 := by
    rw [legendreSym.at_neg_one (by decide : (229 : ℕ) ≠ 2)]; decide
  rw [hmod229.trans hneg1, one_mul] at hrec
  simpa using hrec

/-- Sharpness (under standard Lean axioms) counterexample for the total-oddness hypothesis of
  Serre's
modularity
theorem: the mod-$5$ $S_3$-representation attached to the totally real cubic $X^3 - 4X + 1$
(discriminant $229 \equiv 1 \pmod 4$) is continuous and absolutely irreducible, yet even
($\det \rho(c) = 1$) and not modular modulo $5$. -/
theorem exists_even_absIrreducible_not_isModularModP_zmod_five :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod 5),
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      ¬ IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ ∧
      ¬ IsModularModP 5 ρ := by
  obtain ⟨r, hr_inj, hprod, hdisc⟩ := exists_depressed_cubic_roots (-4) 1 (by norm_num)
  have hΔ_eq : (-4 * (-4 : ℚ) ^ 3 - 27 * (1 : ℚ) ^ 2 : ℚ) = 229 := by norm_num
  rw [hΔ_eq] at hdisc
  obtain ⟨φ, hsurj, hopen, _, hδ_act⟩ :=
    exists_cubic_s3_hom irreducible_x3_sub_4x_add_1 hr_inj hprod hdisc sq_ne_229_rat
  let δ : AlgebraicClosure ℚ := (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)
  have hδne : δ ≠ 0 := by
    intro h0; change δ ^ 2 = _ at hdisc; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdisc
    norm_num at hdisc
  refine ⟨s3RepZModFive.comp φ, hopen, ?_,
    isAbsIrreducibleOnSubgroup_s3RepZModFive_comp φ hsurj, ?_⟩
  · intro hodd
    obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
    have hdetc := hodd ⟨c, hc⟩
    rcases hc with ⟨ι, hι⟩
    have hδsq : (ι δ) ^ 2 = 229 := by
      have h1 := congr_arg ι hdisc; rw [map_pow] at h1; simpa [δ, map_ofNat] using h1
    have hδ_im : (ι δ).im = 0 := by
      have him : 2 * (ι δ).re * (ι δ).im = 0 := by
        have h := congr_arg Complex.im hδsq; simp [sq, Complex.mul_im] at h; linarith
      have hre : (ι δ).re ^ 2 - (ι δ).im ^ 2 = 229 := by
        have h := congr_arg Complex.re hδsq; simp [sq, Complex.mul_re] at h; linarith
      rcases mul_eq_zero.mp him with h2re | him0
      · exfalso
        have hre0 : (ι δ).re = 0 := (mul_eq_zero.mp h2re).resolve_left two_ne_zero
        rw [hre0] at hre; nlinarith [sq_nonneg (ι δ).im]
      · exact him0
    have hconj_δ : c δ = δ := ι.injective (by rw [hι δ]; exact Complex.conj_eq_iff_im.mpr hδ_im)
    have hsign : Equiv.Perm.sign (φ c) = 1 := by
      have h2 : (Equiv.Perm.sign (φ c) : AlgebraicClosure ℚ) = 1 :=
        mul_right_cancel₀ hδne (by rw [← hδ_act c, hconj_δ, one_mul])
      exact (Int.units_eq_one_or _).resolve_right fun hneg ↦ by rw [hneg] at h2; norm_num at h2
    have hdet1 : ((s3RepZModFive (φ c) : GL (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 := by rw [det_s3RepZModFive, hsign]; decide
    have hbad : (1 : ZMod 5) = -1 := hdet1.symm.trans hdetc
    revert hbad; decide
  · intro hmod
    rcases isModularModP_iff.mp hmod with
      ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, fNew, lam, hfrob⟩
    have hδL : δ ∈ L := by
      have hmem : δ ∈ IntermediateField.fixedField L.fixingSubgroup := by
        rintro ⟨σ, hσ⟩
        have hres : AlgEquiv.restrictNormal σ L = 1 := by
          ext ⟨x, hx⟩
          change (AlgEquiv.restrictNormalHom L σ ⟨x, hx⟩ : AlgebraicClosure ℚ) = x
          rw [AlgEquiv.restrictNormalHom_apply]
          exact IntermediateField.mem_fixingSubgroup_iff L σ |>.mp hσ x hx
        have hρ1 : s3RepZModFive (φ σ) = 1 := by
          change (s3RepZModFive.comp φ) σ = 1; rw [hfac σ, hres, map_one]
        have hφ1 : φ σ = 1 :=
          s3RepZModFive_injective (hρ1.trans (map_one s3RepZModFive).symm)
        simpa [δ, hφ1] using hδ_act σ
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    let M : ℕ := 4 * 5 * N * 229
    have hM0 : M ≠ 0 := by have hN0 : N ≠ 0 := NeZero.ne N; positivity
    obtain ⟨ℓ, hℓgt, hℓ, hℓeq⟩ :=
      Nat.forall_exists_prime_gt_and_zmodEq M hM0 (⟨-1, 0, by ring⟩ : IsCoprime (-1 : ℤ) (M : ℕ))
    have hℓpN : ℓ.Coprime (5 * N) :=
      hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_le.mpr (lt_of_le_of_lt
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) ⟨4 * 229, by dsimp [M]; ring⟩) hℓgt)
          (Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))) hdvd)
    have hℓ4 : (ℓ : ZMod 4) = -1 :=
      zmod_eq_neg_one_of_intModEq hℓeq ⟨5 * N * 229, by dsimp [M]; ring⟩
    have hℓ5 : (ℓ : ZMod 5) = -1 :=
      zmod_eq_neg_one_of_intModEq hℓeq ⟨4 * N * 229, by dsimp [M]; ring⟩
    have hℓN : (ℓ : ZMod N) = -1 :=
      zmod_eq_neg_one_of_intModEq hℓeq ⟨4 * 5 * 229, by dsimp [M]; ring⟩
    have hℓ229 : (ℓ : ZMod 229) = -1 :=
      zmod_eq_neg_one_of_intModEq hℓeq ⟨4 * 5 * N, by dsimp [M]; ring⟩
    have hℓne2 : ℓ ≠ 2 := fun h2 ↦ by rw [h2] at hℓ4; revert hℓ4; decide
    have h229le : 229 ≤ M :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) ⟨4 * 5 * N, by dsimp [M]; ring⟩
    have hℓne229 : ℓ ≠ 229 := by omega
    have hℓndvd229 : ¬ (ℓ : ℤ) ∣ (229 : ℤ) := fun hdvd ↦ by
      have hle : ℓ ≤ 229 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hdvd); omega
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨Q, hQprime, hQlies, σ, hσ⟩ := exists_prime_and_isArithFrobAt_above L hℓ
    obtain ⟨_, hdet⟩ := (hfrob ℓ hℓ hℓpN Q).2 σ hσ
    obtain ⟨σBar, hσBar⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (E := AlgebraicClosure ℚ) σ
    let δL : L := ⟨δ, hδL⟩
    have hδL_sq : δL ^ 2 = algebraMap ℤ L 229 := by
      apply Subtype.ext
      calc ((δL ^ 2 : L) : AlgebraicClosure ℚ) = δ ^ 2 := rfl
        _ = algebraMap ℚ (AlgebraicClosure ℚ) 229 := hdisc
        _ = (229 : AlgebraicClosure ℚ) := map_ofNat _ 229
        _ = ((algebraMap ℤ L 229 : L) : AlgebraicClosure ℚ) := by
          rw [map_ofNat]; exact (map_ofNat L.val 229).symm
    have hσ_δL : σ δL = δL := by
      rw [NumberField.isArithFrobAt_apply_sqrt hℓne2 hℓndvd229 hδL_sq Q hσ,
        legendreSym_229_eq_one hℓne2 hℓne229 hℓ229, one_smul]
    have hσBar_δ : σBar δ = δ := by
      have h1 := AlgEquiv.restrictNormalHom_apply L σBar δL
      rw [hσBar] at h1; rw [← h1, hσ_δL]
    have hsign : Equiv.Perm.sign (φ σBar) = 1 := by
      have h2 : (Equiv.Perm.sign (φ σBar) : AlgebraicClosure ℚ) = 1 :=
        mul_right_cancel₀ hδne (by rw [← hδ_act σBar, hσBar_δ, one_mul])
      exact (Int.units_eq_one_or _).resolve_right fun hneg ↦ by rw [hneg] at h2; norm_num at h2
    have hdetL : ((det (ρL σ) : (ZMod 5)ˣ) : ZMod 5) = 1 := by
      rw [← hσBar]
      change ((ρL (AlgEquiv.restrictNormal σBar L) : GL (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1
      rw [← hfac σBar, MonoidHom.comp_apply, det_s3RepZModFive, hsign]; decide
    rw [hdetL, map_one, modular_det_rhs_eq_neg_one hw fNew lam hℓpN hℓ5 hℓN] at hdet
    have h2zero : ((2 : ℕ) : AlgebraicClosure (ZMod 5)) = 0 := by
      have : (1 : AlgebraicClosure (ZMod 5)) + 1 = 0 := by linear_combination hdet
      simpa [one_add_one_eq_two] using this
    have h5dvd2 : 5 ∣ 2 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 5)) 5 2).mp h2zero
    norm_num at h5dvd2

end StandardAxiomsSharpness

end Matrix.GeneralLinearGroup
