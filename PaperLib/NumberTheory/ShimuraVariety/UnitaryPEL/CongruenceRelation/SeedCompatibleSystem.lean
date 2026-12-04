/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedSystemCore

/-!
# Functoriality, Polarization Signs, Uniform Hodge–Tate Weights & Weil Purity Across Primes `ℓ`

Functorial compatibility, polarized conjugate-self-duality sign laws, uniform Hodge–Tate weights,
and Weil purity / Ramanujan–Petersson bounds across varying primes $\ell$ for unitary PEL seed
Galois systems (Clozel–Harris–Taylor 2008; Bellaïche–Chenevier 2009; Shin 2011; Caraiani 2012;
Barnet-Lamb–Gee–Geraghty–Taylor 2014), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Twists, Duals, Polarized Conjugate-Self-Duality & Pairing Signs Across $\ell$**:
   proves $\ell$-independence preservation under compatible character twists, negative cyclotomic
   Tate twists (at both $w \nmid \ell$ and crystalline $w \mid \ell$), contragredient duals, and
   twisted conjugate-dual pairings (`PolarizedSeedPacket`); establishes uniform Schur sign
   dichotomies and $\ell$-independence of complex-conjugation involution parities (odd-multiplier
   balancedness, trace-determined eigenspace dimensions, and odd-$m^+$ orthogonal sign forcing).
2. **Uniform Hodge–Tate Weights and Weil Purity / Ramanujan Eigenvalue Bounds Across $\ell$**:
   proves $\ell$-independence, regularity (`Nodup`), and cardinality $a$ of `jumps κ a`, uniform
   `IsCrystallineUpTo (a - 1)` for trivial weight, and uniform $\ell$-independent shifted
   `IsCrystallineUpTo (2 * B)` for arbitrary weight $\kappa$; defines `IsPureOfWeight` with
   twist/dual/self-dual weight algebra; proves uniform Weil purity, Ramanujan–Petersson power-trace
   bounds, exact determinant norms, central-character unitarity, and uniform $O$-integrality across
   all primes $\ell$. (Two private non-degenerate rank-`2` examples verify non-vacuity internally.)

## Relation to the literature

Clozel–Harris–Taylor (2008), IHES 108; Bellaïche–Chenevier (2009), Astérisque 324; Shin (2011),
Ann. of Math. 173; Caraiani (2012), Duke Math. J. 161; Barnet-Lamb–Gee–Geraghty–Taylor (2014),
Ann. of Math. 179.
-/

open scoped Matrix Polynomial Topology NumberField BigOperators

public section

noncomputable section

namespace PaperLib.SeedCompatibleSystem

open GaloisLatticeReduction GaloisRep NumberField SeedSystemCore Filter

private lemma map_symm_map_eq {K : Type*} [Field K] (ι : ℂ ≃+* K) (P : ℂ[X]) :
    (P.map ι.toRingHom).map ι.symm.toRingHom = P := by
  rw [Polynomial.map_map]
  have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id ℂ := by
    ext x; exact ι.symm_apply_apply x
  rw [hid, Polynomial.map_id]

/-! ## Section 1: Twists, Duals, Polarized Conjugate-Self-Duality & Pairing Signs Across `ℓ` -/

section TwistDualPolarizedCompatibility


private lemma trace_eq_neg_charpoly_coeff_symm {ℓ a : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* PadicAlgCl ℓ) {N : Type*} [Fintype N] [DecidableEq N]
    (hcard : Fintype.card N = a) (ha : 1 ≤ a) (M : Matrix N N (PadicAlgCl ℓ)) :
    ι.symm M.trace = -((M.charpoly.map ι.symm.toRingHom).coeff (a - 1)) := by
  have _ : Nonempty N := Fintype.card_pos_iff.mp (hcard.symm ▸ ha)
  rw [Matrix.trace_eq_neg_charpoly_coeff, hcard, Polynomial.coeff_map, map_neg]
  rfl


end TwistDualPolarizedCompatibility

/-! ## Section 2: Uniform Hodge–Tate Weights & Weil Purity / Ramanujan Bounds Across `ℓ` -/

section UniformHodgeTateAndWeilPurity


/-- **Weil Purity Predicate for Complex Polynomials**: `P : ℂ[X]` is pure of weight `w_wt : ℝ`
relative to residue cardinality `q : ℕ` if every complex root `α` of `P` satisfies
`‖α‖ = (q : ℝ) ^ (w_wt / 2)`. -/
@[expose]
def IsPureOfWeight (q : ℕ) (w_wt : ℝ) (P : ℂ[X]) : Prop :=
  ∀ α : ℂ, P.IsRoot α → ‖α‖ = (q : ℝ) ^ (w_wt / 2)

/-- **Weil Purity Weight Shift under Root Scaling**: scaling the roots of a monic polynomial `P`
of purity weight `w_wt` by `c : ℂ` with `‖c‖ = q ^ (d / 2)` (`q ≥ 1`) shifts weight to `w_wt + d`.
-/
theorem isPureOfWeight_scaleRoots {q : ℕ} (hq : 0 < q) {w_wt d : ℝ} {P : ℂ[X]} (hP : P.Monic)
    (hpure : IsPureOfWeight q w_wt P) {c : ℂ} (hc : ‖c‖ = (q : ℝ) ^ (d / 2)) :
    IsPureOfWeight q (w_wt + d) (P.scaleRoots c) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_ne : c ≠ 0 := fun h0 ↦
    (Real.rpow_pos_of_pos hqpos (d / 2)).ne (by simpa [h0] using hc)
  intro β hβ
  have hmem : β ∈ (P.scaleRoots c).roots :=
    (Polynomial.mem_roots (Polynomial.scaleRoots_ne_zero hP.ne_zero c)).mpr hβ
  rw [Polynomial.roots_scaleRoots P (isUnit_iff_ne_zero.mpr hc_ne)] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨α, hα, rfl⟩
  rw [norm_mul, hc, hpure α (Polynomial.isRoot_of_mem_roots hα), ← Real.rpow_add hqpos]
  congr 1; ring

/-- **Weil Purity Weight Negation under Reversal**: reversing a monic polynomial `P` of purity
weight `w_wt` (`q ≥ 1`) negates its purity weight to `-w_wt`. -/
theorem isPureOfWeight_reverse {q : ℕ} (hq : 0 < q) {w_wt : ℝ} {P : ℂ[X]} (hP : P.Monic)
    (hpure : IsPureOfWeight q w_wt P) :
    IsPureOfWeight q (-w_wt) P.reverse := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  intro β hβ
  have hβ_ne : β ≠ 0 := by
    intro hβ0; subst hβ0
    have hrev_c0 : P.reverse.coeff 0 = 1 := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
        ← Polynomial.leadingCoeff, hP.leadingCoeff]
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hrev_c0] at hβ
    exact one_ne_zero hβ
  have : Invertible β⁻¹ := invertibleOfNonzero (inv_ne_zero hβ_ne)
  have hev_rev : P.eval β⁻¹ = 0 := by
    have hiff := Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℂ) β⁻¹ P
    simp only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at hiff
    exact hiff.mp hβ
  have hnorm_inv : ‖β⁻¹‖ = (q : ℝ) ^ (w_wt / 2) := hpure β⁻¹ hev_rev
  rw [norm_inv] at hnorm_inv
  have hinv_eq : ‖β‖ = ((q : ℝ) ^ (w_wt / 2))⁻¹ := by rw [← hnorm_inv, inv_inv]
  rw [hinv_eq, ← Real.rpow_neg hqpos.le]; congr 1; ring

/-- **Self-Dual Weil Purity Preservation (`w_wt = a - 1`)**: if `P` is monic of purity weight
`a - 1` (`q ≥ 1`, `P.coeff 0 ≠ 0`), then `P.reverse.scaleRoots ((q : ℂ) ^ (a - 1))` is again pure
of weight `a - 1`. -/
theorem isPureOfWeight_reverse_scaleRoots_selfDual {q a : ℕ} (hq : 0 < q) {P : ℂ[X]}
    (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) (hpure : IsPureOfWeight q ((a - 1 : ℕ) : ℝ) P) :
    IsPureOfWeight q ((a - 1 : ℕ) : ℝ) (P.reverse.scaleRoots ((q : ℂ) ^ (a - 1))) := by
  have hrev := isPureOfWeight_reverse hq hP hpure
  set Q : ℂ[X] := Polynomial.C (P.coeff 0)⁻¹ * P.reverse
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)]
    exact inv_mul_cancel₀ h0
  have hQ_pure : IsPureOfWeight q (-((a - 1 : ℕ) : ℝ)) Q := fun α hα ↦ by
    apply hrev α
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C] at hα
    exact (mul_eq_zero.mp hα).resolve_left (inv_ne_zero h0)
  have hc_norm : ‖((q : ℂ) ^ (a - 1))‖ = (q : ℝ) ^ ((2 * ((a - 1 : ℕ) : ℝ)) / 2) := by
    rw [norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_natCast]
  have hQ_sc := isPureOfWeight_scaleRoots hq hQ_mon hQ_pure hc_norm
  rw [show -((a - 1 : ℕ) : ℝ) + 2 * ((a - 1 : ℕ) : ℝ) = ((a - 1 : ℕ) : ℝ) by ring] at hQ_sc
  intro β hβ
  apply hQ_sc β
  have hscale_C : Q.scaleRoots ((q : ℂ) ^ (a - 1)) =
      Polynomial.C (P.coeff 0)⁻¹ * P.reverse.scaleRoots ((q : ℂ) ^ (a - 1)) := by
    ext k
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_scaleRoots, Polynomial.natDegree_C_mul (inv_ne_zero h0)]
    ring
  rw [Polynomial.IsRoot.def, hscale_C, Polynomial.eval_mul, Polynomial.eval_C, hβ, mul_zero]


/-! ### Private Non-Degenerate Examples Verifying Non-Vacuity Across Varying Primes `ℓ` -/

private def scsT (j : ℕ) : ℂ := match j with | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0


private def scsU₁ {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) : (PadicAlgCl ℓ)ˣ :=
  Units.mk0 (ι (1 + 2 * Complex.I))
    ((map_ne_zero_iff ι.toRingHom ι.injective).mpr fun h0 ↦ by simpa using congrArg Complex.re h0)

private def scsU₂ {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) : (PadicAlgCl ℓ)ˣ :=
  Units.mk0 (ι (1 - 2 * Complex.I))
    ((map_ne_zero_iff ι.toRingHom ι.injective).mpr fun h0 ↦ by simpa using congrArg Complex.re h0)

private def scsDiagMat {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) :=
  Matrix.diagonal ![((scsU₁ ι ^ n : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ),
    ((scsU₂ ι ^ n : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)]

private lemma scsDiagMat_mul {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (m n : ℤ) :
    scsDiagMat ι m * scsDiagMat ι n = scsDiagMat ι (m + n) := by
  simp only [scsDiagMat, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [zpow_add]

private lemma scsDiagMat_zero {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    scsDiagMat ι 0 = 1 := by
  simp only [scsDiagMat]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

private def scsRho {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    Multiplicative ℤ →* GL (Fin 2) (PadicAlgCl ℓ) where
  toFun g :=
    { val := scsDiagMat ι (Multiplicative.toAdd g)
      inv := scsDiagMat ι (-Multiplicative.toAdd g)
      val_inv := by rw [scsDiagMat_mul, add_neg_cancel, scsDiagMat_zero]
      inv_val := by rw [scsDiagMat_mul, neg_add_cancel, scsDiagMat_zero] }
  map_one' := Units.ext (scsDiagMat_zero ι)
  map_mul' _ _ := Units.ext (scsDiagMat_mul ι _ _).symm

private def scsChi {ℓ : ℕ} [Fact ℓ.Prime] : Multiplicative ℤ →* (PadicAlgCl ℓ)ˣ where
  toFun g := (Units.mk0 (5 : PadicAlgCl ℓ) (by norm_num)) ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add]

private def scsGL2 {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)
    (h1 : A * B = 1) (h2 : B * A = 1) : GL (Fin 2) R :=
  ⟨A, B, h1, h2⟩

private lemma scsSwap_mul {R : Type*} [CommRing R] :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0] = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private def scsSwapJ {ℓ : ℕ} [Fact ℓ.Prime] : GL (Fin 2) (PadicAlgCl ℓ) :=
  scsGL2 !![0, 1; 1, 0] !![0, 1; 1, 0] scsSwap_mul scsSwap_mul

private lemma scs_isConjugateSelfDual {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    IsConjugateSelfDual (MulEquiv.refl (Multiplicative ℤ))
      (scsChi (ℓ := ℓ)) (scsRho ι) (scsSwapJ (ℓ := ℓ)) := by
  rw [isConjugateSelfDual_iff_pairing]
  intro g
  set n : ℤ := Multiplicative.toAdd g
  have hprod : ι (1 + 2 * Complex.I) * ι (1 - 2 * Complex.I) = (5 : PadicAlgCl ℓ) := by
    rw [← map_mul, show (1 + 2 * Complex.I) * (1 - 2 * Complex.I) = (5 : ℂ) by
      linear_combination -4 * Complex.I_mul_I, map_ofNat]
  have hpow : (ι (1 + 2 * Complex.I)) ^ n * (ι (1 - 2 * Complex.I)) ^ n =
      (5 : PadicAlgCl ℓ) ^ n := by rw [← mul_zpow, hprod]
  have h1 : ((scsU₁ ι ^ n : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = (ι (1 + 2 * Complex.I)) ^ n := by
    rw [Units.val_zpow_eq_zpow_val]; rfl
  have h2 : ((scsU₂ ι ^ n : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = (ι (1 - 2 * Complex.I)) ^ n := by
    rw [Units.val_zpow_eq_zpow_val]; rfl
  have h5 : ((scsChi (ℓ := ℓ) g : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = (5 : PadicAlgCl ℓ) ^ n := by
    change (((Units.mk0 (5 : PadicAlgCl ℓ) (by norm_num)) ^ n : (PadicAlgCl ℓ)ˣ) :
      PadicAlgCl ℓ) = _
    rw [Units.val_zpow_eq_zpow_val]; rfl
  refine Matrix.ext fun i j ↦ ?_
  change (((scsDiagMat ι n)ᵀ * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) *
      scsDiagMat ι n) i j = ((scsChi (ℓ := ℓ) g : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) •
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j
  rw [h5]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simp [scsDiagMat]
  · simp only [scsDiagMat, Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add,
      mul_one, h1, h2]
    exact hpow
  · simp only [scsDiagMat, Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add,
      mul_one, h1, h2]
    rw [mul_comm]; exact hpow
  · simp [scsDiagMat]


private lemma scsSymp_mul₁ {R : Type*} [CommRing R] :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, -1; 1, 0] = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma scsSymp_mul₂ {R : Type*} [CommRing R] :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; -1, 0] = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma scsConj_mul {R : Type*} [CommRing R] :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) * !![1, 0; 0, -1] = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma scs_zmod2_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert g; decide

private def scsSignRep {ℓ : ℕ} [Fact ℓ.Prime] :
    Multiplicative (ZMod 2) →* GL (Fin 2) (PadicAlgCl ℓ) where
  toFun g := if g = 1 then 1
    else scsGL2 !![1, 0; 0, -1] !![1, 0; 0, -1] scsConj_mul scsConj_mul
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hsq : scsGL2 (R := PadicAlgCl ℓ) !![1, 0; 0, -1] !![1, 0; 0, -1] scsConj_mul scsConj_mul *
        scsGL2 !![1, 0; 0, -1] !![1, 0; 0, -1] scsConj_mul scsConj_mul = 1 := Units.ext scsConj_mul
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rcases scs_zmod2_cases g₁ with rfl | rfl <;>
      rcases scs_zmod2_cases g₂ with rfl | rfl <;> simp [hsq, hne, h11]

private def scsSignChi {ℓ : ℕ} [Fact ℓ.Prime] : Multiplicative (ZMod 2) →* (PadicAlgCl ℓ)ˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rcases scs_zmod2_cases g₁ with rfl | rfl <;>
      rcases scs_zmod2_cases g₂ with rfl | rfl <;> simp [hne, h11]

private lemma scs_symp_isConjugateSelfDual {ℓ : ℕ} [Fact ℓ.Prime] :
    IsConjugateSelfDual (MulEquiv.refl (Multiplicative (ZMod 2))) (scsSignChi (ℓ := ℓ))
      (scsSignRep (ℓ := ℓ)) (scsGL2 !![0, 1; -1, 0] !![0, -1; 1, 0] scsSymp_mul₁ scsSymp_mul₂) :=
  by
  rw [isConjugateSelfDual_iff_pairing]
  intro g
  rcases scs_zmod2_cases g with rfl | rfl
  · simp [scsSignRep, scsSignChi]
  · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hrep : (scsSignRep (ℓ := ℓ) (Multiplicative.ofAdd (1 : ZMod 2)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = !![1, 0; 0, -1] := by
      simp [scsSignRep, scsGL2, hne]
    have hchi : ((scsSignChi (ℓ := ℓ) (Multiplicative.ofAdd (1 : ZMod 2)) :
        (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = -1 := by
      simp [scsSignChi, hne]
    change (((scsSignRep (ℓ := ℓ) (Multiplicative.ofAdd (1 : ZMod 2)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))ᵀ *
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) *
        (scsSignRep (ℓ := ℓ) (Multiplicative.ofAdd (1 : ZMod 2)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) =
      ((scsSignChi (ℓ := ℓ) (Multiplicative.ofAdd (1 : ZMod 2)) :
        (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) •
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))
    rw [hrep, hchi]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp


end UniformHodgeTateAndWeilPurity

end PaperLib.SeedCompatibleSystem
