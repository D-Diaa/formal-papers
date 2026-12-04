/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.RohrlichCyclotomic
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Gamma1
public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Fricke Involution Action on Primitive Prime-Power Twists

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module
establishes the exact Fricke involution identity for primitive $p$-power twists of cusp forms
of arbitrary level $N \ge 1$ and nebentypus $\chi$ (Atkin--Li 1978, *Invent. Math.* **48**,
221--243; Rohrlich 1984, *Invent. Math.* **75**, 409--423, §2):

1. **Nebentypus Splitting & Coprime Atkin--Lehner Companion**:
   splits $N = N_0 \cdot p^e$ with $N_0 = \mathrm{ordCompl}[p](N)$ and $e = v_p(N)$, factors any
   nebentypus $\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ into its prime-to-$p$
   part $\chi_0 \bmod N_0$ and $p$-primary part $\eta \bmod p^e$, and defines the $(f, p)$-only
   normalized Atkin--Lehner companion $g_0 := \mathcal{W}_{N_0}(f) \in S_k(\Gamma_1(N))$.
2. **Exact Twisted Fricke Formula**:
   for $m \ge \max(2, e + 1)$, $M = p^m$, $L = N_0 M^2$, $f \in S_k(\Gamma_1(N), \chi)$, and
   primitive $\psi \bmod M$, proves the exact identity
   $$\mathcal{W}_L(f \otimes \psi) = \omega_\psi \cdot (g_0 \otimes (\psi^{-1}\tilde{\eta}^{-1})),$$
   where
   $$\omega_\psi = \chi_0(-M)\,\eta(-N_0)\,\psi(N_0)\,
     \frac{\tau(\psi)\,\tau(\psi\tilde{\eta})}{M}.$$

## Main declarations

* `isExactDivisor_ordCompl`
* `coprimeAtkinLehnerCompanion`
* `unitsCRTOrdCompl`
* `unitsCRTOrdCompl_apply`
* `nebentypusCoprimePart`
* `nebentypusPrimePart`
* `nebentypus_apply_eq_coprimePart_mul_primePart`
* `isPrimitive_mul_changeLevel_primePow`
* `isPrimitive_inv_mul_changeLevel_inv`
* `twistedFrickeScalar`
* `twistedFrickeScalar_def`
* `normalizedFricke_cuspForm_twist_eq`
-/

public section
noncomputable section

open Complex CongruenceSubgroup DirichletCharacter Filter Matrix
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ModularForm
open PaperLib.NumberTheory.Iwasawa.KatoSelmer
open TauCeti UpperHalfPlane ZMod
open scoped BigOperators MatrixGroups ModularForm Real

namespace PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

/-! ### 1. Exact Coprime Atkin--Lehner Companion and Nebentypus CRT Splitting -/

section CompanionAndNebentypus

/-- The prime-to-$p$ part `ordCompl[p] N` is an exact divisor of any nonzero $N$. -/
theorem isExactDivisor_ordCompl {p : ℕ} (hp : p.Prime) (N : ℕ) [NeZero N] :
    TauCeti.Nat.IsExactDivisor (ordCompl[p] N) N := by
  have hfac : ordCompl[p] N * p ^ N.factorization p = N := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self N p
  have hdiv : N / ordCompl[p] N = p ^ N.factorization p := by
    calc N / ordCompl[p] N
        = (ordCompl[p] N * p ^ N.factorization p) / ordCompl[p] N :=
          congrArg (· / ordCompl[p] N) hfac.symm
      _ = p ^ N.factorization p := Nat.mul_div_cancel_left _ (Nat.ordCompl_pos p (NeZero.ne N))
  have hcop : Nat.Coprime (ordCompl[p] N) (N / ordCompl[p] N) := by
    rw [hdiv]
    exact (Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right _
  exact ⟨Nat.ordCompl_dvd N p, hcop⟩

/-- The normalized coprime Atkin--Lehner companion $g_0 = \mathcal{W}_{N_0}(f) \in S_k(\Gamma_1(N))$
at the exact divisor $N_0 = \mathrm{ordCompl}[p](N)$, depending only on $(f, p)$. -/
@[expose] noncomputable def coprimeAtkinLehnerCompanion {p N : ℕ} [NeZero N] (hp : p.Prime)
    {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  TauCeti.atkinLehnerNormalizer (ordCompl[p] N) k •
    TauCeti.atkinLehnerOperatorGamma1Cusp
      (Nat.ordCompl_pos p (NeZero.ne N)) (Nat.ordCompl_dvd N p)
      (TauCeti.isAtkinLehnerMatrix_atkinLiMatrix (isExactDivisor_ordCompl hp N)) k f

private lemma ordCompl_mul_ordProj_eq (p N : ℕ) :
    N = ordCompl[p] N * p ^ N.factorization p := by
  rw [mul_comm]
  exact (Nat.ordProj_mul_ordCompl_eq_self N p).symm

/-- Units CRT equivalence $(\mathbb{Z}/N\mathbb{Z})^\times \simeq
(\mathbb{Z}/N_0\mathbb{Z})^\times \times (\mathbb{Z}/p^e\mathbb{Z})^\times$. -/
@[expose] noncomputable def unitsCRTOrdCompl {p N : ℕ} [NeZero N] (hp : p.Prime) :
    (ZMod N)ˣ ≃* (ZMod (ordCompl[p] N))ˣ × (ZMod (p ^ N.factorization p))ˣ :=
  let eRing : ZMod N ≃+* ZMod (ordCompl[p] N) × ZMod (p ^ N.factorization p) :=
    (ZMod.ringEquivCongr ((mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self N p)).symm).trans
      (ZMod.chineseRemainder ((Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right _))
  (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits

/-- The prime-to-$p$ component $\chi_0 \bmod \mathrm{ordCompl}[p](N)$ of a nebentypus
$\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$. -/
@[expose] noncomputable def nebentypusCoprimePart {p N : ℕ} [NeZero N] (hp : p.Prime)
    (χ : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ (ordCompl[p] N) :=
  MulChar.ofUnitHom (χ.comp ((unitsCRTOrdCompl hp).symm.toMonoidHom.comp
    (MonoidHom.inl (ZMod (ordCompl[p] N))ˣ (ZMod (p ^ N.factorization p))ˣ)))

/-- The $p$-primary component $\eta \bmod p^{v_p(N)}$ of a nebentypus
$\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$. -/
@[expose] noncomputable def nebentypusPrimePart {p N : ℕ} [NeZero N] (hp : p.Prime)
    (χ : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ (p ^ N.factorization p) :=
  MulChar.ofUnitHom (χ.comp ((unitsCRTOrdCompl hp).symm.toMonoidHom.comp
    (MonoidHom.inr (ZMod (ordCompl[p] N))ˣ (ZMod (p ^ N.factorization p))ˣ)))

/-- Explicit projection formula for the units CRT equivalence `unitsCRTOrdCompl`. -/
@[simp]
theorem unitsCRTOrdCompl_apply {p N : ℕ} [NeZero N] (hp : p.Prime) (u : (ZMod N)ˣ) :
    unitsCRTOrdCompl hp u =
      (ZMod.unitsMap (Nat.ordCompl_dvd N p) u, ZMod.unitsMap (Nat.ordProj_dvd N p) u) := by
  have h1 : ((unitsCRTOrdCompl hp u).1 : ZMod (ordCompl[p] N)) =
      (ZMod.unitsMap (Nat.ordCompl_dvd N p) u : ZMod (ordCompl[p] N)) := by
    change (ZMod.chineseRemainder ((Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right _)
      (ZMod.ringEquivCongr ((mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self N p)).symm
        (u : ZMod N))).1 =
      ZMod.castHom (Nat.ordCompl_dvd N p) (ZMod (ordCompl[p] N)) (u : ZMod N)
    rw [← ZMod.natCast_zmod_val (u : ZMod N), map_natCast, map_natCast, map_natCast]
    rfl
  have h2 : ((unitsCRTOrdCompl hp u).2 : ZMod (p ^ N.factorization p)) =
      (ZMod.unitsMap (Nat.ordProj_dvd N p) u : ZMod (p ^ N.factorization p)) := by
    change (ZMod.chineseRemainder ((Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right _)
      (ZMod.ringEquivCongr ((mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self N p)).symm
        (u : ZMod N))).2 =
      ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p)) (u : ZMod N)
    rw [← ZMod.natCast_zmod_val (u : ZMod N), map_natCast, map_natCast, map_natCast]
    rfl
  exact Prod.ext (Units.ext h1) (Units.ext h2)

/-- Exact CRT factorization of a nebentypus $\chi$ on $(\mathbb{Z}/N\mathbb{Z})^\times$ into
$\chi_0 \bmod \mathrm{ordCompl}[p](N)$ and $\eta \bmod p^{v_p(N)}$. -/
theorem nebentypus_apply_eq_coprimePart_mul_primePart {p N : ℕ} [NeZero N] (hp : p.Prime)
    (χ : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    ((χ u : ℂˣ) : ℂ) =
      nebentypusCoprimePart hp χ (ZMod.unitsMap (Nat.ordCompl_dvd N p) u : ZMod (ordCompl[p] N)) *
      nebentypusPrimePart hp χ
        (ZMod.unitsMap (Nat.ordProj_dvd N p) u : ZMod (p ^ N.factorization p)) := by
  let u₀ := ZMod.unitsMap (Nat.ordCompl_dvd N p) u
  let uₚ := ZMod.unitsMap (Nat.ordProj_dvd N p) u
  have hu_split : u = (unitsCRTOrdCompl hp).symm (u₀, 1) * (unitsCRTOrdCompl hp).symm (1, uₚ) := by
    apply (unitsCRTOrdCompl hp).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, unitsCRTOrdCompl_apply]
    ext <;> simp [u₀, uₚ]
  have hL : nebentypusCoprimePart hp χ (u₀ : ZMod (ordCompl[p] N)) =
      ((χ ((unitsCRTOrdCompl hp).symm (u₀, 1)) : ℂˣ) : ℂ) := by
    simp [nebentypusCoprimePart]
  have hR : nebentypusPrimePart hp χ (uₚ : ZMod (p ^ N.factorization p)) =
      ((χ ((unitsCRTOrdCompl hp).symm (1, uₚ)) : ℂˣ) : ℂ) := by
    simp [nebentypusPrimePart]
  rw [hL, hR, ← Units.val_mul, ← map_mul, ← hu_split]

/-- Multiplying a primitive character $\psi \bmod p^m$ by the lift of any character $\eta \bmod p^e$
with $e < m$ preserves primitivity modulo $p^m$. -/
theorem isPrimitive_mul_changeLevel_primePow {p e m : ℕ} (hp : p.Prime) (he : e < m)
    [NeZero (p ^ m)] {ψ : DirichletCharacter ℂ (p ^ m)} (hψ : ψ.IsPrimitive)
    (ηp : DirichletCharacter ℂ (p ^ e)) :
    (ψ * DirichletCharacter.changeLevel (pow_dvd_pow p he.le) ηp).IsPrimitive := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hek : e ≤ k := by omega
  have hη_fac : DirichletCharacter.changeLevel (pow_dvd_pow p he.le) ηp =
      DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ k))
        (DirichletCharacter.changeLevel (pow_dvd_pow p hek) ηp) := by
    refine MulChar.ext fun u ↦ ?_
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (pow_dvd_pow p he.le) u,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ (pow_dvd_pow p (Nat.le_succ k)) u]
    have hstep := DirichletCharacter.changeLevel_eq_cast_of_dvd ηp (pow_dvd_pow p hek)
      (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ k)) u)
    rw [ZMod.unitsMap_val] at hstep
    rw [hstep]
    congr 1
    rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ (k + 1))),
      ZMod.cast_natCast (pow_dvd_pow p he.le),
      ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ k)),
      ZMod.cast_natCast (pow_dvd_pow p hek)]
  by_contra hnot
  obtain ⟨φ, hφ⟩ := (rohrlichCyclotomic_not_isPrimitive_iff_mem_range hp _).mp hnot
  have hψ_eq : ψ = DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ k))
      (φ * (DirichletCharacter.changeLevel (pow_dvd_pow p hek) ηp)⁻¹) := by
    rw [map_mul, map_inv, hφ, ← hη_fac, mul_inv_cancel_right]
  have hψ_not : ¬ ψ.IsPrimitive :=
    (rohrlichCyclotomic_not_isPrimitive_iff_mem_range hp ψ).mpr ⟨_, hψ_eq.symm⟩
  exact hψ_not hψ

/-- For $e < m$ and primitive $\psi \bmod p^m$, the dual twist character
$\psi' = \psi^{-1} \cdot \tilde{\eta}^{-1}$ is primitive modulo $p^m$. -/
theorem isPrimitive_inv_mul_changeLevel_inv {p e m : ℕ} (hp : p.Prime) (he : e < m)
    [NeZero (p ^ m)] {ψ : DirichletCharacter ℂ (p ^ m)} (hψ : ψ.IsPrimitive)
    (ηp : DirichletCharacter ℂ (p ^ e)) :
    (ψ⁻¹ * (DirichletCharacter.changeLevel (pow_dvd_pow p he.le) ηp)⁻¹).IsPrimitive := by
  have hprod := isPrimitive_mul_changeLevel_primePow hp he hψ ηp
  have hinv := hprod.inv
  simpa [_root_.mul_inv_rev, mul_comm] using hinv

end CompanionAndNebentypus

/-! ### 2. Exact Twisted Fricke Formula -/

section TwistedFricke

/-- The exact twisted Fricke scalar $\omega_\psi$ in
$\mathcal{W}_L(f \otimes \psi) = \omega_\psi \cdot (g_0 \otimes \psi')$, where
$L = \mathrm{ordCompl}[p](N) \cdot p^{2 m}$ and $\psi' = \psi^{-1}\tilde{\eta}^{-1}$. -/
@[expose] noncomputable def twistedFrickeScalar {p N m : ℕ} [NeZero N] (hp : p.Prime)
    (hm : N.factorization p ≤ m) [NeZero (p ^ m)] (χ : (ZMod N)ˣ →* ℂˣ)
    (ψ : DirichletCharacter ℂ (p ^ m)) : ℂ :=
  nebentypusCoprimePart hp χ (-((p ^ m : ℕ) : ZMod (ordCompl[p] N))) *
    nebentypusPrimePart hp χ (-((ordCompl[p] N : ℕ) : ZMod (p ^ N.factorization p))) *
    ψ (ordCompl[p] N) *
    (gaussSum ψ ZMod.stdAddChar *
      gaussSum (ψ * DirichletCharacter.changeLevel (pow_dvd_pow p hm) (nebentypusPrimePart hp χ))
        ZMod.stdAddChar / ((p ^ m : ℕ) : ℂ))

/-- Unfolding identity for `twistedFrickeScalar`. -/
theorem twistedFrickeScalar_def {p N m : ℕ} [NeZero N] (hp : p.Prime)
    (hm : N.factorization p ≤ m) [NeZero (p ^ m)] (χ : (ZMod N)ˣ →* ℂˣ)
    (ψ : DirichletCharacter ℂ (p ^ m)) :
    twistedFrickeScalar hp hm χ ψ =
      nebentypusCoprimePart hp χ (-((p ^ m : ℕ) : ZMod (ordCompl[p] N))) *
        nebentypusPrimePart hp χ (-((ordCompl[p] N : ℕ) : ZMod (p ^ N.factorization p))) *
        ψ (ordCompl[p] N) *
        (gaussSum ψ ZMod.stdAddChar *
          gaussSum (ψ * DirichletCharacter.changeLevel (pow_dvd_pow p hm)
            (nebentypusPrimePart hp χ)) ZMod.stdAddChar / ((p ^ m : ℕ) : ℂ)) :=
  rfl

private lemma twistedFricke_matrix_identity {p N m : ℕ} [NeZero N] (hp : p.Prime)
    (hm : max 2 (N.factorization p + 1) ≤ m) [NeZero (p ^ m)]
    (a : (ZMod (p ^ m))ˣ) :
    let N₀ := ordCompl[p] N
    let e := N.factorization p
    let M := p ^ m
    let L := N₀ * M ^ 2
    have hN0_pos : 0 < N₀ := Nat.ordCompl_pos p (NeZero.ne N)
    have hL_pos : 0 < L := Nat.mul_pos hN0_pos (pow_pos (pow_pos hp.pos m) 2)
    have _ : NeZero L := ⟨hL_pos.ne'⟩
    have huN0 : IsUnit (N₀ : ZMod M) :=
      (ZMod.isUnit_iff_coprime N₀ M).mpr ((Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right m)
    let b : (ZMod M)ˣ := -(a * huN0.unit)⁻¹
    ∃ γ : ↥(Gamma0 N),
      upperRightHom (((a : ZMod M).val : ℝ) / M) * TauCeti.frickeGL ℝ L =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (M : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne M))) *
        mapGL ℝ (γ : SL(2, ℤ)) *
        TauCeti.atkinLehnerGL hN0_pos
          (TauCeti.isAtkinLehnerMatrix_atkinLiMatrix (isExactDivisor_ordCompl hp N)) *
        upperRightHom (((b : ZMod M).val : ℝ) / M) ∧
      ZMod.unitsMap (Nat.ordCompl_dvd N p) ((Gamma0Map N).toHomUnits γ) =
        -((ZMod.isUnit_iff_coprime M N₀).mpr
          ((Nat.coprime_ordCompl hp (NeZero.ne N)).pow_left m)).unit ∧
      ZMod.unitsMap (Nat.ordProj_dvd N p) ((Gamma0Map N).toHomUnits γ) =
        (ZMod.unitsMap (pow_dvd_pow p (by omega : e ≤ m)) a)⁻¹ := by
  intro N₀ e M L hN0_pos hL_pos _ huN0 b
  have hem : e ≤ m := by omega
  have hfac : N = N₀ * p ^ e := ordCompl_mul_ordProj_eq p N
  have hdiv : N / N₀ = p ^ e := by
    conv_lhs => rw [hfac]
    exact Nat.mul_div_cancel_left _ hN0_pos
  set w₀ : ℤ := Nat.gcdA N₀ (N / N₀)
  set z₀ : ℤ := -Nat.gcdB N₀ (N / N₀)
  have hbez : (N₀ : ℤ) * w₀ - ((p ^ e : ℕ) : ℤ) * z₀ = 1 := by
    have hg := Nat.gcd_eq_gcd_ab N₀ (N / N₀)
    have hcop : Nat.Coprime N₀ (N / N₀) :=
      hdiv ▸ (Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right e
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    dsimp only [w₀, z₀]
    rw [hdiv] at hg ⊢
    linarith
  set aZ : ℤ := ((a : ZMod M).val : ℤ)
  set bZ : ℤ := ((b : ZMod M).val : ℤ)
  have haM : (aZ : ZMod M) = (a : ZMod M) := by simp [aZ]
  have hbM : (bZ : ZMod M) = (b : ZMod M) := by simp [bZ]
  have hdvd_q : (M : ℤ) ∣ aZ * (N₀ : ℤ) * bZ + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [haM, hbM, show (N₀ : ZMod M) = (huN0.unit : ZMod M) from huN0.unit_spec.symm]
    have hprod : (a : ZMod M) * (huN0.unit : ZMod M) * (b : ZMod M) = -1 := by
      dsimp only [b]
      rw [← Units.val_mul, ← Units.val_mul]
      have h1 : a * huN0.unit * -(a * huN0.unit)⁻¹ = -1 := by simp
      rw [h1, Units.val_neg, Units.val_one]
    rw [hprod, neg_add_cancel]
  obtain ⟨q, hq⟩ := hdvd_q
  let A : ℤ := aZ * (N₀ : ℤ) * w₀ + q * ((p ^ e : ℕ) : ℤ) * z₀
  let B : ℤ := -(aZ + q)
  let C : ℤ := (N₀ : ℤ) * ((M : ℤ) * w₀ + bZ * ((p ^ e : ℕ) : ℤ) * z₀)
  let D : ℤ := -((M : ℤ) + (N₀ : ℤ) * bZ)
  have hdet : (!![A, B; C, D] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]
    dsimp only [A, B, C, D]
    have key : (aZ * (N₀ : ℤ) * w₀ + q * ((p ^ e : ℕ) : ℤ) * z₀) * -((M : ℤ) + (N₀ : ℤ) * bZ) -
        -(aZ + q) * ((N₀ : ℤ) * ((M : ℤ) * w₀ + bZ * ((p ^ e : ℕ) : ℤ) * z₀)) =
        ((M : ℤ) * q - aZ * (N₀ : ℤ) * bZ) * ((N₀ : ℤ) * w₀ - ((p ^ e : ℕ) : ℤ) * z₀) := by ring
    rw [key, hbez, mul_one]
    linarith
  let γSL : SL(2, ℤ) := ⟨!![A, B; C, D], hdet⟩
  have hγ_mem : γSL ∈ Gamma0 N := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    change (N : ℤ) ∣ C
    have hpeM : ((p ^ e : ℕ) : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hem)
    obtain ⟨t, ht⟩ := hpeM
    have hNZ : (N : ℤ) = (N₀ : ℤ) * ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hfac
    rw [hNZ]
    refine ⟨t * w₀ + bZ * z₀, ?_⟩
    dsimp only [C]
    rw [ht]
    ring
  refine ⟨⟨γSL, hγ_mem⟩, ?_, ?_, ?_⟩
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hbezR : (N₀ : ℝ) * (w₀ : ℝ) - (p : ℝ) ^ e * (z₀ : ℝ) = 1 := by
      have h1 : (N₀ : ℝ) * (w₀ : ℝ) - ((p ^ e : ℕ) : ℝ) * (z₀ : ℝ) = 1 := by exact_mod_cast hbez
      simpa [Nat.cast_pow] using h1
    have hqR : (aZ : ℝ) * (N₀ : ℝ) * (bZ : ℝ) + 1 = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hNR : (N : ℝ) = (N₀ : ℝ) * (p : ℝ) ^ e := by
      have h1 : (N : ℝ) = (N₀ : ℝ) * ((p ^ e : ℕ) : ℝ) := by exact_mod_cast hfac
      simpa [Nat.cast_pow] using h1
    have hLR : (L : ℝ) = (N₀ : ℝ) * (M : ℝ) ^ 2 := by dsimp only [L]; push_cast; ring
    have haR : (((a : ZMod M).val : ℝ)) = (aZ : ℝ) := by simp [aZ]
    have hbR : (((b : ZMod M).val : ℝ)) = (bZ : ℝ) := by simp [bZ]
    have hγGL : ((mapGL ℝ γSL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(A : ℝ), (B : ℝ); (C : ℝ), (D : ℝ)] := by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
      ext i j; fin_cases i <;> fin_cases j <;> simp [γSL]
    have hscGL : ((Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (M : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne M))) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(M : ℝ), 0; 0, (M : ℝ)] := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    have hW0 : ((TauCeti.atkinLehnerGL hN0_pos
        (TauCeti.isAtkinLehnerMatrix_atkinLiMatrix (isExactDivisor_ordCompl hp N)) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
        !![(N₀ : ℝ), 1; (N : ℝ) * (z₀ : ℝ), (N₀ : ℝ) * (w₀ : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TauCeti.coe_atkinLehnerGL, TauCeti.atkinLiMatrix_def, w₀, z₀]
    apply Units.ext
    simp only [Matrix.GeneralLinearGroup.coe_mul, hγGL, hscGL, hW0, TauCeti.coe_frickeGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, A, B, C, D, haR, hbR, hLR, hNR] <;>
      field_simp [hM_ne]
    · linear_combination -(aZ : ℝ) * hbezR
    · linear_combination -((aZ : ℝ) * (N₀ : ℝ) * (bZ : ℝ) * hbezR) +
        (M : ℝ) * (q : ℝ) * hbezR - hqR
    · linear_combination -(M : ℝ) * hbezR
    · ring
  · apply Units.ext
    rw [ZMod.unitsMap_val, MonoidHom.coe_toHomUnits, CongruenceSubgroup.Gamma0Map_apply]
    change ZMod.castHom (Nat.ordCompl_dvd N p) (ZMod N₀) ((D : ℤ) : ZMod N) =
      (-((M : ℕ) : ZMod N₀))
    rw [map_intCast]
    dsimp only [D]
    push_cast
    simp
  · apply Units.ext
    rw [ZMod.unitsMap_val, MonoidHom.coe_toHomUnits, CongruenceSubgroup.Gamma0Map_apply]
    change ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ e)) ((D : ℤ) : ZMod N) =
      (((ZMod.unitsMap (pow_dvd_pow p hem) a)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
    rw [map_intCast]
    dsimp only [D]
    have hM0 : ((M : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hem))
    push_cast
    rw [show ((M : ℕ) : ZMod (p ^ e)) = 0 from by exact_mod_cast hM0, zero_add]
    have hred_b : -((N₀ : ZMod (p ^ e)) * (bZ : ZMod (p ^ e))) =
        ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (-((N₀ : ZMod M) * (b : ZMod M))) := by
      rw [map_neg, map_mul, map_natCast, ← hbM, map_intCast]
    have hNb : -((N₀ : ZMod M) * (b : ZMod M)) = ((a⁻¹ : (ZMod M)ˣ) : ZMod M) := by
      set uN0 : (ZMod M)ˣ := huN0.unit
      have huN0_val : (N₀ : ZMod M) = (uN0 : ZMod M) := huN0.unit_spec.symm
      have hb_eq : b = -(a * uN0)⁻¹ := rfl
      rw [hb_eq, huN0_val, ← Units.val_mul, ← Units.val_neg]
      have h1 : -(uN0 * -(a * uN0)⁻¹) = a⁻¹ := by
        rw [mul_neg, neg_neg, _root_.mul_inv_rev, mul_inv_cancel_left]
      rw [h1]
    rw [hred_b, hNb]
    have hinv : ((ZMod.unitsMap (pow_dvd_pow p hem) a)⁻¹ : (ZMod (p ^ e))ˣ) =
        ZMod.unitsMap (pow_dvd_pow p hem) a⁻¹ := (map_inv _ a).symm
    rw [hinv]; rfl

/-- **Exact Twisted Fricke Action Formula** (Atkin--Li 1978; Rohrlich 1984): for every prime $p$,
level $N \ge 1$, weight $k$, nebentypus $\chi$, cusp form $f \in S_k(\Gamma_1(N), \chi)$, depth
$m \ge \max(2, v_p(N) + 1)$, $L = \mathrm{ordCompl}[p](N) \cdot p^{2 m}$, and primitive character
$\psi \bmod p^m$, the normalized Fricke operator maps $f \otimes \psi$ to
$\omega_\psi \cdot (g_0 \otimes (\psi^{-1}\tilde{\eta}^{-1}))$. -/
theorem normalizedFricke_cuspForm_twist_eq {p N m : ℕ} [NeZero N] (hp : p.Prime)
    (hm : max 2 (N.factorization p + 1) ≤ m) {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) k χ) [NeZero (p ^ m)]
    (ψ : DirichletCharacter ℂ (p ^ m)) (hψ : ψ.IsPrimitive) :
    let N₀ := ordCompl[p] N
    let e := N.factorization p
    let M := p ^ m
    let L := N₀ * M ^ 2
    have hL_pos : 0 < L := Nat.mul_pos (Nat.ordCompl_pos p (NeZero.ne N))
      (pow_pos (pow_pos hp.pos m) 2)
    let _ : NeZero L := ⟨hL_pos.ne'⟩
    have hem : e ≤ m := by omega
    have hNL : N * M ∣ L := by
      have hfac : N = N₀ * p ^ e := ordCompl_mul_ordProj_eq p N
      rw [hfac, mul_assoc]
      dsimp only [L, M]
      rw [sq, ← pow_add, ← pow_add]
      exact mul_dvd_mul_left N₀ (pow_dvd_pow p (by omega))
    have hML : M * M ∣ L := by
      dsimp only [L]; rw [sq]; exact dvd_mul_left _ _
    TauCeti.normalizedFrickeOperatorCusp k (CuspForm.twist ψ hNL hML f) =
      twistedFrickeScalar hp hem χ ψ •
        CuspForm.twist
          (ψ⁻¹ * (DirichletCharacter.changeLevel (pow_dvd_pow p hem)
            (nebentypusPrimePart hp χ))⁻¹)
          hNL hML (coprimeAtkinLehnerCompanion hp f) := by
  intro N₀ e M L hL_pos _ hem hNL hML
  have he_lt : e < m := by omega
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have _ : NeZero N₀ := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
  set ηp : DirichletCharacter ℂ (p ^ e) := nebentypusPrimePart hp χ
  set χ₀ : DirichletCharacter ℂ N₀ := nebentypusCoprimePart hp χ
  set ηLift : DirichletCharacter ℂ M := DirichletCharacter.changeLevel (pow_dvd_pow p hem) ηp
  set ψ' : DirichletCharacter ℂ M := ψ⁻¹ * ηLift⁻¹
  have hψ_η_prim : (ψ * ηLift).IsPrimitive := isPrimitive_mul_changeLevel_primePow hp he_lt hψ ηp
  have hψ'_prim : ψ'.IsPrimitive := isPrimitive_inv_mul_changeLevel_inv hp he_lt hψ ηp
  set g₀ := coprimeAtkinLehnerCompanion hp f
  have hnebf : ∀ g : ↥(Gamma0 N),
      (f : ℍ → ℂ) ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
        (χ ((Gamma0Map N).toHomUnits g) : ℂ) • (f : ℍ → ℂ) :=
    (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hfχ
  have huN0 : IsUnit (N₀ : ZMod M) :=
    (ZMod.isUnit_iff_coprime N₀ M).mpr ((Nat.coprime_ordCompl hp (NeZero.ne N)).symm.pow_right m)
  have huM_N0 : IsUnit (M : ZMod N₀) :=
    (ZMod.isUnit_iff_coprime M N₀).mpr ((Nat.coprime_ordCompl hp (NeZero.ne N)).pow_left m)
  have htwist_slash : ∀ (H : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (Φ : ZMod M → ℂ),
      (CuspForm.twist Φ hNL hML H : ℍ → ℂ) =
        (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a • ((H : ℍ → ℂ) ∣[k] upperRightHom ((a.val : ℝ) / M)) := by
    intro H Φ; ext τ
    simp only [CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      ModularForm.slash_upperRightHom_apply]
  have hnormL : TauCeti.atkinLehnerNormalizer L k =
      TauCeti.atkinLehnerNormalizer N₀ k * (M : ℂ) ^ (2 - k) := by
    dsimp only [L]
    rw [sq, TauCeti.atkinLehnerNormalizer_mul, TauCeti.atkinLehnerNormalizer_mul, ← sq,
      TauCeti.atkinLehnerNormalizer_sq]
  have hM_cancel : (M : ℂ) ^ (2 - k) * (M : ℂ) ^ (k - 2) = 1 := by
    rw [← zpow_add₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)), show (2 - k) + (k - 2) = 0 by ring,
      zpow_zero]
  have hg₀_coe : (g₀ : ℍ → ℂ) = TauCeti.atkinLehnerNormalizer N₀ k •
      ((f : ℍ → ℂ) ∣[k] TauCeti.atkinLehnerGL (Nat.ordCompl_pos p (NeZero.ne N))
        (TauCeti.isAtkinLehnerMatrix_atkinLiMatrix (isExactDivisor_ordCompl hp N))) := by
    dsimp only [g₀, coprimeAtkinLehnerCompanion]
    rw [FunLike.coe_smul, TauCeti.coe_atkinLehnerOperatorGamma1Cusp]
  have hterm_unit : ∀ a : (ZMod M)ˣ,
      TauCeti.atkinLehnerNormalizer L k •
        (((f : ℍ → ℂ) ∣[k] upperRightHom (((a : ZMod M).val : ℝ) / M)) ∣[k] TauCeti.frickeGL ℝ L) =
      (χ₀ (-(M : ZMod N₀)) * ηLift⁻¹ (a : ZMod M)) •
        ((g₀ : ℍ → ℂ) ∣[k]
          upperRightHom ((((-(a * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℝ) / M)) :=
    fun a ↦ by
      obtain ⟨γ, hmat, hγN0, hγpe⟩ := twistedFricke_matrix_identity hp hm a
      have hsc : (f : ℍ → ℂ) ∣[k] Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (M : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne M))) =
          (M : ℂ) ^ (k - 2) • (f : ℍ → ℂ) := by
        rw [ModularForm.slash_scalar, Units.val_mk0]
        simp
      have hχγ : ((χ ((Gamma0Map N).toHomUnits γ) : ℂˣ) : ℂ) =
          χ₀ (-(M : ZMod N₀)) * ηLift⁻¹ (a : ZMod M) := by
        rw [nebentypus_apply_eq_coprimePart_mul_primePart hp χ, hγN0, hγpe]
        have h1 : ((-(huM_N0.unit : (ZMod N₀)ˣ) : (ZMod N₀)ˣ) : ZMod N₀) = -(M : ZMod N₀) := by
          rw [Units.val_neg, huM_N0.unit_spec]
        have h2 : ηp (((ZMod.unitsMap (pow_dvd_pow p hem) a)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
            ηLift⁻¹ (a : ZMod M) := by
          have hne : ηLift (a : ZMod M) ≠ 0 := MulChar.apply_ne_zero_iff.mpr a.isUnit
          refine mul_right_cancel₀ hne ?_
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit]
          have hηL : ηLift (a : ZMod M) =
              ηp (ZMod.unitsMap (pow_dvd_pow p hem) a : ZMod (p ^ e)) := by
            dsimp only [ηLift]
            rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ηp (pow_dvd_pow p hem) a]
            rfl
          rw [hηL, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        rw [h1, h2]
      have hdet_W0 : 0 < ((TauCeti.atkinLehnerGL (Nat.ordCompl_pos p (NeZero.ne N))
          (TauCeti.isAtkinLehnerMatrix_atkinLiMatrix (isExactDivisor_ordCompl hp N))).det : ℝ) := by
        rw [TauCeti.val_det_atkinLehnerGL]
        exact Nat.cast_pos.mpr (Nat.ordCompl_pos p (NeZero.ne N))
      have hdet_b : 0 < ((upperRightHom ((((-(a * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℝ) /
          M)).det : ℝ) := by
        simp [Matrix.GeneralLinearGroup.val_det_apply]
      have hdet_γ : 0 < ((mapGL ℝ (γ : SL(2, ℤ))).det : ℝ) := by simp
      rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, SlashAction.slash_mul,
        SlashAction.slash_mul, hsc, ModularForm.smul_slash_of_det_pos k hdet_γ, hnebf γ,
        ModularForm.smul_slash_of_det_pos k hdet_W0, ModularForm.smul_slash_of_det_pos k hdet_W0,
        ModularForm.smul_slash_of_det_pos k hdet_b, ModularForm.smul_slash_of_det_pos k hdet_b,
        hg₀_coe, ModularForm.smul_slash_of_det_pos k hdet_b, hnormL, hχγ]
      simp only [smul_smul]
      congr 1
      calc TauCeti.atkinLehnerNormalizer N₀ k * (M : ℂ) ^ (2 - k) *
            ((M : ℂ) ^ (k - 2) * (χ₀ (-(M : ZMod N₀)) * ηLift⁻¹ (a : ZMod M)))
          = ((M : ℂ) ^ (2 - k) * (M : ℂ) ^ (k - 2)) *
              (χ₀ (-(M : ZMod N₀)) * ηLift⁻¹ (a : ZMod M) *
                TauCeti.atkinLehnerNormalizer N₀ k) := by
              ring
        _ = χ₀ (-(M : ZMod N₀)) * ηLift⁻¹ (a : ZMod M) * TauCeti.atkinLehnerNormalizer N₀ k := by
              rw [hM_cancel, one_mul]
  have hsum_units : ∀ (Φ : ZMod M → ℂ) (F : ZMod M → ℍ → ℂ),
      (∀ x : ZMod M, ¬ IsUnit x → Φ x = 0) →
      (∑ x : ZMod M, Φ x • F x) = ∑ u : (ZMod M)ˣ, Φ (u : ZMod M) • F (u : ZMod M) := by
    intro Φ F hΦ0
    symm
    refine Finset.sum_of_injOn (fun u : (ZMod M)ˣ ↦ (u : ZMod M))
      Units.val_injective.injOn (fun _ _ ↦ Finset.mem_univ _) (fun x _ hx ↦ ?_) (fun _ _ ↦ rfl)
    have hnu : ¬ IsUnit x := by
      rintro ⟨u, rfl⟩
      exact hx ⟨u, Finset.mem_univ u, rfl⟩
    rw [hΦ0 x hnu, zero_smul]
  have hdft_zero : ∀ (φ : DirichletCharacter ℂ M), φ.IsPrimitive →
      ∀ x : ZMod M, ¬ IsUnit x → 𝓕 (⇑φ) x = 0 := fun φ hφ x hx ↦ by
    rw [hφ.fourierTransform_eq_inv_mul_gaussSum,
      MulChar.map_nonunit _ (by simpa using hx), zero_mul]
  have hreidx : ∀ b : (ZMod M)ˣ,
      (ψ⁻¹ (-((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M)) * gaussSum ψ ZMod.stdAddChar) *
        (χ₀ (-(M : ZMod N₀)) * ηLift⁻¹ ((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M)) =
      twistedFrickeScalar hp hem χ ψ * 𝓕 (⇑ψ') (b : ZMod M) := fun b ↦ by
    have hψ_val : ψ⁻¹ (-((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M)) =
        ψ (N₀ : ZMod M) * ψ (b : ZMod M) := by
      have harg : -((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) =
          (((b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) := by
        rw [Units.val_neg, neg_neg]
      rw [harg]
      have hinv : ψ⁻¹ (((b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) =
          ψ ((b * huN0.unit : (ZMod M)ˣ) : ZMod M) := by
        have hne' : ψ (((b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) ≠ 0 :=
          MulChar.apply_ne_zero_iff.mpr (b * huN0.unit)⁻¹.isUnit
        refine mul_right_cancel₀ hne' ?_
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (b * huN0.unit)⁻¹.isUnit,
          ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [hinv, Units.val_mul, map_mul, huN0.unit_spec, mul_comm]
    have hη_val : ηLift⁻¹ ((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) =
        ηp (-(N₀ : ZMod (p ^ e))) * ηLift (b : ZMod M) := by
      have hne' : ηLift ((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) ≠ 0 :=
        MulChar.apply_ne_zero_iff.mpr (-(b * huN0.unit)⁻¹).isUnit
      have hinv : ηLift⁻¹ ((-(b * huN0.unit)⁻¹ : (ZMod M)ˣ) : ZMod M) =
          ηLift ((-(b * huN0.unit) : (ZMod M)ˣ) : ZMod M) := by
        refine mul_right_cancel₀ hne' ?_
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (-(b * huN0.unit)⁻¹).isUnit,
          ← map_mul, ← Units.val_mul]
        have h1 : (-(b * huN0.unit)) * (-(b * huN0.unit)⁻¹) = 1 := by simp
        rw [h1, Units.val_one, map_one]
      rw [hinv, show ((-(b * huN0.unit) : (ZMod M)ˣ) : ZMod M) =
          ((-(huN0.unit) : (ZMod M)ˣ) : ZMod M) * (b : ZMod M) from by
            rw [Units.val_neg, Units.val_mul, Units.val_neg]; ring,
        map_mul]
      congr 1
      dsimp only [ηLift]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ηp (pow_dvd_pow p hem) (-huN0.unit),
        Units.val_neg, huN0.unit_spec, ZMod.cast_neg (pow_dvd_pow p hem),
        ZMod.cast_natCast (pow_dvd_pow p hem)]
    have hdft_ψ' : 𝓕 (⇑ψ') (b : ZMod M) =
        (ψ * ηLift) (-1) * (ψ * ηLift) (b : ZMod M) * gaussSum (ψ * ηLift)⁻¹ ZMod.stdAddChar := by
      have hψ'_eq : ψ' = (ψ * ηLift)⁻¹ := by
        dsimp only [ψ']; rw [_root_.mul_inv_rev, mul_comm]
      rw [hψ'_prim.fourierTransform_eq_inv_mul_gaussSum, hψ'_eq, inv_inv,
        show -(b : ZMod M) = (-1 : ZMod M) * (b : ZMod M) by ring, map_mul]
    have hgauss_prod : gaussSum (ψ * ηLift) ZMod.stdAddChar *
        gaussSum (ψ * ηLift)⁻¹ ZMod.stdAddChar = (ψ * ηLift) (-1) * (M : ℂ) := by
      have h := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
        hψ_η_prim (ZMod.isPrimitive_stdAddChar M)
      simpa [ZMod.card, M] using h
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hneg1_sq : (ψ * ηLift) (-1) * (ψ * ηLift) (-1) = 1 :=
      (ψ * ηLift).apply_neg_one_mul_self
    rw [hψ_val, hη_val, hdft_ψ']
    dsimp only [twistedFrickeScalar]
    calc (ψ (N₀ : ZMod M) * ψ (b : ZMod M) * gaussSum ψ ZMod.stdAddChar) *
            (χ₀ (-(M : ZMod N₀)) * (ηp (-(N₀ : ZMod (p ^ e))) * ηLift (b : ZMod M)))
        = χ₀ (-(M : ZMod N₀)) * ηp (-(N₀ : ZMod (p ^ e))) * ψ (N₀ : ZMod M) *
            gaussSum ψ ZMod.stdAddChar * ((ψ * ηLift) (b : ZMod M)) *
            ((ψ * ηLift) (-1) * (ψ * ηLift) (-1)) := by
            rw [hneg1_sq, mul_one, MulChar.mul_apply]; ring
      _ = χ₀ (-(M : ZMod N₀)) * ηp (-(N₀ : ZMod (p ^ e))) * ψ (N₀ : ZMod M) *
            gaussSum ψ ZMod.stdAddChar * ((ψ * ηLift) (b : ZMod M)) *
            ((ψ * ηLift) (-1) * ((gaussSum (ψ * ηLift) ZMod.stdAddChar *
              gaussSum (ψ * ηLift)⁻¹ ZMod.stdAddChar) / (M : ℂ))) := by
            rw [hgauss_prod, mul_div_cancel_right₀ _ hM_ne]
      _ = _ := by ring
  apply DFunLike.coe_injective
  rw [TauCeti.coe_normalizedFrickeOperatorCusp, FunLike.coe_smul,
    htwist_slash f (⇑ψ), htwist_slash g₀ (⇑ψ')]
  have hdetL : 0 < ((TauCeti.frickeGL ℝ L).det : ℝ) := TauCeti.val_det_frickeGL_pos
  rw [ModularForm.smul_slash_of_det_pos k hdetL, SlashAction.sum_slash]
  simp_rw [ModularForm.smul_slash_of_det_pos k hdetL]
  rw [smul_comm, Finset.smul_sum]
  have h_lhs_units :
      (∑ a : ZMod M, TauCeti.atkinLehnerNormalizer L k • (𝓕 (⇑ψ) a •
        (((f : ℍ → ℂ) ∣[k] upperRightHom ((a.val : ℝ) / M)) ∣[k] TauCeti.frickeGL ℝ L))) =
      ∑ a : (ZMod M)ˣ, (𝓕 (⇑ψ) (a : ZMod M)) •
        (TauCeti.atkinLehnerNormalizer L k •
          (((f : ℍ → ℂ) ∣[k] upperRightHom (((a : ZMod M).val : ℝ) / M)) ∣[k]
            TauCeti.frickeGL ℝ L)) := by
    have hcomm : ∀ a : ZMod M,
        TauCeti.atkinLehnerNormalizer L k • (𝓕 (⇑ψ) a •
          (((f : ℍ → ℂ) ∣[k] upperRightHom ((a.val : ℝ) / M)) ∣[k] TauCeti.frickeGL ℝ L)) =
        𝓕 (⇑ψ) a • (TauCeti.atkinLehnerNormalizer L k •
          (((f : ℍ → ℂ) ∣[k] upperRightHom ((a.val : ℝ) / M)) ∣[k] TauCeti.frickeGL ℝ L)) :=
      fun a ↦ smul_comm _ _ _
    simp_rw [hcomm]
    exact hsum_units (𝓕 (⇑ψ)) _ (hdft_zero ψ hψ)
  have h_rhs_units :
      (∑ b : ZMod M, 𝓕 (⇑ψ') b • ((g₀ : ℍ → ℂ) ∣[k] upperRightHom ((b.val : ℝ) / M))) =
      ∑ b : (ZMod M)ˣ, 𝓕 (⇑ψ') (b : ZMod M) •
        ((g₀ : ℍ → ℂ) ∣[k] upperRightHom (((b : ZMod M).val : ℝ) / M)) :=
    hsum_units (𝓕 (⇑ψ')) _ (hdft_zero ψ' hψ'_prim)
  rw [h_lhs_units, h_rhs_units, smul_comm (twistedFrickeScalar hp hem χ ψ) ((M : ℂ)⁻¹)]
  congr 1
  rw [Finset.smul_sum]
  let eBij : (ZMod M)ˣ ≃ (ZMod M)ˣ :=
    { toFun := fun a ↦ -(a * huN0.unit)⁻¹
      invFun := fun b ↦ -(b * huN0.unit)⁻¹
      left_inv := fun a ↦ by
        dsimp only
        rw [neg_mul, inv_neg, neg_neg, _root_.mul_inv_rev, inv_inv, mul_comm a huN0.unit,
          inv_mul_cancel_left]
      right_inv := fun b ↦ by
        dsimp only
        rw [neg_mul, inv_neg, neg_neg, _root_.mul_inv_rev, inv_inv, mul_comm b huN0.unit,
          inv_mul_cancel_left] }
  refine Finset.sum_equiv eBij (fun _ ↦ by simp) fun a _ ↦ ?_
  rw [hterm_unit a, smul_smul, smul_smul, hψ.fourierTransform_eq_inv_mul_gaussSum]
  have ha_eq : a = -(eBij a * huN0.unit)⁻¹ := (eBij.left_inv a).symm
  have harg_eq : -(a * huN0.unit)⁻¹ = eBij a := rfl
  rw [harg_eq]
  conv_lhs => arg 1; rw [ha_eq]
  rw [hreidx (eBij a)]

end TwistedFricke

end PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly
