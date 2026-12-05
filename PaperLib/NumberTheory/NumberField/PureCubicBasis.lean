/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorInverse
public import PaperLib.NumberTheory.NumberField.IndexForm.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.RingTheory.AdjoinRoot

import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis

/-!
# Integral Bases, Discriminants, Index Forms, and Congruences of Pure Cubic Fields

Arithmetic of pure cubic fields $K = \mathbb{Q}(\sqrt[3]{m})$ ($m \ne \pm 1$ cube-free) under
standard Lean axioms: `Int.Cubefree` and $m = h k^2$; irreducibility of $X^3 - m$, traces/norms,
power-basis discriminant $-27 m^2$; Type I ($\{1, \theta, \theta^2/k\}$, $\Delta_K = -27 h^2 k^2$,
index form $k x_1^3 - h x_2^3$) and Type II ($\{1, \theta, (k^2 + s k^2 \theta + \theta^2)/(3k)\}$,
$\Delta_K = -3 h^2 k^2$) integral bases; $\{0, 1, 3\}$ cubic congruence root counts and Hensel
lifting mod $p^e$; pure cubic Thue–Mahler finiteness; and explicit witnesses.
-/

public section

open Module Polynomial
open scoped NumberField

/-! ### 1. Cube-free integers and canonical `h * k ^ 2` decomposition -/
namespace Int
/-- An integer `m : ℤ` is cube-free if `m.natAbs` is cube-free in `ℕ`. -/
@[expose] def Cubefree (m : ℤ) : Prop := m.natAbs.Cubefree

/-- Definitional unfolding of `Int.Cubefree`. -/
theorem cubefree_def (m : ℤ) : m.Cubefree = m.natAbs.Cubefree := by rfl

/-- Characterization of `Int.Cubefree`: no prime cube `p ^ 3` divides `m` in `ℤ`. -/
@[simp, grind =] theorem cubefree_iff {m : ℤ} :
    m.Cubefree ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ m := by
  rw [cubefree_def, Nat.cubefree_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [show (p : ℤ) ^ 3 = ((p ^ 3 : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd]

/-- Every cube-free integer is nonzero. -/
theorem Cubefree.ne_zero {m : ℤ} (hm : m.Cubefree) : m ≠ 0 :=
  Int.natAbs_ne_zero.mp (Nat.Cubefree.ne_zero hm)

/-- Negating an integer preserves cube-freeness. -/
theorem cubefree_neg {m : ℤ} : (-m).Cubefree ↔ m.Cubefree := by
  rw [cubefree_def, cubefree_def, Int.natAbs_neg]

/-- Every squarefree integer is cube-free. -/
theorem cubefree_of_squarefree {m : ℤ} (hm : Squarefree m) : m.Cubefree :=
  (Int.squarefree_natAbs.mpr hm).cubefree

/-- A product `h * k ^ 2` of coprime squarefree integers `h` and `k` is cube-free. -/
theorem cubefree_of_squarefree_mul_sq {h k : ℤ} (hh : Squarefree h) (hk : Squarefree k)
    (hcop : IsCoprime h k) : (h * k ^ 2).Cubefree := by
  rw [cubefree_iff]; intro p hp hdvd; have hpz := Nat.prime_iff_prime_int.mp hp
  have hsq : ∀ {u : ℤ}, Squarefree u → (p : ℤ) ^ 2 ∣ u → False :=
    fun hu h2 ↦ Int.squarefree_iff_prime_sq_not_dvd.mp hu p hp h2
  by_cases hph : (p : ℤ) ∣ h
  · have hnk : ¬ (p : ℤ) ∣ k := fun hpk ↦ hpz.not_isUnit (hcop.isUnit_of_dvd' hph hpk)
    exact hsq hh ((pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans
      ((((hpz.coprime_iff_not_dvd.mpr hnk).pow_left).pow_right).dvd_of_dvd_mul_right hdvd))
  · have hpk2 : (p : ℤ) ^ 3 ∣ k ^ 2 :=
      ((hpz.coprime_iff_not_dvd.mpr hph).pow_left).dvd_of_dvd_mul_left hdvd
    obtain ⟨k', rfl⟩ := hpz.dvd_of_dvd_pow ((dvd_pow_self (p : ℤ) (by decide : 3 ≠ 0)).trans hpk2)
    have hpk' : (p : ℤ) ∣ k' ^ 2 := (Int.mul_dvd_mul_iff_left (pow_ne_zero 2 hpz.ne_zero)).mp
      (by rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring, mul_pow] at hpk2; exact hpk2)
    obtain ⟨q, hq⟩ := hpz.dvd_of_dvd_pow hpk'; exact hsq hk ⟨q, by rw [hq]; ring⟩

/-- Unique canonical decomposition `m = h * k ^ 2` for cube-free `m : ℤ`. -/
theorem existsUnique_squarefree_mul_sq_of_cubefree {m : ℤ} (hm : m.Cubefree) :
    ∃! x : ℤ × ℤ, 0 < x.2 ∧ Squarefree x.1 ∧ Squarefree x.2 ∧ IsCoprime x.1 x.2 ∧
      m = x.1 * x.2 ^ 2 := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hm_abs⟩, huniq⟩ := Nat.existsUnique_squarefree_mul_sq_of_cubefree hm
  have hb_pos : (0 : ℤ) < b := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hb.ne_zero)
  have hab_cop : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hab)
  obtain ⟨s, hs_sf, hs_cop, hms⟩ :
      ∃ s : ℤ, Squarefree s ∧ IsCoprime s b ∧ m = s * (b : ℤ) ^ 2 := by
    rcases Int.natAbs_eq m with hpos | hneg
    · exact ⟨a, Int.squarefree_natCast.mpr ha, hab_cop, by rw [hpos, hm_abs]; push_cast; rfl⟩
    · exact ⟨-(a : ℤ), fun x hx ↦ (Int.squarefree_natCast.mpr ha) x (Int.dvd_neg.mp hx),
        hab_cop.neg_left, by rw [hneg, hm_abs]; push_cast; ring⟩
  refine ⟨(s, b), ⟨hb_pos, hs_sf, Int.squarefree_natCast.mpr hb, hs_cop, hms⟩,
    fun ⟨h', k'⟩ ⟨_, hh', hk', hc', hm'⟩ ↦ ?_⟩
  have hEq := huniq (h'.natAbs, k'.natAbs) ⟨Int.squarefree_natAbs.mpr hh',
    Int.squarefree_natAbs.mpr hk', Int.isCoprime_iff_nat_coprime.mp hc',
    by rw [hm', Int.natAbs_mul, Int.natAbs_pow]⟩
  have hk'_eq : k' = b := by have := congrArg Prod.snd hEq; omega
  exact Prod.ext (mul_right_cancel₀ (pow_ne_zero 2 hb_pos.ne') (by rw [← hms, hm', hk'_eq])) hk'_eq
end Int

/-! ### 2. Pure cubic irreducibility, minimal polynomial, traces, and norm -/
namespace NumberField.PureCubic
/-- A cube-free integer `m ≠ ±1` is not a rational cube. -/
theorem not_isCube_rat_of_cubefree {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    (q : ℚ) : q ^ 3 ≠ (m : ℚ) := by
  intro hq
  have hmul : q.num ^ 3 = m * (q.den : ℤ) ^ 3 := by exact_mod_cast
    (by rw [← Rat.mul_den_eq_num, mul_pow, hq] : (q.num : ℚ) ^ 3 = (m : ℚ) * (q.den : ℚ) ^ 3)
  have hnat : q.num.natAbs ^ 3 = m.natAbs * q.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hmul
  have hden1 : q.den = 1 := Nat.dvd_one.mp <| (dvd_pow_self _ (by decide : 3 ≠ 0)).trans
    (((q.reduced.symm).pow 3 3).dvd_of_dvd_mul_right ⟨m.natAbs, by rw [hnat]; ring⟩)
  rw [hden1, one_pow, mul_one] at hnat
  have hnum_le1 : q.num.natAbs ≤ 1 := by
    by_contra hgt; exact hm q.num.natAbs.minFac (Nat.minFac_prime (by omega))
      (hnat ▸ pow_dvd_pow_of_dvd (Nat.minFac_dvd q.num.natAbs) 3)
  have hnum_nz : q.num.natAbs ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hnat; exact hm.ne_zero (Int.natAbs_eq_zero.mp hnat.symm)
  rw [hden1, Nat.cast_one, one_pow, mul_one] at hmul
  rcases Int.natAbs_eq q.num with hpos | hneg
  · exact hm1 (by rw [← hmul, show q.num = 1 by omega]; decide)
  · exact hm_neg (by rw [← hmul, show q.num = -1 by omega]; decide)

/-- For every cube-free integer `m ≠ ±1`, `X ^ 3 - C (m : ℚ)` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_cube_sub_C {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1) :
    Irreducible (X ^ 3 - C (m : ℚ)) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three (not_isCube_rat_of_cubefree hm hm1 hm_neg)

/-- Any integer `m` with `m ^ 2 % 9 ≠ 1` satisfies `m ≠ 1 ∧ m ≠ -1`. -/
theorem ne_one_and_ne_neg_one_of_sq_mod_nine_ne {m : ℤ} (hm9 : m ^ 2 % 9 ≠ 1) :
    m ≠ 1 ∧ m ≠ -1 := ⟨fun h ↦ hm9 (by subst h; decide), fun h ↦ hm9 (by subst h; decide)⟩

section PowerBasisAndTraces
variable {K : Type*} [Field K] [Algebra ℚ K]
private lemma isIntegral_rat_of_cube {m : ℤ} {θ : K} (hθ : θ ^ 3 = (m : K)) : IsIntegral ℚ θ :=
  IsIntegral.of_pow (by decide : 0 < 3) (hθ.symm ▸ isIntegral_intCast m)

/-- Minimal polynomial over `ℚ` of `θ` with `θ ^ 3 = m` (`m` cube-free, `m ≠ ±1`). -/
theorem minpoly_eq_X_cube_sub_C {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    {θ : K} (hθ : θ ^ 3 = (m : K)) : minpoly ℚ θ = X ^ 3 - C (m : ℚ) :=
  let hint := isIntegral_rat_of_cube hθ
  eq_of_monic_of_associated (minpoly.monic hint) (monic_X_pow_sub_C _ (by decide))
    ((minpoly.irreducible hint).associated_of_dvd (irreducible_X_cube_sub_C hm hm1 hm_neg)
      (minpoly.dvd ℚ θ (by rw [map_sub, map_pow, aeval_X, aeval_C, hθ]; simp)))

/-- Degree over `ℚ` of `K = ℚ(θ)` (`θ ^ 3 = m`, `m` cube-free, `m ≠ ±1`) is `3`. -/
theorem finrank_eq_three {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    Module.finrank ℚ K = 3 := by
  rw [(PowerBasis.ofAdjoinEqTop (isIntegral_rat_of_cube hθ) hgen).finrank,
    PowerBasis.ofAdjoinEqTop_dim, minpoly_eq_X_cube_sub_C hm hm1 hm_neg hθ, natDegree_X_pow_sub_C]

/-- The canonical `ℚ`-power basis `(1, θ, θ ^ 2)` of a pure cubic field `K = ℚ(θ)`. -/
@[expose] noncomputable def powerTupleBasis {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1)
    (hm_neg : m ≠ -1) {θ : K} (hθ : θ ^ 3 = (m : K))
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) : Module.Basis (Fin 3) ℚ K :=
  (PowerBasis.ofAdjoinEqTop (IsIntegral.of_pow (by decide : 0 < 3)
    (hθ.symm ▸ isIntegral_intCast m)) hgen).basis.reindex (finCongr (by
      rw [PowerBasis.ofAdjoinEqTop_dim, minpoly_eq_X_cube_sub_C hm hm1 hm_neg hθ,
        natDegree_X_pow_sub_C]))

/-- Definitional unfolding of `powerTupleBasis`. -/
theorem powerTupleBasis_def {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    powerTupleBasis hm hm1 hm_neg hθ hgen =
      (PowerBasis.ofAdjoinEqTop (IsIntegral.of_pow (by decide : 0 < 3)
        (hθ.symm ▸ isIntegral_intCast m)) hgen).basis.reindex (finCongr (by
          rw [PowerBasis.ofAdjoinEqTop_dim, minpoly_eq_X_cube_sub_C hm hm1 hm_neg hθ,
            natDegree_X_pow_sub_C])) := by rfl

/-- Evaluation of `powerTupleBasis` at `i : Fin 3`: `powerTupleBasis ... i = θ ^ (i : ℕ)`. -/
@[simp] theorem powerTupleBasis_apply {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) (i : Fin 3) :
    powerTupleBasis hm hm1 hm_neg hθ hgen i = θ ^ (i : ℕ) := by
  rw [powerTupleBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis,
    PowerBasis.ofAdjoinEqTop_gen]; rfl
end PowerBasisAndTraces

section TraceAndNorm
variable {K : Type*} [Field K] [NumberField K] {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1)
  (hm_neg : m ≠ -1) {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤)
include hm hm1 hm_neg hθ hgen
private lemma leftMulMatrix_powerTuple_linear (a b c : ℚ) :
    Algebra.leftMulMatrix (powerTupleBasis hm hm1 hm_neg hθ hgen)
      (algebraMap ℚ K a + algebraMap ℚ K b * θ + algebraMap ℚ K c * θ ^ 2) =
      Matrix.of fun i j : Fin 3 ↦
        ![![a, (m : ℚ) * c, (m : ℚ) * b], ![b, a, (m : ℚ) * c], ![c, b, a]] i j := by
  set B := powerTupleBasis hm hm1 hm_neg hθ hgen
  set x : K := algebraMap ℚ K a + algebraMap ℚ K b * θ + algebraMap ℚ K c * θ ^ 2
  have hmul : ∀ j : Fin 3, x * B j = match j with
    | 0 => a • B 0 + b • B 1 + c • B 2 | 1 => ((m : ℚ) * c) • B 0 + a • B 1 + b • B 2
    | 2 => ((m : ℚ) * b) • B 0 + ((m : ℚ) * c) • B 1 + a • B 2 := fun j ↦ by
    fin_cases j <;> simp only [B, powerTupleBasis_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, x, Algebra.smul_def, map_mul, map_intCast, mul_one]
    · linear_combination (algebraMap ℚ K c) * hθ
    · linear_combination (algebraMap ℚ K b + algebraMap ℚ K c * θ) * hθ
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, hmul j]
  fin_cases j <;> (simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self]; fin_cases i <;> simp)

/-- Trace of `a + b * θ + c * θ ^ 2` in a pure cubic field: `3 * a`. -/
theorem trace_linear (a b c : ℚ) : Algebra.trace ℚ K (algebraMap ℚ K a + algebraMap ℚ K b * θ +
    algebraMap ℚ K c * θ ^ 2) = 3 * a := by
  rw [Algebra.trace_eq_matrix_trace (powerTupleBasis hm hm1 hm_neg hθ hgen),
    leftMulMatrix_powerTuple_linear, Matrix.trace_fin_three]; simp; ring

/-- Norm of `a + b * θ + c * θ ^ 2` in a pure cubic field. -/
theorem norm_linear (a b c : ℚ) : Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * θ +
    algebraMap ℚ K c * θ ^ 2) =
      a ^ 3 + (m : ℚ) * b ^ 3 + (m : ℚ) ^ 2 * c ^ 3 - 3 * (m : ℚ) * a * b * c := by
  rw [Algebra.norm_eq_matrix_det (powerTupleBasis hm hm1 hm_neg hθ hgen),
    leftMulMatrix_powerTuple_linear, Matrix.det_fin_three]; simp; ring

/-- `Algebra.trace ℚ K (1 : K) = 3`. -/
theorem trace_one : Algebra.trace ℚ K (1 : K) = 3 := by
  simpa using trace_linear hm hm1 hm_neg hθ hgen 1 0 0

/-- `Algebra.trace ℚ K θ = 0`. -/
theorem trace_gen : Algebra.trace ℚ K θ = 0 := by
  simpa using trace_linear hm hm1 hm_neg hθ hgen 0 1 0

/-- `Algebra.trace ℚ K (θ ^ 2) = 0`. -/
theorem trace_gen_sq : Algebra.trace ℚ K (θ ^ 2) = 0 := by
  simpa using trace_linear hm hm1 hm_neg hθ hgen 0 0 1

/-- `Algebra.trace ℚ K (θ ^ 3) = 3 * m`. -/
theorem trace_gen_cube : Algebra.trace ℚ K (θ ^ 3) = 3 * (m : ℚ) := by
  simpa [hθ] using trace_linear hm hm1 hm_neg hθ hgen (m : ℚ) 0 0

/-- `Algebra.trace ℚ K (θ ^ 4) = 0`. -/
theorem trace_gen_pow_four : Algebra.trace ℚ K (θ ^ 4) = 0 := by
  simpa [show θ ^ 4 = algebraMap ℚ K (m : ℚ) * θ by rw [show θ ^ 4 = θ ^ 3 * θ by ring, hθ]; simp]
    using trace_linear hm hm1 hm_neg hθ hgen 0 (m : ℚ) 0

/-- Discriminant of `![1, θ, θ ^ 2]` in `K`: `-27 * (m : ℚ) ^ 2`. -/
theorem discr_powerTuple : Algebra.discr ℚ ![1, θ, θ ^ 2] = -27 * (m : ℚ) ^ 2 := by
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one,
    show θ * θ = θ ^ 2 by ring, show θ * θ ^ 2 = θ ^ 3 by ring,
    show θ ^ 2 * θ = θ ^ 3 by ring, show θ ^ 2 * θ ^ 2 = θ ^ 4 by ring,
    trace_one hm hm1 hm_neg hθ hgen, trace_gen hm hm1 hm_neg hθ hgen,
    trace_gen_sq hm hm1 hm_neg hθ hgen, trace_gen_cube hm hm1 hm_neg hθ hgen,
    trace_gen_pow_four hm hm1 hm_neg hθ hgen]; ring
end TraceAndNorm

/-! ### 3. Integral bases and discriminants (Type I and Type II) -/
section IntegralBases
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K] in
private lemma coe_lin3 (x y z : 𝓞 K) (a b c : ℤ) :
    algebraMap (𝓞 K) K (a • x + b • y + c • z) = (a : K) * algebraMap (𝓞 K) K x +
      (b : K) * algebraMap (𝓞 K) K y + (c : K) * algebraMap (𝓞 K) K z := by
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]

private lemma trace_mem_int (z : 𝓞 K) : ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K (z : K) :=
  let ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (NumberField.RingOfIntegers.isIntegral_coe z))
  ⟨t, by simpa using ht⟩

private lemma norm_mem_int (z : 𝓞 K) : ∃ n : ℤ, (n : ℚ) = Algebra.norm ℚ (z : K) :=
  let ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm ℚ (NumberField.RingOfIntegers.isIntegral_coe z))
  ⟨n, by simpa using hn⟩

omit [NumberField K] in
private lemma exists_not_mem_and_smul_mem_of_prime_dvd_cardQuot {L : Submodule ℤ (𝓞 K)}
    (hpos : L.cardQuot ≠ 0) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ L.cardQuot) :
    ∃ z : 𝓞 K, z ∉ L ∧ (p : ℤ) • z ∈ L := by
  have : Finite (𝓞 K ⧸ L) := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hpos)).2
  have : Fact p.Prime := ⟨hp⟩; rw [Submodule.cardQuot_apply] at hdvd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L q; refine ⟨z, fun hzL ↦ hp.ne_one ?_, ?_⟩
  · rw [(Submodule.Quotient.mk_eq_zero L).mpr hzL, addOrderOf_zero] at hq; exact hq.symm
  · rw [← Submodule.Quotient.mk_eq_zero L, Submodule.Quotient.mk_smul, natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hq ▸ dvd_refl p)

private lemma prime_dvd_of_mul_cube {p : ℕ} (hp : p.Prime) {u v x : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hv : ¬ (p : ℤ) ∣ v) (h : (p : ℤ) ∣ u * v * x ^ 3) : (p : ℤ) ∣ x :=
  have hpz := Nat.prime_iff_prime_int.mp hp
  (hpz.dvd_or_dvd h).elim (fun huv ↦ ((hpz.dvd_or_dvd huv).elim hu hv).elim) hpz.dvd_of_dvd_pow

private lemma three_dvd_sq_sub_one {k : ℤ} (hnk : ¬ (3 : ℤ) ∣ k) : (3 : ℤ) ∣ k ^ 2 - 1 := by
  obtain ⟨q, rfl | rfl⟩ : ∃ q : ℤ, k = 3 * q + 1 ∨ k = 3 * q + 2 := ⟨k / 3, by omega⟩
  exacts [⟨q * (3 * q + 2), by ring⟩, ⟨(q + 1) * (3 * q + 1), by ring⟩]

private lemma discr_of_upper_tri {c₀ c₁ c₂ : ℚ} (v₀ v₁ v₂ : K) :
    Algebra.discr ℚ ![v₀, v₁, c₀ • v₀ + c₁ • v₁ + c₂ • v₂] =
      c₂ ^ 2 * Algebra.discr ℚ ![v₀, v₁, v₂] := by
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j : Fin 3 ↦
    ![![1, 0, c₀], ![0, 1, c₁], ![0, 0, c₂]] i j
  have hv : ![v₀, v₁, c₀ • v₀ + c₁ • v₁ + c₂ • v₂] =
      Matrix.vecMul ![v₀, v₁, v₂] (M.map (algebraMap ℚ K)) := by
    ext j; fin_cases j <;> simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Algebra.smul_def, mul_comm]
  rw [hv, Algebra.discr_of_matrix_vecMul, show M.det = c₂ by rw [Matrix.det_fin_three]; simp [M]]

private lemma pureCubic_comb_li_and_index {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1)
    (hm_neg : m ≠ -1) {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤)
    {c₀ c₁ c₂ : ℚ} (hc₂ : c₂ ≠ 0) (hω_int : IsIntegral ℤ (algebraMap ℚ K c₀ +
      algebraMap ℚ K c₁ * θ + algebraMap ℚ K c₂ * θ ^ 2)) (hθ_int : IsIntegral ℤ θ) {d : ℤ}
    (hd0 : d ≠ 0) (hd_eq : c₂ ^ 2 * (-27 * (m : ℚ) ^ 2) = (d : ℚ)) :
    let ω : K := algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ + algebraMap ℚ K c₂ * θ ^ 2
    let α : Fin 3 → 𝓞 K := ![1, ⟨θ, hθ_int⟩, ⟨ω, hω_int⟩]
    LinearIndependent ℤ α ∧ (Submodule.span ℤ (Set.range α) ≠ ⊤ →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ (-d) ∧ ∃ z : 𝓞 K, ∃ a b c : ℤ,
        ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c) ∧
        (p : K) * (z : K) = (a : K) + (b : K) * θ + (c : K) * ω) := by
  intro ω α
  have hliQ : LinearIndependent ℚ fun i ↦ (α i : K) := by
    set B := powerTupleBasis hm hm1 hm_neg hθ hgen
    rw [show (fun i ↦ (α i : K)) = ![1, θ, ω] by ext i; fin_cases i <;> rfl,
      Fintype.linearIndependent_iff]; intro f hf
    have hsum : ∑ i : Fin 3, f i • ![1, θ, ω] i =
        (f 0 + f 2 * c₀) • B 0 + (f 1 + f 2 * c₁) • B 1 + (f 2 * c₂) • B 2 := by
      rw [Fin.sum_univ_three]; simp [B, ω, Algebra.smul_def]; ring
    have hfz := (Fintype.linearIndependent_iff.mp B.linearIndependent)
      ![f 0 + f 2 * c₀, f 1 + f 2 * c₁, f 2 * c₂] (by simpa [Fin.sum_univ_three, ← hsum] using hf)
    have hf2 : f 2 = 0 := (mul_eq_zero.mp (by simpa using hfz 2)).resolve_right hc₂
    intro i; fin_cases i
    · simpa [hf2] using hfz 0
    · simpa [hf2] using hfz 1
    · exact hf2
  have hli : LinearIndependent ℤ α := LinearIndependent.of_comp
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap (hliQ.restrict_scalars' ℤ)
  refine ⟨hli, fun hne_top ↦ ?_⟩; set L := Submodule.span ℤ (Set.range α)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℤ (𝓞 K) := by
    rw [Fintype.card_fin, NumberField.RingOfIntegers.rank K, finrank_eq_three hm hm1 hm_neg hθ hgen]
  have hdiscr_α : Algebra.discr ℚ (fun i ↦ (α i : K)) = (d : ℚ) := by
    have hcoe : (fun i ↦ (α i : K)) = ![1, θ, c₀ • (1 : K) + c₁ • θ + c₂ • θ ^ 2] := by
      ext i; fin_cases i <;> [simp [α]; rfl; simp [α, ω, Algebra.smul_def]]
    rw [hcoe, discr_of_upper_tri (1 : K) θ (θ ^ 2), discr_powerTuple hm hm1 hm_neg hθ hgen, hd_eq]
  have hquot_int : (L.cardQuot : ℤ) ^ 2 * NumberField.discr K = d := by
    have hq := Submodule.discr_eq_cardQuot_sq_mul_discr L (Module.Basis.span hli) hcard
    rw [show (fun i ↦ algebraMap (𝓞 K) K ((Module.Basis.span hli i : 𝓞 K))) =
        fun i ↦ (α i : K) by ext i; simp [Module.Basis.span_apply], hdiscr_α] at hq
    exact_mod_cast hq.symm
  have hpos : L.cardQuot ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero, zero_pow (by decide), zero_mul] at hquot_int; exact hd0 hquot_int.symm
  have hne1 : L.cardQuot ≠ 1 := fun h1 ↦ hne_top ((Submodule.cardQuot_eq_one_iff).mp h1)
  let p := L.cardQuot.minFac; have hp := Nat.minFac_prime (by omega)
  have hdvd := Nat.minFac_dvd L.cardQuot
  have hp2_dvd : (p : ℤ) ^ 2 ∣ (-d) := dvd_neg.mpr (hquot_int ▸
    (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hdvd) 2).trans ⟨NumberField.discr K, rfl⟩)
  obtain ⟨z, hzL, hpzL⟩ := exists_not_mem_and_smul_mem_of_prime_dvd_cardQuot hpos hp hdvd
  let bL := Module.Basis.span hli; let wL : L := ⟨(p : ℤ) • z, hpzL⟩
  have hcoe := congrArg Subtype.val (bL.sum_repr wL).symm
  have hbL : ∀ i : Fin 3, ((bL i : L) : 𝓞 K) = α i :=
    fun i ↦ congrArg Subtype.val (Module.Basis.span_apply hli i)
  rw [Fin.sum_univ_three] at hcoe; simp only [Submodule.coe_add, SetLike.val_smul, hbL] at hcoe
  change (p : ℤ) • z = bL.repr wL 0 • α 0 + bL.repr wL 1 • α 1 + bL.repr wL 2 • α 2 at hcoe
  refine ⟨p, hp, hp2_dvd, z, bL.repr wL 0, bL.repr wL 1, bL.repr wL 2, ?_, ?_⟩
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩; rw [ha', hb', hc'] at hcoe
    have hzeq := smul_right_injective (𝓞 K) (Int.natCast_ne_zero.mpr hp.ne_zero)
      (show (p : ℤ) • z = (p : ℤ) • (a' • α 0 + b' • α 1 + c' • α 2) by rw [hcoe]; module)
    apply hzL; rw [hzeq]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have hK := congrArg (algebraMap (𝓞 K) K) hcoe
    rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, coe_lin3] at hK
    simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hK
    rw [show (α 0 : K) = 1 from rfl, show (α 1 : K) = θ from rfl,
      show (α 2 : K) = ω from rfl, mul_one] at hK; exact hK

private lemma discr_of_comb_basis {m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤)
    (b : Module.Basis (Fin 3) ℤ (𝓞 K)) {c₀ c₁ c₂ : ℚ} (hb0 : (b 0 : K) = 1)
    (hb1 : (b 1 : K) = θ) (hb2 : (b 2 : K) = c₀ • (1 : K) + c₁ • θ + c₂ • θ ^ 2)
    {d : ℤ} (hd : c₂ ^ 2 * (-27 * (m : ℚ) ^ 2) = (d : ℚ)) : NumberField.discr K = d := by
  have hdiscr := NumberField.discr_eq_of_integralBasis b
  have hcoe : (fun i : Fin 3 ↦ algebraMap (𝓞 K) K (b i)) =
      ![1, θ, c₀ • (1 : K) + c₁ • θ + c₂ • θ ^ 2] := by
    ext i; fin_cases i; exacts [by simpa using hb0, by simpa using hb1, by simpa using hb2]
  rw [hcoe, discr_of_upper_tri (1 : K) θ (θ ^ 2), discr_powerTuple hm hm1 hm_neg hθ hgen, hd]
    at hdiscr; exact_mod_cast hdiscr.symm

private lemma prime_dvd_factor_of_sq_dvd_prod {p : ℕ} (hp : p.Prime) {c h k : ℤ}
    (hc : (p : ℤ) ∣ c → p = 3) (hdvd : (p : ℤ) ^ 2 ∣ c * h ^ 2 * k ^ 2) :
    p = 3 ∨ (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hdvd) with hch | hk2
  · exact (hpz.dvd_or_dvd hch).elim (fun hpc ↦ Or.inl (hc hpc))
      (fun hh2 ↦ Or.inr (Or.inl (hpz.dvd_of_dvd_pow hh2)))
  · exact Or.inr (Or.inr (hpz.dvd_of_dvd_pow hk2))

private lemma dvd_bc_of_dvd_left {u v a b c : ℤ} {p : ℕ} (hp : p.Prime) (hu : Squarefree u)
    (hcop : IsCoprime u v) (hpu : (p : ℤ) ∣ u) (hp_a : (p : ℤ) ∣ a) (hdvd_sum : (p : ℤ) ^ 3 ∣
      a ^ 3 + u * v ^ 2 * b ^ 3 + u ^ 2 * v * c ^ 3 - 3 * u * v * a * b * c) :
    (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hpz0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  obtain ⟨a', rfl⟩ := hp_a; obtain ⟨u', rfl⟩ := hpu
  have hnu' : ¬ (p : ℤ) ∣ u' := fun ⟨q, hq⟩ ↦
    Int.squarefree_iff_prime_sq_not_dvd.mp hu p hp ⟨q, by rw [hq]; ring⟩
  have hnv : ¬ (p : ℤ) ∣ v := fun hdv ↦ by
    have := hp.two_le; rcases Int.isUnit_iff.mp (hcop.isUnit_of_dvd' ⟨u', rfl⟩ hdv) <;> omega
  have hp2_b : (p : ℤ) ^ 2 ∣ (p : ℤ) * (u' * v ^ 2 * b ^ 3) := by
    rw [show (p : ℤ) * (u' * v ^ 2 * b ^ 3) = (((p : ℤ) * a') ^ 3 + (p : ℤ) * u' * v ^ 2 * b ^ 3 +
        ((p : ℤ) * u') ^ 2 * v * c ^ 3 - 3 * ((p : ℤ) * u') * v * ((p : ℤ) * a') * b * c) -
        (p : ℤ) ^ 2 * ((p : ℤ) * a' ^ 3 + u' ^ 2 * v * c ^ 3 - 3 * u' * v * a' * b * c) by ring]
    exact dvd_sub ((pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans hdvd_sum) ⟨_, rfl⟩
  obtain ⟨b', rfl⟩ := prime_dvd_of_mul_cube hp hnu' (fun h ↦ hnv (hpz.dvd_of_dvd_pow h))
    ((Int.mul_dvd_mul_iff_left hpz0).mp <| (show (p : ℤ) * p = (p : ℤ) ^ 2 by ring) ▸ hp2_b)
  have hp3_c : (p : ℤ) ^ 3 ∣ (p : ℤ) ^ 2 * (u' ^ 2 * v * c ^ 3) := by
    rw [show (p : ℤ) ^ 2 * (u' ^ 2 * v * c ^ 3) = (((p : ℤ) * a') ^ 3 +
        (p : ℤ) * u' * v ^ 2 * ((p : ℤ) * b') ^ 3 + ((p : ℤ) * u') ^ 2 * v * c ^ 3 -
        3 * ((p : ℤ) * u') * v * ((p : ℤ) * a') * ((p : ℤ) * b') * c) -
        (p : ℤ) ^ 3 * (a' ^ 3 + (p : ℤ) * u' * v ^ 2 * b' ^ 3 - 3 * u' * v * a' * b' * c) by ring]
    exact dvd_sub hdvd_sum ⟨_, rfl⟩
  exact ⟨⟨b', rfl⟩, prime_dvd_of_mul_cube hp (fun h ↦ hnu' (hpz.dvd_of_dvd_pow h)) hnv
    ((Int.mul_dvd_mul_iff_left (pow_ne_zero 2 hpz0)).mp <|
      (show (p : ℤ) ^ 2 * p = (p : ℤ) ^ 3 by ring) ▸ hp3_c)⟩

private lemma dvd_b_c_of_dvd_a_of_dvd_norm {h k a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hh : Squarefree h) (hk : Squarefree k) (hcop : IsCoprime h k)
    (hpk : (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k) (hp_a : (p : ℤ) ∣ a) (hdvd_sum : (p : ℤ) ^ 3 ∣
      a ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3 - 3 * h * k * a * b * c) :
    (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c :=
  hpk.elim (fun hph ↦ dvd_bc_of_dvd_left hp hh hcop hph hp_a hdvd_sum)
    (fun hpk' ↦ (dvd_bc_of_dvd_left (b := c) (c := b) hp hk hcop.symm hpk' hp_a
      (by convert hdvd_sum using 1; ring)).symm)

private lemma omega1_rat_repr {k : ℤ} (hk0 : (k : K) ≠ 0) {p : ℕ} (hp0 : (p : K) ≠ 0)
    {θ : K} (z : 𝓞 K) (a b c : ℤ)
    (hz : (p : K) * (z : K) = (a : K) + (b : K) * θ + (c : K) * (θ ^ 2 / (k : K))) :
    (z : K) = algebraMap ℚ K ((a : ℚ) / p) + algebraMap ℚ K ((b : ℚ) / p) * θ +
      algebraMap ℚ K ((c : ℚ) / ((p : ℚ) * k)) * θ ^ 2 := by
  apply mul_left_cancel₀ hp0; rw [hz]; simp only [map_div₀, map_mul, map_natCast, map_intCast]
  field_simp [hk0, hp0]

private lemma omega1_norm_dvd {m h k : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    (hk : Squarefree k) (hm_eq : m = h * k ^ 2) {θ : K} (hθ : θ ^ 3 = (m : K))
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) {p : ℕ} (hp : p.Prime) (z : 𝓞 K) (a b c : ℤ)
    (hz : (p : K) * (z : K) = (a : K) + (b : K) * θ + (c : K) * (θ ^ 2 / (k : K))) :
    (p : ℤ) ^ 3 ∣ a ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3 - 3 * h * k * a * b * c := by
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero; obtain ⟨n, hn⟩ := norm_mem_int z
  have hnm : Algebra.norm ℚ (z : K) = ((a : ℚ) ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3 -
      3 * h * k * a * b * c) / (p : ℚ) ^ 3 := by
    rw [omega1_rat_repr hk0 (Nat.cast_ne_zero.mpr hp.ne_zero) z a b c hz,
      norm_linear hm hm1 hm_neg hθ hgen,
      show (m : ℚ) = (h : ℚ) * (k : ℚ) ^ 2 by exact_mod_cast hm_eq]
    field_simp [hp0, hkq]
  exact ⟨n, (Int.cast_injective (α := ℚ) (by push_cast; rw [hn, hnm]; field_simp [hp0])).symm⟩

private lemma omega1_tr2_dvd {m h k : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    (hk : Squarefree k) (hm_eq : m = h * k ^ 2) {θ : K} (hθ : θ ^ 3 = (m : K))
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) (z : 𝓞 K) (a b c : ℤ)
    (hz : (3 : K) * (z : K) = (a : K) + (b : K) * θ + (c : K) * (θ ^ 2 / (k : K))) :
    (3 : ℤ) ∣ a ^ 2 - b * c * h * k := by
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hmul : 3 * (k : K) * (z : K) =
      (a : K) * (k : K) + (b : K) * (k : K) * θ + (c : K) * θ ^ 2 := by
    rw [show 3 * (k : K) * (z : K) = (k : K) * ((3 : K) * (z : K)) by ring, hz]; field_simp [hk0]
  have hθ3 : θ ^ 3 = (h : K) * (k : K) ^ 2 := hθ.trans (by exact_mod_cast hm_eq)
  have hθ4 : θ ^ 4 = (h : K) * (k : K) ^ 2 * θ := by rw [show θ ^ 4 = θ ^ 3 * θ by ring, hθ3]
  have hz2_rat : (z : K) ^ 2 = algebraMap ℚ K (((a : ℚ) ^ 2 + 2 * b * c * h * k) / 9) +
      algebraMap ℚ K ((2 * a * b + c ^ 2 * h) / (9 : ℚ)) * θ +
      algebraMap ℚ K ((b ^ 2 * k + 2 * a * c) / (9 * k)) * θ ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (9 : K) ≠ 0) (pow_ne_zero 2 hk0))
    rw [show 9 * (k : K) ^ 2 * (z : K) ^ 2 = (3 * (k : K) * (z : K)) ^ 2 by ring, hmul]
    simp only [map_div₀, map_add, map_mul, map_pow, map_intCast, map_ofNat]; field_simp [hk0]
    linear_combination (c : K) ^ 2 * hθ4 + 2 * (b : K) * (c : K) * (k : K) * hθ3
  obtain ⟨t2, ht2⟩ := trace_mem_int (z ^ 2)
  have htr2 : Algebra.trace ℚ K ((z : K) ^ 2) = 3 * (((a : ℚ) ^ 2 + 2 * b * c * h * k) / 9) := by
    rw [hz2_rat, trace_linear hm hm1 hm_neg hθ hgen]
  have h3_tr2 : (3 : ℤ) ∣ a ^ 2 + 2 * b * c * h * k := ⟨t2, by
    have ht2' : (t2 : ℚ) = Algebra.trace ℚ K ((z : K) ^ 2) := by simpa using ht2
    exact_mod_cast (by rw [ht2', htr2]; ring : 3 * (t2 : ℚ) = (a : ℚ) ^ 2 + 2 * b * c * h * k).symm⟩
  rw [show a ^ 2 - b * c * h * k = (a ^ 2 + 2 * b * c * h * k) - 3 * (b * c * h * k) by ring]
  exact dvd_sub h3_tr2 ⟨b * c * h * k, rfl⟩

private lemma case_p_ne_three_omega₁ {m h k : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1)
    (hm_neg : m ≠ -1) (hh : Squarefree h) (hk : Squarefree k) (hcop : IsCoprime h k)
    (hm_eq : m = h * k ^ 2) {θ : K} (hθ : θ ^ 3 = (m : K))
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hpk : (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k) (z : 𝓞 K) (a b c : ℤ)
    (hz : (p : K) * (z : K) = (a : K) + (b : K) * θ + (c : K) * (θ ^ 2 / (k : K))) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c := by
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero; obtain ⟨t, ht⟩ := trace_mem_int z
  have ha_eq : (p : ℤ) * t = 3 * a := by
    have htr : Algebra.trace ℚ K (z : K) = 3 * ((a : ℚ) / p) := by
      rw [omega1_rat_repr hk0 (Nat.cast_ne_zero.mpr hp.ne_zero) z a b c hz,
        trace_linear hm hm1 hm_neg hθ hgen]
    exact_mod_cast (show (p : ℚ) * (t : ℚ) = 3 * (a : ℚ) by rw [ht, htr]; field_simp [hp0])
  have hp_a : (p : ℤ) ∣ a := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hdvd ↦
    hp3 (((Nat.dvd_prime Nat.prime_three).mp (Int.natCast_dvd_natCast.mp hdvd)).resolve_left
      hp.ne_one)).dvd_of_dvd_mul_left ⟨t, ha_eq.symm⟩
  obtain ⟨hp_b, hp_c⟩ := dvd_b_c_of_dvd_a_of_dvd_norm hp hh hk hcop hpk hp_a
    (omega1_norm_dvd hm hm1 hm_neg hk hm_eq hθ hgen hp z a b c hz)
  exact ⟨hp_a, hp_b, hp_c⟩

section TypeOne
/-- Cube of the Type I element `θ ^ 2 / k`: `(θ ^ 2 / k) ^ 3 = h ^ 2 * k`. -/
theorem typeOneElement_cube {m h k : ℤ} (hk : Squarefree k) (hm_eq : m = h * k ^ 2)
    {θ : K} (hθ : θ ^ 3 = (m : K)) : (θ ^ 2 / (k : K)) ^ 3 = ((h ^ 2 * k : ℤ) : K) := by
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hmK : (m : K) = (h : K) * (k : K) ^ 2 := by exact_mod_cast hm_eq
  calc (θ ^ 2 / (k : K)) ^ 3 = (θ ^ 3) ^ 2 / (k : K) ^ 3 := by ring
    _ = ((h : K) * (k : K) ^ 2) ^ 2 / (k : K) ^ 3 := by rw [hθ, hmK]
    _ = ((h ^ 2 * k : ℤ) : K) := by push_cast; field_simp [hk0]

/-- The Type I element `θ ^ 2 / k` is integral over `ℤ`. -/
theorem isIntegral_typeOneElement {m h k : ℤ} (hk : Squarefree k) (hm_eq : m = h * k ^ 2)
    {θ : K} (hθ : θ ^ 3 = (m : K)) : IsIntegral ℤ (θ ^ 2 / (k : K)) :=
  ⟨X ^ 3 - C (h ^ 2 * k), monic_X_pow_sub_C _ (by decide), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast, typeOneElement_cube hk hm_eq hθ, sub_self]⟩

omit [NumberField K] in
private lemma isIntegral_pureCubic_gen {m : ℤ} {θ : K} (hθ : θ ^ 3 = (m : K)) : IsIntegral ℤ θ :=
  ⟨X ^ 3 - C m, monic_X_pow_sub_C _ (by decide),
    by rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast, hθ, sub_self]⟩

private lemma typeOne_mod27_absurd {m h k : ℤ} (hm_eq : m = h * k ^ 2) (hm9 : m ^ 2 % 9 ≠ 1)
    (hnh : ¬ (3 : ℤ) ∣ h) (hnk : ¬ (3 : ℤ) ∣ k) {a₀ b₀ c₀ : ℤ}
    (ha2 : a₀ ^ 2 = 1) (hb2 : b₀ ^ 2 = 1) (hc2 : c₀ ^ 2 = 1)
    (htr : (3 : ℤ) ∣ a₀ ^ 2 - b₀ * c₀ * h * k) (hnm : (27 : ℤ) ∣
      a₀ ^ 3 + h * k ^ 2 * b₀ ^ 3 + h ^ 2 * k * c₀ ^ 3 - 3 * h * k * a₀ * b₀ * c₀) : False := by
  let b₁ := a₀ * b₀; let c₁ := a₀ * c₀; let x₀ := b₁ * m; let y₀ := c₁ * h ^ 2 * k
  let t := b₁ * c₁ * h * k
  have hb₁2 : b₁ ^ 2 = 1 := by dsimp only [b₁]; rw [mul_pow, ha2, hb2, one_mul]
  have hc₁2 : c₁ ^ 2 = 1 := by dsimp only [c₁]; rw [mul_pow, ha2, hc2, one_mul]
  have h27_sum : (27 : ℤ) ∣ 1 + x₀ + y₀ - 3 * t := by
    have hid : 1 + x₀ + y₀ - 3 * t = a₀ * (a₀ ^ 3 + h * k ^ 2 * b₀ ^ 3 + h ^ 2 * k * c₀ ^ 3 -
        3 * h * k * a₀ * b₀ * c₀) := by
      dsimp only [x₀, y₀, t, b₁, c₁]; rw [hm_eq]
      linear_combination -(a₀ ^ 2 + 1) * ha2 - h * k ^ 2 * a₀ * b₀ * hb2 - h ^ 2 * k * a₀ * c₀ * hc2
    exact hid ▸ hnm.trans ⟨a₀, mul_comm _ _⟩
  have h27_poly : (27 : ℤ) ∣ (t - 1) ^ 2 * (t + 2) := by
    obtain ⟨q, hq⟩ : (3 : ℤ) ∣ t - 1 := Int.dvd_neg.mp <| by
      rw [show -(t - 1) = a₀ ^ 2 - b₀ * c₀ * h * k by
        dsimp only [t, b₁, c₁]; linear_combination -(b₀ * c₀ * h * k + 1) * ha2]; exact htr
    exact (show (27 : ℤ) = 9 * 3 by decide) ▸
      mul_dvd_mul ⟨q ^ 2, by rw [hq]; ring⟩ ⟨q + 1, by linarith⟩
  have h27_prod : (27 : ℤ) ∣ (x₀ - 1) * (y₀ - 1) := by
    have hXY : x₀ * y₀ = t ^ 3 := by
      calc x₀ * y₀ = (b₁ ^ 2 * b₁) * (c₁ ^ 2 * c₁) * h ^ 3 * k ^ 3 := by
            dsimp only [x₀, y₀]; rw [hm_eq, hb₁2, hc₁2]; ring
        _ = t ^ 3 := by dsimp only [t]; ring
    rw [show (x₀ - 1) * (y₀ - 1) = (t - 1) ^ 2 * (t + 2) - (1 + x₀ + y₀ - 3 * t) by
      linear_combination hXY]; exact dvd_sub h27_poly h27_sum
  have h9_mul : (9 : ℤ) ∣ x₀ - 1 ∨ (9 : ℤ) ∣ y₀ - 1 := by
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    by_cases h3A : (3 : ℤ) ∣ x₀ - 1
    · obtain ⟨A', hA'⟩ := h3A; by_cases h3A' : (3 : ℤ) ∣ A'
      · exact Or.inl (h3A'.elim fun A'' hA ↦ ⟨A'', by rw [hA', hA]; ring⟩)
      · rw [hA', mul_assoc] at h27_prod
        exact Or.inr (((show (9 : ℤ) = 3 ^ 2 by decide) ▸
          (hp3.coprime_iff_not_dvd.mpr h3A').pow_left).dvd_of_dvd_mul_left
            ((Int.mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp
              ((show (3 : ℤ) * 9 = 27 by decide) ▸ h27_prod)))
    · exact Or.inr ((by decide : (9 : ℤ) ∣ 27).trans (((show (27 : ℤ) = 3 ^ 3 by decide) ▸
        (hp3.coprime_iff_not_dvd.mpr h3A).pow_left).dvd_of_dvd_mul_left h27_prod))
  have hm_mod : (9 : ℤ) ∣ m ^ 2 - 1 := by
    rcases h9_mul with h9X | h9Y
    · rw [show m ^ 2 - 1 = (x₀ - 1) * (x₀ + 1) by
        dsimp only [x₀]; linear_combination -m ^ 2 * hb₁2]; exact h9X.trans ⟨x₀ + 1, rfl⟩
    · have h9_Y2 : (9 : ℤ) ∣ (h ^ 2 * k) ^ 2 - 1 := by
        rw [show (h ^ 2 * k) ^ 2 - 1 = (y₀ - 1) * (y₀ + 1) by
          dsimp only [y₀]; linear_combination -(h ^ 2 * k) ^ 2 * hc₁2]
        exact h9Y.trans ⟨y₀ + 1, rfl⟩
      obtain ⟨r, hr⟩ := three_dvd_sq_sub_one fun hhk ↦
        ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd hhk).elim hnh hnk
      have h9_hk6 : (9 : ℤ) ∣ (h * k) ^ 6 - 1 := by
        rw [show (h * k) ^ 6 - 1 = ((h * k) ^ 2 - 1) ^ 3 +
            3 * (h * k) ^ 2 * ((h * k) ^ 2 - 1) by ring, hr]
        exact ⟨3 * r ^ 3 + (h * k) ^ 2 * r, by ring⟩
      rw [show m ^ 2 - 1 = ((h * k) ^ 6 - 1) - m ^ 2 * ((h ^ 2 * k) ^ 2 - 1) by rw [hm_eq]; ring]
      exact dvd_sub h9_hk6 (h9_Y2.trans ⟨m ^ 2, mul_comm _ _⟩)
  obtain ⟨q, hq⟩ := hm_mod; apply hm9
  rw [show m ^ 2 = 1 + 9 * q by linarith, Int.add_mul_emod_self_left]; decide

private lemma typeOne_case_p_eq_three {m h k : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1)
    (hm_neg : m ≠ -1) (hh : Squarefree h) (hk : Squarefree k) (hcop : IsCoprime h k)
    (hm_eq : m = h * k ^ 2) (hm9 : m ^ 2 % 9 ≠ 1) {θ : K} (hθ : θ ^ 3 = (m : K))
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) (z : 𝓞 K) (a b c : ℤ)
    (hz : (3 : K) * (z : K) = (a : K) + (b : K) * θ + (c : K) * (θ ^ 2 / (k : K))) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c := by
  have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have htr2 := omega1_tr2_dvd hm hm1 hm_neg hk hm_eq hθ hgen z a b c hz
  have hnm := omega1_norm_dvd hm hm1 hm_neg hk hm_eq hθ hgen Nat.prime_three z a b c hz
  by_cases hhk3 : (3 : ℤ) ∣ h ∨ (3 : ℤ) ∣ k
  · have h3a : (3 : ℤ) ∣ a := hp3.dvd_of_dvd_pow <| by
      rw [show a ^ 2 = (a ^ 2 - b * c * h * k) + b * c * h * k by ring]
      exact hhk3.elim (fun h3h ↦ dvd_add htr2 (h3h.trans ⟨b * c * k, by ring⟩))
        (fun h3k ↦ dvd_add htr2 (h3k.trans ⟨b * c * h, by ring⟩))
    obtain ⟨h3b, h3c⟩ := dvd_b_c_of_dvd_a_of_dvd_norm Nat.prime_three hh hk hcop hhk3 h3a hnm
    exact ⟨h3a, h3b, h3c⟩
  · push Not at hhk3; rcases hhk3 with ⟨hnh, hnk⟩
    have h3_sum : (3 : ℤ) ∣ a ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3 := by
      rw [show a ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3 = (a ^ 3 + h * k ^ 2 * b ^ 3 +
          h ^ 2 * k * c ^ 3 - 3 * h * k * a * b * c) + 3 * (h * k * a * b * c) by ring]
      exact dvd_add ((by decide : (3 : ℤ) ∣ 27).trans hnm) ⟨_, rfl⟩
    by_cases h3a : (3 : ℤ) ∣ a
    · have h3_bc : (3 : ℤ) ∣ b * c := ((hp3.dvd_or_dvd (by
          rw [show b * c * h * k = a ^ 2 - (a ^ 2 - b * c * h * k) by ring]
          exact dvd_sub (h3a.trans ⟨a, by ring⟩) htr2)).elim
        (fun hbc ↦ (hp3.dvd_or_dvd hbc).elim id (fun hh' ↦ absurd hh' hnh))
        (fun hk' ↦ absurd hk' hnk))
      rcases hp3.dvd_or_dvd h3_bc with h3b | h3c
      · exact ⟨h3a, h3b, prime_dvd_of_mul_cube Nat.prime_three
          (fun h2 ↦ hnh (hp3.dvd_of_dvd_pow h2)) hnk (by
            rw [show h ^ 2 * k * c ^ 3 = (a ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3) -
                a ^ 3 - h * k ^ 2 * b ^ 3 by ring]
            exact dvd_sub (dvd_sub h3_sum (h3a.trans ⟨a ^ 2, by ring⟩))
              (h3b.trans ⟨h * k ^ 2 * b ^ 2, by ring⟩))⟩
      · exact ⟨h3a, prime_dvd_of_mul_cube Nat.prime_three hnh
          (fun k2 ↦ hnk (hp3.dvd_of_dvd_pow k2)) (by
            rw [show h * k ^ 2 * b ^ 3 = (a ^ 3 + h * k ^ 2 * b ^ 3 + h ^ 2 * k * c ^ 3) -
                a ^ 3 - h ^ 2 * k * c ^ 3 by ring]
            exact dvd_sub (dvd_sub h3_sum (h3a.trans ⟨a ^ 2, by ring⟩))
              (h3c.trans ⟨h ^ 2 * k * c ^ 2, by ring⟩)), h3c⟩
    · exfalso
      let r3 : ℤ → ℤ := fun x ↦ if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1
      let q3 : ℤ → ℤ := fun x ↦ (x - r3 x) / 3
      have hqr : ∀ x : ℤ, x = 3 * q3 x + r3 x := fun x ↦ by dsimp only [q3, r3]; omega
      let θo : 𝓞 K := ⟨θ, isIntegral_pureCubic_gen hθ⟩
      let ωo : 𝓞 K := ⟨θ ^ 2 / (k : K), isIntegral_typeOneElement hk hm_eq hθ⟩
      let z₀ : 𝓞 K := z - (q3 a • (1 : 𝓞 K) + q3 b • θo + q3 c • ωo)
      have hz₀ : (3 : K) * (z₀ : K) =
          (r3 a : K) + (r3 b : K) * θ + (r3 c : K) * (θ ^ 2 / (k : K)) := by
        have h1 : (z₀ : K) = (z : K) - ((q3 a : K) + (q3 b : K) * θ +
            (q3 c : K) * (θ ^ 2 / (k : K))) := by
          dsimp only [z₀]; rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, coe_lin3,
            (algebraMap (𝓞 K) K).map_one, mul_one]
          simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap]; rfl
        have hqK : ∀ x : ℤ, (x : K) = 3 * (q3 x : K) + (r3 x : K) := fun x ↦ by exact_mod_cast hqr x
        rw [h1, mul_sub, hz, hqK a, hqK b, hqK c]; ring
      have htr₀ := omega1_tr2_dvd hm hm1 hm_neg hk hm_eq hθ hgen z₀ (r3 a) (r3 b) (r3 c) hz₀
      have hnm₀ := omega1_norm_dvd hm hm1 hm_neg hk hm_eq hθ hgen Nat.prime_three
        z₀ (r3 a) (r3 b) (r3 c) hz₀
      have r3_sq : ∀ x : ℤ, ¬ (3 : ℤ) ∣ r3 x → r3 x ^ 2 = 1 := fun x _ ↦ by
        have : r3 x = 1 ∨ r3 x = -1 := by dsimp only [r3] at *; split_ifs at * <;> omega
        rcases this with h1 | h1 <;> rw [h1] <;> decide
      have ha2 := r3_sq a fun ⟨t, ht⟩ ↦ h3a (by rw [hqr a, ht]; exact ⟨q3 a + t, by ring⟩)
      have h3_bc₀ : ¬ (3 : ℤ) ∣ r3 b * r3 c * h * k := fun hdvd ↦ by
        have : (3 : ℤ) ∣ 1 := by
          rw [show (1 : ℤ) = (r3 a ^ 2 - r3 b * r3 c * h * k) + r3 b * r3 c * h * k by
            rw [ha2]; ring]; exact dvd_add htr₀ hdvd
        omega
      exact typeOne_mod27_absurd hm_eq hm9 hnh hnk ha2
        (r3_sq b fun hb ↦ h3_bc₀ (hb.trans ⟨r3 c * h * k, by ring⟩))
        (r3_sq c fun hc ↦ h3_bc₀ (hc.trans ⟨r3 b * h * k, by ring⟩)) htr₀ hnm₀

private lemma typeOne_span_eq_top {m h k : ℤ} (hm : m.Cubefree) (hh : Squarefree h)
    (hk : Squarefree k) (hcop : IsCoprime h k) (hm_eq : m = h * k ^ 2) (hm9 : m ^ 2 % 9 ≠ 1)
    {θ : K} (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    let α : Fin 3 → 𝓞 K := ![1, ⟨θ, isIntegral_pureCubic_gen hθ⟩,
      ⟨θ ^ 2 / (k : K), isIntegral_typeOneElement hk hm_eq hθ⟩]
    LinearIndependent ℤ α ∧ Submodule.span ℤ (Set.range α) = ⊤ := by
  obtain ⟨hm1, hm_neg⟩ := ne_one_and_ne_neg_one_of_sq_mod_nine_ne hm9
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hω_eq : algebraMap ℚ K 0 + algebraMap ℚ K 0 * θ + algebraMap ℚ K (1 / (k : ℚ)) * θ ^ 2 =
      θ ^ 2 / (k : K) := by simp [div_eq_inv_mul]
  have hd_eq : (1 / (k : ℚ)) ^ 2 * (-27 * (m : ℚ) ^ 2) = ((-27 * h ^ 2 * k ^ 2 : ℤ) : ℚ) := by
    have hmq : (m : ℚ) = (h : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hm_eq
    push_cast; rw [hmq]; field_simp [hkq]
  have hd0 : (-27 * h ^ 2 * k ^ 2 : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hh.ne_zero)) (pow_ne_zero 2 hk.ne_zero)
  obtain ⟨hli, hquot⟩ := pureCubic_comb_li_and_index hm hm1 hm_neg hθ hgen (one_div_ne_zero hkq)
    (hω_eq.symm ▸ isIntegral_typeOneElement hk hm_eq hθ) (isIntegral_pureCubic_gen hθ) hd0 hd_eq
  simp only [hω_eq] at hli hquot; refine ⟨hli, ?_⟩; by_contra hne_top
  obtain ⟨p, hp, hp2_dvd, z, a, b, c, hnot, hzK⟩ := hquot hne_top
  have hfac := prime_dvd_factor_of_sq_dvd_prod hp (fun hp27 ↦ ((Nat.dvd_prime
    Nat.prime_three).mp (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 from
      Int.natCast_dvd_natCast.mp hp27))).resolve_left hp.ne_one) (by simpa [neg_mul] using hp2_dvd)
  by_cases hp3 : p = 3
  · rw [hp3] at hzK hnot
    exact hnot (typeOne_case_p_eq_three hm hm1 hm_neg hh hk hcop hm_eq hm9 hθ hgen z a b c hzK)
  · exact hnot (case_p_ne_three_omega₁ hm hm1 hm_neg hh hk hcop hm_eq hθ hgen hp hp3
      (hfac.resolve_left hp3) z a b c hzK)

section TypeOneAPI
variable {m h k : ℤ} (hm : m.Cubefree) (hh : Squarefree h) (hk : Squarefree k)
  (hcop : IsCoprime h k) (hm_eq : m = h * k ^ 2) (hm9 : m ^ 2 % 9 ≠ 1) {θ : K}
  (hθ : θ ^ 3 = (m : K)) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤)
include hm hh hk hcop hm_eq hm9 hθ hgen
/-- **Type I integral basis** ($m^2 \not\equiv 1 \pmod 9$). -/
noncomputable def typeOneBasis : Module.Basis (Fin 3) ℤ (𝓞 K) :=
  let hspan := typeOne_span_eq_top hm hh hk hcop hm_eq hm9 hθ hgen
  Module.Basis.mk hspan.1 hspan.2.ge

/-- First Type I basis element: `typeOneBasis ... 0 = 1`. -/
@[simp] theorem typeOneBasis_zero :
    typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen 0 = 1 := by simp [typeOneBasis]

/-- Second Type I basis element coerces to `θ` in `K`. -/
@[simp] theorem typeOneBasis_one_coe :
    ((typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen 1 : 𝓞 K) : K) = θ := by
  simp [typeOneBasis]; rfl

/-- Third Type I basis element coerces to `θ ^ 2 / k` in `K`. -/
@[simp] theorem typeOneBasis_two_coe :
    ((typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen 2 : 𝓞 K) : K) = θ ^ 2 / (k : K) := by
  simp [typeOneBasis]; rfl

/-- **Type I discriminant**: `NumberField.discr K = -27 * h ^ 2 * k ^ 2` when `m ^ 2 % 9 ≠ 1`. -/
theorem discr_typeOne : NumberField.discr K = -27 * h ^ 2 * k ^ 2 := by
  obtain ⟨hm1, hm_neg⟩ := ne_one_and_ne_neg_one_of_sq_mod_nine_ne hm9
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  refine discr_of_comb_basis hm hm1 hm_neg hθ hgen (typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen)
    (c₀ := 0) (c₁ := 0) (c₂ := 1 / (k : ℚ))
    (by simp) (by simp) (by simp [Algebra.smul_def, div_eq_inv_mul]) ?_
  have hmq : (m : ℚ) = (h : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hm_eq
  push_cast; rw [hmq]; field_simp [hkq]

/-- Type I multiplication table: `b 1 * b 1 = k • b 2`. -/
theorem typeOneBasis_one_mul_one :
    let b := typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen; b 1 * b 1 = k • b 2 := by
  intro b; apply Subtype.ext; have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  change algebraMap (𝓞 K) K (b 1 * b 1) = algebraMap (𝓞 K) K (k • b 2)
  rw [map_mul, map_zsmul, zsmul_eq_mul, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, typeOneBasis_one_coe, typeOneBasis_two_coe]
  field_simp [hk0]

/-- Type I multiplication table: `b 1 * b 2 = (h * k) • (1 : 𝓞 K)`. -/
theorem typeOneBasis_one_mul_two :
    let b := typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen; b 1 * b 2 = (h * k) • (1 : 𝓞 K) := by
  intro b; apply Subtype.ext; have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hmK : (m : K) = (h : K) * (k : K) ^ 2 := by exact_mod_cast hm_eq
  change algebraMap (𝓞 K) K (b 1 * b 2) = algebraMap (𝓞 K) K ((h * k) • (1 : 𝓞 K))
  rw [map_mul, map_zsmul, zsmul_eq_mul, (algebraMap (𝓞 K) K).map_one, mul_one,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, typeOneBasis_one_coe, typeOneBasis_two_coe]
  push_cast; rw [show θ * (θ ^ 2 / (k : K)) = θ ^ 3 / (k : K) by ring, hθ, hmK]; field_simp [hk0]

/-- Type I multiplication table: `b 2 * b 2 = h • b 1`. -/
theorem typeOneBasis_two_mul_two :
    let b := typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen; b 2 * b 2 = h • b 1 := by
  intro b; apply Subtype.ext; have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hmK : (m : K) = (h : K) * (k : K) ^ 2 := by exact_mod_cast hm_eq
  change algebraMap (𝓞 K) K (b 2 * b 2) = algebraMap (𝓞 K) K (h • b 1)
  rw [map_mul, map_zsmul, zsmul_eq_mul, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, typeOneBasis_one_coe, typeOneBasis_two_coe]
  rw [show (θ ^ 2 / (k : K)) * (θ ^ 2 / (k : K)) = (θ ^ 3 * θ) / (k : K) ^ 2 by ring, hθ, hmK]
  field_simp [hk0]

/-- **Type I index form**: `indexForm typeOneBasis ![x₀, x₁, x₂] = k * x₁ ^ 3 - h * x₂ ^ 3`. -/
theorem indexForm_typeOneBasis (x₀ x₁ x₂ : ℤ) :
    PaperLib.NumberField.indexForm (typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen) ![x₀, x₁, x₂] =
      k * x₁ ^ 3 - h * x₂ ^ 3 := by
  set b := typeOneBasis hm hh hk hcop hm_eq hm9 hθ hgen
  have hb0 : b 0 = 1 := typeOneBasis_zero hm hh hk hcop hm_eq hm9 hθ hgen
  have hm11 : b 1 * b 1 = k • b 2 := typeOneBasis_one_mul_one hm hh hk hcop hm_eq hm9 hθ hgen
  have hm12 : b 1 * b 2 = (h * k) • b 0 := by
    have h' := typeOneBasis_one_mul_two hm hh hk hcop hm_eq hm9 hθ hgen
    dsimp only at h'; rw [hb0]; exact h'
  have hm22 : b 2 * b 2 = h • b 1 := typeOneBasis_two_mul_two hm hh hk hcop hm_eq hm9 hθ hgen
  rw [PaperLib.NumberField.indexForm_cubic_eq_binaryCubic b hb0 x₀ x₁ x₂, hm11, hm12, hm22]
  simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply]; simp [Fin.ext_iff]
end TypeOneAPI
end TypeOne

section TypeTwo
private lemma three_not_dvd_of_modEq_nine {m h k s : ℤ} (hs : s ∈ ({1, -1} : Set ℤ))
    (hms : m ≡ s [ZMOD 9]) (hm_eq : m = h * k ^ 2) : ¬ (3 : ℤ) ∣ h ∧ ¬ (3 : ℤ) ∣ k := by
  have hm3 : ¬ (3 : ℤ) ∣ m := fun ⟨t, ht⟩ ↦ by
    have hs3 : (0 : ℤ) ≡ s [ZMOD 3] :=
      (Int.modEq_zero_iff_dvd.mpr ⟨t, ht⟩).symm.trans (hms.of_dvd (by decide : (3 : ℤ) ∣ 9))
    rcases hs with rfl | rfl <;> exact absurd hs3 (by decide)
  exact ⟨fun h3h ↦ hm3 (hm_eq ▸ h3h.trans ⟨k ^ 2, rfl⟩),
    fun h3k ↦ hm3 (hm_eq ▸ h3k.trans ⟨h * k, by ring⟩)⟩

/-- The Type II element `((k ^ 2 : K) + (s * k ^ 2 : K) * θ + θ ^ 2) / (3 * k : K)` is integral
over `ℤ` whenever `s ∈ {1, -1}` and `m ≡ s [ZMOD 9]`. -/
theorem isIntegral_typeTwoElement {m h k s : ℤ} (hk : Squarefree k) (hm_eq : m = h * k ^ 2)
    (hs : s ∈ ({1, -1} : Set ℤ)) (hms : m ≡ s [ZMOD 9]) {θ : K} (hθ : θ ^ 3 = (m : K)) :
    IsIntegral ℤ (((k ^ 2 : K) + (s * k ^ 2 : K) * θ + θ ^ 2) / (3 * k : K)) := by
  have ⟨_, hnk⟩ := three_not_dvd_of_modEq_nine hs hms hm_eq
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
  obtain ⟨c₁, hc₁⟩ : (3 : ℤ) ∣ k ^ 2 - s * m := by
    have h1 := (hms.of_dvd (by decide : (3 : ℤ) ∣ 9)).mul_left s; rw [← sq, hs2] at h1
    rw [show k ^ 2 - s * m = (k ^ 2 - 1) - (s * m - 1) by ring]
    exact dvd_sub (three_dvd_sq_sub_one hnk) (Int.modEq_iff_dvd.mp h1.symm)
  obtain ⟨c₀', hc₀'⟩ : (27 : ℤ) ∣ k ^ 2 + s * h * k ^ 4 + h ^ 2 - 3 * s * h * k ^ 2 := by
    let u : ℤ := s * h * k ^ 2 - 1
    have h1 := hms.mul_left s; rw [← sq, hs2, hm_eq, ← mul_assoc] at h1
    obtain ⟨u', hu'⟩ := Int.modEq_iff_dvd.mp h1.symm; obtain ⟨r, hr⟩ := three_dvd_sq_sub_one hnk
    have hid : (k ^ 2 + s * h * k ^ 4 + h ^ 2 - 3 * s * h * k ^ 2) * k ^ 4 =
        (k ^ 2 - 1) ^ 2 * (2 * k ^ 2 + 1) + u * (k ^ 6 - 3 * k ^ 4 + 2) + u ^ 2 := by
      dsimp only [u]; linear_combination -h ^ 2 * k ^ 4 * hs2
    have hcop : IsCoprime (27 : ℤ) (k ^ 4) := (show (27 : ℤ) = 3 ^ 3 by decide) ▸
      (((Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr
        hnk).pow_left).pow_right
    refine hcop.dvd_of_dvd_mul_right (hid ▸ dvd_add (dvd_add ?_ ?_)
      ⟨3 * u' ^ 2, by dsimp only [u]; rw [hu']; ring⟩)
    · rw [show 2 * k ^ 2 + 1 = 2 * (k ^ 2 - 1) + 3 by ring, hr]
      exact ⟨r ^ 2 * (2 * r + 1), by ring⟩
    · rw [show k ^ 6 - 3 * k ^ 4 + 2 = (k ^ 2 - 1) * (k ^ 4 - 2 * k ^ 2 - 2) by ring, hr]
      dsimp only [u]; rw [hu']; exact ⟨u' * r * (k ^ 4 - 2 * k ^ 2 - 2), by ring⟩
  refine ⟨X ^ 3 - C k * X ^ 2 + C c₁ * X - C (k * c₀'), ?_, ?_⟩
  · have hdeg1 : (C k * X ^ 2 - C c₁ * X + C (k * c₀') : ℤ[X]).degree < 3 := by compute_degree!
    rw [show X ^ 3 - C k * X ^ 2 + C c₁ * X - C (k * c₀') =
        X ^ 3 - (C k * X ^ 2 - C c₁ * X + C (k * c₀')) by ring]; exact monic_X_pow_sub hdeg1
  let ω₂ : K := ((k ^ 2 : K) + (s * k ^ 2 : K) * θ + θ ^ 2) / (3 * (k : K))
  have hs2K : (s : K) ^ 2 = 1 := by exact_mod_cast hs2
  have hmK : (m : K) = (h : K) * (k : K) ^ 2 := by exact_mod_cast hm_eq
  have hθ3 : θ ^ 3 = (h : K) * (k : K) ^ 2 := hθ.trans hmK
  have hθ4 : θ ^ 4 = (h : K) * (k : K) ^ 2 * θ := by rw [show θ ^ 4 = θ ^ 3 * θ by ring, hθ3]
  have hθ5 : θ ^ 5 = (h : K) * (k : K) ^ 2 * θ ^ 2 := by
    rw [show θ ^ 5 = θ ^ 3 * θ ^ 2 by ring, hθ3]
  have hθ6 : θ ^ 6 = (h : K) ^ 2 * (k : K) ^ 4 := by
    rw [show θ ^ 6 = (θ ^ 3) ^ 2 by ring, hθ3]; ring
  have hc₁K : 3 * (c₁ : K) = (k : K) ^ 2 - (s : K) * (h : K) * (k : K) ^ 2 := by
    rw [show (3 : K) * (c₁ : K) = (k : K) ^ 2 - (s : K) * (m : K) by exact_mod_cast hc₁.symm,
      hmK]; ring
  have hc₀K : 27 * (c₀' : K) = (k : K) ^ 2 + (s : K) * (h : K) * (k : K) ^ 4 + (h : K) ^ 2 -
      3 * (s : K) * (h : K) * (k : K) ^ 2 := by exact_mod_cast hc₀'.symm
  have hω : 3 * (k : K) * ω₂ = (k : K) ^ 2 + (s : K) * (k : K) ^ 2 * θ + θ ^ 2 := by
    dsimp only [ω₂]; field_simp [hk0]
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
  simp only [eq_intCast, Int.cast_mul]
  change ω₂ ^ 3 - (k : K) * ω₂ ^ 2 + (c₁ : K) * ω₂ - (k : K) * (c₀' : K) = 0
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (27 : K) ≠ 0) (pow_ne_zero 3 hk0))
  rw [mul_zero, show 27 * (k : K) ^ 3 * (ω₂ ^ 3 - (k : K) * ω₂ ^ 2 + (c₁ : K) * ω₂ -
      (k : K) * (c₀' : K)) = (3 * (k : K) * ω₂) ^ 3 - 3 * (k : K) ^ 2 * (3 * (k : K) * ω₂) ^ 2 +
      3 * (k : K) ^ 2 * (3 * (c₁ : K)) * (3 * (k : K) * ω₂) - (k : K) ^ 4 * (27 * (c₀' : K)) by
    ring, hω, hc₁K, hc₀K]
  linear_combination hθ6 + 3 * (s : K) * (k : K) ^ 2 * hθ5 + 3 * (s : K) ^ 2 * (k : K) ^ 4 * hθ4 +
    (s : K) ^ 3 * (k : K) ^ 6 * hθ3 + (s : K) * (h : K) * (k : K) ^ 8 * hs2K

private lemma typeTwo_span_eq_top {m h k s : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
    (hh : Squarefree h) (hk : Squarefree k) (hcop : IsCoprime h k) (hm_eq : m = h * k ^ 2)
    (hs : s ∈ ({1, -1} : Set ℤ)) (hms : m ≡ s [ZMOD 9]) {θ : K} (hθ : θ ^ 3 = (m : K))
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    let ω₂ : K := ((k ^ 2 : K) + (s * k ^ 2 : K) * θ + θ ^ 2) / (3 * k : K)
    let α : Fin 3 → 𝓞 K := ![1, ⟨θ, isIntegral_pureCubic_gen hθ⟩,
      ⟨ω₂, isIntegral_typeTwoElement hk hm_eq hs hms hθ⟩]
    LinearIndependent ℤ α ∧ Submodule.span ℤ (Set.range α) = ⊤ := by
  intro ω₂ α; have ⟨hnh, hnk⟩ := three_not_dvd_of_modEq_nine hs hms hm_eq
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hω₂_comb : algebraMap ℚ K ((k : ℚ) / 3) + algebraMap ℚ K ((s * k : ℚ) / 3) * θ +
      algebraMap ℚ K (1 / (3 * (k : ℚ))) * θ ^ 2 = ω₂ := by
    dsimp only [ω₂]
    simp only [map_div₀, map_mul, map_intCast, map_ofNat, map_one]; field_simp [hk0]
  have hd_eq :
      (1 / (3 * (k : ℚ))) ^ 2 * (-27 * (m : ℚ) ^ 2) = ((-3 * h ^ 2 * k ^ 2 : ℤ) : ℚ) := by
    have hmq : (m : ℚ) = (h : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hm_eq
    push_cast; rw [hmq]; field_simp [hkq]; ring
  have hd0 : (-3 * h ^ 2 * k ^ 2 : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hh.ne_zero)) (pow_ne_zero 2 hk.ne_zero)
  have hω₂_int := isIntegral_typeTwoElement hk hm_eq hs hms hθ
  dsimp only [ω₂] at hω₂_comb; rw [← hω₂_comb] at hω₂_int
  obtain ⟨hli, hquot⟩ := pureCubic_comb_li_and_index hm hm1 hm_neg hθ hgen
    (one_div_ne_zero (mul_ne_zero (by decide) hkq)) hω₂_int (isIntegral_pureCubic_gen hθ) hd0 hd_eq
  have hα_eq : α = ![(1 : 𝓞 K), ⟨θ, isIntegral_pureCubic_gen hθ⟩, ⟨_, hω₂_int⟩] := by
    refine funext fun i ↦ ?_; fin_cases i
    · rfl
    · rfl
    · exact Subtype.ext hω₂_comb.symm
  have hli' : LinearIndependent ℤ α := hα_eq ▸ hli
  refine ⟨hli', ?_⟩; by_contra hne_top
  have hne_top' : Submodule.span ℤ (Set.range
      ![(1 : 𝓞 K), ⟨θ, isIntegral_pureCubic_gen hθ⟩, ⟨_, hω₂_int⟩]) ≠ ⊤ := hα_eq ▸ hne_top
  obtain ⟨p, hp, hp2_dvd, z, a, b, c, hnot, hzK⟩ := hquot hne_top'
  rw [hω₂_comb] at hzK
  have hp2_pos : (p : ℤ) ^ 2 ∣ 3 * h ^ 2 * k ^ 2 := by simpa [neg_mul] using hp2_dvd
  have hp3 : p ≠ 3 := fun hp3' ↦ by
    rw [hp3'] at hp2_pos; have hpz := Nat.prime_iff_prime_int.mp Nat.prime_three
    have h3_hk : (3 : ℤ) ∣ h ^ 2 * k ^ 2 :=
      (Int.mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp
        (by rw [show (3 : ℤ) * (h ^ 2 * k ^ 2) = 3 * h ^ 2 * k ^ 2 by ring]
            exact (show (3 : ℤ) * 3 = (3 : ℤ) ^ 2 by decide) ▸ hp2_pos)
    exact (hpz.dvd_or_dvd h3_hk).elim (fun hh2 ↦ hnh (hpz.dvd_of_dvd_pow hh2))
      (fun hk2 ↦ hnk (hpz.dvd_of_dvd_pow hk2))
  have hpk : (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k := (prime_dvd_factor_of_sq_dvd_prod hp (fun hp3d ↦
    ((Nat.dvd_prime Nat.prime_three).mp (Int.natCast_dvd_natCast.mp hp3d)).resolve_left
      hp.ne_one) hp2_pos).resolve_left hp3
  have h3z : (p : K) * ((3 • z : 𝓞 K) : K) = ((3 * a + c * k : ℤ) : K) +
      ((3 * b + s * c * k : ℤ) : K) * θ + (c : K) * (θ ^ 2 / (k : K)) := by
    have h3ω : 3 * ω₂ = (k : K) + (s : K) * (k : K) * θ + θ ^ 2 / (k : K) := by
      dsimp only [ω₂]; field_simp [hk0]
    have hcoe3 : ((3 • z : 𝓞 K) : K) = 3 * (z : K) := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_nsmul, nsmul_eq_mul,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, Nat.cast_ofNat]
    rw [hcoe3, show (p : K) * (3 * (z : K)) = 3 * ((p : K) * (z : K)) by ring, hzK]
    push_cast; linear_combination c * h3ω
  obtain ⟨hpa', hpb', hpc⟩ := case_p_ne_three_omega₁ hm hm1 hm_neg hh hk hcop hm_eq hθ hgen
    hp hp3 hpk (3 • z) (3 * a + c * k) (3 * b + s * c * k) c h3z
  have hcop3 : IsCoprime (p : ℤ) 3 := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    fun hdvd ↦ hp3 (((Nat.dvd_prime Nat.prime_three).mp
      (Int.natCast_dvd_natCast.mp hdvd)).resolve_left hp.ne_one)
  exact hnot ⟨hcop3.dvd_of_dvd_mul_left (by
    rw [show 3 * a = (3 * a + c * k) - c * k by ring]; exact dvd_sub hpa' (hpc.trans ⟨k, rfl⟩)),
    hcop3.dvd_of_dvd_mul_left (by
      rw [show 3 * b = (3 * b + s * c * k) - s * k * c by ring]
      exact dvd_sub hpb' (hpc.trans ⟨s * k, by ring⟩)), hpc⟩

section TypeTwoAPI
variable {m h k s : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1) (hm_neg : m ≠ -1)
  (hh : Squarefree h) (hk : Squarefree k) (hcop : IsCoprime h k) (hm_eq : m = h * k ^ 2)
  (hs : s ∈ ({1, -1} : Set ℤ)) (hms : m ≡ s [ZMOD 9]) {θ : K} (hθ : θ ^ 3 = (m : K))
  (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤)
include hm hm1 hm_neg hh hk hcop hm_eq hs hms hθ hgen
/-- **Type II integral basis** ($m \equiv \pm 1 \pmod 9$). -/
noncomputable def typeTwoBasis : Module.Basis (Fin 3) ℤ (𝓞 K) :=
  let hspan := typeTwo_span_eq_top hm hm1 hm_neg hh hk hcop hm_eq hs hms hθ hgen
  Module.Basis.mk hspan.1 hspan.2.ge

/-- First Type II basis element: `typeTwoBasis ... 0 = 1`. -/
@[simp] theorem typeTwoBasis_zero :
    typeTwoBasis hm hm1 hm_neg hh hk hcop hm_eq hs hms hθ hgen 0 = 1 := by simp [typeTwoBasis]

/-- Second Type II basis element coerces to `θ` in `K`. -/
@[simp] theorem typeTwoBasis_one_coe :
    ((typeTwoBasis hm hm1 hm_neg hh hk hcop hm_eq hs hms hθ hgen 1 : 𝓞 K) : K) = θ := by
  simp [typeTwoBasis]; rfl

/-- Third Type II basis element coerces to `(k ^ 2 + s * k ^ 2 * θ + θ ^ 2) / (3 * k)` in `K`. -/
@[simp] theorem typeTwoBasis_two_coe :
    ((typeTwoBasis hm hm1 hm_neg hh hk hcop hm_eq hs hms hθ hgen 2 : 𝓞 K) : K) =
      ((k ^ 2 : K) + (s * k ^ 2 : K) * θ + θ ^ 2) / (3 * k : K) := by
  simp [typeTwoBasis]; rfl

/-- **Type II discriminant**: `NumberField.discr K = -3 * h ^ 2 * k ^ 2`. -/
theorem discr_typeTwo : NumberField.discr K = -3 * h ^ 2 * k ^ 2 := by
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne_zero
  refine discr_of_comb_basis hm hm1 hm_neg hθ hgen
    (typeTwoBasis hm hm1 hm_neg hh hk hcop hm_eq hs hms hθ hgen)
    (c₀ := (k : ℚ) / 3) (c₁ := (s * k : ℚ) / 3) (c₂ := 1 / (3 * (k : ℚ)))
    (by simp) (by simp) ?_ ?_
  · rw [typeTwoBasis_two_coe]
    simp only [Algebra.smul_def, map_div₀, map_mul, map_intCast, map_ofNat, map_one]
    field_simp [hk0]
  · have hmq : (m : ℚ) = (h : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hm_eq
    push_cast; rw [hmq]; field_simp [hkq]; ring
end TypeTwoAPI
end TypeTwo
end IntegralBases

/-! ### 4. Cubic congruence root counts modulo primes and Hensel lifting -/
section CongruenceAndHensel
/-- Number of solutions `x : ZMod p` to `x ^ 3 ≡ m (mod p)` (returning `0` at `p = 0`). -/
@[expose] def cubicCongruenceRootCount (p : ℕ) (m : ℤ) : ℕ :=
  if hp : p = 0 then 0 else
    let _ : NeZero p := ⟨hp⟩
    (Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = (m : ZMod p)).card

/-- Definitional unfolding of `cubicCongruenceRootCount`. -/
theorem cubicCongruenceRootCount_def (p : ℕ) (m : ℤ) :
    cubicCongruenceRootCount p m = if hp : p = 0 then 0 else
      let _ : NeZero p := ⟨hp⟩
      (Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = (m : ZMod p)).card := rfl

/-- Evaluation of `cubicCongruenceRootCount` as a filtered `Finset.card` when `[NeZero p]`. -/
@[simp] theorem cubicCongruenceRootCount_eq_card_filter (p : ℕ) [NeZero p] (m : ℤ) :
    cubicCongruenceRootCount p m =
      (Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = (m : ZMod p)).card := by
  simp [cubicCongruenceRootCount, NeZero.ne p]

private lemma card_cube_zmod_dvd {p : ℕ} [Fact p.Prime] {m : ℤ} (hdvd : (p : ℤ) ∣ m) :
    (Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = (m : ZMod p)).card = 1 := by
  have hm0 : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd
  rw [show (Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = (m : ZMod p)) = {0} by ext x; simp [hm0],
    Finset.card_singleton]

private lemma card_cube_zmod2 :
    ∀ y : ZMod 2, (Finset.univ.filter fun x : ZMod 2 ↦ x ^ 3 = y).card = 1 := by decide

private lemma card_cube_zmod3 :
    ∀ y : ZMod 3, (Finset.univ.filter fun x : ZMod 3 ↦ x ^ 3 = y).card = 1 := by decide

/-- Exact `= 1` case of `cubicCongruenceRootCount p m`. -/
theorem cubicCongruenceRootCount_eq_one {p : ℕ} [hp : Fact p.Prime] {m : ℤ}
    (hcase : (p : ℤ) ∣ m ∨ p = 2 ∨ p = 3 ∨ p % 3 = 2) : cubicCongruenceRootCount p m = 1 := by
  rw [cubicCongruenceRootCount_eq_card_filter]; rcases hcase with hdvd | rfl | rfl | hp2
  exacts [card_cube_zmod_dvd hdvd, card_cube_zmod2 _, card_cube_zmod3 _, by
    by_cases hdvd : (p : ℤ) ∣ m; · exact card_cube_zmod_dvd hdvd
    · have hm0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
      let k : ℕ := (2 * p - 1) / 3; have hk : 3 * k = 2 * (p - 1) + 1 := by
        have := hp.out.two_le; omega
      have hr : ((m : ZMod p) ^ k) ^ 3 = (m : ZMod p) := by
        rw [← pow_mul, mul_comm k 3, hk, pow_add, pow_one,
          show (2 : ℕ) * (p - 1) = (p - 1) * 2 by ring, pow_mul,
          ZMod.pow_card_sub_one_eq_one hm0, one_pow, one_mul]
      rw [show (Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = (m : ZMod p)) = {(m : ZMod p) ^ k} by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hr⟩
        have hx0 : x ≠ 0 := fun h0 ↦ hm0 (by simpa [h0] using hx.symm)
        calc x = ((x ^ (p - 1)) ^ 2) * x := by
              rw [ZMod.pow_card_sub_one_eq_one hx0, one_pow, one_mul]
          _ = x ^ (2 * (p - 1) + 1) := by rw [pow_add, ← pow_mul, mul_comm (p - 1) 2, pow_one]
          _ = (x ^ 3) ^ k := by rw [← hk, pow_mul]
          _ = (m : ZMod p) ^ k := by rw [hx], Finset.card_singleton]]

private def unitsPowHom (p r : ℕ) : (ZMod p)ˣ →* (ZMod p)ˣ :=
  { toFun := fun x ↦ x ^ r, map_one' := one_pow r, map_mul' := fun x y ↦ mul_pow x y r }

private lemma card_powHom_ker_le {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : 0 < r) :
    Fintype.card (unitsPowHom p r).ker ≤ r := by
  have hne : (X ^ r - 1 : (ZMod p)[X]) ≠ 0 :=
    (C_1 (R := ZMod p)) ▸ X_pow_sub_C_ne_zero hr (1 : ZMod p)
  let f : (unitsPowHom p r).ker → (X ^ r - 1 : (ZMod p)[X]).roots.toFinset := fun u ↦
    ⟨(u.1 : ZMod p), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by
      have hu : u.1 ^ r = 1 := u.2; simpa [sub_eq_zero] using congrArg Units.val hu))⟩
  calc Fintype.card (unitsPowHom p r).ker
      ≤ Fintype.card (X ^ r - 1 : (ZMod p)[X]).roots.toFinset :=
        Fintype.card_le_of_injective f fun u v huv ↦
          Subtype.ext (Units.val_injective (congrArg Subtype.val huv))
    _ ≤ (X ^ r - 1 : (ZMod p)[X]).roots.card := by
        rw [Fintype.card_coe]; exact Multiset.toFinset_card_le _
    _ ≤ (X ^ r - 1 : (ZMod p)[X]).natDegree := Polynomial.card_roots' (X ^ r - 1 : (ZMod p)[X])
    _ = r := by rw [← C_1, natDegree_X_pow_sub_C]

private lemma units_cube_ker_and_range {p : ℕ} [hp : Fact p.Prime] (hp1 : p % 3 = 1) :
    let q := (p - 1) / 3
    Fintype.card (unitsPowHom p 3).ker = 3 ∧ (unitsPowHom p 3).range = (unitsPowHom p q).ker := by
  intro q; have h3q : 3 * q = p - 1 := by have := hp.out.two_le; dsimp only [q]; omega
  have hq_pos : 0 < q := by have := hp.out.two_le; dsimp only [q]; omega
  have hcardG : Nat.card (ZMod p)ˣ = 3 * q := by rw [Nat.card_eq_fintype_card, ZMod.card_units, h3q]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = 3 * q := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from top_unique fun x _ ↦ hg x,
      Subgroup.card_top, hcardG]
  let ζ : (ZMod p)ˣ := g ^ q
  have hζ3 : ζ ^ 3 = 1 := by
    rw [show ζ ^ 3 = g ^ (3 * q) by dsimp only [ζ]; rw [← pow_mul, mul_comm q 3], ← hord,
      pow_orderOf_eq_one]
  have hζ1 : ζ ≠ 1 := pow_ne_one_of_lt_orderOf hq_pos.ne' (by rw [hord]; omega)
  have hζ2_1 : ζ ^ 2 ≠ 1 := by
    rw [show ζ ^ 2 = g ^ (2 * q) by dsimp only [ζ]; rw [← pow_mul, mul_comm q 2]]
    exact pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega)
  have hζ2_ζ : ζ ^ 2 ≠ ζ := fun h ↦ hζ1 (mul_right_cancel (b := ζ) (by simpa [sq] using h))
  let s : Finset (unitsPowHom p 3).ker := {⟨1, one_pow 3⟩, ⟨ζ, hζ3⟩,
    ⟨ζ ^ 2, by change (ζ ^ 2) ^ 3 = 1; rw [← pow_mul, mul_comm 2 3, pow_mul, hζ3, one_pow]⟩}
  have hcard_s : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Subtype.ext_iff, hζ2_ζ.symm]
    · simp [Subtype.ext_iff, hζ1.symm, hζ2_1.symm]
  have hker_eq : Fintype.card (unitsPowHom p 3).ker = 3 :=
    le_antisymm (card_powHom_ker_le (by decide)) (hcard_s.symm.trans_le (Finset.card_le_univ s))
  refine ⟨hker_eq, ?_⟩
  have hrange_le : (unitsPowHom p 3).range ≤ (unitsPowHom p q).ker := by
    rintro u ⟨v, rfl⟩; change (v ^ 3) ^ q = 1
    rw [← pow_mul, h3q, ZMod.units_pow_card_sub_one_eq_one]
  have hcard_range : Nat.card (unitsPowHom p 3).range = q := by
    have hmul := Subgroup.card_ker_mul_card_of_surjective (unitsPowHom p 3).rangeRestrict_surjective
    have hker_r : (unitsPowHom p 3).rangeRestrict.ker = (unitsPowHom p 3).ker := by
      ext x; simp [MonoidHom.mem_ker]
    rw [hker_r, Nat.card_eq_fintype_card (α := (unitsPowHom p 3).ker), hker_eq, hcardG] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have hAB := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter (· ∈ (unitsPowHom p 3).range))
    (t := Finset.univ.filter (· ∈ (unitsPowHom p q).ker))
    (fun u hu ↦ by simpa using hrange_le (by simpa using hu)) (by
      have hA : (Finset.univ.filter (· ∈ (unitsPowHom p 3).range)).card = q := by
        simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using hcard_range
      have hB : (Finset.univ.filter (· ∈ (unitsPowHom p q).ker)).card ≤ q := by
        simpa [Fintype.card_subtype] using card_powHom_ker_le (p := p) hq_pos
      omega)
  ext u; simpa using Finset.ext_iff.mp hAB u

/-- Exact `= 3` case of `cubicCongruenceRootCount p m`. -/
theorem cubicCongruenceRootCount_eq_three {p : ℕ} [hp : Fact p.Prime] {m : ℤ}
    (hp1 : p % 3 = 1) (hndvd : ¬ (p : ℤ) ∣ m) (heuler : (m : ZMod p) ^ ((p - 1) / 3) = 1) :
    cubicCongruenceRootCount p m = 3 := by
  have hm0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
  let a₀ : (ZMod p)ˣ := Units.mk0 (m : ZMod p) hm0
  obtain ⟨hker, hrange⟩ := units_cube_ker_and_range (p := p) hp1
  obtain ⟨u₀, hu₀⟩ : a₀ ∈ (unitsPowHom p 3).range := by
    rw [hrange]; ext; simpa [a₀, unitsPowHom] using heuler
  have hu₀' : u₀ ^ 3 = a₀ := hu₀
  have heq_type : {x : ZMod p // x ^ 3 = (m : ZMod p)} ≃ (unitsPowHom p 3).ker :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Units.mk0 x (fun h0 ↦ hm0 (by simpa [h0] using hx.symm)) * u₀⁻¹, by
        change (_ * u₀⁻¹) ^ 3 = 1; rw [mul_pow, inv_pow, hu₀', show Units.mk0 x _ ^ 3 = a₀ by
          ext; simpa [a₀] using hx, mul_inv_cancel]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨((u * u₀ : (ZMod p)ˣ) : ZMod p), by
        have hu1 : u ^ 3 = 1 := hu
        rw [← Units.val_pow_eq_pow_val, mul_pow, hu1, one_mul, hu₀']; rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext; simp) }
  rw [cubicCongruenceRootCount_eq_card_filter, ← Fintype.card_subtype, Fintype.card_congr heq_type]
  exact hker

/-- Exact `= 0` case of `cubicCongruenceRootCount p m`. -/
theorem cubicCongruenceRootCount_eq_zero {p : ℕ} [hp : Fact p.Prime] {m : ℤ}
    (hp1 : p % 3 = 1) (hndvd : ¬ (p : ℤ) ∣ m) (heuler : (m : ZMod p) ^ ((p - 1) / 3) ≠ 1) :
    cubicCongruenceRootCount p m = 0 := by
  have hm0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
  let a₀ : (ZMod p)ˣ := Units.mk0 (m : ZMod p) hm0
  obtain ⟨_, hrange⟩ := units_cube_ker_and_range (p := p) hp1
  have ha_not : a₀ ∉ (unitsPowHom p 3).range := by
    rw [hrange]; intro hmem; apply heuler; simpa [a₀, unitsPowHom] using congrArg Units.val hmem
  rw [cubicCongruenceRootCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx; apply ha_not; have hx0 : x ≠ 0 := fun h0 ↦ hm0 (by simpa [h0] using hx.symm)
  exact ⟨Units.mk0 x hx0, by change (Units.mk0 x hx0) ^ 3 = a₀; ext; simpa [a₀] using hx⟩

/-- **Hensel lift of cubic congruence roots** (`Nat.card` form). -/
theorem natCard_cubicRoots_prime_pow {p e : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {m : ℤ}
    (hpm : ¬ (p : ℤ) ∣ m) (he : 1 ≤ e) :
    Nat.card {x : ZMod (p ^ e) // x ^ 3 = (m : ZMod (p ^ e))} = cubicCongruenceRootCount p m := by
  have hcop : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦
    ((Nat.dvd_prime hp.out).mp h).elim (fun h1 ↦ absurd h1 (by decide)) (fun h3 ↦ hp3 h3.symm)
  have hm0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
  rw [ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots hcop (by omega : e ≠ 0) hm0,
    Nat.card_eq_fintype_card, Fintype.card_subtype, cubicCongruenceRootCount_eq_card_filter]

/-- **Hensel lift of cubic congruence roots** (`Finset.card` form). -/
theorem card_cubicRoots_prime_pow {p e : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {m : ℤ}
    (hpm : ¬ (p : ℤ) ∣ m) (he : 1 ≤ e) :
    (Finset.univ.filter fun x : ZMod (p ^ e) ↦ x ^ 3 = (m : ZMod (p ^ e))).card =
      cubicCongruenceRootCount p m := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_cubicRoots_prime_pow hp3 hpm he

private lemma zmod_cube_sub_mod_eq_zero_iff {a b : ℕ} [NeZero b] (hab : a ∣ b)
    (m : ℤ) (x : ZMod b) :
    (x ^ 3 - (m : ZMod b)).val % a = 0 ↔ (x.val : ZMod a) ^ 3 = (m : ZMod a) := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val,
    ← ZMod.castHom_apply (h := hab), map_sub, map_pow, map_intCast, ZMod.castHom_apply,
    ZMod.natCast_val, sub_eq_zero]

/-- **Scaled Hensel lift in `ZMod (p ^ f)`**. -/
theorem card_cubicCongruence_lift_zmod {p e f : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {m : ℤ}
    (hpm : ¬ (p : ℤ) ∣ m) (he : 1 ≤ e) (hef : e ≤ f) :
    (Finset.univ.filter fun x : ZMod (p ^ f) ↦
      (x ^ 3 - (m : ZMod (p ^ f))).val % p ^ e = 0).card =
      p ^ (f - e) * cubicCongruenceRootCount p m := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have : NeZero (p ^ f) := ⟨pow_ne_zero f hp.out.ne_zero⟩
  have hdvd : p ^ e ∣ p ^ f := Nat.pow_dvd_pow p hef; simp only [zmod_cube_sub_mod_eq_zero_iff hdvd]
  have hmul := ZMod.mul_card_filter_natCast_val hdvd
    (fun y : ZMod (p ^ e) ↦ y ^ 3 = (m : ZMod (p ^ e)))
  rw [card_cubicRoots_prime_pow hp3 hpm he] at hmul
  have hpf : p ^ f = p ^ e * p ^ (f - e) := by rw [← pow_add, Nat.add_sub_of_le hef]
  exact mul_left_cancel₀ (pow_ne_zero e hp.out.ne_zero) (hmul.trans (by rw [hpf, mul_assoc]))

/-- **Scaled Hensel lift over `Finset.range (p ^ f)`**. -/
theorem card_cubicCongruence_lift_range {p e f : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {m : ℤ}
    (hpm : ¬ (p : ℤ) ∣ m) (he : 1 ≤ e) (hef : e ≤ f) :
    ((Finset.range (p ^ f)).filter fun x : ℕ ↦ (p : ℤ) ^ e ∣ ((x : ℤ) ^ 3 - m)).card =
      p ^ (f - e) * cubicCongruenceRootCount p m := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have : NeZero (p ^ f) := ⟨pow_ne_zero f hp.out.ne_zero⟩
  rw [← card_cubicCongruence_lift_zmod hp3 hpm he hef]
  refine Finset.card_bij (fun (x : ℕ) _ ↦ (x : ZMod (p ^ f))) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx ⊢
    rw [zmod_cube_sub_mod_eq_zero_iff (Nat.pow_dvd_pow p hef), ZMod.val_natCast,
      Nat.mod_eq_of_lt hx.1, ← sub_eq_zero, show (x : ZMod (p ^ e)) ^ 3 - (m : ZMod (p ^ e)) =
        (((x : ℤ) ^ 3 - m : ℤ) : ZMod (p ^ e)) by push_cast; rfl]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mpr (by rw [Nat.cast_pow]; exact hx.2)
  · intro x hx y hy hxy; simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have h := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h
  · intro z hz; rw [Finset.mem_filter] at hz
    refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.val_lt, ?_⟩,
      ZMod.natCast_zmod_val z⟩
    have hz' := (zmod_cube_sub_mod_eq_zero_iff (Nat.pow_dvd_pow p hef) m z).mp hz.2
    have h1 : (((z.val : ℤ) ^ 3 - m : ℤ) : ZMod (p ^ e)) = 0 := by
      push_cast; rw [sub_eq_zero]; exact hz'
    simpa [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
end CongruenceAndHensel

/-! ### 5. Pure cubic Thue–Mahler finiteness -/
section ThueMahler
/-- **Pure cubic Thue–Mahler finiteness**: for `m = h * k ^ 2` cube-free with `m ≠ ±1` and any
prime `p`, only finitely many coprime `(U, V, N) ∈ ℤ × ℤ × ℕ` solve
`k * U ^ 3 - h * V ^ 3 = ± p ^ N`. -/
theorem finite_pureCubic_thueMahler {h k m : ℤ} (hm : m.Cubefree) (hm1 : m ≠ 1)
    (hm_neg : m ≠ -1) (hm_eq : m = h * k ^ 2) {p : ℕ} (hp : p.Prime) :
    {sol : ℤ × ℤ × ℕ | IsCoprime sol.1 sol.2.1 ∧
      (k * sol.1 ^ 3 - h * sol.2.1 ^ 3 = (p : ℤ) ^ sol.2.2 ∨
       k * sol.1 ^ 3 - h * sol.2.1 ^ 3 = -((p : ℤ) ^ sol.2.2))}.Finite := by
  classical
  have hk0 : k ≠ 0 := fun h0 ↦ hm.ne_zero (by rw [hm_eq, h0]; ring)
  let f : ℚ[X] := X ^ 3 - C (m : ℚ); let L := f.SplittingField
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L f
  have : CharZero L := algebraRat.charZero L; have : NumberField L := {}
  have hcard : (f.map (algebraMap ℚ L)).roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots
        (irreducible_X_cube_sub_C hm hm1 hm_neg).separable.map),
      ← (Polynomial.SplittingField.splits f).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ L))]
    dsimp only [f]; rw [natDegree_X_pow_sub_C]
  let e := (f.map (algebraMap ℚ L)).roots.toFinset.equivFinOfCardEq hcard
  have hroot_mem : ∀ i : Fin 3, (e.symm i : L) ^ 3 = (m : L) := fun i ↦ by
    simpa [f, sub_eq_zero] using (Polynomial.mem_roots (Polynomial.map_ne_zero
      (X_pow_sub_C_ne_zero (by decide) _))).mp (Multiset.mem_toFinset.mp (e.symm i).2)
  let g : ℤ[X] := X ^ 3 - C m
  let θ : Fin 3 → 𝓞 L := fun i ↦ ⟨(e.symm i : L), ⟨g, monic_X_pow_sub_C m (by decide), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast, hroot_mem i, sub_self]⟩⟩
  have hg : ∀ i, aeval (θ i) g = 0 := fun i ↦ by
    have hθ3 : θ i ^ 3 = (m : 𝓞 L) := Subtype.ext (hroot_mem i)
    dsimp only [g]; rw [aeval_sub, aeval_X_pow, aeval_C, eq_intCast, hθ3, sub_self]
  have hθ : Function.Injective θ := fun i j hij ↦
    e.symm.injective (Subtype.ext (congrArg (fun x : 𝓞 L ↦ (x : L)) hij))
  let S : Finset ℕ := insert p k.natAbs.primeFactors
  have hdeg : g.natDegree ≤ 3 := by dsimp only [g]; rw [natDegree_X_pow_sub_C]
  have heval_g : ∀ u v : ℤ, MvPolynomial.eval ![u, v] (g.homogenize 3) = u ^ 3 - m * v ^ 3 :=
    fun u v ↦ by dsimp only [g]; rw [← Polynomial.homogenizeLM_apply, map_sub,
      Polynomial.homogenizeLM_apply, Polynomial.homogenizeLM_apply,
      Polynomial.homogenize_X_pow (le_refl 3), Polynomial.homogenize_C]; simp
  have htm_union : ({xy : ℤ × ℤ | IsCoprime xy.1 xy.2 ∧ ∃ r ∈ Nat.factoredNumbers S,
      xy.1 ^ 3 - m * xy.2 ^ 3 = (r : ℤ) ∨ xy.1 ^ 3 - m * xy.2 ^ 3 = -((r : ℤ))}).Finite := by
    refine ((TauCeti.NumberField.finite_thueMahler_solutions hdeg hg hθ S (m := 1)
      one_ne_zero).union (TauCeti.NumberField.finite_thueMahler_solutions hdeg hg hθ S
        (m := -1) (by decide))).subset ?_
    rintro ⟨u, v⟩ ⟨hcop, r, hr, hpos | hneg⟩
    exacts [Or.inl ⟨hcop, r, hr, by rw [heval_g, one_mul, hpos]⟩,
      Or.inr ⟨hcop, r, hr, by rw [heval_g, neg_one_mul, hneg]⟩]
  let proj : ℤ × ℤ × ℕ → ℕ × (ℤ × ℤ) := fun sol ↦
    let d := Int.gcd (k * sol.1) sol.2.1; (d, ((k * sol.1) / (d : ℤ), sol.2.1 / (d : ℤ)))
  refine Set.Finite.of_finite_image (f := proj)
      (((Finset.finite_toSet k.natAbs.divisors).prod htm_union).subset ?_) ?_
  · rintro _ ⟨⟨U, V, N⟩, ⟨hcop, hEq⟩, rfl⟩; dsimp only [proj]
    change IsCoprime U V at hcop; set d : ℕ := Int.gcd (k * U) V
    have hd_dvd_V : d ∣ V.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_right (a := k * U) (b := V))
    have hd_dvd_k : d ∣ k.natAbs := ((Int.isCoprime_iff_nat_coprime.mp hcop).symm.coprime_dvd_left
      hd_dvd_V).dvd_of_dvd_mul_right (Int.natAbs_mul k U ▸
        Int.natCast_dvd.mp (Int.gcd_dvd_left (a := k * U) (b := V)))
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_k (Int.natAbs_pos.mpr hk0)
    let u := (k * U) / (d : ℤ); let v := V / (d : ℤ)
    have hu_eq : (d : ℤ) * u = k * U := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hv_eq : (d : ℤ) * v = V := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have huv_cop : IsCoprime u v := by
      have hu_nat : u.natAbs = (k * U).natAbs / d :=
        Nat.eq_div_of_mul_eq_right hd_pos.ne'
          (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hu_eq)
      have hv_nat : v.natAbs = V.natAbs / d :=
        Nat.eq_div_of_mul_eq_right hd_pos.ne'
          (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hv_eq)
      rw [Int.isCoprime_iff_nat_coprime, hu_nat, hv_nat,
        show d = (k * U).natAbs.gcd V.natAbs from Int.gcd_def (k * U) V]
      exact Nat.coprime_div_gcd_div_gcd hd_pos
    let w := u ^ 3 - m * v ^ 3
    have hdw : (d : ℤ) ^ 3 * w = k ^ 2 * (k * U ^ 3 - h * V ^ 3) := by
      calc (d : ℤ) ^ 3 * (u ^ 3 - m * v ^ 3) = ((d : ℤ) * u) ^ 3 - m * ((d : ℤ) * v) ^ 3 := by ring
        _ = (k * U) ^ 3 - (h * k ^ 2) * V ^ 3 := by rw [hu_eq, hv_eq, hm_eq]
        _ = k ^ 2 * (k * U ^ 3 - h * V ^ 3) := by ring
    have hw_abs_eq : w.natAbs * d ^ 3 = k.natAbs ^ 2 * p ^ N := by
      rcases hEq with hE | hE <;> rw [hE] at hdw <;> simpa [Int.natAbs_mul, Int.natAbs_pow,
        Int.natAbs_neg, mul_comm] using congrArg Int.natAbs hdw
    have hw_ne0 : w.natAbs ≠ 0 := fun h0 ↦ mul_ne_zero
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hk0)) (pow_ne_zero N hp.ne_zero)
      (by rw [h0, zero_mul] at hw_abs_eq; exact hw_abs_eq.symm)
    refine ⟨Nat.mem_divisors.mpr ⟨hd_dvd_k, Int.natAbs_ne_zero.mpr hk0⟩, huv_cop, w.natAbs,
      Nat.mem_factoredNumbers_of_primeFactors_subset hw_ne0 fun q hq ↦ ?_, Int.natAbs_eq w⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hq).trans ⟨d ^ 3, hw_abs_eq.symm⟩) with
      hqk | hqp'
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
        ⟨hqp, hqp.dvd_of_dvd_pow hqk, Int.natAbs_ne_zero.mpr hk0⟩)
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hqp')))
  · rintro ⟨U₁, V₁, N₁⟩ ⟨_, hEq₁⟩ ⟨U₂, V₂, N₂⟩ ⟨_, hEq₂⟩ hproj; dsimp only [proj] at hproj
    have hd_eq : Int.gcd (k * U₁) V₁ = Int.gcd (k * U₂) V₂ := congrArg Prod.fst hproj
    set d := Int.gcd (k * U₁) V₁
    have hd2L : (d : ℤ) ∣ k * U₂ := by rw [hd_eq]; exact Int.gcd_dvd_left (k * U₂) V₂
    have hd2R : (d : ℤ) ∣ V₂ := by rw [hd_eq]; exact Int.gcd_dvd_right (k * U₂) V₂
    have hU_div : (k * U₁) / (d : ℤ) = (k * U₂) / (d : ℤ) := by
      have h1 := congrArg (fun x ↦ x.2.1) hproj; dsimp only at h1; rw [← hd_eq] at h1; exact h1
    have hV_div : V₁ / (d : ℤ) = V₂ / (d : ℤ) := by
      have h2 := congrArg (fun x ↦ x.2.2) hproj; dsimp only at h2; rw [← hd_eq] at h2; exact h2
    have hU_eq : U₁ = U₂ := mul_left_cancel₀ hk0 <|
      (Int.mul_ediv_cancel' (Int.gcd_dvd_left (k * U₁) V₁)).symm.trans
        (by rw [hU_div]; exact Int.mul_ediv_cancel' hd2L)
    have hV_eq : V₁ = V₂ := (Int.mul_ediv_cancel' (Int.gcd_dvd_right (k * U₁) V₁)).symm.trans
      (by rw [hV_div]; exact Int.mul_ediv_cancel' hd2R)
    have habs : ∀ U V N, (k * U ^ 3 - h * V ^ 3 = (p : ℤ) ^ N ∨
        k * U ^ 3 - h * V ^ 3 = -((p : ℤ) ^ N)) → (k * U ^ 3 - h * V ^ 3).natAbs = p ^ N :=
      fun U V N hE ↦ by rcases hE with hE | hE <;> rw [hE] <;> simp [Int.natAbs_pow]
    have hN_eq : N₁ = N₂ := Nat.pow_right_injective hp.two_le
      ((habs U₁ V₁ N₁ hEq₁).symm.trans (by rw [hU_eq, hV_eq, habs U₂ V₂ N₂ hEq₂]))
    rw [hU_eq, hV_eq, hN_eq]
end ThueMahler

/-! ### 6. Concrete positive and negative witnesses -/
section Witnesses
private lemma adjoinRoot_cube (m : ℤ) : (AdjoinRoot.root (X ^ 3 - C (m : ℚ))) ^ 3 =
    ((m : ℤ) : AdjoinRoot (X ^ 3 - C (m : ℚ))) := by
  have h0 : AdjoinRoot.mk (X ^ 3 - C (m : ℚ)) (X ^ 3 - C (m : ℚ)) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0; simpa using h0

/-- Concrete positive and negative cube-freeness witnesses on `ℤ`. -/
theorem cubefree_witnesses : Int.Cubefree (18 : ℤ) ∧ Int.Cubefree (-18 : ℤ) ∧
    ¬ Int.Cubefree (8 : ℤ) ∧ ¬ Int.Cubefree (0 : ℤ) :=
  ⟨Nat.cubefree_two_mul_nine, Int.cubefree_neg.mpr Nat.cubefree_two_mul_nine,
    Nat.not_cubefree_eight, Nat.not_cubefree_zero⟩

/-- Concrete irreducibility witness (`X ^ 3 - 2`) and reducibility counterexamples. -/
theorem irreducible_witnesses : Irreducible (X ^ 3 - C (2 : ℚ)) ∧
    ¬ Irreducible (X ^ 3 - C (8 : ℚ)) ∧ ¬ Irreducible (X ^ 3 - C (1 : ℚ)) :=
  ⟨irreducible_X_cube_sub_C (Int.cubefree_of_squarefree (Int.squarefree_natCast.mpr
      Nat.squarefree_two)) (by decide) (by decide),
    fun h ↦ pow_ne_of_irreducible_X_pow_sub_C h (dvd_refl 3) (by decide) (2 : ℚ) (by norm_num),
    fun h ↦ pow_ne_of_irreducible_X_pow_sub_C h (dvd_refl 3) (by decide) (1 : ℚ) (by norm_num)⟩

/-- Type I witness on `K = AdjoinRoot (X ^ 3 - C (2 : ℚ))`: `NumberField.discr K = -108`. -/
theorem discr_adjoinRoot_two :
    let _ : Fact (Irreducible (X ^ 3 - C (2 : ℚ))) := ⟨irreducible_witnesses.1⟩
    NumberField.discr (AdjoinRoot (X ^ 3 - C (2 : ℚ))) = -108 := by
  intro _; have hh : Squarefree (2 : ℤ) := Int.squarefree_natCast.mpr Nat.squarefree_two
  exact (discr_typeOne (Int.cubefree_of_squarefree hh) hh squarefree_one isCoprime_one_right
    (by decide) (by decide) (adjoinRoot_cube 2) AdjoinRoot.adjoinRoot_eq_top).trans (by decide)

/-- Type I index form witness on `K = AdjoinRoot (X ^ 3 - C (2 : ℚ))`. -/
theorem indexForm_adjoinRoot_two (x₀ x₁ x₂ : ℤ) :
    let _ : Fact (Irreducible (X ^ 3 - C (2 : ℚ))) := ⟨irreducible_witnesses.1⟩
    let hh : Squarefree (2 : ℤ) := Int.squarefree_natCast.mpr Nat.squarefree_two
    let hm : Int.Cubefree (2 : ℤ) := Int.cubefree_of_squarefree hh
    let hθ : (AdjoinRoot.root (X ^ 3 - C (2 : ℚ))) ^ 3 =
        ((2 : ℤ) : AdjoinRoot (X ^ 3 - C (2 : ℚ))) := by
      have h0 : AdjoinRoot.mk (X ^ 3 - C (2 : ℚ)) (X ^ 3 - C (2 : ℚ)) = 0 := AdjoinRoot.mk_self
      rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0; simpa using h0
    PaperLib.NumberField.indexForm (typeOneBasis hm hh squarefree_one isCoprime_one_right
      (by decide) (by decide) hθ AdjoinRoot.adjoinRoot_eq_top) ![x₀, x₁, x₂] =
      x₁ ^ 3 - 2 * x₂ ^ 3 := by
  intro _ hh hm hθ; exact (indexForm_typeOneBasis hm hh squarefree_one isCoprime_one_right
    (by decide) (by decide) hθ AdjoinRoot.adjoinRoot_eq_top x₀ x₁ x₂).trans (by ring)

/-- Type II witness on `K = AdjoinRoot (X ^ 3 - C (10 : ℚ))`: `NumberField.discr K = -300`. -/
theorem discr_adjoinRoot_ten :
    let hh : Squarefree (10 : ℤ) := Int.squarefree_natCast.mpr
      ((Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
        ⟨Nat.squarefree_two, Nat.prime_five.squarefree⟩)
    let hm : Int.Cubefree (10 : ℤ) := Int.cubefree_of_squarefree hh
    let _ : Fact (Irreducible (X ^ 3 - C (10 : ℚ))) :=
      ⟨irreducible_X_cube_sub_C hm (by decide) (by decide)⟩
    NumberField.discr (AdjoinRoot (X ^ 3 - C (10 : ℚ))) = -300 := by
  intro hh hm _; exact (discr_typeTwo hm (by decide) (by decide) hh squarefree_one
    isCoprime_one_right (by decide) (Or.inl rfl) (by decide) (adjoinRoot_cube 10)
    AdjoinRoot.adjoinRoot_eq_top).trans (by decide)

/-- Concrete cubic congruence root-count witnesses covering all `0/1/3` regimes. -/
theorem cubicCongruenceRootCount_witnesses :
    cubicCongruenceRootCount 7 2 = 0 ∧ cubicCongruenceRootCount 7 1 = 3 ∧
      cubicCongruenceRootCount 5 2 = 1 ∧ cubicCongruenceRootCount 3 2 = 1 ∧
      cubicCongruenceRootCount 7 14 = 1 := by
  have h72 : ((2 : ℤ) : ZMod 7) ^ ((7 - 1) / 3) ≠ 1 := by norm_num; decide
  have h71 : ((1 : ℤ) : ZMod 7) ^ ((7 - 1) / 3) = 1 := by norm_num
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨cubicCongruenceRootCount_eq_zero (by decide) (by decide) h72,
    cubicCongruenceRootCount_eq_three (by decide) (by decide) h71,
    cubicCongruenceRootCount_eq_one (Or.inr (Or.inr (Or.inr (by decide)))),
    cubicCongruenceRootCount_eq_one (Or.inr (Or.inr (Or.inl rfl))),
    cubicCongruenceRootCount_eq_one (Or.inl (by decide))⟩
end Witnesses
end NumberField.PureCubic
