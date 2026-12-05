module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.GaussSum

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import PaperLib.NumberTheory.Analytic.RomanoffSumset.TwistedKloosterman

/-!
# Quaternary Kloosterman-Type Sums

Elementary infrastructure (under standard Lean axioms) for diagonal quaternary Kloosterman-type
sums associated with the form $x_1^2 + x_2^2 - x_3^2 - x_4^2$:

1. **Quaternary Kloosterman-type sums** (`quatSign`, `quatKloostermanSum`): Chinese Remainder
   Theorem multiplicativity (general and exact at $h = 0, u = 0$).
2. **Prime-power and global estimates**: combining completing-the-square identities from
   `GaussSum` with elementary twisted Kloosterman bounds from `TwistedKloosterman` to establish
   the uniform prime-power bound and the global bound
   $\|S(q; D, h, m, u)\| \le C_\varepsilon (\prod_j D_j)^2 q^{11/4 + \varepsilon}
   \gcd(q, |m|)^{1/4}$ for squarefree $D_j$.

## Main definitions

- `PaperLib.NumberTheory.RomanoffSumset.quatSign`: diagonal signs $(1, 1, -1, -1)$.
- `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum`: quaternary Kloosterman-type sum
  $S(q; D, h, m, u)$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_mul_of_coprime`,
  `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_zero_h_zero_u_mul_of_coprime`:
  CRT multiplicativity of `quatKloostermanSum`.
- `PaperLib.NumberTheory.RomanoffSumset.norm_quatKloostermanSum_prime_pow_le`: uniform prime-power
  bound.
- `PaperLib.NumberTheory.RomanoffSumset.exists_norm_quatKloostermanSum_le`: global bound for
  squarefree $D_j$.

## References

- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004.
- T. Estermann, *On Kloosterman's sum*, Mathematika 8 (1961), 83–86.
- M. Liu, J. Liu, and T. Zhan, *Two prime squares and powers of 2*, Acta Arithmetica, 1999.
-/

public section

namespace PaperLib.NumberTheory.RomanoffSumset

open Finset

/-! ### 1. Internal `ZMod` Bridges -/

private noncomputable def eMod (q : ℕ) (x : ZMod q) : ℂ := addCharZMod q (ZMod.val x : ℤ)

private theorem addCharZMod_eq_of_zmod_eq {q : ℕ} {m n : ℤ} (h : (m : ZMod q) = (n : ZMod q)) :
    addCharZMod q m = addCharZMod q n :=
  addCharZMod_eq_of_dvd_sub ((ZMod.intCast_eq_intCast_iff_dvd_sub n m q).mp h.symm)

private theorem eMod_intCast {q : ℕ} [NeZero q] (n : ℤ) :
    eMod q (n : ZMod q) = addCharZMod q n := addCharZMod_eq_of_zmod_eq (by simp)

private theorem eMod_natCast {q : ℕ} [NeZero q] (n : ℕ) :
    eMod q (n : ZMod q) = addCharZMod q (n : ℤ) := by simpa using eMod_intCast (q := q) (n : ℤ)

private theorem eMod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    eMod q (x + y) = eMod q x * eMod q y := by
  rw [eMod, eMod, eMod, ← addCharZMod_add]; exact addCharZMod_eq_of_zmod_eq (by simp)

private theorem sum_range_eq_sum_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ r ∈ Finset.range q, f (r : ZMod q) = ∑ x : ZMod q, f x := by
  refine Finset.sum_bij (fun r _ ↦ (r : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂
    simpa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] using congrArg ZMod.val h
  · intro x _; exact ⟨ZMod.val x, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private theorem sum_coprime_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), f (a : ZMod q) =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q) := by
  refine Finset.sum_bij (fun a ha ↦ ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ by simp)
  · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hv : (a₁ : ZMod q) = (a₂ : ZMod q) := by simpa using congrArg Units.val h
    simpa [ZMod.val_natCast_of_lt ha₁.1, ZMod.val_natCast_of_lt ha₂.1] using congrArg ZMod.val hv
  · intro u _
    have hcop : Nat.Coprime (ZMod.val (u : ZMod q)) q :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    exact ⟨ZMod.val (u : ZMod q),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, Units.ext (by simp)⟩

private theorem sum_eMod_mul {q : ℕ} [NeZero q] (k : ZMod q) :
    ∑ x : ZMod q, eMod q (k * x) = if k = 0 then (q : ℂ) else 0 := by
  rw [← sum_range_eq_sum_zmod]
  have h1 : ∀ r : ℕ, eMod q (k * (r : ZMod q)) = addCharZMod q ((ZMod.val k : ℤ) * (r : ℤ)) :=
    fun r ↦ by rw [← eMod_intCast]; congr 1; simp
  simp_rw [h1]; rw [sum_addCharZMod_range (Nat.pos_of_ne_zero (NeZero.ne q))]
  have hiff : (q : ℤ) ∣ (ZMod.val k : ℤ) ↔ k = 0 := by
    rw [Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  simp only [hiff]

private theorem chineseRemainder_fst {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) : (ZMod.chineseRemainder hcop x).1 = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast (dvd_mul_right q₁ q₂)]; rfl

private theorem chineseRemainder_snd {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) : (ZMod.chineseRemainder hcop x).2 = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast (dvd_mul_left q₂ q₁)]; rfl

private theorem eMod_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) :
    eMod (q₁ * q₂) x =
      eMod q₁ ((q₂ : ZMod q₁)⁻¹ * ZMod.cast x) * eMod q₂ ((q₁ : ZMod q₂)⁻¹ * ZMod.cast x) := by
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  set y₁ : ZMod q₁ := (q₂ : ZMod q₁)⁻¹ * ZMod.cast x
  set y₂ : ZMod q₂ := (q₁ : ZMod q₂)⁻¹ * ZMod.cast x
  have hcrt : x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod (q₁ * q₂)) := by
    apply (ZMod.chineseRemainder hcop).injective
    have hu1 : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
    have hu2 : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
    apply Prod.ext
    · rw [chineseRemainder_fst, map_natCast]
      change ZMod.cast x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod q₁)
      push_cast; rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [y₁, ← mul_assoc, ZMod.mul_inv_of_unit _ hu1, one_mul]
    · rw [chineseRemainder_snd, map_natCast]
      change ZMod.cast x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod q₂)
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
      simp only [y₂, ← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul]
  rw [hcrt, eMod_natCast]; push_cast
  rw [addCharZMod_add, mul_comm q₁ q₂, addCharZMod_mul_left (NeZero.ne q₂) q₁,
    mul_comm q₂ q₁, addCharZMod_mul_left (NeZero.ne q₁) q₂]; rfl

/-! ### 2. Quaternary Kloosterman-Type Sums and CRT Multiplicativity -/

/-- Signs `(1, 1, -1, -1)` for the diagonal quaternary quadratic form
`x₁² + x₂² - x₃² - x₄²`. -/
def quatSign : Fin 4 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1

@[simp] theorem quatSign_zero : quatSign 0 = 1 := by rfl

@[simp] theorem quatSign_one : quatSign 1 = 1 := by rfl

@[simp] theorem quatSign_two : quatSign 2 = -1 := by rfl

@[simp] theorem quatSign_three : quatSign 3 = -1 := by rfl

/-- Every entry of `quatSign` squares to `1`. -/
@[simp] theorem quatSign_sq (j : Fin 4) : quatSign j ^ 2 = 1 := by fin_cases j <;> rfl

/-- Every entry of `quatSign` has unit absolute value. -/
@[simp] theorem quatSign_natAbs (j : Fin 4) : (quatSign j).natAbs = 1 := by fin_cases j <;> rfl

/-- Complete quaternary Kloosterman-type sum over `(ZMod q)ˣ`:
`S(q; D, h, m, u) = ∑_{(a, q) = 1} (∏_{j=0}^3 G(q, ε_j a D_j², h_j)) e((-m a + u a⁻¹) / q)`. -/
noncomputable def quatKloostermanSum (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
    (∏ j : Fin 4, quadGaussSum q (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) (h j)) *
      addCharZMod q (-m * (a : ℤ) + u * ((ZMod.val ((a : ZMod q)⁻¹) : ℕ) : ℤ))

/-- Definitional equality for `quatKloostermanSum`. -/
theorem quatKloostermanSum_def (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum q D h m u =
      ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
        (∏ j : Fin 4, quadGaussSum q (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) (h j)) *
          addCharZMod q (-m * (a : ℤ) + u * ((ZMod.val ((a : ZMod q)⁻¹) : ℕ) : ℤ)) := by
  rfl

/-- At modulus `1`, `quatKloostermanSum` evaluates to `1`. -/
@[simp] theorem quatKloostermanSum_one (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum 1 D h m u = 1 := by
  have h1 : (Finset.range 1).filter (fun a ↦ Nat.Coprime a 1) = {0} := by simp
  rw [quatKloostermanSum, h1, Finset.sum_singleton]
  simp only [quadGaussSum_one, Finset.prod_const_one, one_mul]
  exact (addCharZMod_eq_one_iff (le_refl 1) _).mpr (one_dvd _)

private noncomputable def quatTerm (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ)
    (m u : ℤ) (a : (ZMod q)ˣ) : ℂ :=
  (∏ j : Fin 4,
    quadGaussSum q (quatSign j * (ZMod.val (a : ZMod q) : ℤ) * ((D j : ℤ) ^ 2)) (h j)) *
  eMod q (-(m : ZMod q) * (a : ZMod q) + (u : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q))

private theorem quatKloostermanSum_eq_sum_units {q : ℕ} [NeZero q] (D : Fin 4 → ℕ)
    (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum q D h m u = ∑ a : (ZMod q)ˣ, quatTerm q D h m u a := by
  rw [quatKloostermanSum]
  let g : ZMod q → ℂ := fun x ↦
    (∏ j : Fin 4, quadGaussSum q (quatSign j * (ZMod.val x : ℤ) * ((D j : ℤ) ^ 2)) (h j)) *
    eMod q (-(m : ZMod q) * x + (u : ZMod q) * x⁻¹)
  trans (∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), g (a : ZMod q))
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha; dsimp only [g]; congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [ZMod.val_natCast_of_lt ha.1]
    · rw [← eMod_intCast]; congr 1; simp
  · rw [sum_coprime_zmod g]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [g, quatTerm]; congr 2; rw [← ZMod.inv_coe_unit]

/-- General Chinese Remainder Theorem multiplicativity for `quatKloostermanSum`. -/
theorem quatKloostermanSum_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum (q₁ * q₂) D h m u =
      quatKloostermanSum q₁ D
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ) ^ 2) *
      quatKloostermanSum q₂ D
        (fun j ↦ h j * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ) ^ 2) := by
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  set c₁N : ℕ := ZMod.val ((q₂ : ZMod q₁)⁻¹); set c₂N : ℕ := ZMod.val ((q₁ : ZMod q₂)⁻¹)
  have hinv_cop : ∀ {a b : ℕ} [NeZero a], Nat.Coprime b a →
      Nat.Coprime (ZMod.val ((b : ZMod a)⁻¹)) a := fun {a b} _ hc ↦
    (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [ZMod.natCast_zmod_val]
      exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod a), by
        rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]⟩)
  rw [quatKloostermanSum_eq_sum_units, quatKloostermanSum_eq_sum_units,
    quatKloostermanSum_eq_sum_units]
  let eUnits : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  let uq2 : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let uq1 : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  let eShift : (ZMod q₁)ˣ × (ZMod q₂)ˣ ≃ (ZMod (q₁ * q₂))ˣ :=
    (Equiv.prodCongr (Equiv.mulLeft uq2) (Equiv.mulLeft uq1)).trans eUnits.symm.toEquiv
  rw [← Equiv.sum_comp eShift, Fintype.sum_prod_type]
  have hhalf_g : ∀ {a b : ℕ} [NeZero a] (hc : Nat.Coprime b a) (x : (ZMod a)ˣ)
      (A_val : ℕ) (hA : (A_val : ZMod a) = (b : ZMod a) * (x : ZMod a)) (j : Fin 4),
      quadGaussSum a (quatSign j * (A_val : ℤ) * (D j : ℤ) ^ 2 * (b : ℤ)) (h j) =
      quadGaussSum a (quatSign j * (ZMod.val (x : ZMod a) : ℤ) * (D j : ℤ) ^ 2)
        (h j * (ZMod.val ((b : ZMod a)⁻¹) : ℤ)) := by
    intro a b _ hc x A_val hA j
    rw [← quadGaussSum_mul_sq_of_coprime (hinv_cop hc)]
    apply quadGaussSum_congr_mod _ (by simp)
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hbc : (b : ZMod a) * ((ZMod.val ((b : ZMod a)⁻¹) : ℕ) : ZMod a) = 1 := by
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    push_cast; rw [hA, ZMod.natCast_zmod_val]
    calc (quatSign j : ZMod a) * (x : ZMod a) * (D j : ZMod a) ^ 2
        = (quatSign j : ZMod a) * (x : ZMod a) * (D j : ZMod a) ^ 2 *
            ((b : ZMod a) * ((ZMod.val ((b : ZMod a)⁻¹) : ℕ) : ZMod a)) ^ 2 := by
          rw [hbc, one_pow, mul_one]
      _ = _ := by ring
  have hhalf_e : ∀ {a b : ℕ} [NeZero a] (hc : Nat.Coprime b a) (x : (ZMod a)ˣ),
      (b : ZMod a)⁻¹ * (-(m : ZMod a) * ((ZMod.unitOfCoprime b hc * x : (ZMod a)ˣ) : ZMod a) +
        (u : ZMod a) * (((ZMod.unitOfCoprime b hc * x)⁻¹ : (ZMod a)ˣ) : ZMod a)) =
      -(m : ZMod a) * (x : ZMod a) +
        ((u * (ZMod.val ((b : ZMod a)⁻¹) : ℤ) ^ 2 : ℤ) : ZMod a) *
          ((x⁻¹ : (ZMod a)ˣ) : ZMod a) := by
    intro a b _ hc x
    have hub_inv : (((ZMod.unitOfCoprime b hc)⁻¹ : (ZMod a)ˣ) : ZMod a) = (b : ZMod a)⁻¹ := by
      rw [← ZMod.inv_coe_unit]; simp
    have h1 : (b : ZMod a)⁻¹ * (b : ZMod a) = 1 := by
      rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    simp only [Units.val_mul, mul_inv_rev, ZMod.coe_unitOfCoprime, hub_inv,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination -(m : ZMod a) * (x : ZMod a) * h1
  have hterm : ∀ a₁ a₂, quatTerm (q₁ * q₂) D h m u (eShift (a₁, a₂)) =
      quatTerm q₁ D (fun j ↦ h j * (c₁N : ℤ)) m (u * (c₁N : ℤ) ^ 2) a₁ *
      quatTerm q₂ D (fun j ↦ h j * (c₂N : ℤ)) m (u * (c₂N : ℤ) ^ 2) a₂ := by
    intro a₁ a₂
    set A : (ZMod (q₁ * q₂))ˣ := eShift (a₁, a₂)
    have heA : eUnits A = (uq2 * a₁, uq1 * a₂) := eUnits.apply_symm_apply _
    have heAi : eUnits A⁻¹ = ((uq2 * a₁)⁻¹, (uq1 * a₂)⁻¹) := by rw [map_inv, heA]; rfl
    have hA1 : ZMod.cast (A : ZMod (q₁ * q₂)) = ((uq2 * a₁ : (ZMod q₁)ˣ) : ZMod q₁) := by
      rw [← chineseRemainder_fst hcop]; exact congrArg (fun p ↦ (p.1 : ZMod q₁)) heA
    have hA2 : ZMod.cast (A : ZMod (q₁ * q₂)) = ((uq1 * a₂ : (ZMod q₂)ˣ) : ZMod q₂) := by
      rw [← chineseRemainder_snd hcop]; exact congrArg (fun p ↦ (p.2 : ZMod q₂)) heA
    have hAi1 : ZMod.cast ((A⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) =
        (((uq2 * a₁)⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := by
      rw [← chineseRemainder_fst hcop]; exact congrArg (fun p ↦ (p.1 : ZMod q₁)) heAi
    have hAi2 : ZMod.cast ((A⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) =
        (((uq1 * a₂)⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
      rw [← chineseRemainder_snd hcop]; exact congrArg (fun p ↦ (p.2 : ZMod q₂)) heAi
    have hval1 : ((ZMod.val (A : ZMod (q₁ * q₂)) : ℕ) : ZMod q₁) = (q₂ : ZMod q₁) * a₁ := by
      rw [← ZMod.cast_natCast (dvd_mul_right q₁ q₂), ZMod.natCast_zmod_val, hA1]; simp [uq2]
    have hval2 : ((ZMod.val (A : ZMod (q₁ * q₂)) : ℕ) : ZMod q₂) = (q₁ : ZMod q₂) * a₂ := by
      rw [← ZMod.cast_natCast (dvd_mul_left q₂ q₁), ZMod.natCast_zmod_val, hA2]; simp [uq1]
    have hgauss : ∀ j : Fin 4,
        quadGaussSum (q₁ * q₂) (quatSign j * (ZMod.val (A : ZMod (q₁ * q₂)) : ℤ) * (D j : ℤ) ^ 2)
          (h j) =
        quadGaussSum q₁ (quatSign j * (ZMod.val (a₁ : ZMod q₁) : ℤ) * (D j : ℤ) ^ 2)
          (h j * (c₁N : ℤ)) *
        quadGaussSum q₂ (quatSign j * (ZMod.val (a₂ : ZMod q₂) : ℤ) * (D j : ℤ) ^ 2)
          (h j * (c₂N : ℤ)) := fun j ↦ by
      rw [quadGaussSum_mul_of_coprime hq₁ hq₂ hcop, hhalf_g hcop.symm a₁ _ hval1 j,
        hhalf_g hcop a₂ _ hval2 j]
    have hexp : eMod (q₁ * q₂) (-(m : ZMod (q₁ * q₂)) * (A : ZMod (q₁ * q₂)) +
        (u : ZMod (q₁ * q₂)) * ((A⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) =
        eMod q₁ (-(m : ZMod q₁) * (a₁ : ZMod q₁) +
          ((u * (c₁N : ℤ) ^ 2 : ℤ) : ZMod q₁) * ((a₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) *
        eMod q₂ (-(m : ZMod q₂) * (a₂ : ZMod q₂) +
          ((u * (c₂N : ℤ) ^ 2 : ℤ) : ZMod q₂) * ((a₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) := by
      rw [eMod_mul_of_coprime hcop]; congr 1
      · congr 1
        rw [show ZMod.cast (-(m : ZMod (q₁ * q₂)) * (A : ZMod (q₁ * q₂)) +
            (u : ZMod (q₁ * q₂)) * ((A⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) =
            -(m : ZMod q₁) * ((uq2 * a₁ : (ZMod q₁)ˣ) : ZMod q₁) +
            (u : ZMod q₁) * (((uq2 * a₁)⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) by
          change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) _ = _
          simp only [map_add, map_mul, map_neg, map_intCast, ZMod.castHom_apply, hA1, hAi1]]
        exact hhalf_e hcop.symm a₁
      · congr 1
        rw [show ZMod.cast (-(m : ZMod (q₁ * q₂)) * (A : ZMod (q₁ * q₂)) +
            (u : ZMod (q₁ * q₂)) * ((A⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) =
            -(m : ZMod q₂) * ((uq1 * a₂ : (ZMod q₂)ˣ) : ZMod q₂) +
            (u : ZMod q₂) * (((uq1 * a₂)⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) by
          change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) _ = _
          simp only [map_add, map_mul, map_neg, map_intCast, ZMod.castHom_apply, hA2, hAi2]]
        exact hhalf_e hcop a₂
    dsimp only [quatTerm]; simp_rw [hgauss, Finset.prod_mul_distrib, hexp]; ring
  trans (∑ a₁ : (ZMod q₁)ˣ, ∑ a₂ : (ZMod q₂)ˣ,
      quatTerm q₁ D (fun j ↦ h j * (c₁N : ℤ)) m (u * (c₁N : ℤ) ^ 2) a₁ *
      quatTerm q₂ D (fun j ↦ h j * (c₂N : ℤ)) m (u * (c₂N : ℤ) ^ 2) a₂)
  · exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ hterm a₁ a₂
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact multiplicativity of `quatKloostermanSum` at `h = 0` and `u = 0`. -/
theorem quatKloostermanSum_zero_h_zero_u_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁)
    (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) (D : Fin 4 → ℕ) (m : ℤ) :
    quatKloostermanSum (q₁ * q₂) D 0 m 0 =
      quatKloostermanSum q₁ D 0 m 0 * quatKloostermanSum q₂ D 0 m 0 := by
  have h := quatKloostermanSum_mul_of_coprime hq₁ hq₂ hcop D 0 m 0
  have hzero : (fun _ : Fin 4 ↦ (0 : ℤ)) = (0 : Fin 4 → ℤ) := rfl
  simpa [hzero] using h

/-! ### 3. Uniform Prime-Power and Global Kloosterman Bounds -/

private theorem finset_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (x : ℝ) :
    (∏ i ∈ s, f i) ^ x = ∏ i ∈ s, (f i) ^ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem finset_prod_addCharZMod {ι : Type*} (s : Finset ι) (q : ℕ) (f : ι → ℤ) :
    (∏ i ∈ s, addCharZMod q (f i)) = addCharZMod q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, addCharZMod_add]

private theorem exists_max_pow_dvd {p : ℕ} (r : ℕ) (A B : ℤ) :
    ∃ (t : ℕ) (A' B' : ℤ), t ≤ r ∧
      A = ((p ^ t : ℕ) : ℤ) * A' ∧ B = ((p ^ t : ℕ) : ℤ) * B' ∧
      (t < r → ¬ ((p : ℤ) ∣ A' ∧ (p : ℤ) ∣ B')) := by
  induction r generalizing A B with
  | zero => exact ⟨0, A, B, le_refl 0, by simp, by simp, fun h ↦ absurd h (by omega)⟩
  | succ r ih =>
    by_cases hdiv : (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B
    · rcases hdiv with ⟨⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := ih A₁ B₁
      refine ⟨t + 1, A', B', by omega, ?_, ?_, fun hlt ↦ hmax (by omega)⟩
      · rw [pow_succ', Nat.cast_mul, mul_assoc, ← hA']
      · rw [pow_succ', Nat.cast_mul, mul_assoc, ← hB']
    · exact ⟨0, A, B, Nat.zero_le _, by simp, by simp, fun _ ↦ hdiv⟩

private theorem gcd_mul_of_coprime {q₁ q₂ n : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    Nat.gcd (q₁ * q₂) n = Nat.gcd q₁ n * Nat.gcd q₂ n := by
  have hcg : Nat.Coprime (Nat.gcd q₁ n) (Nat.gcd q₂ n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_left _ _)) (hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _)
      (Nat.gcd_dvd_right _ _)))
  rcases Nat.dvd_mul.mp (Nat.gcd_dvd_left (q₁ * q₂) n) with ⟨k, l, hk, hl, hkl⟩
  have hgn : k * l ∣ n := by rw [hkl]; exact Nat.gcd_dvd_right (q₁ * q₂) n
  rw [← hkl]
  exact mul_dvd_mul (Nat.dvd_gcd hk (dvd_of_mul_right_dvd hgn))
    (Nat.dvd_gcd hl (dvd_of_mul_left_dvd hgn))

private theorem quatKloostermanSum_eq_sum_units_eMod {q : ℕ} [NeZero q] (D : Fin 4 → ℕ)
    (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum q D h m u =
      ∑ a : (ZMod q)ˣ,
        (∏ j : Fin 4, quadGaussSum q
          (quatSign j * (ZMod.val (a : ZMod q) : ℤ) * (D j : ℤ) ^ 2) (h j)) *
        eMod q (((-m : ℤ) : ZMod q) * (a : ZMod q) +
          (u : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  rw [quatKloostermanSum_eq_sum_units]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [quatTerm]; congr 2; push_cast; ring

private theorem twistedKloosterman_eq_eMod_local {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ → ℂ)
    (A B : ℤ) :
    twistedKloosterman q χ A B =
      ∑ a : (ZMod q)ˣ,
        χ a * eMod q ((A : ZMod q) * (a : ZMod q) +
          (B : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  rw [twistedKloosterman_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [← eMod_intCast]; congr 1
  push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Uniform prime-power bound for `quatKloostermanSum` with squarefree `D j`. -/
theorem norm_quatKloostermanSum_prime_pow_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {D : Fin 4 → ℕ} (hD : ∀ j, Squarefree (D j)) (h : Fin 4 → ℤ) (m u : ℤ) :
    ‖quatKloostermanSum (p ^ r) D h m u‖ ≤
      (if p = 2 then (2 ^ 12 : ℝ) else 4) *
        (∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
        ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
        ((Nat.gcd (p ^ r) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨ne_of_gt hpr_pos⟩
  set G_prod : ℝ := ∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
  set M_gcd : ℝ := ((Nat.gcd (p ^ r) m.natAbs : ℕ) : ℝ)
  have hG_ge1 : 1 ≤ G_prod := finset_one_le_prod fun j _ ↦
    Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_left _ hpr_pos) (by norm_num)
  have hM_ge1 : 1 ≤ M_gcd ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by dsimp only [M_gcd]; exact_mod_cast Nat.gcd_pos_of_pos_left _ hpr_pos)
      (by norm_num)
  have hpr_ge1 : (1 : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by exact_mod_cast hpr_pos
  have hG_nonneg : 0 ≤ G_prod := by linarith
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    by_cases hr8 : r ≤ 8
    · rw [quatKloostermanSum_eq_sum_units_eMod]
      have hterm_le : ∀ a : (ZMod (2 ^ r))ˣ,
          ‖(∏ j : Fin 4, quadGaussSum (2 ^ r)
            (quatSign j * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)) *
            eMod (2 ^ r) (((-m : ℤ) : ZMod (2 ^ r)) * (a : ZMod (2 ^ r)) +
              (u : ZMod (2 ^ r)) * ((a⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)))‖ ≤
          4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod := fun a ↦ by
        rw [norm_mul, eMod, norm_addCharZMod, mul_one, norm_prod]
        have hj : ∀ j : Fin 4,
            ‖quadGaussSum (2 ^ r)
              (quatSign j * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)‖ ≤
            Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              ((Nat.gcd (2 ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := fun j ↦ by
          have hq := norm_quadGaussSum_le (Nat.one_le_pow r 2 (by decide))
            (quatSign j * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)
          have hε1 : (quatSign j).natAbs = 1 := quatSign_natAbs j
          have hcop_a : Nat.Coprime (2 ^ r) (ZMod.val (a : ZMod (2 ^ r))) :=
            ((ZMod.isUnit_iff_coprime _ _).mp
              (by rw [ZMod.natCast_zmod_val]; exact a.isUnit)).symm
          have hgcd_eq : Nat.gcd (2 ^ r)
              (quatSign j * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (D j : ℤ) ^ 2).natAbs =
              Nat.gcd (2 ^ r) ((D j) ^ 2) := by
            rw [Int.natAbs_mul, Int.natAbs_mul, hε1, one_mul, Int.natAbs_natCast, Int.natAbs_pow,
              Int.natAbs_natCast, Nat.gcd_comm, hcop_a.symm.gcd_mul_left_cancel _, Nat.gcd_comm]
          rw [hgcd_eq] at hq
          calc _ ≤ Real.sqrt (2 * ((2 ^ r : ℕ) : ℝ) * ((Nat.gcd (2 ^ r) ((D j) ^ 2) : ℕ) : ℝ)) :=
                hq
            _ = Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                  ((Nat.gcd (2 ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                  Real.sqrt_eq_rpow ((2 ^ r : ℕ) : ℝ),
                  Real.sqrt_eq_rpow ((Nat.gcd (2 ^ r) ((D j) ^ 2) : ℕ) : ℝ)]
        calc ∏ j : Fin 4, _
            ≤ ∏ j : Fin 4, (Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((Nat.gcd (2 ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
              finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hj j)
          _ = (Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 * G_prod := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = 4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod := by
              rw [mul_pow, show (Real.sqrt 2) ^ 4 = 4 by
                  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                  calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
                    _ = 4 := by rw [h2]; norm_num,
                ← Real.rpow_natCast (((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) 4,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 ^ r : ℕ)),
                show ((1 : ℝ) / 2) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hsum_le : ‖∑ a : (ZMod (2 ^ r))ˣ,
          (∏ j : Fin 4, quadGaussSum (2 ^ r)
            (quatSign j * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)) *
          eMod (2 ^ r) (((-m : ℤ) : ZMod (2 ^ r)) * (a : ZMod (2 ^ r)) +
            (u : ZMod (2 ^ r)) * ((a⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)))‖ ≤
          ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod) := by
        calc ‖∑ a : (ZMod (2 ^ r))ˣ, _‖
            ≤ ∑ a : (ZMod (2 ^ r))ˣ, _ := norm_sum_le _ _
          _ ≤ ∑ _a : (ZMod (2 ^ r))ˣ, (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod) :=
              Finset.sum_le_sum fun a _ ↦ hterm_le a
          _ = (Fintype.card (ZMod (2 ^ r))ˣ : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod) := by
              gcongr; rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le _
      have hpow_le : ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ)) ≤
          (2 ^ 12 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
        have hq3 : ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) =
            ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
          rw [← Real.rpow_add (by exact_mod_cast hpr_pos : (0 : ℝ) < (2 ^ r : ℕ)),
            show (1 : ℝ) / 4 + 11 / 4 = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        have hq14 : ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 ^ 8 : ℝ) := by
          calc ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
              ≤ ((2 ^ r : ℕ) : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hpr_ge1 (by norm_num)
            _ = ((2 ^ r : ℕ) : ℝ) := Real.rpow_one _
            _ ≤ (2 ^ 8 : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) hr8
        calc ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ))
            = 4 * (((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ)) := by ring
          _ = 4 * (((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4)) := by
              rw [hq3]
          _ ≤ 4 * ((2 ^ 8 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4)) := by gcongr
          _ ≤ (2 ^ 12 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
              have : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by positivity
              nlinarith
      calc ‖∑ a : (ZMod (2 ^ r))ˣ, _‖
          ≤ ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod) := hsum_le
        _ = (((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ))) * G_prod := by ring
        _ ≤ ((2 ^ 12 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4)) * G_prod := by gcongr
        _ = (2 ^ 12 : ℝ) * G_prod * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * 1 := by ring
        _ ≤ (2 ^ 12 : ℝ) * G_prod * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
              M_gcd ^ ((1 : ℝ) / 4) := by gcongr
    · have hr9 : 9 ≤ r := by omega
      choose f w hf hG using fun j : Fin 4 ↦
        quadGaussSum_two_pow_complete_sq hr9 (quatSign_sq j) (hD j) (h j)
      set M : ℝ := 4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod
      have hM_pos : 0 < M := by positivity
      set F : ZMod 8 → ℂ := fun v ↦ ∏ j : Fin 4, f j v
      have hF_le : ∀ v : ZMod 8, ‖F v‖ ≤ M := fun v ↦ by
        dsimp only [F]; rw [norm_prod]
        calc ∏ j : Fin 4, ‖f j v‖
            ≤ ∏ j : Fin 4, (Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((Nat.gcd (2 ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
              finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hf j v)
          _ = (Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 * G_prod := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = M := by
              dsimp only [M]; rw [mul_pow, show (Real.sqrt 2) ^ 4 = 4 by
                  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                  calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
                    _ = 4 := by rw [h2]; norm_num,
                ← Real.rpow_natCast (((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) 4,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 ^ r : ℕ)),
                show ((1 : ℝ) / 2) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      set χ : (ZMod (2 ^ r))ˣ → ℂ := fun a ↦ F (ZMod.cast (a : ZMod (2 ^ r))) / (M : ℂ)
      have hχ_norm : ∀ a, ‖χ a‖ ≤ 1 := fun a ↦ by
        dsimp only [χ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]
        exact (div_le_one hM_pos).mpr (hF_le _)
      set A : ℤ := -m
      set B : ℤ := u + ∑ j : Fin 4, w j
      have hK_eq : quatKloostermanSum (2 ^ r) D h m u =
          (M : ℂ) * twistedKloosterman (2 ^ r) χ A B := by
        rw [quatKloostermanSum_eq_sum_units_eMod, twistedKloosterman_eq_eMod_local, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hprod_eq : (∏ j : Fin 4, quadGaussSum (2 ^ r)
            (quatSign j * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)) =
            F (ZMod.cast (a : ZMod (2 ^ r))) *
              eMod (2 ^ r) (((∑ j : Fin 4, w j : ℤ) : ZMod (2 ^ r)) *
                ((a⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r))) := by
          simp_rw [hG]; rw [Finset.prod_mul_distrib]; congr 1
          rw [finset_prod_addCharZMod, ← Finset.sum_mul, ← eMod_intCast]; congr 1
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hprod_eq, mul_assoc, ← eMod_add]
        have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM_pos)
        dsimp only [χ, A, B]
        rw [← mul_assoc, mul_div_cancel₀ _ hMne]; congr 2
        push_cast; ring
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := exists_max_pow_dvd (p := 2) r A B
      have h2t_le_M : ((2 ^ t : ℕ) : ℝ) ≤ M_gcd := by
        have h2t_m : 2 ^ t ∣ m.natAbs := by
          have : ((2 ^ t : ℕ) : ℤ) ∣ m := ⟨-A', by linarith [hA']⟩
          exact Int.natCast_dvd.mp this
        dsimp only [M_gcd]
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpr_pos)
          (Nat.dvd_gcd (Nat.pow_dvd_pow 2 ht) h2t_m)
      obtain ⟨s, hst⟩ : ∃ s, s + t = r := ⟨r - t, Nat.sub_add_cancel ht⟩
      have hK_bound : ‖twistedKloosterman (2 ^ r) χ A B‖ ≤
          64 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        by_cases hs6 : s ≤ 6
        · calc ‖twistedKloosterman (2 ^ r) χ A B‖
              ≤ ((2 ^ r : ℕ) : ℝ) := norm_twistedKloosterman_le_card χ hχ_norm A B
            _ = ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
                  ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [← hst, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
                  ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_natCast (2 : ℝ) (s + t),
                  ← Real.rpow_natCast (2 : ℝ) t,
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
                  ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
                congr 1; push_cast; ring
            _ ≤ 64 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                gcongr
                calc ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
                    ≤ ((2 ^ s : ℕ) : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le
                        (by exact_mod_cast Nat.one_le_pow s 2 (by decide)) (by norm_num)
                  _ = ((2 ^ s : ℕ) : ℝ) := Real.rpow_one _
                  _ ≤ 64 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs6
        · have hs7 : 7 ≤ s := by omega
          have hs_pos : 1 ≤ s := by omega
          have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by decide)⟩
          have : NeZero (2 ^ (s + t)) := hst ▸ (inferInstance : NeZero (2 ^ r))
          let χs : (ZMod (2 ^ s))ˣ → ℂ := fun a ↦ F (ZMod.cast (a : ZMod (2 ^ s))) / (M : ℂ)
          have hχs_norm : ∀ a, ‖χs a‖ ≤ 1 := fun a ↦ by
            dsimp only [χs]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]
            exact (div_le_one hM_pos).mpr (hF_le _)
          have hχs_mod : ∀ a b : (ZMod (2 ^ s))ˣ,
              (ZMod.cast (a : ZMod (2 ^ s)) : ZMod (2 ^ (s - s / 2))) =
                (ZMod.cast (b : ZMod (2 ^ s)) : ZMod (2 ^ (s - s / 2))) → χs a = χs b := by
            intro a b hab
            dsimp only [χs]; congr 2
            have hd1 : 8 ∣ 2 ^ (s - s / 2) := show 2 ^ 3 ∣ 2 ^ (s - s / 2) from
              Nat.pow_dvd_pow 2 (by omega)
            have hd2 : 2 ^ (s - s / 2) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
            change ZMod.castHom (dvd_trans hd1 hd2) (ZMod 8) (a : ZMod (2 ^ s)) =
              ZMod.castHom (dvd_trans hd1 hd2) (ZMod 8) (b : ZMod (2 ^ s))
            rw [← ZMod.castHom_comp hd1 hd2, RingHom.comp_apply, RingHom.comp_apply]
            exact congrArg (ZMod.castHom hd1 (ZMod 8)) hab
          have hK_fac : ‖twistedKloosterman (2 ^ r) χ A B‖ =
              ((2 ^ t : ℕ) : ℝ) * ‖twistedKloosterman (2 ^ s) χs A' B'‖ := by
            let χst : (ZMod (2 ^ (s + t)))ˣ → ℂ :=
              fun a ↦ F (ZMod.cast (a : ZMod (2 ^ (s + t)))) / (M : ℂ)
            have hχ_pull : ∀ a : (ZMod (2 ^ (s + t)))ˣ,
                χst a = χs (Units.map (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right s t))
                  (ZMod (2 ^ s))).toMonoidHom a) := fun a ↦ by
              dsimp only [χst, χs]; congr 2
              have hd1 : 8 ∣ 2 ^ s := show 2 ^ 3 ∣ 2 ^ s from Nat.pow_dvd_pow 2 (by omega)
              have hd2 : 2 ^ s ∣ 2 ^ (s + t) := Nat.pow_dvd_pow 2 (Nat.le_add_right s t)
              change ZMod.castHom (dvd_trans hd1 hd2) (ZMod 8) (a : ZMod (2 ^ (s + t))) =
                ZMod.castHom hd1 (ZMod 8) (ZMod.castHom hd2 (ZMod (2 ^ s)) (a : ZMod (2 ^ (s + t))))
              rw [← RingHom.comp_apply, ZMod.castHom_comp]
            have hfac := twistedKloosterman_prime_pow_factor Nat.prime_two hs_pos hχ_pull hA' hB'
            have hrew : twistedKloosterman (2 ^ r) χ A B =
                twistedKloosterman (2 ^ (s + t)) χst A B := by cases hst; rfl
            rw [hrew, hfac, norm_mul, Complex.norm_natCast]
          rw [hK_fac]
          have hcop_bd := norm_twistedKloosterman_prime_pow_coprime_le Nat.prime_two
            (by omega : 2 ≤ s) χs hχs_norm (hmax (by omega)) hχs_mod
          calc ((2 ^ t : ℕ) : ℝ) * ‖twistedKloosterman (2 ^ s) χs A' B'‖
              ≤ ((2 ^ t : ℕ) : ℝ) * (4 * ((2 ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
            _ = 4 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [← hst, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
                  ← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_natCast (2 : ℝ) s,
                  ← Real.rpow_natCast (2 : ℝ) (s + t),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  mul_left_comm, mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
                  ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
                congr 2; push_cast; ring
            _ ≤ 64 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                gcongr; norm_num
      rw [hK_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]
      calc M * ‖twistedKloosterman (2 ^ r) χ A B‖
          ≤ M * (64 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
            gcongr
        _ = 256 * G_prod * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
              ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
            dsimp only [M]
            have hq : ((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
                ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
              rw [← Real.rpow_natCast ((2 ^ r : ℕ) : ℝ) 2,
                ← Real.rpow_add (by exact_mod_cast hpr_pos : (0 : ℝ) < (2 ^ r : ℕ))]
              congr 1; norm_num
            linear_combination (256 * G_prod * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * hq
        _ ≤ (2 ^ 12 : ℝ) * G_prod * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
              M_gcd ^ ((1 : ℝ) / 4) := by
            gcongr; norm_num
  · simp only [hp2, ↓reduceIte]
    have hcomp := fun j : Fin 4 ↦
      quadGaussSum_prime_pow_complete_sq_odd (p := p) (r := r) hp2 hr (quatSign_sq j) (hD j) (h j)
    by_cases hzero : ∃ j : Fin 4, ∀ a : (ZMod (p ^ r))ˣ,
        quadGaussSum (p ^ r)
          (quatSign j * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j) = 0
    · rcases hzero with ⟨j₀, hj₀⟩
      rw [quatKloostermanSum_eq_sum_units_eMod]
      have hsum0 : (∑ a : (ZMod (p ^ r))ˣ,
          (∏ j : Fin 4, quadGaussSum (p ^ r)
            (quatSign j * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)) *
          eMod (p ^ r) (((-m : ℤ) : ZMod (p ^ r)) * (a : ZMod (p ^ r)) +
            (u : ZMod (p ^ r)) * ((a⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)))) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (hj₀ a), zero_mul]
      rw [hsum0, norm_zero]; positivity
    · push Not at hzero
      have hnz : ∀ j : Fin 4, ∃ (C : ℂ) (w : ℤ) (e : ℕ),
          ‖C‖ ≤ ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
          ∀ a : (ZMod (p ^ r))ˣ,
            quadGaussSum (p ^ r)
              (quatSign j * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j) =
              C * ((quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ r)) : ZMod p) : ℂ) ^ e) *
                addCharZMod (p ^ r)
                  (w * (ZMod.val ((a⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) : ℤ)) := fun j ↦
        (hcomp j).resolve_left fun hall ↦ by rcases hzero j with ⟨a, ha⟩; exact ha (hall a)
      choose C w e hC hG using hnz
      set Ctot : ℂ := ∏ j : Fin 4, C j
      set E : ℕ := ∑ j : Fin 4, e j
      set A : ℤ := -m
      set B : ℤ := u + ∑ j : Fin 4, w j
      set χ : (ZMod (p ^ r))ˣ → ℂ :=
        fun a ↦ (quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ r)) : ZMod p) : ℂ) ^ E
      have hCtot_le : ‖Ctot‖ ≤ ((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod := by
        dsimp only [Ctot]; rw [norm_prod]
        calc ∏ j : Fin 4, ‖C j‖
            ≤ ∏ j : Fin 4, (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
              finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hC j)
          _ = (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 * G_prod := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod := by
              rw [← Real.rpow_natCast (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) 4,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p ^ r : ℕ)),
                show ((1 : ℝ) / 2) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hq_norm : ∀ x : (ZMod p)ˣ, ‖(quadraticChar (ZMod p) (x : ZMod p) : ℂ)‖ = 1 := fun x ↦ by
        rcases quadraticChar_dichotomy (Units.ne_zero x) with h1 | h1
        · rw [h1]; simp
        · rw [h1]; simp
      have hχ_norm : ∀ a : (ZMod (p ^ r))ˣ, ‖χ a‖ ≤ 1 := fun a ↦ by
        dsimp only [χ]; rw [norm_pow]
        have hu : IsUnit (ZMod.cast (a : ZMod (p ^ r)) : ZMod p) :=
          a.isUnit.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
        have h1 : ‖(quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ r)) : ZMod p) : ℂ)‖ = 1 := by
          simpa using hq_norm hu.unit
        rw [h1, one_pow]
      have hK_eq : quatKloostermanSum (p ^ r) D h m u =
          Ctot * twistedKloosterman (p ^ r) χ A B := by
        rw [quatKloostermanSum_eq_sum_units_eMod, twistedKloosterman_eq_eMod_local, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hprod_eq : (∏ j : Fin 4, quadGaussSum (p ^ r)
            (quatSign j * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * (D j : ℤ) ^ 2) (h j)) =
            Ctot * χ a * eMod (p ^ r) (((∑ j : Fin 4, w j : ℤ) : ZMod (p ^ r)) *
              ((a⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) := by
          simp_rw [hG]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; congr 1
          · congr 1; dsimp only [χ, E]; rw [Finset.prod_pow_eq_pow_sum]
          · rw [finset_prod_addCharZMod, ← Finset.sum_mul, ← eMod_intCast]; congr 1
            push_cast; rw [ZMod.natCast_zmod_val]
        rw [hprod_eq, mul_assoc, mul_assoc, ← eMod_add]; congr 2
        dsimp only [A, B]; congr 1; push_cast; ring
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := exists_max_pow_dvd (p := p) r A B
      have hpt_le_M : ((p ^ t : ℕ) : ℝ) ≤ M_gcd := by
        have hpt_m : p ^ t ∣ m.natAbs := by
          have : ((p ^ t : ℕ) : ℤ) ∣ m := ⟨-A', by linarith [hA']⟩
          exact Int.natCast_dvd.mp this
        dsimp only [M_gcd]
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpr_pos)
          (Nat.dvd_gcd (Nat.pow_dvd_pow p ht) hpt_m)
      obtain ⟨s, hst⟩ : ∃ s, s + t = r := ⟨r - t, Nat.sub_add_cancel ht⟩
      have hK_bound : ‖twistedKloosterman (p ^ r) χ A B‖ ≤
          4 * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        by_cases hs0 : s = 0
        · have htr : t = r := by omega
          subst htr
          calc ‖twistedKloosterman (p ^ t) χ A B‖
              ≤ ((p ^ t : ℕ) : ℝ) := norm_twistedKloosterman_le_card χ hχ_norm A B
            _ = 1 * (((p ^ t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
                rw [one_mul, ← Real.rpow_add (by exact_mod_cast hpr_pos : (0 : ℝ) < (p ^ t : ℕ))]
                norm_num
            _ ≤ 4 * ((p ^ t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [mul_assoc]; gcongr; norm_num
        · have hs_pos : 1 ≤ s := by omega
          have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
          have : NeZero (p ^ (s + t)) := hst ▸ (inferInstance : NeZero (p ^ r))
          let χs : (ZMod (p ^ s))ˣ → ℂ :=
            fun a ↦ (quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ s)) : ZMod p) : ℂ) ^ E
          have hK_fac : ‖twistedKloosterman (p ^ r) χ A B‖ =
              ((p ^ t : ℕ) : ℝ) * ‖twistedKloosterman (p ^ s) χs A' B'‖ := by
            let χst : (ZMod (p ^ (s + t)))ˣ → ℂ :=
              fun a ↦ (quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ (s + t))) : ZMod p) : ℂ) ^ E
            have hχ_pull : ∀ a : (ZMod (p ^ (s + t)))ˣ,
                χst a = χs (Units.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_add_right s t))
                  (ZMod (p ^ s))).toMonoidHom a) := fun a ↦ by
              dsimp only [χst, χs]; congr 3
              have hd1 : p ∣ p ^ s := dvd_pow_self p (by omega)
              have hd2 : p ^ s ∣ p ^ (s + t) := Nat.pow_dvd_pow p (Nat.le_add_right s t)
              change ZMod.castHom (dvd_trans hd1 hd2) (ZMod p) (a : ZMod (p ^ (s + t))) =
                ZMod.castHom hd1 (ZMod p) (ZMod.castHom hd2 (ZMod (p ^ s)) (a : ZMod (p ^ (s + t))))
              rw [← RingHom.comp_apply, ZMod.castHom_comp]
            have hfac := twistedKloosterman_prime_pow_factor hp hs_pos hχ_pull hA' hB'
            have hrew : twistedKloosterman (p ^ r) χ A B =
                twistedKloosterman (p ^ (s + t)) χst A B := by cases hst; rfl
            rw [hrew, hfac, norm_mul, Complex.norm_natCast]
          have hKs_le : ‖twistedKloosterman (p ^ s) χs A' B'‖ ≤
              4 * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
            by_cases hs1 : s = 1
            · subst hs1
              let χ₁ : (ZMod p)ˣ → ℂ := fun a ↦ (quadraticChar (ZMod p) (a : ZMod p) : ℂ) ^ E
              have h1_eq : twistedKloosterman (p ^ 1) χs A' B' = twistedKloosterman p χ₁ A' B' := by
                have hcast : ∀ (n : ℕ) [NeZero n] (hn : n = p),
                    twistedKloosterman n
                      (fun a ↦ (quadraticChar (ZMod p) (ZMod.cast (a : ZMod n) : ZMod p) : ℂ) ^ E)
                      A' B' = twistedKloosterman p χ₁ A' B' := by
                  intro n _ hn; subst hn
                  rw [twistedKloosterman_def, twistedKloosterman_def]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  dsimp only [χ₁]; rw [ZMod.cast_id]
                exact hcast (p ^ 1) (pow_one p)
              rw [h1_eq, pow_one]
              have hχ₁_mul : ∀ x y : (ZMod p)ˣ, χ₁ (x * y) = χ₁ x * χ₁ y := fun x y ↦ by
                dsimp only [χ₁]; rw [Units.val_mul, map_mul, Int.cast_mul, mul_pow]
              have hχ₁_norm : ∀ x : (ZMod p)ˣ, ‖χ₁ x‖ = 1 := fun x ↦ by
                dsimp only [χ₁]; rw [norm_pow, hq_norm x, one_pow]
              have hχ₁_inv : ∀ x : (ZMod p)ˣ, χ₁ x⁻¹ = χ₁ x := fun x ↦ by
                dsimp only [χ₁]; congr 2
                have hmul : quadraticChar (ZMod p) (x : ZMod p) *
                    quadraticChar (ZMod p) ((x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
                  rw [← map_mul]; change quadraticChar (ZMod p) ((x * x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
                  simp
                rcases quadraticChar_dichotomy (Units.ne_zero x) with h1 | h1 <;> nlinarith
              have hχ₁_sum : ∀ c : (ZMod p)ˣ,
                  ‖∑ a : (ZMod p)ˣ,
                    χ₁ a * addCharZMod p
                      ((ZMod.val (c : ZMod p) : ℤ) * (ZMod.val (a : ZMod p) : ℤ))‖ ≤
                    Real.sqrt (p : ℝ) := fun c ↦ by
                have hrew_e : ∑ a : (ZMod p)ˣ,
                    χ₁ a * addCharZMod p
                      ((ZMod.val (c : ZMod p) : ℤ) * (ZMod.val (a : ZMod p) : ℤ)) =
                    ∑ a : (ZMod p)ˣ, χ₁ a * eMod p ((c : ZMod p) * (a : ZMod p)) :=
                  Finset.sum_congr rfl fun a _ ↦ by
                    congr 1; rw [← eMod_intCast]; congr 1; push_cast
                    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                rw [hrew_e]
                rcases Nat.mod_two_eq_zero_or_one E with hE | hE
                · have hχ1 : ∀ a : (ZMod p)ˣ, χ₁ a = 1 := fun a ↦ by
                    dsimp only [χ₁]
                    rcases quadraticChar_dichotomy (Units.ne_zero a) with h1 | h1
                    · rw [h1, Int.cast_one, one_pow]
                    · rw [h1, Int.cast_neg, Int.cast_one]
                      rw [show E = 2 * (E / 2) by omega, pow_mul]; norm_num
                  have hsum_eq : ∑ a : (ZMod p)ˣ, χ₁ a * eMod p ((c : ZMod p) * (a : ZMod p)) =
                      -1 := by
                    simp_rw [hχ1, one_mul]
                    have h0 : ∑ x : ZMod p, eMod p ((c : ZMod p) * x) = 0 := by
                      rw [sum_eMod_mul]; simp [Units.ne_zero c]
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), mul_zero,
                      show eMod p 0 = 1 by simp [eMod]] at h0
                    have hbij : ∑ a : (ZMod p)ˣ, eMod p ((c : ZMod p) * (a : ZMod p)) =
                        ∑ x ∈ Finset.univ.erase (0 : ZMod p), eMod p ((c : ZMod p) * x) :=
                      Finset.sum_bij (fun a _ ↦ (a : ZMod p))
                        (fun a _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero a, Finset.mem_univ _⟩)
                        (fun _ _ _ _ h ↦ Units.ext h)
                        (fun y hy ↦
                          ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
                        (fun _ _ ↦ rfl)
                    rw [hbij]; linear_combination h0
                  rw [hsum_eq, norm_neg, norm_one]
                  exact Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
                · have hχq : ∀ a : (ZMod p)ˣ, χ₁ a = (quadraticChar (ZMod p) (a : ZMod p) : ℂ) :=
                    fun a ↦ by
                      dsimp only [χ₁]
                      rcases quadraticChar_dichotomy (Units.ne_zero a) with h1 | h1
                      · rw [h1, Int.cast_one, one_pow]
                      · rw [h1, Int.cast_neg, Int.cast_one, show E = 2 * (E / 2) + 1 by omega,
                          pow_succ, pow_mul]; norm_num
                  have hc_ndvd : ¬ (p : ℤ) ∣ (ZMod.val (c : ZMod p) : ℤ) := fun hd ↦ by
                    have h0 : (c : ZMod p) = 0 := by
                      rw [← ZMod.natCast_zmod_val (c : ZMod p), ZMod.natCast_eq_zero_iff]
                      exact Int.ofNat_dvd.mp hd
                    exact Units.ne_zero c h0
                  have hsum_eq : ∑ a : (ZMod p)ˣ, χ₁ a * eMod p ((c : ZMod p) * (a : ZMod p)) =
                      quadGaussSum p (ZMod.val (c : ZMod p) : ℤ) 0 := by
                    rw [quadGaussSum_prime_eq_sum_quadChar hp2 _ hc_ndvd]
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    rw [hχq a]; congr 1
                    rw [← eMod_intCast]; congr 1; push_cast
                    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                  rw [hsum_eq]
                  have hsq := quadGaussSum_zero_linear_prime_pow hp hp2 hc_ndvd (r := 1)
                  rw [pow_one] at hsq
                  exact le_of_eq
                    (((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm)
              calc ‖twistedKloosterman p χ₁ A' B'‖
                  ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) :=
                    norm_twistedKloosterman_prime_le χ₁ hχ₁_mul hχ₁_norm hχ₁_inv hχ₁_sum
                      (hmax (by omega))
                _ ≤ 4 * (p : ℝ) ^ ((3 : ℝ) / 4) := by gcongr; norm_num
            · have hs2 : 2 ≤ s := by omega
              have hχs_norm : ∀ a : (ZMod (p ^ s))ˣ, ‖χs a‖ ≤ 1 := fun a ↦ by
                dsimp only [χs]; rw [norm_pow]
                have hu : IsUnit (ZMod.cast (a : ZMod (p ^ s)) : ZMod p) :=
                  a.isUnit.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
                have h1 : ‖(quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ s)) : ZMod p) : ℂ)‖ =
                    1 := by simpa using hq_norm hu.unit
                rw [h1, one_pow]
              have hχs_mod : ∀ a b : (ZMod (p ^ s))ˣ,
                  (ZMod.cast (a : ZMod (p ^ s)) : ZMod (p ^ (s - s / 2))) =
                    (ZMod.cast (b : ZMod (p ^ s)) : ZMod (p ^ (s - s / 2))) → χs a = χs b := by
                intro a b hab
                dsimp only [χs]; congr 3
                have hd1 : p ∣ p ^ (s - s / 2) := dvd_pow_self p (by omega)
                have hd2 : p ^ (s - s / 2) ∣ p ^ s := Nat.pow_dvd_pow p (by omega)
                change ZMod.castHom (dvd_trans hd1 hd2) (ZMod p) (a : ZMod (p ^ s)) =
                  ZMod.castHom (dvd_trans hd1 hd2) (ZMod p) (b : ZMod (p ^ s))
                rw [← ZMod.castHom_comp hd1 hd2, RingHom.comp_apply, RingHom.comp_apply]
                exact congrArg (ZMod.castHom hd1 (ZMod p)) hab
              exact norm_twistedKloosterman_prime_pow_coprime_le hp hs2 χs hχs_norm
                (hmax (by omega)) hχs_mod
          rw [hK_fac]
          calc ((p ^ t : ℕ) : ℝ) * ‖twistedKloosterman (p ^ s) χs A' B'‖
              ≤ ((p ^ t : ℕ) : ℝ) * (4 * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
            _ = 4 * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [← hst, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
                  ← Real.rpow_natCast (p : ℝ) t, ← Real.rpow_natCast (p : ℝ) s,
                  ← Real.rpow_natCast (p : ℝ) (s + t),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
                  mul_left_comm, mul_assoc,
                  ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p),
                  ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
                congr 2; push_cast; ring
      rw [hK_eq, norm_mul]
      calc ‖Ctot‖ * ‖twistedKloosterman (p ^ r) χ A B‖
          ≤ (((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * G_prod) *
              (4 * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hCtot_le hK_bound (norm_nonneg _) (by positivity)
        _ = 4 * G_prod * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
              ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
            have hq : ((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
                ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
              rw [← Real.rpow_natCast ((p ^ r : ℕ) : ℝ) 2,
                ← Real.rpow_add (by exact_mod_cast hpr_pos : (0 : ℝ) < (p ^ r : ℕ))]
              congr 1; norm_num
            linear_combination (4 * G_prod * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * hq
        _ ≤ 4 * G_prod * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * M_gcd ^ ((1 : ℝ) / 4) := by gcongr

private theorem norm_quatKloostermanSum_primeFactors_le {D : Fin 4 → ℕ}
    (hD : ∀ j, Squarefree (D j)) :
    ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin 4 → ℤ) (m u : ℤ),
      ‖quatKloostermanSum q D h m u‖ ≤
        (∏ p ∈ q.primeFactors, (if p = 2 then (2 ^ 12 : ℝ) else 4)) *
        (∏ j : Fin 4, ((Nat.gcd q ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
        (q : ℝ) ^ ((11 : ℝ) / 4) *
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq h m u
    by_cases hq1 : q = 1
    · subst hq1; simp
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      set r := q.factorization p
      have hr : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
      set q₁ := p ^ r
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      set q₂ := q / q₁
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow r p hp.pos
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) (by omega)
      have hcop : Nat.Coprime q₁ q₂ := by
        have hnot : ¬ p ∣ q₂ := fun hd ↦ by
          have hpow : p ^ (r + 1) ∣ q := by
            rw [hq_eq, pow_succ]; exact mul_dvd_mul_left (p ^ r) hd
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left r
      have hq₂_lt : q₂ < q := by
        have h1 : 1 < q₁ := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hpf : q.primeFactors = insert p q₂.primeFactors := by
        rw [hq_eq, Nat.primeFactors_mul (by omega) (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not_mem : p ∉ q₂.primeFactors := fun hm ↦ by
        have hpd : p ∣ q₂ := Nat.dvd_of_mem_primeFactors hm
        have hpow : p ^ (r + 1) ∣ q := by
          rw [hq_eq, pow_succ]; exact mul_dvd_mul_left (p ^ r) hpd
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      rw [hq_eq]
      have hfac := quatKloostermanSum_mul_of_coprime hq₁_pos hq₂_pos hcop D h m u
      rw [hfac, norm_mul]
      have h1 := norm_quatKloostermanSum_prime_pow_le hp hr hD
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ)) m
        (u * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ) ^ 2)
      have h2 := ih q₂ hq₂_lt hq₂_pos
        (fun j ↦ h j * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ)) m
        (u * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ) ^ 2)
      have hmul_bd := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      refine hmul_bd.trans (le_of_eq ?_)
      rw [← hq_eq, hpf, Finset.prod_insert hp_not_mem, hq_eq]
      have hG : (∏ j : Fin 4, ((Nat.gcd q₁ ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          (∏ j : Fin 4, ((Nat.gcd q₂ ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) =
          ∏ j : Fin 4, ((Nat.gcd (q₁ * q₂) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [gcd_mul_of_coprime hcop, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      have hQ : ((q₁ : ℝ) ^ ((11 : ℝ) / 4)) * ((q₂ : ℝ) ^ ((11 : ℝ) / 4)) =
          (((q₁ * q₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 4)) := by
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      have hM : (((Nat.gcd q₁ m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
          (((Nat.gcd q₂ m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) =
          (((Nat.gcd (q₁ * q₂) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [gcd_mul_of_coprime hcop, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      rw [← hG, ← hQ, ← hM]; ring

/-- Global bound for `quatKloostermanSum` with squarefree `D j`:
for every `ε > 0`, there exists `C > 0` such that for all `q ≥ 1`, squarefree `D : Fin 4 → ℕ`,
`h : Fin 4 → ℤ`, and `m u : ℤ`,
`‖quatKloostermanSum q D h m u‖ ≤ C * (∏ j, (D j : ℝ) ^ 2) * q^(11/4 + ε) * gcd(q, |m|)^(1/4)`. -/
theorem exists_norm_quatKloostermanSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (D : Fin 4 → ℕ), (∀ j, Squarefree (D j)) →
      ∀ (h : Fin 4 → ℤ) (m u : ℤ),
        ‖quatKloostermanSum q D h m u‖ ≤
          C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) *
            ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ (1 / ε))
  let C : ℝ := (2 ^ 12 : ℝ) * (4 : ℝ) ^ N
  refine ⟨C, by positivity, fun q hq D hD h m u ↦ ?_⟩
  have hpf_le : (∏ p ∈ q.primeFactors, (if p = 2 then (2 ^ 12 : ℝ) else 4)) ≤
      C * (q : ℝ) ^ ε := by
    have hsplit : (∏ p ∈ q.primeFactors, (if p = 2 then (2 ^ 12 : ℝ) else 4)) ≤
        (2 ^ 12 : ℝ) * ∏ p ∈ q.primeFactors, (4 : ℝ) := by
      by_cases h2 : 2 ∈ q.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ (fun _ ↦ (4 : ℝ)) h2]
        simp only [↓reduceIte]
        have hrest : ∏ p ∈ q.primeFactors.erase 2, (if p = 2 then (2 ^ 12 : ℝ) else 4) =
            ∏ p ∈ q.primeFactors.erase 2, (4 : ℝ) :=
          Finset.prod_congr rfl fun p hp ↦
            ite_eq_right_iff.mpr fun hne ↦ absurd hne (Finset.mem_erase.mp hp).1
        rw [hrest]
        have hpos : 0 ≤ ∏ _p ∈ q.primeFactors.erase 2, (4 : ℝ) := by positivity
        nlinarith
      · have hrest : ∏ p ∈ q.primeFactors, (if p = 2 then (2 ^ 12 : ℝ) else 4) =
            ∏ p ∈ q.primeFactors, (4 : ℝ) :=
          Finset.prod_congr rfl fun p hp ↦
            ite_eq_right_iff.mpr fun (heq : p = 2) ↦ absurd (heq ▸ hp) h2
        rw [hrest]
        have hpos : 0 ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) := by positivity
        nlinarith
    have h4_le : ∏ p ∈ q.primeFactors, (4 : ℝ) ≤ (4 : ℝ) ^ N * (q : ℝ) ^ ε := by
      rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p ↦ p < N)]
      have hsmall : ∏ _p ∈ q.primeFactors.filter (fun p ↦ p < N), (4 : ℝ) ≤ (4 : ℝ) ^ N := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card (fun p hp ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans (by simp))
      have hlarge : ∏ _p ∈ q.primeFactors.filter (fun p ↦ ¬ p < N), (4 : ℝ) ≤ (q : ℝ) ^ ε := by
        calc ∏ _p ∈ q.primeFactors.filter (fun p ↦ ¬ p < N), (4 : ℝ)
            ≤ ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < N), (p : ℝ) ^ ε := by
              refine finset_prod_le_prod (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
              have hpN : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by
                have := (Finset.mem_filter.mp hp).2; omega : N ≤ p)
              have h4lt : (4 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := le_trans (le_of_lt hN) hpN
              calc (4 : ℝ) = ((4 : ℝ) ^ (1 / ε)) ^ ε := by
                    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
                      one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
                _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h4lt (le_of_lt hε)
          _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ ε := by
              rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p ↦ ¬ p < N)]
              refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity) ?_
              exact finset_one_le_prod fun p hp ↦ Real.one_le_rpow
                (by exact_mod_cast
                  (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)
                (le_of_lt hε)
          _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ ε := by
              rw [Nat.cast_prod, finset_prod_rpow _ _ (fun _ _ ↦ by positivity)]
          _ ≤ (q : ℝ) ^ ε := by
              refine Real.rpow_le_rpow (by positivity) ?_ (le_of_lt hε)
              exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      exact mul_le_mul hsmall hlarge (by positivity) (by positivity)
    calc _ ≤ (2 ^ 12 : ℝ) * ∏ p ∈ q.primeFactors, (4 : ℝ) := hsplit
      _ ≤ (2 ^ 12 : ℝ) * ((4 : ℝ) ^ N * (q : ℝ) ^ ε) := by gcongr
      _ = C * (q : ℝ) ^ ε := by dsimp only [C]; ring
  have hD_le : (∏ j : Fin 4, ((Nat.gcd q ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ≤
      ∏ j : Fin 4, ((D j : ℝ) ^ 2) := by
    refine finset_prod_le_prod (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    have hDpos : 1 ≤ D j := Nat.pos_of_ne_zero (hD j).ne_zero
    have hD1 : (1 : ℝ) ≤ (D j : ℝ) := by exact_mod_cast hDpos
    have hle : ((Nat.gcd q ((D j) ^ 2) : ℕ) : ℝ) ≤ ((D j : ℝ) ^ 2) := by
      exact_mod_cast Nat.le_of_dvd (pow_pos hDpos 2) (Nat.gcd_dvd_right q ((D j) ^ 2))
    calc ((Nat.gcd q ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
        ≤ ((D j : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (D j : ℝ) := by
          rw [← Real.rpow_natCast (D j : ℝ) 2, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (D j : ℝ) ^ 2 := by nlinarith
  calc ‖quatKloostermanSum q D h m u‖
      ≤ (∏ p ∈ q.primeFactors, (if p = 2 then (2 ^ 12 : ℝ) else 4)) *
          (∏ j : Fin 4, ((Nat.gcd q ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          (q : ℝ) ^ ((11 : ℝ) / 4) * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
        norm_quatKloostermanSum_primeFactors_le hD q hq h m u
    _ ≤ (C * (q : ℝ) ^ ε) * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) *
          (q : ℝ) ^ ((11 : ℝ) / 4) * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        gcongr
    _ = C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) *
          ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_add (by exact_mod_cast hq : (0 : ℝ) < q)]; ring

end PaperLib.NumberTheory.RomanoffSumset
