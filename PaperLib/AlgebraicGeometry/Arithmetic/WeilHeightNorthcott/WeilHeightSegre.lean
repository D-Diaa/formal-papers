/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Height.ProjectiveNorthcott
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import TauCeti.LinearAlgebra.Projectivization.Veronese
public import TauCeti.NumberTheory.Height.Polynomial.Basic

import Mathlib.Data.Set.Card
import TauCeti.NumberTheory.Height.Rat

/-!
# Primitive Integer Representatives, Quantitative Northcott Bounds, and Polynomial Content Heights

This module extends `Projectivization.mulHeight`, `Projectivization.logHeight`, and
`Polynomial.mulHeight` with arithmetic results over $\mathbb{Q}$ and number fields under standard
Lean axioms:
1. `Projectivization.IsPrimitiveIntRep`, `Projectivization.exists_primitiveIntRep`, and
   `Projectivization.primitiveIntRep_unique_up_to_sign`: existence and sign-uniqueness of cleared
   coprime integer representatives for rational projective points.
2. `Projectivization.mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep`,
   `Projectivization.mulHeight_mk_eq_ciSup_abs_of_isPrimitiveIntRep`,
   `Projectivization.logHeight_mk_eq_log_max_natAbs_of_isPrimitiveIntRep`, and
   `Projectivization.mulHeight_mk_eq_max_natAbs_div_gcd`: exact archimedean height formulas for
   primitive and arbitrary nonzero integer tuples.
3. `Projectivization.ncard_setOf_mulHeight_le`, `Projectivization.mulHeight_segre_mk_int`,
   `Projectivization.mulHeight_veronese_mk_int`, and
   `Projectivization.mulHeight_segre_veronese_rat_witness`: quantitative box cardinality bound
   `(2 * ⌊B⌋₊ + 1) ^ (n + 1)` for Northcott finiteness on $\mathbb{P}^n(\mathbb{Q})$ and
   integer-coordinate Segre/Veronese height formulas.
4. `Polynomial.mulHeight_map_intCast_eq_sup_div_content`,
   `Polynomial.logHeight_map_intCast_eq_log_sup_div_content`,
   `Polynomial.iSup_finitePlace_coeff_eq_gaussNorm`, `Polynomial.iSup_finitePlace_mul_coeff_eq`, and
   `Polynomial.mulHeight_map_intCast_nonprimitive_witness`: non-primitive integer polynomial
   content-height formulas and finite-place Gauss-norm multiplicativity over number fields.
-/

open scoped LinearAlgebra.Projectivization

namespace Projectivization

public section

section PrimitiveRepresentatives

/-- A tuple `z : ι → ℤ` is a primitive integer representative if its entries have global greatest
common divisor `1`. -/
@[expose] def IsPrimitiveIntRep {ι : Type*} [Fintype ι] (z : ι → ℤ) : Prop :=
  Finset.univ.gcd z = 1

/-- Definitional unfolding of `IsPrimitiveIntRep`. -/
theorem isPrimitiveIntRep_def {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    IsPrimitiveIntRep z = (Finset.univ.gcd z = 1) := rfl

/-- Equivalence characterizing `IsPrimitiveIntRep z` as `Finset.univ.gcd z = 1`. -/
@[simp, grind =] theorem isPrimitiveIntRep_iff {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    IsPrimitiveIntRep z ↔ Finset.univ.gcd z = 1 := Iff.rfl

/-- A primitive integer tuple `z : ι → ℤ` is necessarily nonzero. -/
theorem IsPrimitiveIntRep.ne_zero {ι : Type*} [Fintype ι] {z : ι → ℤ}
    (hz : IsPrimitiveIntRep z) : z ≠ 0 := by
  rintro rfl
  rw [isPrimitiveIntRep_iff, Finset.gcd_eq_zero_iff.mpr (by simp)] at hz
  exact zero_ne_one hz

/-- The rational cast of a primitive integer tuple `z : ι → ℤ` is nonzero. -/
theorem IsPrimitiveIntRep.cast_ne_zero {ι : Type*} [Fintype ι] {z : ι → ℤ}
    (hz : IsPrimitiveIntRep z) : (fun i ↦ (z i : ℚ)) ≠ 0 :=
  fun h ↦ hz.ne_zero (funext fun i ↦ Int.cast_injective (congrFun h i))

/-- A primitive integer tuple `z : ι → ℤ` forces the index type `ι` to be nonempty. -/
theorem IsPrimitiveIntRep.nonempty {ι : Type*} [Fintype ι] {z : ι → ℤ}
    (hz : IsPrimitiveIntRep z) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp [IsPrimitiveIntRep, Finset.univ_eq_empty] at hz

/-- Negation preserves primitivity of an integer tuple. -/
theorem IsPrimitiveIntRep.neg {ι : Type*} [Fintype ι] {z : ι → ℤ}
    (hz : IsPrimitiveIntRep z) : IsPrimitiveIntRep (-z) := by
  simp only [IsPrimitiveIntRep] at hz ⊢
  have hneg : (-z : ι → ℤ) = fun i ↦ (-1 : ℤ) * z i := by ext i; simp
  have hnorm : normalize (-1 : ℤ) = 1 := rfl
  rw [hneg, Finset.gcd_mul_left, hnorm, hz, one_mul]

/-- Every rational projective point `P : ℙ ℚ (ι → ℚ)` admits a cleared coprime integer
representative `z : ι → ℤ` with `IsPrimitiveIntRep z`. -/
theorem exists_primitiveIntRep {ι : Type*} [Fintype ι] (P : ℙ ℚ (ι → ℚ)) :
    ∃ z : ι → ℤ, ∃ hz : IsPrimitiveIntRep z,
      mk ℚ (fun i ↦ (z i : ℚ)) hz.cast_ne_zero = P := by
  classical
  set x := P.rep
  have hx : x ≠ 0 := P.rep_ne_zero
  let D : ℕ := ∏ i : ι, (x i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (x i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let y : ι → ℤ := fun i ↦ (x i).num * ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℤ)
  have hy_cast : ∀ i, (y i : ℚ) = (D : ℚ) * x i := by
    intro i
    have hprod : ((x i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((x j).den : ℚ)) = (D : ℚ) := by
      simpa [D] using
        Finset.mul_prod_erase Finset.univ (fun j ↦ ((x j).den : ℚ)) (Finset.mem_univ i)
    calc (y i : ℚ)
        = ((x i).num : ℚ) * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℚ) := by simp [y]
      _ = (x i * ((x i).den : ℚ)) * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℚ) := by
          rw [Rat.mul_den_eq_num]
      _ = x i * (((x i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℚ)) := by ring
      _ = (D : ℚ) * x i := by rw [hprod, mul_comm]
  have hy_ne : y ≠ 0 := by
    intro hy0; apply hx; ext i
    have h0 : (y i : ℚ) = 0 := by simp [hy0]
    rw [hy_cast i, mul_eq_zero] at h0
    exact h0.resolve_left hD_ne
  let g : ℤ := Finset.univ.gcd y
  have hg_ne : g ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    intro hg0
    have hdvd : g ∣ y i₀ := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hg0, zero_dvd_iff] at hdvd; exact hi₀ hdvd
  let z : ι → ℤ := fun i ↦ y i / g
  have hgz : ∀ i, g * z i = y i :=
    fun i ↦ Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hz_prim : IsPrimitiveIntRep z := by
    rw [isPrimitiveIntRep_iff]
    have hmul : Finset.univ.gcd (fun i ↦ g * z i) = normalize g * Finset.univ.gcd z :=
      Finset.gcd_mul_left
    have hleft : Finset.univ.gcd (fun i ↦ g * z i) = g := by simp_rw [hgz]; rfl
    have hnorm : normalize g = g := Finset.normalize_gcd
    rw [hleft, hnorm] at hmul
    exact mul_left_cancel₀ hg_ne (by simpa using hmul.symm)
  refine ⟨z, hz_prim, ?_⟩
  have hg_cast_ne : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg_ne
  let c : ℚ := (D : ℚ) / (g : ℚ)
  have hc_ne : c ≠ 0 := div_ne_zero hD_ne hg_cast_ne
  have hzx : (fun i ↦ (z i : ℚ)) = c • x := by
    ext i
    have h1 : (g : ℚ) * (z i : ℚ) = (D : ℚ) * x i := by
      have : ((g * z i : ℤ) : ℚ) = (y i : ℚ) := by rw [hgz i]
      simpa [hy_cast i] using this
    calc (z i : ℚ) = ((g : ℚ) * (z i : ℚ)) / (g : ℚ) := by rw [mul_div_cancel_left₀ _ hg_cast_ne]
      _ = ((D : ℚ) * x i) / (g : ℚ) := by rw [h1]
      _ = c * x i := by simp [c, div_mul_eq_mul_div]
  rw [← P.mk_rep]
  have hmk_eq : mk ℚ (fun i ↦ (z i : ℚ)) hz_prim.cast_ne_zero =
      mk ℚ (c • x) (smul_ne_zero hc_ne hx) := by congr 1
  rw [hmk_eq]
  exact (mk_eq_mk_iff' ℚ (c • x) x (smul_ne_zero hc_ne hx) hx).mpr ⟨Units.mk0 c hc_ne, rfl⟩

/-- Any two primitive integer representatives of the same rational projective point agree up to
a global sign `±1`. -/
theorem primitiveIntRep_unique_up_to_sign {ι : Type*} [Fintype ι]
    {z₁ z₂ : ι → ℤ} (hz₁ : IsPrimitiveIntRep z₁) (hz₂ : IsPrimitiveIntRep z₂)
    (hmk : mk ℚ (fun i ↦ (z₁ i : ℚ)) hz₁.cast_ne_zero =
      mk ℚ (fun i ↦ (z₂ i : ℚ)) hz₂.cast_ne_zero) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff' ℚ _ _ hz₂.cast_ne_zero hz₁.cast_ne_zero).mp hmk.symm
  set q : ℚ := (u : ℚ)
  let a : ℤ := q.num; let b : ℤ := (q.den : ℤ)
  have hb_ne : b ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hab : ∀ i, a * z₁ i = b * z₂ i := by
    intro i
    have hi : q * (z₁ i : ℚ) = (z₂ i : ℚ) := by simpa [q] using congrFun hu i
    have hq_eq : q = (a : ℚ) / (b : ℚ) := by simpa [a, b] using (Rat.num_div_den q).symm
    rw [hq_eq, div_mul_eq_mul_div, div_eq_iff (Int.cast_ne_zero.mpr hb_ne)] at hi
    have hi' : ((a * z₁ i : ℤ) : ℚ) = ((b * z₂ i : ℤ) : ℚ) := by
      push_cast; simpa [mul_comm] using hi
    exact Int.cast_injective hi'
  have hg₁ : Finset.univ.gcd (fun i ↦ a * z₁ i) = |a| := by
    rw [Finset.gcd_mul_left, (isPrimitiveIntRep_iff z₁).mp hz₁, mul_one]
    exact (Int.abs_eq_normalize a).symm
  have hg₂ : Finset.univ.gcd (fun i ↦ b * z₂ i) = |b| := by
    rw [Finset.gcd_mul_left, (isPrimitiveIntRep_iff z₂).mp hz₂, mul_one]
    exact (Int.abs_eq_normalize b).symm
  have habs : |a| = |b| := by rw [← hg₁, ← hg₂]; simp_rw [hab]
  rcases abs_eq_abs.mp habs with hab_eq | hab_neg
  · left; ext i; exact mul_left_cancel₀ hb_ne (hab_eq ▸ hab i)
  · right; ext i
    have h1 : (-b) * z₁ i = b * z₂ i := hab_neg ▸ hab i
    have h2 : b * (-z₁ i) = b * z₂ i := by simpa [neg_mul, mul_neg] using h1
    exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hb_ne h2)

/-- For a primitive integer representative `z : ι → ℤ`, `Projectivization.mulHeight` equals
`max_i (z i).natAbs`. -/
theorem mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep {ι : Type*} [Fintype ι]
    {z : ι → ℤ} (hz : IsPrimitiveIntRep z) :
    (mk ℚ (fun i ↦ (z i : ℚ)) hz.cast_ne_zero).mulHeight =
      (Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) := by
  have : Nonempty ι := hz.nonempty
  rw [mulHeight_mk]
  have hrat := Rat.mulHeight_eq_max_abs_of_gcd_eq_one (x := z) hz
  have hcomp : (fun i ↦ (z i : ℚ)) = (Int.cast : ℤ → ℚ) ∘ z := rfl
  rw [hcomp, hrat]
  have hsup : (⨆ i : ι, |z i|) = ((Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) : ℤ) := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · rw [← Int.natCast_natAbs (z i)]
      exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ i))
    · obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : ι ↦ |z i|)
      rw [← hi₀]
      have hle : Finset.univ.sup (fun i ↦ (z i).natAbs) ≤ (z i₀).natAbs := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_natAbs, hi₀]
        exact Finite.le_ciSup_of_le i le_rfl
      rw [← Int.natCast_natAbs (z i₀)]; exact Int.ofNat_le.mpr hle
  rw [hsup]; simp

/-- Real-valued supremum form of `mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep`. -/
theorem mulHeight_mk_eq_ciSup_abs_of_isPrimitiveIntRep {ι : Type*} [Fintype ι]
    {z : ι → ℤ} (hz : IsPrimitiveIntRep z) :
    (mk ℚ (fun i ↦ (z i : ℚ)) hz.cast_ne_zero).mulHeight = ⨆ i, |(z i : ℝ)| := by
  have : Nonempty ι := hz.nonempty
  rw [mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep hz]
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : ι ↦ |(z i : ℝ)|)
    rw [← hi₀]
    have hle : Finset.univ.sup (fun i ↦ (z i).natAbs) ≤ (z i₀).natAbs := by
      refine Finset.sup_le fun i _ ↦ ?_
      have h1 : |(z i : ℝ)| ≤ |(z i₀ : ℝ)| := hi₀ ▸ Finite.le_ciSup_of_le i le_rfl
      have h2 : ((z i).natAbs : ℝ) ≤ ((z i₀).natAbs : ℝ) := by simpa [Nat.cast_natAbs] using h1
      exact Nat.cast_le.mp h2
    calc ((Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) : ℝ)
        ≤ ((z i₀).natAbs : ℝ) := Nat.cast_le.mpr hle
      _ = |(z i₀ : ℝ)| := by simp [Nat.cast_natAbs]
  · calc |(z i : ℝ)| = ((z i).natAbs : ℝ) := by simp [Nat.cast_natAbs]
      _ ≤ ((Finset.univ.sup (fun j ↦ (z j).natAbs) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ i))

/-- Logarithmic Weil height of a primitive integer representative `z : ι → ℤ`. -/
theorem logHeight_mk_eq_log_max_natAbs_of_isPrimitiveIntRep {ι : Type*} [Fintype ι]
    {z : ι → ℤ} (hz : IsPrimitiveIntRep z) :
    (mk ℚ (fun i ↦ (z i : ℚ)) hz.cast_ne_zero).logHeight =
      Real.log (Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep hz]

/-- For any nonzero integer tuple `z : ι → ℤ`, `Projectivization.mulHeight` equals
`max_i |z_i| / gcd_i z_i`. -/
theorem mulHeight_mk_eq_max_natAbs_div_gcd {ι : Type*} [Fintype ι]
    (z : ι → ℤ) (hz : z ≠ 0) :
    (mk ℚ (fun i ↦ (z i : ℚ))
      (fun h ↦ hz (funext fun i ↦ Int.cast_injective (congrFun h i)))).mulHeight =
      ((Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) : ℝ) /
        ((Finset.univ.gcd z).natAbs : ℝ) := by
  let g : ℤ := Finset.univ.gcd z
  have hg_ne : g ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    intro hg0
    have hdvd : g ∣ z i₀ := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hg0, zero_dvd_iff] at hdvd; exact hi₀ hdvd
  let w : ι → ℤ := fun i ↦ z i / g
  have hgw : ∀ i, g * w i = z i :=
    fun i ↦ Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw_prim : IsPrimitiveIntRep w := by
    rw [isPrimitiveIntRep_iff]
    have hmul : Finset.univ.gcd (fun i ↦ g * w i) = normalize g * Finset.univ.gcd w :=
      Finset.gcd_mul_left
    have hleft : Finset.univ.gcd (fun i ↦ g * w i) = g := by simp_rw [hgw]; rfl
    have hnorm : normalize g = g := Finset.normalize_gcd
    rw [hleft, hnorm] at hmul
    exact mul_left_cancel₀ hg_ne (by simpa using hmul.symm)
  have hg_cast_ne : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg_ne
  have hz_smul : (fun i ↦ (z i : ℚ)) = (g : ℚ) • (fun i ↦ (w i : ℚ)) := by
    ext i
    have : (z i : ℚ) = ((g * w i : ℤ) : ℚ) := by rw [hgw i]
    simpa using this
  have hmk_eq :
      mk ℚ (fun i ↦ (z i : ℚ))
        (fun h ↦ hz (funext fun i ↦ Int.cast_injective (congrFun h i))) =
        mk ℚ (fun i ↦ (w i : ℚ)) hw_prim.cast_ne_zero := by
    have h1 :
        mk ℚ (fun i ↦ (z i : ℚ))
          (fun h ↦ hz (funext fun i ↦ Int.cast_injective (congrFun h i))) =
          mk ℚ ((g : ℚ) • (fun i ↦ (w i : ℚ)))
            (smul_ne_zero hg_cast_ne hw_prim.cast_ne_zero) := by congr 1
    rw [h1]
    exact (mk_eq_mk_iff' ℚ ((g : ℚ) • (fun i ↦ (w i : ℚ))) (fun i ↦ (w i : ℚ))
      (smul_ne_zero hg_cast_ne hw_prim.cast_ne_zero) hw_prim.cast_ne_zero).mpr
      ⟨Units.mk0 (g : ℚ) hg_cast_ne, rfl⟩
  rw [hmk_eq, mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep hw_prim]
  have hsup : Finset.univ.sup (fun i ↦ (z i).natAbs) =
      g.natAbs * Finset.univ.sup (fun i ↦ (w i).natAbs) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [← hgw i, Int.natAbs_mul]
      exact Nat.mul_le_mul_left g.natAbs
        (Finset.le_sup (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i))
    · by_cases hsup0 : Finset.univ.sup (fun i ↦ (w i).natAbs) = 0
      · simp [hsup0]
      · have : Nonempty ι := hw_prim.nonempty
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i ↦ (w i).natAbs)
        rw [hi₀, ← Int.natAbs_mul, hgw i₀]
        exact Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ i₀)
  have hg_nat_ne : (g.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hg_ne)
  rw [hsup, Nat.cast_mul, mul_div_cancel_left₀ _ hg_nat_ne]

end PrimitiveRepresentatives

section QuantitativeNorthcottAndEmbeddings

private noncomputable def intTupleToProj (n : ℕ) (z : Fin (n + 1) → ℤ) :
    ℙ ℚ (Fin (n + 1) → ℚ) :=
  if h : (fun i ↦ (z i : ℚ)) = 0 then
    mk ℚ (fun _ ↦ (1 : ℚ)) (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
  else mk ℚ (fun i ↦ (z i : ℚ)) h

/-- Explicit **box cardinality bound** for Northcott finiteness on $\mathbb{P}^n(\mathbb{Q})$:
for any `B ≥ 0`, the number of rational points with `P.mulHeight ≤ B` is at most
`(2 * ⌊B⌋₊ + 1) ^ (n + 1)`. -/
theorem ncard_setOf_mulHeight_le (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    Set.ncard {P : ℙ ℚ (Fin (n + 1) → ℚ) | P.mulHeight ≤ B} ≤
      (2 * ⌊B⌋₊ + 1) ^ (n + 1) := by
  let M : ℕ := ⌊B⌋₊
  let T : Finset (Fin (n + 1) → ℤ) :=
    Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsub :
      {P : ℙ ℚ (Fin (n + 1) → ℚ) | P.mulHeight ≤ B} ⊆
        intTupleToProj n '' (T : Set (Fin (n + 1) → ℤ)) := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := exists_primitiveIntRep P
    refine ⟨z, ?_, ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hzi_le : -(B : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ B := by
        have hle1 : |(z i : ℝ)| ≤ ⨆ j, |(z j : ℝ)| := Finite.le_ciSup_of_le i le_rfl
        have hle2 : (⨆ j, |(z j : ℝ)|) ≤ B := by
          simpa [mulHeight_mk_eq_ciSup_abs_of_isPrimitiveIntRep hz] using hP
        exact abs_le.mp (hle1.trans hle2)
      have hfl_eq : (M : ℤ) = ⌊B⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hB)
      have hupper : z i ≤ (M : ℤ) := by rw [hfl_eq]; exact Int.le_floor.mpr hzi_le.2
      have hlower : -(M : ℤ) ≤ z i := by
        rw [hfl_eq, neg_le]; exact Int.le_floor.mpr (by simpa using neg_le.mp hzi_le.1)
      exact Finset.mem_Icc.mpr ⟨hlower, hupper⟩
    · simp only [intTupleToProj]
      split_ifs with h
      · exact absurd h hz.cast_ne_zero
      · rfl
  have hcard_T : T.card = (2 * M + 1) ^ (n + 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have hdiff : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hdiff, Int.toNat_natCast]
  calc Set.ncard {P : ℙ ℚ (Fin (n + 1) → ℚ) | P.mulHeight ≤ B}
      ≤ Set.ncard (intTupleToProj n '' (T : Set (Fin (n + 1) → ℤ))) :=
        Set.ncard_le_ncard hsub (Set.Finite.image (intTupleToProj n) (Finset.finite_toSet T))
    _ ≤ Set.ncard (T : Set (Fin (n + 1) → ℤ)) :=
        Set.ncard_image_le (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ = (2 * ⌊B⌋₊ + 1) ^ (n + 1) := hcard_T

private theorem mulHeight_veronese_aux {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N : ℕ} [NeZero N] (d : ℕ) (p : ℙ K (Fin N → K)) :
    (veronese K d p).mulHeight = p.mulHeight ^ d := by
  induction p using Projectivization.ind with | h v hv => ?_
  rw [veronese_mk, mulHeight_mk, mulHeight_mk]
  rcases d.eq_zero_or_pos with rfl | hd
  · have hsub : Subsingleton (Fin (TauCeti.veroneseDim N 0)) := by
      refine ⟨fun a b ↦ TauCeti.veroneseExponent_injective 0 (funext fun i ↦ ?_)⟩
      have ha := Finset.sum_eq_zero_iff.mp (TauCeti.sum_veroneseExponent 0 a) i (Finset.mem_univ i)
      have hb := Finset.sum_eq_zero_iff.mp (TauCeti.sum_veroneseExponent 0 b) i (Finset.mem_univ i)
      omega
    rw [Height.mulHeight_eq_one_of_subsingleton, pow_zero]
  · rw [← Height.mulHeight_pow v d]
    refine Height.mulHeight_eq_of_forall_iSup_eq fun w ↦ le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      rw [TauCeti.veroneseMonomials_apply, map_prod]
      calc ∏ i : Fin N, w (v i ^ TauCeti.veroneseExponent N d k i)
          = ∏ i : Fin N, w (v i) ^ TauCeti.veroneseExponent N d k i := by simp [map_pow]
        _ ≤ ∏ i : Fin N, (⨆ j : Fin N, w (v j)) ^ TauCeti.veroneseExponent N d k i := by
            gcongr with i; exact Finite.le_ciSup_of_le i le_rfl
        _ = (⨆ j : Fin N, w (v j)) ^ d := by
            rw [Finset.prod_pow_eq_pow_sum, TauCeti.sum_veroneseExponent]
        _ = ⨆ j : Fin N, w ((v ^ d) j) := by
            obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N ↦ w (v j))
              Finset.univ_nonempty
            have hmax : (⨆ j : Fin N, w (v j)) = w (v i₀) :=
              le_antisymm (ciSup_le fun j ↦ hi₀ j (Finset.mem_univ j))
                (Finite.le_ciSup_of_le i₀ le_rfl)
            rw [hmax]
            refine le_antisymm (Finite.le_ciSup_of_le i₀ (by simp [map_pow])) (ciSup_le fun j ↦ ?_)
            simp only [Pi.pow_apply, map_pow]; gcongr; exact hi₀ j (Finset.mem_univ j)
    · refine ciSup_le fun i ↦ ?_
      let k₀ : Fin (TauCeti.veroneseDim N d) :=
        (TauCeti.veroneseExponentEquiv N d).symm ⟨Pi.single i d, Fintype.sum_pi_single' i d⟩
      exact Finite.le_ciSup_of_le k₀ (by simp [k₀, TauCeti.veroneseMonomials_apply,
        Fintype.prod_pow_pi_single])

/-- Integer-coordinate Segre height formula over $\mathbb{Q}$ in terms of entry suprema and
coordinate gcds. -/
theorem mulHeight_segre_mk_int {σ τ : Type*} [Fintype σ] [Fintype τ]
    (z₁ : σ → ℤ) (hz₁ : z₁ ≠ 0) (z₂ : τ → ℤ) (hz₂ : z₂ ≠ 0) :
    (mk ℚ (fun p : σ × τ ↦ (z₁ p.1 : ℚ) * (z₂ p.2 : ℚ)) (fun h ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz₁
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hz₂
      exact mul_ne_zero (Int.cast_ne_zero.mpr hi) (Int.cast_ne_zero.mpr hj)
        (congrFun h (i, j)))).mulHeight =
      (((Finset.univ.sup fun i ↦ (z₁ i).natAbs : ℕ) : ℝ) / ((Finset.univ.gcd z₁).natAbs : ℝ)) *
      (((Finset.univ.sup fun j ↦ (z₂ j).natAbs : ℕ) : ℝ) / ((Finset.univ.gcd z₂).natAbs : ℝ)) := by
  have hx₁ : (fun i ↦ (z₁ i : ℚ)) ≠ 0 :=
    fun h ↦ hz₁ (funext fun i ↦ Int.cast_injective (congrFun h i))
  have hx₂ : (fun j ↦ (z₂ j : ℚ)) ≠ 0 :=
    fun h ↦ hz₂ (funext fun j ↦ Int.cast_injective (congrFun h j))
  rw [mulHeight_mk, Height.mulHeight_fun_mul_eq hx₁ hx₂,
    ← mulHeight_mk hx₁, ← mulHeight_mk hx₂,
    mulHeight_mk_eq_max_natAbs_div_gcd z₁ hz₁,
    mulHeight_mk_eq_max_natAbs_div_gcd z₂ hz₂]

/-- Integer-coordinate Veronese height formula over $\mathbb{Q}$ in terms of entry supremum and
coordinate gcd. -/
theorem mulHeight_veronese_mk_int {N : ℕ} [NeZero N] (d : ℕ) (z : Fin N → ℤ) (hz : z ≠ 0) :
    (veronese ℚ d (mk ℚ (fun i ↦ (z i : ℚ))
      (fun h ↦ hz (funext fun i ↦ Int.cast_injective (congrFun h i))))).mulHeight =
      (((Finset.univ.sup fun i ↦ (z i).natAbs : ℕ) : ℝ) /
        ((Finset.univ.gcd z).natAbs : ℝ)) ^ d := by
  rw [mulHeight_veronese_aux, mulHeight_mk_eq_max_natAbs_div_gcd z hz]

/-- Non-vacuity witness on $\mathbb{P}^1(\mathbb{Q})$: explicit Segre height `6`, Veronese
square height `4`, and Northcott box bound `≤ 9` at height `1`. -/
theorem mulHeight_segre_veronese_rat_witness :
    let x : Fin 2 → ℚ := ![1, 2]
    let y : Fin 2 → ℚ := ![1, 3]
    have hx : x ≠ 0 := by simp [x]
    have hxy : (fun p : Fin 2 × Fin 2 ↦ x p.1 * y p.2) ≠ 0 :=
      Function.ne_iff.mpr ⟨(0, 0), by simp [x, y]⟩
    (mk ℚ (fun p : Fin 2 × Fin 2 ↦ x p.1 * y p.2) hxy).mulHeight = 6 ∧
    (veronese ℚ 2 (mk ℚ x hx)).mulHeight = 4 ∧
    Set.ncard {P : ℙ ℚ (Fin 2 → ℚ) | P.mulHeight ≤ 1} ≤ 9 := by
  dsimp only
  have hp : (mk ℚ ![(1 : ℚ), 2] (by simp)).mulHeight = 2 := by
    have hz : IsPrimitiveIntRep ![(1 : ℤ), 2] := by rw [isPrimitiveIntRep_iff]; decide
    have hmk : mk ℚ ![(1 : ℚ), 2] (by simp) =
        mk ℚ (fun i : Fin 2 ↦ ((![(1 : ℤ), 2] i : ℤ) : ℚ)) hz.cast_ne_zero := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hmk, mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep hz]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (![(1 : ℤ), 2] i).natAbs) = 2 := by decide
    rw [hsup]; norm_num
  have hq : (mk ℚ ![(1 : ℚ), 3] (by simp)).mulHeight = 3 := by
    have hz : IsPrimitiveIntRep ![(1 : ℤ), 3] := by rw [isPrimitiveIntRep_iff]; decide
    have hmk : mk ℚ ![(1 : ℚ), 3] (by simp) =
        mk ℚ (fun i : Fin 2 ↦ ((![(1 : ℤ), 3] i : ℤ) : ℚ)) hz.cast_ne_zero := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hmk, mulHeight_mk_eq_max_natAbs_of_isPrimitiveIntRep hz]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (![(1 : ℤ), 3] i).natAbs) = 3 := by decide
    rw [hsup]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hx : (![(1 : ℚ), 2] : Fin 2 → ℚ) ≠ 0 := by simp
    have hy : (![(1 : ℚ), 3] : Fin 2 → ℚ) ≠ 0 := by simp
    rw [mulHeight_mk, Height.mulHeight_fun_mul_eq hx hy, ← mulHeight_mk hx, ← mulHeight_mk hy,
      hp, hq]
    norm_num
  · rw [mulHeight_veronese_aux, hp]; norm_num
  · simpa using ncard_setOf_mulHeight_le 1 1 zero_le_one

end QuantitativeNorthcottAndEmbeddings

end

end Projectivization

namespace Polynomial

public section

/-- For any nonzero integer polynomial `p : Polynomial ℤ`, the multiplicative height of its cast
to `Polynomial ℚ` equals `max_i |coeff_i p| / content(p)`. -/
theorem mulHeight_map_intCast_eq_sup_div_content {p : Polynomial ℤ} (hp : p ≠ 0) :
    (p.map (Int.castRingHom ℚ)).mulHeight =
      ((p.support.sup (fun i ↦ (p.coeff i).natAbs) : ℕ) : ℝ) / (p.content : ℝ) := by
  let q : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  have hq : q ≠ 0 := fun hq0 ↦
    hp (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [q] using hq0))
  have hdeg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have hq_ne : (fun i : Fin (q.natDegree + 1) ↦ q.coeff i) ≠ 0 :=
    Function.ne_iff.mpr ⟨⟨q.natDegree, Nat.lt_succ_self _⟩, Polynomial.leadingCoeff_ne_zero.mpr hq⟩
  rw [Polynomial.mulHeight_eq_coeff_of_natDegree_lt q (Nat.lt_succ_self _),
    ← Projectivization.mulHeight_mk hq_ne]
  let z : Fin (p.natDegree + 1) → ℤ := fun i ↦ p.coeff i
  have hz : z ≠ 0 := Function.ne_iff.mpr ⟨⟨p.natDegree, Nat.lt_succ_self _⟩,
    Polynomial.leadingCoeff_ne_zero.mpr hp⟩
  have hz_cast : (fun i : Fin (p.natDegree + 1) ↦ (z i : ℚ)) ≠ 0 := by
    intro h; apply hz; ext i; exact Int.cast_injective (congrFun h i)
  let e : Fin (p.natDegree + 1) ≃ Fin (q.natDegree + 1) :=
    finCongr (congrArg (· + 1) hdeg.symm)
  have hmk_eq :
      (Projectivization.mk ℚ (fun i : Fin (q.natDegree + 1) ↦ q.coeff i) hq_ne).mulHeight =
        (Projectivization.mk ℚ (fun i : Fin (p.natDegree + 1) ↦ (z i : ℚ))
          hz_cast).mulHeight := by
    rw [Projectivization.mulHeight_mk, Projectivization.mulHeight_mk]
    have hcomp : (fun i : Fin (p.natDegree + 1) ↦ (z i : ℚ)) =
        (fun i : Fin (q.natDegree + 1) ↦ q.coeff i) ∘ e := by
      ext i; simp [q, z, e]
    rw [hcomp]
    exact (Height.mulHeight_comp_equiv e (fun i : Fin (q.natDegree + 1) ↦ q.coeff i)).symm
  rw [hmk_eq, Projectivization.mulHeight_mk_eq_max_natAbs_div_gcd z hz]
  have hsup : Finset.univ.sup (fun i : Fin (p.natDegree + 1) ↦ (z i).natAbs) =
      p.support.sup (fun i ↦ (p.coeff i).natAbs) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
    · by_cases hci : p.coeff i = 0
      · simp [z, hci]
      · exact Finset.le_sup (f := fun j ↦ (p.coeff j).natAbs) (Polynomial.mem_support_iff.mpr hci)
    · exact Finset.le_sup (f := fun j : Fin (p.natDegree + 1) ↦ (z j).natAbs)
        (Finset.mem_univ ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)⟩)
  have hgcd : Finset.univ.gcd z = p.content := by
    rw [Polynomial.content_eq_gcd_range_succ]
    have himg : Finset.univ.image (Fin.val : Fin (p.natDegree + 1) → ℕ) =
        Finset.range (p.natDegree + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k, hk⟩, rfl⟩⟩
    rw [← himg, Finset.gcd_image]; rfl
  have hcont_nonneg : 0 ≤ p.content :=
    Int.nonneg_of_normalize_eq_self Polynomial.normalize_content
  have hgcd_cast : ((Finset.univ.gcd z).natAbs : ℝ) = (p.content : ℝ) := by
    rw [hgcd, ← Int.cast_natCast, Int.natAbs_of_nonneg hcont_nonneg]
  rw [hsup, hgcd_cast]

/-- Logarithmic height of the rational cast of a nonzero integer polynomial `p : Polynomial ℤ`
in terms of its maximum coefficient magnitude and content. -/
theorem logHeight_map_intCast_eq_log_sup_div_content {p : Polynomial ℤ} (hp : p ≠ 0) :
    (p.map (Int.castRingHom ℚ)).logHeight =
      Real.log (((p.support.sup (fun i ↦ (p.coeff i).natAbs) : ℕ) : ℝ) / (p.content : ℝ)) := by
  rw [Polynomial.logHeight_eq_log_mulHeight, mulHeight_map_intCast_eq_sup_div_content hp]

/-- Over any number field `K` and finite place `v`, the supremum `⨆ i, v (f.coeff i)` coincides
with the nonarchimedean Gauss norm `f.gaussNorm v.val 1`. -/
theorem iSup_finitePlace_coeff_eq_gaussNorm {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (f : Polynomial K) :
    (⨆ i, v (f.coeff i)) = f.gaussNorm v.val 1 := by
  by_cases hf : f = 0
  · subst hf; simp
  · obtain ⟨i₀, hi₀⟩ := f.exists_eq_gaussNorm v.val 1
    simp only [one_pow, mul_one] at hi₀
    have hle : ∀ i, v (f.coeff i) ≤ f.gaussNorm v.val 1 := fun i ↦ by
      rw [NumberField.FinitePlace.coe_apply]
      simpa using f.le_gaussNorm v.val zero_le_one i
    refine le_antisymm (ciSup_le hle) ?_
    have hbdd : BddAbove (Set.range fun i ↦ v (f.coeff i)) :=
      ⟨f.gaussNorm v.val 1, by rintro _ ⟨i, rfl⟩; exact hle i⟩
    rw [← NumberField.FinitePlace.coe_apply v (f.coeff i₀)] at hi₀
    rw [hi₀]
    exact le_ciSup hbdd i₀

/-- Nonarchimedean **Gauss norm multiplicativity** at every finite place `v` of a number field `K`:
`sup_i v((f * g)_i) = (sup_i v(f_i)) * (sup_i v(g_i))`. -/
theorem iSup_finitePlace_mul_coeff_eq {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (f g : Polynomial K) :
    (⨆ i, v ((f * g).coeff i)) = (⨆ i, v (f.coeff i)) * ⨆ i, v (g.coeff i) := by
  rw [iSup_finitePlace_coeff_eq_gaussNorm, iSup_finitePlace_coeff_eq_gaussNorm,
    iSup_finitePlace_coeff_eq_gaussNorm]
  exact Polynomial.gaussNorm_mul (NumberField.FinitePlace.add_le v) zero_lt_one f g

/-- Non-vacuity witness for non-primitive integer polynomial height: `6 * X ^ 2 - 10 * X + 4`
has content `2` and rational multiplicative height `5`. -/
theorem mulHeight_map_intCast_nonprimitive_witness :
    let p : Polynomial ℤ :=
      Polynomial.C 6 * Polynomial.X ^ 2 - Polynomial.C 10 * Polynomial.X + Polynomial.C 4
    p ≠ 0 ∧ p.content = 2 ∧ (p.map (Int.castRingHom ℚ)).mulHeight = 5 := by
  let p : Polynomial ℤ :=
    Polynomial.C 6 * Polynomial.X ^ 2 - Polynomial.C 10 * Polynomial.X + Polynomial.C 4
  have hcoeff : ∀ k : ℕ, p.coeff k =
      if k = 2 then 6 else if k = 1 then -10 else if k = 0 then 4 else 0 := fun k ↦ by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> omega
  have hp : p ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : Polynomial ℤ ↦ f.coeff 2) h
    rw [hcoeff 2] at hc; simp at hc
  have hdeg_le : p.natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by rw [hcoeff n]; split_ifs <;> omega
  have hdeg : p.natDegree = 2 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff 2]; simp))
  have hcont : p.content = 2 := by
    rw [Polynomial.content_eq_gcd_range_succ, hdeg,
      show Finset.range 3 = insert 2 (insert 1 {0}) by decide,
      Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton,
      hcoeff 2, hcoeff 1, hcoeff 0]
    decide
  have hsup : p.support.sup (fun i ↦ (p.coeff i).natAbs) = 10 := by
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_
    · have hilt : i ≤ 2 := (Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg_le
      rw [hcoeff i]; split_ifs <;> simp
    · have hmem : (1 : ℕ) ∈ p.support := Polynomial.mem_support_iff.mpr (by rw [hcoeff 1]; simp)
      have hle := Finset.le_sup (f := fun i ↦ (p.coeff i).natAbs) hmem
      rw [hcoeff 1] at hle; exact hle
  refine ⟨hp, hcont, ?_⟩
  rw [mulHeight_map_intCast_eq_sup_div_content hp, hsup, hcont]
  norm_num

end

end Polynomial
