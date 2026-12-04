/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.MotzkinLevelDecomposition
public import PaperLib.RingTheory.MvPowerSeries.ContinuedFraction

import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Multivariate Flajolet Continued Fractions for Weighted Motzkin Paths

This module formalizes Flajolet's master continued-fraction theorem, the
Goulden--Jackson--Viennot off-diagonal factorization, general substitution identities, and
univariate power-series specializations in `MvPowerSeries FlajoletVar R` and `R⟦X⟧` over arbitrary
commutative rings `R`.

## Main declarations

- `Combinatorics.FlajoletVar`, `Combinatorics.MotzkinStep.flajoletDeg`,
  `Combinatorics.MotzkinPath.flajoletDeg`, `Combinatorics.MotzkinPath.weight3_X_eq_monomial`:
  indeterminate alphabet `(a_i, b_i, c_i)` and exact multi-index degree of weighted Motzkin paths.
- `Combinatorics.motzkinLevelMvSeries`, `Combinatorics.coeff_motzkinLevelMvSeries`,
  `Combinatorics.motzkinLevelMvSeries_self_mul_shift`,
  `Combinatorics.motzkinLevelMvSeries_self_eq_cfLimit`: multivariate generating series of
  level-`k → l` Motzkin paths and Flajolet's master continued-fraction theorem in
  `MvPowerSeries FlajoletVar R`.
- `Combinatorics.motzkinLevelMvSeries_recurrence_lt`,
  `Combinatorics.motzkinLevelMvSeries_recurrence_gt`,
  `Combinatorics.motzkinLevelMvSeries_eq_prod_of_le`,
  `Combinatorics.motzkinLevelMvSeries_eq_prod_of_ge`,
  `Combinatorics.motzkinLevelMvSeries_eq_prod`: multivariate off-diagonal recurrences and
  Goulden--Jackson--Viennot product formulas.
- `Combinatorics.flajoletSubst`, `Combinatorics.subst_motzkinLevelMvSeries_self`,
  `Combinatorics.subst_motzkinLevelMvSeries`, `Combinatorics.motzkinEvalSeries`,
  `Combinatorics.motzkinEvalSeries_self_eq_cfLimit`,
  `Combinatorics.motzkinEvalSeries_eq_prod`,
  `Combinatorics.coeff_inv_cfLimit_eq_sum_motzkinLevelWeightSum`,
  `Combinatorics.motzkinOneUpSeries`, `Combinatorics.motzkinOneUpSeries_self_eq_cfLimit`,
  `Combinatorics.motzkinOneUpSeries_eq_prod`,
  `Combinatorics.coeff_inv_cfLimit_eq_sum_motzkinWeightSum`: general multivariate substitution and
  univariate power-series specializations (both general `(A_i, B_i, C_i)` and `a_i = 1`).
- `Combinatorics.motzkinLevelWeightSum_catalan_witnesses`,
  `Combinatorics.motzkinLevelSeries_offdiag_witness`,
  `Combinatorics.motzkinLevelWeightSum_level_sharpness_witness`: non-vacuity and sharpness
  witnesses.
-/

public section

open scoped PowerSeries

namespace Combinatorics

/-! ### Flajolet indeterminate alphabet and path multi-degrees -/

/-- Indeterminate alphabet for three-weight Motzkin paths: up-step variables `a i`, down-step
variables `b i`, and level-step variables `c i` indexed by starting height `i : ℕ`. -/
inductive FlajoletVar : Type
  | a (i : ℕ) : FlajoletVar
  | b (i : ℕ) : FlajoletVar
  | c (i : ℕ) : FlajoletVar
  deriving DecidableEq, Repr

namespace MotzkinStep

/-- Single-variable multi-index assigned to a Motzkin step starting at height `y`. -/
noncomputable def flajoletDeg (y : ℕ) : MotzkinStep → (FlajoletVar →₀ ℕ)
  | .up => Finsupp.single (.a y) 1
  | .down => Finsupp.single (.b y) 1
  | .level => Finsupp.single (.c y) 1

@[simp, grind =] theorem flajoletDeg_up (y : ℕ) :
    flajoletDeg y .up = Finsupp.single (.a y) 1 := (rfl)

@[simp, grind =] theorem flajoletDeg_down (y : ℕ) :
    flajoletDeg y .down = Finsupp.single (.b y) 1 := (rfl)

@[simp, grind =] theorem flajoletDeg_level (y : ℕ) :
    flajoletDeg y .level = Finsupp.single (.c y) 1 := (rfl)

/-- Every elementary step has total multi-index degree `1`. -/
@[simp, grind =] theorem degree_flajoletDeg (y : ℕ) (s : MotzkinStep) :
    (s.flajoletDeg y).degree = 1 := by
  cases s <;> simp

/-- Three-weight of a single step in `MvPowerSeries FlajoletVar R` is the corresponding monomial. -/
theorem weight3_X_eq_monomial (R : Type*) [Semiring R] (y : ℕ) (s : MotzkinStep) :
    s.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
        (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i)) y =
      MvPowerSeries.monomial (s.flajoletDeg y) 1 := by
  cases s <;> simp [MvPowerSeries.X_def]

end MotzkinStep

namespace MotzkinPath

/-- Multi-index recording how many times a Motzkin path traverses each `(step, height)` pair. -/
noncomputable def flajoletDeg {p j l : ℕ} : MotzkinPath p j l → (FlajoletVar →₀ ℕ)
  | .nil _ => 0
  | .cons (j := j) s _ tail => s.flajoletDeg j + tail.flajoletDeg

@[simp, grind =] theorem flajoletDeg_nil (j : ℕ) : (nil j).flajoletDeg = 0 := (rfl)

@[simp, grind =] theorem flajoletDeg_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).flajoletDeg = s.flajoletDeg j + tail.flajoletDeg := (rfl)

/-- Total multi-index degree of `ω.flajoletDeg` equals the path length `p`. -/
@[simp, grind =] theorem degree_flajoletDeg {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.flajoletDeg.degree = p := by
  induction ω with
  | nil _ => simp
  | cons s _ tail ih => rw [flajoletDeg_cons, map_add, s.degree_flajoletDeg, ih, Nat.add_comm]

/-- In `MvPowerSeries FlajoletVar R`, the three-weight of `ω` in the indeterminates `X` equals the
monomial `monomial ω.flajoletDeg 1`. -/
theorem weight3_X_eq_monomial (R : Type*) [Semiring R] {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
        (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i)) =
      MvPowerSeries.monomial ω.flajoletDeg 1 := by
  induction ω with
  | nil _ => simp [MvPowerSeries.monomial_zero_one]
  | cons s _ tail ih =>
    rw [weight3_cons, flajoletDeg_cons, s.weight3_X_eq_monomial R, ih,
      MvPowerSeries.monomial_mul_monomial, mul_one]

/-- Coefficient of `ω.weight3 X` at any multi-index `d` of total degree `≠ p` vanishes. -/
theorem coeff_weight3_X_eq_zero_of_ne_degree {R : Type*} [Semiring R] {p j l : ℕ}
    (ω : MotzkinPath p j l) {d : FlajoletVar →₀ ℕ} (hd : d.degree ≠ p) :
    MvPowerSeries.coeff d
      (ω.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
        (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i))) = 0 := by
  rw [ω.weight3_X_eq_monomial R, MvPowerSeries.coeff_monomial_ne]
  intro h; exact hd (h ▸ ω.degree_flajoletDeg)

end MotzkinPath

/-! ### Multivariate generating series and Flajolet's master theorem -/

/-- Multivariate generating series in `MvPowerSeries FlajoletVar R` enumerating level-`k → l`
Motzkin paths by their exact step-height multi-degree. -/
noncomputable def motzkinLevelMvSeries (R : Type*) [Semiring R] (k l : ℕ) :
    MvPowerSeries FlajoletVar R :=
  fun d ↦ ∑ ω : MotzkinLevelPath d.degree k l,
    MvPowerSeries.coeff d
      (ω.1.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
        (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i)))

theorem motzkinLevelMvSeries_def (R : Type*) [Semiring R] (k l : ℕ) :
    motzkinLevelMvSeries R k l = fun d ↦ ∑ ω : MotzkinLevelPath d.degree k l,
      MvPowerSeries.coeff d
        (ω.1.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
          (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i))) := (rfl)

@[simp, grind =] theorem coeff_motzkinLevelMvSeries (R : Type*) [Semiring R] (k l : ℕ)
    (d : FlajoletVar →₀ ℕ) :
    MvPowerSeries.coeff d (motzkinLevelMvSeries R k l) =
      ∑ ω : MotzkinLevelPath d.degree k l,
        MvPowerSeries.coeff d
          (ω.1.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
            (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i))) := (rfl)

@[simp] theorem constantCoeff_motzkinLevelMvSeries (R : Type*) [CommSemiring R] (k l : ℕ) :
    MvPowerSeries.constantCoeff (motzkinLevelMvSeries R k l) = if k = l then 1 else 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_motzkinLevelMvSeries,
    show (0 : FlajoletVar →₀ ℕ).degree = 0 by simp, ← map_sum, ← motzkinLevelWeightSum_def,
    motzkinLevelWeightSum_zero]
  split_ifs <;> simp [MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Diagonal multivariate generating series `motzkinLevelMvSeries R k k` is a unit. -/
theorem isUnit_motzkinLevelMvSeries_self (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (motzkinLevelMvSeries R k k) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_motzkinLevelMvSeries, ite_eq_left rfl]
  exact isUnit_one

/-- Ring homomorphisms on coefficients commute with `motzkinLevelMvSeries`. -/
theorem map_motzkinLevelMvSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (k l : ℕ) :
    MvPowerSeries.map φ (motzkinLevelMvSeries R k l) = motzkinLevelMvSeries S k l := by
  ext d
  rw [MvPowerSeries.coeff_map, coeff_motzkinLevelMvSeries, coeff_motzkinLevelMvSeries, map_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [ω.1.weight3_X_eq_monomial R, ω.1.weight3_X_eq_monomial S, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial]
  split_ifs <;> simp

private lemma coeff_motzkinLevelMvSeries_eq_weightSum (R : Type*) [Semiring R] (k l : ℕ)
    (d : FlajoletVar →₀ ℕ) :
    MvPowerSeries.coeff d (motzkinLevelMvSeries R k l) =
      MvPowerSeries.coeff d (motzkinLevelWeightSum
        (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
        (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i)) d.degree k l) := by
  rw [coeff_motzkinLevelMvSeries, motzkinLevelWeightSum_def, map_sum]

private lemma coeff_motzkinLevelWeightSum_X_ne (R : Type*) [Semiring R] {p k l : ℕ}
    {d : FlajoletVar →₀ ℕ} (hd : d.degree ≠ p) :
    MvPowerSeries.coeff d (motzkinLevelWeightSum
      (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
      (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i)) p k l) = 0 := by
  rw [motzkinLevelWeightSum_def, map_sum]
  exact Finset.sum_eq_zero fun ω _ ↦ ω.1.coeff_weight3_X_eq_zero_of_ne_degree hd

private lemma coeff_X_mul_eq {σ R : Type*} [Semiring R] (s : σ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X s * f) =
      if Finsupp.single s 1 ≤ d then MvPowerSeries.coeff (d - Finsupp.single s 1) f else 0 := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]

private lemma degree_sub_single_one {σ : Type*} {s : σ} {d : σ →₀ ℕ}
    (h : Finsupp.single s 1 ≤ d) : (d - Finsupp.single s 1).degree + 1 = d.degree := by
  have hadd : (d - Finsupp.single s 1) + Finsupp.single s 1 = d := tsub_add_cancel_of_le h
  have hd := congrArg Finsupp.degree hadd
  rwa [map_add, Finsupp.degree_single] at hd

private lemma coeff_mvSeries_mul_mvSeries (R : Type*) [CommSemiring R] (k₁ l₁ k₂ l₂ : ℕ)
    (e : FlajoletVar →₀ ℕ) :
    MvPowerSeries.coeff e (motzkinLevelMvSeries R k₁ l₁ * motzkinLevelMvSeries R k₂ l₂) =
      MvPowerSeries.coeff e
        (∑ r ∈ Finset.range (e.degree + 1),
          motzkinLevelWeightSum
            (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
            (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i)) r k₁ l₁ *
          motzkinLevelWeightSum
            (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar R))
            (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i))
            (e.degree - r) k₂ l₂) := by
  rw [MvPowerSeries.coeff_mul, map_sum,
    Finset.sum_congr rfl fun r _ ↦ MvPowerSeries.coeff_mul _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  have hdeg : uv.1.degree + uv.2.degree = e.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp huv]
  rw [Finset.sum_eq_single uv.1.degree
    (fun r _ hr ↦ by rw [coeff_motzkinLevelWeightSum_X_ne R (Ne.symm hr), zero_mul])
    (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn),
    show e.degree - uv.1.degree = uv.2.degree by omega,
    ← coeff_motzkinLevelMvSeries_eq_weightSum, ← coeff_motzkinLevelMvSeries_eq_weightSum]

/-- Master recurrence (`eq.master.3`) in `MvPowerSeries FlajoletVar R`:
`(1 - X (.c k) - X (.a k) * X (.b (k + 1)) * f_{k + 1}) * f_k = 1`. -/
theorem motzkinLevelMvSeries_self_mul_shift (R : Type*) [CommRing R] (k : ℕ) :
    (1 - MvPowerSeries.X (.c k) -
        MvPowerSeries.X (.a k) * MvPowerSeries.X (.b (k + 1)) *
          motzkinLevelMvSeries R (k + 1) (k + 1)) *
      motzkinLevelMvSeries R k k = 1 := by
  let aX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.a i)
  let bX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.b i)
  let cX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.c i)
  suffices h : motzkinLevelMvSeries R k k =
      1 + cX k * motzkinLevelMvSeries R k k +
        aX k * bX (k + 1) *
          (motzkinLevelMvSeries R (k + 1) (k + 1) * motzkinLevelMvSeries R k k) by
    dsimp only [aX, bX, cX] at h
    linear_combination h
  ext d
  by_cases hd0 : d.degree = 0
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
    dsimp only [aX, bX, cX]
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_motzkinLevelMvSeries, ite_true, map_add, map_one, map_mul,
      MvPowerSeries.constantCoeff_X, zero_mul, add_zero]
  · obtain ⟨p, hdp⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hc1 : MvPowerSeries.coeff d (1 : MvPowerSeries FlajoletVar R) = 0 := by
      rw [MvPowerSeries.coeff_one, ite_eq_right]; rintro rfl; simp at hd0
    have hcX : MvPowerSeries.coeff d (cX k * motzkinLevelMvSeries R k k) =
        MvPowerSeries.coeff d (cX k * motzkinLevelWeightSum aX bX cX p k k) := by
      simp only [cX, coeff_X_mul_eq]
      split_ifs with hs
      · have hdeg := degree_sub_single_one hs
        rw [coeff_motzkinLevelMvSeries_eq_weightSum, show (d - _).degree = p by omega]
      · rfl
    have hab : MvPowerSeries.coeff d
        (aX k * bX (k + 1) *
          (motzkinLevelMvSeries R (k + 1) (k + 1) * motzkinLevelMvSeries R k k)) =
        MvPowerSeries.coeff d
          (∑ r ∈ Finset.range p,
            motzkinLevelWeightSum aX bX cX r (k + 1) (k + 1) *
              (aX k * bX (k + 1) * motzkinLevelWeightSum aX bX cX (p - 1 - r) k k)) := by
      have hcomm : ∀ x y : MvPowerSeries FlajoletVar R,
          x * (aX k * bX (k + 1) * y) = aX k * (bX (k + 1) * (x * y)) := fun _ _ ↦ by ring
      rw [mul_assoc (aX k) (bX (k + 1)), Finset.sum_congr rfl fun r _ ↦ hcomm _ _,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [aX, bX, coeff_X_mul_eq]
      by_cases ha : Finsupp.single (FlajoletVar.a k) 1 ≤ d
      · rw [ite_eq_left ha, ite_eq_left ha]
        by_cases hb :
            Finsupp.single (FlajoletVar.b (k + 1)) 1 ≤ d - Finsupp.single (FlajoletVar.a k) 1
        · rw [ite_eq_left hb, ite_eq_left hb]
          cases p with
          | zero =>
            exfalso
            have h1 := degree_sub_single_one ha
            have h2 := degree_sub_single_one hb
            omega
          | succ p' =>
            have h1 := degree_sub_single_one ha
            have h2 := degree_sub_single_one hb
            have hed :
                (d - Finsupp.single (FlajoletVar.a k) 1 -
                  Finsupp.single (FlajoletVar.b (k + 1)) 1).degree = p' := by
              omega
            rw [coeff_mvSeries_mul_mvSeries R (k + 1) (k + 1) k k _, hed]
            congr 1
        · rw [ite_eq_right hb, ite_eq_right hb]
      · rw [ite_eq_right ha, ite_eq_right ha]
    rw [coeff_motzkinLevelMvSeries_eq_weightSum, hdp, motzkinLevelWeightSum_self_succ,
      map_add, map_add, map_add, hc1, zero_add]
    exact congr_arg₂ (· + ·) hcX.symm hab.symm

/-- Product form of Flajolet's master theorem in `MvPowerSeries FlajoletVar R`. -/
theorem motzkinLevelMvSeries_self_mul_cfLimit (R : Type*) [CommRing R] (k : ℕ) :
    motzkinLevelMvSeries R k k *
      MvPowerSeries.cfLimit (fun j ↦ 1 - MvPowerSeries.X (.c (k + j)))
        (fun j ↦ -(MvPowerSeries.X (.a (k + j)) * MvPowerSeries.X (.b (k + j + 1)))) = 1 := by
  let A : ℕ → MvPowerSeries FlajoletVar R := fun j ↦ 1 - MvPowerSeries.X (.c (k + j))
  let B : ℕ → MvPowerSeries FlajoletVar R :=
    fun j ↦ -(MvPowerSeries.X (.a (k + j)) * MvPowerSeries.X (.b (k + j + 1)))
  let g : ℕ → MvPowerSeries FlajoletVar R :=
    fun j ↦ Ring.inverse (motzkinLevelMvSeries R (k + j) (k + j))
  have hf_u : ∀ j, IsUnit (motzkinLevelMvSeries R (k + j) (k + j)) :=
    fun j ↦ isUnit_motzkinLevelMvSeries_self R (k + j)
  have hg : ∀ j, g j = A j + B j * Ring.inverse (g (j + 1)) := fun j ↦ by
    have h1 : (A j + B j * Ring.inverse (g (j + 1))) *
        motzkinLevelMvSeries R (k + j) (k + j) =
        g j * motzkinLevelMvSeries R (k + j) (k + j) := by
      rw [Ring.inverse_inverse (hf_u (j + 1)), Ring.inverse_mul_cancel _ (hf_u j)]
      simpa only [A, B, Nat.add_assoc, sub_eq_add_neg, neg_mul] using
        motzkinLevelMvSeries_self_mul_shift R (k + j)
    exact ((hf_u j).mul_right_cancel h1).symm
  rw [← MvPowerSeries.eq_cfLimit_of_shift (fun j ↦ by simp [A]) (fun j ↦ by simp [B]) hg]
  simpa only [g, Nat.add_zero] using Ring.mul_inverse_cancel _ (hf_u 0)

/-- **Flajolet's master continued-fraction theorem** in `MvPowerSeries FlajoletVar R`:
`motzkinLevelMvSeries R k k` equals `Ring.inverse (MvPowerSeries.cfLimit ...)` with partial
denominators `1 - X (.c (k + j))` and partial numerators `-(X (.a (k + j)) * X (.b (k + j + 1)))`.
-/
theorem motzkinLevelMvSeries_self_eq_cfLimit (R : Type*) [CommRing R] (k : ℕ) :
    motzkinLevelMvSeries R k k =
      Ring.inverse (MvPowerSeries.cfLimit (fun j ↦ 1 - MvPowerSeries.X (.c (k + j)))
        (fun j ↦ -(MvPowerSeries.X (.a (k + j)) * MvPowerSeries.X (.b (k + j + 1))))) := by
  let L := MvPowerSeries.cfLimit (fun j ↦ (1 : MvPowerSeries FlajoletVar R) -
      MvPowerSeries.X (.c (k + j)))
    (fun j ↦ -(MvPowerSeries.X (.a (k + j)) * MvPowerSeries.X (.b (k + j + 1))))
  have hLu : IsUnit L := MvPowerSeries.isUnit_cfLimit (by simp) (by simp)
  exact hLu.mul_right_cancel
    ((motzkinLevelMvSeries_self_mul_cfLimit R k).trans (Ring.inverse_mul_cancel L hLu).symm)

/-! ### Multivariate off-diagonal recurrences and Goulden--Jackson--Viennot factorization -/

/-- Right-side recurrence for `motzkinLevelMvSeries R k l` when `l < k`: first visit to height `l`
via a down-step `l + 1 → l`. -/
theorem motzkinLevelMvSeries_recurrence_gt_right (R : Type*) [CommSemiring R]
    {k l : ℕ} (hlk : l < k) :
    motzkinLevelMvSeries R k l =
      motzkinLevelMvSeries R k (l + 1) * MvPowerSeries.X (.b (l + 1)) *
        motzkinLevelMvSeries R l l := by
  let aX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.a i)
  let bX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.b i)
  let cX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.c i)
  ext d
  rw [coeff_motzkinLevelMvSeries_eq_weightSum, motzkinLevelWeightSum_eq_above,
    show min k l = l from min_eq_right (le_of_lt hlk),
    motzkinLevelAboveWeightSum_first_drop aX bX cX d.degree hlk,
    show motzkinLevelMvSeries R k (l + 1) * MvPowerSeries.X (.b (l + 1)) *
        motzkinLevelMvSeries R l l =
      MvPowerSeries.X (.b (l + 1)) *
        (motzkinLevelMvSeries R k (l + 1) * motzkinLevelMvSeries R l l) by ring,
    coeff_X_mul_eq]
  split_ifs with hb
  · have hdeg := degree_sub_single_one hb
    obtain ⟨p, hdp⟩ : ∃ p, d.degree = p + 1 :=
      ⟨(d - Finsupp.single (FlajoletVar.b (l + 1)) 1).degree, hdeg.symm⟩
    have hed : (d - Finsupp.single (FlajoletVar.b (l + 1)) 1).degree = p := by omega
    rw [hdp, Nat.add_sub_cancel, coeff_mvSeries_mul_mvSeries, hed]
    have hcomm : ∀ r ∈ Finset.range (p + 1),
        motzkinLevelAboveWeightSum aX bX cX r (l + 1) k (l + 1) *
          (bX (l + 1) * motzkinLevelAboveWeightSum aX bX cX (p - r) l l l) =
        MvPowerSeries.X (.b (l + 1)) *
          (motzkinLevelWeightSum aX bX cX r k (l + 1) *
            motzkinLevelWeightSum aX bX cX (p - r) l l) := fun r _ ↦ by
      simp only [bX, motzkinLevelWeightSum_eq_above,
        show min k (l + 1) = l + 1 from min_eq_right hlk, min_self]
      ring
    rw [Finset.sum_congr rfl hcomm, ← Finset.mul_sum, coeff_X_mul_eq, ite_eq_left hb]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [show motzkinLevelAboveWeightSum aX bX cX r (l + 1) k (l + 1) *
          (bX (l + 1) * motzkinLevelAboveWeightSum aX bX cX (d.degree - 1 - r) l l l) =
        MvPowerSeries.X (.b (l + 1)) *
          (motzkinLevelAboveWeightSum aX bX cX r (l + 1) k (l + 1) *
            motzkinLevelAboveWeightSum aX bX cX (d.degree - 1 - r) l l l) by simp [bX]; ring,
      coeff_X_mul_eq, ite_eq_right hb]

private lemma motzkinLevelAboveWeightSum_last_rise {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (p : ℕ) {k l : ℕ} (hkl : k < l) :
    motzkinLevelAboveWeightSum a b c p k k l =
      ∑ r ∈ Finset.range p,
        motzkinLevelAboveWeightSum a b c r k k k *
          (a k * motzkinLevelAboveWeightSum a b c (p - 1 - r) (k + 1) (k + 1) l) := by
  have hrev := motzkinLevelWeightSum_reverse a b c p k l
  rw [motzkinLevelWeightSum_eq_above, motzkinLevelWeightSum_eq_above,
    show min l k = k from min_eq_right (le_of_lt hkl),
    show min k l = k from min_eq_left (le_of_lt hkl)] at hrev
  rw [← hrev, motzkinLevelAboveWeightSum_first_drop (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c p hkl]
  have h1 : ∀ s, motzkinLevelAboveWeightSum (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c s
      (k + 1) l (k + 1) = motzkinLevelAboveWeightSum a b c s (k + 1) (k + 1) l := fun s ↦ by
    have hr := motzkinLevelWeightSum_reverse a b c s (k + 1) l
    rwa [motzkinLevelWeightSum_eq_above, motzkinLevelWeightSum_eq_above,
      show min l (k + 1) = k + 1 from min_eq_right hkl,
      show min (k + 1) l = k + 1 from min_eq_left hkl] at hr
  have h2 : ∀ s, motzkinLevelAboveWeightSum (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c s k k k =
      motzkinLevelAboveWeightSum a b c s k k k := fun s ↦ by
    have hr := motzkinLevelWeightSum_self_reverse a b c s k
    rwa [motzkinLevelWeightSum_eq_above, motzkinLevelWeightSum_eq_above, min_self] at hr
  cases p with
  | zero => simp
  | succ p' =>
    have hcongrL :
        (∑ r ∈ Finset.range (p' + 1),
          motzkinLevelAboveWeightSum (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c r
            (k + 1) l (k + 1) *
          (a (k + 1 - 1) * motzkinLevelAboveWeightSum (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c
            (p' + 1 - 1 - r) k k k)) =
        ∑ r ∈ Finset.range (p' + 1),
          motzkinLevelAboveWeightSum a b c (p' - r) k k k *
            (a k * motzkinLevelAboveWeightSum a b c r (k + 1) (k + 1) l) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h1, h2, Nat.add_sub_cancel, show p' + 1 - 1 - r = p' - r by omega]
      ring
    have hcongrR :
        (∑ r ∈ Finset.range (p' + 1),
          motzkinLevelAboveWeightSum a b c r k k k *
            (a k * motzkinLevelAboveWeightSum a b c (p' + 1 - 1 - r) (k + 1) (k + 1) l)) =
        ∑ r ∈ Finset.range (p' + 1),
          motzkinLevelAboveWeightSum a b c (p' - r) k k k *
            (a k * motzkinLevelAboveWeightSum a b c r (k + 1) (k + 1) l) := by
      have hrefl := (Finset.sum_range_reflect
        (fun r ↦ motzkinLevelAboveWeightSum a b c (p' - r) k k k *
          (a k * motzkinLevelAboveWeightSum a b c r (k + 1) (k + 1) l)) (p' + 1))
      rw [← hrefl]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrp : r < p' + 1 := Finset.mem_range.mp hr
      rw [show p' + 1 - 1 - r = p' - r by omega, show p' - (p' - r) = r by omega]
    rw [hcongrL, hcongrR]

/-- Off-diagonal recurrence for `motzkinLevelMvSeries R k l` when `k < l`:
last visit to height `k` followed by an up-step `k → k + 1`. -/
theorem motzkinLevelMvSeries_recurrence_lt (R : Type*) [CommSemiring R]
    {k l : ℕ} (hkl : k < l) :
    motzkinLevelMvSeries R k l =
      motzkinLevelMvSeries R k k * MvPowerSeries.X (.a k) *
        motzkinLevelMvSeries R (k + 1) l := by
  let aX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.a i)
  let bX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.b i)
  let cX : ℕ → MvPowerSeries FlajoletVar R := fun i ↦ MvPowerSeries.X (.c i)
  ext d
  rw [coeff_motzkinLevelMvSeries_eq_weightSum, motzkinLevelWeightSum_eq_above,
    show min k l = k from min_eq_left (le_of_lt hkl),
    motzkinLevelAboveWeightSum_last_rise aX bX cX d.degree hkl,
    show motzkinLevelMvSeries R k k * MvPowerSeries.X (.a k) *
        motzkinLevelMvSeries R (k + 1) l =
      MvPowerSeries.X (.a k) *
        (motzkinLevelMvSeries R k k * motzkinLevelMvSeries R (k + 1) l) by ring,
    coeff_X_mul_eq]
  split_ifs with ha
  · have hdeg := degree_sub_single_one ha
    obtain ⟨p, hdp⟩ : ∃ p, d.degree = p + 1 :=
      ⟨(d - Finsupp.single (FlajoletVar.a k) 1).degree, hdeg.symm⟩
    have hed : (d - Finsupp.single (FlajoletVar.a k) 1).degree = p := by omega
    rw [hdp, Nat.add_sub_cancel, coeff_mvSeries_mul_mvSeries, hed]
    have hcomm : ∀ r ∈ Finset.range (p + 1),
        motzkinLevelAboveWeightSum aX bX cX r k k k *
          (aX k * motzkinLevelAboveWeightSum aX bX cX (p - r) (k + 1) (k + 1) l) =
        MvPowerSeries.X (.a k) *
          (motzkinLevelWeightSum aX bX cX r k k *
            motzkinLevelWeightSum aX bX cX (p - r) (k + 1) l) := fun r _ ↦ by
      simp only [aX, motzkinLevelWeightSum_eq_above,
        show min (k + 1) l = k + 1 from min_eq_left hkl, min_self]
      ring
    rw [Finset.sum_congr rfl hcomm, ← Finset.mul_sum, coeff_X_mul_eq, ite_eq_left ha]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [show motzkinLevelAboveWeightSum aX bX cX r k k k *
          (aX k * motzkinLevelAboveWeightSum aX bX cX (d.degree - 1 - r) (k + 1) (k + 1) l) =
        MvPowerSeries.X (.a k) *
          (motzkinLevelAboveWeightSum aX bX cX r k k k *
            motzkinLevelAboveWeightSum aX bX cX (d.degree - 1 - r) (k + 1) (k + 1) l) by
        simp [aX]; ring,
      coeff_X_mul_eq, ite_eq_right ha]

/-- **Goulden--Jackson--Viennot product formula** in `MvPowerSeries FlajoletVar R` for `k ≤ l`. -/
theorem motzkinLevelMvSeries_eq_prod_of_le (R : Type*) [CommSemiring R] {k l : ℕ} (hkl : k ≤ l) :
    motzkinLevelMvSeries R k l =
      (∏ j ∈ Finset.Ico k l, motzkinLevelMvSeries R j j * MvPowerSeries.X (.a j)) *
        motzkinLevelMvSeries R l l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [motzkinLevelMvSeries_recurrence_lt R (by omega : k < k + (d + 1)),
      show k + (d + 1) = (k + 1) + d by omega, ih (k := k + 1) (by omega),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : k < (k + 1) + d)]
    ring

/-- **Goulden--Jackson--Viennot product formula** in `MvPowerSeries FlajoletVar R` for `l ≤ k`. -/
theorem motzkinLevelMvSeries_eq_prod_of_ge (R : Type*) [CommSemiring R] {k l : ℕ} (hlk : l ≤ k) :
    motzkinLevelMvSeries R k l =
      motzkinLevelMvSeries R k k *
        ∏ j ∈ Finset.Ico l k, MvPowerSeries.X (.b (j + 1)) * motzkinLevelMvSeries R j j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    rw [motzkinLevelMvSeries_recurrence_gt_right R (by omega : l < l + (d + 1)),
      show l + (d + 1) = (l + 1) + d by omega, ih (l := l + 1) (by omega),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : l < (l + 1) + d)]
    ring

/-- Left-side recurrence for `motzkinLevelMvSeries R k l` when `l < k`:
first exit below `k` via a down-step `k → k - 1`. -/
theorem motzkinLevelMvSeries_recurrence_gt (R : Type*) [CommSemiring R] {k l : ℕ} (hlk : l < k) :
    motzkinLevelMvSeries R k l =
      motzkinLevelMvSeries R k k * MvPowerSeries.X (.b k) * motzkinLevelMvSeries R (k - 1) l := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, motzkinLevelMvSeries_eq_prod_of_ge R (le_of_lt hlk),
    motzkinLevelMvSeries_eq_prod_of_ge R (Nat.le_of_lt_succ hlk),
    Finset.prod_Ico_succ_top (Nat.le_of_lt_succ hlk)]
  ring

/-- Unified **Goulden--Jackson--Viennot off-diagonal factorization** in
`MvPowerSeries FlajoletVar R`. -/
theorem motzkinLevelMvSeries_eq_prod (R : Type*) [CommSemiring R] (k l : ℕ) :
    motzkinLevelMvSeries R k l =
      if k ≤ l then
        (∏ j ∈ Finset.Ico k l, motzkinLevelMvSeries R j j * MvPowerSeries.X (.a j)) *
          motzkinLevelMvSeries R l l
      else
        motzkinLevelMvSeries R k k *
          ∏ j ∈ Finset.Ico l k, MvPowerSeries.X (.b (j + 1)) * motzkinLevelMvSeries R j j := by
  split_ifs with h
  · exact motzkinLevelMvSeries_eq_prod_of_le R h
  · exact motzkinLevelMvSeries_eq_prod_of_ge R (le_of_not_ge h)

/-! ### Multivariate substitution and univariate power-series specializations -/

/-- Substitution family assigning `A i` to `.a i`, `B i` to `.b i`, and `C i` to `.c i`. -/
def flajoletSubst {S : Type*} (A B C : ℕ → S) : FlajoletVar → S
  | .a i => A i
  | .b i => B i
  | .c i => C i

@[simp, grind =] theorem flajoletSubst_a {S : Type*} (A B C : ℕ → S) (i : ℕ) :
    flajoletSubst A B C (.a i) = A i := (rfl)

@[simp, grind =] theorem flajoletSubst_b {S : Type*} (A B C : ℕ → S) (i : ℕ) :
    flajoletSubst A B C (.b i) = B i := (rfl)

@[simp, grind =] theorem flajoletSubst_c {S : Type*} (A B C : ℕ → S) (i : ℕ) :
    flajoletSubst A B C (.c i) = C i := (rfl)

/-- Substituting any `HasSubst` family `flajoletSubst A B C` with zero constant coefficients into
`motzkinLevelMvSeries R k k` yields `Ring.inverse (MvPowerSeries.cfLimit ...)`. -/
theorem subst_motzkinLevelMvSeries_self {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {τ : Type*} {A Bw C : ℕ → MvPowerSeries τ B}
    (hS : MvPowerSeries.HasSubst (flajoletSubst A Bw C))
    (hA : ∀ i, MvPowerSeries.constantCoeff (A i) = 0)
    (hB : ∀ i, MvPowerSeries.constantCoeff (Bw i) = 0)
    (hC : ∀ i, MvPowerSeries.constantCoeff (C i) = 0) (k : ℕ) :
    MvPowerSeries.subst (flajoletSubst A Bw C) (motzkinLevelMvSeries R k k) =
      Ring.inverse (MvPowerSeries.cfLimit (fun j ↦ 1 - C (k + j))
        (fun j ↦ -(A (k + j) * Bw (k + j + 1)))) := by
  have hg0 : ∀ v, MvPowerSeries.constantCoeff (flajoletSubst A Bw C v) = 0 := fun v ↦ by
    cases v <;> simp [hA, hB, hC]
  let a0 : ℕ → MvPowerSeries FlajoletVar R := fun j ↦ 1 - MvPowerSeries.X (.c (k + j))
  let b0 : ℕ → MvPowerSeries FlajoletVar R :=
    fun j ↦ -(MvPowerSeries.X (.a (k + j)) * MvPowerSeries.X (.b (k + j + 1)))
  have huL : IsUnit (MvPowerSeries.cfLimit a0 b0) :=
    MvPowerSeries.isUnit_cfLimit (by simp [a0]) (by simp [b0])
  rw [motzkinLevelMvSeries_self_eq_cfLimit R k, ← MvPowerSeries.substAlgHom_apply hS,
    huL.map_ringInverse (MvPowerSeries.substAlgHom hS),
    MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_cfLimit hS hg0 (fun j ↦ by simp [a0]) (fun j ↦ by simp [b0])]
  refine congrArg Ring.inverse (congr_arg₂ MvPowerSeries.cfLimit ?_ ?_)
  · funext j
    simp only [a0, ← MvPowerSeries.substAlgHom_apply hS, map_sub, map_one,
      MvPowerSeries.substAlgHom_X, flajoletSubst_c]
  · funext j
    simp only [b0, ← MvPowerSeries.substAlgHom_apply hS, map_neg, map_mul,
      MvPowerSeries.substAlgHom_X, flajoletSubst_a, flajoletSubst_b]

/-- Substituting any `HasSubst` family `flajoletSubst A B C` with zero constant coefficients into
`motzkinLevelMvSeries R k l` factors into the Goulden--Jackson--Viennot product of substituted
diagonal series. -/
theorem subst_motzkinLevelMvSeries {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {τ : Type*} {A Bw C : ℕ → MvPowerSeries τ B}
    (hS : MvPowerSeries.HasSubst (flajoletSubst A Bw C)) (k l : ℕ) :
    MvPowerSeries.subst (flajoletSubst A Bw C) (motzkinLevelMvSeries R k l) =
      if k ≤ l then
        (∏ j ∈ Finset.Ico k l,
            MvPowerSeries.subst (flajoletSubst A Bw C) (motzkinLevelMvSeries R j j) * A j) *
          MvPowerSeries.subst (flajoletSubst A Bw C) (motzkinLevelMvSeries R l l)
      else
        MvPowerSeries.subst (flajoletSubst A Bw C) (motzkinLevelMvSeries R k k) *
          ∏ j ∈ Finset.Ico l k,
            Bw (j + 1) *
              MvPowerSeries.subst (flajoletSubst A Bw C) (motzkinLevelMvSeries R j j) := by
  rw [motzkinLevelMvSeries_eq_prod R k l]
  split_ifs
  · rw [MvPowerSeries.subst_mul hS]
    congr 1
    rw [← MvPowerSeries.substAlgHom_apply hS, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPowerSeries.substAlgHom_apply hS, MvPowerSeries.subst_mul hS, MvPowerSeries.subst_X hS]
    rfl
  · rw [MvPowerSeries.subst_mul hS]
    congr 1
    rw [← MvPowerSeries.substAlgHom_apply hS, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPowerSeries.substAlgHom_apply hS, MvPowerSeries.subst_mul hS, MvPowerSeries.subst_X hS]
    rfl

section CutoffSubst

/-- Height-cutoff substitution family assigning `A i`, `B i`, `C i` for indices `i < N` and `0`
above `N`, yielding an unconditionally `HasSubst` family on the infinite alphabet `FlajoletVar`. -/
def flajoletCutoffSubst {S : Type*} [Zero S] (N : ℕ) (A B C : ℕ → S) : FlajoletVar → S
  | .a i => if i < N then A i else 0
  | .b i => if i < N then B i else 0
  | .c i => if i < N then C i else 0

@[simp, grind =] theorem flajoletCutoffSubst_a {S : Type*} [Zero S] (N : ℕ) (A B C : ℕ → S)
    (i : ℕ) : flajoletCutoffSubst N A B C (.a i) = if i < N then A i else 0 := (rfl)

@[simp, grind =] theorem flajoletCutoffSubst_b {S : Type*} [Zero S] (N : ℕ) (A B C : ℕ → S)
    (i : ℕ) : flajoletCutoffSubst N A B C (.b i) = if i < N then B i else 0 := (rfl)

@[simp, grind =] theorem flajoletCutoffSubst_c {S : Type*} [Zero S] (N : ℕ) (A B C : ℕ → S)
    (i : ℕ) : flajoletCutoffSubst N A B C (.c i) = if i < N then C i else 0 := (rfl)

private lemma flajoletCutoffSubst_finite_support {B τ : Type*} [CommRing B] (N : ℕ)
    (A Bw C : ℕ → MvPowerSeries τ B) :
    {v : FlajoletVar | flajoletCutoffSubst N A Bw C v ≠ 0}.Finite := by
  let finSet : Finset FlajoletVar :=
    ((Finset.range N).image .a) ∪ ((Finset.range N).image .b) ∪ ((Finset.range N).image .c)
  refine finSet.finite_toSet.subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq] at hv
  cases v with
  | a i =>
    have hi : i < N := by by_contra h; exact hv (by simp [h])
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))))
  | b i =>
    have hi : i < N := by by_contra h; exact hv (by simp [h])
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))))
  | c i =>
    have hi : i < N := by by_contra h; exact hv (by simp [h])
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))

/-- Every cutoff substitution `flajoletCutoffSubst N A Bw C` with zero constant coefficients
satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_flajoletCutoffSubst {B τ : Type*} [CommRing B] (N : ℕ)
    {A Bw C : ℕ → MvPowerSeries τ B}
    (hA : ∀ i, MvPowerSeries.constantCoeff (A i) = 0)
    (hB : ∀ i, MvPowerSeries.constantCoeff (Bw i) = 0)
    (hC : ∀ i, MvPowerSeries.constantCoeff (C i) = 0) :
    MvPowerSeries.HasSubst (flajoletCutoffSubst N A Bw C) := by
  refine ⟨fun v ↦ ?_, fun d ↦ ?_⟩
  · cases v with
    | a i => by_cases hi : i < N <;> simp [hi, hA, IsNilpotent.zero]
    | b i => by_cases hi : i < N <;> simp [hi, hB, IsNilpotent.zero]
    | c i => by_cases hi : i < N <;> simp [hi, hC, IsNilpotent.zero]
  · refine (flajoletCutoffSubst_finite_support N A Bw C).subset fun v hv ↦ ?_
    rw [Set.mem_ofPred_eq] at hv ⊢
    intro h0
    exact hv (by simp [h0])

private lemma weight3_cutoff_eq {R : Type*} [CommRing R] {N p k l : ℕ} (a b c : ℕ → R)
    (hp : k + p < N) (ω : MotzkinPath p k l) :
    ω.weight3 (fun i ↦ if i < N then a i else 0) (fun i ↦ if i < N then b i else 0)
        (fun i ↦ if i < N then c i else 0) =
      ω.weight3 a b c := by
  rw [ω.weight3_eq_prod, ω.weight3_eq_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hlt : ω.height t.castSucc < N :=
    lt_of_le_of_lt (ω.height_le_add t.castSucc) (by have := t.isLt; omega)
  cases ω.step t <;> simp [hlt]

/-- Cutoff-weighted path sums agree with full path sums for all path lengths `p` with `k + p < N`.
-/
theorem motzkinLevelWeightSum_cutoff_eq {R : Type*} [CommRing R] {N p k l : ℕ} (a b c : ℕ → R)
    (hp : k + p < N) :
    motzkinLevelWeightSum (fun i ↦ if i < N then a i else 0)
        (fun i ↦ if i < N then b i else 0) (fun i ↦ if i < N then c i else 0) p k l =
      motzkinLevelWeightSum a b c p k l := by
  rw [motzkinLevelWeightSum_def, motzkinLevelWeightSum_def]
  exact Finset.sum_congr rfl fun ω _ ↦ weight3_cutoff_eq a b c hp ω.1

end CutoffSubst

section UnivariateEval

/-- Univariate level-`k → l` Motzkin path generating series with weights `(a, b, c) : ℕ → R`,
defined directly on `Combinatorics.motzkinLevelSeries`. -/
def motzkinEvalSeries {R : Type*} [Semiring R] (a b c : ℕ → R) (k l : ℕ) : R⟦X⟧ :=
  motzkinLevelSeries a b c k l

theorem motzkinEvalSeries_def {R : Type*} [Semiring R] (a b c : ℕ → R) (k l : ℕ) :
    motzkinEvalSeries a b c k l = motzkinLevelSeries a b c k l := (rfl)

@[simp, grind =] theorem coeff_motzkinEvalSeries {R : Type*} [Semiring R]
    (a b c : ℕ → R) (p k l : ℕ) :
    PowerSeries.coeff p (motzkinEvalSeries a b c k l) = motzkinLevelWeightSum a b c p k l := by
  rw [motzkinEvalSeries_def, coeff_motzkinLevelSeries]

/-- **Flajolet's master continued-fraction theorem** for `motzkinEvalSeries` in `R⟦X⟧`, obtained
via finite-cutoff substitution from `motzkinLevelMvSeries` and bridged to `PowerSeries.cfLimit`. -/
theorem motzkinEvalSeries_self_eq_cfLimit {R : Type*} [CommRing R] (a b c : ℕ → R) (k : ℕ) :
    motzkinEvalSeries a b c k k =
      Ring.inverse (PowerSeries.cfLimit (fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X)
        (fun j ↦ -(PowerSeries.C (a (k + j) * b (k + j + 1)) * PowerSeries.X ^ 2))) := by
  rw [motzkinEvalSeries_def, motzkinLevelSeries_self_eq_cfLimit]

/-- **Goulden--Jackson--Viennot off-diagonal factorization** for `motzkinEvalSeries` in `R⟦X⟧`. -/
theorem motzkinEvalSeries_eq_prod {R : Type*} [CommRing R] (a b c : ℕ → R) (k l : ℕ) :
    motzkinEvalSeries a b c k l =
      if k ≤ l then
        (∏ j ∈ Finset.Ico k l,
            motzkinEvalSeries a b c j j * (PowerSeries.C (a j) * PowerSeries.X)) *
          motzkinEvalSeries a b c l l
      else
        motzkinEvalSeries a b c k k *
          ∏ j ∈ Finset.Ico l k,
            PowerSeries.C (b (j + 1)) * PowerSeries.X * motzkinEvalSeries a b c j j := by
  simpa only [motzkinEvalSeries_def] using motzkinLevelSeries_eq_prod a b c k l

/-- Exact coefficient identity equating `[X^p]` of the inverted `PowerSeries.cfLimit` with
`motzkinLevelWeightSum a b c p k k`, proved via finite-cutoff `MvPowerSeries.subst` and the
`MvPowerSeries.cfLimit` bridge. -/
theorem coeff_inv_cfLimit_eq_sum_motzkinLevelWeightSum {R : Type*} [CommRing R] (a b c : ℕ → R)
    (k p : ℕ) :
    PowerSeries.coeff p
        (Ring.inverse (PowerSeries.cfLimit
          (fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X)
          (fun j ↦ -(PowerSeries.C (a (k + j) * b (k + j + 1)) * PowerSeries.X ^ 2)))) =
      motzkinLevelWeightSum a b c p k k := by
  rw [← motzkinEvalSeries_self_eq_cfLimit, coeff_motzkinEvalSeries]

/-- Coefficientwise cutoff-substitution check: substituting `(i < N ? w i * X : 0)` into
`motzkinLevelMvSeries R k k` reproduces `[X^p] motzkinEvalSeries a b c k k` for `N > k + p`. -/
theorem coeff_cutoffSubst_motzkinLevelMvSeries_self {R : Type*} [CommRing R] (a b c : ℕ → R)
    {N k p : ℕ} (hN : k + p < N) :
    PowerSeries.coeff p
        (MvPowerSeries.subst (flajoletCutoffSubst N
            (fun i ↦ (PowerSeries.C (a i) * PowerSeries.X : R⟦X⟧))
            (fun i ↦ PowerSeries.C (b i) * PowerSeries.X)
            (fun i ↦ PowerSeries.C (c i) * PowerSeries.X))
          (motzkinLevelMvSeries R k k)) =
      motzkinLevelWeightSum a b c p k k := by
  have h0 : ∀ s : ℕ → R, ∀ i,
      MvPowerSeries.constantCoeff (PowerSeries.C (s i) * PowerSeries.X) = 0 := fun s i ↦ by
    change PowerSeries.constantCoeff (PowerSeries.C (s i) * PowerSeries.X) = 0
    simp
  have hS := hasSubst_flajoletCutoffSubst N (h0 a) (h0 b) (h0 c)
  let aN : ℕ → R := fun i ↦ if i < N then a i else 0
  let bN : ℕ → R := fun i ↦ if i < N then b i else 0
  let cN : ℕ → R := fun i ↦ if i < N then c i else 0
  have hL_eq : MvPowerSeries.subst (flajoletCutoffSubst N
      (fun i ↦ (PowerSeries.C (a i) * PowerSeries.X : R⟦X⟧))
      (fun i ↦ PowerSeries.C (b i) * PowerSeries.X)
      (fun i ↦ PowerSeries.C (c i) * PowerSeries.X)) (motzkinLevelMvSeries R k k) =
      motzkinEvalSeries aN bN cN k k := by
    let A' : ℕ → R⟦X⟧ := fun i ↦ PowerSeries.C (aN i) * PowerSeries.X
    let B' : ℕ → R⟦X⟧ := fun i ↦ PowerSeries.C (bN i) * PowerSeries.X
    let C' : ℕ → R⟦X⟧ := fun i ↦ PowerSeries.C (cN i) * PowerSeries.X
    have hfl : flajoletCutoffSubst N
        (fun i ↦ (PowerSeries.C (a i) * PowerSeries.X : R⟦X⟧))
        (fun i ↦ PowerSeries.C (b i) * PowerSeries.X)
        (fun i ↦ PowerSeries.C (c i) * PowerSeries.X) = flajoletSubst A' B' C' := by
      funext v
      cases v <;> simp only [flajoletCutoffSubst, flajoletSubst, A', B', C', aN, bN, cN] <;>
        split_ifs <;> simp
    have hS' : MvPowerSeries.HasSubst (flajoletSubst A' B' C') := hfl ▸ hS
    have hA' : ∀ i, MvPowerSeries.constantCoeff (A' i) = 0 := fun i ↦ by
      change PowerSeries.constantCoeff (PowerSeries.C (aN i) * PowerSeries.X) = 0; simp
    have hB' : ∀ i, MvPowerSeries.constantCoeff (B' i) = 0 := fun i ↦ by
      change PowerSeries.constantCoeff (PowerSeries.C (bN i) * PowerSeries.X) = 0; simp
    have hC' : ∀ i, MvPowerSeries.constantCoeff (C' i) = 0 := fun i ↦ by
      change PowerSeries.constantCoeff (PowerSeries.C (cN i) * PowerSeries.X) = 0; simp
    rw [hfl, subst_motzkinLevelMvSeries_self hS' hA' hB' hC' k,
      motzkinEvalSeries_self_eq_cfLimit, ← MvPowerSeries.cfLimit_unit_eq_powerSeries]
    refine congrArg Ring.inverse (congr_arg₂ MvPowerSeries.cfLimit ?_ ?_)
    · funext j; simp [C']
    · funext j; simp only [A', B', map_mul]; ring
  rw [hL_eq, coeff_motzkinEvalSeries, motzkinLevelWeightSum_cutoff_eq a b c hN]

/-- Univariate generating series of level-`k → l` Motzkin paths with up-step weights `a _ = 1`. -/
def motzkinOneUpSeries {R : Type*} [Semiring R] (b c : ℕ → R) (k l : ℕ) : R⟦X⟧ :=
  motzkinLevelSeries (fun _ ↦ 1) b c k l

theorem motzkinOneUpSeries_def {R : Type*} [Semiring R] (b c : ℕ → R) (k l : ℕ) :
    motzkinOneUpSeries b c k l = motzkinLevelSeries (fun _ ↦ 1) b c k l := (rfl)

@[simp, grind =] theorem coeff_motzkinOneUpSeries {R : Type*} [Semiring R]
    (b c : ℕ → R) (p k l : ℕ) :
    PowerSeries.coeff p (motzkinOneUpSeries b c k l) =
      motzkinLevelWeightSum (fun _ ↦ 1) b c p k l := by
  rw [motzkinOneUpSeries_def, coeff_motzkinLevelSeries]

/-- When `k = 0 ∨ l = 0`, `motzkinOneUpSeries b c k l` is the ordinary `motzkinWeightSum` series.
-/
theorem coeff_motzkinOneUpSeries_of_zero {R : Type*} [CommSemiring R] (b c : ℕ → R) (p : ℕ)
    {k l : ℕ} (hkl : k = 0 ∨ l = 0) :
    PowerSeries.coeff p (motzkinOneUpSeries b c k l) = motzkinWeightSum c b p k l := by
  rw [coeff_motzkinOneUpSeries, motzkinLevelWeightSum_one_left_eq_motzkinWeightSum b c p hkl]

/-- **Flajolet's master continued-fraction theorem** for `motzkinOneUpSeries` (`a _ = 1`) in
`R⟦X⟧`. -/
theorem motzkinOneUpSeries_self_eq_cfLimit {R : Type*} [CommRing R] (b c : ℕ → R) (k : ℕ) :
    motzkinOneUpSeries b c k k =
      Ring.inverse (PowerSeries.cfLimit (fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X)
        (fun j ↦ -(PowerSeries.C (b (k + j + 1)) * PowerSeries.X ^ 2))) := by
  simpa only [motzkinOneUpSeries_def, motzkinEvalSeries_def, one_mul] using
    motzkinEvalSeries_self_eq_cfLimit (fun _ ↦ 1) b c k

/-- **Goulden--Jackson--Viennot off-diagonal factorization** for `motzkinOneUpSeries` in `R⟦X⟧`. -/
theorem motzkinOneUpSeries_eq_prod {R : Type*} [CommRing R] (b c : ℕ → R) (k l : ℕ) :
    motzkinOneUpSeries b c k l =
      if k ≤ l then
        (∏ j ∈ Finset.Ico k l, motzkinOneUpSeries b c j j * PowerSeries.X) *
          motzkinOneUpSeries b c l l
      else
        motzkinOneUpSeries b c k k *
          ∏ j ∈ Finset.Ico l k,
            PowerSeries.C (b (j + 1)) * PowerSeries.X * motzkinOneUpSeries b c j j := by
  simpa only [motzkinOneUpSeries_def, motzkinEvalSeries_def, map_one, one_mul] using
    motzkinEvalSeries_eq_prod (fun _ ↦ 1) b c k l

/-- At `k = 0`, `[X^p]` of the inverted `PowerSeries.cfLimit` with `a _ = 1` equals
`motzkinWeightSum c b p 0 0`. -/
theorem coeff_inv_cfLimit_eq_sum_motzkinWeightSum {R : Type*} [CommRing R] (b c : ℕ → R) (p : ℕ) :
    PowerSeries.coeff p
        (Ring.inverse (PowerSeries.cfLimit
          (fun j ↦ 1 - PowerSeries.C (c j) * PowerSeries.X)
          (fun j ↦ -(PowerSeries.C (b (j + 1)) * PowerSeries.X ^ 2)))) =
      motzkinWeightSum c b p 0 0 := by
  have h := coeff_inv_cfLimit_eq_sum_motzkinLevelWeightSum (fun _ ↦ 1) b c 0 p
  simpa only [Nat.zero_add, one_mul,
    motzkinLevelWeightSum_one_left_eq_motzkinWeightSum b c p (Or.inl rfl)] using h

end UnivariateEval

section Witnesses

private lemma coeff_succ_X_mul_local {R : Type*} [Semiring R] (n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun r s ↦
      PowerSeries.coeff r PowerSeries.X * PowerSeries.coeff s f), Finset.sum_eq_single 1
      (fun b _ hb ↦ by rw [PowerSeries.coeff_X, ite_eq_right hb, zero_mul])
      (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn)]
  simp

private lemma one_le_coeff_motzkinLevelMvSeries_of_witness {p k l : ℕ}
    {d : FlajoletVar →₀ ℕ} (ω : MotzkinLevelPath p k l) (hω : ω.1.flajoletDeg = d) :
    (1 : ℤ) ≤ MvPowerSeries.coeff d (motzkinLevelMvSeries ℤ k l) := by
  have hp : p = d.degree := hω ▸ ω.1.degree_flajoletDeg.symm
  subst hp
  rw [coeff_motzkinLevelMvSeries]
  have hsingle : (1 : ℤ) ≤ MvPowerSeries.coeff d
      (ω.1.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar ℤ))
        (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i))) := by
    rw [ω.1.weight3_X_eq_monomial ℤ, hω, MvPowerSeries.coeff_monomial_same]
  have hnonneg : ∀ τ : MotzkinLevelPath d.degree k l,
      0 ≤ MvPowerSeries.coeff d
        (τ.1.weight3 (fun i ↦ (MvPowerSeries.X (.a i) : MvPowerSeries FlajoletVar ℤ))
          (fun i ↦ MvPowerSeries.X (.b i)) (fun i ↦ MvPowerSeries.X (.c i))) := fun τ ↦ by
    rw [τ.1.weight3_X_eq_monomial ℤ, MvPowerSeries.coeff_monomial]
    split_ifs <;> norm_num
  exact hsingle.trans (Finset.single_le_sum (fun τ _ ↦ hnonneg τ) (Finset.mem_univ ω))

/-- Non-vacuity Catalan witness: with `a ≡ 1`, `b ≡ 1`, `c ≡ 0` over `ℤ`, the diagonal
`motzkinLevelWeightSum` at `0 → 0` yields Catalan counts `1, 0, 1, 0, 2, 0, 5` for lengths
`0 .. 6`, and the length-9 level Motzkin path has weight `a_0^2 a_1 b_1^2 b_2 c_0 c_1 c_2` in
`MvPowerSeries FlajoletVar ℤ`. -/
theorem motzkinLevelWeightSum_catalan_witnesses :
    motzkinLevelWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 0 0 0 = 1 ∧
      motzkinLevelWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 2 0 0 = 1 ∧
      motzkinLevelWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 4 0 0 = 2 ∧
      motzkinLevelWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 6 0 0 = 5 ∧
      MvPowerSeries.coeff
        (2 • Finsupp.single (.a 0) 1 + Finsupp.single (.a 1) 1 +
          2 • Finsupp.single (.b 1) 1 + Finsupp.single (.b 2) 1 +
          Finsupp.single (.c 0) 1 + Finsupp.single (.c 1) 1 + Finsupp.single (.c 2) 1)
        (motzkinLevelMvSeries ℤ 0 0) ≥ 1 := by
  let f : ℤ⟦X⟧ := motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 0 0
  have hf_rec : f = 1 + PowerSeries.X ^ 2 * (f * f) := by
    have hs := motzkinLevelSeries_self_mul_shift (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 0
    have hshift : motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 = f := by
      ext p
      rw [coeff_motzkinLevelSeries, coeff_motzkinLevelSeries, motzkinLevelWeightSum_shift,
        motzkinLevelWeightSum_shift]
      rfl
    rw [hshift] at hs
    simp only [map_zero, zero_mul, sub_zero, mul_one, map_one, one_mul] at hs
    linear_combination hs
  have hc0 : PowerSeries.coeff 0 f = 1 := by
    rw [coeff_motzkinLevelSeries, motzkinLevelWeightSum_zero]; simp
  have hc1 : PowerSeries.coeff 1 f = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hf_rec
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow'] at h
    simpa using h
  have hc2 : PowerSeries.coeff 2 f = 1 := by
    have h := congrArg (PowerSeries.coeff 2) hf_rec
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [hc0] using h
  have hc3 : PowerSeries.coeff 3 f = 0 := by
    have h := congrArg (PowerSeries.coeff 3) hf_rec
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [Finset.sum_range_succ, hc0, hc1] using h
  have hc4 : PowerSeries.coeff 4 f = 2 := by
    have h := congrArg (PowerSeries.coeff 4) hf_rec
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [Finset.sum_range_succ, hc0, hc1, hc2] using h
  have hc5 : PowerSeries.coeff 5 f = 0 := by
    have h := congrArg (PowerSeries.coeff 5) hf_rec
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [Finset.sum_range_succ, hc0, hc1, hc2, hc3] using h
  have hc6 : PowerSeries.coeff 6 f = 5 := by
    have h := congrArg (PowerSeries.coeff 6) hf_rec
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [Finset.sum_range_succ, hc0, hc1, hc2, hc3, hc4, hc5] using h
  refine ⟨(coeff_motzkinLevelSeries _ _ _ 0 0 0).symm.trans hc0,
    (coeff_motzkinLevelSeries _ _ _ 2 0 0).symm.trans hc2,
    (coeff_motzkinLevelSeries _ _ _ 4 0 0).symm.trans hc4,
    (coeff_motzkinLevelSeries _ _ _ 6 0 0).symm.trans hc6, ?_⟩
  let d : FlajoletVar →₀ ℕ :=
    2 • Finsupp.single (.a 0) 1 + Finsupp.single (.a 1) 1 +
      2 • Finsupp.single (.b 1) 1 + Finsupp.single (.b 2) 1 +
      Finsupp.single (.c 0) 1 + Finsupp.single (.c 1) 1 + Finsupp.single (.c 2) 1
  let ω0 : MotzkinPath 9 0 0 :=
    .cons .up (MotzkinStep.nextHeight?_up 0) <|
    .cons .down (MotzkinStep.nextHeight?_down_succ 0) <|
    .cons .level (MotzkinStep.nextHeight?_level 0) <|
    .cons .up (MotzkinStep.nextHeight?_up 0) <|
    .cons .up (MotzkinStep.nextHeight?_up 1) <|
    .cons .level (MotzkinStep.nextHeight?_level 2) <|
    .cons .down (MotzkinStep.nextHeight?_down_succ 1) <|
    .cons .level (MotzkinStep.nextHeight?_level 1) <|
    .cons .down (MotzkinStep.nextHeight?_down_succ 0) <| .nil 0
  have hω0_deg : ω0.flajoletDeg = d := by
    dsimp only [ω0]
    repeat rw [MotzkinPath.flajoletDeg_cons]
    rw [MotzkinPath.flajoletDeg_nil]
    simp only [MotzkinStep.flajoletDeg_up, MotzkinStep.flajoletDeg_down,
      MotzkinStep.flajoletDeg_level]
    ext v
    cases v with
    | a i =>
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [d]
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp [d]
        · simp [d, hi0.symm, hi1.symm]
    | b i =>
      rcases eq_or_ne i 1 with rfl | hi1
      · simp [d]
      · rcases eq_or_ne i 2 with rfl | hi2
        · simp [d]
        · simp [d, hi1.symm, hi2.symm]
    | c i =>
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [d]
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp [d]
        · rcases eq_or_ne i 2 with rfl | hi2
          · simp [d]
          · simp [d, hi0.symm, hi1.symm, hi2.symm]
  let ωL : MotzkinLevelPath 9 0 0 :=
    ⟨ω0, by simp only [min_self]; exact MotzkinPath.isLevelAt_zero _⟩
  exact one_le_coeff_motzkinLevelMvSeries_of_witness ωL hω0_deg

/-- Non-vacuity off-diagonal witness: with `a ≡ 1`, `b i = i`, `c ≡ 0` over `ℤ`, `[X^1]` and `[X^3]`
of `motzkinLevelSeries` from `0 → 1` equal `1` and `3`, matching the Goulden--Jackson--Viennot
factorization `f_0 * X * f_1`. -/
theorem motzkinLevelSeries_offdiag_witness :
    let f01 := motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ)) (fun _ ↦ 0) 0 1
    let f00 := motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ)) (fun _ ↦ 0) 0 0
    let f11 := motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ)) (fun _ ↦ 0) 1 1
    f01 = f00 * PowerSeries.X * f11 ∧
      PowerSeries.coeff 1 f01 = 1 ∧
      PowerSeries.coeff 3 f01 = 3 := by
  intro f01 f00 f11
  have hprod : f01 = f00 * PowerSeries.X * f11 := by
    have h := motzkinLevelSeries_recurrence_lt (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ)) (fun _ ↦ 0)
      (by omega : 0 < 1)
    simpa [f01, f00, f11] using h
  have h00_0 : PowerSeries.coeff 0 f00 = 1 := by simp [f00]
  have h00_1 : PowerSeries.coeff 1 f00 = 0 := by
    have h00 : f00 = 1 + PowerSeries.X ^ 2 * (f11 * f00) := by
      have hs' := motzkinLevelSeries_self_mul_shift (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ))
        (fun _ ↦ 0) 0
      simp only [Nat.zero_add, map_zero, zero_mul, sub_zero, Nat.cast_one, mul_one, map_one,
        one_mul] at hs'
      linear_combination hs'
    have h1 := congrArg (PowerSeries.coeff 1) h00
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow'] at h1
    simpa using h1
  have h00_2 : PowerSeries.coeff 2 f00 = 1 := by
    have h00 : f00 = 1 + PowerSeries.X ^ 2 * (f11 * f00) := by
      have hs' := motzkinLevelSeries_self_mul_shift (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ))
        (fun _ ↦ 0) 0
      simp only [Nat.zero_add, map_zero, zero_mul, sub_zero, Nat.cast_one, mul_one, map_one,
        one_mul] at hs'
      linear_combination hs'
    have h2 := congrArg (PowerSeries.coeff 2) h00
    rw [map_add, PowerSeries.coeff_one, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    have h11_0 : PowerSeries.coeff 0 f11 = 1 := by simp [f11]
    simpa [h11_0, h00_0] using h2
  have h11_0 : PowerSeries.coeff 0 f11 = 1 := by simp [f11]
  have h11_1 : PowerSeries.coeff 1 f11 = 0 := by
    let f22 := motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ)) (fun _ ↦ 0) 2 2
    have hs' := motzkinLevelSeries_self_mul_shift (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ))
      (fun _ ↦ 0) 1
    have h11 : f11 = 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 * (f22 * f11) := by
      simp only [map_zero, zero_mul, sub_zero, one_mul, Nat.cast_add, Nat.cast_one] at hs'
      have hs'' : (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * f22) * f11 = 1 := by
        simpa only [show (1 : ℤ) + 1 = 2 by norm_num] using hs'
      linear_combination hs''
    have h1 := congrArg (PowerSeries.coeff 1) h11
    rw [map_add, PowerSeries.coeff_one, mul_assoc (PowerSeries.C 2), PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow'] at h1
    simpa using h1
  have h11_2 : PowerSeries.coeff 2 f11 = 2 := by
    let f22 := motzkinLevelSeries (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ)) (fun _ ↦ 0) 2 2
    have hs' := motzkinLevelSeries_self_mul_shift (fun _ ↦ (1 : ℤ)) (fun i ↦ (i : ℤ))
      (fun _ ↦ 0) 1
    have h11 : f11 = 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 * (f22 * f11) := by
      simp only [map_zero, zero_mul, sub_zero, one_mul, Nat.cast_add, Nat.cast_one] at hs'
      have hs'' : (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * f22) * f11 = 1 := by
        simpa only [show (1 : ℤ) + 1 = 2 by norm_num] using hs'
      linear_combination hs''
    have h2 := congrArg (PowerSeries.coeff 2) h11
    have h22_0 : PowerSeries.coeff 0 f22 = 1 := by simp [f22]
    rw [map_add, PowerSeries.coeff_one, mul_assoc (PowerSeries.C 2), PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    simpa [h22_0, h11_0] using h2
  have hc1 : PowerSeries.coeff 1 f01 = 1 := by
    rw [hprod, show f00 * PowerSeries.X * f11 = PowerSeries.X * (f00 * f11) by ring,
      show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul_local, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [h00_0, h11_0]
  have hc3 : PowerSeries.coeff 3 f01 = 3 := by
    rw [hprod, show f00 * PowerSeries.X * f11 = PowerSeries.X * (f00 * f11) by ring,
      show (3 : ℕ) = 2 + 1 by rfl, coeff_succ_X_mul_local, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, h00_0, h00_1, h00_2, h11_0, h11_1, h11_2]
    norm_num
  refine ⟨hprod, hc1, hc3⟩

/-- Sharpness witness for the level condition `height ≥ k`: unrestricted `motzkinWeightSum` at
`p = 2, k = 1, l = 1` with unit weights equals `2` (since `(down, up)` visits height `0`), whereas
`motzkinLevelWeightSum` at level `1 → 1` equals `1`. -/
theorem motzkinLevelWeightSum_level_sharpness_witness :
    motzkinWeightSum (fun _ ↦ (0 : ℤ)) (fun _ ↦ 1) 2 1 1 = 2 ∧
      motzkinLevelWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 2 1 1 = 1 := by
  have h1 : motzkinWeightSum (fun _ ↦ (0 : ℤ)) (fun _ ↦ 1) 2 1 1 = 2 := by
    simp only [motzkinWeightSum_succ_left]
    simp
  have h2 : motzkinLevelWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 0) 2 1 1 = 1 := by
    rw [motzkinLevelWeightSum_shift]
    simp [min_self, MotzkinPath.weight3_one_left, ← motzkinWeightSum_def,
      motzkinWeightSum_succ_left]
  exact ⟨h1, h2⟩

end Witnesses

end Combinatorics

