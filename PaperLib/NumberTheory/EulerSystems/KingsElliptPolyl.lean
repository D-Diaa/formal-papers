/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Tactic

/-!
# Elliptic Polylogarithms, Torsion Specializations, and Syntomic Moment Towers

Algebraic, arithmetic, and $p$-adic interpolation foundations of the Beilinson-Levin-Kings
elliptic polylogarithm and Kato's weight-tower Eisenstein classes:
1. **Universal logarithmic pro-sheaf**: truncated symmetric fibers `Fin (n + 1) → R`, projections
   `logSheafProj`, unipotent monodromy `logSheafMonodromy`, residue split exact sequence, diagonal
   `[d]`-isogeny weight operators `logSheafWeightScale`, and `c`-smoothing `logSheafSmoothExt`.
2. **Torsion polylogarithm specialization**: Raabe's identity `polyl_bernoulli_raabe`, `c`-smoothed
   specialization `polylTorsionSpec` on `ZMod N × ZMod N`, `[M]`-isogeny distribution, parity, and
   smoothed zero-section residue vanishing.
3. **Umbral and Iwasawa moment interpolation**: `ElliptPolylogChart`, `p`-depleted moments
   `momentTowerUnit`, Kato's `kingsEisenSpec` and `kingsEisenDepleted` with Euler factor
   `1 - p^(k - 2)`, Kummer congruences modulo `p^v`, and umbral `kingsPolylogUmbra`.

## References

* A. Beilinson and A. Levin, *The elliptic polylogarithm*, Proc. Sympos. Pure Math. **55** (1994).
* G. Kings, *The Tamagawa number conjecture for CM elliptic curves*, Invent. Math. **143** (2001).
* G. Kings, *Eisenstein classes, elliptic Soule elements and the l-adic elliptic polylogarithm*,
  LMS Lecture Note Ser. **418** (2015), 239-296.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Asterisque **295**
  (2004), 117-290.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.KingsElliptPolyl

/-! ### 1. Universal Logarithmic Pro-Sheaf and Divided-Power Symmetric Algebra -/

/-- Degree-`n` symmetric-power tensor coordinates `h₀^i * h₁^(n - i)` of `h : Fin 2 → R`. -/
def logSheafSymBasis (n : ℕ) {R : Type*} [CommRing R] (h : Fin 2 → R) : Fin (n + 1) → R :=
  fun i => (h 0) ^ (i : ℕ) * (h 1) ^ (n - (i : ℕ))

/-- Coordinate evaluation of `logSheafSymBasis`. -/
@[scoped simp]
theorem logSheafSymBasis_apply (n : ℕ) {R : Type*} [CommRing R] (h : Fin 2 → R) (i : Fin (n + 1)) :
    logSheafSymBasis n h i = (h 0) ^ (i : ℕ) * (h 1) ^ (n - (i : ℕ)) := rfl

/-- Scaling `h : Fin 2 → R` by `c : R` scales `logSheafSymBasis n h` homogeneously by `c ^ n`. -/
theorem logSheafSymBasis_smul (n : ℕ) {R : Type*} [CommRing R] (c : R) (h : Fin 2 → R) :
    logSheafSymBasis n (c • h) = (c ^ n) • logSheafSymBasis n h := by
  ext i
  simp only [logSheafSymBasis_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hexp : c ^ (i : ℕ) * c ^ (n - (i : ℕ)) = c ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)]
  calc
    c ^ (i : ℕ) * h 0 ^ (i : ℕ) * (c ^ (n - (i : ℕ)) * h 1 ^ (n - (i : ℕ)))
        = (c ^ (i : ℕ) * c ^ (n - (i : ℕ))) * (h 0 ^ (i : ℕ) * h 1 ^ (n - (i : ℕ))) := by ring
    _ = c ^ n * (h 0 ^ (i : ℕ) * h 1 ^ (n - (i : ℕ))) := by rw [hexp]

/-- Transition projection `Log^(n + 1)(R) →ₗ[R] Log^(n)(R)` truncating degree `n + 1`. -/
def logSheafProj (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n + 2) → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun v i := v i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of the transition projection `logSheafProj`. -/
@[scoped simp]
theorem logSheafProj_apply (n : ℕ) (R : Type*) [CommRing R] (v : Fin (n + 2) → R)
    (i : Fin (n + 1)) : logSheafProj n R v i = v i.castSucc := rfl

/-- Every pro-sheaf transition projection `logSheafProj n R` is surjective. -/
theorem logSheafProj_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (logSheafProj n R) := by
  intro w
  refine ⟨Fin.snoc w 0, ?_⟩
  ext i
  simp only [logSheafProj_apply, Fin.snoc_castSucc]

/-- Two-step composite transition projection `Log^(n + 2)(R) →ₗ[R] Log^(n)(R)`. -/
def logSheafProjTwo (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n + 3) → R) →ₗ[R] (Fin (n + 1) → R) :=
  (logSheafProj n R).comp (logSheafProj (n + 1) R)

/-- Coordinate evaluation of the two-step transition projection `logSheafProjTwo`. -/
theorem logSheafProjTwo_apply (n : ℕ) (R : Type*) [CommRing R] (v : Fin (n + 3) → R)
    (i : Fin (n + 1)) : logSheafProjTwo n R v i = v i.castSucc.castSucc := rfl

/-- Base-ring functoriality map on `Fin (n + 1) → R` induced by `φ : R →+* S`. -/
def logSheafMapRing (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin (n + 1) → R) : Fin (n + 1) → S := fun i => φ (v i)

/-- Coordinate evaluation of `logSheafMapRing`. -/
@[scoped simp]
theorem logSheafMapRing_apply (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin (n + 1) → R) (i : Fin (n + 1)) : logSheafMapRing n φ v i = φ (v i) := rfl

/-- Functoriality of `logSheafMapRing` and naturality with `logSheafProj`. -/
theorem logSheafMapRing_functorial (n : ℕ) {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (v : Fin (n + 1) → R) (w : Fin (n + 2) → R) :
    logSheafMapRing n (RingHom.id R) v = v ∧
      logSheafMapRing n (ψ.comp φ) v = logSheafMapRing n ψ (logSheafMapRing n φ v) ∧
      logSheafProj n S (logSheafMapRing (n + 1) φ w) =
        logSheafMapRing n φ (logSheafProj n R w) := ⟨rfl, rfl, rfl⟩

/-- Nilpotent connection shift matrix on `Log^(n)(R)` with subdiagonal ones. -/
def logSheafConnMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Transition projection `logSheafProj` intertwines `logSheafConnMatrix (n + 1)` and
`logSheafConnMatrix n`. -/
theorem logSheafProj_connMatrix_compat (n : ℕ) (R : Type*) [CommRing R] (v : Fin (n + 2) → R) :
    logSheafProj n R (Matrix.mulVec (logSheafConnMatrix (n + 1) R) v) =
      Matrix.mulVec (logSheafConnMatrix n R) (logSheafProj n R v) := by
  ext i
  simp only [logSheafProj_apply, Matrix.mulVec, dotProduct, logSheafConnMatrix]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hi : (i : ℕ) < n + 1 := i.isLt
  rw [ite_eq_right (by omega : ¬ (i : ℕ) = n + 1 + 1), zero_mul, add_zero]

/-- Lower-triangular unipotent divided-power monodromy matrix `U_n(t)` on `Log^(n)(R)`. -/
def logSheafMonodromy (n : ℕ) {R : Type*} [CommRing R] (t : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j =>
  if (j : ℕ) ≤ (i : ℕ) then (Nat.choose (i : ℕ) (j : ℕ) : R) * t ^ ((i : ℕ) - (j : ℕ)) else 0

/-- At `t = 0`, `logSheafMonodromy n 0` equals the identity matrix. -/
@[scoped simp]
theorem logSheafMonodromy_zero (n : ℕ) (R : Type*) [CommRing R] :
    logSheafMonodromy n (0 : R) = 1 := by
  ext i j
  simp only [logSheafMonodromy, Matrix.one_apply]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h => heq (Fin.ext h)
      rw [ite_eq_right heq, zero_pow (by omega), mul_zero]
  · rw [ite_eq_right hji, ite_eq_right (fun h => hji (by rw [h]))]

/-- Diagonal entries of `logSheafMonodromy` equal `1` and superdiagonal entries vanish. -/
theorem logSheafMonodromy_unipotent_entries (n : ℕ) {R : Type*} [CommRing R] (t : R)
    (i j : Fin (n + 1)) :
    logSheafMonodromy n t i i = 1 ∧
      ((i : ℕ) < (j : ℕ) → logSheafMonodromy n t i j = 0) := by
  refine ⟨by simp [logSheafMonodromy], fun hij => ?_⟩
  have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
  simp [logSheafMonodromy, hnot]

/-- Unipotent monodromy matrices compose additively: `U_n(s) * U_n(t) = U_n(s + t)`. -/
theorem logSheafMonodromy_mul (n : ℕ) {R : Type*} [CommRing R] (s t : R) :
    logSheafMonodromy n s * logSheafMonodromy n t = logSheafMonodromy n (s + t) := by
  ext i j
  simp only [Matrix.mul_apply, logSheafMonodromy]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (if k ≤ (i : ℕ) then (Nat.choose (i : ℕ) k : R) * s ^ ((i : ℕ) - k) else 0) *
      (if (j : ℕ) ≤ k then (Nat.choose k (j : ℕ) : R) * t ^ (k - (j : ℕ)) else 0)) (n + 1)]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          (if k ≤ (i : ℕ) then (Nat.choose (i : ℕ) k : R) * s ^ ((i : ℕ) - k) else 0) *
            (if (j : ℕ) ≤ k then (Nat.choose k (j : ℕ) : R) * t ^ (k - (j : ℕ)) else 0)) =
        ∑ k ∈ Finset.Icc (j : ℕ) (i : ℕ),
          (Nat.choose (i : ℕ) k : R) * s ^ ((i : ℕ) - k) *
            ((Nat.choose k (j : ℕ) : R) * t ^ (k - (j : ℕ))) := by
      have hsub : Finset.Icc (j : ℕ) (i : ℕ) ⊆ Finset.range (n + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 i.isLt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        rw [ite_eq_left hk2, ite_eq_left hk1]
      · intro k _ hk_not
        rcases not_and_or.mp (Finset.mem_Icc.not.mp hk_not) with h1 | h2
        · rw [ite_eq_right h1, mul_zero]
        · rw [ite_eq_right h2, zero_mul]
    rw [hsplit]
    have hshift :
        (∑ k ∈ Finset.Icc (j : ℕ) (i : ℕ),
          (Nat.choose (i : ℕ) k : R) * s ^ ((i : ℕ) - k) *
            ((Nat.choose k (j : ℕ) : R) * t ^ (k - (j : ℕ)))) =
        ∑ m ∈ Finset.range ((i : ℕ) - (j : ℕ) + 1),
          (Nat.choose (i : ℕ) (j : ℕ) : R) *
            (t ^ m * s ^ (((i : ℕ) - (j : ℕ)) - m) *
              (Nat.choose ((i : ℕ) - (j : ℕ)) m : R)) := by
      refine Finset.sum_bij (fun k _ => k - (j : ℕ)) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_Icc.mp hk₁ with ⟨h1a, _⟩
        rcases Finset.mem_Icc.mp hk₂ with ⟨h2a, _⟩
        omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨(j : ℕ) + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
        have hch :
            (Nat.choose (i : ℕ) k : R) * (Nat.choose k (j : ℕ) : R) =
              (Nat.choose (i : ℕ) (j : ℕ) : R) *
                (Nat.choose ((i : ℕ) - (j : ℕ)) (k - (j : ℕ)) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hk1]
        have hsub_eq : (i : ℕ) - k = ((i : ℕ) - (j : ℕ)) - (k - (j : ℕ)) := by omega
        rw [hsub_eq]
        calc
          (Nat.choose (i : ℕ) k : R) * s ^ (((i : ℕ) - (j : ℕ)) - (k - (j : ℕ))) *
              ((Nat.choose k (j : ℕ) : R) * t ^ (k - (j : ℕ)))
              = ((Nat.choose (i : ℕ) k : R) * (Nat.choose k (j : ℕ) : R)) *
                  (t ^ (k - (j : ℕ)) * s ^ (((i : ℕ) - (j : ℕ)) - (k - (j : ℕ)))) := by ring
          _ = (Nat.choose (i : ℕ) (j : ℕ) : R) *
                (t ^ (k - (j : ℕ)) * s ^ (((i : ℕ) - (j : ℕ)) - (k - (j : ℕ))) *
                  (Nat.choose ((i : ℕ) - (j : ℕ)) (k - (j : ℕ)) : R)) := by
                rw [hch, mul_assoc, mul_comm (t ^ _ * _), ← mul_assoc]
    rw [hshift, ← Finset.mul_sum, add_comm s t, add_pow]
  · rw [ite_eq_right hji]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k ≤ (i : ℕ)
    · rw [ite_eq_right (by omega : ¬ (j : ℕ) ≤ k), mul_zero]
    · rw [ite_eq_right hki, zero_mul]

/-- Two-sided invertibility of `logSheafMonodromy n t` with inverse `logSheafMonodromy n (-t)`. -/
theorem logSheafMonodromy_inv_mul (n : ℕ) {R : Type*} [CommRing R] (t : R) :
    logSheafMonodromy n (-t) * logSheafMonodromy n t = 1 ∧
      logSheafMonodromy n t * logSheafMonodromy n (-t) = 1 :=
  ⟨by rw [logSheafMonodromy_mul, neg_add_cancel, logSheafMonodromy_zero],
   by rw [logSheafMonodromy_mul, add_neg_cancel, logSheafMonodromy_zero]⟩

/-- Pro-sheaf transition maps commute with unipotent monodromy action on `Log^(n + 1)(R)`. -/
theorem logSheafProj_monodromy_compat (n : ℕ) {R : Type*} [CommRing R] (t : R)
    (v : Fin (n + 2) → R) :
    logSheafProj n R (Matrix.mulVec (logSheafMonodromy (n + 1) t) v) =
      Matrix.mulVec (logSheafMonodromy n t) (logSheafProj n R v) := by
  ext i
  simp only [logSheafProj_apply, Matrix.mulVec, dotProduct, logSheafMonodromy]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hi : (i : ℕ) < n + 1 := i.isLt
  rw [ite_eq_right (by omega : ¬ n + 1 ≤ (i : ℕ)), zero_mul, add_zero]

/-- Inclusion `Sym^n(H) →ₗ[R] E^(n)` into the logarithmic residue extension `E^(n)`. -/
def logSheafIncl (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n + 1) → R) →ₗ[R] ((Fin (n + 1) → R) × R) where
  toFun v := (v, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' r _ := Prod.ext rfl (mul_zero r).symm

/-- Coordinate evaluation of `logSheafIncl`. -/
@[scoped simp]
theorem logSheafIncl_apply (n : ℕ) (R : Type*) [CommRing R] (v : Fin (n + 1) → R) :
    logSheafIncl n R v = (v, 0) := rfl

/-- Logarithmic pole residue homomorphism `E^(n) →ₗ[R] R` along the zero section. -/
def logSheafRes (n : ℕ) (R : Type*) [CommRing R] : ((Fin (n + 1) → R) × R) →ₗ[R] R where
  toFun e := e.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of `logSheafRes`. -/
@[scoped simp]
theorem logSheafRes_apply (n : ℕ) (R : Type*) [CommRing R] (e : (Fin (n + 1) → R) × R) :
    logSheafRes n R e = e.2 := rfl

/-- Canonical zero-section splitting `R →ₗ[R] E^(n)` of `logSheafRes`. -/
def logSheafZeroSplit (n : ℕ) (R : Type*) [CommRing R] : R →ₗ[R] ((Fin (n + 1) → R) × R) where
  toFun r := (0, r)
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_smul' r _ := Prod.ext (smul_zero r).symm rfl

/-- Coordinate evaluation of `logSheafZeroSplit`. -/
@[scoped simp]
theorem logSheafZeroSplit_apply (n : ℕ) (R : Type*) [CommRing R] (r : R) :
    logSheafZeroSplit n R r = (0, r) := rfl

/-- Fiber retraction `E^(n) →ₗ[R] Sym^n(H)` complementary to `logSheafZeroSplit`. -/
def logSheafFiberRetract (n : ℕ) (R : Type*) [CommRing R] :
    ((Fin (n + 1) → R) × R) →ₗ[R] (Fin (n + 1) → R) where
  toFun e := e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exactness and zero-section splitting of `0 → Sym^n(H) → E^(n) → R → 0`. -/
theorem logSheaf_residue_exact (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (logSheafIncl n R) ∧ Function.Surjective (logSheafRes n R) ∧
      Function.Exact (logSheafIncl n R) (logSheafRes n R) ∧
      (logSheafRes n R).comp (logSheafZeroSplit n R) = LinearMap.id := by
  refine ⟨fun _ _ huv => congrArg Prod.fst huv, fun r => ⟨(0, r), rfl⟩, ?_,
    LinearMap.ext fun _ => rfl⟩
  intro e
  change e.2 = 0 ↔ ∃ v, (v, (0 : R)) = e
  exact ⟨fun he => ⟨e.1, Prod.ext rfl he.symm⟩, fun ⟨_, hv⟩ => (congrArg Prod.snd hv).symm⟩

/-- Direct-sum decomposition of every extension class `e : E^(n)` at the zero section. -/
theorem logSheaf_split_decomp (n : ℕ) (R : Type*) [CommRing R]
    (e : (Fin (n + 1) → R) × R) (v : Fin (n + 1) → R) :
    logSheafFiberRetract n R (logSheafIncl n R v) = v ∧
      e = logSheafIncl n R (logSheafFiberRetract n R e) +
        logSheafZeroSplit n R (logSheafRes n R e) :=
  ⟨rfl, Prod.ext (add_zero e.1).symm (zero_add e.2).symm⟩

/-- Diagonal `[d]`-isogeny symmetric-weight operator multiplying coordinate `i` by `d ^ i`. -/
def logSheafWeightScale (n d : ℕ) (R : Type*) [CommRing R] :
    (Fin (n + 1) → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun v i := (d : R) ^ (i : ℕ) * v i
  map_add' _ _ := funext fun i => mul_add ((d : R) ^ (i : ℕ)) _ _
  map_smul' r v := funext fun i => mul_left_comm ((d : R) ^ (i : ℕ)) r (v i)

/-- Coordinate evaluation of `logSheafWeightScale`. -/
@[scoped simp]
theorem logSheafWeightScale_apply (n d : ℕ) (R : Type*) [CommRing R] (v : Fin (n + 1) → R)
    (i : Fin (n + 1)) : logSheafWeightScale n d R v i = (d : R) ^ (i : ℕ) * v i := rfl

/-- The `[d]`-isogeny weight operator intertwines `U_n(t)` with scaled monodromy `U_n(d * t)`. -/
theorem logSheafWeightScale_monodromy (n d : ℕ) {R : Type*} [CommRing R] (t : R)
    (v : Fin (n + 1) → R) :
    logSheafWeightScale n d R (Matrix.mulVec (logSheafMonodromy n t) v) =
      Matrix.mulVec (logSheafMonodromy n ((d : R) * t)) (logSheafWeightScale n d R v) := by
  ext i
  simp only [logSheafWeightScale_apply, Matrix.mulVec, dotProduct, logSheafMonodromy,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji, ite_eq_left hji, mul_pow]
    have hexp : (d : R) ^ ((i : ℕ) - (j : ℕ)) * (d : R) ^ (j : ℕ) = (d : R) ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hji]
    calc
      (d : R) ^ (i : ℕ) * ((Nat.choose (i : ℕ) (j : ℕ) : R) * t ^ ((i : ℕ) - (j : ℕ)) * v j)
          = (Nat.choose (i : ℕ) (j : ℕ) : R) *
              ((d : R) ^ ((i : ℕ) - (j : ℕ)) * (d : R) ^ (j : ℕ)) *
              t ^ ((i : ℕ) - (j : ℕ)) * v j := by
              rw [hexp]
              ring
      _ = (Nat.choose (i : ℕ) (j : ℕ) : R) *
            ((d : R) ^ ((i : ℕ) - (j : ℕ)) * t ^ ((i : ℕ) - (j : ℕ))) *
            ((d : R) ^ (j : ℕ) * v j) := by ring
  · rw [ite_eq_right hji, ite_eq_right hji, zero_mul, mul_zero, zero_mul]

/-- Extended `[d]`-isogeny action on `E^(n)`, scaling degree `i` by `d^i` and residue by `d^2`. -/
def logSheafIsogExt (n d : ℕ) (R : Type*) [CommRing R] :
    ((Fin (n + 1) → R) × R) →ₗ[R] ((Fin (n + 1) → R) × R) where
  toFun e := (logSheafWeightScale n d R e.1, (d : R) ^ 2 * e.2)
  map_add' x y := Prod.ext ((logSheafWeightScale n d R).map_add x.1 y.1) (mul_add _ x.2 y.2)
  map_smul' r x := Prod.ext ((logSheafWeightScale n d R).map_smul r x.1)
    (mul_left_comm ((d : R) ^ 2) r x.2)

/-- Auxiliary `c`-smoothing operator `c^2 - [c]*` on `E^(n)` eliminating the pole residue. -/
def logSheafSmoothExt (n c : ℕ) (R : Type*) [CommRing R] :
    ((Fin (n + 1) → R) × R) →ₗ[R] ((Fin (n + 1) → R) × R) where
  toFun e := (fun i => (c : R) ^ 2 * e.1 i - (logSheafIsogExt n c R e).1 i,
    (c : R) ^ 2 * e.2 - (logSheafIsogExt n c R e).2)
  map_add' x y := Prod.ext
    (funext fun i => by
      simp only [Prod.fst_add, Pi.add_apply, map_add]
      ring)
    (by
      simp only [Prod.snd_add, map_add]
      ring)
  map_smul' r x := Prod.ext
    (funext fun i => by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
      ring)
    (by
      simp only [Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply]
      ring)

/-- The `c`-smoothing endomorphism `logSheafSmoothExt` eliminates the logarithmic residue of every
`e : E^(n)` and lands in `logSheafIncl` with degree-`i` factor `c^2 - c^i`. -/
theorem logSheafRes_smoothExt_zero (n c : ℕ) (R : Type*) [CommRing R]
    (e : (Fin (n + 1) → R) × R) :
    logSheafRes n R (logSheafSmoothExt n c R e) = 0 ∧
      logSheafIncl n R (fun i => ((c : R) ^ 2 - (c : R) ^ (i : ℕ)) * e.1 i) =
        logSheafSmoothExt n c R e := by
  have hres : (c : R) ^ 2 * e.2 - (logSheafIsogExt n c R e).2 = 0 := sub_self _
  refine ⟨hres, Prod.ext ?_ hres.symm⟩
  ext i
  simp only [logSheafIncl_apply, logSheafSmoothExt, logSheafIsogExt,
    logSheafWeightScale_apply, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-! ### 2. Elliptic Polylogarithm Specialization at `N`-Torsion -/

private theorem rescale_add_exp_rat (y z : ℚ) :
    PowerSeries.rescale (y + z) (PowerSeries.exp ℚ) =
      PowerSeries.rescale y (PowerSeries.exp ℚ) * PowerSeries.rescale z (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mul, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply]
  have hfac :
      (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]
  rw [← hfac]
  ring

/-- Raabe's degree-`m` multiplication theorem for Bernoulli polynomials over `ℚ`:
`m^k * ∑_{a = 0}^{m - 1} B_k(x + a / m) = m * B_k(m * x)` for `m ≥ 1`. -/
theorem polyl_bernoulli_raabe (m k : ℕ) (hm : 1 ≤ m) (x : ℚ) :
    (m : ℚ) ^ k * ∑ a ∈ Finset.range m, (Polynomial.bernoulli k).eval (x + (a : ℚ) / (m : ℚ)) =
      (m : ℚ) * (Polynomial.bernoulli k).eval ((m : ℚ) * x) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℚ → PowerSeries ℚ := fun y =>
    PowerSeries.mk fun n => Polynomial.aeval y ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)
  have hgen : ∀ y : ℚ,
      F y * (PowerSeries.exp ℚ - 1) = PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) :=
    fun y => Polynomial.bernoulli_generating_function (A := ℚ) y
  have hU_ne : PowerSeries.exp ℚ - 1 ≠ 0 := fun h0 => by
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_exp] at hc1
  have hUm_ne : (PowerSeries.exp ℚ) ^ m - 1 ≠ 0 := fun h0 => by
    rw [PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) m] at h0
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hm0] at hc1
  have hstep : ∀ a : ℕ,
      PowerSeries.rescale (m : ℚ) (F (x + (a : ℚ) / (m : ℚ))) * ((PowerSeries.exp ℚ) ^ m - 1) =
        PowerSeries.C (m : ℚ) * PowerSeries.X *
          PowerSeries.rescale ((m : ℚ) * x) (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ) ^ a := by
    intro a
    have h1 := congrArg (PowerSeries.rescale (m : ℚ)) (hgen (x + (a : ℚ) / (m : ℚ)))
    rw [map_mul, map_sub, map_one, ← PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) m, map_mul,
      PowerSeries.rescale_X, PowerSeries.rescale_rescale] at h1
    have hmul_arg : (x + (a : ℚ) / (m : ℚ)) * (m : ℚ) = (m : ℚ) * x + (a : ℚ) := by
      field_simp [hm0]
    rw [hmul_arg, rescale_add_exp_rat, ← PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) a] at h1
    calc
      PowerSeries.rescale (m : ℚ) (F (x + (a : ℚ) / (m : ℚ))) * ((PowerSeries.exp ℚ) ^ m - 1)
          = (PowerSeries.C (m : ℚ) * PowerSeries.X) *
              (PowerSeries.rescale ((m : ℚ) * x) (PowerSeries.exp ℚ) *
                (PowerSeries.exp ℚ) ^ a) := h1
      _ = PowerSeries.C (m : ℚ) * PowerSeries.X *
            PowerSeries.rescale ((m : ℚ) * x) (PowerSeries.exp ℚ) *
            (PowerSeries.exp ℚ) ^ a := by ring
  have hsum_ps :
      (∑ a ∈ Finset.range m, PowerSeries.rescale (m : ℚ) (F (x + (a : ℚ) / (m : ℚ)))) *
          ((PowerSeries.exp ℚ) ^ m - 1) * (PowerSeries.exp ℚ - 1) =
        (PowerSeries.C (m : ℚ) * F ((m : ℚ) * x)) *
          ((PowerSeries.exp ℚ) ^ m - 1) * (PowerSeries.exp ℚ - 1) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun a _ => hstep a, ← Finset.mul_sum,
      mul_assoc, geom_sum_mul]
    calc
      PowerSeries.C (m : ℚ) * PowerSeries.X *
          PowerSeries.rescale ((m : ℚ) * x) (PowerSeries.exp ℚ) * ((PowerSeries.exp ℚ) ^ m - 1)
          = PowerSeries.C (m : ℚ) *
              (PowerSeries.X * PowerSeries.rescale ((m : ℚ) * x) (PowerSeries.exp ℚ)) *
              ((PowerSeries.exp ℚ) ^ m - 1) := by ring
      _ = PowerSeries.C (m : ℚ) * (F ((m : ℚ) * x) * (PowerSeries.exp ℚ - 1)) *
            ((PowerSeries.exp ℚ) ^ m - 1) := by rw [← hgen ((m : ℚ) * x)]
      _ = (PowerSeries.C (m : ℚ) * F ((m : ℚ) * x)) *
            ((PowerSeries.exp ℚ) ^ m - 1) * (PowerSeries.exp ℚ - 1) := by ring
  have heq_ps := mul_right_cancel₀ hUm_ne (mul_right_cancel₀ hU_ne hsum_ps)
  have hcoeff := congrArg (PowerSeries.coeff k) heq_ps
  simp only [map_sum, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, F,
    PowerSeries.coeff_mk, map_smul, smul_eq_mul, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map] at hcoeff
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hcoeff
  have hfac0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcoeff' := congrArg ((k.factorial : ℚ) * ·) hcoeff
  have hlhs :
      (k.factorial : ℚ) * ((m : ℚ) ^ k * ((1 / (k.factorial : ℚ)) *
        ∑ a ∈ Finset.range m, (Polynomial.map (algebraMap ℚ ℚ) (Polynomial.bernoulli k)).eval
          (x + (a : ℚ) / (m : ℚ)))) =
        (m : ℚ) ^ k *
          ∑ a ∈ Finset.range m, (Polynomial.bernoulli k).eval (x + (a : ℚ) / (m : ℚ)) := by
    simp only [Algebra.algebraMap_self, Polynomial.map_id]
    field_simp [hfac0]
  have hrhs :
      (k.factorial : ℚ) * ((m : ℚ) * (1 / (k.factorial : ℚ) *
        (Polynomial.map (algebraMap ℚ ℚ) (Polynomial.bernoulli k)).eval ((m : ℚ) * x))) =
        (m : ℚ) * (Polynomial.bernoulli k).eval ((m : ℚ) * x) := by
    simp only [Algebra.algebraMap_self, Polynomial.map_id]
    field_simp [hfac0]
  exact hlhs.symm.trans (hcoeff'.trans hrhs)

/-- Universal rational Bernoulli pro-sheaf section evaluating degree `i` at `B_{i + 2}(x)`. -/
noncomputable def logSheafBernoulliSec (n : ℕ) (x : ℚ) : Fin (n + 1) → ℚ :=
  fun i => (Polynomial.bernoulli ((i : ℕ) + 2)).eval x

/-- Coordinate evaluation of `logSheafBernoulliSec`. -/
@[scoped simp]
theorem logSheafBernoulliSec_apply (n : ℕ) (x : ℚ) (i : Fin (n + 1)) :
    logSheafBernoulliSec n x i = (Polynomial.bernoulli ((i : ℕ) + 2)).eval x := rfl

/-- Transition compatibility of `logSheafBernoulliSec` and `[d]`-isogeny trace distribution across
`d^2`-element torsion shift grids (`d ≥ 1`). -/
theorem logSheafBernoulliSec_isog_distrib (n d : ℕ) (hd : 1 ≤ d) (x : ℚ) :
    logSheafProj n ℚ (logSheafBernoulliSec (n + 1) x) = logSheafBernoulliSec n x ∧
      (∑ u ∈ Finset.range d, ∑ _ ∈ Finset.range d,
        logSheafWeightScale n d ℚ (logSheafBernoulliSec n (x + (u : ℚ) / (d : ℚ)))) =
        logSheafBernoulliSec n ((d : ℚ) * x) := by
  refine ⟨rfl, ?_⟩
  ext i
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_apply, Pi.mul_apply,
    Pi.natCast_apply, logSheafWeightScale_apply, logSheafBernoulliSec_apply]
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hraabe := polyl_bernoulli_raabe d ((i : ℕ) + 2) hd x
  apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
  calc
    (d : ℚ) ^ 2 * ((d : ℚ) * ((d : ℚ) ^ (i : ℕ) *
        ∑ u ∈ Finset.range d, (Polynomial.bernoulli ((i : ℕ) + 2)).eval (x + (u : ℚ) / (d : ℚ))))
        = (d : ℚ) * ((d : ℚ) ^ ((i : ℕ) + 2) * ∑ u ∈ Finset.range d,
            (Polynomial.bernoulli ((i : ℕ) + 2)).eval (x + (u : ℚ) / (d : ℚ))) := by
          rw [pow_add]
          ring
    _ = (d : ℚ) ^ 2 * (Polynomial.bernoulli ((i : ℕ) + 2)).eval ((d : ℚ) * x) := by
          rw [hraabe]
          ring

private theorem bernoulli_two_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.bernoulli_eq_sub_sum 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one, Nat.choose, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at h
  linarith

private theorem bernoulli_three_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - (3 / 2 : ℚ) * x ^ 2 + (1 / 2 : ℚ) * x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.bernoulli_eq_sub_sum 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one, Nat.choose, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, bernoulli_two_eval_rat] at h
  linarith

private theorem bernoulli_four_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 4).eval x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.bernoulli_eq_sub_sum 4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one, Nat.choose, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, bernoulli_two_eval_rat,
    bernoulli_three_eval_rat] at h
  linarith

private theorem bernoulli_five_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 5).eval x =
      x ^ 5 - (5 / 2 : ℚ) * x ^ 4 + (5 / 3 : ℚ) * x ^ 3 - (1 / 6 : ℚ) * x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.bernoulli_eq_sub_sum 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one, Nat.choose, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, bernoulli_two_eval_rat,
    bernoulli_three_eval_rat, bernoulli_four_eval_rat] at h
  linarith

private theorem bernoulli_six_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 6).eval x =
      x ^ 6 - 3 * x ^ 5 + (5 / 2 : ℚ) * x ^ 4 - (1 / 2 : ℚ) * x ^ 2 + 1 / 42 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.bernoulli_eq_sub_sum 6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one, Nat.choose, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, bernoulli_two_eval_rat,
    bernoulli_three_eval_rat, bernoulli_four_eval_rat, bernoulli_five_eval_rat] at h
  linarith

/-- Rational representative `⟨a / N⟩ = a.val / N ∈ [0, 1) ∩ ℚ` of `a : ZMod N`. -/
def polylTorsionFract (N : ℕ) (a : ZMod N) : ℚ := (a.val : ℚ) / (N : ℚ)

/-- At `a = 0`, `polylTorsionFract N 0` vanishes. -/
@[scoped simp]
theorem polylTorsionFract_zero (N : ℕ) : polylTorsionFract N 0 = 0 := by simp [polylTorsionFract]

/-- For `N ≥ 1`, `polylTorsionFract N a` equals `Int.fract (a.val / N)`. -/
theorem polylTorsionFract_eq_intFract {N : ℕ} (hN : 1 ≤ N) (a : ZMod N) :
    Int.fract ((a.val : ℚ) / (N : ℚ)) = polylTorsionFract N a := by
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have ha_lt : a.val < N := @ZMod.val_lt N ⟨by omega⟩ a
  rw [polylTorsionFract, Int.fract_eq_self]
  exact ⟨by positivity, (div_lt_one hN_pos).mpr (by exact_mod_cast ha_lt)⟩

/-- Multiplication-by-`c` endomorphism `t ↦ c • t` on `N`-torsion `(ℤ / N ℤ)^2`. -/
def torsionPullScale (N c : ℕ) (t : ZMod N × ZMod N) : ZMod N × ZMod N :=
  ((c : ZMod N) * t.1, (c : ZMod N) * t.2)

/-- At `(0, 0)`, `torsionPullScale N c (0, 0)` fixes the zero section. -/
@[scoped simp]
theorem torsionPullScale_zero (N c : ℕ) : torsionPullScale N c (0, 0) = (0, 0) := by
  simp [torsionPullScale]

/-- When `gcd(c, N) = 1`, `torsionPullScale N c` is bijective and preserves nonzero torsion. -/
theorem torsionPullScale_bijective_and_nonzero {N c : ℕ} (hcN : Nat.Coprime c N) :
    Function.Bijective (torsionPullScale N c) ∧
      ∀ t : ZMod N × ZMod N, t ≠ (0, 0) → torsionPullScale N c t ≠ (0, 0) := by
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime c hcN
  have hu_val : ((u : (ZMod N)ˣ) : ZMod N) = (c : ZMod N) := ZMod.coe_unitOfCoprime c hcN
  have hleft_inv : ∀ s : ZMod N × ZMod N,
      (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((c : ZMod N) * s.1),
       ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((c : ZMod N) * s.2)) = s := fun s => by
    rw [← hu_val, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s₁ s₂ heq
    simp only [torsionPullScale, Prod.ext_iff] at heq
    rw [← hleft_inv s₁, ← hleft_inv s₂, heq.1, heq.2]
  · intro t
    refine ⟨(((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t.1, ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t.2), ?_⟩
    simp only [torsionPullScale, ← hu_val, ← mul_assoc, Units.mul_inv, one_mul]
  · intro t ht hzero
    simp only [torsionPullScale, Prod.ext_iff] at hzero
    exact ht (by rw [← hleft_inv t, hzero.1, hzero.2, mul_zero])

/-- Canonical `[M]`-isogeny projection `(ℤ / M N ℤ)^2 → (ℤ / N ℤ)^2`. -/
def torsionPullIsog (M N : ℕ) (s : ZMod (M * N) × ZMod (M * N)) : ZMod N × ZMod N :=
  (ZMod.castHom (dvd_mul_left N M) (ZMod N) s.1, ZMod.castHom (dvd_mul_left N M) (ZMod N) s.2)

/-- Explicit `M^2`-element `[M]`-preimage fiber in `ZMod (M * N) × ZMod (M * N)` above `t`. -/
def torsionPullFiber (M N : ℕ) (t : ZMod N × ZMod N) : Finset (ZMod (M * N) × ZMod (M * N)) :=
  (Finset.range M ×ˢ Finset.range M).image fun uv =>
    (((t.1.val + uv.1 * N : ℕ) : ZMod (M * N)), ((t.2.val + uv.2 * N : ℕ) : ZMod (M * N)))

private theorem torsionPullFiber_injOn (M : ℕ) {N : ℕ} (hN : 1 ≤ N) (t : ZMod N × ZMod N) :
    Set.InjOn
      (fun uv : ℕ × ℕ =>
        (((t.1.val + uv.1 * N : ℕ) : ZMod (M * N)), ((t.2.val + uv.2 * N : ℕ) : ZMod (M * N))))
      (↑(Finset.range M ×ˢ Finset.range M) : Set (ℕ × ℕ)) := by
  intro uv₁ huv₁ uv₂ huv₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at huv₁ huv₂
  have ht1 : t.1.val < N := @ZMod.val_lt N ⟨by omega⟩ t.1
  have ht2 : t.2.val < N := @ZMod.val_lt N ⟨by omega⟩ t.2
  simp only [Prod.ext_iff] at heq
  have hv1 := congrArg ZMod.val heq.1
  have hv2 := congrArg ZMod.val heq.2
  rw [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hv1
  rw [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hv2
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hv1))
    (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hv2))

/-- Exact cardinality `M ^ 2` and `[M]`-preimage characterization of `torsionPullFiber M N t`. -/
theorem torsionPullFiber_card_and_mem {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (t : ZMod N × ZMod N) (s : ZMod (M * N) × ZMod (M * N)) :
    (torsionPullFiber M N t).card = M ^ 2 ∧
      (s ∈ torsionPullFiber M N t ↔ torsionPullIsog M N s = t) := by
  have hMN_ne : NeZero (M * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  refine ⟨?_, ?_⟩
  · rw [torsionPullFiber, Finset.card_image_of_injOn (torsionPullFiber_injOn M hN t),
      Finset.card_product, Finset.card_range, sq]
  · constructor
    · rintro hs
      rw [torsionPullFiber, Finset.mem_image] at hs
      rcases hs with ⟨⟨u, v⟩, _, rfl⟩
      unfold torsionPullIsog
      dsimp only
      rw [map_natCast, map_natCast]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      exact Prod.ext (@ZMod.natCast_zmod_val N ⟨by omega⟩ t.1)
        (@ZMod.natCast_zmod_val N ⟨by omega⟩ t.2)
    · intro hisog
      have hs1_lt : s.1.val < M * N := @ZMod.val_lt (M * N) hMN_ne s.1
      have hs2_lt : s.2.val < M * N := @ZMod.val_lt (M * N) hMN_ne s.2
      have hcast1 : ((s.1.val : ℕ) : ZMod N) = t.1 := by
        have h1 := congrArg Prod.fst hisog
        rwa [torsionPullIsog, ← @ZMod.natCast_zmod_val (M * N) hMN_ne s.1, map_natCast] at h1
      have hcast2 : ((s.2.val : ℕ) : ZMod N) = t.2 := by
        have h2 := congrArg Prod.snd hisog
        rwa [torsionPullIsog, ← @ZMod.natCast_zmod_val (M * N) hMN_ne s.2, map_natCast] at h2
      have hmod1 : s.1.val % N = t.1.val := by
        have hv := congrArg ZMod.val hcast1
        rwa [ZMod.val_natCast] at hv
      have hmod2 : s.2.val % N = t.2.val := by
        have hv := congrArg ZMod.val hcast2
        rwa [ZMod.val_natCast] at hv
      have hu_lt : s.1.val / N < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hs1_lt
      have hv_lt : s.2.val / N < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hs2_lt
      rw [torsionPullFiber, Finset.mem_image]
      refine ⟨(s.1.val / N, s.2.val / N), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hu_lt, Finset.mem_range.mpr hv_lt⟩, ?_⟩
      have hdiv1 : t.1.val + (s.1.val / N) * N = s.1.val := by
        linarith [Nat.mod_add_div s.1.val N, mul_comm N (s.1.val / N)]
      have hdiv2 : t.2.val + (s.2.val / N) * N = s.2.val := by
        linarith [Nat.mod_add_div s.2.val N, mul_comm N (s.2.val / N)]
      rw [hdiv1, hdiv2]
      exact Prod.ext (@ZMod.natCast_zmod_val (M * N) hMN_ne s.1)
        (@ZMod.natCast_zmod_val (M * N) hMN_ne s.2)

/-- When `gcd(c, N) = 1` and `gcd(c, M) = 1`, `torsionPullScale (M * N) c` maps
`torsionPullFiber M N t` onto `torsionPullFiber M N (torsionPullScale N c t)`. -/
theorem torsionPullFiber_image_scale {M N c : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hcN : Nat.Coprime c N) (hcM : Nat.Coprime c M) (t : ZMod N × ZMod N) :
    (torsionPullFiber M N t).image (torsionPullScale (M * N) c) =
      torsionPullFiber M N (torsionPullScale N c t) := by
  have hcMN : Nat.Coprime c (M * N) := Nat.Coprime.mul_right hcM hcN
  have hbij := (torsionPullScale_bijective_and_nonzero hcMN).1
  ext s'
  rw [Finset.mem_image, (torsionPullFiber_card_and_mem hM hN _ s').2]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs_eq := (torsionPullFiber_card_and_mem hM hN t s).2.mp hs
    simp only [torsionPullIsog, torsionPullScale, map_mul, map_natCast, Prod.ext_iff] at hs_eq ⊢
    exact ⟨by rw [hs_eq.1], by rw [hs_eq.2]⟩
  · intro hs'
    obtain ⟨s, rfl⟩ := hbij.2 s'
    refine ⟨s, (torsionPullFiber_card_and_mem hM hN t s).2.mpr ?_, rfl⟩
    apply (torsionPullScale_bijective_and_nonzero hcN).1.1
    simpa only [torsionPullIsog, torsionPullScale, map_mul, map_natCast] using hs'

/-- Unsmoothed symmetric-weight-`r` specialization `B_{r + 2}(⟨a / N⟩)` at `t : ZMod N × ZMod N`. -/
noncomputable def polylUnregSpec (N r : ℕ) (t : ZMod N × ZMod N) : ℚ :=
  (Polynomial.bernoulli (r + 2)).eval (polylTorsionFract N t.1)

/-- `c`-smoothed symmetric-weight-`r` elliptic polylogarithm specialization `Pol^(r)_{N, c}(t)`. -/
noncomputable def polylTorsionSpec (N c r : ℕ) (t : ZMod N × ZMod N) : ℚ :=
  (c : ℚ) ^ 2 * polylUnregSpec N r t - (c : ℚ) ^ r * polylUnregSpec N r (torsionPullScale N c t)

/-- Unsmoothed logarithmic extension class `(i ↦ polylUnregSpec N i t, δ_{t, 0})` in `E^(n)(ℚ)`. -/
noncomputable def polylExtUnreg (n N : ℕ) (t : ZMod N × ZMod N) : (Fin (n + 1) → ℚ) × ℚ :=
  (fun i => polylUnregSpec N (i : ℕ) t, if t = (0, 0) then 1 else 0)

/-- Torsion-level `c`-smoothed logarithmic extension class on `E[N]`. -/
noncomputable def polylExtTorsionSmooth (n N c : ℕ) (t : ZMod N × ZMod N) :
    (Fin (n + 1) → ℚ) × ℚ :=
  (fun i => polylTorsionSpec N c (i : ℕ) t,
   (c : ℚ) ^ 2 * (polylExtUnreg n N t).2 - (polylExtUnreg n N (torsionPullScale N c t)).2)

/-- Exact `[M]`-isogeny distribution for `polylUnregSpec` across `torsionPullFiber M N t`. -/
theorem torsionPull_polylUnregSpec_distrib {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (r : ℕ)
    (t : ZMod N × ZMod N) :
    (∑ s ∈ torsionPullFiber M N t, (M : ℚ) ^ r * polylUnregSpec (M * N) r s) =
      polylUnregSpec N r t := by
  rw [torsionPullFiber, Finset.sum_image (torsionPullFiber_injOn M hN t), Finset.sum_product]
  have ht1 : t.1.val < N := @ZMod.val_lt N ⟨by omega⟩ t.1
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x0 : ℚ := (t.1.val : ℚ) / ((M : ℚ) * (N : ℚ))
  have hterm : ∀ u ∈ Finset.range M, ∀ v ∈ Finset.range M,
      polylUnregSpec (M * N) r
        (((t.1.val + u * N : ℕ) : ZMod (M * N)), ((t.2.val + v * N : ℕ) : ZMod (M * N))) =
        (Polynomial.bernoulli (r + 2)).eval (x0 + (u : ℚ) / (M : ℚ)) := by
    intro u hu _ _
    rw [Finset.mem_range] at hu
    simp only [polylUnregSpec, polylTorsionFract, x0]
    rw [ZMod.val_natCast_of_lt (by nlinarith)]
    congr 1
    push_cast
    field_simp [hM0, hN0]
  have hinner : ∀ u ∈ Finset.range M,
      (∑ v ∈ Finset.range M, (M : ℚ) ^ r * polylUnregSpec (M * N) r
        (((t.1.val + u * N : ℕ) : ZMod (M * N)), ((t.2.val + v * N : ℕ) : ZMod (M * N)))) =
        (M : ℚ) * ((M : ℚ) ^ r * (Polynomial.bernoulli (r + 2)).eval (x0 + (u : ℚ) / (M : ℚ))) := by
    intro u hu
    rw [Finset.sum_congr rfl fun v hv => by rw [hterm u hu v hv], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.mul_sum]
  have hraabe := polyl_bernoulli_raabe M (r + 2) hM x0
  have hmx0 : (M : ℚ) * x0 = polylTorsionFract N t.1 := by
    simp only [x0, polylTorsionFract]
    field_simp [hM0, hN0]
  rw [hmx0] at hraabe
  apply mul_left_cancel₀ (pow_ne_zero 2 hM0)
  calc
    (M : ℚ) ^ 2 * ((M : ℚ) * ((M : ℚ) ^ r *
        ∑ u ∈ Finset.range M, (Polynomial.bernoulli (r + 2)).eval (x0 + (u : ℚ) / (M : ℚ))))
        = (M : ℚ) * ((M : ℚ) ^ (r + 2) * ∑ u ∈ Finset.range M,
            (Polynomial.bernoulli (r + 2)).eval (x0 + (u : ℚ) / (M : ℚ))) := by
          rw [pow_add]
          ring
    _ = (M : ℚ) ^ 2 * polylUnregSpec N r t := by
          rw [hraabe, polylUnregSpec]
          ring

/-- Exact `[M]`-isogeny distribution for `polylTorsionSpec` across `M^2`-element torsion fibers
whenever `gcd(c, 6 * N) = 1` and `gcd(c, M) = 1`. -/
theorem torsionPull_polylTorsionSpec_distrib {M N c : ℕ} (hM : 1 ≤ M) (hN : 3 ≤ N)
    (hc6N : Nat.Coprime c (6 * N)) (hcM : Nat.Coprime c M) (r : ℕ) (t : ZMod N × ZMod N) :
    (∑ s ∈ torsionPullFiber M N t, (M : ℚ) ^ r * polylTorsionSpec (M * N) c r s) =
      polylTorsionSpec N c r t := by
  have hN1 : 1 ≤ N := by omega
  have hcN : Nat.Coprime c N := (Nat.coprime_mul_iff_right.mp hc6N).2
  have hcMN : Nat.Coprime c (M * N) := Nat.Coprime.mul_right hcM hcN
  have hinj_scale : Set.InjOn (torsionPullScale (M * N) c)
      (↑(torsionPullFiber M N t) : Set (ZMod (M * N) × ZMod (M * N))) :=
    ((torsionPullScale_bijective_and_nonzero hcMN).1.1).injOn
  have hsplit :
      (∑ s ∈ torsionPullFiber M N t, (M : ℚ) ^ r * polylTorsionSpec (M * N) c r s) =
        (c : ℚ) ^ 2 * (∑ s ∈ torsionPullFiber M N t, (M : ℚ) ^ r * polylUnregSpec (M * N) r s) -
          (c : ℚ) ^ r * (∑ s ∈ torsionPullFiber M N t,
            (M : ℚ) ^ r * polylUnregSpec (M * N) r (torsionPullScale (M * N) c s)) := by
    simp only [polylTorsionSpec]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, torsionPull_polylUnregSpec_distrib hM hN1 r t]
  have himg :=
    (Finset.sum_image (f := fun s' => (M : ℚ) ^ r * polylUnregSpec (M * N) r s') hinj_scale).symm
  rw [himg, torsionPullFiber_image_scale hM hN1 hcN hcM t,
    torsionPull_polylUnregSpec_distrib hM hN1 r (torsionPullScale N c t)]
  rfl

/-- Zero-section evaluation `(c^2 - c^r) * B_{r + 2}` of `polylTorsionSpec` and vanishing of the
pole residue under `c`-smoothing at `(0, 0)` and on nonzero `N`-torsion when `gcd(c, N) = 1`. -/
theorem polylTorsionSpec_zero_and_residue (n N c r : ℕ) (hcN : Nat.Coprime c N)
    (t : ZMod N × ZMod N) (ht : t ≠ (0, 0)) :
    polylTorsionSpec N c r (0, 0) = ((c : ℚ) ^ 2 - (c : ℚ) ^ r) * bernoulli (r + 2) ∧
      logSheafRes n ℚ (logSheafSmoothExt n c ℚ (polylExtUnreg n N (0, 0))) = 0 ∧
      logSheafRes n ℚ (polylExtTorsionSmooth n N c t) = 0 := by
  refine ⟨?_, (logSheafRes_smoothExt_zero n c ℚ (polylExtUnreg n N (0, 0))).1, ?_⟩
  · simp only [polylTorsionSpec, torsionPullScale_zero, polylUnregSpec,
      polylTorsionFract_zero, Polynomial.bernoulli_eval_zero]
    ring
  · have hct := (torsionPullScale_bijective_and_nonzero hcN).2 t ht
    simp [polylExtTorsionSmooth, polylExtUnreg, ht, hct]

/-- Parity reflection `Pol^(r)_{N, c}(-t) = (-1)^r Pol^(r)_{N, c}(t)` when `t.1 ≠ 0` and
`gcd(c, N) = 1`. -/
theorem polylTorsionSpec_neg {N c : ℕ} (hN : 2 ≤ N) (hcN : Nat.Coprime c N) (r : ℕ)
    (t : ZMod N × ZMod N) (ht1 : t.1 ≠ 0) :
    polylTorsionSpec N c r (-t) = (-1 : ℚ) ^ r * polylTorsionSpec N c r t := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hct1 : (c : ZMod N) * t.1 ≠ 0 := fun h0 => by
    let u : (ZMod N)ˣ := ZMod.unitOfCoprime c hcN
    have hu : ((u : (ZMod N)ˣ) : ZMod N) = (c : ZMod N) := ZMod.coe_unitOfCoprime c hcN
    apply ht1
    calc
      t.1 = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((c : ZMod N) * t.1) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hneg_fract : ∀ a : ZMod N, a ≠ 0 →
      polylTorsionFract N (-a) = 1 - polylTorsionFract N a := by
    intro a ha
    simp only [polylTorsionFract]
    rw [@ZMod.neg_val N ⟨by omega⟩ a, ite_eq_right ha,
      Nat.cast_sub (le_of_lt (@ZMod.val_lt N ⟨by omega⟩ a))]
    field_simp [hN0]
  have hsign : (-1 : ℚ) ^ (r + 2) = (-1 : ℚ) ^ r := by ring
  simp only [polylTorsionSpec, polylUnregSpec, torsionPullScale, Prod.fst_neg, mul_neg]
  rw [hneg_fract t.1 ht1, hneg_fract ((c : ZMod N) * t.1) hct1,
    Polynomial.bernoulli_eval_one_sub, Polynomial.bernoulli_eval_one_sub, hsign]
  ring

/-! ### 3. Syntomic and Iwasawa Moment Interpolation Across the Weight Tower -/

/-- Pure-data chart for an elliptic polylogarithm specialization at tame level `N`, smoothing
parameter `c`, interpolation prime `p`, and `N`-torsion coordinates `(a, b)`. -/
structure ElliptPolylogChart where
  /-- Tame torsion level `N`. -/
  tameLevel : ℕ
  /-- Auxiliary smoothing parameter `c`. -/
  smoothScale : ℕ
  /-- Interpolation prime `p`. -/
  primeP : ℕ
  /-- First `N`-torsion coordinate representative `a`. -/
  torsionFirst : ℕ
  /-- Second `N`-torsion coordinate representative `b`. -/
  torsionSecond : ℕ

/-- Scoped extensionality theorem for `ElliptPolylogChart`. -/
@[scoped ext]
theorem ElliptPolylogChart.ext {C₁ C₂ : ElliptPolylogChart}
    (hN : C₁.tameLevel = C₂.tameLevel) (hc : C₁.smoothScale = C₂.smoothScale)
    (hp : C₁.primeP = C₂.primeP) (ha : C₁.torsionFirst = C₂.torsionFirst)
    (hb : C₁.torsionSecond = C₂.torsionSecond) : C₁ = C₂ := by
  cases C₁
  cases C₂
  subst hN hc hp ha hb
  rfl

/-- Canonical `N`-torsion point `(a mod N, b mod N)` associated with `C : ElliptPolylogChart`. -/
def polylChartPoint (C : ElliptPolylogChart) : ZMod C.tameLevel × ZMod C.tameLevel :=
  ((C.torsionFirst : ZMod C.tameLevel), (C.torsionSecond : ZMod C.tameLevel))

/-- Arithmetic admissibility conditions for `C : ElliptPolylogChart`: `N ≥ 3`, prime `p`,
`gcd(c, 6 * N * p) = 1`, and nonzero `N`-torsion point. -/
def kingsChartAdm (C : ElliptPolylogChart) : Prop :=
  3 ≤ C.tameLevel ∧ Nat.Prime C.primeP ∧
    Nat.Coprime C.smoothScale (6 * C.tameLevel * C.primeP) ∧ polylChartPoint C ≠ (0, 0)

/-- Inverse-prime torsion scaling `t ↦ p⁻¹ • t` on `ZMod N × ZMod N` for `p`-depletion. -/
def torsionPullPrimeInv (N p : ℕ) (t : ZMod N × ZMod N) : ZMod N × ZMod N :=
  ((p : ZMod N)⁻¹ * t.1, (p : ZMod N)⁻¹ * t.2)

/-- Kato's weight-`k` (`k ≥ 2`) `c`-smoothed Eisenstein torsion specialization. -/
noncomputable def kingsEisenSpec (C : ElliptPolylogChart) (k : ℕ) : ℚ :=
  -((k : ℚ)⁻¹ * polylTorsionSpec C.tameLevel C.smoothScale (k - 2) (polylChartPoint C))

/-- `p`-depleted weight-`k` Eisenstein specialization applying `(1 - p^(k - 2) [p]⁻¹*)`. -/
noncomputable def kingsEisenDepleted (C : ElliptPolylogChart) (k : ℕ) : ℚ :=
  kingsEisenSpec C k - (C.primeP : ℚ) ^ (k - 2) * (-((k : ℚ)⁻¹ *
    polylTorsionSpec C.tameLevel C.smoothScale (k - 2)
      (torsionPullPrimeInv C.tameLevel C.primeP (polylChartPoint C))))

/-- At `(0, 0)` for `k ≥ 2`, `p`-depletion multiplies `kingsEisenSpec` by `1 - p ^ (k - 2)`. -/
theorem kingsEisenDepleted_zero_euler_factor (C : ElliptPolylogChart) {k : ℕ} (hk : 2 ≤ k) :
    kingsEisenDepleted { C with torsionFirst := 0, torsionSecond := 0 } k =
      (1 - (C.primeP : ℚ) ^ (k - 2)) *
        kingsEisenSpec { C with torsionFirst := 0, torsionSecond := 0 } k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [kingsEisenDepleted, kingsEisenSpec, polylChartPoint, Nat.cast_zero,
    torsionPullPrimeInv, mul_zero]
  ring

/-- Universal weight-independent Bernoulli umbral linear functional sending `X^j` to `B_j`. -/
noncomputable def polylBernoulliUmbra : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun P := P.sum fun j a => a * bernoulli j
  map_add' P Q := Polynomial.sum_add_index P Q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r P := by
    rw [RingHom.id_apply, smul_eq_mul, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
    have hsub : (r • P).support ⊆ P.support := fun j hj => by
      rw [Polynomial.mem_support_iff] at hj ⊢
      exact fun h0 => hj (by simp [h0])
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun _ _ => by
        simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]
    · intro j _ hj_not
      rw [Polynomial.mem_support_iff, not_not] at hj_not
      rw [hj_not, zero_mul]

/-- Evaluating `polylBernoulliUmbra` on `(X + C y)^n` yields `(Polynomial.bernoulli n).eval y`. -/
theorem polylBernoulliUmbra_add_pow (n : ℕ) (y : ℚ) :
    polylBernoulliUmbra ((Polynomial.X + Polynomial.C y) ^ n) =
      (Polynomial.bernoulli n).eval y := by
  have hpow : (Polynomial.X + Polynomial.C y) ^ n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (y ^ (n - i) * (Nat.choose n i : ℚ)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ i), Polynomial.C_mul_X_pow_eq_monomial]
  rw [hpow, map_sum, Polynomial.bernoulli, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polylBernoulliUmbra, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_monomial]
  rw [Polynomial.sum_monomial_index _ (fun j a => a * bernoulli j) (zero_mul (bernoulli i))]
  ring

/-- Single weight-independent umbral polylogarithm linear functional on `ℚ[X]` interpolating
`polylTorsionSpec` across all weights `k ≥ 2`. -/
noncomputable def kingsPolylogUmbra (C : ElliptPolylogChart) : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun P :=
    (C.smoothScale : ℚ) ^ 2 * polylBernoulliUmbra (P.comp
        (Polynomial.X + Polynomial.C (polylTorsionFract C.tameLevel (polylChartPoint C).1))) -
      ((C.smoothScale : ℚ) ^ 2)⁻¹ * polylBernoulliUmbra
        (P.comp (Polynomial.C (C.smoothScale : ℚ) * (Polynomial.X + Polynomial.C
          (polylTorsionFract C.tameLevel
            (torsionPullScale C.tameLevel C.smoothScale (polylChartPoint C)).1))))
  map_add' P Q := by simp only [Polynomial.add_comp, map_add, mul_add, sub_add_sub_comm]
  map_smul' r P := by
    simp only [Polynomial.smul_comp, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Exact recovery of Kato's weight-`k` Eisenstein specialization `kingsEisenSpec C k` (`k ≥ 2`)
from moment evaluation of `kingsPolylogUmbra C` on `X^k`. -/
theorem kings_eisenSpec_eq_umbra_moment (C : ElliptPolylogChart) (hc : 1 ≤ C.smoothScale)
    {k : ℕ} (hk : 2 ≤ k) :
    kingsEisenSpec C k = -((k : ℚ)⁻¹ * kingsPolylogUmbra C (Polynomial.X ^ k)) := by
  have hc0 : (C.smoothScale : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_eq : (k - 2) + 2 = k := by omega
  simp only [kingsEisenSpec, kingsPolylogUmbra, LinearMap.coe_mk, AddHom.coe_mk,
    Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow]
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, polylBernoulliUmbra_add_pow,
    polylBernoulliUmbra_add_pow]
  simp only [polylTorsionSpec, polylUnregSpec, hk_eq]
  have hpow_cancel :
      ((C.smoothScale : ℚ) ^ 2)⁻¹ * (C.smoothScale : ℚ) ^ k = (C.smoothScale : ℚ) ^ (k - 2) := by
    conv_lhs => rw [← hk_eq, pow_add]
    field_simp [hc0]
  rw [← mul_assoc ((C.smoothScale : ℚ) ^ 2)⁻¹, hpow_cancel]

/-- Integer-valued Mazur-Kings `c`-smoothed distribution weight at `p`-adic precision `v`. -/
def kingsMazurWeight (C : ElliptPolylogChart) (v x : ℕ) : ℤ :=
  (((C.smoothScale * x) / (C.tameLevel * C.primeP ^ v) : ℕ) : ℤ) -
    (((C.smoothScale - 1) / 2 : ℕ) : ℤ)

/-- `p`-depleted Mazur-Kings polylogarithm moment `μ_{c, t}(m)` on `ℤ_p^×` at precision `v`. -/
def momentTowerUnit (C : ElliptPolylogChart) (v m : ℕ) : ℤ :=
  ∑ x ∈ (Finset.range (C.tameLevel * C.primeP ^ v)).filter
      (fun x => x % C.tameLevel = C.torsionFirst % C.tameLevel ∧ Nat.Coprime x C.primeP),
    kingsMazurWeight C v x * (x : ℤ) ^ m

/-- Undepleted Mazur-Kings moment integrated over all `x ≡ a (mod N)` in `ℤ / (N p^v) ℤ`. -/
def momentTowerFull (C : ElliptPolylogChart) (v m : ℕ) : ℤ :=
  ∑ x ∈ (Finset.range (C.tameLevel * C.primeP ^ v)).filter
      (fun x => x % C.tameLevel = C.torsionFirst % C.tameLevel),
    kingsMazurWeight C v x * (x : ℤ) ^ m

/-- Kummer congruences modulo `p ^ v` across the weight tower whenever `(p - 1) p^(v - 1)` divides
`|k - k'|`. -/
theorem kings_momentTowerUnit_kummer_congr (C : ElliptPolylogChart) (hp : Nat.Prime C.primeP)
    {v k k' : ℕ} (hv : 1 ≤ v) (hk : 2 ≤ k) (hk' : 2 ≤ k')
    (hdvd : (C.primeP - 1) * C.primeP ^ (v - 1) ∣ Int.natAbs ((k : ℤ) - (k' : ℤ))) :
    Int.ModEq ((C.primeP ^ v : ℕ) : ℤ)
      (momentTowerUnit C v (k - 2)) (momentTowerUnit C v (k' - 2)) := by
  have hunit_pow : ∀ x : ℕ, Nat.Coprime x C.primeP → ∀ a b : ℕ, a ≤ b →
      (C.primeP - 1) * C.primeP ^ (v - 1) ∣ (b - a) →
        (x : ZMod (C.primeP ^ v)) ^ a = (x : ZMod (C.primeP ^ v)) ^ b := by
    intro x hxp a b hab ⟨q, hq⟩
    have hcop_pv : Nat.Coprime x (C.primeP ^ v) := hxp.pow_right v
    let ux : (ZMod (C.primeP ^ v))ˣ := ZMod.unitOfCoprime x hcop_pv
    have hux : ((ux : (ZMod (C.primeP ^ v))ˣ) : ZMod (C.primeP ^ v)) = (x : ZMod (C.primeP ^ v)) :=
      ZMod.coe_unitOfCoprime x hcop_pv
    have htot : (C.primeP ^ v).totient = (C.primeP - 1) * C.primeP ^ (v - 1) := by
      rw [Nat.totient_prime_pow hp (by omega), mul_comm]
    have hpow1 : ux ^ ((C.primeP - 1) * C.primeP ^ (v - 1)) = 1 := by
      rw [← htot]
      exact ZMod.pow_totient ux
    have hpow1_val : (x : ZMod (C.primeP ^ v)) ^ ((C.primeP - 1) * C.primeP ^ (v - 1)) = 1 := by
      rw [← hux, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
    have hb_eq : b = a + ((C.primeP - 1) * C.primeP ^ (v - 1)) * q := by omega
    rw [hb_eq, pow_add, pow_mul, hpow1_val, one_pow, mul_one]
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [momentTowerUnit, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_filter] at hx
  congr 1
  rcases le_total k k' with hle | hle
  · have habs : Int.natAbs ((k : ℤ) - (k' : ℤ)) = (k' - 2) - (k - 2) := by omega
    exact hunit_pow x hx.2.2 (k - 2) (k' - 2) (by omega) (habs ▸ hdvd)
  · have habs : Int.natAbs ((k : ℤ) - (k' : ℤ)) = (k - 2) - (k' - 2) := by omega
    exact (hunit_pow x hx.2.2 (k' - 2) (k - 2) (by omega) (habs ▸ hdvd)).symm

/-- Coordinate evaluation of the extended `[d]`-isogeny action `logSheafIsogExt`. -/
@[scoped simp] theorem logSheafIsogExt_apply (n d : ℕ) (R : Type*) [CommRing R]
    (e : (Fin (n + 1) → R) × R) :
    logSheafIsogExt n d R e = (logSheafWeightScale n d R e.1, (d : R) ^ 2 * e.2) := rfl

/-- Coordinate projection of `polylChartPoint`. -/
@[scoped simp] theorem polylChartPoint_apply (C : ElliptPolylogChart) :
    polylChartPoint C =
      ((C.torsionFirst : ZMod C.tameLevel), (C.torsionSecond : ZMod C.tameLevel)) := rfl

/-- At `(0, 0)`, `torsionPullPrimeInv` fixes the zero section. -/
@[scoped simp] theorem torsionPullPrimeInv_zero (N p : ℕ) :
    torsionPullPrimeInv N p (0, 0) = (0, 0) := by simp [torsionPullPrimeInv]

/-- For `c ≥ 1`, at `x = 0`, `kingsMazurWeight` evaluates to `-((c - 1) / 2)`. -/
theorem kingsMazurWeight_zero (C : ElliptPolylogChart) (hc : 1 ≤ C.smoothScale) (v : ℕ) :
    kingsMazurWeight C v 0 = -(((C.smoothScale - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
  simp [kingsMazurWeight, hm]

/-- Decomposition of `momentTowerFull` into `momentTowerUnit` plus the `p`-divisible sector. -/
theorem momentTowerFull_eq_unit_add_ramified (C : ElliptPolylogChart) (v m : ℕ) :
    momentTowerFull C v m = momentTowerUnit C v m +
      ∑ x ∈ (Finset.range (C.tameLevel * C.primeP ^ v)).filter
          (fun x => x % C.tameLevel = C.torsionFirst % C.tameLevel ∧ ¬ Nat.Coprime x C.primeP),
        kingsMazurWeight C v x * (x : ℤ) ^ m := by
  simp only [momentTowerFull, momentTowerUnit]
  have hdisj : Disjoint
      ((Finset.range (C.tameLevel * C.primeP ^ v)).filter
        (fun x => x % C.tameLevel = C.torsionFirst % C.tameLevel ∧ Nat.Coprime x C.primeP))
      ((Finset.range (C.tameLevel * C.primeP ^ v)).filter
        (fun x => x % C.tameLevel = C.torsionFirst % C.tameLevel ∧ ¬ Nat.Coprime x C.primeP)) := by
    rw [Finset.disjoint_filter]
    exact fun _ _ h1 h2 => h2.2 h1.2
  rw [← Finset.sum_union hdisj]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

end PaperLib.NumberTheory.EulerSystems.KingsElliptPolyl
