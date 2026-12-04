module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.ReflectionFinite
import Mathlib.Tactic.LinearCombination

/-!
# Rank-2 Braiding Triples and Reflection Step Lemmas

This file provides the twist-invariant triple `rankTwoTriple q = (q₀₀, q₁₁, q₀₁ q₁₀)` for `2 × 2`
unit braiding matrices, coordinate-swap equivariance `swapMatrix`, Cartan and truncation-order
reflection step formulas, and the closed-orbit pullback theorem `rankTwoTriple_mem_of_closed`.
-/

@[expose] public section

namespace NicholsAlgebra

open QAnalogue

section RankTwoTripleAPI

variable {K : Type*} [Field K]

/-- The twist-invariant triple `(q₀₀, q₁₁, q₀₁ q₁₀)` of a `2 × 2` unit braiding matrix. -/
def rankTwoTriple (q : Matrix (Fin 2) (Fin 2) Kˣ) : K × K × K :=
  ((q 0 0 : K), (q 1 1 : K), (q 0 1 : K) * (q 1 0 : K))

@[simp] theorem rankTwoTriple_fst (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    (rankTwoTriple q).1 = (q 0 0 : K) := rfl

@[simp] theorem rankTwoTriple_snd_fst (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    (rankTwoTriple q).2.1 = (q 1 1 : K) := rfl

@[simp] theorem rankTwoTriple_snd_snd (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    (rankTwoTriple q).2.2 = (q 0 1 : K) * (q 1 0 : K) := rfl

/-- Coordinate swap `0 ↔ 1` on a `2 × 2` unit braiding matrix. -/
def swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ) : Matrix (Fin 2) (Fin 2) Kˣ :=
  q.submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)

@[simp] theorem swapMatrix_apply (q : Matrix (Fin 2) (Fin 2) Kˣ) (i j : Fin 2) :
    swapMatrix q i j = q (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := rfl

@[simp] theorem swapMatrix_swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    swapMatrix (swapMatrix q) = q := by
  ext i j; simp [swapMatrix]

theorem rankTwoTriple_swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    rankTwoTriple (swapMatrix q) =
      ((q 1 1 : K), (q 0 0 : K), (q 0 1 : K) * (q 1 0 : K)) := by
  simp only [rankTwoTriple, swapMatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact Prod.ext rfl (Prod.ext rfl (mul_comm _ _))

theorem finite_nicholsAlgebra_swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix (swapMatrix q))) := by
  have hsub : valMatrix (swapMatrix q) =
      (valMatrix q).submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
    ext i j; rfl
  rw [hsub]
  exact finite_nicholsAlgebra_submatrix (valMatrix q) (Equiv.swap (0 : Fin 2) 1).injective hfin

theorem rootStringLen_swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ) (i j : Fin 2) :
    rootStringLen (valMatrix (swapMatrix q)) i j =
      rootStringLen (valMatrix q) (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := by
  classical
  have hsf : ∀ m, serreFactor (valMatrix (swapMatrix q)) i j m =
      serreFactor (valMatrix q) (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) m := by
    intro m; simp [serreFactor_def, mutualBraiding_def, valMatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [rootStringLen_self, rootStringLen_self]
  · have hij' : Equiv.swap (0 : Fin 2) 1 i ≠ Equiv.swap (0 : Fin 2) 1 j :=
      (Equiv.swap (0 : Fin 2) 1).injective.ne hij
    by_cases hadm : IsAdmissibleAt (valMatrix q) (Equiv.swap (0 : Fin 2) 1 i)
        (Equiv.swap (0 : Fin 2) 1 j)
    · have hz := serreFactor_rootStringLen_eq_zero hij' hadm
      have hmin : ∀ s < rootStringLen (valMatrix q) (Equiv.swap (0 : Fin 2) 1 i)
          (Equiv.swap (0 : Fin 2) 1 j),
          serreFactor (valMatrix (swapMatrix q)) i j s ≠ 0 := fun s hs ↦ by
        rw [hsf]; exact serreFactor_ne_zero_of_lt_rootStringLen hs
      exact (rootStringLen_eq_of_serreFactor_eq_zero hij (by rwa [hsf]) hmin).2
    · have hadm' : ¬ IsAdmissibleAt (valMatrix (swapMatrix q)) i j := by
        intro h; apply hadm
        rcases h with rfl | ⟨m, hm⟩
        · exact absurd rfl hij
        · exact Or.inr ⟨m, by rwa [← hsf]⟩
      rw [rootStringLen_of_not_isAdmissibleAt hadm', rootStringLen_of_not_isAdmissibleAt hadm]

theorem reflMatrix_swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ) (i : Fin 2) :
    reflMatrix (swapMatrix q) i = swapMatrix (reflMatrix q (Equiv.swap (0 : Fin 2) 1 i)) := by
  apply Matrix.ext; intro j k
  have hc : ∀ l : Fin 2, braidedCartanInt (valMatrix (swapMatrix q)) i l =
      braidedCartanInt (valMatrix q) (Equiv.swap (0 : Fin 2) 1 i)
        (Equiv.swap (0 : Fin 2) 1 l) := by
    intro l
    by_cases hil : i = l
    · subst hil; rw [braidedCartanInt_self, braidedCartanInt_self]
    · have hil' : Equiv.swap (0 : Fin 2) 1 i ≠ Equiv.swap (0 : Fin 2) 1 l :=
        (Equiv.swap (0 : Fin 2) 1).injective.ne hil
      rw [braidedCartanInt_of_ne _ hil, braidedCartanInt_of_ne _ hil', rootStringLen_swapMatrix]
  rw [swapMatrix_apply]
  change reflectBraiding i (braidedCartanInt (valMatrix (swapMatrix q)) i) (swapMatrix q) j k =
    reflectBraiding (Equiv.swap (0 : Fin 2) 1 i)
      (braidedCartanInt (valMatrix q) (Equiv.swap (0 : Fin 2) 1 i)) q
      (Equiv.swap (0 : Fin 2) 1 j) (Equiv.swap (0 : Fin 2) 1 k)
  simp only [reflectBraiding_apply, swapMatrix_apply, hc]

theorem reflMatrixWord_swapMatrix (q : Matrix (Fin 2) (Fin 2) Kˣ) (w : List (Fin 2)) :
    reflMatrixWord (swapMatrix q) w =
      swapMatrix (reflMatrixWord q (w.map (Equiv.swap (0 : Fin 2) 1))) := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => simp [reflMatrix_swapMatrix, ih]

theorem diag_ne_one_of_finite [CharZero K] {I : Type*} (q : Matrix I I Kˣ) (i : I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) : (q i i : K) ≠ 1 :=
  fun h1 ↦ not_finite_of_diag_eq_one (valMatrix q) i h1 hfin

theorem rootStringLen_eq_of_lt_ne {I : Type*} {q : Matrix I I Kˣ} {i j : I} (hij : i ≠ j)
    {m : ℕ} (hii_ne : (q i i : K) ≠ 1)
    (hmin : ∀ k < m, (q i i : K) ^ (k + 1) ≠ 1 ∧
      (q i i : K) ^ k * ((q i j : K) * (q j i : K)) ≠ 1)
    (hend : (q i i : K) ^ (m + 1) = 1 ∨
      (q i i : K) ^ m * ((q i j : K) * (q j i : K)) = 1) :
    rootStringLen (valMatrix q) i j = m := by
  have hsf : ∀ k, serreFactor (valMatrix q) i j k = 0 ↔
      (q i i : K) ^ (k + 1) = 1 ∨ (q i i : K) ^ k * ((q i j : K) * (q j i : K)) = 1 := by
    intro k
    rw [serreFactor_def, valMatrix_apply, mutualBraiding_def, valMatrix_apply, valMatrix_apply,
      mul_eq_zero, qInt_eq_zero_iff_pow_eq_one hii_ne, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  exact (rootStringLen_eq_of_serreFactor_eq_zero hij ((hsf m).mpr hend)
    (fun s hs h0 ↦ by rcases (hsf s).mp h0 with h1 | h2
                      · exact (hmin s hs).1 h1
                      · exact (hmin s hs).2 h2)).2

theorem rootStringLen_spec_of_finite [CharZero K] {I : Type*} {q : Matrix I I Kˣ} {i j : I}
    (hij : i ≠ j) (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    let m := rootStringLen (valMatrix q) i j
    ((q i i : K) ^ (m + 1) = 1 ∨ (q i i : K) ^ m * ((q i j : K) * (q j i : K)) = 1) ∧
    ∀ k < m, (q i i : K) ^ (k + 1) ≠ 1 ∧
      (q i i : K) ^ k * ((q i j : K) * (q j i : K)) ≠ 1 := by
  have hii_ne : (q i i : K) ≠ 1 := diag_ne_one_of_finite q i hfin
  have hadm := isAdmissibleAt_of_finite (valMatrix q) i j hfin
  have hsf : ∀ k, serreFactor (valMatrix q) i j k = 0 ↔
      (q i i : K) ^ (k + 1) = 1 ∨ (q i i : K) ^ k * ((q i j : K) * (q j i : K)) = 1 := by
    intro k
    rw [serreFactor_def, valMatrix_apply, mutualBraiding_def, valMatrix_apply, valMatrix_apply,
      mul_eq_zero, qInt_eq_zero_iff_pow_eq_one hii_ne, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  refine ⟨(hsf _).mp (serreFactor_rootStringLen_eq_zero hij hadm), fun k hk ↦ ?_⟩
  have hne := serreFactor_ne_zero_of_lt_rootStringLen hk
  exact ⟨fun h1 ↦ hne ((hsf k).mpr (Or.inl h1)), fun h2 ↦ hne ((hsf k).mpr (Or.inr h2))⟩

theorem rootStringLen_pos_of_ne_one {I : Type*} {q : Matrix I I Kˣ} {i j : I} (hij : i ≠ j)
    (hadm : IsAdmissibleAt (valMatrix q) i j) (hr : (q i j : K) * (q j i : K) ≠ 1) :
    1 ≤ rootStringLen (valMatrix q) i j := by
  by_contra h0
  have hm0 : rootStringLen (valMatrix q) i j = 0 := by omega
  have hsf := serreFactor_rootStringLen_eq_zero hij hadm
  have hq1 : qInt (valMatrix q i i) 1 = 1 := by rw [qInt_succ, qInt_zero, zero_add, pow_zero]
  rw [hm0, serreFactor_def, zero_add, hq1, one_mul, pow_zero, one_mul, mutualBraiding_def,
    valMatrix_apply, valMatrix_apply, sub_eq_zero] at hsf
  exact hr hsf.symm

theorem mutualBraiding_reflMatrix_ne_one [CharZero K] (q : Matrix (Fin 2) (Fin 2) Kˣ) (i : Fin 2)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hr : (q 0 1 : K) * (q 1 0 : K) ≠ 1) :
    (reflMatrix q i 0 1 : K) * (reflMatrix q i 1 0 : K) ≠ 1 := by
  have hfin' := finite_nicholsAlgebra_reflMatrix q i hfin
  fin_cases i
  · have hpos : 1 ≤ rootStringLen (valMatrix q) 0 1 :=
      rootStringLen_pos_of_ne_one (by decide) (isAdmissibleAt_of_finite _ 0 1 hfin) hr
    have hpos' : 1 ≤ rootStringLen (valMatrix (reflMatrix q 0)) 0 1 := by
      rwa [rootStringLen_reflMatrix q 0 1 (isAdmissibleAt_of_finite _ 0 1 hfin)]
    have hspec := (rootStringLen_spec_of_finite (by decide : (0 : Fin 2) ≠ 1) hfin').2 0 hpos'
    rw [pow_zero, one_mul] at hspec
    exact hspec.2
  · have hr' : (q 1 0 : K) * (q 0 1 : K) ≠ 1 := by rwa [mul_comm]
    have hpos : 1 ≤ rootStringLen (valMatrix q) 1 0 :=
      rootStringLen_pos_of_ne_one (by decide) (isAdmissibleAt_of_finite _ 1 0 hfin) hr'
    have hpos' : 1 ≤ rootStringLen (valMatrix (reflMatrix q 1)) 1 0 := by
      rwa [rootStringLen_reflMatrix q 1 0 (isAdmissibleAt_of_finite _ 1 0 hfin)]
    have hspec := (rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin').2 0 hpos'
    rw [pow_zero, one_mul, mul_comm] at hspec
    exact hspec.2

theorem rankTwoTriple_reflMatrix_zero (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {m : ℕ} (hm : rootStringLen (valMatrix q) 0 1 = m) :
    rankTwoTriple (reflMatrix q 0) =
      ((q 0 0 : K), (q 1 1 : K) * (q 0 0 : K) ^ (m ^ 2) * ((q 0 1 : K) * (q 1 0 : K)) ^ m,
       ((q 0 0 : K) ^ (2 * m))⁻¹ * ((q 0 1 : K) * (q 1 0 : K))⁻¹) := by
  have h00 : (reflMatrix q 0 0 0 : K) = (q 0 0 : K) :=
    congrArg Units.val (reflMatrix_self_self q 0)
  have h11 : (reflMatrix q 0 1 1 : K) =
      (q 1 1 : K) * (q 0 0 : K) ^ (m ^ 2) * ((q 0 1 : K) * (q 1 0 : K)) ^ m := by
    have h := congrArg Units.val
      (reflMatrix_of_ne_ne q (by decide : (0 : Fin 2) ≠ 1) (by decide : (0 : Fin 2) ≠ 1))
    rw [hm] at h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h
    rw [h, sq, mul_pow]; ring
  have h01 : (reflMatrix q 0 0 1 : K) * (reflMatrix q 0 1 0 : K) =
      ((q 0 0 : K) ^ (2 * m))⁻¹ * ((q 0 1 : K) * (q 1 0 : K))⁻¹ := by
    have hl := congrArg Units.val (reflMatrix_self_left_of_ne q (by decide : (0 : Fin 2) ≠ 1))
    have hr := congrArg Units.val (reflMatrix_self_right_of_ne q (by decide : (0 : Fin 2) ≠ 1))
    rw [hm] at hl hr
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val] at hl hr
    rw [hl, hr, mul_inv, mul_inv, mul_inv, two_mul, pow_add, mul_inv]
    ring
  exact Prod.ext h00 (Prod.ext h11 h01)

theorem rankTwoTriple_reflMatrix_one (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {m : ℕ} (hm : rootStringLen (valMatrix q) 1 0 = m) :
    rankTwoTriple (reflMatrix q 1) =
      ((q 0 0 : K) * (q 1 1 : K) ^ (m ^ 2) * ((q 0 1 : K) * (q 1 0 : K)) ^ m, (q 1 1 : K),
       ((q 1 1 : K) ^ (2 * m))⁻¹ * ((q 0 1 : K) * (q 1 0 : K))⁻¹) := by
  have hm' : rootStringLen (valMatrix (swapMatrix q)) 0 1 = m := by
    rw [rootStringLen_swapMatrix]; exact hm
  have h0 := rankTwoTriple_reflMatrix_zero (swapMatrix q) hm'
  rw [reflMatrix_swapMatrix] at h0
  have hsw : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
  rw [hsw, rankTwoTriple_swapMatrix] at h0
  simp only [swapMatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0
  rcases Prod.mk.inj h0 with ⟨h1, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h2, h3⟩
  rw [mul_comm (q 1 0 : K) (q 0 1 : K)] at h2 h3
  exact Prod.ext h2 (Prod.ext h1 h3)

theorem rankTwoTriple_reflMatrix_zero_of_cartan (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {m : ℕ} (hm : rootStringLen (valMatrix q) 0 1 = m)
    (hcart : (q 0 0 : K) ^ m * ((q 0 1 : K) * (q 1 0 : K)) = 1) :
    rankTwoTriple (reflMatrix q 0) = rankTwoTriple q := by
  rw [rankTwoTriple_reflMatrix_zero q hm]
  set a : K := (q 0 0 : K)
  set b : K := (q 1 1 : K)
  set r : K := (q 0 1 : K) * (q 1 0 : K)
  have ha : a ≠ 0 := (q 0 0).ne_zero
  have hr : r = (a ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hcart
  have h1 : b * a ^ (m ^ 2) * r ^ m = b := by
    rw [hr, inv_pow, ← pow_mul, sq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
  have h2 : (a ^ (2 * m))⁻¹ * r⁻¹ = r := by
    rw [hr, inv_inv, two_mul, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
  exact Prod.ext rfl (Prod.ext h1 h2)

theorem rankTwoTriple_reflMatrix_one_of_cartan (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {m : ℕ} (hm : rootStringLen (valMatrix q) 1 0 = m)
    (hcart : (q 1 1 : K) ^ m * ((q 0 1 : K) * (q 1 0 : K)) = 1) :
    rankTwoTriple (reflMatrix q 1) = rankTwoTriple q := by
  have hm' : rootStringLen (valMatrix (swapMatrix q)) 0 1 = m := by
    rw [rootStringLen_swapMatrix]; exact hm
  have hcart' : (swapMatrix q 0 0 : K) ^ m *
      ((swapMatrix q 0 1 : K) * (swapMatrix q 1 0 : K)) = 1 := by
    simp only [swapMatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rwa [mul_comm (q 1 0 : K) (q 0 1 : K)]
  have h0 := rankTwoTriple_reflMatrix_zero_of_cartan (swapMatrix q) hm' hcart'
  rw [reflMatrix_swapMatrix] at h0
  have hsw : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
  rw [hsw, rankTwoTriple_swapMatrix, rankTwoTriple_swapMatrix] at h0
  rcases Prod.mk.inj h0 with ⟨h1, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h2, h3⟩
  exact Prod.ext h2 (Prod.ext h1 h3)

private theorem pow_sq_eq_self_of_pow_succ_eq_one {a : K} {m : ℕ} (hm : 1 ≤ m)
    (hord : a ^ (m + 1) = 1) : a ^ (m ^ 2) = a := by
  have heq : m ^ 2 = (m + 1) * (m - 1) + 1 := by
    have : (m + 1) * (m - 1) + 1 = m * m := by zify [hm]; ring
    rw [sq, this]
  rw [heq, pow_add, pow_mul, hord, one_pow, one_mul, pow_one]

private theorem inv_pow_two_mul_eq_sq_of_pow_succ_eq_one {a : K} {m : ℕ}
    (hord : a ^ (m + 1) = 1) : (a ^ (2 * m))⁻¹ = a ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  have heq : 2 * m + 2 = (m + 1) * 2 := by ring
  rw [← pow_add, heq, pow_mul, hord, one_pow]

theorem rankTwoTriple_reflMatrix_zero_of_ord (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {m : ℕ} (hm : rootStringLen (valMatrix q) 0 1 = m) (hm1 : 1 ≤ m)
    (hord : (q 0 0 : K) ^ (m + 1) = 1) :
    rankTwoTriple (reflMatrix q 0) =
      ((q 0 0 : K), (q 0 0 : K) * ((q 0 1 : K) * (q 1 0 : K)) ^ m * (q 1 1 : K),
       (q 0 0 : K) ^ 2 * ((q 0 1 : K) * (q 1 0 : K))⁻¹) := by
  rw [rankTwoTriple_reflMatrix_zero q hm, pow_sq_eq_self_of_pow_succ_eq_one hm1 hord,
    inv_pow_two_mul_eq_sq_of_pow_succ_eq_one hord]
  exact Prod.ext rfl (Prod.ext (by ring) rfl)

theorem rankTwoTriple_reflMatrix_one_of_ord (q : Matrix (Fin 2) (Fin 2) Kˣ)
    {m : ℕ} (hm : rootStringLen (valMatrix q) 1 0 = m) (hm1 : 1 ≤ m)
    (hord : (q 1 1 : K) ^ (m + 1) = 1) :
    rankTwoTriple (reflMatrix q 1) =
      ((q 1 1 : K) * ((q 0 1 : K) * (q 1 0 : K)) ^ m * (q 0 0 : K), (q 1 1 : K),
       (q 1 1 : K) ^ 2 * ((q 0 1 : K) * (q 1 0 : K))⁻¹) := by
  rw [rankTwoTriple_reflMatrix_one q hm, pow_sq_eq_self_of_pow_succ_eq_one hm1 hord,
    inv_pow_two_mul_eq_sq_of_pow_succ_eq_one hord]
  exact Prod.ext (by ring) (Prod.ext rfl rfl)

/-- Closed-orbit pullback: if a set `S` of triples is closed under `reflMatrix · 0` and
`reflMatrix · 1` on finite-dimensional chambers and contains `reflMatrixWord q₀ w`, then
`rankTwoTriple q₀ ∈ S`. -/
theorem rankTwoTriple_mem_of_closed {q₀ : Matrix (Fin 2) (Fin 2) Kˣ}
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    {S : Set (K × K × K)}
    (hclosed : ∀ q : Matrix (Fin 2) (Fin 2) Kˣ,
      Module.Finite K (NicholsAlgebra (valMatrix q)) →
      rankTwoTriple q ∈ S →
      rankTwoTriple (reflMatrix q 0) ∈ S ∧ rankTwoTriple (reflMatrix q 1) ∈ S)
    {w : List (Fin 2)} (hw : rankTwoTriple (reflMatrixWord q₀ w) ∈ S) :
    rankTwoTriple q₀ ∈ S := by
  induction w generalizing q₀ with
  | nil => exact hw
  | cons i w ih =>
    have hfin₁ := finite_nicholsAlgebra_reflMatrix q₀ i hfin₀
    have hmem₁ := ih hfin₁ hw
    have hstep := hclosed (reflMatrix q₀ i) hfin₁ hmem₁
    have hback := reflMatrix_reflMatrix q₀ i hfin₀
    fin_cases i
    · rw [← hback]; exact hstep.1
    · rw [← hback]; exact hstep.2

end RankTwoTripleAPI

section StepHelpers

variable {K : Type*} [Field K] [CharZero K]

theorem neg_one_ne_one_of_charZero : (-1 : K) ≠ 1 := by
  intro h; exact two_ne_zero (by linear_combination -h : (2 : K) = 0)

theorem cubeRoot_ne_neg_one {w : K} (hw : w ^ 3 = 1) : w ≠ -1 := by
  intro h; rw [h] at hw
  exact two_ne_zero (by linear_combination -hw : (2 : K) = 0)

omit [CharZero K] in
theorem cubeRoot_sq_ne_one {w : K} (hw : w ^ 3 = 1) (hw_ne : w ≠ 1) : w ^ 2 ≠ 1 := by
  intro h2; exact hw_ne (by linear_combination hw - w * h2)

omit [CharZero K] in
theorem cubeRoot_sq_ne_self {w : K} (hw : w ^ 3 = 1) (hw_ne : w ≠ 1) : w ^ 2 ≠ w := by
  intro h; have h0 : w * (w - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with hw0 | h1
  · exact one_ne_zero (by rw [← hw, hw0]; norm_num : (1 : K) = 0)
  · exact hw_ne (sub_eq_zero.mp h1)

omit [CharZero K] in
theorem cubeRoot_add_sq_add_one {w : K} (hw : w ^ 3 = 1) (hw_ne : w ≠ 1) :
    w ^ 2 + w + 1 = 0 := by
  have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw_ne)

theorem step0_cartan {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K} {m : ℕ}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hcart : a ^ m * r = 1)
    (hpow : ∀ j, 1 ≤ j → j ≤ m → a ^ j ≠ 1) :
    rankTwoTriple (reflMatrix q 0) = (a, b, r) := by
  rcases Prod.mk.inj hp with ⟨ha, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hb, hr⟩
  have hmin : ∀ k < m, a ^ (k + 1) ≠ 1 ∧ a ^ k * r ≠ 1 := by
    intro k hk
    refine ⟨hpow (k + 1) (by omega) (by omega), fun hkr ↦ ?_⟩
    have hsplit : a ^ (m - k) * (a ^ k * r) = a ^ m * r := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hkr, mul_one, hcart] at hsplit
    exact hpow (m - k) (by omega) (by omega) hsplit
  have hm : rootStringLen (valMatrix q) 0 1 = m :=
    rootStringLen_eq_of_lt_ne (by decide) (diag_ne_one_of_finite q 0 hfin)
      (by simpa [ha, hr] using hmin) (Or.inr (by simpa [ha, hr] using hcart))
  rw [rankTwoTriple_reflMatrix_zero_of_cartan q hm (by simpa [ha, hr] using hcart), hp]

theorem step1_cartan {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K} {m : ℕ}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hcart : b ^ m * r = 1)
    (hpow : ∀ j, 1 ≤ j → j ≤ m → b ^ j ≠ 1) :
    rankTwoTriple (reflMatrix q 1) = (a, b, r) := by
  rcases Prod.mk.inj hp with ⟨ha, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hb, hr⟩
  have hmin : ∀ k < m, b ^ (k + 1) ≠ 1 ∧ b ^ k * r ≠ 1 := by
    intro k hk
    refine ⟨hpow (k + 1) (by omega) (by omega), fun hkr ↦ ?_⟩
    have hsplit : b ^ (m - k) * (b ^ k * r) = b ^ m * r := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hkr, mul_one, hcart] at hsplit
    exact hpow (m - k) (by omega) (by omega) hsplit
  have hmin' : ∀ k < m, (q 1 1 : K) ^ (k + 1) ≠ 1 ∧
      (q 1 1 : K) ^ k * ((q 1 0 : K) * (q 0 1 : K)) ≠ 1 := by
    intro k hk; rw [hb, mul_comm (q 1 0 : K) (q 0 1 : K), hr]; exact hmin k hk
  have hcart' : (q 1 1 : K) ^ m * ((q 1 0 : K) * (q 0 1 : K)) = 1 := by
    rw [hb, mul_comm (q 1 0 : K) (q 0 1 : K), hr]; exact hcart
  have hm : rootStringLen (valMatrix q) 1 0 = m :=
    rootStringLen_eq_of_lt_ne (by decide) (diag_ne_one_of_finite q 1 hfin) hmin' (Or.inr hcart')
  rw [rankTwoTriple_reflMatrix_one_of_cartan q hm (by rw [hb, hr]; exact hcart), hp]

theorem step0_ord {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K} {m : ℕ}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hm1 : 1 ≤ m) (hord : a ^ (m + 1) = 1)
    (hmin : ∀ k < m, a ^ (k + 1) ≠ 1 ∧ a ^ k * r ≠ 1) :
    rankTwoTriple (reflMatrix q 0) = (a, a * r ^ m * b, a ^ 2 * r⁻¹) := by
  rcases Prod.mk.inj hp with ⟨ha, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hb, hr⟩
  have hm : rootStringLen (valMatrix q) 0 1 = m :=
    rootStringLen_eq_of_lt_ne (by decide) (diag_ne_one_of_finite q 0 hfin)
      (by simpa [ha, hr] using hmin) (Or.inl (by simpa [ha] using hord))
  rw [rankTwoTriple_reflMatrix_zero_of_ord q hm hm1 (by simpa [ha] using hord), ha, hb, hr]

theorem step1_ord {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K} {m : ℕ}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hm1 : 1 ≤ m) (hord : b ^ (m + 1) = 1)
    (hmin : ∀ k < m, b ^ (k + 1) ≠ 1 ∧ b ^ k * r ≠ 1) :
    rankTwoTriple (reflMatrix q 1) = (b * r ^ m * a, b, b ^ 2 * r⁻¹) := by
  rcases Prod.mk.inj hp with ⟨ha, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hb, hr⟩
  have hmin' : ∀ k < m, (q 1 1 : K) ^ (k + 1) ≠ 1 ∧
      (q 1 1 : K) ^ k * ((q 1 0 : K) * (q 0 1 : K)) ≠ 1 := by
    intro k hk; rw [hb, mul_comm (q 1 0 : K) (q 0 1 : K), hr]; exact hmin k hk
  have hm : rootStringLen (valMatrix q) 1 0 = m :=
    rootStringLen_eq_of_lt_ne (by decide) (diag_ne_one_of_finite q 1 hfin) hmin'
      (Or.inl (by rw [hb]; exact hord))
  rw [rankTwoTriple_reflMatrix_one_of_ord q hm hm1 (by rw [hb]; exact hord), ha, hb, hr]

theorem step0_neg_one {q : Matrix (Fin 2) (Fin 2) Kˣ} {b r : K}
    (hp : rankTwoTriple q = (-1, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) (hr : r ≠ 1) :
    rankTwoTriple (reflMatrix q 0) = (-1, -r * b, r⁻¹) := by
  have h := step0_ord hp hfin (m := 1) le_rfl (by norm_num) (fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨by simpa using neg_one_ne_one_of_charZero, by simpa using hr⟩)
  simpa using h

theorem step1_neg_one {q : Matrix (Fin 2) (Fin 2) Kˣ} {a r : K}
    (hp : rankTwoTriple q = (a, -1, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) (hr : r ≠ 1) :
    rankTwoTriple (reflMatrix q 1) = (-r * a, -1, r⁻¹) := by
  have h := step1_ord hp hfin (m := 1) le_rfl (by norm_num) (fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨by simpa using neg_one_ne_one_of_charZero, by simpa using hr⟩)
  simpa using h

theorem step0_cartan1 {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) (hcart : a * r = 1) :
    rankTwoTriple (reflMatrix q 0) = (a, b, r) := by
  have ha1 : a ≠ 1 := by
    have h := diag_ne_one_of_finite q 0 hfin
    rwa [show (q 0 0 : K) = a from (Prod.mk.inj hp).1] at h
  exact step0_cartan hp hfin (m := 1) (by simpa using hcart) (fun j hj1 hj2 ↦ by
    have hj : j = 1 := by omega
    subst hj; simpa using ha1)

theorem step1_cartan1 {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) (hcart : b * r = 1) :
    rankTwoTriple (reflMatrix q 1) = (a, b, r) := by
  have hb1 : b ≠ 1 := by
    have h := diag_ne_one_of_finite q 1 hfin
    rwa [show (q 1 1 : K) = b from (Prod.mk.inj (Prod.mk.inj hp).2).1] at h
  exact step1_cartan hp hfin (m := 1) (by simpa using hcart) (fun j hj1 hj2 ↦ by
    have hj : j = 1 := by omega
    subst hj; simpa using hb1)

theorem step0_ord2 {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (ha3 : a ^ 3 = 1) (ha1 : a ≠ 1) (hr1 : r ≠ 1) (har1 : a * r ≠ 1) :
    rankTwoTriple (reflMatrix q 0) = (a, a * r ^ 2 * b, a ^ 2 * r⁻¹) :=
  step0_ord hp hfin (m := 2) (by omega) ha3 (fun k hk ↦ by
    interval_cases k
    · exact ⟨by simpa using ha1, by simpa using hr1⟩
    · exact ⟨cubeRoot_sq_ne_one ha3 ha1, by simpa using har1⟩)

theorem step1_ord2 {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hb3 : b ^ 3 = 1) (hb1 : b ≠ 1) (hr1 : r ≠ 1) (hbr1 : b * r ≠ 1) :
    rankTwoTriple (reflMatrix q 1) = (b * r ^ 2 * a, b, b ^ 2 * r⁻¹) :=
  step1_ord hp hfin (m := 2) (by omega) hb3 (fun k hk ↦ by
    interval_cases k
    · exact ⟨by simpa using hb1, by simpa using hr1⟩
    · exact ⟨cubeRoot_sq_ne_one hb3 hb1, by simpa using hbr1⟩)

theorem step0_ord3 {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (ha2 : a ^ 2 = -1) (hr1 : r ≠ 1) (har1 : a * r ≠ 1) (ha2r1 : -r ≠ 1) :
    rankTwoTriple (reflMatrix q 0) = (a, a * r ^ 3 * b, -r⁻¹) := by
  have ha4 : a ^ 4 = 1 := by linear_combination (a ^ 2 - 1) * ha2
  have ha1 : a ≠ 1 := fun h ↦ neg_one_ne_one_of_charZero (by linear_combination -ha2 + (a + 1) * h)
  have ha3 : a ^ 3 ≠ 1 := fun h ↦ neg_one_ne_one_of_charZero (by
    have h' : a = -1 := by linear_combination -h + a * ha2
    linear_combination -ha2 + (a - 1) * h')
  have h := step0_ord hp hfin (m := 3) (by omega) ha4 (fun k hk ↦ by
    interval_cases k
    · exact ⟨by simpa using ha1, by simpa using hr1⟩
    · exact ⟨by rw [ha2]; exact neg_one_ne_one_of_charZero, by simpa using har1⟩
    · exact ⟨ha3, by rw [ha2]; simpa using ha2r1⟩)
  simpa [ha2] using h

theorem step1_ord3 {q : Matrix (Fin 2) (Fin 2) Kˣ} {a b r : K}
    (hp : rankTwoTriple q = (a, b, r))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hb2 : b ^ 2 = -1) (hr1 : r ≠ 1) (hbr1 : b * r ≠ 1) (hb2r1 : -r ≠ 1) :
    rankTwoTriple (reflMatrix q 1) = (b * r ^ 3 * a, b, -r⁻¹) := by
  have hb4 : b ^ 4 = 1 := by linear_combination (b ^ 2 - 1) * hb2
  have hb1 : b ≠ 1 := fun h ↦ neg_one_ne_one_of_charZero (by linear_combination -hb2 + (b + 1) * h)
  have hb3 : b ^ 3 ≠ 1 := fun h ↦ neg_one_ne_one_of_charZero (by
    have h' : b = -1 := by linear_combination -h + b * hb2
    linear_combination -hb2 + (b - 1) * h')
  have h := step1_ord hp hfin (m := 3) (by omega) hb4 (fun k hk ↦ by
    interval_cases k
    · exact ⟨by simpa using hb1, by simpa using hr1⟩
    · exact ⟨by rw [hb2]; exact neg_one_ne_one_of_charZero, by simpa using hbr1⟩
    · exact ⟨hb3, by rw [hb2]; simpa using hb2r1⟩)
  simpa [hb2] using h

theorem not_mem_of_first_neg_one {ζ r b r' : K} (hζ : ζ ^ 3 = 1)
    (h : (ζ, ζ, r) = (-1, b, r')) : False :=
  cubeRoot_ne_neg_one hζ (Prod.mk.inj h).1

theorem not_mem_of_second_neg_one {ζ r a r' : K} (hζ : ζ ^ 3 = 1)
    (h : (ζ, ζ, r) = (a, -1, r')) : False :=
  cubeRoot_ne_neg_one hζ (Prod.mk.inj (Prod.mk.inj h).2).1

end StepHelpers

end NicholsAlgebra
