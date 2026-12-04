/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace

/-!
# Exterior Clifford Algebra, Signature Chirality, and Lichnerowicz Identity

Finite-dimensional exterior-algebra Clifford model on `EuclideanSpace ℝ (Finset (Fin n))` for
the Getzler local index proof of the Hirzebruch signature theorem.

## Main declarations

- `TauCeti.ExteriorSpace`, `TauCeti.extBasis`, `TauCeti.extWedge`, `TauCeti.extContract`:
  orthonormal basis model of `Λ• ℝⁿ` with creation/annihilation operators satisfying the
  canonical anticommutation relations.
- `TauCeti.cliffL`, `TauCeti.cliffR`, `TauCeti.cliffLProd`, `TauCeti.cliffRProd`:
  left/right Clifford actions `cᵢ = εᵢ - ιᵢ` and `ĉᵢ = εᵢ + ιᵢ`, their ordered monomials,
  exact trace `tr(c_I ĉ_J) = 2ⁿ δ_{I,∅} δ_{J,∅}`, and basis expansion of `End(Λ• ℝⁿ)`.
- `TauCeti.signatureChirality`: the chirality involution `τ = (-1)^k c_0 ⋯ c_{4k-1}` and
  Berezin supertrace `tr(τ c_I ĉ_J)`.
- `TauCeti.soAction_eq_clifford`, `TauCeti.lichnerowicz_quartic_eq_scalar`:
  the induced `so(n)` action in Clifford generators and the algebraic Lichnerowicz identity
  `-(1/8) ∑ R_{ijpq} c_i c_j c_p c_q = (1/4) Scal`.
-/

public section

noncomputable section

open Module Finset
open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. Concrete model of `Λ• ℝⁿ` and creation/annihilation operators -/

/-- Finite-dimensional model of the exterior algebra `Λ• ℝⁿ` with orthonormal basis indexed
by subsets `S : Finset (Fin n)`. -/
abbrev ExteriorSpace (n : ℕ) : Type := EuclideanSpace ℝ (Finset (Fin n))

/-- The orthonormal basis element `e_S` of `ExteriorSpace n` for `S : Finset (Fin n)`. -/
def extBasis {n : ℕ} (S : Finset (Fin n)) : ExteriorSpace n :=
  EuclideanSpace.basisFun (Finset (Fin n)) ℝ S

@[simp]
theorem extBasis_apply {n : ℕ} (S T : Finset (Fin n)) :
    extBasis S T = if S = T then 1 else 0 := by
  simp [extBasis, EuclideanSpace.basisFun_apply, eq_comm]

theorem inner_extBasis {n : ℕ} (S T : Finset (Fin n)) :
    ⟪extBasis S, extBasis T⟫_ℝ = if S = T then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).orthonormal S T

theorem inner_extBasis_left {n : ℕ} (S : Finset (Fin n)) (x : ExteriorSpace n) :
    ⟪extBasis S, x⟫_ℝ = x S := by
  simpa [extBasis] using
    ((EuclideanSpace.basisFun (Finset (Fin n)) ℝ).repr_apply_apply x S).symm

/-- Koszul prefix sign `(-1)^{|{j ∈ S : j < i}|}`. -/
def koszulSign {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (S.filter (· < i)).card

/-- Definitional unfolding of `koszulSign`. -/
theorem koszulSign_def {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    koszulSign S i = (-1 : ℝ) ^ (S.filter (· < i)).card := by rfl

@[simp]
theorem koszulSign_sq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    koszulSign S i * koszulSign S i = 1 := by
  rw [koszulSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

@[simp]
theorem koszulSign_erase_self {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    koszulSign (S.erase i) i = koszulSign S i := by
  unfold koszulSign
  congr 2
  ext j
  simp only [mem_filter, mem_erase]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩⟩

@[simp]
theorem koszulSign_insert_self {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    koszulSign (insert i S) i = koszulSign S i := by
  unfold koszulSign
  congr 2
  ext j
  simp only [mem_filter, mem_insert]
  exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩

theorem koszulSign_insert_of_ne {n : ℕ} {S : Finset (Fin n)} {i j : Fin n} (hj : j ∉ S) :
    koszulSign (insert j S) i = (if j < i then -1 else 1) * koszulSign S i := by
  unfold koszulSign
  have hfilt : (insert j S).filter (· < i) =
      if j < i then insert j (S.filter (· < i)) else S.filter (· < i) := by
    split_ifs with hji
    · ext x; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hx, hxi⟩ ↦ hx.elim Or.inl (fun h ↦ Or.inr ⟨h, hxi⟩),
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hji⟩) (fun h ↦ ⟨Or.inr h.1, h.2⟩)⟩
    · ext x; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hx, hxi⟩ ↦ ⟨hx.resolve_left (fun h ↦ hji (h ▸ hxi)), hxi⟩,
        fun ⟨hx, hxi⟩ ↦ ⟨Or.inr hx, hxi⟩⟩
  rw [hfilt]
  split_ifs with hji
  · rw [card_insert_of_notMem (fun h ↦ hj (mem_filter.mp h).1), pow_succ']
  · rw [one_mul]

theorem koszulSign_erase_of_ne {n : ℕ} {S : Finset (Fin n)} {i j : Fin n} (hj : j ∈ S) :
    koszulSign (S.erase j) i = (if j < i then -1 else 1) * koszulSign S i := by
  have h := koszulSign_insert_of_ne (S := S.erase j) (i := i) (j := j) (notMem_erase j S)
  rw [insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> ring

/-- Exterior left-multiplication (creation) operator `εᵢ` on `ExteriorSpace n`. -/
def extWedge {n : ℕ} (i : Fin n) : Module.End ℝ (ExteriorSpace n) where
  toFun f := WithLp.toLp 2 fun T ↦
    if i ∈ T then koszulSign (T.erase i) i * f (T.erase i) else 0
  map_add' f g := by
    ext T
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext T
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Interior contraction (annihilation) operator `ιᵢ` on `ExteriorSpace n`. -/
def extContract {n : ℕ} (i : Fin n) : Module.End ℝ (ExteriorSpace n) where
  toFun f := WithLp.toLp 2 fun T ↦
    if i ∉ T then koszulSign T i * f (insert i T) else 0
  map_add' f g := by
    ext T
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext T
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

theorem extWedge_extBasis {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    extWedge i (extBasis S) = if i ∉ S then koszulSign S i • extBasis (insert i S) else 0 := by
  ext T
  simp only [extWedge, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, extBasis_apply]
  by_cases hiS : i ∈ S
  · simp only [hiS, not_true_eq_false, ↓reduceIte, PiLp.zero_apply]
    by_cases hiT : i ∈ T
    · have hne : S ≠ T.erase i := fun h ↦ notMem_erase i T (h ▸ hiS)
      simp [hiT, hne]
    · simp [hiT]
  · simp only [hiS, not_false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, extBasis_apply]
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte, koszulSign_erase_self]
      have heq : S = T.erase i ↔ insert i S = T :=
        ⟨fun h ↦ by rw [h, insert_erase hiT], fun h ↦ by rw [← h, erase_insert hiS]⟩
      by_cases hT : insert i S = T
      · rw [ite_eq_left (heq.mpr hT), ite_eq_left hT, ← hT, koszulSign_insert_self]
      · rw [ite_eq_right (mt heq.mp hT), ite_eq_right hT]; simp
    · simp only [hiT, ↓reduceIte]
      have hne : insert i S ≠ T := fun h ↦ hiT (h ▸ mem_insert_self i S)
      simp [hne]

theorem extContract_extBasis {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    extContract i (extBasis S) = if i ∈ S then koszulSign S i • extBasis (S.erase i) else 0 := by
  ext T
  simp only [extContract, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, extBasis_apply]
  by_cases hiS : i ∈ S
  · simp only [hiS, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, extBasis_apply]
    by_cases hiT : i ∈ T
    · simp only [hiT, not_true_eq_false, ↓reduceIte]
      have hne : S.erase i ≠ T := fun h ↦ notMem_erase i S (h.symm ▸ hiT)
      simp [hne]
    · simp only [hiT, not_false_eq_true, ↓reduceIte]
      have heq : S = insert i T ↔ S.erase i = T :=
        ⟨fun h ↦ by rw [h, erase_insert hiT], fun h ↦ by rw [← h, insert_erase hiS]⟩
      by_cases hT : S.erase i = T
      · rw [ite_eq_left (heq.mpr hT), ite_eq_left hT, ← hT, koszulSign_erase_self]
      · rw [ite_eq_right (mt heq.mp hT), ite_eq_right hT]; simp
  · simp only [hiS, ↓reduceIte, PiLp.zero_apply]
    by_cases hiT : i ∈ T
    · simp [hiT]
    · have hne : S ≠ insert i T := fun h ↦ hiS (h ▸ mem_insert_self i T)
      simp [hiT, hne]

/-- Equality of endomorphisms of `ExteriorSpace n` may be checked on `extBasis S`. -/
theorem extEnd_ext {n : ℕ} {A B : Module.End ℝ (ExteriorSpace n)}
    (h : ∀ S : Finset (Fin n), A (extBasis S) = B (extBasis S)) : A = B :=
  (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis.ext h

/-- `extWedge i` and `extContract i` are mutual adjoints on `ExteriorSpace n`. -/
theorem inner_extWedge_eq_inner_extContract {n : ℕ} (i : Fin n) (x y : ExteriorSpace n) :
    ⟪extWedge i x, y⟫_ℝ = ⟪x, extContract i y⟫_ℝ := by
  have hbasis : ∀ S T : Finset (Fin n),
      ⟪extWedge i (extBasis S), extBasis T⟫_ℝ = ⟪extBasis S, extContract i (extBasis T)⟫_ℝ := by
    intro S T
    rw [extWedge_extBasis, extContract_extBasis]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · simp only [hiS, hiT, not_true_eq_false, ↓reduceIte, inner_zero_left,
        real_inner_smul_right, inner_extBasis]
      have hne : S ≠ T.erase i := fun h ↦ notMem_erase i T (h ▸ hiS)
      simp [hne]
    · simp [hiS, hiT]
    · simp only [hiS, hiT, not_false_eq_true, ↓reduceIte, real_inner_smul_left,
        real_inner_smul_right, inner_extBasis]
      have heq : insert i S = T ↔ S = T.erase i :=
        ⟨fun h ↦ by rw [← h, erase_insert hiS], fun h ↦ by rw [h, insert_erase hiT]⟩
      by_cases h : S = T.erase i
      · rw [ite_eq_left (heq.mpr h), ite_eq_left h, h, koszulSign_erase_self]
      · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]; simp
    · simp only [hiS, hiT, not_false_eq_true, ↓reduceIte, inner_zero_right,
        real_inner_smul_left, inner_extBasis]
      have hne : insert i S ≠ T := fun h ↦ hiT (h ▸ mem_insert_self i S)
      simp [hne]
  rw [← (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).sum_repr' x,
    ← (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).sum_repr' y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact sum_congr rfl fun T _ ↦ sum_congr rfl fun S _ ↦ by
    change _ * (_ * ⟪extWedge i (extBasis S), extBasis T⟫_ℝ) =
      _ * (_ * ⟪extBasis S, extContract i (extBasis T)⟫_ℝ)
    rw [hbasis S T]

/-! ### 2. Canonical anticommutation relations (CAR) -/

private lemma koszulSign_anticomm_zero {n : ℕ} (S : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    koszulSign S j * ((if j < i then (-1 : ℝ) else 1) * koszulSign S i) +
      koszulSign S i * ((if i < j then (-1 : ℝ) else 1) * koszulSign S j) = 0 := by
  have hsign : (if j < i then (-1 : ℝ) else 1) + (if i < j then (-1 : ℝ) else 1) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr (le_of_lt h)]
  linear_combination (koszulSign S i * koszulSign S j) * hsign

theorem extWedge_anticomm {n : ℕ} (i j : Fin n) :
    extWedge i * extWedge j + extWedge j * extWedge i = 0 := by
  apply extEnd_ext; intro S
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst hij
    rw [extWedge_extBasis]
    by_cases hi : i ∈ S <;> simp [hi, extWedge_extBasis]
  · rw [extWedge_extBasis j S, extWedge_extBasis i S]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp [hi, hj, extWedge_extBasis, mem_insert]
    · simp [hi, hj, extWedge_extBasis, mem_insert]
    · simp only [hi, hj, not_false_eq_true, ↓reduceIte, map_smul, extWedge_extBasis,
        mem_insert, hij, Ne.symm hij, or_self, smul_smul, insert_comm i j S]
      rw [koszulSign_insert_of_ne hj, koszulSign_insert_of_ne hi, ← add_smul,
        koszulSign_anticomm_zero S hij, zero_smul]

theorem extWedge_sq {n : ℕ} (i : Fin n) : extWedge i * extWedge i = 0 := by
  apply extEnd_ext; intro S
  simp only [mul_apply_eq_comp, LinearMap.zero_apply, extWedge_extBasis]
  by_cases hi : i ∈ S <;> simp [hi, extWedge_extBasis]

theorem extContract_anticomm {n : ℕ} (i j : Fin n) :
    extContract i * extContract j + extContract j * extContract i = 0 := by
  apply extEnd_ext; intro S
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst hij
    rw [extContract_extBasis]
    by_cases hi : i ∈ S <;> simp [hi, extContract_extBasis]
  · rw [extContract_extBasis j S, extContract_extBasis i S]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceIte, map_smul, extContract_extBasis, mem_erase, hij, Ne.symm hij,
        ne_eq, not_false_eq_true, and_self, smul_smul, erase_right_comm]
      rw [koszulSign_erase_of_ne hj, koszulSign_erase_of_ne hi, ← add_smul,
        koszulSign_anticomm_zero S hij, zero_smul]
    · simp [hi, hj, extContract_extBasis]
    · simp [hi, hj, extContract_extBasis]
    · simp [hi, hj]

theorem extContract_sq {n : ℕ} (i : Fin n) : extContract i * extContract i = 0 := by
  apply extEnd_ext; intro S
  simp only [mul_apply_eq_comp, LinearMap.zero_apply, extContract_extBasis]
  by_cases hi : i ∈ S <;> simp [hi, extContract_extBasis]

theorem extWedge_extContract_anticomm {n : ℕ} (i j : Fin n) :
    extWedge i * extContract j + extContract j * extWedge i =
      (if i = j then (1 : ℝ) else 0) • (1 : Module.End ℝ (ExteriorSpace n)) := by
  apply extEnd_ext; intro S
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, one_smul, extWedge_extBasis, extContract_extBasis]
    by_cases hi : i ∈ S
    · simp [hi, extWedge_extBasis, insert_erase hi, smul_smul]
    · simp [hi, extContract_extBasis, erase_insert hi, smul_smul]
  · simp only [hij, ↓reduceIte, zero_smul, extWedge_extBasis, extContract_extBasis]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj, extWedge_extBasis, hij]
    · simp [hi, hj]
    · have hi' : i ∉ S.erase j := fun h ↦ hi (mem_of_mem_erase h)
      have hj' : j ∈ insert i S := mem_insert_of_mem hj
      have hie : insert i (S.erase j) = (insert i S).erase j := by
        ext x; simp only [mem_insert, mem_erase]
        by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
      simp only [hi, hj, not_false_eq_true, ↓reduceIte, map_smul, extWedge_extBasis,
        extContract_extBasis, hi', hj', smul_smul, hie]
      rw [koszulSign_erase_of_ne hj, koszulSign_insert_of_ne hi, ← add_smul,
        koszulSign_anticomm_zero S hij, zero_smul]
    · simp [hi, hj, extContract_extBasis, Ne.symm hij]

/-! ### 3. Left and right Clifford actions `cᵢ = εᵢ - ιᵢ` and `ĉᵢ = εᵢ + ιᵢ` -/

/-- Left Clifford multiplication `cᵢ = εᵢ - ιᵢ`, satisfying `{cᵢ, cⱼ} = -2 δᵢⱼ`. -/
def cliffL {n : ℕ} (i : Fin n) : Module.End ℝ (ExteriorSpace n) :=
  extWedge i - extContract i

/-- Right Clifford multiplication `ĉᵢ = εᵢ + ιᵢ`, satisfying `{ĉᵢ, ĉⱼ} = +2 δᵢⱼ`. -/
def cliffR {n : ℕ} (i : Fin n) : Module.End ℝ (ExteriorSpace n) :=
  extWedge i + extContract i

theorem cliffL_anticomm {n : ℕ} (i j : Fin n) :
    cliffL i * cliffL j + cliffL j * cliffL i =
      (if i = j then (-2 : ℝ) else 0) • (1 : Module.End ℝ (ExteriorSpace n)) := by
  have hww := extWedge_anticomm i j
  have hcc := extContract_anticomm i j
  have hwc := extWedge_extContract_anticomm i j
  have hcw := extWedge_extContract_anticomm j i
  have h1 : cliffL i * cliffL j + cliffL j * cliffL i =
      (extWedge i * extWedge j + extWedge j * extWedge i) +
      (extContract i * extContract j + extContract j * extContract i) -
      (extWedge i * extContract j + extContract j * extWedge i) -
      (extWedge j * extContract i + extContract i * extWedge j) := by
    simp only [cliffL, sub_mul, mul_sub]; abel
  rw [h1, hww, hcc, hwc, hcw]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, zero_add, zero_sub, one_smul]; module
  · simp [hij, Ne.symm hij]

theorem cliffR_anticomm {n : ℕ} (i j : Fin n) :
    cliffR i * cliffR j + cliffR j * cliffR i =
      (if i = j then (2 : ℝ) else 0) • (1 : Module.End ℝ (ExteriorSpace n)) := by
  have hww := extWedge_anticomm i j
  have hcc := extContract_anticomm i j
  have hwc := extWedge_extContract_anticomm i j
  have hcw := extWedge_extContract_anticomm j i
  have h1 : cliffR i * cliffR j + cliffR j * cliffR i =
      (extWedge i * extWedge j + extWedge j * extWedge i) +
      (extContract i * extContract j + extContract j * extContract i) +
      (extWedge i * extContract j + extContract j * extWedge i) +
      (extWedge j * extContract i + extContract i * extWedge j) := by
    simp only [cliffR, add_mul, mul_add]; abel
  rw [h1, hww, hcc, hwc, hcw]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, zero_add, one_smul]; module
  · simp [hij, Ne.symm hij]

theorem cliffL_cliffR_anticomm {n : ℕ} (i j : Fin n) :
    cliffL i * cliffR j + cliffR j * cliffL i = 0 := by
  have hww := extWedge_anticomm i j
  have hcc := extContract_anticomm i j
  have hwc := extWedge_extContract_anticomm i j
  have hcw := extWedge_extContract_anticomm j i
  have h1 : cliffL i * cliffR j + cliffR j * cliffL i =
      (extWedge i * extWedge j + extWedge j * extWedge i) -
      (extContract i * extContract j + extContract j * extContract i) +
      (extWedge i * extContract j + extContract j * extWedge i) -
      (extWedge j * extContract i + extContract i * extWedge j) := by
    simp only [cliffL, cliffR, add_mul, mul_add, sub_mul, mul_sub]; abel
  rw [h1, hww, hcc, hwc, hcw]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp]
theorem cliffL_mul_self {n : ℕ} (i : Fin n) :
    cliffL i * cliffL i = -(1 : Module.End ℝ (ExteriorSpace n)) := by
  have h := cliffL_anticomm i i
  simp only [↓reduceIte] at h
  have h2 : (2 : ℝ) • (cliffL i * cliffL i) =
      (2 : ℝ) • -(1 : Module.End ℝ (ExteriorSpace n)) := by
    rw [two_smul, h, smul_neg, neg_smul]
  exact smul_right_injective _ two_ne_zero h2

@[simp]
theorem cliffR_mul_self {n : ℕ} (i : Fin n) :
    cliffR i * cliffR i = (1 : Module.End ℝ (ExteriorSpace n)) := by
  have h := cliffR_anticomm i i
  simp only [↓reduceIte] at h
  have h2 : (2 : ℝ) • (cliffR i * cliffR i) = (2 : ℝ) • (1 : Module.End ℝ (ExteriorSpace n)) := by
    rw [two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

theorem cliffL_mul_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cliffL i * cliffL j = -(cliffL j * cliffL i) :=
  eq_neg_of_add_eq_zero_left (by simpa [hij] using cliffL_anticomm i j)

theorem cliffR_mul_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cliffR i * cliffR j = -(cliffR j * cliffR i) :=
  eq_neg_of_add_eq_zero_left (by simpa [hij] using cliffR_anticomm i j)

theorem cliffL_mul_cliffR {n : ℕ} (i j : Fin n) :
    cliffL i * cliffR j = -(cliffR j * cliffL i) :=
  eq_neg_of_add_eq_zero_left (cliffL_cliffR_anticomm i j)

theorem cliffR_mul_cliffL {n : ℕ} (i j : Fin n) :
    cliffR j * cliffL i = -(cliffL i * cliffR j) :=
  eq_neg_of_add_eq_zero_right (cliffL_cliffR_anticomm i j)

theorem inner_cliffL {n : ℕ} (i : Fin n) (x y : ExteriorSpace n) :
    ⟪cliffL i x, y⟫_ℝ = -⟪x, cliffL i y⟫_ℝ := by
  simp only [cliffL, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
    inner_extWedge_eq_inner_extContract]
  rw [real_inner_comm (extWedge i y) x, inner_extWedge_eq_inner_extContract,
    real_inner_comm (extContract i x) y]
  ring

theorem inner_cliffR {n : ℕ} (i : Fin n) (x y : ExteriorSpace n) :
    ⟪cliffR i x, y⟫_ℝ = ⟪x, cliffR i y⟫_ℝ := by
  simp only [cliffR, LinearMap.add_apply, inner_add_left, inner_add_right,
    inner_extWedge_eq_inner_extContract]
  rw [real_inner_comm (extWedge i y) x, inner_extWedge_eq_inner_extContract,
    real_inner_comm (extContract i x) y]
  ring

theorem cliffL_extBasis {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    cliffL i (extBasis S) =
      (koszulSign S i * if i ∈ S then (-1 : ℝ) else 1) • extBasis (symmDiff S {i}) := by
  simp only [cliffL, LinearMap.sub_apply, extWedge_extBasis, extContract_extBasis]
  by_cases hi : i ∈ S
  · have hsd : symmDiff S {i} = S.erase i := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, hne⟩ ↦ ⟨hne, hx⟩)
          (fun ⟨hx, hns⟩ ↦ False.elim (hns (hx ▸ hi))),
        fun ⟨hne, hx⟩ ↦ Or.inl ⟨hx, hne⟩⟩
    simp [hi, hsd, neg_smul]
  · have hsd : symmDiff S {i} = insert i S := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ Or.inr hx) (fun ⟨hx, _⟩ ↦ Or.inl hx),
        fun h ↦ h.elim (fun hx ↦ Or.inr ⟨hx, hx ▸ hi⟩)
          (fun hx ↦ Or.inl ⟨hx, fun heq ↦ hi (heq ▸ hx)⟩)⟩
    simp [hi, hsd]

theorem cliffR_extBasis {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    cliffR i (extBasis S) = koszulSign S i • extBasis (symmDiff S {i}) := by
  simp only [cliffR, LinearMap.add_apply, extWedge_extBasis, extContract_extBasis]
  by_cases hi : i ∈ S
  · have hsd : symmDiff S {i} = S.erase i := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, hne⟩ ↦ ⟨hne, hx⟩)
          (fun ⟨hx, hns⟩ ↦ False.elim (hns (hx ▸ hi))),
        fun ⟨hne, hx⟩ ↦ Or.inl ⟨hx, hne⟩⟩
    simp [hi, hsd]
  · have hsd : symmDiff S {i} = insert i S := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ Or.inr hx) (fun ⟨hx, _⟩ ↦ Or.inl hx),
        fun h ↦ h.elim (fun hx ↦ Or.inr ⟨hx, hx ▸ hi⟩)
          (fun hx ↦ Or.inl ⟨hx, fun heq ↦ hi (heq ▸ hx)⟩)⟩
    simp [hi, hsd]

/-! ### 4. Ordered Clifford monomials, trace, and basis of `End(Λ• ℝⁿ)` -/

/-- Ordered product `c_{i_1} ⋯ c_{i_r}` for `I = {i_1 < ⋯ < i_r}`. -/
def cliffLProd {n : ℕ} (I : Finset (Fin n)) : Module.End ℝ (ExteriorSpace n) :=
  ((I.sort (· ≤ ·)).map cliffL).prod

/-- Definitional unfolding of `cliffLProd`. -/
theorem cliffLProd_def {n : ℕ} (I : Finset (Fin n)) :
    cliffLProd I = ((I.sort (· ≤ ·)).map cliffL).prod := by rfl

/-- Ordered product `ĉ_{j_1} ⋯ ĉ_{j_s}` for `J = {j_1 < ⋯ < j_s}`. -/
def cliffRProd {n : ℕ} (J : Finset (Fin n)) : Module.End ℝ (ExteriorSpace n) :=
  ((J.sort (· ≤ ·)).map cliffR).prod

/-- Definitional unfolding of `cliffRProd`. -/
theorem cliffRProd_def {n : ℕ} (J : Finset (Fin n)) :
    cliffRProd J = ((J.sort (· ≤ ·)).map cliffR).prod := by rfl

@[simp]
theorem cliffLProd_empty {n : ℕ} : cliffLProd (∅ : Finset (Fin n)) = 1 := by
  simp [cliffLProd]

@[simp]
theorem cliffRProd_empty {n : ℕ} : cliffRProd (∅ : Finset (Fin n)) = 1 := by
  simp [cliffRProd]

@[simp]
theorem cliffLProd_singleton {n : ℕ} (i : Fin n) :
    cliffLProd ({i} : Finset (Fin n)) = cliffL i := by
  simp [cliffLProd]

@[simp]
theorem cliffRProd_singleton {n : ℕ} (i : Fin n) :
    cliffRProd ({i} : Finset (Fin n)) = cliffR i := by
  simp [cliffRProd]

theorem sort_eq_of_perm_pairwise {n : ℕ} {S : Finset (Fin n)} {l : List (Fin n)}
    (hp : l.Perm S.toList) (hs : l.Pairwise (· ≤ ·)) : S.sort (· ≤ ·) = l :=
  ((S.sort_perm_toList (· ≤ ·)).trans hp.symm).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (S.pairwise_sort (· ≤ ·)) hs

private theorem sort_pairwise_lt {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := S.pairwise_sort (· ≤ ·)
  have hnd := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private theorem list_prod_cliffL_extBasis {n : ℕ} (l : List (Fin n)) (S : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (l.map cliffL).prod (extBasis S) =
        s • extBasis (l.foldr (fun i T ↦ symmDiff T {i}) S) := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨s, hs, hEq⟩ := ih
    let T₀ : Finset (Fin n) := l.foldr (fun j T ↦ symmDiff T {j}) S
    refine ⟨s * (koszulSign T₀ i * if i ∈ T₀ then -1 else 1), ?_, ?_⟩
    · have hk : koszulSign T₀ i = 1 ∨ koszulSign T₀ i = -1 := by
        unfold koszulSign
        rcases Nat.even_or_odd (T₀.filter (· < i)).card with h | h
        · exact Or.inl h.neg_one_pow
        · exact Or.inr h.neg_one_pow
      split_ifs <;> rcases hs with rfl | rfl <;> rcases hk with hk | hk <;> simp [hk]
    · simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, hEq, map_smul,
        cliffL_extBasis, List.foldr_cons, smul_smul, T₀]

private theorem list_prod_cliffR_extBasis {n : ℕ} (l : List (Fin n)) (S : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (l.map cliffR).prod (extBasis S) =
        s • extBasis (l.foldr (fun i T ↦ symmDiff T {i}) S) := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨s, hs, hEq⟩ := ih
    let T₀ : Finset (Fin n) := l.foldr (fun j T ↦ symmDiff T {j}) S
    refine ⟨s * koszulSign T₀ i, ?_, ?_⟩
    · have hk : koszulSign T₀ i = 1 ∨ koszulSign T₀ i = -1 := by
        unfold koszulSign
        rcases Nat.even_or_odd (T₀.filter (· < i)).card with h | h
        · exact Or.inl h.neg_one_pow
        · exact Or.inr h.neg_one_pow
      rcases hs with rfl | rfl <;> rcases hk with hk | hk <;> simp [hk]
    · simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, hEq, map_smul,
        cliffR_extBasis, List.foldr_cons, smul_smul, T₀]

private theorem foldr_symmDiff_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup)
    (S : Finset (Fin n)) :
    l.foldr (fun i T ↦ symmDiff T {i}) S = symmDiff S l.toFinset := by
  induction l with
  | nil => ext x; simp [mem_symmDiff]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2, List.toFinset_cons]
    ext x
    simp only [mem_symmDiff, mem_singleton, mem_insert]
    have hni : i ∉ l.toFinset := by simpa using hl.1
    by_cases hx : x = i
    · subst hx; simp [hni]
    · simp [hx]

theorem cliffLProd_extBasis_exists_sign {n : ℕ} (I S : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ cliffLProd I (extBasis S) = s • extBasis (symmDiff S I) := by
  obtain ⟨s, hs, hEq⟩ := list_prod_cliffL_extBasis (I.sort (· ≤ ·)) S
  rw [foldr_symmDiff_nodup (I.sort_nodup (· ≤ ·)), sort_toFinset] at hEq
  exact ⟨s, hs, hEq⟩

theorem cliffRProd_extBasis_exists_sign {n : ℕ} (J S : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ cliffRProd J (extBasis S) = s • extBasis (symmDiff S J) := by
  obtain ⟨s, hs, hEq⟩ := list_prod_cliffR_extBasis (J.sort (· ≤ ·)) S
  rw [foldr_symmDiff_nodup (J.sort_nodup (· ≤ ·)), sort_toFinset] at hEq
  exact ⟨s, hs, hEq⟩

theorem cliffL_mul_list_prod_cliffL {n : ℕ} (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    cliffL i * (l.map cliffL).prod =
      (if i ∈ l then (-1 : ℝ) ^ (l.length - 1) else (-1 : ℝ) ^ l.length) •
        ((l.map cliffL).prod * cliffL i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.mem_cons, List.length_cons]
    by_cases hij : i = j
    · subst hij
      simp only [true_or, ↓reduceIte, add_tsub_cancel_right]
      have hnot : i ∉ l := hl.1
      have hih := ih hl.2
      simp only [hnot, ↓reduceIte] at hih
      calc cliffL i * (cliffL i * (l.map cliffL).prod)
          = (cliffL i * cliffL i) * (l.map cliffL).prod := by rw [mul_assoc]
        _ = (l.map cliffL).prod * (cliffL i * cliffL i) := by
            rw [cliffL_mul_self, neg_mul, mul_neg, one_mul, mul_one]
        _ = ((l.map cliffL).prod * cliffL i) * cliffL i := by rw [mul_assoc]
        _ = ((-1 : ℝ) ^ l.length • ((l.map cliffL).prod * cliffL i)) *
              ((-1 : ℝ) ^ l.length • cliffL i) := by
            rw [smul_mul_smul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        _ = (-1 : ℝ) ^ l.length • (cliffL i * (l.map cliffL).prod * cliffL i) := by
            rw [← hih, mul_smul_comm]
        _ = (-1 : ℝ) ^ l.length • (cliffL i * ((l.map cliffL).prod * cliffL i)) := by
            rw [mul_assoc]
    · have hih := ih hl.2
      simp only [hij, false_or]
      calc cliffL i * (cliffL j * (l.map cliffL).prod)
          = (cliffL i * cliffL j) * (l.map cliffL).prod := by rw [mul_assoc]
        _ = -(cliffL j * cliffL i) * (l.map cliffL).prod := by rw [cliffL_mul_of_ne hij]
        _ = -(cliffL j * (cliffL i * (l.map cliffL).prod)) := by rw [neg_mul, mul_assoc]
        _ = -(cliffL j * ((if i ∈ l then (-1 : ℝ) ^ (l.length - 1) else (-1 : ℝ) ^ l.length) •
              ((l.map cliffL).prod * cliffL i))) := by rw [hih]
        _ = (if i ∈ l then (-1 : ℝ) ^ (l.length + 1 - 1) else (-1 : ℝ) ^ (l.length + 1)) •
              (cliffL j * (l.map cliffL).prod * cliffL i) := by
            rw [mul_smul_comm, ← neg_smul, mul_assoc]
            split_ifs with hmem
            · have hpos : 1 ≤ l.length := List.length_pos_of_mem hmem
              have hlen : l.length + 1 - 1 = (l.length - 1) + 1 := by omega
              congr 1
              rw [hlen, pow_succ']; ring
            · congr 1; rw [pow_succ']; ring

theorem cliffL_mul_cliffLProd {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    cliffL i * cliffLProd I =
      (if i ∈ I then (-1 : ℝ) ^ (I.card - 1) else (-1 : ℝ) ^ I.card) •
        (cliffLProd I * cliffL i) := by
  have h := cliffL_mul_list_prod_cliffL i (I.sort (· ≤ ·)) (I.sort_nodup (· ≤ ·))
  simpa [cliffLProd, mem_sort, length_sort] using h

theorem cliffL_mul_cliffRProd {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    cliffL i * cliffRProd J = (-1 : ℝ) ^ J.card • (cliffRProd J * cliffL i) := by
  have h : ∀ l : List (Fin n),
      cliffL i * (l.map cliffR).prod = (-1 : ℝ) ^ l.length • ((l.map cliffR).prod * cliffL i) := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [← mul_assoc, cliffL_mul_cliffR, neg_mul, mul_assoc, ih, mul_smul_comm, ← neg_smul,
        pow_succ', neg_one_mul, mul_assoc]
  simpa [cliffRProd, length_sort] using h (J.sort (· ≤ ·))

theorem cliffR_mul_cliffLProd {n : ℕ} (j : Fin n) (I : Finset (Fin n)) :
    cliffR j * cliffLProd I = (-1 : ℝ) ^ I.card • (cliffLProd I * cliffR j) := by
  have h : ∀ l : List (Fin n),
      cliffR j * (l.map cliffL).prod = (-1 : ℝ) ^ l.length • ((l.map cliffL).prod * cliffR j) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [← mul_assoc, cliffR_mul_cliffL, neg_mul, mul_assoc, ih, mul_smul_comm, ← neg_smul,
        pow_succ', neg_one_mul, mul_assoc]
  simpa [cliffLProd, length_sort] using h (I.sort (· ≤ ·))

theorem cliffLProd_mul_cliffRProd_comm {n : ℕ} (I J : Finset (Fin n)) :
    cliffRProd J * cliffLProd I =
      (-1 : ℝ) ^ (I.card * J.card) • (cliffLProd I * cliffRProd J) := by
  have h : ∀ l : List (Fin n),
      (l.map cliffR).prod * cliffLProd I =
        (-1 : ℝ) ^ (I.card * l.length) • (cliffLProd I * (l.map cliffR).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, cliffR_mul_cliffLProd, smul_mul_assoc,
        smul_smul, ← pow_add, mul_assoc, mul_add, mul_one, add_comm]
  simpa [cliffRProd, length_sort] using h (J.sort (· ≤ ·))

private theorem list_prod_mul_exists_sign {n : ℕ}
    (g : Fin n → Module.End ℝ (ExteriorSpace n))
    (hsq : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ g i * g i = ε • 1)
    (hanti : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i))
    (I I' : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ((I.sort (· ≤ ·)).map g).prod * ((I'.sort (· ≤ ·)).map g).prod =
        s • (((symmDiff I I').sort (· ≤ ·)).map g).prod := by
  have hstep : ∀ (i : Fin n) (K : Finset (Fin n)),
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        g i * ((K.sort (· ≤ ·)).map g).prod =
          s • (((symmDiff {i} K).sort (· ≤ ·)).map g).prod := by
    intro i K
    have hsort : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          g i * (l.map g).prod =
            s • (((symmDiff {i} l.toFinset).sort (· ≤ ·)).map g).prod := by
      intro l hl
      induction l with
      | nil =>
        refine ⟨1, Or.inl rfl, ?_⟩
        have hsd : symmDiff ({i} : Finset (Fin n)) ∅ = {i} := by ext x; simp [mem_symmDiff]
        simp [hsd]
      | cons j l ih =>
        rw [List.pairwise_cons] at hl
        have hnodup : (j :: l).Nodup :=
          List.nodup_cons.mpr ⟨fun h ↦ lt_irrefl j (hl.1 j h), hl.2.imp ne_of_lt⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · refine ⟨1, Or.inl rfl, ?_⟩
          have hmem : i ∉ l := fun h ↦ lt_asymm hij (hl.1 i h)
          have hsd : symmDiff {i} (j :: l).toFinset = insert i (j :: l).toFinset := by
            ext x; simp only [mem_symmDiff, mem_singleton, List.mem_toFinset, List.mem_cons,
              mem_insert]
            by_cases hx : x = i
            · rw [hx]; simp [ne_of_lt hij, hmem]
            · simp [hx]
          have hsorted : (insert i (j :: l).toFinset).sort (· ≤ ·) = i :: j :: l := by
            apply sort_eq_of_perm_pairwise
            · refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr
                ⟨by simp [ne_of_lt hij, hmem], hnodup⟩) (Finset.nodup_toList _)).mpr fun x ↦ ?_
              simp
            · refine List.Pairwise.cons (fun x hx ↦ ?_)
                (List.Pairwise.cons (fun x hx ↦ le_of_lt (hl.1 x hx)) (hl.2.imp le_of_lt))
              simp only [List.mem_cons] at hx
              exact hx.elim (fun h ↦ le_of_lt (h ▸ hij))
                (fun h ↦ le_of_lt (lt_trans hij (hl.1 x h)))
          rw [hsd, hsorted]; simp
        · obtain ⟨ε, hε, hεsq⟩ := hsq i
          refine ⟨ε, hε, ?_⟩
          have hmem : i ∉ l := fun h ↦ lt_irrefl i (hl.1 i h)
          have hsd : symmDiff {i} (i :: l).toFinset = l.toFinset := by
            ext x; simp only [mem_symmDiff, mem_singleton, List.mem_toFinset, List.mem_cons]
            by_cases hx : x = i
            · rw [hx]; simp [hmem]
            · simp [hx]
          have hsorted : l.toFinset.sort (· ≤ ·) = l := by
            apply sort_eq_of_perm_pairwise
            · exact (List.perm_ext_iff_of_nodup (hl.2.imp ne_of_lt)
                (Finset.nodup_toList _)).mpr fun x ↦ by simp
            · exact hl.2.imp le_of_lt
          rw [hsd, hsorted, List.map_cons, List.prod_cons, ← mul_assoc, hεsq, smul_mul_assoc,
            one_mul]
        · obtain ⟨s, hs, hEq⟩ := ih hl.2
          refine ⟨-s, hs.elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h])), ?_⟩
          have hsd : symmDiff {i} (j :: l).toFinset = insert j (symmDiff {i} l.toFinset) := by
            ext x; simp only [mem_symmDiff, mem_singleton, List.mem_toFinset, List.mem_cons,
              mem_insert]
            by_cases hxj : x = j
            · rw [hxj]
              have hnj : j ∉ l := fun h ↦ lt_irrefl j (hl.1 j h)
              simp [hnj, ne_of_lt hji]
            · simp [hxj]
          have hltj : ∀ x ∈ symmDiff {i} l.toFinset, j < x := by
            intro x hx
            simp only [mem_symmDiff, mem_singleton, List.mem_toFinset] at hx
            exact hx.elim (fun h ↦ h.1 ▸ hji) (fun h ↦ hl.1 x h.1)
          have hsorted : (insert j (symmDiff {i} l.toFinset)).sort (· ≤ ·) =
              j :: (symmDiff {i} l.toFinset).sort (· ≤ ·) := by
            have hjnot : j ∉ symmDiff {i} l.toFinset := fun h ↦ lt_irrefl j (hltj j h)
            apply sort_eq_of_perm_pairwise
            · refine (List.perm_ext_iff_of_nodup
                (List.nodup_cons.mpr ⟨fun h ↦ hjnot ((mem_sort (· ≤ ·)).mp h),
                  (symmDiff {i} l.toFinset).sort_nodup (· ≤ ·)⟩)
                (Finset.nodup_toList _)).mpr fun x ↦ ?_
              simp [mem_sort]
            · refine List.Pairwise.cons
                (fun x hx ↦ le_of_lt (hltj x ((mem_sort (· ≤ ·)).mp hx)))
                ((symmDiff {i} l.toFinset).pairwise_sort (· ≤ ·))
          rw [hsd, hsorted, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
            ← mul_assoc, hanti (ne_of_gt hji), neg_mul, mul_assoc, hEq,
            mul_smul_comm, ← neg_smul]
    obtain ⟨s, hs, hEq⟩ := hsort (K.sort (· ≤ ·)) (sort_pairwise_lt K)
    rw [sort_toFinset] at hEq
    exact ⟨s, hs, hEq⟩
  have hl : ∀ (l : List (Fin n)) (K : Finset (Fin n)), l.Nodup →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (l.map g).prod * ((K.sort (· ≤ ·)).map g).prod =
          s • (((symmDiff l.toFinset K).sort (· ≤ ·)).map g).prod := by
    intro l
    induction l with
    | nil =>
      intro K _
      refine ⟨1, Or.inl rfl, ?_⟩
      have hsd : symmDiff (∅ : Finset (Fin n)) K = K := by ext x; simp [mem_symmDiff]
      simp [hsd]
    | cons i l ih =>
      intro K hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨s₁, hs₁, hEq₁⟩ := ih K hnd.2
      obtain ⟨s₂, hs₂, hEq₂⟩ := hstep i (symmDiff l.toFinset K)
      refine ⟨s₁ * s₂, ?_, ?_⟩
      · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
      · simp only [List.map_cons, List.prod_cons, mul_assoc, hEq₁, mul_smul_comm, hEq₂, smul_smul]
        congr 2
        rw [List.toFinset_cons, show insert i l.toFinset = symmDiff {i} l.toFinset by
          ext x; simp only [mem_insert, mem_symmDiff, mem_singleton, List.mem_toFinset]
          by_cases hx : x = i
          · rw [hx]; simp [hnd.1]
          · simp [hx], symmDiff_assoc]
  obtain ⟨s, hs, hEq⟩ := hl (I.sort (· ≤ ·)) I' (I.sort_nodup (· ≤ ·))
  rw [sort_toFinset] at hEq
  exact ⟨s, hs, hEq⟩

/-- Multiplication of two left Clifford monomials yields a `±1` sign times
`cliffLProd (I Δ I')`. -/
theorem cliffLProd_mul_cliffLProd_exists_sign {n : ℕ} (I I' : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      cliffLProd I * cliffLProd I' = s • cliffLProd (symmDiff I I') :=
  list_prod_mul_exists_sign cliffL (fun i ↦ ⟨-1, Or.inr rfl, by simp⟩)
    (fun h ↦ cliffL_mul_of_ne h) I I'

/-- Multiplication of two right Clifford monomials yields a `±1` sign times
`cliffRProd (J Δ J')`. -/
theorem cliffRProd_mul_cliffRProd_exists_sign {n : ℕ} (J J' : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      cliffRProd J * cliffRProd J' = s • cliffRProd (symmDiff J J') :=
  list_prod_mul_exists_sign cliffR (fun i ↦ ⟨1, Or.inl rfl, by simp⟩)
    (fun h ↦ cliffR_mul_of_ne h) J J'

theorem trace_extEnd_eq_sum {n : ℕ} (T : Module.End ℝ (ExteriorSpace n)) :
    LinearMap.trace ℝ (ExteriorSpace n) T =
      ∑ S : Finset (Fin n), ⟪extBasis S, T (extBasis S)⟫_ℝ := by
  let b := (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b T, Matrix.trace]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rfl

theorem trace_one_exteriorSpace (n : ℕ) :
    LinearMap.trace ℝ (ExteriorSpace n) (1 : Module.End ℝ (ExteriorSpace n)) = (2 : ℝ) ^ n := by
  change LinearMap.trace ℝ (ExteriorSpace n) LinearMap.id = (2 : ℝ) ^ n
  rw [LinearMap.trace_id, finrank_euclideanSpace, Fintype.card_finset, Fintype.card_fin]
  simp

/-- **Exact Clifford trace formula**: `tr_{Λ•}(c_I ĉ_J) = 2ⁿ` if `I = ∅ ∧ J = ∅`, else `0`. -/
theorem trace_cliffLProd_mul_cliffRProd {n : ℕ} (I J : Finset (Fin n)) :
    LinearMap.trace ℝ (ExteriorSpace n) (cliffLProd I * cliffRProd J) =
      if I = ∅ ∧ J = ∅ then (2 : ℝ) ^ n else 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    by_cases hI : I = ∅
    · subst hI
      rw [ite_eq_left ⟨rfl, rfl⟩, cliffLProd_empty, cliffRProd_empty, mul_one,
        trace_one_exteriorSpace]
    · simp only [hI, and_self, ↓reduceIte]
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hI
      have hconj : cliffL i * (cliffLProd I * cliffRProd I) * (-cliffL i) =
          -(cliffLProd I * cliffRProd I) := by
        rw [← mul_assoc, cliffL_mul_cliffLProd, ite_eq_left hi, smul_mul_assoc, mul_assoc,
          cliffL_mul_cliffRProd, mul_smul_comm, smul_smul, ← pow_add,
          show I.card - 1 + I.card = 2 * (I.card - 1) + 1 by
            have := card_pos.mpr ⟨i, hi⟩; omega,
          Odd.neg_one_pow ⟨I.card - 1, rfl⟩, neg_one_smul, mul_neg, neg_mul, neg_neg,
          mul_assoc, mul_assoc (cliffRProd I), cliffL_mul_self, mul_neg, mul_one, mul_neg]
      have htr := congrArg (LinearMap.trace ℝ (ExteriorSpace n)) hconj
      rw [LinearMap.trace_mul_comm, ← mul_assoc, neg_mul, cliffL_mul_self, neg_neg, one_mul,
        map_neg] at htr
      linarith
  · have hnot : ¬(I = ∅ ∧ J = ∅) := fun ⟨h1, h2⟩ ↦ hIJ (h1.trans h2.symm)
    rw [ite_eq_right hnot, trace_extEnd_eq_sum]
    refine sum_eq_zero fun S _ ↦ ?_
    obtain ⟨s₁, _, h₁⟩ := cliffRProd_extBasis_exists_sign J S
    obtain ⟨s₂, _, h₂⟩ := cliffLProd_extBasis_exists_sign I (symmDiff S J)
    rw [mul_apply_eq_comp, h₁, map_smul, h₂, smul_smul, real_inner_smul_right, inner_extBasis]
    have hne : S ≠ symmDiff (symmDiff S J) I := by
      intro heq
      have hJI : J = I := by
        ext x
        have hx := congrArg (x ∈ ·) heq
        simp only [mem_symmDiff] at hx
        tauto
      exact hIJ hJI.symm
    simp [hne]

/-- Inverse of `cliffLProd I * cliffRProd J` up to sign `±1`. -/
theorem exists_inv_cliffLProd_mul_cliffRProd {n : ℕ} (I J : Finset (Fin n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (s • (cliffLProd I * cliffRProd J)) * (cliffLProd I * cliffRProd J) = 1 := by
  obtain ⟨s₁, hs₁, h₁⟩ := cliffLProd_mul_cliffLProd_exists_sign I I
  obtain ⟨s₂, hs₂, h₂⟩ := cliffRProd_mul_cliffRProd_exists_sign J J
  rw [symmDiff_self, Finset.bot_eq_empty, cliffLProd_empty] at h₁
  rw [symmDiff_self, Finset.bot_eq_empty, cliffRProd_empty] at h₂
  let s₃ : ℝ := (-1 : ℝ) ^ (I.card * J.card)
  have hs₃ : s₃ = 1 ∨ s₃ = -1 := by
    rcases Nat.even_or_odd (I.card * J.card) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  refine ⟨s₁ * s₂ * s₃, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with hs₃ | hs₃ <;>
      simp [hs₃]
  · have hmul : (cliffLProd I * cliffRProd J) * (cliffLProd I * cliffRProd J) =
        (s₁ * s₂ * s₃) • (1 : Module.End ℝ (ExteriorSpace n)) := by
      calc (cliffLProd I * cliffRProd J) * (cliffLProd I * cliffRProd J)
          = cliffLProd I * (cliffRProd J * cliffLProd I) * cliffRProd J := by
              simp only [mul_assoc]
        _ = cliffLProd I * (s₃ • (cliffLProd I * cliffRProd J)) * cliffRProd J := by
              rw [cliffLProd_mul_cliffRProd_comm]
        _ = s₃ • ((cliffLProd I * cliffLProd I) * (cliffRProd J * cliffRProd J)) := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = s₃ • ((s₁ • (1 : Module.End ℝ (ExteriorSpace n))) * (s₂ • 1)) := by rw [h₁, h₂]
        _ = (s₁ * s₂ * s₃) • (1 : Module.End ℝ (ExteriorSpace n)) := by
              rw [smul_mul_smul_comm, mul_one, smul_smul]; congr 1; ring
    rw [smul_mul_assoc, hmul, smul_smul]
    have hsq : (s₁ * s₂ * s₃) * (s₁ * s₂ * s₃) = 1 := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with hs₃ | hs₃ <;>
        simp [hs₃]
    rw [hsq, one_smul]

/-- The family `{(I, J) ↦ c_I ĉ_J}` is linearly independent in
`Module.End ℝ (ExteriorSpace n)`. -/
theorem linearIndependent_cliffLProd_mul_cliffRProd (n : ℕ) :
    LinearIndependent ℝ (fun p : Finset (Fin n) × Finset (Fin n) ↦
      cliffLProd p.1 * cliffRProd p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  obtain ⟨I, J⟩ := p
  obtain ⟨s, _, hinv⟩ := exists_inv_cliffLProd_mul_cliffRProd I J
  have htr : LinearMap.trace ℝ (ExteriorSpace n)
      ((s • (cliffLProd I * cliffRProd J)) *
        ∑ q : Finset (Fin n) × Finset (Fin n), g q • (cliffLProd q.1 * cliffRProd q.2)) = 0 := by
    rw [hg, mul_zero, map_zero]
  rw [mul_sum, map_sum] at htr
  rw [sum_eq_single (I, J)] at htr
  · rw [mul_smul_comm, hinv, map_smul, trace_one_exteriorSpace, smul_eq_mul] at htr
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (mul_eq_zero.mp htr).resolve_right (ne_of_gt hpos)
  · intro ⟨I', J'⟩ _ hne
    rw [mul_smul_comm, map_smul, smul_eq_mul, smul_mul_assoc, map_smul, smul_eq_mul]
    obtain ⟨s₁, _, h₁⟩ := cliffLProd_mul_cliffLProd_exists_sign I I'
    obtain ⟨s₂, _, h₂⟩ := cliffRProd_mul_cliffRProd_exists_sign J J'
    have hprod : (cliffLProd I * cliffRProd J) * (cliffLProd I' * cliffRProd J') =
        ((-1 : ℝ) ^ (I'.card * J.card) * s₁ * s₂) •
          (cliffLProd (symmDiff I I') * cliffRProd (symmDiff J J')) := by
      calc (cliffLProd I * cliffRProd J) * (cliffLProd I' * cliffRProd J')
          = cliffLProd I * (cliffRProd J * cliffLProd I') * cliffRProd J' := by
              simp only [mul_assoc]
        _ = cliffLProd I * ((-1 : ℝ) ^ (I'.card * J.card) • (cliffLProd I' * cliffRProd J)) *
              cliffRProd J' := by rw [cliffLProd_mul_cliffRProd_comm]
        _ = (-1 : ℝ) ^ (I'.card * J.card) •
              ((cliffLProd I * cliffLProd I') * (cliffRProd J * cliffRProd J')) := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (-1 : ℝ) ^ (I'.card * J.card) •
              ((s₁ • cliffLProd (symmDiff I I')) * (s₂ • cliffRProd (symmDiff J J'))) := by
              rw [h₁, h₂]
        _ = ((-1 : ℝ) ^ (I'.card * J.card) * s₁ * s₂) •
              (cliffLProd (symmDiff I I') * cliffRProd (symmDiff J J')) := by
              rw [smul_mul_smul_comm, smul_smul]; congr 1; ring
    rw [hprod, map_smul, trace_cliffLProd_mul_cliffRProd, smul_eq_mul]
    have hnot : ¬(symmDiff I I' = ∅ ∧ symmDiff J J' = ∅) := by
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext (symmDiff_eq_bot.mp h1).symm (symmDiff_eq_bot.mp h2).symm)
    rw [ite_eq_right hnot, mul_zero, mul_zero, mul_zero]
  · intro h; exact False.elim (h (mem_univ _))

/-- The Clifford monomial basis `{(I, J) ↦ c_I ĉ_J}` of `Module.End ℝ (ExteriorSpace n)`. -/
def cliffordEndBasis (n : ℕ) :
    Basis (Finset (Fin n) × Finset (Fin n)) ℝ (Module.End ℝ (ExteriorSpace n)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_cliffLProd_mul_cliffRProd n)
    (by
      let b := (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
      rw [(LinearMap.toMatrix b b).finrank_eq, finrank_matrix, finrank_self, mul_one,
        Fintype.card_prod])

@[simp]
theorem cliffordEndBasis_apply {n : ℕ} (I J : Finset (Fin n)) :
    cliffordEndBasis n (I, J) = cliffLProd I * cliffRProd J := by
  simp [cliffordEndBasis]

/-! ### 5. Signature chirality operator `τ = (-1)^k c_0 ⋯ c_{4k-1}` and Berezin trace -/

/-- The chirality involution `τ = (-1)^k c_0 ⋯ c_{4k-1}` on `ExteriorSpace (4 * k)`. -/
def signatureChirality (k : ℕ) : Module.End ℝ (ExteriorSpace (4 * k)) :=
  (-1 : ℝ) ^ k • cliffLProd Finset.univ

/-- Definitional unfolding of `signatureChirality`. -/
theorem signatureChirality_def (k : ℕ) :
    signatureChirality k = (-1 : ℝ) ^ k • cliffLProd Finset.univ := by rfl

theorem cliffLProd_univ_mul_self (k : ℕ) :
    cliffLProd (Finset.univ : Finset (Fin (4 * k))) *
      cliffLProd (Finset.univ : Finset (Fin (4 * k))) = 1 := by
  have hrev : ∀ (l : List (Fin (4 * k))), l.Nodup →
      (l.map cliffL).prod * (l.map cliffL).prod =
        (-1 : ℝ) ^ (l.length * (l.length + 1) / 2) •
          (1 : Module.End ℝ (ExteriorSpace (4 * k))) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hcomm := cliffL_mul_list_prod_cliffL i l hnd.2
      simp only [hnd.1, ↓reduceIte] at hcomm
      calc cliffL i * (l.map cliffL).prod * (cliffL i * (l.map cliffL).prod)
          = cliffL i * ((l.map cliffL).prod * cliffL i) * (l.map cliffL).prod := by
              simp only [mul_assoc]
        _ = cliffL i * ((-1 : ℝ) ^ l.length • (cliffL i * (l.map cliffL).prod)) *
              (l.map cliffL).prod := by
              rw [hcomm, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        _ = (-1 : ℝ) ^ l.length • ((cliffL i * cliffL i) *
              ((l.map cliffL).prod * (l.map cliffL).prod)) := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (-1 : ℝ) ^ l.length • (-(1 : Module.End ℝ (ExteriorSpace (4 * k))) *
              ((-1 : ℝ) ^ (l.length * (l.length + 1) / 2) • 1)) := by
              rw [cliffL_mul_self, ih hnd.2]
        _ = (-1 : ℝ) ^ ((l.length + 1) * (l.length + 1 + 1) / 2) •
              (1 : Module.End ℝ (ExteriorSpace (4 * k))) := by
              rw [neg_mul, one_mul, smul_neg, ← neg_one_smul ℝ, smul_smul, smul_smul]
              congr 1
              rw [show (-1 : ℝ) * (-1) ^ l.length * (-1) ^ (l.length * (l.length + 1) / 2) =
                  (-1 : ℝ) ^ (1 + l.length + l.length * (l.length + 1) / 2) by
                rw [pow_add, pow_add, pow_one]]
              congr 1
              have hdiv := (Nat.even_mul_succ_self l.length).two_dvd
              have hdiv2 := (Nat.even_mul_succ_self (l.length + 1)).two_dvd
              have h2 : 2 * (1 + l.length + l.length * (l.length + 1) / 2) =
                  2 * ((l.length + 1) * (l.length + 1 + 1) / 2) := by
                rw [Nat.mul_div_cancel' hdiv2, mul_add, Nat.mul_div_cancel' hdiv]; ring
              omega
  have h := hrev (Finset.univ.sort (· ≤ ·)) (Finset.univ.sort_nodup (· ≤ ·))
  simp only [length_sort, card_univ, Fintype.card_fin] at h
  rw [cliffLProd, h]
  have heven : Even (4 * k * (4 * k + 1) / 2) := by
    refine ⟨k * (4 * k + 1), ?_⟩
    have hmul : 4 * k * (4 * k + 1) = 2 * (2 * (k * (4 * k + 1))) := by ring
    omega
  rw [heven.neg_one_pow, one_smul]

@[simp]
theorem signatureChirality_mul_self (k : ℕ) :
    signatureChirality k * signatureChirality k = 1 := by
  rw [signatureChirality, smul_mul_smul_comm, cliffLProd_univ_mul_self, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]

theorem signatureChirality_mul_cliffL {k : ℕ} (i : Fin (4 * k)) :
    signatureChirality k * cliffL i = -(cliffL i * signatureChirality k) := by
  rw [signatureChirality, mul_smul_comm, smul_mul_assoc, cliffL_mul_cliffLProd,
    ite_eq_left (mem_univ i), card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 i
  · have hodd : Odd (4 * k - 1) := ⟨2 * k - 1, by omega⟩
    rw [hodd.neg_one_pow, neg_one_smul, smul_neg, neg_neg]

theorem signatureChirality_mul_cliffR {k : ℕ} (j : Fin (4 * k)) :
    signatureChirality k * cliffR j = cliffR j * signatureChirality k := by
  have heven : Even (4 * k) := ⟨2 * k, by omega⟩
  rw [signatureChirality, mul_smul_comm, smul_mul_assoc, cliffR_mul_cliffLProd,
    card_univ, Fintype.card_fin, heven.neg_one_pow, one_smul]

/-- **Berezin supertrace**: `tr_{Λ•}(τ c_I ĉ_J) = (-1)^k 2^{4k}` if `I = univ ∧ J = ∅`,
else `0`. -/
theorem trace_signatureChirality_mul_clifford {k : ℕ} (I J : Finset (Fin (4 * k))) :
    LinearMap.trace ℝ (ExteriorSpace (4 * k))
        (signatureChirality k * (cliffLProd I * cliffRProd J)) =
      if I = Finset.univ ∧ J = ∅ then (-1 : ℝ) ^ k * (2 : ℝ) ^ (4 * k) else 0 := by
  rw [signatureChirality, smul_mul_assoc, map_smul, smul_eq_mul, ← mul_assoc]
  by_cases hI : I = Finset.univ
  · subst hI
    rw [cliffLProd_univ_mul_self, one_mul,
      show cliffRProd J = cliffLProd (∅ : Finset (Fin (4 * k))) * cliffRProd J by simp,
      trace_cliffLProd_mul_cliffRProd]
    by_cases hJ : J = ∅ <;> simp [hJ]
  · obtain ⟨s, _, hEq⟩ := cliffLProd_mul_cliffLProd_exists_sign Finset.univ I
    rw [hEq, smul_mul_assoc, map_smul, trace_cliffLProd_mul_cliffRProd, smul_eq_mul]
    have hne : symmDiff (Finset.univ : Finset (Fin (4 * k))) I ≠ ∅ :=
      fun h ↦ hI (symmDiff_eq_bot.mp h).symm
    simp [hI, hne]

/-! ### 6. Induced `so(n)` action and algebraic Lichnerowicz identity -/

/-- Induced `so(n)` derivation action `∑ p q, A p q • ε_p ι_q` written in Clifford generators:
for skew-symmetric `A`, it equals `(1/4) • ∑ p q, A p q • (ĉ_p ĉ_q - c_p c_q)`. -/
theorem soAction_eq_clifford {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ p q, A p q = -A q p) :
    (∑ p : Fin n, ∑ q : Fin n, A p q • (extWedge p * extContract q)) =
      (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
        A p q • (cliffR p * cliffR q - cliffL p * cliffL q) := by
  have h1 : ∀ p q : Fin n,
      (4 : ℝ) • (extWedge p * extContract q) =
        (cliffR p * cliffR q - cliffL p * cliffL q) +
        (cliffL p * cliffR q - cliffR p * cliffL q) := by
    intro p q
    have hε : (2 : ℝ) • extWedge p = cliffR p + cliffL p := by
      simp only [cliffR, cliffL, two_smul]; abel
    have hι : (2 : ℝ) • extContract q = cliffR q - cliffL q := by
      simp only [cliffR, cliffL, two_smul]; abel
    calc (4 : ℝ) • (extWedge p * extContract q)
        = ((2 : ℝ) • extWedge p) * ((2 : ℝ) • extContract q) := by
            rw [smul_mul_smul_comm]; norm_num
      _ = (cliffR p + cliffL p) * (cliffR q - cliffL q) := by rw [hε, hι]
      _ = (cliffR p * cliffR q - cliffL p * cliffL q) +
            (cliffL p * cliffR q - cliffR p * cliffL q) := by
            simp only [add_mul, mul_sub]; abel
  have hcross :
      ∑ p : Fin n, ∑ q : Fin n, A p q • (cliffL p * cliffR q - cliffR p * cliffL q) = 0 := by
    have h2 : ∀ p q : Fin n,
        A p q • (cliffL p * cliffR q - cliffR p * cliffL q) =
          A p q • (cliffL p * cliffR q) + A p q • (cliffL q * cliffR p) := by
      intro p q
      rw [cliffR_mul_cliffL, sub_neg_eq_add, smul_add]
    simp_rw [h2, sum_add_distrib]
    have hswap : (∑ p : Fin n, ∑ q : Fin n, A p q • (cliffL q * cliffR p)) =
        -(∑ p : Fin n, ∑ q : Fin n, A p q • (cliffL p * cliffR q)) := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [hA q p, neg_smul]
    rw [hswap, add_neg_cancel]
  apply smul_right_injective (M := Module.End ℝ (ExteriorSpace n)) (by norm_num : (4 : ℝ) ≠ 0)
  dsimp only
  rw [smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul, smul_sum]
  simp_rw [smul_sum, smul_comm (4 : ℝ), h1, smul_add, sum_add_distrib, hcross, add_zero]

/-- **Algebraic Lichnerowicz identity**: for any algebraic curvature tensor `R` satisfying skew-
symmetry, pair symmetry, and the first Bianchi identity,
`-(1/8) ∑ R_{ijpq} c_i c_j c_p c_q = (1/4) (∑ R_{ijij}) • 1`. -/
theorem lichnerowicz_quartic_eq_scalar {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hskew1 : ∀ i j p q, R i j p q = -R j i p q)
    (hpair : ∀ i j p q, R i j p q = R p q i j)
    (hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0) :
    -(1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q) =
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R i j i j) •
        (1 : Module.End ℝ (ExteriorSpace n)) := by
  have hdiag1 : ∀ i p q, R i i p q = 0 := fun i p q ↦ by
    have h := hskew1 i i p q; linarith
  have hsymm : ∀ i j q, R i j i q = R i q i j := fun i j q ↦ hpair i j i q
  have htriple : ∀ q : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, R i j p q • (cliffL i * cliffL j * cliffL p)) =
        (2 : ℝ) • ∑ j : Fin n, (∑ i : Fin n, R i j i q) • cliffL j := by
    intro q
    have hcyclic : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
        if i ≠ j ∧ j ≠ p ∧ p ≠ i then
          R i j p q • (cliffL i * cliffL j * cliffL p) else 0) = 0 := by
      have hperm : ∀ F : Fin n → Fin n → Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then
              F i j p • (cliffL i * cliffL j * cliffL p) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then
              F j p i • (cliffL i * cliffL j * cliffL p) else 0 := by
        intro F
        conv_lhs => arg 2; ext i; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ ?_
        by_cases h : i ≠ j ∧ j ≠ p ∧ p ≠ i
        · have h' : j ≠ p ∧ p ≠ i ∧ i ≠ j := ⟨h.2.1, h.2.2, h.1⟩
          rw [ite_eq_left h', ite_eq_left h]
          congr 1
          rw [mul_assoc, cliffL_mul_of_ne h.2.2, mul_neg, ← mul_assoc,
            cliffL_mul_of_ne h.1.symm, neg_mul, neg_neg]
        · have h' : ¬(j ≠ p ∧ p ≠ i ∧ i ≠ j) := fun ⟨a, b, c⟩ ↦ h ⟨c, a, b⟩
          rw [ite_eq_right h', ite_eq_right h]
      have hperm1 := hperm (fun i j p ↦ R i j p q)
      have hperm2 := hperm1.trans (hperm (fun i j p ↦ R j p i q))
      have h3 : (3 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          if i ≠ j ∧ j ≠ p ∧ p ≠ i then
            R i j p q • (cliffL i * cliffL j * cliffL p) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then
              (R i j p q + R j p i q + R p i j q) • (cliffL i * cliffL j * cliffL p) else 0 := by
        have hthree : ∀ x : Module.End ℝ (ExteriorSpace n), (3 : ℝ) • x = x + x + x := by
          intro x; module
        rw [hthree]
        conv_lhs => arg 1; arg 2; rw [hperm1]
        conv_lhs => arg 2; rw [hperm2]
        simp_rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp [add_smul]
      have hz : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          if i ≠ j ∧ j ≠ p ∧ p ≠ i then
            (R i j p q + R j p i q + R p i j q) • (cliffL i * cliffL j * cliffL p) else 0) = 0 :=
        sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun p _ ↦ by
          split_ifs <;> simp [hbianchi i j p q]
      rw [hz] at h3
      exact smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0) (by simpa using h3)
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
        R i j p q • (cliffL i * cliffL j * cliffL p)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          if i ≠ j ∧ j ≠ p ∧ p ≠ i then
            R i j p q • (cliffL i * cliffL j * cliffL p) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, R i j i q • (cliffL i * cliffL j * cliffL i)) +
        (∑ i : Fin n, ∑ j : Fin n, R i j j q • (cliffL i * cliffL j * cliffL j)) := by
      have hterm : ∀ i j : Fin n,
          (∑ p : Fin n, R i j p q • (cliffL i * cliffL j * cliffL p)) =
          (∑ p : Fin n, if i ≠ j ∧ j ≠ p ∧ p ≠ i then
              R i j p q • (cliffL i * cliffL j * cliffL p) else 0) +
          R i j i q • (cliffL i * cliffL j * cliffL i) +
          R i j j q • (cliffL i * cliffL j * cliffL j) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [hdiag1]
        · rw [← sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n ↦ p ≠ i ∧ p ≠ j)]
          have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p ≠ i ∧ p ≠ j),
              R i j p q • (cliffL i * cliffL j * cliffL p)) =
              ∑ p : Fin n, if i ≠ j ∧ j ≠ p ∧ p ≠ i then
                R i j p q • (cliffL i * cliffL j * cliffL p) else 0 := by
            rw [sum_filter]
            refine sum_congr rfl fun p _ ↦ ?_
            by_cases hp : p ≠ i ∧ p ≠ j
            · have : i ≠ j ∧ j ≠ p ∧ p ≠ i := ⟨hij, hp.2.symm, hp.1⟩
              simp [hp, this]
            · have : ¬(i ≠ j ∧ j ≠ p ∧ p ≠ i) := fun ⟨_, a, b⟩ ↦ hp ⟨b, a.symm⟩
              simp [hp, this]
          have h2 : Finset.univ.filter (fun p : Fin n ↦ ¬(p ≠ i ∧ p ≠ j)) = {i, j} := by
            ext p; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; tauto
          rw [h1, h2, sum_pair hij, add_assoc]
      simp_rw [hterm, sum_add_distrib]
    rw [hsplit, hcyclic, zero_add]
    have hterm1 : (∑ i : Fin n, ∑ j : Fin n, R i j i q • (cliffL i * cliffL j * cliffL i)) =
        ∑ j : Fin n, (∑ i : Fin n, R i j i q) • cliffL j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_smul]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hdiag1]
      · rw [mul_assoc, cliffL_mul_of_ne (Ne.symm hij), mul_neg, ← mul_assoc, cliffL_mul_self,
          neg_mul, one_mul, neg_neg]
    have hterm2 : (∑ i : Fin n, ∑ j : Fin n, R i j j q • (cliffL i * cliffL j * cliffL j)) =
        ∑ j : Fin n, (∑ i : Fin n, R i j i q) • cliffL j := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_smul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, cliffL_mul_self, mul_neg, mul_one, hskew1 j i i q, neg_smul, smul_neg, neg_neg]
    rw [hterm1, hterm2, two_smul]
  have hfull : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q)) =
      -(2 : ℝ) • ((∑ i : Fin n, ∑ j : Fin n, R i j i j) •
        (1 : Module.End ℝ (ExteriorSpace n))) := by
    have hreord : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q)) =
        ∑ q : Fin n, (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          R i j p q • (cliffL i * cliffL j * cliffL p)) * cliffL q := by
      simp_rw [sum_mul, smul_mul_assoc]
      calc ∑ i, ∑ j, ∑ p, ∑ q, R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q)
          = ∑ i, ∑ j, ∑ q, ∑ p, R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q) :=
              sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ i, ∑ q, ∑ j, ∑ p, R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q) :=
              sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ q, ∑ i, ∑ j, ∑ p, R i j p q • (cliffL i * cliffL j * cliffL p * cliffL q) :=
              sum_comm
    rw [hreord]
    simp_rw [htriple, smul_mul_assoc, sum_mul, smul_mul_assoc, ← smul_sum]
    have hsym_sum :
        (∑ q : Fin n, ∑ j : Fin n, (∑ i : Fin n, R i j i q) • (cliffL j * cliffL q)) =
        -((∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ (ExteriorSpace n))) := by
      have h2 : (2 : ℝ) • (∑ q : Fin n, ∑ j : Fin n,
            (∑ i : Fin n, R i j i q) • (cliffL j * cliffL q)) =
          ∑ q : Fin n, ∑ j : Fin n,
            (∑ i : Fin n, R i j i q) • (cliffL j * cliffL q + cliffL q * cliffL j) := by
        rw [two_smul]
        conv_lhs =>
          arg 2; rw [sum_comm]
          arg 2; ext q; arg 2; ext j
          rw [show (∑ i : Fin n, R i q i j) = ∑ i : Fin n, R i j i q from
            sum_congr rfl fun i _ ↦ (hsymm i j q).symm]
        simp_rw [← sum_add_distrib, ← smul_add]
      have hrhs : (∑ q : Fin n, ∑ j : Fin n,
            (∑ i : Fin n, R i j i q) • (cliffL j * cliffL q + cliffL q * cliffL j)) =
          (-2 : ℝ) • ((∑ i : Fin n, ∑ j : Fin n, R i j i j) •
            (1 : Module.End ℝ (ExteriorSpace n))) := by
        simp_rw [cliffL_anticomm]
        have hcollapse : ∀ q : Fin n,
            (∑ j : Fin n, (∑ i : Fin n, R i j i q) •
              ((if j = q then (-2 : ℝ) else 0) • (1 : Module.End ℝ (ExteriorSpace n)))) =
            (-2 : ℝ) • ((∑ i : Fin n, R i q i q) • (1 : Module.End ℝ (ExteriorSpace n))) := by
          intro q
          rw [sum_eq_single q]
          · simp [smul_smul, mul_comm]
          · intro j _ hj; simp [hj]
          · intro h; exact False.elim (h (mem_univ _))
        simp_rw [hcollapse, ← smul_sum, ← sum_smul]
        congr 2
        exact sum_comm
      rw [hrhs] at h2
      apply smul_right_injective (M := Module.End ℝ (ExteriorSpace n)) (r := (2 : ℝ)) two_ne_zero
      dsimp only
      rw [h2, smul_neg, neg_smul]
    rw [hsym_sum, smul_neg, neg_smul]
  rw [hfull, smul_smul, smul_smul]
  congr 1
  ring

end TauCeti
