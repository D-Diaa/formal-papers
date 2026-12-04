module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Truncated Polynomial Model for Kähler Künneth

Constructs the bivariate truncated polynomial model `ℝ[X, Y] / (X^(a+1), Y^(b+1))` directly on
`Fin (a + 1) × Fin (b + 1) → ℝ`, with Lefschetz operator `L = X + Y`, adjoint `Λ`, weighted inner
product, `sl₂` commutator `[Λ, L] = (a + b - 2k) · id`, Hard Lefschetz (`bivarL_pow_bijective`),
and signed Hodge–Riemann positivity (`bivarHR`).
-/

@[expose] public section

namespace GradedAlgebra

section BivarModel

/-- Ambient vector space for the bivariate truncated polynomial model
`ℝ[X, Y] / (X^(a+1), Y^(b+1))`. -/
abbrev BivarSpace (a b : ℕ) := Fin (a + 1) × Fin (b + 1) → ℝ

/-- Degree-`k` homogeneous subspace of `BivarSpace a b`. -/
def bivarPiece (a b k : ℕ) : Submodule ℝ (BivarSpace a b) where
  carrier := { u | ∀ p : Fin (a + 1) × Fin (b + 1), p.1.1 + p.2.1 ≠ k → u p = 0 }
  add_mem' hu hv p hp := by simp [hu p hp, hv p hp]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hu p hp := by simp [hu p hp]

/-- Lefschetz multiplication `L = X + Y` on `BivarSpace a b`. -/
def bivarL (a b : ℕ) : BivarSpace a b →ₗ[ℝ] BivarSpace a b where
  toFun u p :=
    (if h : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0) +
    (if h : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0)
  map_add' u v := by
    ext p; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext p; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Adjoint lowering operator `Λ` on `BivarSpace a b`. -/
def bivarLambda (a b : ℕ) : BivarSpace a b →ₗ[ℝ] BivarSpace a b where
  toFun u p :=
    (if h : p.1.1 < a then ((p.1.1 + 1 : ℝ) * ((a - p.1.1 : ℕ) : ℝ)) *
      u (⟨p.1.1 + 1, by omega⟩, p.2) else 0) +
    (if h : p.2.1 < b then ((p.2.1 + 1 : ℝ) * ((b - p.2.1 : ℕ) : ℝ)) *
      u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0)
  map_add' u v := by
    ext p; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext p; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Top-degree Poincaré pairing on `BivarSpace a b`. -/
def bivarPair (a b : ℕ) (u v : BivarSpace a b) : ℝ :=
  ∑ p : Fin (a + 1) × Fin (b + 1),
    u p * v (⟨a - p.1.1, by omega⟩, ⟨b - p.2.1, by omega⟩)

/-- Definitional equation for `bivarPair`. -/
lemma bivarPair_def (a b : ℕ) (u v : BivarSpace a b) :
    bivarPair a b u v =
      ∑ p : Fin (a + 1) × Fin (b + 1),
        u p * v (⟨a - p.1.1, by omega⟩, ⟨b - p.2.1, by omega⟩) := rfl

private def bivarWeight (a r : ℕ) : ℝ :=
  (r.factorial : ℝ) * (a.descFactorial r : ℝ)

private lemma bivarWeight_succ (a r : ℕ) :
    bivarWeight a (r + 1) = ((r + 1 : ℝ) * ((a - r : ℕ) : ℝ)) * bivarWeight a r := by
  simp only [bivarWeight, Nat.factorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  ring

private lemma bivarWeight_pos {a r : ℕ} (hr : r ≤ a) : 0 < bivarWeight a r := by
  induction r with
  | zero => simp [bivarWeight]
  | succ r ih =>
    rw [bivarWeight_succ]
    have h1 : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((a - r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hr))
    exact mul_pos (mul_pos h1 h2) (ih (Nat.le_of_succ_le hr))

private def bivarInner (a b : ℕ) (u v : BivarSpace a b) : ℝ :=
  ∑ p : Fin (a + 1) × Fin (b + 1),
    bivarWeight a p.1.1 * bivarWeight b p.2.1 * u p * v p

private lemma bivarInner_self_pos {a b : ℕ} {u : BivarSpace a b} (hu : u ≠ 0) :
    0 < bivarInner a b u u := by
  have hex : ∃ p : Fin (a + 1) × Fin (b + 1), u p ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨p₀, hp₀⟩ := hex
  refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · have hw : 0 < bivarWeight a p.1.1 * bivarWeight b p.2.1 :=
      mul_pos (bivarWeight_pos (Nat.lt_succ_iff.mp p.1.2))
        (bivarWeight_pos (Nat.lt_succ_iff.mp p.2.2))
    have hsq : 0 ≤ u p * u p := mul_self_nonneg (u p)
    nlinarith
  · have hw : 0 < bivarWeight a p₀.1.1 * bivarWeight b p₀.2.1 :=
      mul_pos (bivarWeight_pos (Nat.lt_succ_iff.mp p₀.1.2))
        (bivarWeight_pos (Nat.lt_succ_iff.mp p₀.2.2))
    have hsq : 0 < u p₀ * u p₀ := mul_self_pos.mpr hp₀
    nlinarith

private lemma bivarInner_L_eq_Lambda (a b : ℕ) (u v : BivarSpace a b) :
    bivarInner a b (bivarL a b u) v = bivarInner a b u (bivarLambda a b v) := by
  simp only [bivarInner, bivarL, bivarLambda, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ (n : ℕ) (f g : Fin (n + 1) → ℝ),
      ∑ i : Fin (n + 1), bivarWeight n i.1 *
          (if h : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) * g i =
      ∑ i : Fin (n + 1), bivarWeight n i.1 * f i *
          (if h : i.1 < n then ((i.1 + 1 : ℝ) * ((n - i.1 : ℕ) : ℝ)) *
            g ⟨i.1 + 1, by omega⟩ else 0) := fun n f g ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_mul, zero_add,
      Fin.val_last, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_castSucc,
      j.isLt, bivarWeight_succ]
    have hfin1 : (⟨j.1, by omega⟩ : Fin (n + 1)) = j.castSucc := Fin.ext rfl
    have hfin2 : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext rfl
    rw [hfin1, hfin2]
    ring
  have hsplitL :
      ∑ p : Fin (a + 1) × Fin (b + 1), bivarWeight a p.1.1 * bivarWeight b p.2.1 *
        ((if h : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0) +
         (if h : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0)) * v p =
      (∑ s : Fin (b + 1), bivarWeight b s.1 * ∑ r : Fin (a + 1), bivarWeight a r.1 *
          (if h : 0 < r.1 then u (⟨r.1 - 1, by omega⟩, s) else 0) * v (r, s)) +
      (∑ r : Fin (a + 1), bivarWeight a r.1 * ∑ s : Fin (b + 1), bivarWeight b s.1 *
          (if h : 0 < s.1 then u (r, ⟨s.1 - 1, by omega⟩) else 0) * v (r, s)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hsplitR :
      ∑ p : Fin (a + 1) × Fin (b + 1), bivarWeight a p.1.1 * bivarWeight b p.2.1 * u p *
        ((if h : p.1.1 < a then ((p.1.1 + 1 : ℝ) * ((a - p.1.1 : ℕ) : ℝ)) *
            v (⟨p.1.1 + 1, by omega⟩, p.2) else 0) +
         (if h : p.2.1 < b then ((p.2.1 + 1 : ℝ) * ((b - p.2.1 : ℕ) : ℝ)) *
            v (p.1, ⟨p.2.1 + 1, by omega⟩) else 0)) =
      (∑ s : Fin (b + 1), bivarWeight b s.1 * ∑ r : Fin (a + 1), bivarWeight a r.1 * u (r, s) *
          (if h : r.1 < a then ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) *
            v (⟨r.1 + 1, by omega⟩, s) else 0)) +
      (∑ r : Fin (a + 1), bivarWeight a r.1 * ∑ s : Fin (b + 1), bivarWeight b s.1 * u (r, s) *
          (if h : s.1 < b then ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) *
            v (r, ⟨s.1 + 1, by omega⟩) else 0)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplitL, hsplitR]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ congrArg _ (h1 a (fun r ↦ u (r, s)) (fun r ↦ v (r, s)))
  · refine Finset.sum_congr rfl fun r _ ↦ congrArg _ (h1 b (fun s ↦ u (r, s)) (fun s ↦ v (r, s)))

lemma bivarL_mem_piece {a b k : ℕ} {u : BivarSpace a b} (hu : u ∈ bivarPiece a b k) :
    bivarL a b u ∈ bivarPiece a b (k + 1) := by
  intro p hp
  simp only [bivarL, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (if h : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0) = 0 := by
    split_ifs with h
    · exact hu _ (by dsimp; omega)
    · rfl
  have h2 : (if h : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0) = 0 := by
    split_ifs with h
    · exact hu _ (by dsimp; omega)
    · rfl
  rw [h1, h2, add_zero]

lemma bivarL_pow_mem_piece {a b k : ℕ} (m : ℕ) {u : BivarSpace a b} (hu : u ∈ bivarPiece a b k) :
    (bivarL a b ^ m) u ∈ bivarPiece a b (k + m) := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc]
    exact bivarL_mem_piece ih

private lemma bivarLambda_mem_piece {a b k : ℕ} {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b (k + 1)) : bivarLambda a b u ∈ bivarPiece a b k := by
  intro p hp
  simp only [bivarLambda, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (if h : p.1.1 < a then ((p.1.1 + 1 : ℝ) * ((a - p.1.1 : ℕ) : ℝ)) *
      u (⟨p.1.1 + 1, by omega⟩, p.2) else 0) = 0 := by
    split_ifs with h
    · rw [hu _ (by dsimp; omega), mul_zero]
    · rfl
  have h2 : (if h : p.2.1 < b then ((p.2.1 + 1 : ℝ) * ((b - p.2.1 : ℕ) : ℝ)) *
      u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0) = 0 := by
    split_ifs with h
    · rw [hu _ (by dsimp; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private lemma bivarLambda_eq_zero_of_piece_zero {a b : ℕ} {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b 0) : bivarLambda a b u = 0 := by
  ext q
  simp only [bivarLambda, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have h1 : (if h : q.1.1 < a then ((q.1.1 + 1 : ℝ) * ((a - q.1.1 : ℕ) : ℝ)) *
      u (⟨q.1.1 + 1, by omega⟩, q.2) else 0) = 0 := by
    split_ifs with h
    · rw [hu _ (by dsimp; omega), mul_zero]
    · rfl
  have h2 : (if h : q.2.1 < b then ((q.2.1 + 1 : ℝ) * ((b - q.2.1 : ℕ) : ℝ)) *
      u (q.1, ⟨q.2.1 + 1, by omega⟩) else 0) = 0 := by
    split_ifs with h
    · rw [hu _ (by dsimp; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private lemma bivarLambda_bivarL_sub_comm {a b k : ℕ} {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b k) :
    bivarLambda a b (bivarL a b u) - bivarL a b (bivarLambda a b u) =
      (((a + b : ℕ) : ℝ) - 2 * (k : ℝ)) • u := by
  ext p
  rcases p with ⟨r, s⟩
  by_cases hdeg : r.1 + s.1 = k
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bivarLambda, bivarL, LinearMap.coe_mk,
      AddHom.coe_mk]
    have h1 : (if h : r.1 < a then ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) *
        ((if h' : 0 < r.1 + 1 then u (⟨r.1 + 1 - 1, by omega⟩, s) else 0) +
         (if h' : 0 < s.1 then u (⟨r.1 + 1, by omega⟩, ⟨s.1 - 1, by omega⟩) else 0)) else 0) -
        (if h : 0 < s.1 then
          (if h' : r.1 < a then ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) *
            u (⟨r.1 + 1, by omega⟩, ⟨s.1 - 1, by omega⟩) else 0) else 0) =
        ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) * u (r, s) := by
      have hra : r.1 ≤ a := Nat.lt_succ_iff.mp r.2
      by_cases hlt : r.1 < a
      · by_cases hs : 0 < s.1
        · simp [hlt, hs]; ring
        · simp [hlt, hs]
      · have heq : r.1 = a := by omega
        simp [heq]
    have h2 : (if h : s.1 < b then ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) *
        ((if h' : 0 < r.1 then u (⟨r.1 - 1, by omega⟩, ⟨s.1 + 1, by omega⟩) else 0) +
         (if h' : 0 < s.1 + 1 then u (r, ⟨s.1 + 1 - 1, by omega⟩) else 0)) else 0) -
        (if h : 0 < r.1 then
          (if h' : s.1 < b then ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) *
            u (⟨r.1 - 1, by omega⟩, ⟨s.1 + 1, by omega⟩) else 0) else 0) =
        ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) * u (r, s) := by
      have hsb : s.1 ≤ b := Nat.lt_succ_iff.mp s.2
      by_cases hlt : s.1 < b
      · by_cases hr : 0 < r.1
        · simp [hlt, hr]; ring
        · simp [hlt, hr]
      · have heq : s.1 = b := by omega
        simp [heq]
    have h3 : (if h : 0 < r.1 then
        (if h' : r.1 - 1 < a then (((r.1 - 1 : ℕ) + 1 : ℝ) * ((a - (r.1 - 1) : ℕ) : ℝ)) *
          u (⟨r.1 - 1 + 1, by omega⟩, s) else 0) else 0) =
        ((r.1 : ℝ) * (((a - r.1 : ℕ) : ℝ) + 1)) * u (r, s) := by
      have hra : r.1 ≤ a := Nat.lt_succ_iff.mp r.2
      by_cases hr : 0 < r.1
      · have hlt : r.1 - 1 < a := by omega
        have hfin : (⟨r.1 - 1 + 1, by omega⟩ : Fin (a + 1)) = r := Fin.ext (by dsimp; omega)
        have hc1 : (((r.1 - 1 : ℕ) : ℝ) + 1) = (r.1 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hr
        have hc2 : ((a - (r.1 - 1) : ℕ) : ℝ) = ((a - r.1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show a - (r.1 - 1) = a - r.1 + 1 by omega)
        simp only [hr, ↓reduceDIte, hlt, hfin, hc1, hc2]
      · have heq : r.1 = 0 := by omega
        simp [heq]
    have h4 : (if h : 0 < s.1 then
        (if h' : s.1 - 1 < b then (((s.1 - 1 : ℕ) + 1 : ℝ) * ((b - (s.1 - 1) : ℕ) : ℝ)) *
          u (r, ⟨s.1 - 1 + 1, by omega⟩) else 0) else 0) =
        ((s.1 : ℝ) * (((b - s.1 : ℕ) : ℝ) + 1)) * u (r, s) := by
      have hsb : s.1 ≤ b := Nat.lt_succ_iff.mp s.2
      by_cases hs : 0 < s.1
      · have hlt : s.1 - 1 < b := by omega
        have hfin : (⟨s.1 - 1 + 1, by omega⟩ : Fin (b + 1)) = s := Fin.ext (by dsimp; omega)
        have hc1 : (((s.1 - 1 : ℕ) : ℝ) + 1) = (s.1 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hs
        have hc2 : ((b - (s.1 - 1) : ℕ) : ℝ) = ((b - s.1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show b - (s.1 - 1) = b - s.1 + 1 by omega)
        simp only [hs, ↓reduceDIte, hlt, hfin, hc1, hc2]
      · have heq : s.1 = 0 := by omega
        simp [heq]
    have hsplit_r : (if h : 0 < r.1 then
        (if h' : r.1 - 1 < a then (((r.1 - 1 : ℕ) + 1 : ℝ) * ((a - (r.1 - 1) : ℕ) : ℝ)) *
          u (⟨r.1 - 1 + 1, by omega⟩, s) else 0) +
        (if h' : s.1 < b then ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) *
          u (⟨r.1 - 1, by omega⟩, ⟨s.1 + 1, by omega⟩) else 0) else 0) =
        (if h : 0 < r.1 then
          (if h' : r.1 - 1 < a then (((r.1 - 1 : ℕ) + 1 : ℝ) * ((a - (r.1 - 1) : ℕ) : ℝ)) *
            u (⟨r.1 - 1 + 1, by omega⟩, s) else 0) else 0) +
        (if h : 0 < r.1 then
          (if h' : s.1 < b then ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) *
            u (⟨r.1 - 1, by omega⟩, ⟨s.1 + 1, by omega⟩) else 0) else 0) := by
      split_ifs <;> ring
    have hsplit_s : (if h : 0 < s.1 then
        (if h' : r.1 < a then ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) *
          u (⟨r.1 + 1, by omega⟩, ⟨s.1 - 1, by omega⟩) else 0) +
        (if h' : s.1 - 1 < b then (((s.1 - 1 : ℕ) + 1 : ℝ) * ((b - (s.1 - 1) : ℕ) : ℝ)) *
          u (r, ⟨s.1 - 1 + 1, by omega⟩) else 0) else 0) =
        (if h : 0 < s.1 then
          (if h' : r.1 < a then ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) *
            u (⟨r.1 + 1, by omega⟩, ⟨s.1 - 1, by omega⟩) else 0) else 0) +
        (if h : 0 < s.1 then
          (if h' : s.1 - 1 < b then (((s.1 - 1 : ℕ) + 1 : ℝ) * ((b - (s.1 - 1) : ℕ) : ℝ)) *
            u (r, ⟨s.1 - 1 + 1, by omega⟩) else 0) else 0) := by
      split_ifs <;> ring
    rw [hsplit_r, hsplit_s]
    have hsub_a : ((a - r.1 : ℕ) : ℝ) = (a : ℝ) - (r.1 : ℝ) :=
      Nat.cast_sub (Nat.lt_succ_iff.mp r.2)
    have hsub_b : ((b - s.1 : ℕ) : ℝ) = (b : ℝ) - (s.1 : ℝ) :=
      Nat.cast_sub (Nat.lt_succ_iff.mp s.2)
    have hdeg_r : (k : ℝ) = (r.1 : ℝ) + (s.1 : ℝ) := by exact_mod_cast hdeg.symm
    have hcomb : ((r.1 + 1 : ℝ) * ((a - r.1 : ℕ) : ℝ)) * u (r, s) +
        ((s.1 + 1 : ℝ) * ((b - s.1 : ℕ) : ℝ)) * u (r, s) -
        ((r.1 : ℝ) * (((a - r.1 : ℕ) : ℝ) + 1)) * u (r, s) -
        ((s.1 : ℝ) * (((b - s.1 : ℕ) : ℝ) + 1)) * u (r, s) =
        (((a + b : ℕ) : ℝ) - 2 * (k : ℝ)) * u (r, s) := by
      rw [hsub_a, hsub_b, hdeg_r, Nat.cast_add]; ring
    linarith
  · have hu0 : u (r, s) = 0 := hu (r, s) hdeg
    have hLL : bivarLambda a b (bivarL a b u) (r, s) = 0 :=
      bivarLambda_mem_piece (bivarL_mem_piece hu) (r, s) hdeg
    have hLa : bivarL a b (bivarLambda a b u) (r, s) = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [bivarLambda_eq_zero_of_piece_zero hu, map_zero]; rfl
      · have hu' : u ∈ bivarPiece a b ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
        have hmem := bivarL_mem_piece (bivarLambda_mem_piece hu')
        rw [Nat.sub_add_cancel hk] at hmem
        exact hmem (r, s) hdeg
    simp [hu0, hLL, hLa]

private lemma bivarLambda_bivarL_pow_of_ker {a b k : ℕ} {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b k) (hker : bivarLambda a b u = 0) :
    ∀ m : ℕ, bivarLambda a b ((bivarL a b ^ (m + 1)) u) =
      ((m + 1 : ℝ) * (((a + b : ℕ) : ℝ) - 2 * (k : ℝ) - (m : ℝ))) •
        (bivarL a b ^ m) u := by
  intro m
  induction m with
  | zero =>
    have hcomm := bivarLambda_bivarL_sub_comm hu
    rw [hker, map_zero, sub_zero] at hcomm
    simpa using hcomm
  | succ m ih =>
    have hmem : (bivarL a b ^ (m + 1)) u ∈ bivarPiece a b (k + (m + 1)) :=
      bivarL_pow_mem_piece (m + 1) hu
    have hcomm := bivarLambda_bivarL_sub_comm hmem
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : bivarLambda a b (bivarL a b ((bivarL a b ^ (m + 1)) u)) =
        bivarL a b (bivarLambda a b ((bivarL a b ^ (m + 1)) u)) +
          (((a + b : ℕ) : ℝ) - 2 * ((k + (m + 1) : ℕ) : ℝ)) • (bivarL a b ^ (m + 1)) u :=
      eq_add_of_sub_eq' hcomm
    have hLpow : bivarL a b ((bivarL a b ^ m) u) = (bivarL a b ^ (m + 1)) u := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hstep, ih, map_smul, hLpow, ← add_smul]
    congr 1
    push_cast
    ring

private lemma bivarInner_bivarL_pow_step {a b k : ℕ} {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b k) (hker : bivarLambda a b u = 0) (m : ℕ) :
    bivarInner a b ((bivarL a b ^ (m + 1)) u) ((bivarL a b ^ (m + 1)) u) =
      ((m + 1 : ℝ) * (((a + b : ℕ) : ℝ) - 2 * (k : ℝ) - (m : ℝ))) *
        bivarInner a b ((bivarL a b ^ m) u) ((bivarL a b ^ m) u) := by
  have hLpow : (bivarL a b ^ (m + 1)) u = bivarL a b ((bivarL a b ^ m) u) := by
    rw [pow_succ', mul_apply_eq_comp]
  conv_lhs => rw [hLpow]
  rw [bivarInner_L_eq_Lambda, ← hLpow, bivarLambda_bivarL_pow_of_ker hu hker m]
  simp only [bivarInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

private lemma bivarL_pow_succ_eq_zero_of_ker {a b k : ℕ} (hk : 2 * k ≤ a + b)
    {u : BivarSpace a b} (hu : u ∈ bivarPiece a b k) (hker : bivarLambda a b u = 0) :
    (bivarL a b ^ (a + b - 2 * k + 1)) u = 0 := by
  have hinner := bivarInner_bivarL_pow_step hu hker (a + b - 2 * k)
  have hzero_coeff : (((a + b : ℕ) : ℝ) - 2 * (k : ℝ) - ((a + b - 2 * k : ℕ) : ℝ)) = 0 := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [hzero_coeff, mul_zero, zero_mul] at hinner
  by_contra hne
  exact (bivarInner_self_pos hne).ne' hinner

private lemma bivarL_pow_eq_zero_imp_zero_of_ker {a b k : ℕ} (hk : 2 * k ≤ a + b)
    {u : BivarSpace a b} (hu : u ∈ bivarPiece a b k) (hker : bivarLambda a b u = 0)
    (h0 : (bivarL a b ^ (a + b - 2 * k)) u = 0) : u = 0 := by
  have hstep : ∀ m ≤ a + b - 2 * k, (bivarL a b ^ m) u = 0 → u = 0 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm0
      have hinner := bivarInner_bivarL_pow_step hu hker m
      rw [hm0] at hinner
      have hL0 : bivarInner a b 0 0 = 0 := by simp [bivarInner]
      rw [hL0] at hinner
      have hpos : 0 < ((m + 1 : ℝ) * (((a + b : ℕ) : ℝ) - 2 * (k : ℝ) - (m : ℝ))) := by
        have h1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have h2 : (0 : ℝ) < (((a + b : ℕ) : ℝ) - 2 * (k : ℝ) - (m : ℝ)) := by
          have hlt : 2 * k + m < a + b := by omega
          have hcast : ((2 * k + m : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
          push_cast at hcast ⊢
          linarith
        exact mul_pos h1 h2
      have hprev : (bivarL a b ^ m) u = 0 := by
        by_contra hne
        have hpos_in := bivarInner_self_pos hne
        have : 0 < ((m + 1 : ℝ) * (((a + b : ℕ) : ℝ) - 2 * (k : ℝ) - (m : ℝ))) *
            bivarInner a b ((bivarL a b ^ m) u) ((bivarL a b ^ m) u) := mul_pos hpos hpos_in
        linarith
      exact ih (Nat.le_of_succ_le hm) hprev
  exact hstep (a + b - 2 * k) le_rfl h0

private lemma bivarPiece_decomp_L_ker {a b k : ℕ} {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b (k + 1)) :
    ∃ v ∈ bivarPiece a b k, ∃ p ∈ bivarPiece a b (k + 1),
      bivarLambda a b p = 0 ∧ u = bivarL a b v + p := by
  let Lmap : bivarPiece a b k →ₗ[ℝ] bivarPiece a b (k + 1) :=
    { toFun := fun v ↦ ⟨bivarL a b v.1, bivarL_mem_piece v.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (bivarL a b) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (bivarL a b) c x.1) }
  let Ksub : Submodule ℝ (bivarPiece a b (k + 1)) :=
    { carrier := { p | bivarLambda a b p.1 = 0 }
      add_mem' := fun hx hy ↦ by
        change bivarLambda a b (_ + _) = 0; rw [map_add, hx, hy, add_zero]
      zero_mem' := map_zero (bivarLambda a b)
      smul_mem' := fun c _ hx ↦ by
        change bivarLambda a b (c • _) = 0; rw [map_smul, hx, smul_zero] }
  have hdisj : Disjoint (LinearMap.range Lmap) Ksub := by
    rw [Submodule.disjoint_def]
    rintro x ⟨v, rfl⟩ hxK
    have h0 : bivarInner a b (bivarL a b v.1) (bivarL a b v.1) = 0 := by
      rw [bivarInner_L_eq_Lambda]
      change bivarInner a b v.1 (bivarLambda a b (Lmap v).1) = 0
      rw [hxK]
      simp [bivarInner]
    by_contra hne
    have hne' : bivarL a b v.1 ≠ 0 := fun h ↦ hne (Subtype.ext h)
    exact (bivarInner_self_pos hne').ne' h0
  let LamMap : bivarPiece a b (k + 1) →ₗ[ℝ] bivarPiece a b k :=
    { toFun := fun p ↦ ⟨bivarLambda a b p.1, bivarLambda_mem_piece p.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (bivarLambda a b) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (bivarLambda a b) c x.1) }
  have hker_eq : Ksub = LinearMap.ker LamMap := by
    ext x; simp [Ksub, LamMap, Subtype.ext_iff]
  have hle1 : Module.finrank ℝ (LinearMap.range Lmap) ≤
      Module.finrank ℝ (LinearMap.range LamMap) := by
    have hinj : Function.Injective (LamMap.domRestrict (LinearMap.range Lmap)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      have hxK : x ∈ Ksub := by rw [hker_eq]; exact h0
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj x hx hxK)
    have hmap : LinearMap.range (LamMap.domRestrict (LinearMap.range Lmap)) ≤
        LinearMap.range LamMap := by
      rintro y ⟨⟨x, _⟩, rfl⟩; exact ⟨x, rfl⟩
    calc Module.finrank ℝ (LinearMap.range Lmap)
        = Module.finrank ℝ (LinearMap.range (LamMap.domRestrict (LinearMap.range Lmap))) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank ℝ (LinearMap.range LamMap) := Submodule.finrank_mono hmap
  have hle2 : Module.finrank ℝ (LinearMap.range LamMap) ≤
      Module.finrank ℝ (LinearMap.range Lmap) := by
    have hinj : Function.Injective (Lmap.domRestrict (LinearMap.range LamMap)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨y, ⟨p, rfl⟩⟩ h0
      have h0' : bivarL a b (bivarLambda a b p.1) = 0 := congrArg Subtype.val h0
      have hinner : bivarInner a b (bivarLambda a b p.1) (bivarLambda a b p.1) = 0 := by
        have hsym : ∀ f g, bivarInner a b f g = bivarInner a b g f := fun f g ↦
          Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hsym, ← bivarInner_L_eq_Lambda, hsym, h0']
        simp [bivarInner]
      apply Subtype.ext; apply Subtype.ext
      by_contra hne
      exact (bivarInner_self_pos hne).ne' hinner
    have hmap : LinearMap.range (Lmap.domRestrict (LinearMap.range LamMap)) ≤
        LinearMap.range Lmap := by
      rintro y ⟨⟨x, _⟩, rfl⟩; exact ⟨x, rfl⟩
    calc Module.finrank ℝ (LinearMap.range LamMap)
        = Module.finrank ℝ (LinearMap.range (Lmap.domRestrict (LinearMap.range LamMap))) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank ℝ (LinearMap.range Lmap) := Submodule.finrank_mono hmap
  have hdim_eq : Module.finrank ℝ (LinearMap.range Lmap) =
      Module.finrank ℝ (LinearMap.range LamMap) := le_antisymm hle1 hle2
  have hsup : LinearMap.range Lmap ⊔ Ksub = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Lmap) Ksub
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    have hrn := LinearMap.finrank_range_add_finrank_ker LamMap
    rw [hadd, hdim_eq, hker_eq, hrn]
  have hmem : (⟨u, hu⟩ : bivarPiece a b (k + 1)) ∈ LinearMap.range Lmap ⊔ Ksub := by
    rw [hsup]; trivial
  obtain ⟨_, ⟨v, rfl⟩, p, hp, hsum⟩ := Submodule.mem_sup.mp hmem
  exact ⟨v.1, v.2, p.1, p.2, hp, (congrArg Subtype.val hsum).symm⟩

private lemma bivarL_pow_inj_and_prim_ker {a b k : ℕ} (hk : 2 * k ≤ a + b) :
    (∀ u ∈ bivarPiece a b k, (bivarL a b ^ (a + b - 2 * k)) u = 0 → u = 0) ∧
    (∀ u ∈ bivarPiece a b k, (bivarL a b ^ (a + b - 2 * k + 1)) u = 0 → bivarLambda a b u = 0) := by
  induction k with
  | zero =>
    refine ⟨fun u hu h0 ↦ ?_, fun u hu _ ↦ bivarLambda_eq_zero_of_piece_zero hu⟩
    exact bivarL_pow_eq_zero_imp_zero_of_ker hk hu (bivarLambda_eq_zero_of_piece_zero hu) h0
  | succ k ih =>
    obtain ⟨ih_inj, _⟩ := ih (by omega)
    constructor
    · intro u hu h0
      obtain ⟨v, hv, p, hp, hker, rfl⟩ := bivarPiece_decomp_L_ker hu
      have hL1 : (bivarL a b ^ (a + b - 2 * (k + 1) + 1)) (bivarL a b v + p) = 0 := by
        rw [pow_succ', mul_apply_eq_comp, h0, map_zero]
      rw [map_add, bivarL_pow_succ_eq_zero_of_ker hk hp hker, add_zero] at hL1
      have hpow : (bivarL a b ^ (a + b - 2 * k)) v = 0 := by
        have heq : a + b - 2 * k = (a + b - 2 * (k + 1) + 1) + 1 := by omega
        rw [heq, pow_succ, mul_apply_eq_comp]
        exact hL1
      have hv0 : v = 0 := ih_inj v hv hpow
      rw [hv0, map_zero, zero_add] at h0 ⊢
      exact bivarL_pow_eq_zero_imp_zero_of_ker hk hp hker h0
    · intro u hu h0
      obtain ⟨v, hv, p, hp, hker, rfl⟩ := bivarPiece_decomp_L_ker hu
      rw [map_add, bivarL_pow_succ_eq_zero_of_ker hk hp hker, add_zero] at h0
      have hpow : (bivarL a b ^ (a + b - 2 * k)) v = 0 := by
        have heq : a + b - 2 * k = (a + b - 2 * (k + 1) + 1) + 1 := by omega
        rw [heq, pow_succ, mul_apply_eq_comp]
        exact h0
      have hv0 : v = 0 := ih_inj v hv hpow
      rw [hv0, map_zero, zero_add]
      exact hker

/-- Hard Lefschetz on the bivariate model: `L^{a + b - 2k} : piece k → piece (a + b - k)` is
bijective for `2k ≤ a + b`. -/
lemma bivarL_pow_bijective {a b k : ℕ} (hk : 2 * k ≤ a + b) :
    Function.Bijective (fun x : bivarPiece a b k ↦
      (⟨(bivarL a b ^ (a + b - 2 * k)) x.1, by
        have hm := bivarL_pow_mem_piece (a + b - 2 * k) x.2
        rwa [show k + (a + b - 2 * k) = a + b - k by omega] at hm⟩ :
        bivarPiece a b (a + b - k))) := by
  let f : bivarPiece a b k →ₗ[ℝ] bivarPiece a b (a + b - k) :=
    { toFun := fun x ↦ ⟨(bivarL a b ^ (a + b - 2 * k)) x.1, by
        have hm := bivarL_pow_mem_piece (a + b - 2 * k) x.2
        rwa [show k + (a + b - 2 * k) = a + b - k by omega] at hm⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext ((bivarL_pow_inj_and_prim_ker hk).1 x.1 x.2 (congrArg Subtype.val hx))
  let rev : bivarPiece a b k ≃ₗ[ℝ] bivarPiece a b (a + b - k) :=
    { toFun := fun x ↦ ⟨fun p ↦ x.1 (⟨a - p.1.1, by omega⟩, ⟨b - p.2.1, by omega⟩), fun p hp ↦
        x.2 _ (by dsimp; omega)⟩
      invFun := fun y ↦ ⟨fun p ↦ y.1 (⟨a - p.1.1, by omega⟩, ⟨b - p.2.1, by omega⟩), fun p hp ↦
        y.2 _ (by dsimp; omega)⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext ⟨r, s⟩
        have hr : (⟨a - (a - r.1), by omega⟩ : Fin (a + 1)) = r := Fin.ext (by dsimp; omega)
        have hs : (⟨b - (b - s.1), by omega⟩ : Fin (b + 1)) = s := Fin.ext (by dsimp; omega)
        dsimp only; rw [hr, hs]
      right_inv := fun y ↦ by
        apply Subtype.ext; ext ⟨r, s⟩
        have hr : (⟨a - (a - r.1), by omega⟩ : Fin (a + 1)) = r := Fin.ext (by dsimp; omega)
        have hs : (⟨b - (b - s.1), by omega⟩ : Fin (b + 1)) = s := Fin.ext (by dsimp; omega)
        dsimp only; rw [hr, hs]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rev.finrank_eq).mp hinj⟩

private lemma bivarL_pow_apply (a b m : ℕ) (u : BivarSpace a b)
    (r : Fin (a + 1)) (s : Fin (b + 1)) :
    (bivarL a b ^ m) u (r, s) =
      ∑ j ∈ Finset.range (m + 1),
        if h : j ≤ r.1 ∧ m - j ≤ s.1 then
          (m.choose j : ℝ) * u (⟨r.1 - j, by omega⟩, ⟨s.1 - (m - j), by omega⟩)
        else 0 := by
  induction m generalizing r s with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.zero_le, Nat.sub_zero, and_self, ↓reduceDIte, Nat.choose_zero_right, Nat.cast_one,
      one_mul]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (if h : 0 < r.1 then (bivarL a b ^ m) u (⟨r.1 - 1, by omega⟩, s) else 0) +
      (if h : 0 < s.1 then (bivarL a b ^ m) u (r, ⟨s.1 - 1, by omega⟩) else 0) = _
    have h1 : (if h : 0 < r.1 then (bivarL a b ^ m) u (⟨r.1 - 1, by omega⟩, s) else 0) =
        ∑ j ∈ Finset.range (m + 1),
          if h : j + 1 ≤ r.1 ∧ m - j ≤ s.1 then
            (m.choose j : ℝ) * u (⟨r.1 - (j + 1), by omega⟩, ⟨s.1 - (m - j), by omega⟩)
          else 0 := by
      by_cases hr : 0 < r.1
      · simp only [hr, ↓reduceDIte, ih]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j + 1 ≤ r.1 ∧ m - j ≤ s.1
        · have hj' : j ≤ r.1 - 1 ∧ m - j ≤ s.1 := by omega
          simp only [hj', hj, and_self, ↓reduceDIte]
          have hfin : (⟨r.1 - 1 - j, by omega⟩ : Fin (a + 1)) = ⟨r.1 - (j + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
        · have hj' : ¬ (j ≤ r.1 - 1 ∧ m - j ≤ s.1) := by omega
          simp only [hj', hj, ↓reduceDIte]
      · simp only [hr, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (j + 1 ≤ r.1 ∧ m - j ≤ s.1) := by omega
        simp only [hnot, ↓reduceDIte]
    have h2 : (if h : 0 < s.1 then (bivarL a b ^ m) u (r, ⟨s.1 - 1, by omega⟩) else 0) =
        ∑ j ∈ Finset.range (m + 1),
          if h : j ≤ r.1 ∧ m + 1 - j ≤ s.1 then
            (m.choose j : ℝ) * u (⟨r.1 - j, by omega⟩, ⟨s.1 - (m + 1 - j), by omega⟩)
          else 0 := by
      by_cases hs : 0 < s.1
      · simp only [hs, ↓reduceDIte, ih]
        refine Finset.sum_congr rfl fun j hjmem ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
        by_cases hj : j ≤ r.1 ∧ m + 1 - j ≤ s.1
        · have hj' : j ≤ r.1 ∧ m - j ≤ s.1 - 1 := by omega
          simp only [hj', hj, and_self, ↓reduceDIte]
          have hfin : (⟨s.1 - 1 - (m - j), by omega⟩ : Fin (b + 1)) =
              ⟨s.1 - (m + 1 - j), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
        · have hj' : ¬ (j ≤ r.1 ∧ m - j ≤ s.1 - 1) := by omega
          simp only [hj', hj, ↓reduceDIte]
      · simp only [hs, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun j hjmem ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
        have hnot : ¬ (j ≤ r.1 ∧ m + 1 - j ≤ s.1) := by omega
        simp only [hnot, ↓reduceDIte]
    rw [h1, h2]
    have hrhs : ∑ j ∈ Finset.range (m + 2),
        (if h : j ≤ r.1 ∧ m + 1 - j ≤ s.1 then
          ((m + 1).choose j : ℝ) * u (⟨r.1 - j, by omega⟩, ⟨s.1 - (m + 1 - j), by omega⟩)
        else 0) =
        (if h : 0 ≤ r.1 ∧ m + 1 ≤ s.1 then u (r, ⟨s.1 - (m + 1), by omega⟩) else 0) +
        (∑ j ∈ Finset.range m,
          if h : j + 1 ≤ r.1 ∧ m - j ≤ s.1 then
            ((m.choose j : ℝ) + (m.choose (j + 1) : ℝ)) *
              u (⟨r.1 - (j + 1), by omega⟩, ⟨s.1 - (m - j), by omega⟩)
          else 0) +
        (if h : m + 1 ≤ r.1 ∧ 0 ≤ s.1 then u (⟨r.1 - (m + 1), by omega⟩, s) else 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
        Nat.choose_self]
      rw [add_comm _ (if h : 0 ≤ r.1 ∧ m + 1 ≤ s.1 then _ else 0)]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : m + 1 - (j + 1) = m - j := by omega
      simp only [hsub, Nat.choose_succ_succ, Nat.cast_add]
    rw [hrhs, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_zero_right]
    have hmid : (∑ x ∈ Finset.range m,
          if h : x + 1 ≤ r.1 ∧ m - x ≤ s.1 then
            (m.choose x : ℝ) * u (⟨r.1 - (x + 1), by omega⟩, ⟨s.1 - (m - x), by omega⟩)
          else 0) +
        (∑ x ∈ Finset.range m,
          if h : x + 1 ≤ r.1 ∧ m + 1 - (x + 1) ≤ s.1 then
            (m.choose (x + 1) : ℝ) *
              u (⟨r.1 - (x + 1), by omega⟩, ⟨s.1 - (m + 1 - (x + 1)), by omega⟩)
          else 0) =
        ∑ j ∈ Finset.range m,
          if h : j + 1 ≤ r.1 ∧ m - j ≤ s.1 then
            ((m.choose j : ℝ) + (m.choose (j + 1) : ℝ)) *
              u (⟨r.1 - (j + 1), by omega⟩, ⟨s.1 - (m - j), by omega⟩)
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : m + 1 - (j + 1) = m - j := by omega
      simp only [hsub]
      split_ifs <;> ring
    linarith

private lemma alt_choose_sum_eq_neg_one_pow (n k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ r * ((n + r).choose r : ℝ) * (n.choose (k - r) : ℝ) = (-1 : ℝ) ^ k := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single k]
    · simp
    · intro r hr hne
      have hlt : r < k := by have := Finset.mem_range.mp hr; omega
      have hpos : 0 < k - r := by omega
      rw [Nat.choose_eq_zero_of_lt hpos]; simp
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [← ih]
      let c : ℕ → ℕ → ℝ := fun m r ↦ (-1 : ℝ) ^ r * ((m + r).choose r : ℝ)
      have hc_step : ∀ r : ℕ, c (n + 1) (r + 1) + c (n + 1) r = c n (r + 1) := fun r ↦ by
        simp only [c, pow_succ]
        have hch : (n + 1 + (r + 1)).choose (r + 1) =
            (n + (r + 1)).choose r + (n + (r + 1)).choose (r + 1) := by
          have : n + 1 + (r + 1) = (n + (r + 1)) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have hch' : (n + (r + 1)).choose r = (n + 1 + r).choose r := by
          congr 1; omega
        rw [hch, hch', Nat.cast_add]
        ring
      have hL : ∑ r ∈ Finset.range (k + 1), c (n + 1) r * ((n + 1).choose (k - r) : ℝ) =
          (∑ r ∈ Finset.range (k + 1), c (n + 1) r * (n.choose (k - r) : ℝ)) +
          (∑ r ∈ Finset.range k, c (n + 1) r * (n.choose (k - 1 - r) : ℝ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have hsplit : ∑ r ∈ Finset.range k, c (n + 1) r * ((n + 1).choose (k - r) : ℝ) =
            (∑ r ∈ Finset.range k, c (n + 1) r * (n.choose (k - r) : ℝ)) +
            (∑ r ∈ Finset.range k, c (n + 1) r * (n.choose (k - 1 - r) : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hlt : r < k := Finset.mem_range.mp hr
          have hkr : k - r = (k - 1 - r) + 1 := by omega
          rw [hkr, Nat.choose_succ_succ, Nat.cast_add]; ring
        linarith
      have hR : ∑ r ∈ Finset.range (k + 1), c n r * (n.choose (k - r) : ℝ) =
          c (n + 1) 0 * (n.choose k : ℝ) +
          ∑ r ∈ Finset.range k, (c (n + 1) (r + 1) + c (n + 1) r) *
            (n.choose (k - 1 - r) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, add_comm (∑ _ ∈ Finset.range k, _)]
        congr 1
        · simp [c]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hc_step r, show k - (r + 1) = k - 1 - r by omega]
      rw [hL, hR]
      rw [Finset.sum_range_succ' (fun r ↦ c (n + 1) r * (n.choose (k - r) : ℝ))]
      simp only [Nat.sub_zero]
      have hcomb : ∑ r ∈ Finset.range k, (c (n + 1) (r + 1) + c (n + 1) r) *
            (n.choose (k - 1 - r) : ℝ) =
          (∑ r ∈ Finset.range k, c (n + 1) (r + 1) * (n.choose (k - (r + 1)) : ℝ)) +
          (∑ r ∈ Finset.range k, c (n + 1) r * (n.choose (k - 1 - r) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show k - (r + 1) = k - 1 - r by omega]; ring
      linarith

/-- Signed Hodge–Riemann positivity on the bivariate model: for `2k ≤ a + b` and any nonzero
primitive `u ∈ bivarPiece a b k` (i.e. `L^{a + b - 2k + 1} u = 0`),
`(-1)^k * bivarPair a b u (L^{a + b - 2k} u) > 0`. -/
lemma bivarHR {a b k : ℕ} (hk : 2 * k ≤ a + b) {u : BivarSpace a b}
    (hu : u ∈ bivarPiece a b k) (hprim : (bivarL a b ^ (a + b - 2 * k + 1)) u = 0)
    (hne : u ≠ 0) :
    0 < (-1 : ℝ) ^ k * bivarPair a b u ((bivarL a b ^ (a + b - 2 * k)) u) := by
  have hker : bivarLambda a b u = 0 := (bivarL_pow_inj_and_prim_ker hk).2 u hu hprim
  have hrec : ∀ (r : ℕ) (hr : r < a) (hkr : r < k) (hkb : k - 1 - r < b),
      ((r + 1 : ℝ) * ((a - r : ℕ) : ℝ)) * u (⟨r + 1, by omega⟩, ⟨k - 1 - r, by omega⟩) +
      (((k - r : ℕ) : ℝ) * ((b - (k - 1 - r) : ℕ) : ℝ)) *
        u (⟨r, by omega⟩, ⟨k - r, by omega⟩) = 0 := fun r hr hkr hkb ↦ by
    have h0 := congrFun hker (⟨r, by omega⟩, ⟨k - 1 - r, by omega⟩)
    simp only [bivarLambda, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hr, ↓reduceDIte, hkb]
      at h0
    have hfin : (⟨k - 1 - r + 1, by omega⟩ : Fin (b + 1)) = ⟨k - r, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hc : (((k - 1 - r : ℕ) : ℝ) + 1) = ((k - r : ℕ) : ℝ) := by
      exact_mod_cast (show k - 1 - r + 1 = k - r by omega)
    rwa [hfin, hc] at h0
  have hka : k ≤ a := by
    by_contra hlt
    push Not at hlt
    have hkb : k ≤ b := by omega
    have hzero : ∀ d ≤ a, u (⟨a - d, by omega⟩, ⟨k - (a - d), by omega⟩) = 0 := fun d hd ↦ by
      induction d with
      | zero =>
        have h0 := congrFun hker (⟨a, by omega⟩, ⟨k - 1 - a, by omega⟩)
        simp only [bivarLambda, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, lt_self_iff_false,
          ↓reduceDIte, zero_add] at h0
        have hltb : k - 1 - a < b := by omega
        simp only [hltb, ↓reduceDIte] at h0
        have hfin : (⟨k - 1 - a + 1, by omega⟩ : Fin (b + 1)) = ⟨k - (a - 0), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin] at h0
        have hpos : (0 : ℝ) < (((k - 1 - a : ℕ) : ℝ) + 1) * ((b - (k - 1 - a) : ℕ) : ℝ) :=
          mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
        rcases mul_eq_zero.mp h0 with hc | hu0
        · linarith
        · exact hu0
      | succ d ih =>
        have hr := hrec (a - (d + 1)) (by omega) (by omega) (by omega)
        have hnext : u (⟨a - (d + 1) + 1, by omega⟩, ⟨k - 1 - (a - (d + 1)), by omega⟩) = 0 := by
          convert ih (by omega) using 2
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        rw [hnext, mul_zero, zero_add] at hr
        have hpos : (0 : ℝ) < ((k - (a - (d + 1)) : ℕ) : ℝ) *
            ((b - (k - 1 - (a - (d + 1))) : ℕ) : ℝ) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
        rcases mul_eq_zero.mp hr with hc | hu0
        · linarith
        · exact hu0
    apply hne; ext ⟨r, s⟩
    by_cases hdeg : r.1 + s.1 = k
    · have h1 := hzero (a - r.1) (by omega)
      convert h1 using 2
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · exact hu (r, s) hdeg
  have hkb : k ≤ b := by
    by_contra hlt
    push Not at hlt
    have hzero : ∀ d ≤ b, u (⟨k - (b - d), by omega⟩, ⟨b - d, by omega⟩) = 0 := fun d hd ↦ by
      induction d with
      | zero =>
        have h0 := congrFun hker (⟨k - 1 - b, by omega⟩, ⟨b, by omega⟩)
        simp only [bivarLambda, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, lt_self_iff_false,
          ↓reduceDIte, add_zero] at h0
        have hlta : k - 1 - b < a := by omega
        simp only [hlta, ↓reduceDIte] at h0
        have hfin : (⟨k - 1 - b + 1, by omega⟩ : Fin (a + 1)) = ⟨k - (b - 0), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin] at h0
        have hpos : (0 : ℝ) < (((k - 1 - b : ℕ) : ℝ) + 1) * ((a - (k - 1 - b) : ℕ) : ℝ) :=
          mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
        rcases mul_eq_zero.mp h0 with hc | hu0
        · linarith
        · exact hu0
      | succ d ih =>
        have hr := hrec (k - (b - d)) (by omega) (by omega) (by omega)
        have hnext : u (⟨k - (b - d), by omega⟩, ⟨k - (k - (b - d)), by omega⟩) = 0 := by
          convert ih (by omega) using 2
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
        rw [hnext, mul_zero, add_zero] at hr
        have hpos : (0 : ℝ) < (((k - (b - d) : ℕ) : ℝ) + 1) * ((a - (k - (b - d)) : ℕ) : ℝ) :=
          mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
        rcases mul_eq_zero.mp hr with hc | hu0
        · linarith
        · convert hu0 using 2
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    apply hne; ext ⟨r, s⟩
    by_cases hdeg : r.1 + s.1 = k
    · have h1 := hzero (b - s.1) (by omega)
      convert h1 using 2
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · exact hu (r, s) hdeg
  let u₀ : BivarSpace a b := fun p ↦
    if h : p.1.1 + p.2.1 = k then
      (-1 : ℝ) ^ p.1.1 * ((b - k + p.1.1).choose p.1.1 : ℝ) *
        ((a - p.1.1).choose (k - p.1.1) : ℝ)
    else 0
  let c : ℝ := u (⟨0, by omega⟩, ⟨k, by omega⟩) / (a.choose k : ℝ)
  have hu_eq : u = c • u₀ := by
    have hcoeff : ∀ (r : ℕ) (hr : r ≤ k),
        u (⟨r, by omega⟩, ⟨k - r, by omega⟩) =
          c * ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ)) := by
      intro r hr
      induction r with
      | zero =>
        have hpos : (a.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hka).ne'
        simp only [Nat.sub_zero, pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, one_mul, c]
        field_simp [hpos]
      | succ r ih =>
        have hstep := hrec r (by omega) (by omega) (by omega)
        have hfin : (⟨k - 1 - r, by omega⟩ : Fin (b + 1)) = ⟨k - (r + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, ih (Nat.le_of_succ_le hr)] at hstep
        have hch1 : ((r + 1 : ℕ) : ℝ) * ((b - k + (r + 1)).choose (r + 1) : ℝ) =
            ((b - (k - 1 - r) : ℕ) : ℝ) * ((b - k + r).choose r : ℝ) := by
          have h1 := Nat.add_one_mul_choose_eq (b - k + r) r
          have heq1 : b - k + r + 1 = b - k + (r + 1) := by omega
          have heq2 : b - k + r + 1 = b - (k - 1 - r) := by omega
          have hnat : (r + 1) * (b - k + (r + 1)).choose (r + 1) =
              (b - (k - 1 - r)) * (b - k + r).choose r := by
            rw [← heq1, ← heq2, mul_comm (r + 1), ← h1]
          exact_mod_cast hnat
        have hch2 : ((a - r : ℕ) : ℝ) * ((a - (r + 1)).choose (k - (r + 1)) : ℝ) =
            ((k - r : ℕ) : ℝ) * ((a - r).choose (k - r) : ℝ) := by
          have h1 := Nat.add_one_mul_choose_eq (a - (r + 1)) (k - (r + 1))
          have heq1 : a - (r + 1) + 1 = a - r := by omega
          have heq2 : k - (r + 1) + 1 = k - r := by omega
          have hnat : (a - r) * (a - (r + 1)).choose (k - (r + 1)) =
              (k - r) * (a - r).choose (k - r) := by
            rw [← heq1, ← heq2, h1, mul_comm]
          exact_mod_cast hnat
        have hpos : (0 : ℝ) < ((r + 1 : ℝ) * ((a - r : ℕ) : ℝ)) :=
          mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
        have hcast : ((r + 1 : ℕ) : ℝ) = (r + 1 : ℝ) := by push_cast; rfl
        rw [hcast] at hch1
        have hmul : ((r + 1 : ℝ) * ((a - r : ℕ) : ℝ)) *
            (u (⟨r + 1, by omega⟩, ⟨k - (r + 1), by omega⟩) -
              c * ((-1 : ℝ) ^ (r + 1) * ((b - k + (r + 1)).choose (r + 1) : ℝ) *
                ((a - (r + 1)).choose (k - (r + 1)) : ℝ))) = 0 := by
          have h1 : ((r + 1 : ℝ) * ((a - r : ℕ) : ℝ)) *
              (c * ((-1 : ℝ) ^ (r + 1) * ((b - k + (r + 1)).choose (r + 1) : ℝ) *
                ((a - (r + 1)).choose (k - (r + 1)) : ℝ))) =
              -((((k - r : ℕ) : ℝ) * ((b - (k - 1 - r) : ℕ) : ℝ)) *
                (c * ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) *
                  ((a - r).choose (k - r) : ℝ)))) := by
            calc ((r + 1 : ℝ) * ((a - r : ℕ) : ℝ)) *
                  (c * ((-1 : ℝ) ^ (r + 1) * ((b - k + (r + 1)).choose (r + 1) : ℝ) *
                    ((a - (r + 1)).choose (k - (r + 1)) : ℝ)))
                = c * (-1 : ℝ) ^ (r + 1) *
                  (((r + 1 : ℝ) * ((b - k + (r + 1)).choose (r + 1) : ℝ)) *
                   (((a - r : ℕ) : ℝ) * ((a - (r + 1)).choose (k - (r + 1)) : ℝ))) := by ring
              _ = c * (-1 : ℝ) ^ (r + 1) *
                  ((((b - (k - 1 - r) : ℕ) : ℝ) * ((b - k + r).choose r : ℝ)) *
                   (((k - r : ℕ) : ℝ) * ((a - r).choose (k - r) : ℝ))) := by rw [hch1, hch2]
              _ = -((((k - r : ℕ) : ℝ) * ((b - (k - 1 - r) : ℕ) : ℝ)) *
                  (c * ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) *
                    ((a - r).choose (k - r) : ℝ)))) := by rw [pow_succ]; ring
          linarith
        rcases mul_eq_zero.mp hmul with hp0 | hdiff
        · linarith
        · linarith
    ext ⟨r, s⟩
    simp only [Pi.smul_apply, smul_eq_mul, u₀]
    by_cases hdeg : r.1 + s.1 = k
    · simp only [hdeg, ↓reduceDIte]
      have h1 := hcoeff r.1 (by omega)
      have hfin : (⟨k - r.1, by omega⟩ : Fin (b + 1)) = s := Fin.ext (by dsimp; omega)
      rwa [hfin] at h1
    · simp only [hdeg, ↓reduceDIte, mul_zero]
      exact hu (r, s) hdeg
  have hc_ne : c ≠ 0 := fun hc0 ↦ hne (by rw [hu_eq, hc0, zero_smul])
  have hL_ker : bivarL a b ((bivarL a b ^ (a + b - 2 * k)) u₀) = 0 := by
    have h1 : c • (bivarL a b ^ (a + b - 2 * k + 1)) u₀ = 0 := by
      rw [← map_smul, ← hu_eq]; exact hprim
    have h2 : (bivarL a b ^ (a + b - 2 * k + 1)) u₀ = 0 :=
      (smul_eq_zero.mp h1).resolve_left hc_ne
    rwa [pow_succ', mul_apply_eq_comp] at h2
  let v₀ : BivarSpace a b := (bivarL a b ^ (a + b - 2 * k)) u₀
  have hv₀_alt : ∀ (r : ℕ) (hr : r ≤ k),
      v₀ (⟨a - r, by omega⟩, ⟨b - k + r, by omega⟩) =
        (-1 : ℝ) ^ r * v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have h0 := congrFun hL_ker (⟨a - r, by omega⟩, ⟨b - k + r + 1, by omega⟩)
      simp only [bivarL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      have hrpos : 0 < a - r := by omega
      have hspos : 0 < b - k + r + 1 := by omega
      simp only [hrpos, hspos, ↓reduceDIte] at h0
      have hfin1 : (⟨a - r - 1, by omega⟩ : Fin (a + 1)) = ⟨a - (r + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hfin2 : (⟨b - k + r + 1 - 1, by omega⟩ : Fin (b + 1)) = ⟨b - k + r, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      have hfin3 : (⟨b - k + r + 1, by omega⟩ : Fin (b + 1)) = ⟨b - k + (r + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change v₀ (⟨a - r - 1, by omega⟩, ⟨b - k + r + 1, by omega⟩) +
        v₀ (⟨a - r, by omega⟩, ⟨b - k + r + 1 - 1, by omega⟩) = 0 at h0
      rw [hfin1, hfin2, hfin3, ih (Nat.le_of_succ_le hr)] at h0
      rw [pow_succ]
      linarith
  have hv₀_corner : v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩) =
      (-1 : ℝ) ^ k * ((a + b - 2 * k).choose (a - k) : ℝ) := by
    dsimp only [v₀]
    rw [bivarL_pow_apply]
    have hsum : ∑ j ∈ Finset.range (a + b - 2 * k + 1),
        (if h : j ≤ a ∧ a + b - 2 * k - j ≤ b - k then
          ((a + b - 2 * k).choose j : ℝ) *
            u₀ (⟨a - j, by omega⟩, ⟨b - k - (a + b - 2 * k - j), by omega⟩)
        else 0) =
        ∑ r ∈ Finset.range (k + 1),
          ((a + b - 2 * k).choose (a - r) : ℝ) *
            ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ)) := by
      symm
      refine Finset.sum_bij_ne_zero (fun r _ _ ↦ a - r) ?_ ?_ ?_ ?_
      · intro r hr hne
        rw [Finset.mem_range] at hr ⊢
        by_contra hge
        have hlt : a + b - 2 * k < a - r := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul] at hne
        exact hne rfl
      · intro r₁ hr₁ _ r₂ hr₂ _ heq
        rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hcond : j ≤ a ∧ a + b - 2 * k - j ≤ b - k := by
          by_contra hc; exact hne (by simp only [hc, ↓reduceDIte])
        refine ⟨a - j, Finset.mem_range.mpr (by omega), ?_, by omega⟩
        simp only [hcond, and_self, ↓reduceDIte, u₀] at hne
        have hdeg : a - j + (b - k - (a + b - 2 * k - j)) = k := by omega
        simp only [hdeg, ↓reduceDIte] at hne
        have heq : a - (a - j) = j := by omega
        rw [heq] at hne ⊢
        exact hne
      · intro r hr hne
        rw [Finset.mem_range] at hr
        have hle_m : a - r ≤ a + b - 2 * k := by
          by_contra hge
          have hlt : a + b - 2 * k < a - r := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul] at hne
          exact hne rfl
        have hcond : a - r ≤ a ∧ a + b - 2 * k - (a - r) ≤ b - k := by omega
        simp only [hcond, and_self, ↓reduceDIte, u₀]
        have hdeg : a - (a - r) + (b - k - (a + b - 2 * k - (a - r))) = k := by omega
        simp only [hdeg, ↓reduceDIte]
        have heq : a - (a - r) = r := by omega
        simp only [heq]
    rw [hsum]
    have hfact : ∀ r ∈ Finset.range (k + 1),
        ((a + b - 2 * k).choose (a - r) : ℝ) *
          ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ)) =
        ((a + b - 2 * k).choose (a - k) : ℝ) *
          ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((b - k).choose (k - r) : ℝ)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hle_m : a - r ≤ a + b - 2 * k
      · have hch : (a + b - 2 * k).choose (a - r) * (a - r).choose (k - r) =
            (a + b - 2 * k).choose (a - k) * (b - k).choose (k - r) := by
          have h1 : (a - r).choose (k - r) = (a - r).choose (a - k) := by
            rw [← Nat.choose_symm (show k - r ≤ a - r by omega)]
            congr 1; omega
          rw [h1, Nat.choose_mul (show a - k ≤ a - r by omega)]
          congr 1; congr 1 <;> omega
        have hchR : ((a + b - 2 * k).choose (a - r) : ℝ) * ((a - r).choose (k - r) : ℝ) =
            ((a + b - 2 * k).choose (a - k) : ℝ) * ((b - k).choose (k - r) : ℝ) := by
          exact_mod_cast hch
        calc ((a + b - 2 * k).choose (a - r) : ℝ) *
              ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ))
            = ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ)) *
              (((a + b - 2 * k).choose (a - r) : ℝ) * ((a - r).choose (k - r) : ℝ)) := by ring
          _ = ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ)) *
              (((a + b - 2 * k).choose (a - k) : ℝ) * ((b - k).choose (k - r) : ℝ)) := by rw [hchR]
          _ = ((a + b - 2 * k).choose (a - k) : ℝ) *
              ((-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((b - k).choose (k - r) : ℝ)) := by ring
      · have h1 : a + b - 2 * k < a - r := by omega
        have h2 : b - k < k - r := by omega
        rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
        simp
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, alt_choose_sum_eq_neg_one_pow, mul_comm]
  have hpair_u₀ : bivarPair a b u₀ v₀ =
      v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩) *
        ∑ r ∈ Finset.range (k + 1),
          ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ) := by
    rw [bivarPair, Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun r hr _ ↦ (⟨r, by have := Finset.mem_range.mp hr; omega⟩,
        ⟨k - r, by have := Finset.mem_range.mp hr; omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro r₁ _ _ r₂ _ _ heq
      exact congrArg (fun p : Fin (a + 1) × Fin (b + 1) ↦ p.1.1) heq
    · intro ⟨r, s⟩ _ hne
      by_cases hdeg : r.1 + s.1 = k
      · refine ⟨r.1, Finset.mem_range.mpr (by omega), ?_,
          Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
        intro h0
        apply hne
        have hrk : r.1 ≤ k := by omega
        have hfins : (⟨b - s.1, by omega⟩ : Fin (b + 1)) = ⟨b - k + r.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [u₀, hdeg, ↓reduceDIte, hfins, hv₀_alt r.1 hrk]
        have hmul0 : v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩) *
            (((b - k + r.1).choose r.1 : ℝ) * ((a - r.1).choose (k - r.1) : ℝ)) = 0 := h0
        calc (-1 : ℝ) ^ r.1 * ((b - k + r.1).choose r.1 : ℝ) *
              ((a - r.1).choose (k - r.1) : ℝ) *
              ((-1 : ℝ) ^ r.1 * v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩))
            = (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ r.1 *
              (v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩) *
                (((b - k + r.1).choose r.1 : ℝ) * ((a - r.1).choose (k - r.1) : ℝ))) := by ring
          _ = 0 := by rw [hmul0, mul_zero]
      · exfalso; apply hne
        simp only [u₀, hdeg, ↓reduceDIte, zero_mul]
    · intro r hr _
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hdeg : r + (k - r) = k := by omega
      have hfins : (⟨b - (k - r), by omega⟩ : Fin (b + 1)) = ⟨b - k + r, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [u₀, hdeg, ↓reduceDIte, hfins, hv₀_alt r hrk]
      have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← mul_pow]; norm_num
      calc v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩) *
            (((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ))
          = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
            (((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ) *
              v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩)) := by rw [hsq]; ring
        _ = (-1 : ℝ) ^ r * ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ) *
            ((-1 : ℝ) ^ r * v₀ (⟨a, by omega⟩, ⟨b - k, by omega⟩)) := by ring
  have hpair_u : bivarPair a b u ((bivarL a b ^ (a + b - 2 * k)) u) =
      c * c * bivarPair a b u₀ v₀ := by
    rw [hu_eq, map_smul]
    simp only [bivarPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, v₀]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hpair_u, hpair_u₀, hv₀_corner]
  have hsq_sign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have heq : (-1 : ℝ) ^ k * (c * c * ((-1 : ℝ) ^ k * ((a + b - 2 * k).choose (a - k) : ℝ) *
      ∑ r ∈ Finset.range (k + 1), ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ))) =
      (c * c) * ((a + b - 2 * k).choose (a - k) : ℝ) *
      ∑ r ∈ Finset.range (k + 1), ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ) := by
    calc _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (c * c * ((a + b - 2 * k).choose (a - k) : ℝ) *
          ∑ r ∈ Finset.range (k + 1),
            ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ)) := by ring
      _ = _ := by rw [hsq_sign, one_mul]
  rw [heq]
  have hc_pos : 0 < c * c := mul_self_pos.mpr hc_ne
  have hch_pos : (0 : ℝ) < ((a + b - 2 * k).choose (a - k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum_pos : 0 < ∑ r ∈ Finset.range (k + 1),
      ((b - k + r).choose r : ℝ) * ((a - r).choose (k - r) : ℝ) := by
    refine Finset.sum_pos' (fun r _ ↦ by positivity)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    exact Nat.cast_pos.mpr (Nat.choose_pos hka)
  exact mul_pos (mul_pos hc_pos hch_pos) hsum_pos

@[simp]
lemma mem_bivarPiece {a b k : ℕ} {u : BivarSpace a b} :
    u ∈ bivarPiece a b k ↔ ∀ p : Fin (a + 1) × Fin (b + 1), p.1.1 + p.2.1 ≠ k → u p = 0 :=
  Iff.rfl

@[simp]
lemma bivarL_apply (a b : ℕ) (u : BivarSpace a b) (p : Fin (a + 1) × Fin (b + 1)) :
    bivarL a b u p =
      (if h : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0) +
      (if h : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0) :=
  rfl

@[simp]
lemma bivarLambda_apply (a b : ℕ) (u : BivarSpace a b) (p : Fin (a + 1) × Fin (b + 1)) :
    bivarLambda a b u p =
      (if h : p.1.1 < a then ((p.1.1 + 1 : ℝ) * ((a - p.1.1 : ℕ) : ℝ)) *
        u (⟨p.1.1 + 1, by omega⟩, p.2) else 0) +
      (if h : p.2.1 < b then ((p.2.1 + 1 : ℝ) * ((b - p.2.1 : ℕ) : ℝ)) *
        u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0) :=
  rfl

@[simp]
lemma bivarPair_zero_left (a b : ℕ) (v : BivarSpace a b) : bivarPair a b 0 v = 0 := by
  simp [bivarPair]

@[simp]
lemma bivarPair_zero_right (a b : ℕ) (u : BivarSpace a b) : bivarPair a b u 0 = 0 := by
  simp [bivarPair]

end BivarModel

end GradedAlgebra

