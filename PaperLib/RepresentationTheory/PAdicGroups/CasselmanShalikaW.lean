module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import Mathlib.Tactic

/-!
# Explicit Unramified Spherical Whittaker Schur Formula on General Linear Groups
Self-contained formalization of the Shintani (1976) and Casselman–Shalika (1980) Schur formula for
the unramified spherical Whittaker function on general linear groups over local fields:
1. Dominant coweights, Weyl group action, contragredient duality, and Vandermonde alternants.
2. General-rank Weyl-alternant Schur functions `s_λ(α)` and the general-rank Pieri rule.
3. Concrete rank-2 and rank-3 polynomial Schur functions and confluent Weyl dimension formulas.
4. Borel half-modulus `δ_B^{1/2}` and Casselman–Shalika Weyl-sum cancelation (`S_n`, `S_2`, `S_3`).
5. Conductor-zero character-orthogonality vanishing, `sphericalWhittaker`, and Hecke eigenvalues.
6. Non-dominant, conductor-shift, and Steinberg sharpness theorems, plus closed arithmetic profiles.
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.CasselmanShalikaW
/-! ### Private combinatorics and recurrence helpers -/
private theorem prod_Ioi_eq_filter {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) : (∏ i
    : Fin n, ∏ j ∈ Finset.Ioi i, f i j) = ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 <
    p.2), f p.1 p.2 := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => by
    rw [show Finset.Ioi i = Finset.univ.filter (· > i) from Finset.ext fun _ => by simp,
      Finset.prod_filter]
private theorem sum_Ioi_eq_filter {n : ℕ} {A : Type*} [AddCommMonoid A] (f : Fin n → Fin n → A) : (∑
    i : Fin n, ∑ j ∈ Finset.Ioi i, f i j) = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 <
    p.2), f p.1 p.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show Finset.Ioi i = Finset.univ.filter (· > i) from Finset.ext fun _ => by simp,
      Finset.sum_filter]
private theorem perm_unordered_pair_prod {n : ℕ} {M : Type*} [CommMonoid M] (w : Equiv.Perm (Fin n))
    (g : Fin n → Fin n → M) : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, if w i < w j then g (w i) (w j) else
    g (w j) (w i)) = ∏ r : Fin n, ∏ s ∈ Finset.Ioi r, g r s := by
  rw [prod_Ioi_eq_filter, prod_Ioi_eq_filter]
  refine Finset.prod_bij
    (fun p _ => if w p.1 < w p.2 then (w p.1, w p.2) else (w p.2, w p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun heq => hp.ne (w.injective heq.symm))
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    split_ifs at heq with h₁ h₂ h₂
    · exact Prod.ext (w.injective (congrArg Prod.fst heq)) (w.injective (congrArg Prod.snd heq))
    · exact False.elim (lt_asymm hp₁ (w.injective (congrArg Prod.fst heq) ▸ w.injective (congrArg
        Prod.snd heq) ▸ hp₂))
    · exact False.elim (lt_asymm hp₁ (w.injective (congrArg Prod.snd heq) ▸ w.injective (congrArg
        Prod.fst heq) ▸ hp₂))
    · exact Prod.ext (w.injective (congrArg Prod.snd heq)) (w.injective (congrArg Prod.fst heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases h : w.symm q.1 < w.symm q.2
    · exact ⟨(w.symm q.1, w.symm q.2), by simp [h], by simp [hq]⟩
    · have hlt : w.symm q.2 < w.symm q.1 :=
        lt_of_le_of_ne (not_lt.mp h) (fun heq => hq.ne (w.symm.injective heq.symm))
      exact ⟨(w.symm q.2, w.symm q.1), by simp [hlt], by simp [not_lt.mpr hq.le]⟩
  · intro _ _
    split_ifs
    · rfl
    · rfl
private theorem sign_cast_ne_zero {n : ℕ} {K : Type*} [Field K] (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, Units.val_one, Int.cast_one]
    exact one_ne_zero
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact neg_ne_zero.mpr one_ne_zero
private theorem prod_zpow_univ {n : ℕ} {K : Type*} [Field K] (f : Fin n → K) (e : ℤ) :
    (∏ i : Fin n, (f i) ^ e) = (∏ i : Fin n, f i) ^ e := by
  have hs : ∀ s : Finset (Fin n), (∏ i ∈ s, (f i) ^ e) = (∏ i ∈ s, f i) ^ e := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.prod_cons, Finset.prod_cons, ih, mul_zpow]
  exact hs Finset.univ
private theorem sign_cast_sq {n : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, Units.val_one, Int.cast_one, mul_one]
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]
private theorem fin2_vec_eq {α : Type*} (v : Fin 2 → α) : ![v 0, v 1] = v := by
  ext i
  fin_cases i
  · rfl
  · rfl
private theorem fin3_vec_eq {α : Type*} (v : Fin 3 → α) : ![v 0, v 1, v 2] = v := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
private theorem fin2_dist_of_ne {α : Type*} {v : Fin 2 → α} (h : v 0 ≠ v 1) :
    ∀ i j : Fin 2, i ≠ j → v i ≠ v j := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact False.elim (hij rfl)
    · exact h
  · fin_cases j
    · exact h.symm
    · exact False.elim (hij rfl)
private theorem fin2_reg_of_ne {K : Type*} [Mul K] {v : Fin 2 → K} {c : K}
    (h : v 0 ≠ c * v 1) : ∀ i j : Fin 2, i < j → v i ≠ c * v j := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact False.elim (lt_irrefl _ hij)
    · exact h
  · exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
/-! ### 1. Dominant Coweight Chamber, Weyl Action, and Vandermonde Alternants -/
/-- Closed dominant coweight chamber `λ_0 ≥ λ_1 ≥ … ≥ λ_{n-1}` on `Fin n → ℤ`. -/
def IsDominantCoweight {n : ℕ} (lam : Fin n → ℤ) : Prop := ∀ i j : Fin n, i ≤ j → lam j ≤ lam i
/-- Decidability of `IsDominantCoweight` on integer coweights. -/
scoped instance instDecidableIsDominantCoweight {n : ℕ} (lam : Fin n → ℤ) :
    Decidable (IsDominantCoweight lam) := by
  unfold IsDominantCoweight
  infer_instance
/-- Dominant non-negative partition predicate `μ_0 ≥ μ_1 ≥ … ≥ μ_{n-1}` on `Fin n → ℕ`. -/
def IsDominantPartition {n : ℕ} (mu : Fin n → ℕ) : Prop := ∀ i j : Fin n, i ≤ j → mu j ≤ mu i
/-- Total coweight degree `|λ| = ∑_i λ_i`. -/
def coweightDeg {n : ℕ} (lam : Fin n → ℤ) : ℤ := ∑ i : Fin n, lam i
/-- Central coweight shift `λ + (m, …, m)` associated to `ϖ_v^m I_n`. -/
def centralShift {n : ℕ} (m : ℤ) (lam : Fin n → ℤ) : Fin n → ℤ := fun i => lam i + m
/-- Standard basis coweight `ε_k` (`1` at coordinate `k` and `0` elsewhere). -/
def unitCoweight {n : ℕ} (k : Fin n) : Fin n → ℤ := fun i => if i = k then 1 else 0
/-- The longest Weyl element `w_0 ∈ S_n` reversing `0, 1, …, n - 1`. -/
def longestWeylPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev
/-- Contragredient coweight `λ^*_i = -λ_{n - 1 - i}` indexing the dual representation. -/
def contragredientCoweight {n : ℕ} (lam : Fin n → ℤ) : Fin n → ℤ := fun i => -lam (longestWeylPerm n
  i)
/-- Shifted Weyl staircase vector `ρ = (n - 1, n - 2, …, 0)` on `Fin n`. -/
def weylRho (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - 1 - (i.val : ℤ)
/-- Natural permutation action `(w · α)_i = α_{w(i)}` of `S_n` on Satake parameters. -/
def weylAct {n : ℕ} {R : Type*} (w : Equiv.Perm (Fin n)) (α : Fin n → R) : Fin n → R := fun i => α
  (w i)
/-- Torus character monomial `α^λ = ∏_{i = 0}^{n - 1} α_i^{λ_i}`. -/
def torusMonomial {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) (α : Fin n → K) : K := ∏ i : Fin
  n, (α i) ^ (lam i)
/-- Descending Vandermonde product `Δ(α) = ∏_{0 ≤ i < j < n} (α_i - α_j)`. -/
def vandermondeDelta {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R := ∏ i : Fin n, ∏ j ∈
  Finset.Ioi i, (α i - α j)
/-- Weyl alternant sum `A_μ(α) = ∑_{w ∈ S_n} sgn(w) (w · α)^μ`. -/
def weylAlternant {n : ℕ} {K : Type*} [Field K] (mu : Fin n → ℤ) (α : Fin n → K) : K := ∑ w :
  Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : K) * torusMonomial mu (weylAct w α)
@[scoped simp] theorem isDominantCoweight_zero {n : ℕ} : IsDominantCoweight (0 : Fin n → ℤ) := fun _
  _ _ => le_rfl
theorem isDominantPartition_iff_coweight {n : ℕ} (mu : Fin n → ℕ) :
    IsDominantPartition (0 : Fin n → ℕ) ∧
      (IsDominantPartition mu ↔ IsDominantCoweight (fun i => (mu i : ℤ))) :=
  ⟨fun _ _ _ => le_rfl, ⟨fun h i j hij => Int.ofNat_le.mpr (h i j hij),
    fun h i j hij => Int.ofNat_le.mp (h i j hij)⟩⟩
theorem isDominantCoweight_iff_adj {n : ℕ} (lam : Fin n → ℤ) : IsDominantCoweight lam ↔
    ∀ (i : Fin n) (hi : i.val + 1 < n), lam ⟨i.val + 1, hi⟩ ≤ lam i := by
  refine ⟨fun hdom i hi => hdom i ⟨i.val + 1, hi⟩ (Fin.le_def.mpr (Nat.le_succ i.val)), ?_⟩
  intro hadj i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero => exact (Fin.ext (by omega) : i = j) ▸ le_rfl
  | succ m ih =>
    have hj_lt := j.isLt
    let mid : Fin n := ⟨i.val + m, by omega⟩
    have hsucc : mid.val + 1 < n := by
      change i.val + m + 1 < n
      omega
    have hj_eq : (⟨mid.val + 1, hsucc⟩ : Fin n) = j := Fin.ext (by
      change i.val + m + 1 = j.val
      omega)
    exact le_trans (hj_eq ▸ hadj mid hsucc) (ih mid (Fin.le_def.mpr (Nat.le_add_right i.val m)) rfl)
theorem exists_adj_lt_of_not_dominant {n : ℕ} {lam : Fin n → ℤ} (hnd : ¬ IsDominantCoweight lam) : ∃
    (i : Fin n) (hi : i.val + 1 < n), lam i < lam ⟨i.val + 1, hi⟩ := by
  by_contra hall
  refine hnd ((isDominantCoweight_iff_adj lam).mpr fun i hi => ?_)
  by_contra hlt
  exact hall ⟨i, hi, lt_of_not_ge hlt⟩
theorem isDominantCoweight_centralShift_iff {n : ℕ} (m : ℤ) (lam : Fin n → ℤ) :
    (IsDominantCoweight (centralShift m lam) ↔ IsDominantCoweight lam) ∧
      coweightDeg (centralShift m lam) = coweightDeg lam + (n : ℤ) * m :=
  ⟨by simp [IsDominantCoweight, centralShift],
    by simp [coweightDeg, centralShift, Finset.sum_add_distrib]⟩
@[scoped simp] theorem longestWeylPerm_involutive {n : ℕ} (i : Fin n) : longestWeylPerm n
  (longestWeylPerm n i) = i := Fin.rev_rev i
theorem contragredientCoweight_involutive {n : ℕ} (lam : Fin n → ℤ) :
    contragredientCoweight (contragredientCoweight lam) = lam ∧
      (IsDominantCoweight (contragredientCoweight lam) ↔ IsDominantCoweight lam) := by
  refine ⟨funext fun i => by simp [contragredientCoweight],
    ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩⟩
  · simpa [contragredientCoweight] using
      h (longestWeylPerm n j) (longestWeylPerm n i) (Fin.rev_le_rev.mpr hij)
  · have hle := h (longestWeylPerm n j) (longestWeylPerm n i) (Fin.rev_le_rev.mpr hij)
    simp only [contragredientCoweight]
    omega
theorem torusMonomial_add {n : ℕ} {K : Type*} [Field K] (lam mu : Fin n → ℤ) {α : Fin n → K} (hα : ∀
    i : Fin n, α i ≠ 0) : torusMonomial (lam + mu) α = torusMonomial lam α * torusMonomial mu α :=
    by
  rw [torusMonomial, torusMonomial, torusMonomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hα i) (lam i) (mu i)
theorem vandermondeDelta_ne_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {α : Fin n → R}
    (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) : vandermondeDelta α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hdist i j (Finset.mem_Ioi.mp hj).ne)
theorem vandermondeDelta_eq_det_rev {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    vandermondeDelta α = (Matrix.vandermonde (fun i : Fin n => α (longestWeylPerm n i))).det := by
  rw [Matrix.det_vandermonde, vandermondeDelta, prod_Ioi_eq_filter, prod_Ioi_eq_filter]
  refine Finset.prod_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_
    fun _ _ => by simp [longestWeylPerm]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro _ _ _ _ h
    exact Prod.ext (by simpa using congrArg (fun q : Fin n × Fin n => q.2.rev) h)
      (by simpa using congrArg (fun q : Fin n × Fin n => q.1.rev) h)
  · intro q hq
    refine ⟨(q.2.rev, q.1.rev), ?_, Prod.ext (Fin.rev_rev q.1) (Fin.rev_rev q.2)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact Fin.rev_lt_rev.mpr hq
theorem weylAlternant_weylRho {n : ℕ} {K : Type*} [Field K] (α : Fin n → K) :
    weylAlternant (weylRho n) α = vandermondeDelta α := by
  rw [vandermondeDelta_eq_det_rev, ← Matrix.det_submatrix_equiv_self (longestWeylPerm n)
    (Matrix.vandermonde (fun i : Fin n => α (longestWeylPerm n i))), Matrix.det_apply',
    weylAlternant]
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  have hval : weylRho n i = ((longestWeylPerm n i).val : ℤ) := by
    simp only [weylRho, longestWeylPerm, Equiv.coe_fn_mk, Fin.val_rev]
    omega
  rw [weylAct, hval, zpow_natCast]
  simp [Matrix.vandermonde]
theorem weylAlternant_weylAct {n : ℕ} {K : Type*} [Field K] (mu : Fin n → ℤ) (σ : Equiv.Perm (Fin
    n)) (α : Fin n → K) : weylAlternant mu (weylAct σ α) = ((Equiv.Perm.sign σ : ℤ) : K) *
    weylAlternant mu α := by
  rw [weylAlternant, weylAlternant, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [Equiv.coe_mulLeft]
  have hact : weylAct (σ⁻¹ * u) (weylAct σ α) = weylAct u α := by
    ext i
    simp [weylAct]
  rw [hact, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul, mul_assoc]
theorem vandermondeDelta_weylAct {n : ℕ} {K : Type*} [Field K] (σ : Equiv.Perm (Fin n)) (α : Fin n →
    K) : vandermondeDelta (weylAct σ α) = ((Equiv.Perm.sign σ : ℤ) : K) * vandermondeDelta α := by
  rw [← weylAlternant_weylRho, weylAlternant_weylAct, weylAlternant_weylRho]
theorem weylAlternant_eq_zero_of_eq {n : ℕ} {K : Type*} [Field K] [CharZero K] {mu : Fin n → ℤ}
    {i j : Fin n} (hij : i ≠ j) (hmu : mu i = mu j) (α : Fin n → K) : weylAlternant mu α = 0 := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hmu_swap : ∀ r : Fin n, mu (τ r) = mu r := fun r => by
    by_cases hri : r = i
    · simp [hri, τ, hmu.symm]
    · by_cases hrj : r = j
      · simp [hrj, τ, hmu]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hneg : weylAlternant mu α = -weylAlternant mu α := by
    conv_lhs => rw [weylAlternant]
    rw [← Equiv.sum_comp (Equiv.mulRight τ), weylAlternant, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [Equiv.coe_mulRight]
    have hsign : ((Equiv.Perm.sign (w * τ) : ℤ) : K) = -((Equiv.Perm.sign w : ℤ) : K) := by
      simp [τ, map_mul, Equiv.Perm.sign_swap hij]
    have hmon : torusMonomial mu (weylAct (w * τ) α) = torusMonomial mu (weylAct w α) := by
      rw [torusMonomial, torusMonomial, show (∏ r : Fin n, weylAct (w * τ) α r ^ mu r) =
          ∏ r : Fin n, α (w (τ r)) ^ mu (τ r) from
        Finset.prod_congr rfl fun r _ => by rw [weylAct, Equiv.Perm.mul_apply, hmu_swap r]]
      simpa [weylAct] using Equiv.prod_comp τ (fun s => α (w s) ^ mu s)
    rw [hsign, hmon, neg_mul]
  exact (mul_eq_zero.mp (show (2 : K) * weylAlternant mu α = 0 by linear_combination hneg)
    ).resolve_left two_ne_zero
/-! ### 2. General-Rank Weyl-Alternant Schur Functions and Pieri's Rule -/
/-- General-rank Weyl-alternant Schur character `s_λ(α) = A_{λ + ρ}(α) / Δ(α)`. -/
def schurWeyl {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) (α : Fin n → K) : K := weylAlternant
  (lam + weylRho n) α / vandermondeDelta α
/-- First elementary symmetric sum `e_1(α) = ∑_{i = 0}^{n - 1} α_i`. -/
def elemSym1 {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R := ∑ i : Fin n, α i
/-- Top elementary symmetric product `e_n(α) = ∏_{i = 0}^{n - 1} α_i`. -/
def detSatake {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R := ∏ i : Fin n, α i
theorem schurWeyl_zero {n : ℕ} {K : Type*} [Field K] {α : Fin n → K} (hdist : ∀ i j : Fin n, i ≠ j →
    α i ≠ α j) : schurWeyl 0 α = 1 := by
  rw [schurWeyl, zero_add, weylAlternant_weylRho]
  exact div_self (vandermondeDelta_ne_zero hdist)
theorem schurWeyl_weylAct {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) (σ : Equiv.Perm (Fin n))
    {α : Fin n → K} (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) :
    schurWeyl lam (weylAct σ α) = schurWeyl lam α := by
  have hdel : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  rw [schurWeyl, schurWeyl, weylAlternant_weylAct, vandermondeDelta_weylAct,
    div_eq_div_iff (mul_ne_zero (sign_cast_ne_zero σ) hdel) hdel]
  ring
theorem schurWeyl_smul {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) {c : K} (hc : c ≠ 0)
    {α : Fin n → K} (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) :
    schurWeyl lam (fun i => c * α i) = c ^ (coweightDeg lam) * schurWeyl lam α := by
  have hpow : ∀ (mu : Fin n → ℤ) (s : Finset (Fin n)),
      (∏ i ∈ s, c ^ mu i) = c ^ (∑ i ∈ s, mu i) := fun mu s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hc]
  have halt : ∀ mu : Fin n → ℤ,
      weylAlternant mu (fun i => c * α i) =
        c ^ (coweightDeg mu) * weylAlternant mu α := fun mu => by
    rw [weylAlternant, weylAlternant, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hmon : torusMonomial mu (weylAct w (fun i => c * α i)) =
        c ^ (coweightDeg mu) * torusMonomial mu (weylAct w α) := by
      rw [torusMonomial, torusMonomial, coweightDeg, ← hpow mu Finset.univ,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_zpow c (α (w i)) (mu i)
    rw [hmon]
    ring
  rw [schurWeyl, ← weylAlternant_weylRho (fun i => c * α i), halt (lam + weylRho n),
    halt (weylRho n), weylAlternant_weylRho,
    show coweightDeg (lam + weylRho n) = coweightDeg lam + coweightDeg (weylRho n) by
      simp [coweightDeg, Finset.sum_add_distrib], zpow_add₀ hc, schurWeyl]
  have hcrho : c ^ (coweightDeg (weylRho n)) ≠ 0 := zpow_ne_zero _ hc
  have hdel : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  field_simp
theorem schurWeyl_centralShift {n : ℕ} {K : Type*} [Field K] (m : ℤ) (lam : Fin n → ℤ) {α : Fin n →
    K} (hα : ∀ i : Fin n, α i ≠ 0) (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) :
    schurWeyl (centralShift m lam) α = (detSatake α) ^ m * schurWeyl lam α := by
  have hdel : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  rw [schurWeyl, schurWeyl, mul_div_assoc', div_eq_div_iff hdel hdel]
  refine congrArg (· * vandermondeDelta α) ?_
  rw [weylAlternant, weylAlternant, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmon : torusMonomial (centralShift m lam + weylRho n) (weylAct w α) = (detSatake α) ^ m *
    torusMonomial (lam + weylRho n) (weylAct w α) := by
    rw [torusMonomial, torusMonomial, detSatake, ← prod_zpow_univ α m,
      ← Equiv.prod_comp w (fun x => (α x) ^ m), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hexp : (centralShift m lam + weylRho n) i = m + (lam + weylRho n) i := by
      simp only [Pi.add_apply, centralShift]
      ring
    rw [weylAct, hexp, zpow_add₀ (hα (w i))]
  rw [hmon]
  ring
theorem schurWeyl_contragredient_inv {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) {α : Fin n → K}
    (hα : ∀ i : Fin n, α i ≠ 0) (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) :
    schurWeyl (contragredientCoweight lam) (fun i => (α i)⁻¹) = schurWeyl lam α := by
  have hdel_ne : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  let e : ℤ := -((n : ℤ) - 1)
  have halt : ∀ mu : Fin n → ℤ, weylAlternant (contragredientCoweight mu + weylRho n) (fun i => (α
    i)⁻¹) = ((Equiv.Perm.sign (longestWeylPerm n) : ℤ) : K) * (detSatake α) ^ e * weylAlternant (mu
    + weylRho n) α := fun mu => by
    rw [weylAlternant, ← Equiv.sum_comp (Equiv.mulRight (longestWeylPerm n)), weylAlternant,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [Equiv.coe_mulRight]
    have hsign : ((Equiv.Perm.sign (w * longestWeylPerm n) : ℤ) : K) = ((Equiv.Perm.sign
      (longestWeylPerm n) : ℤ) : K) * ((Equiv.Perm.sign w : ℤ) : K) := by
      rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm]
    have hmon : torusMonomial (contragredientCoweight mu + weylRho n) (weylAct (w * longestWeylPerm
      n) (fun i => (α i)⁻¹)) = (detSatake α) ^ e * torusMonomial (mu + weylRho n) (weylAct w α) :=
      by
      rw [torusMonomial, torusMonomial, detSatake, ← prod_zpow_univ α e,
        ← Equiv.prod_comp w (fun x =>
        (α x) ^ e), ← Finset.prod_mul_distrib, ← Equiv.prod_comp (longestWeylPerm n) (fun j => (α (w
        j)) ^ e * (weylAct w α j) ^ ((mu + weylRho n) j))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hexp : -((contragredientCoweight mu + weylRho n) i) = e + (mu + weylRho n)
        (longestWeylPerm n i) := by
        simp only [e, Pi.add_apply, contragredientCoweight, weylRho, longestWeylPerm,
          Equiv.coe_fn_mk, Fin.val_rev]
        omega
      have hact : weylAct (w * longestWeylPerm n) (fun k => (α k)⁻¹) i =
          (α (w (longestWeylPerm n i)))⁻¹ := rfl
      rw [hact, inv_zpow, ← zpow_neg, hexp, zpow_add₀ (hα (w (longestWeylPerm n i))), weylAct]
    rw [hsign, hmon]
    ring
  have hden := halt 0
  have hzero_contra : contragredientCoweight (0 : Fin n → ℤ) = 0 := by
    ext i
    simp [contragredientCoweight]
  rw [hzero_contra, zero_add, weylAlternant_weylRho, weylAlternant_weylRho] at hden
  have hfac_ne : ((Equiv.Perm.sign (longestWeylPerm n) : ℤ) : K) * (detSatake α) ^ e ≠ 0 :=
    mul_ne_zero (sign_cast_ne_zero (longestWeylPerm n))
      (zpow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hα i))
  rw [schurWeyl, halt lam, hden, schurWeyl, div_eq_div_iff (mul_ne_zero hfac_ne hdel_ne) hdel_ne]
  ring
theorem pieri_weylAlternant_elemSym1 {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) {α : Fin n → K}
    (hα : ∀ i : Fin n, α i ≠ 0) : elemSym1 α * weylAlternant (lam + weylRho n) α = ∑ k : Fin n,
    weylAlternant (lam + unitCoweight k + weylRho n) α := by
  rw [weylAlternant, Finset.mul_sum]
  have hterm : ∀ w : Equiv.Perm (Fin n), elemSym1 α * (((Equiv.Perm.sign w : ℤ) : K) * torusMonomial
    (lam + weylRho n) (weylAct w α)) = ∑ k : Fin n, ((Equiv.Perm.sign w : ℤ) : K) * torusMonomial
    (lam + unitCoweight k + weylRho n) (weylAct w α) := fun w => by
    rw [elemSym1, (Equiv.sum_comp w α).symm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (α (w k)), mul_assoc]
    congr 1
    rw [torusMonomial, torusMonomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ←
      Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ← mul_assoc]
    congr 1
    · have hexp : (lam + unitCoweight k + weylRho n) k = 1 + (lam + weylRho n) k := by
        simp only [Pi.add_apply, unitCoweight, ↓reduceIte]
        ring
      rw [weylAct, hexp, zpow_add₀ (hα (w k)), zpow_one]
    · exact Finset.prod_congr rfl fun i hi => by simp [unitCoweight, Finset.ne_of_mem_erase hi]
  rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_comm]
  rfl
theorem pieri_schurWeyl_elemSym1 {n : ℕ} {K : Type*} [Field K] [CharZero K] {lam : Fin n → ℤ}
    (hdom : IsDominantCoweight lam) {α : Fin n → K} (hα : ∀ i : Fin n, α i ≠ 0)
    (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) :
    elemSym1 α * schurWeyl lam α =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => IsDominantCoweight (lam + unitCoweight k)),
        schurWeyl (lam + unitCoweight k) α := by
  have hdel_ne : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  have hvanish : ∀ k : Fin n, ¬ IsDominantCoweight (lam + unitCoweight k) →
      weylAlternant (lam + unitCoweight k + weylRho n) α = 0 := fun k hk_nd => by
    obtain ⟨i, hi, hlt⟩ := exists_adj_lt_of_not_dominant hk_nd
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hlam_ge : lam j ≤ lam i := hdom i j (Fin.le_def.mpr (Nat.le_succ i.val))
    have hjk : j = k := by
      by_contra hne
      have hlt' : lam i + unitCoweight k i < lam j := by simpa [j, unitCoweight, hne] using hlt
      have h0 : 0 ≤ unitCoweight k i := ite_nonneg (by omega) (by omega)
      omega
    have hik_ne : i ≠ k := hjk ▸ Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
    have h2 : lam i < lam k + 1 := by
      have hlt' : (lam + unitCoweight k) i < (lam + unitCoweight k) k := hjk ▸ hlt
      simpa [unitCoweight, hik_ne] using hlt'
    have hlam_eq : lam i = lam k := by
      have h1 : lam k ≤ lam i := hjk ▸ hlam_ge
      omega
    have hmu_eq : (lam + unitCoweight k + weylRho n) i = (lam + unitCoweight k + weylRho n) k := by
      have hkval : k.val = i.val + 1 := by rw [← hjk]
      simp only [Pi.add_apply, unitCoweight, hik_ne, ↓reduceIte, weylRho, hkval, hlam_eq]
      push_cast
      ring
    exact weylAlternant_eq_zero_of_eq hik_ne hmu_eq α
  rw [schurWeyl, mul_div_assoc', eq_comm, Finset.sum_filter]
  have hsum_eq : (∑ k : Fin n, if IsDominantCoweight (lam + unitCoweight k) then
      schurWeyl (lam + unitCoweight k) α else 0) =
      (∑ k : Fin n, weylAlternant (lam + unitCoweight k + weylRho n) α) / vandermondeDelta α := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [hvanish k hk, zero_div]
  rw [hsum_eq, div_eq_div_iff hdel_ne hdel_ne, pieri_weylAlternant_elemSym1 lam hα]
/-! ### 3. Concrete Rank-2 and Rank-3 Polynomial Schur Functions and Weyl Dimensions -/
/-- Complete homogeneous symmetric polynomial `h_d(α, β) = ∑_{i + j = d} α^i β^j`. -/
def completeHomog2 {R : Type*} [CommRing R] (d : ℕ) (α β : R) : R := ∑ p ∈ Finset.antidiagonal d, α
  ^ p.1 * β ^ p.2
/-- Polynomial rank-2 Schur function `s_{(a, b)}(α, β) = (α β)^b h_{a - b}(α, β)` for `b ≤ a`. -/
def schurPoly2 {R : Type*} [CommRing R] (a b : ℕ) (α β : R) : R := if b ≤ a then (α * β) ^ b *
  completeHomog2 (a - b) α β else 0
/-- Complete homogeneous symmetric polynomial `h_d(α₁, α₂, α₃)` in three variables. -/
def completeHomog3 {R : Type*} [CommRing R] (d : ℕ) (α₁ α₂ α₃ : R) : R := ∑ p ∈ Finset.antidiagonal
  d, α₁ ^ p.1 * completeHomog2 p.2 α₂ α₃
/-- Integer-indexed extension of `h_k(α₁, α₂, α₃)` vanishing for `k < 0`. -/
def completeHomog3Int {R : Type*} [CommRing R] (k : ℤ) (α₁ α₂ α₃ : R) : R := if k < 0 then 0 else
  completeHomog3 k.natAbs α₁ α₂ α₃
/-- Polynomial rank-3 Schur function `s_{(a, b, c)}(α₁, α₂, α₃)` via 2-row Jacobi–Trudi. -/
def schurPoly3 {R : Type*} [CommRing R] (a b c : ℕ) (α₁ α₂ α₃ : R) : R := if c ≤ b ∧ b ≤ a then (α₁
  * α₂ * α₃) ^ c * (completeHomog3Int ((a : ℤ) - (c : ℤ)) α₁ α₂ α₃ * completeHomog3Int ((b : ℤ) - (c
  : ℤ)) α₁ α₂ α₃ - completeHomog3Int ((a : ℤ) - (c : ℤ) + 1) α₁ α₂ α₃ * completeHomog3Int ((b : ℤ) -
  (c : ℤ) - 1) α₁ α₂ α₃) else 0
private theorem completeHomog2_zero {R : Type*} [CommRing R] (α β : R) : completeHomog2 0 α β = 1 :=
    by
  rw [completeHomog2, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, pow_zero,
    mul_one]
private theorem completeHomog3_zero {R : Type*} [CommRing R] (α₁ α₂ α₃ : R) : completeHomog3 0 α₁ α₂
    α₃ = 1 := by
  rw [completeHomog3, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, one_mul,
    completeHomog2_zero]
private theorem completeHomog2_succ {R : Type*} [CommRing R] (d : ℕ) (α β : R) : completeHomog2 (d +
    1) α β = β ^ (d + 1) + α * completeHomog2 d α β := by
  rw [completeHomog2, Finset.Nat.antidiagonal_succ, Finset.sum_cons, pow_zero, one_mul]
  congr 1
  rw [Finset.sum_map, completeHomog2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change α ^ (p.1 + 1) * β ^ p.2 = α * (α ^ p.1 * β ^ p.2)
  rw [pow_succ]
  ring
private theorem completeHomog2_diag {K : Type*} [CommRing K] (d : ℕ) (α : K) : completeHomog2 d α α
    = ((d + 1 : ℕ) : K) * α ^ d := by
  induction d with
  | zero =>
    rw [completeHomog2_zero]
    simp
  | succ m ih =>
    rw [completeHomog2_succ, ih]
    push_cast
    ring
private theorem completeHomog3_succ {R : Type*} [CommRing R] (d : ℕ) (α₁ α₂ α₃ : R) : completeHomog3
    (d + 1) α₁ α₂ α₃ = completeHomog2 (d + 1) α₂ α₃ + α₁ * completeHomog3 d α₁ α₂ α₃ := by
  rw [completeHomog3, Finset.Nat.antidiagonal_succ, Finset.sum_cons, pow_zero, one_mul]
  congr 1
  rw [Finset.sum_map, completeHomog3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change α₁ ^ (p.1 + 1) * completeHomog2 p.2 α₂ α₃ = α₁ * (α₁ ^ p.1 * completeHomog2 p.2 α₂ α₃)
  rw [pow_succ]
  ring
private theorem schurPoly3_of_le {R : Type*} [CommRing R] {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a)
    (α₁ α₂ α₃ : R) : schurPoly3 a b c α₁ α₂ α₃ = (α₁ * α₂ * α₃) ^ c * (completeHomog3Int ((a : ℤ) -
    (c : ℤ)) α₁ α₂ α₃ * completeHomog3Int ((b : ℤ) - (c : ℤ)) α₁ α₂ α₃ - completeHomog3Int ((a : ℤ)
    - (c : ℤ) + 1) α₁ α₂ α₃ * completeHomog3Int ((b : ℤ) - (c : ℤ) - 1) α₁ α₂ α₃) := by
  simp only [schurPoly3, hcb, hba, and_self, ↓reduceIte]
private theorem schurPoly3_of_not_le {R : Type*} [CommRing R] {a b c : ℕ} (h : ¬ (c ≤ b ∧ b ≤ a))
    (α₁ α₂ α₃ : R) : schurPoly3 a b c α₁ α₂ α₃ = 0 := by simp [schurPoly3, h]
theorem sub_mul_completeHomog2 {R : Type*} [CommRing R] (d : ℕ) (α β : R) : (α - β) * completeHomog2
    d α β = α ^ (d + 1) - β ^ (d + 1) := by
  induction d with
  | zero =>
    rw [completeHomog2_zero]
    ring
  | succ m ih =>
    rw [completeHomog2_succ, mul_add, ← mul_assoc, mul_comm (α - β) α, mul_assoc, ih]
    ring
theorem completeHomog2_symm {R : Type*} [CommRing R] (d : ℕ) (α β : R) : completeHomog2 d β α =
    completeHomog2 d α β := by
  rw [completeHomog2, completeHomog2]
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ fun _ _ => mul_comm _ _
  · exact fun _ hp => Finset.mem_antidiagonal.mpr
      ((Finset.mem_antidiagonal.mp hp).symm ▸ add_comm _ _)
  · exact fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · exact fun q hq => ⟨(q.2, q.1), Finset.mem_antidiagonal.mpr
      ((Finset.mem_antidiagonal.mp hq).symm ▸ add_comm _ _), Prod.ext rfl rfl⟩
theorem schurPoly2_alternant_and_confluent {K : Type*} [Field K] {a b : ℕ} (hba : b ≤ a) (α β : K) :
    schurPoly2 a b β α = schurPoly2 a b α β ∧ schurPoly2 a b α α = ((a - b + 1 : ℕ) : K) * α ^ (a +
    b) ∧ (α ≠ β → schurPoly2 a b α β = (α ^ (a + 1) * β ^ b - α ^ b * β ^ (a + 1)) / (α - β)) ∧ (α ≠
    β → schurPoly2 a b α β = schurWeyl ![(a : ℤ), (b : ℤ)] ![α, β]) := by
  have hquot : α ≠ β → schurPoly2 a b α β = (α ^ (a + 1) * β ^ b - α ^ b * β ^ (a + 1)) / (α - β) :=
    fun hne => by
      rw [eq_div_iff (sub_ne_zero.mpr hne)]
      simp only [schurPoly2, hba, ↓reduceIte]
      have hmul : (α * β) ^ b * completeHomog2 (a - b) α β * (α - β) =
          α ^ (b + (a - b + 1)) * β ^ b - α ^ b * β ^ (b + (a - b + 1)) := by
        simp only [pow_add]
        linear_combination α ^ b * β ^ b * sub_mul_completeHomog2 (a - b) α β
      rwa [show b + (a - b + 1) = a + 1 by omega] at hmul
  refine ⟨by simp [schurPoly2, hba, mul_comm α β, completeHomog2_symm], ?_, hquot, fun hne => ?_⟩
  · simp only [schurPoly2, hba, ↓reduceIte, completeHomog2_diag (a - b) α]
    have hpow : (α * α) ^ b * α ^ (a - b) = α ^ (a + b) := by
      rw [← show 2 * b + (a - b) = a + b by omega, pow_add]
      ring
    linear_combination ((a - b + 1 : ℕ) : K) * hpow
  · rw [hquot hne, schurWeyl]
    have hvan : vandermondeDelta ![α, β] = α - β := by
      rw [vandermondeDelta, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.prod_singleton,
        Finset.prod_empty, mul_one]
      rfl
    have hmat : (Matrix.of fun i j : Fin 2 => (![α, β] i) ^ (![a + 1, b] j)).det =
        weylAlternant (![(a : ℤ), (b : ℤ)] + weylRho 2) ![α, β] := by
      rw [Matrix.det_apply', weylAlternant]
      refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) ?_
      rw [torusMonomial, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.of_apply, weylAct, Pi.add_apply, weylRho, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (a : ℤ) + (((2 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)) = ((a + 1 : ℕ) : ℤ) by omega,
        show (b : ℤ) + (((2 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ)) = (b : ℤ) by omega, zpow_natCast,
        zpow_natCast]
    rw [hvan, ← hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
theorem schurPoly2_inv_duality {K : Type*} [Field K] {a b : ℕ} (hba : b ≤ a) {α β : K} (hα : α ≠ 0)
    (hβ : β ≠ 0) :
    schurPoly2 a b α⁻¹ β⁻¹ = (α * β) ^ (-((a + b : ℕ) : ℤ)) * schurPoly2 a b α β := by
  simp only [schurPoly2, hba, ↓reduceIte]
  have hstep : ∀ d : ℕ, completeHomog2 d α⁻¹ β⁻¹ = (α ^ d * β ^ d)⁻¹ * completeHomog2 d α β :=
    fun d => by
      induction d with
      | zero => simp [completeHomog2_zero]
      | succ m ih =>
        rw [completeHomog2_succ, ih, ← completeHomog2_symm (m + 1) α β, completeHomog2_succ,
          completeHomog2_symm m α β, inv_pow]
        field_simp
        ring
  have hprod_ne : α * β ≠ 0 := mul_ne_zero hα hβ
  have hexp : (-(b : ℤ)) + (-((a - b : ℕ) : ℤ)) = (-((a + b : ℕ) : ℤ)) + (b : ℤ) := by
    rw [Nat.cast_sub hba, Nat.cast_add]
    ring
  have hhom : completeHomog2 (a - b) α⁻¹ β⁻¹ =
      (α * β) ^ (-((a - b : ℕ) : ℤ)) * completeHomog2 (a - b) α β := by
    rw [hstep (a - b), zpow_neg, zpow_natCast, mul_pow]
  rw [show (α⁻¹ * β⁻¹) ^ b = (α * β) ^ (-(b : ℤ)) by
      rw [← mul_inv, inv_pow, zpow_neg, zpow_natCast],
    hhom, ← mul_assoc, ← zpow_add₀ hprod_ne, hexp, zpow_add₀ hprod_ne, zpow_natCast, mul_assoc]
theorem completeHomog3_alternant {R : Type*} [CommRing R] (d : ℕ) (α₁ α₂ α₃ : R) :
    vandermondeDelta ![α₁, α₂, α₃] * completeHomog3 d α₁ α₂ α₃ =
      α₁ ^ (d + 2) * (α₂ - α₃) - α₂ ^ (d + 2) * (α₁ - α₃) + α₃ ^ (d + 2) * (α₁ - α₂) := by
  have hdel : vandermondeDelta ![α₁, α₂, α₃] = (α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃) := by
    rw [vandermondeDelta, Fin.prod_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
    change (α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃) * 1 = _
    ring
  rw [hdel]
  induction d with
  | zero =>
    rw [completeHomog3_zero]
    ring
  | succ m ih =>
    rw [completeHomog3_succ]
    simp only [pow_succ]
    linear_combination (α₁ - α₂) * (α₁ - α₃) * sub_mul_completeHomog2 (m + 1) α₂ α₃ + α₁ * ih
theorem completeHomog3Int_spec_and_recurrence {R : Type*} [CommRing R] (d : ℕ) (α₁ α₂ α₃ : R) :
    completeHomog3Int (d : ℤ) α₁ α₂ α₃ = completeHomog3 d α₁ α₂ α₃ ∧ completeHomog3Int ((d : ℤ) + 1)
    α₁ α₂ α₃ = (α₁ + α₂ + α₃) * completeHomog3Int (d : ℤ) α₁ α₂ α₃ - (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) *
    completeHomog3Int ((d : ℤ) - 1) α₁ α₂ α₃ + (α₁ * α₂ * α₃) * completeHomog3Int ((d : ℤ) - 2) α₁
    α₂ α₃ := by
  have hspec : ∀ m : ℕ, completeHomog3Int (m : ℤ) α₁ α₂ α₃ = completeHomog3 m α₁ α₂ α₃ :=
    fun m => by simp [completeHomog3Int]
  refine ⟨hspec d, ?_⟩
  rw [show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by omega, hspec (d + 1), hspec d]
  rcases d with _ | _ | m
  · have hn1 : completeHomog3Int ((0 : ℤ) - 1) α₁ α₂ α₃ = 0 := rfl
    have hn2 : completeHomog3Int ((0 : ℤ) - 2) α₁ α₂ α₃ = 0 := rfl
    rw [Nat.cast_zero, hn1, hn2, completeHomog3_succ 0, completeHomog2_succ 0, completeHomog3_zero,
      completeHomog2_zero]
    ring
  · have hz0 : completeHomog3Int (((1 : ℕ) : ℤ) - 1) α₁ α₂ α₃ = 1 := completeHomog3_zero α₁ α₂ α₃
    have hn1 : completeHomog3Int (((1 : ℕ) : ℤ) - 2) α₁ α₂ α₃ = 0 := rfl
    rw [hz0, hn1, completeHomog3_succ 1, completeHomog3_succ 0, completeHomog2_succ 1,
      completeHomog2_succ 0, completeHomog3_zero, completeHomog2_zero]
    ring
  · rw [show (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) by omega,
      show (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) by omega, hspec (m + 1), hspec m,
      completeHomog3_succ (m + 2), completeHomog3_succ (m + 1), completeHomog3_succ m,
      completeHomog2_succ (m + 2), completeHomog2_succ (m + 1)]
    ring
private theorem schurPoly3_top {R : Type*} [CommRing R] (k : ℕ) (α₁ α₂ α₃ : R) :
    schurPoly3 k 0 0 α₁ α₂ α₃ = completeHomog3 k α₁ α₂ α₃ := by
  rw [schurPoly3_of_le (le_refl 0) (Nat.zero_le k), pow_zero, one_mul, Nat.cast_zero, sub_zero]
  change completeHomog3Int (k : ℤ) α₁ α₂ α₃ * completeHomog3 0 α₁ α₂ α₃ -
    completeHomog3Int ((k : ℤ) + 1) α₁ α₂ α₃ * 0 = _
  rw [(completeHomog3Int_spec_and_recurrence k α₁ α₂ α₃).1, completeHomog3_zero, mul_one,
    mul_zero, sub_zero]
theorem schurPoly3_eq_schurWeyl {K : Type*} [Field K] {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a)
    {α₁ α₂ α₃ : K} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    schurPoly3 a b c α₁ α₂ α₃ = schurWeyl ![(a : ℤ), (b : ℤ), (c : ℤ)] ![α₁, α₂, α₃] := by
  let D := vandermondeDelta ![α₁, α₂, α₃]
  have hdel_val : D = (α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃) := by
    have h0 := completeHomog3_alternant 0 α₁ α₂ α₃
    rw [completeHomog3_zero, mul_one] at h0
    linear_combination h0
  have hdel_ne : D ≠ 0 := hdel_val ▸ mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
  let p : ℕ := a - c
  let q : ℕ := b - c
  have hL_int : D * completeHomog3Int ((q : ℤ) - 1) α₁ α₂ α₃ =
      α₁ ^ (q + 1) * (α₂ - α₃) - α₂ ^ (q + 1) * (α₁ - α₃) + α₃ ^ (q + 1) * (α₁ - α₂) := by
    rcases q with _ | q'
    · have hn1 : completeHomog3Int (((0 : ℕ) : ℤ) - 1) α₁ α₂ α₃ = 0 := rfl
      rw [hn1, mul_zero]
      ring
    · rw [show ((q' + 1 : ℕ) : ℤ) - 1 = (q' : ℤ) by omega,
        (completeHomog3Int_spec_and_recurrence q' α₁ α₂ α₃).1]
      exact completeHomog3_alternant q' α₁ α₂ α₃
  have hcancel : D * (completeHomog3 p α₁ α₂ α₃ * completeHomog3 q α₁ α₂ α₃ -
      completeHomog3 (p + 1) α₁ α₂ α₃ * completeHomog3Int ((q : ℤ) - 1) α₁ α₂ α₃) =
      α₁ ^ (p + 2) * (α₂ ^ (q + 1) - α₃ ^ (q + 1)) - α₂ ^ (p + 2) * (α₁ ^ (q + 1) - α₃ ^ (q + 1)) +
        α₃ ^ (p + 2) * (α₁ ^ (q + 1) - α₂ ^ (q + 1)) := by
    refine mul_left_cancel₀ hdel_ne ?_
    have hsq : D * (D * (completeHomog3 p α₁ α₂ α₃ * completeHomog3 q α₁ α₂ α₃ -
        completeHomog3 (p + 1) α₁ α₂ α₃ * completeHomog3Int ((q : ℤ) - 1) α₁ α₂ α₃)) =
        (D * completeHomog3 p α₁ α₂ α₃) * (D * completeHomog3 q α₁ α₂ α₃) -
        (D * completeHomog3 (p + 1) α₁ α₂ α₃) * (D * completeHomog3Int ((q : ℤ) - 1) α₁ α₂ α₃) := by
      ring
    rw [hsq, completeHomog3_alternant p, completeHomog3_alternant q,
      completeHomog3_alternant (p + 1), hL_int, hdel_val]
    simp only [pow_succ]
    ring
  have hmat_det : (Matrix.of fun i j : Fin 3 => (![α₁, α₂, α₃] i) ^ (![a + 2, b + 1, c] j)).det =
      weylAlternant (![(a : ℤ), (b : ℤ), (c : ℤ)] + weylRho 3) ![α₁, α₂, α₃] := by
    rw [Matrix.det_apply', weylAlternant]
    refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) ?_
    rw [torusMonomial, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.of_apply, weylAct, Pi.add_apply, weylRho, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv2a : (![(a : ℤ), (b : ℤ), (c : ℤ)] : Fin 3 → ℤ) 2 = (c : ℤ) := rfl
    have hv2n : (![a + 2, b + 1, c] : Fin 3 → ℕ) 2 = c := rfl
    rw [hv2a, hv2n, show (a : ℤ) + (((3 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)) = ((a + 2 : ℕ) : ℤ) by omega,
      show (b : ℤ) + (((3 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ)) = ((b + 1 : ℕ) : ℤ) by omega,
      show (c : ℤ) + (((3 : ℕ) : ℤ) - 1 - ((2 : ℕ) : ℤ)) = (c : ℤ) by omega,
      zpow_natCast, zpow_natCast, zpow_natCast]
  have halt3 : weylAlternant (![(a : ℤ), (b : ℤ), (c : ℤ)] + weylRho 3) ![α₁, α₂, α₃] =
      (α₁ * α₂ * α₃) ^ c * (α₁ ^ (p + 2) * (α₂ ^ (q + 1) - α₃ ^ (q + 1)) -
        α₂ ^ (p + 2) * (α₁ ^ (q + 1) - α₃ ^ (q + 1)) +
        α₃ ^ (p + 2) * (α₁ ^ (q + 1) - α₂ ^ (q + 1))) := by
    rw [← hmat_det, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv2n : (![a + 2, b + 1, c] : Fin 3 → ℕ) 2 = c := rfl
    have hv2x : (![α₁, α₂, α₃] : Fin 3 → K) 2 = α₃ := rfl
    rw [hv2n, hv2x, show a + 2 = c + (p + 2) by omega, show b + 1 = c + (q + 1) by omega]
    simp only [pow_add]
    ring
  rw [schurPoly3_of_le hcb hba, schurWeyl, eq_div_iff hdel_ne, halt3,
    show (a : ℤ) - (c : ℤ) = (p : ℤ) by omega, show (b : ℤ) - (c : ℤ) = (q : ℤ) by omega,
    show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by omega,
    (completeHomog3Int_spec_and_recurrence p α₁ α₂ α₃).1,
    (completeHomog3Int_spec_and_recurrence q α₁ α₂ α₃).1,
    (completeHomog3Int_spec_and_recurrence (p + 1) α₁ α₂ α₃).1]
  linear_combination (α₁ * α₂ * α₃) ^ c * hcancel
theorem schurPoly3_elemSym_and_pieri {R : Type*} [CommRing R] {a b c : ℕ} (hcb : c ≤ b)
    (hba : b ≤ a) (α₁ α₂ α₃ : R) :
    schurPoly3 2 1 0 α₁ α₂ α₃ = (α₁ + α₂ + α₃) * (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) - α₁ * α₂ * α₃ ∧
      (α₁ + α₂ + α₃) * schurPoly3 a b c α₁ α₂ α₃ = schurPoly3 (a + 1) b c α₁ α₂ α₃ +
        schurPoly3 a (b + 1) c α₁ α₂ α₃ + schurPoly3 a b (c + 1) α₁ α₂ α₃ := by
  refine ⟨?_, ?_⟩
  · rw [schurPoly3_of_le (by omega) (by omega), pow_zero, one_mul]
    change completeHomog3 2 α₁ α₂ α₃ * completeHomog3 1 α₁ α₂ α₃ -
      completeHomog3 3 α₁ α₂ α₃ * completeHomog3 0 α₁ α₂ α₃ = _
    rw [completeHomog3_succ 2, completeHomog3_succ 1, completeHomog3_succ 0, completeHomog2_succ 2,
      completeHomog2_succ 1, completeHomog2_succ 0, completeHomog3_zero, completeHomog2_zero]
    ring
  · let p : ℕ := a - c
    let q : ℕ := b - c
    let H (z : ℤ) : R := completeHomog3Int z α₁ α₂ α₃
    have hp : (a : ℤ) - (c : ℤ) = (p : ℤ) := by omega
    have hq : (b : ℤ) - (c : ℤ) = (q : ℤ) := by omega
    have hp1 : ((a + 1 : ℕ) : ℤ) - (c : ℤ) = (p : ℤ) + 1 := by omega
    have hrec_p1 := (completeHomog3Int_spec_and_recurrence (p + 1) α₁ α₂ α₃).2
    have hrec_q := (completeHomog3Int_spec_and_recurrence q α₁ α₂ α₃).2
    rw [show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) by omega,
      show ((p + 1 : ℕ) : ℤ) - 2 = (p : ℤ) - 1 by omega,
      show ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 by omega] at hrec_p1
    have ht2 : schurPoly3 a (b + 1) c α₁ α₂ α₃ =
        (α₁ * α₂ * α₃) ^ c * (H (p : ℤ) * H ((q : ℤ) + 1) - H ((p : ℤ) + 1) * H (q : ℤ)) := by
      by_cases hba_eq : b = a
      · subst hba_eq
        rw [schurPoly3_of_not_le (by omega), show (p : ℤ) = (q : ℤ) by omega]
        ring
      · rw [schurPoly3_of_le (by omega) (by omega), hp,
          show ((b + 1 : ℕ) : ℤ) - (c : ℤ) = (q : ℤ) + 1 by omega, add_sub_cancel_right]
    have ht3 : schurPoly3 a b (c + 1) α₁ α₂ α₃ = (α₁ * α₂ * α₃) ^ (c + 1) *
        (H ((p : ℤ) - 1) * H ((q : ℤ) - 1) - H (p : ℤ) * H ((q : ℤ) - 2)) := by
      by_cases hcb_eq : c = b
      · subst hcb_eq
        have hn1 : H ((0 : ℤ) - 1) = 0 := rfl
        have hn2 : H ((0 : ℤ) - 2) = 0 := rfl
        rw [schurPoly3_of_not_le (by omega), show (q : ℤ) = 0 by omega, hn1, hn2]
        ring
      · rw [schurPoly3_of_le (by omega) hba,
          show (a : ℤ) - ((c + 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega,
          show (b : ℤ) - ((c + 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
        dsimp only [H]
        ring_nf
    rw [schurPoly3_of_le hcb hba, schurPoly3_of_le hcb (by omega), ht2, ht3, hp, hq, hp1,
      pow_succ (α₁ * α₂ * α₃) c]
    dsimp only [H]
    linear_combination (α₁ * α₂ * α₃) ^ c * (completeHomog3Int ((q : ℤ) - 1) α₁ α₂ α₃ * hrec_p1 -
      completeHomog3Int (p : ℤ) α₁ α₂ α₃ * hrec_q)
theorem schurPoly3_confluent_dim {K : Type*} [Field K] [CharZero K] {a b c : ℕ} (hcb : c ≤ b)
    (hba : b ≤ a) (α : K) :
    completeHomog3 (a - c) α α α = (((a - c + 1 : ℕ) * (a - c + 2 : ℕ) : ℕ) : K) / 2 * α ^ (a - c) ∧
      schurPoly3 a b c α α α =
        (((a - b + 1 : ℕ) * (b - c + 1 : ℕ) * (a - c + 2 : ℕ) : ℕ) : K) / 2 * α ^ (a + b + c) := by
  have hhom3 : ∀ d : ℕ,
      completeHomog3 d α α α = (((d + 1 : ℕ) * (d + 2 : ℕ) : ℕ) : K) / 2 * α ^ d := fun d => by
    induction d with
    | zero => simp [completeHomog3_zero]
    | succ m ih =>
      rw [completeHomog3_succ, completeHomog2_diag (m + 1) α, ih]
      push_cast
      field_simp
      ring
  refine ⟨hhom3 (a - c), ?_⟩
  let p : ℕ := a - c
  let q : ℕ := b - c
  rw [schurPoly3_of_le hcb hba, show (a : ℤ) - (c : ℤ) = (p : ℤ) by omega,
    show (b : ℤ) - (c : ℤ) = (q : ℤ) by omega, show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by omega,
    (completeHomog3Int_spec_and_recurrence p α α α).1,
    (completeHomog3Int_spec_and_recurrence q α α α).1,
    (completeHomog3Int_spec_and_recurrence (p + 1) α α α).1, hhom3 p, hhom3 q, hhom3 (p + 1)]
  have hnat_ab : ((a - b + 1 : ℕ) : K) = (p : K) - (q : K) + 1 := by
    rw [show (p : K) = (a : K) - (c : K) from Nat.cast_sub (le_trans hcb hba),
      show (q : K) = (b : K) - (c : K) from Nat.cast_sub hcb, Nat.cast_add, Nat.cast_sub hba,
      Nat.cast_one]
    ring
  have hnat_ac : ((a - c + 2 : ℕ) : K) = (p : K) + 2 := by
    change ((p + 2 : ℕ) : K) = (p : K) + 2
    push_cast
    ring
  rcases hq_cases : q with _ | q'
  · have hbc : b = c := by omega
    subst hbc
    have hneg : completeHomog3Int ((0 : ℤ) - 1) α α α = 0 := rfl
    have hpow : α ^ (3 * b) * (α ^ p * α ^ 0) = α ^ (a + b + b) := by
      rw [← pow_add, ← pow_add, show 3 * b + (p + 0) = a + b + b by omega]
    conv_rhs => rw [Nat.cast_mul, Nat.cast_mul]
    rw [hnat_ab, show ((b - b + 1 : ℕ) : K) = 1 by simp, hnat_ac, hq_cases, Nat.cast_zero, hneg,
      mul_zero, sub_zero, show (α * α * α) ^ b = α ^ (3 * b) by ring]
    push_cast
    field_simp
    linear_combination ((p : K) + 1) * ((p : K) + 2) * hpow
  · have ha1 : α ^ (3 * c) * (α ^ p * α ^ (q' + 1)) = α ^ (a + b + c) := by
      rw [← pow_add, ← pow_add, show 3 * c + (p + (q' + 1)) = a + b + c by omega]
    have ha2 : α ^ (3 * c) * (α ^ (p + 1) * α ^ q') = α ^ (a + b + c) := by
      rw [← pow_add, ← pow_add, show 3 * c + (p + 1 + q') = a + b + c by omega]
    have hbc1 : ((b - c + 1 : ℕ) : K) = (q' : K) + 2 := by
      change ((q + 1 : ℕ) : K) = (q' : K) + 2
      rw [hq_cases]
      push_cast
      ring
    conv_rhs => rw [Nat.cast_mul, Nat.cast_mul]
    rw [hnat_ab, hbc1, hnat_ac, hq_cases, show ((q' + 1 : ℕ) : ℤ) - 1 = (q' : ℤ) by omega,
      (completeHomog3Int_spec_and_recurrence q' α α α).1, hhom3 q',
      show (α * α * α) ^ c = α ^ (3 * c) by ring]
    push_cast
    field_simp
    linear_combination ((p : K) + 1) * ((p : K) + 2) * ((q' : K) + 2) * ((q' : K) + 3) * ha1 -
      ((p : K) + 2) * ((p : K) + 3) * ((q' : K) + 1) * ((q' : K) + 2) * ha2
/-! ### 4. Borel Half-Modulus Character and Casselman–Shalika Weyl-Sum Cancelation -/
/-- Unramified Satake parameter tuple `α` with residue size `qCard` and root `qHalf`. -/
structure SatakeParam (n : ℕ) (K : Type*) where
  /-- Unramified Satake eigenvalues `(α_0, …, α_{n-1})`. -/
  alpha : Fin n → K
  /-- Cardinality `q_v` of the local residue field `𝔬_v / 𝔭_v`. -/
  qCard : ℕ
  /-- Chosen square root `q_v^{1/2}` in `K` used to evaluate `δ_B^{1/2}(a_λ)`. -/
  qHalf : K
/-- Integer Borel modulus exponent `∑_{0 ≤ i < j < n} (λ_j - λ_i)` on the diagonal torus. -/
def modulusExp {n : ℕ} (lam : Fin n → ℤ) : ℤ := ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (lam j - lam i)
/-- Full Borel modulus character `δ_B(a_λ) = q_v^{∑_{i < j} (λ_j - λ_i)}`. -/
def deltaFull {n : ℕ} {K : Type*} [Field K] (q : ℕ) (lam : Fin n → ℤ) : K := (q : K) ^ (modulusExp
  lam)
/-- Borel half-modulus character `δ_B^{1/2}(a_λ) = q_{half}^{∑_{i < j} (λ_j - λ_i)}`. -/
def deltaHalf {n : ℕ} {K : Type*} [Field K] (qHalf : K) (lam : Fin n → ℤ) : K := qHalf ^ (modulusExp
  lam)
/-- Local Gindikin–Karpelevich / Casselman–Shalika `c`-factor over `i < j, w(i) > w(j)`. -/
def cFactorCS {n : ℕ} {K : Type*} [Field K] (w : Equiv.Perm (Fin n)) (α : Fin n → K) (q : ℕ) : K :=
  ∏ i : Fin n, ∏ j ∈ (Finset.Ioi i).filter (fun j => w j < w i), (1 - (q : K)⁻¹ * α (w i) * (α (w
  j))⁻¹) / (1 - α (w i) * (α (w j))⁻¹)
/-- Unnormalized Jacquet–Whittaker spherical value `Ω_χ(ϕ_K) = ∏_{i < j} (1 - q⁻¹ α_i α_j⁻¹)`. -/
def whittakerNormCS {n : ℕ} {K : Type*} [Field K] (α : Fin n → K) (q : ℕ) : K := ∏ i : Fin n, ∏ j ∈
  Finset.Ioi i, (1 - (q : K)⁻¹ * α i * (α j)⁻¹)
/-- Full Casselman–Shalika asymptotic Weyl-cell weight combining positive and inverted factors. -/
def gammaCS {n : ℕ} {K : Type*} [Field K] (w : Equiv.Perm (Fin n)) (α : Fin n → K) (q : ℕ) : K := (∏
  i : Fin n, ∏ j ∈ (Finset.Ioi i).filter (fun j => w i < w j), (1 - (q : K)⁻¹ * α (w i) * (α (w
  j))⁻¹) / (1 - α (w j) * (α (w i))⁻¹)) * cFactorCS w (fun i => (α i)⁻¹) q
/-- Unnormalized Casselman–Shalika Weyl-group asymptotic sum. -/
def asymptoticSumCS {n : ℕ} {K : Type*} [Field K] (P : SatakeParam n K) (lam : Fin n → ℤ) : K :=
  deltaHalf P.qHalf lam * ∑ w : Equiv.Perm (Fin n), gammaCS w P.alpha P.qCard * torusMonomial lam
  (weylAct w P.alpha)
theorem modulusExp_linear_add_central {n : ℕ} (m : ℤ) (lam mu : Fin n → ℤ) : modulusExp lam = -∑ i :
    Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) * lam i ∧ modulusExp (lam + mu) = modulusExp lam +
    modulusExp mu ∧ modulusExp (centralShift m lam) = modulusExp lam := by
  refine ⟨?_, ?_, Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [centralShift]
    ring⟩
  · rw [modulusExp]
    have hsplit : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (lam j - lam i)) =
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, lam j) - (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, lam i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_sub_distrib _ _
    have hsecond : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, lam i) =
        ∑ i : Fin n, ((n : ℤ) - 1 - (i.val : ℤ)) * lam i :=
      Finset.sum_congr rfl fun i _ => by
        have hlt := i.isLt
        rw [Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
        exact congrArg (· * _) (by omega)
    have hfirst : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, lam j) = ∑ j : Fin n, (j.val : ℤ) * lam j := by
      rw [sum_Ioi_eq_filter, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hf : Finset.Iio j = Finset.univ.filter (· < j) := Finset.ext fun _ => by simp
      dsimp only
      rw [← Finset.sum_filter, ← hf, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
    rw [hsplit, hfirst, hsecond, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [modulusExp, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
private theorem modulusExp_fin2 (a b : ℤ) : modulusExp ![a, b] = b - a := by
  rw [(modulusExp_linear_add_central 0 ![a, b] 0).1, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
private theorem modulusExp_fin3 (a b c : ℤ) : modulusExp ![a, b, c] = 2 * c - 2 * a := by
  rw [(modulusExp_linear_add_central 0 ![a, b, c] 0).1, Fin.sum_univ_three]
  change -((((3 : ℕ) : ℤ) - 1 - 2 * 0) * a + (((3 : ℕ) : ℤ) - 1 - 2 * 1) * b +
    (((3 : ℕ) : ℤ) - 1 - 2 * 2) * c) = 2 * c - 2 * a
  ring
@[scoped simp] theorem deltaHalf_zero {n : ℕ} {K : Type*} [Field K] (qHalf : K) : deltaHalf qHalf (0
  : Fin n → ℤ) = 1 := by simp [deltaHalf, modulusExp]
theorem deltaHalf_properties {n : ℕ} {K : Type*} [Field K] {qHalf : K} (hqh : qHalf ≠ 0) {q : ℕ}
    (hsq : qHalf ^ 2 = (q : K)) (m : ℤ) (lam mu : Fin n → ℤ) : deltaHalf qHalf lam ≠ 0 ∧ deltaHalf
    qHalf (lam + mu) = deltaHalf qHalf lam * deltaHalf qHalf mu ∧ deltaHalf qHalf (centralShift m
    lam) = deltaHalf qHalf lam ∧ (deltaHalf qHalf lam) ^ 2 = deltaFull q lam := by
  have hexp := modulusExp_linear_add_central m lam mu
  refine ⟨zpow_ne_zero _ hqh, ?_, ?_, ?_⟩
  · rw [deltaHalf, deltaHalf, deltaHalf, hexp.2.1, zpow_add₀ hqh]
  · rw [deltaHalf, deltaHalf, hexp.2.2]
  · rw [deltaHalf, deltaFull, ← hsq, sq, ← mul_zpow, ← sq]
@[scoped simp] theorem cFactorCS_one {n : ℕ} {K : Type*} [Field K] (α : Fin n → K) (q : ℕ) :
    cFactorCS (1 : Equiv.Perm (Fin n)) α q = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hj =>
    False.elim (lt_asymm (Finset.mem_Ioi.mp (Finset.mem_filter.mp hj).1)
      (Finset.mem_filter.mp hj).2)
theorem cFactorCS_swap_and_longest {n : ℕ} {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    {α₂ : Fin 2 → K} (hα₂ : ∀ i : Fin 2, α₂ i ≠ 0) (hdist₂ : α₂ 0 ≠ α₂ 1)
    {α : Fin n → K} (hα : ∀ i : Fin n, α i ≠ 0) (hdist : ∀ i j : Fin n, i ≠ j → α i ≠ α j) :
    cFactorCS (Equiv.swap (0 : Fin 2) 1) α₂ q =
      (1 - (q : K)⁻¹ * α₂ 1 * (α₂ 0)⁻¹) / (1 - α₂ 1 * (α₂ 0)⁻¹) ∧
      gammaCS (longestWeylPerm n) α q = cFactorCS (longestWeylPerm n) (fun i => (α i)⁻¹) q := by
  have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden₂ : 1 - α₂ 1 * (α₂ 0)⁻¹ ≠ 0 := sub_ne_zero.mpr fun heq =>
    hdist₂ ((eq_of_mul_inv_eq_one (by rw [← heq])).symm)
  have hα_prod : (∏ i : Fin n, α i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hα i
  have hdel_ne : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  refine ⟨mul_left_cancel₀ (mul_ne_zero hq_ne (mul_ne_zero (hα₂ 0) hden₂)) ?_,
    mul_left_cancel₀ (mul_ne_zero hα_prod hdel_ne) ?_⟩
  · rw [cFactorCS, Fin.prod_univ_two, show (Finset.Ioi (0 : Fin 2)).filter
        (fun j => Equiv.swap (0 : Fin 2) 1 j < Equiv.swap (0 : Fin 2) 1 0) = {1} by decide,
      show (Finset.Ioi (1 : Fin 2)).filter
        (fun j => Equiv.swap (0 : Fin 2) 1 j < Equiv.swap (0 : Fin 2) 1 1) = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, mul_one]
    rfl
  · rw [gammaCS, show (∏ i : Fin n, ∏ j ∈ (Finset.Ioi i).filter
        (fun j => longestWeylPerm n i < longestWeylPerm n j),
        (1 - (q : K)⁻¹ * α (longestWeylPerm n i) * (α (longestWeylPerm n j))⁻¹) /
          (1 - α (longestWeylPerm n j) * (α (longestWeylPerm n i))⁻¹)) = 1 from
      Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hj => False.elim
        (lt_asymm (Finset.mem_Ioi.mp (Finset.mem_filter.mp hj).1)
          (Fin.rev_lt_rev.mp (Finset.mem_filter.mp hj).2)), one_mul]
theorem whittakerNormCS_ne_zero {n : ℕ} {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) {α :
    Fin n → K} (hα : ∀ i : Fin n, α i ≠ 0) (hreg : ∀ i j : Fin n, i < j → α i ≠ (q : K) * α j) :
    whittakerNormCS α q ≠ 0 := by
  have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [whittakerNormCS]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  intro hzero
  have h1 := (sub_eq_zero.mp hzero).symm
  have hj_ne : α j ≠ 0 := hα j
  field_simp at h1
  exact hreg i j (Finset.mem_Ioi.mp hj) (by linear_combination h1)
theorem asymptoticSumCS_eq_norm_mul_schurWeyl {n : ℕ} {K : Type*} [Field K] (P : SatakeParam n K)
    (lam : Fin n → ℤ) (hα : ∀ i : Fin n, P.alpha i ≠ 0)
    (hdist : ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j) : asymptoticSumCS P lam =
      whittakerNormCS P.alpha P.qCard * (deltaHalf P.qHalf lam * schurWeyl lam P.alpha) := by
  let α := P.alpha
  let q := P.qCard
  let cf (r s : Fin n) : K := 1 - (q : K)⁻¹ * α r * (α s)⁻¹
  have hgamma_cell : ∀ w : Equiv.Perm (Fin n), gammaCS w α q = whittakerNormCS α q /
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - α (w j) * (α (w i))⁻¹)) := fun w => by
    let num (i j : Fin n) : K := if w i < w j then cf (w i) (w j) else cf (w j) (w i)
    let den (i j : Fin n) : K := 1 - α (w j) * (α (w i))⁻¹
    rw [gammaCS, cFactorCS]
    have hinv : (∏ i : Fin n, ∏ j ∈ (Finset.Ioi i).filter (fun j => w j < w i),
        (1 - (q : K)⁻¹ * (α (w i))⁻¹ * ((α (w j))⁻¹)⁻¹) / (1 - (α (w i))⁻¹ * ((α (w j))⁻¹)⁻¹)) =
        ∏ i : Fin n, ∏ j ∈ (Finset.Ioi i).filter (fun j => ¬ w i < w j), num i j / den i j :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr (by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioi, and_congr_right_iff]
        exact fun hij => ⟨not_lt_of_gt, fun hnot =>
          lt_of_le_of_ne (not_lt.mp hnot) (fun heq => hij.ne (w.injective heq.symm))⟩)
        fun j hj => by
          have hnot := (Finset.mem_filter.mp hj).2
          simp only [num, den, cf, hnot, ↓reduceIte, inv_inv]
          ring_nf
    have hpos : (∏ i : Fin n, ∏ j ∈ (Finset.Ioi i).filter (fun j => w i < w j),
        cf (w i) (w j) / den i j) =
        ∏ i : Fin n, ∏ j ∈ (Finset.Ioi i).filter (fun j => w i < w j), num i j / den i j :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
        simp [num, (Finset.mem_filter.mp hj).2]
    rw [hinv, hpos, ← Finset.prod_mul_distrib, show (∏ i : Fin n,
        (∏ j ∈ (Finset.Ioi i).filter (fun j => w i < w j), num i j / den i j) *
          ∏ j ∈ (Finset.Ioi i).filter (fun j => ¬ w i < w j), num i j / den i j) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, num i j / den i j from
      Finset.prod_congr rfl fun i _ => Finset.prod_filter_mul_prod_filter_not _ _ _,
      show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, num i j / den i j) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, num i j) / (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, den i j) by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ => Finset.prod_div_distrib _ _]
    exact congrArg (· / _) (perm_unordered_pair_prod w cf)
  have hdenom : ∀ w : Equiv.Perm (Fin n),
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - α (w j) * (α (w i))⁻¹)) =
        torusMonomial (-weylRho n) (weylAct w α) *
          (((Equiv.Perm.sign w : ℤ) : K) * vandermondeDelta α) := fun w => by
    have hfac : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - α (w j) * (α (w i))⁻¹)) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α (w i))⁻¹) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (weylAct w α i - weylAct w α j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hwi : α (w i) ≠ 0 := hα (w i)
      rw [weylAct, weylAct]
      field_simp
    rw [hfac, ← vandermondeDelta, vandermondeDelta_weylAct]
    refine congrArg (· * _) ?_
    rw [torusMonomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_const, Fin.card_Ioi, inv_pow, ← zpow_natCast, ← zpow_neg, weylAct]
    have hlt := i.isLt
    exact congrArg _ (by simp only [Pi.neg_apply, weylRho]
                         omega)
  have hdel_ne : vandermondeDelta α ≠ 0 := vandermondeDelta_ne_zero hdist
  have hcell : ∀ w : Equiv.Perm (Fin n), gammaCS w α q * torusMonomial lam (weylAct w α) =
      whittakerNormCS α q * ((((Equiv.Perm.sign w : ℤ) : K) *
        torusMonomial (lam + weylRho n) (weylAct w α)) / vandermondeDelta α) := fun w => by
    rw [hgamma_cell w, hdenom w]
    have hw_α : ∀ i : Fin n, weylAct w α i ≠ 0 := fun i => hα (w i)
    have hmon_ne : torusMonomial (-weylRho n) (weylAct w α) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hw_α i)
    have hmc : torusMonomial (lam + weylRho n) (weylAct w α) *
        torusMonomial (-weylRho n) (weylAct w α) = torusMonomial lam (weylAct w α) := by
      rw [← torusMonomial_add (lam + weylRho n) (-weylRho n) hw_α]
      exact congrArg (torusMonomial · _) (funext fun _ => by simp)
    have hden_ne := mul_ne_zero hmon_ne (mul_ne_zero (sign_cast_ne_zero w) hdel_ne)
    rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
    have hd := div_mul_cancel₀ (((Equiv.Perm.sign w : ℤ) : K) *
      torusMonomial (lam + weylRho n) (weylAct w α)) hdel_ne
    linear_combination -whittakerNormCS α q * hmc - whittakerNormCS α q *
      torusMonomial (lam + weylRho n) (weylAct w α) * torusMonomial (-weylRho n) (weylAct w α) *
        (sign_cast_sq (K := K) w) - whittakerNormCS α q *
      torusMonomial (-weylRho n) (weylAct w α) * ((Equiv.Perm.sign w : ℤ) : K) * hd
  rw [asymptoticSumCS, Finset.sum_congr rfl fun w _ => hcell w, ← Finset.mul_sum, ← Finset.sum_div]
  change deltaHalf P.qHalf lam * (whittakerNormCS α q * schurWeyl lam α) = _
  ring
theorem casselman_shalika_weyl_cancelation {n : ℕ} {K : Type*} [Field K] [CharZero K] (P :
    SatakeParam n K) (lam : Fin n → ℤ) (hq : 2 ≤ P.qCard) (hα : ∀ i : Fin n, P.alpha i ≠ 0) (hdist :
    ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j) (hreg : ∀ i j : Fin n, i < j → P.alpha i ≠
    (P.qCard : K) * P.alpha j) : asymptoticSumCS P lam / whittakerNormCS P.alpha P.qCard = deltaHalf
    P.qHalf lam * schurWeyl lam P.alpha := by
  rw [asymptoticSumCS_eq_norm_mul_schurWeyl P lam hα hdist]
  exact mul_div_cancel_left₀ _ (whittakerNormCS_ne_zero hq hα hreg)
theorem casselman_shalika_rank2_and_rank3 {K : Type*} [Field K] [CharZero K] (P₂ : SatakeParam 2 K)
    {a₂ b₂ : ℕ} (hba₂ : b₂ ≤ a₂) (hq₂ : 2 ≤ P₂.qCard) (hα₂ : ∀ i : Fin 2, P₂.alpha i ≠ 0) (hdist₂ :
    P₂.alpha 0 ≠ P₂.alpha 1) (hreg₂ : P₂.alpha 0 ≠ (P₂.qCard : K) * P₂.alpha 1) (P₃ : SatakeParam 3
    K) {a₃ b₃ c₃ : ℕ} (hcb₃ : c₃ ≤ b₃) (hba₃ : b₃ ≤ a₃) (hq₃ : 2 ≤ P₃.qCard) (hα₃ : ∀ i : Fin 3,
    P₃.alpha i ≠ 0) (hdist₃ : ∀ i j : Fin 3, i ≠ j → P₃.alpha i ≠ P₃.alpha j) (hreg₃ : ∀ i j : Fin
    3, i < j → P₃.alpha i ≠ (P₃.qCard : K) * P₃.alpha j) : asymptoticSumCS P₂ ![(a₂ : ℤ), (b₂ : ℤ)]
    / whittakerNormCS P₂.alpha P₂.qCard = deltaHalf P₂.qHalf ![(a₂ : ℤ), (b₂ : ℤ)] * schurPoly2 a₂
    b₂ (P₂.alpha 0) (P₂.alpha 1) ∧ asymptoticSumCS P₃ ![(a₃ : ℤ), (b₃ : ℤ), (c₃ : ℤ)] /
    whittakerNormCS P₃.alpha P₃.qCard = deltaHalf P₃.qHalf ![(a₃ : ℤ), (b₃ : ℤ), (c₃ : ℤ)] *
    schurPoly3 a₃ b₃ c₃ (P₃.alpha 0) (P₃.alpha 1) (P₃.alpha 2) := by
  have hs₂ := (schurPoly2_alternant_and_confluent hba₂ (P₂.alpha 0) (P₂.alpha 1)).2.2.2 hdist₂
  rw [fin2_vec_eq P₂.alpha] at hs₂
  have hs₃ := schurPoly3_eq_schurWeyl hcb₃ hba₃ (hdist₃ 0 1 (by decide))
    (hdist₃ 0 2 (by decide)) (hdist₃ 1 2 (by decide))
  rw [fin3_vec_eq P₃.alpha] at hs₃
  have hc₂ := casselman_shalika_weyl_cancelation P₂ ![(a₂ : ℤ), (b₂ : ℤ)] hq₂ hα₂
    (fin2_dist_of_ne hdist₂) (fin2_reg_of_ne hreg₂)
  exact ⟨by rw [hc₂, hs₂],
    by rw [casselman_shalika_weyl_cancelation P₃ _ hq₃ hα₃ hdist₃ hreg₃, hs₃]⟩
/-! ### 5. Conductor-Zero Unipotent Support Vanishing and Shintani–Casselman–Shalika Formula -/
/-- Unipotent simple-root character kernel over `ZMod q` with generator `zeta` and jump. -/
structure UnipotentRootKernel (q : ℕ) (K : Type*) [CommRing K] where
  /-- Root of unity `ζ ∈ K` generating the conductor-zero additive character on `𝔭_v⁻¹ / 𝔬_v`. -/
  zeta : K
  /-- Explicit additive character `ψ_0 : ZMod q → K`. -/
  addChar : AddChar (ZMod q) K
  /-- Adjacent coweight valuation jump `λ_i - λ_{i+1}`. -/
  coweightJump : ℤ
/-- Additive character `ψ : AddChar (ZMod q) K` sending `x ↦ ζ^{x.val}` from `ζ^q = 1`. -/
def zmodRootAddChar (q : ℕ) [NeZero q] {K : Type*} [CommRing K]
    (ζ : K) (hζ : ζ ^ q = 1) : AddChar (ZMod q) K where
  toFun x := ζ ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hmod : ∀ m : ℕ, ζ ^ (m % q) = ζ ^ m := fun m => by
      conv_rhs => rw [← Nat.div_add_mod m q]
      rw [pow_add, pow_mul, hζ, one_pow, one_mul]
    rw [ZMod.val_add, hmod, pow_add]
/-- Conductor-`m` right-`K_v` / left-`(N, ψ_v)` unipotent translation law on the diagonal torus. -/
def IsConductorEquivariant {n q : ℕ} {K : Type*} [CommRing K] (m : ℤ) (ψ : AddChar (ZMod q) K) (W :
  (Fin n → ℤ) → K) : Prop := ∀ (lam : Fin n → ℤ) (i : Fin n) (hi : i.val + 1 < n), lam i - lam
  ⟨i.val + 1, hi⟩ < m → ∀ x : ZMod q, W lam = ψ x * W lam
/-- Normalized unramified spherical Whittaker function `δ_B^{1/2}(a_λ) s_λ(α)` on dominant `λ`. -/
def sphericalWhittaker {n : ℕ} {K : Type*} [Field K] (P : SatakeParam n K) (lam : Fin n → ℤ) : K :=
  if IsDominantCoweight lam then deltaHalf P.qHalf lam * schurWeyl lam P.alpha else 0
/-- Conductor-`m` staircase-shifted spherical Whittaker function `W^{(m)}(λ) = W_0(λ - m ρ)`. -/
def conductorShiftedWhittaker {n : ℕ} {K : Type*} [Field K] (m : ℤ) (P : SatakeParam n K) (lam : Fin
  n → ℤ) : K := sphericalWhittaker P (fun i => lam i - m * weylRho n i)
/-- First minuscule spherical Hecke operator `(T_1 W)(λ) = ∑_k q^{n - 1 - k} W(λ + ε_k)`. -/
def heckeT1 {n : ℕ} {K : Type*} [Field K] (q : ℕ) (W : (Fin n → ℤ) → K) (lam : Fin n → ℤ) : K := ∑ k
  : Fin n, (q : K) ^ ((n : ℤ) - 1 - (k.val : ℤ)) * W (lam + unitCoweight k)
/-- Tamagawa–Shintani prime-power spherical Hecke operator `(T(ϖ^k) W)(0)` on `GL_2(F_v)`. -/
def heckeSym2Zero {K : Type*} [Field K] (q : ℕ) [NeZero q] (k : ℕ) (ψ : AddChar (ZMod q) K) (W :
  (Fin 2 → ℤ) → K) : K := ∑ p ∈ Finset.antidiagonal k, (if p.2 = 0 then (q : K) ^ p.1 else (q : K) ^
  ((p.1 : ℤ) - 1) * (∑ x : ZMod q, ψ x)) * W ![(p.1 : ℤ), (p.2 : ℤ)]
@[scoped simp] theorem zmodRootAddChar_apply (q : ℕ) [NeZero q] {K : Type*} [CommRing K] (ζ : K) (hζ
  : ζ ^ q = 1) (x : ZMod q) : zmodRootAddChar q ζ hζ x = ζ ^ x.val := rfl
theorem zmodRootAddChar_ne_one_and_sum_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) {K : Type*}
    [CommRing K] [IsDomain K] {ζ : K} (hζ : ζ ^ q = 1) (hne : ζ ≠ 1) :
    zmodRootAddChar q ζ hζ ≠ 1 ∧ (∑ x : ZMod q, zmodRootAddChar q ζ hζ x) = 0 := by
  have hchar_ne : zmodRootAddChar q ζ hζ ≠ 1 := fun heq => hne (by
    have hval1 : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
    simpa [hval1] using congrArg (fun φ : AddChar (ZMod q) K => φ 1) heq)
  exact ⟨hchar_ne, AddChar.sum_eq_zero_of_ne_one hchar_ne⟩
private theorem addChar_exists_ne_one {q : ℕ} {K : Type*} [CommRing K] {ψ : AddChar (ZMod q) K} (hψ
    : ψ ≠ 1) : ∃ x : ZMod q, ψ x ≠ 1 := by
  by_contra hall
  refine hψ ?_
  ext x
  by_contra hne
  exact hall ⟨x, hne⟩
theorem unipotentRootKernel_vanishing {q : ℕ} [NeZero q] {K : Type*} [CommRing K] [IsDomain K] (U :
    UnipotentRootKernel q K) (hψ : U.addChar ≠ 1) (hjump : U.coweightJump < 0) {w : K} (heq : ∀ x :
    ZMod q, U.coweightJump < 0 → w = U.addChar x * w) : (∑ x : ZMod q, U.addChar x) = 0 ∧ w = 0 :=
    by
  obtain ⟨x, hx⟩ := addChar_exists_ne_one hψ
  exact ⟨AddChar.sum_eq_zero_of_ne_one hψ, (mul_eq_zero.mp
    (show (U.addChar x - 1) * w = 0 by linear_combination -(heq x hjump))).resolve_left
    (sub_ne_zero.mpr hx)⟩
theorem conductor_vanishing_of_not_dominant {n q : ℕ} [NeZero q] {K : Type*} [CommRing K] [IsDomain
    K] {ψ : AddChar (ZMod q) K} (hψ : ψ ≠ 1) {W : (Fin n → ℤ) → K} (heq : IsConductorEquivariant 0 ψ
    W) {lam : Fin n → ℤ} (hnd : ¬ IsDominantCoweight lam) : (∑ x : ZMod q, ψ x * W lam) = 0 ∧ W lam
    = 0 := by
  obtain ⟨i, hi, hlt⟩ := exists_adj_lt_of_not_dominant hnd
  obtain ⟨x, hx⟩ := addChar_exists_ne_one hψ
  refine ⟨by rw [← Finset.sum_mul, AddChar.sum_eq_zero_of_ne_one hψ, zero_mul], ?_⟩
  exact (mul_eq_zero.mp (show (ψ x - 1) * W lam = 0 by
    linear_combination -(heq lam i hi (by omega) x))).resolve_left (sub_ne_zero.mpr hx)
theorem shintani_casselman_shalika_formula {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (P : SatakeParam n K) (hq : 2 ≤ P.qCard) (hα : ∀ i : Fin n, P.alpha i ≠ 0)
    (hdist : ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j)
    (hreg : ∀ i j : Fin n, i < j → P.alpha i ≠ (P.qCard : K) * P.alpha j)
    (ψ : AddChar (ZMod P.qCard) K) (m : ℤ) (lam : Fin n → ℤ) :
    IsConductorEquivariant 0 ψ (sphericalWhittaker P) ∧ sphericalWhittaker P 0 = 1 ∧
      sphericalWhittaker P (centralShift m lam) =
        (detSatake P.alpha) ^ m * sphericalWhittaker P lam ∧ (IsDominantCoweight lam →
        sphericalWhittaker P lam = asymptoticSumCS P lam / whittakerNormCS P.alpha P.qCard) := by
  refine ⟨fun mu i hi hdiff _ => ?_,
    by simp [sphericalWhittaker, isDominantCoweight_zero, schurWeyl_zero hdist], ?_, fun hdom => by
      simp [sphericalWhittaker, hdom, casselman_shalika_weyl_cancelation P lam hq hα hdist hreg]⟩
  · have hnd : ¬ IsDominantCoweight mu := fun hdom =>
      not_le_of_gt (sub_neg.mp hdiff) (hdom i ⟨i.val + 1, hi⟩ (Fin.le_def.mpr (Nat.le_succ i.val)))
    simp [sphericalWhittaker, hnd]
  · have hdom_iff := (isDominantCoweight_centralShift_iff m lam).1
    by_cases hdom : IsDominantCoweight lam
    · simp only [sphericalWhittaker, hdom, hdom_iff.mpr hdom, ↓reduceIte]
      rw [deltaHalf, deltaHalf, (modulusExp_linear_add_central m lam 0).2.2,
        schurWeyl_centralShift m lam hα hdist]
      ring
    · simp [sphericalWhittaker, hdom, show ¬ IsDominantCoweight (centralShift m lam) from
        fun hc => hdom (hdom_iff.mp hc)]
theorem sphericalWhittaker_weylAct {n : ℕ} {K : Type*} [Field K] (P : SatakeParam n K)
    (hdist : ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j)
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℤ) :
    sphericalWhittaker { P with alpha := weylAct σ P.alpha } lam = sphericalWhittaker P lam := by
  rw [sphericalWhittaker, sphericalWhittaker, schurWeyl_weylAct lam σ hdist]
theorem heckeT1_sphericalWhittaker {n : ℕ} {K : Type*} [Field K] [CharZero K] (hn : 1 ≤ n)
    (P : SatakeParam n K) (hqh : P.qHalf ≠ 0) (hsq : P.qHalf ^ 2 = (P.qCard : K))
    (hα : ∀ i : Fin n, P.alpha i ≠ 0) (hdist : ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j)
    {lam : Fin n → ℤ} (hdom : IsDominantCoweight lam) :
    heckeT1 P.qCard (sphericalWhittaker P) lam =
      P.qHalf ^ (n - 1) * elemSym1 P.alpha * sphericalWhittaker P lam := by
  simp only [heckeT1, sphericalWhittaker, hdom, ↓reduceIte]
  have hfilt : (∑ k : Fin n, (P.qCard : K) ^ ((n : ℤ) - 1 - (k.val : ℤ)) *
      if IsDominantCoweight (lam + unitCoweight k) then
        deltaHalf P.qHalf (lam + unitCoweight k) *
          schurWeyl (lam + unitCoweight k) P.alpha else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => IsDominantCoweight (lam + unitCoweight k)),
        (P.qHalf ^ (n - 1) * deltaHalf P.qHalf lam) *
          schurWeyl (lam + unitCoweight k) P.alpha := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hdel_add := (deltaHalf_properties hqh hsq 0 lam (unitCoweight k)).2.1
      have hunit_exp : modulusExp (unitCoweight k) = 2 * (k.val : ℤ) - ((n : ℤ) - 1) := by
        rw [(modulusExp_linear_add_central 0 (unitCoweight k) 0).1]
        simp only [unitCoweight, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
      have hqpow : (P.qCard : K) ^ ((n : ℤ) - 1 - (k.val : ℤ)) *
          deltaHalf P.qHalf (unitCoweight k) = P.qHalf ^ (n - 1) := by
        rw [← hsq, deltaHalf, hunit_exp, ← zpow_natCast P.qHalf 2, ← zpow_mul, ← zpow_add₀ hqh,
          ← zpow_natCast P.qHalf (n - 1)]
        exact congrArg (P.qHalf ^ ·) (by omega)
      rw [hdel_add]
      linear_combination deltaHalf P.qHalf lam * schurWeyl (lam + unitCoweight k) P.alpha * hqpow
    · ring
  rw [hfilt, ← Finset.mul_sum, ← pieri_schurWeyl_elemSym1 hdom hα hdist]
  ring
theorem shintani_primePower_hecke_zero {K : Type*} [Field K] (P₂ : SatakeParam 2 K)
    [NeZero P₂.qCard] (k : ℕ) (hqh₂ : P₂.qHalf ≠ 0) (hsq₂ : P₂.qHalf ^ 2 = (P₂.qCard : K))
    (hdist₂ : P₂.alpha 0 ≠ P₂.alpha 1) {ψ : AddChar (ZMod P₂.qCard) K} (hψ : ψ ≠ 1)
    (P₃ : SatakeParam 3 K) (hqh₃ : P₃.qHalf ≠ 0) (hsq₃ : P₃.qHalf ^ 2 = (P₃.qCard : K))
    (hdist₃ : ∀ i j : Fin 3, i ≠ j → P₃.alpha i ≠ P₃.alpha j) :
    heckeSym2Zero P₂.qCard k ψ (sphericalWhittaker P₂) =
        P₂.qHalf ^ k * completeHomog2 k (P₂.alpha 0) (P₂.alpha 1) ∧
      (P₃.qCard : K) ^ (2 * k) * sphericalWhittaker P₃ ![(k : ℤ), 0, 0] =
        P₃.qHalf ^ (2 * k) * completeHomog3 k (P₃.alpha 0) (P₃.alpha 1) (P₃.alpha 2) := by
  refine ⟨?_, ?_⟩
  · have hsum_zero : (∑ x : ZMod P₂.qCard, ψ x) = 0 := AddChar.sum_eq_zero_of_ne_one hψ
    rw [heckeSym2Zero, ← Finset.add_sum_erase _ _ (by simp : (k, 0) ∈ Finset.antidiagonal k)]
    have hrest : (∑ p ∈ (Finset.antidiagonal k).erase (k, 0), (if p.2 = 0 then (P₂.qCard : K) ^ p.1
        else (P₂.qCard : K) ^ ((p.1 : ℤ) - 1) * (∑ x : ZMod P₂.qCard, ψ x)) *
          sphericalWhittaker P₂ ![(p.1 : ℤ), (p.2 : ℤ)]) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have hp_sum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
        have hp2_ne : p.2 ≠ 0 := fun hz => Finset.ne_of_mem_erase hp (Prod.ext (by omega) hz)
        simp [hp2_ne, hsum_zero]
    have hdom_k0 : IsDominantCoweight ![(k : ℤ), (0 : ℤ)] :=
      (isDominantCoweight_iff_adj _).mpr fun i hi => by
        fin_cases i
        · change (0 : ℤ) ≤ (k : ℤ)
          omega
        · exact False.elim (Nat.not_lt_of_ge (by decide : 2 ≤ (1 : Fin 2).val + 1) hi)
    have hschur := (schurPoly2_alternant_and_confluent (Nat.zero_le k)
      (P₂.alpha 0) (P₂.alpha 1)).2.2.2 hdist₂
    rw [fin2_vec_eq P₂.alpha, Nat.cast_zero] at hschur
    rw [hrest, add_zero]
    dsimp only
    rw [Nat.cast_zero]
    simp only [↓reduceIte, sphericalWhittaker, hdom_k0, ← hschur, schurPoly2, Nat.zero_le,
      Nat.sub_zero, pow_zero, one_mul]
    rw [deltaHalf, modulusExp_fin2, zero_sub, ← hsq₂, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [← zpow_natCast (P₂.qHalf ^ 2) k, ← zpow_natCast P₂.qHalf 2, ← zpow_mul, ← zpow_add₀ hqh₂,
      ← zpow_natCast P₂.qHalf k]
    exact congrArg (P₂.qHalf ^ ·) (by omega)
  · have hdom_k00 : IsDominantCoweight ![(k : ℤ), 0, 0] :=
      (isDominantCoweight_iff_adj _).mpr fun i hi => by
        fin_cases i
        · change (0 : ℤ) ≤ (k : ℤ)
          omega
        · exact le_rfl
        · exact False.elim (Nat.not_lt_of_ge (by decide : 3 ≤ (2 : Fin 3).val + 1) hi)
    have hs3 := schurPoly3_eq_schurWeyl (le_refl 0) (Nat.zero_le k)
      (hdist₃ 0 1 (by decide)) (hdist₃ 0 2 (by decide)) (hdist₃ 1 2 (by decide))
    rw [fin3_vec_eq P₃.alpha, Nat.cast_zero] at hs3
    have hschur3 : schurWeyl ![(k : ℤ), 0, 0] P₃.alpha =
        completeHomog3 k (P₃.alpha 0) (P₃.alpha 1) (P₃.alpha 2) :=
      hs3.symm.trans (schurPoly3_top k (P₃.alpha 0) (P₃.alpha 1) (P₃.alpha 2))
    simp only [sphericalWhittaker, hdom_k00, ↓reduceIte]
    rw [hschur3, deltaHalf, modulusExp_fin3, mul_zero, zero_sub, ← hsq₃, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [← zpow_natCast (P₃.qHalf ^ 2) (2 * k), ← zpow_natCast P₃.qHalf 2, ← zpow_mul,
      ← zpow_add₀ hqh₃, ← zpow_natCast P₃.qHalf (2 * k)]
    congr 1
    push_cast
    ring
/-! ### 6. Sharpness Theorems, Conductor Shifts, Steinberg Specialization, and Ground Profiles -/
theorem sharpness_nonDominant_vanishing {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] (P : SatakeParam
    n K) (hdist : ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j) : ¬ IsDominantCoweight (fun i : Fin
    n => -2 * weylRho n i) ∧ sphericalWhittaker P (fun i : Fin n => -2 * weylRho n i) = 0 ∧
    schurWeyl (fun i : Fin n => -2 * weylRho n i) P.alpha ≠ 0 := by
  have hnd : ¬ IsDominantCoweight (fun i : Fin n => -2 * weylRho n i) := fun hdom => by
    have hle := hdom ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.le_def.mpr (Nat.zero_le 1))
    change -2 * ((n : ℤ) - 1 - ((1 : ℕ) : ℤ)) ≤ -2 * ((n : ℤ) - 1 - ((0 : ℕ) : ℤ)) at hle
    omega
  refine ⟨hnd, by simp only [sphericalWhittaker, hnd, ↓reduceIte], ?_⟩
  have hsum_rho : (fun i : Fin n => -2 * weylRho n i) + weylRho n = -weylRho n :=
    funext fun i => by
      change -2 * weylRho n i + weylRho n i = -(weylRho n i)
      ring
  have halt_inv : weylAlternant (-weylRho n) P.alpha =
      vandermondeDelta (fun i : Fin n => (P.alpha i)⁻¹) := by
    rw [← weylAlternant_weylRho (fun i : Fin n => (P.alpha i)⁻¹), weylAlternant, weylAlternant]
    refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [Pi.neg_apply, zpow_neg, ← inv_zpow]
    rfl
  rw [schurWeyl, hsum_rho, halt_inv]
  exact div_ne_zero (vandermondeDelta_ne_zero fun i j hij heq => hdist i j hij (inv_injective heq))
    (vandermondeDelta_ne_zero hdist)
theorem isConductorEquivariant_shifted {n q : ℕ} {K : Type*} [Field K] (m : ℤ)
    (P : SatakeParam n K) (ψ : AddChar (ZMod q) K) :
    IsConductorEquivariant m ψ (conductorShiftedWhittaker m P) := fun lam i hi hlt _ => by
  have hnd : ¬ IsDominantCoweight (fun k => lam k - m * weylRho n k) := fun hdom => by
    have hle := hdom i ⟨i.val + 1, hi⟩ (Fin.le_def.mpr (Nat.le_succ i.val))
    have hr : m * weylRho n i - m * weylRho n ⟨i.val + 1, hi⟩ = m := by
      simp only [weylRho]
      push_cast
      ring
    linarith
  simp only [conductorShiftedWhittaker, sphericalWhittaker, hnd, ↓reduceIte, mul_zero]
theorem sharpness_conductorShift_support {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] {m : ℤ}
    (hm : m ≠ 0) (P : SatakeParam n K) (hdist : ∀ i j : Fin n, i ≠ j → P.alpha i ≠ P.alpha j)
    {q : ℕ} (ψ : AddChar (ZMod q) K) :
    IsConductorEquivariant m ψ (conductorShiftedWhittaker m P) ∧
      conductorShiftedWhittaker m P (fun i => m * weylRho n i) = 1 ∧
      ∃ (lam : Fin n → ℤ), conductorShiftedWhittaker m P lam ≠ sphericalWhittaker P lam := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hstep01 : weylRho n i0 - weylRho n i1 = 1 := by
    change ((n : ℤ) - 1 - 0) - ((n : ℤ) - 1 - 1) = 1
    ring
  have htop : conductorShiftedWhittaker m P (fun i => m * weylRho n i) = 1 := by
    rw [conductorShiftedWhittaker, show (fun i : Fin n => m * weylRho n i - m * weylRho n i) = 0
      from funext fun _ => sub_self _]
    simp [sphericalWhittaker, isDominantCoweight_zero, schurWeyl_zero hdist]
  refine ⟨isConductorEquivariant_shifted m P ψ, htop, ?_⟩
  · rcases lt_or_gt_of_ne hm with hneg | hpos
    · refine ⟨fun i => m * weylRho n i, ?_⟩
      have hnd : ¬ IsDominantCoweight (fun i : Fin n => m * weylRho n i) := fun hdom => by
        have hle := hdom i0 i1 (Fin.le_def.mpr (Nat.zero_le 1))
        have hr : m * weylRho n i0 - m * weylRho n i1 = m := by linear_combination m * hstep01
        linarith
      rw [htop]
      simp only [sphericalWhittaker, hnd, ↓reduceIte]
      exact one_ne_zero
    · refine ⟨0, ?_⟩
      have hnd : ¬ IsDominantCoweight (fun i : Fin n => (0 : Fin n → ℤ) i - m * weylRho n i) :=
        fun hdom => by
          have hle := hdom i0 i1 (Fin.le_def.mpr (Nat.zero_le 1))
          have hr : ((0 : Fin n → ℤ) i1 - m * weylRho n i1) -
              ((0 : Fin n → ℤ) i0 - m * weylRho n i0) = m := by
            simp only [Pi.zero_apply]
            linear_combination m * hstep01
          linarith
      rw [conductorShiftedWhittaker]
      simp only [sphericalWhittaker, hnd, isDominantCoweight_zero, ↓reduceIte, deltaHalf_zero,
        schurWeyl_zero hdist, one_mul]
      exact zero_ne_one
theorem sharpness_steinberg_degeneration {n : ℕ} {K : Type*} [Field K] [CharZero K] (P : SatakeParam
    n K) {q : ℕ} {qHalf : K} (hqh : qHalf ≠ 0) (hsq : qHalf ^ 2 = (q : K)) (hα : ∀ r : Fin n,
    P.alpha r ≠ 0) (hdist : ∀ r s : Fin n, r ≠ s → P.alpha r ≠ P.alpha s) {i : Fin n} (hi : i.val +
    1 < n) (hstein : P.alpha i = (P.qCard : K) * P.alpha ⟨i.val + 1, hi⟩) (hqP : 2 ≤ P.qCard) (lam :
    Fin n → ℤ) {a b : ℕ} (hba : b ≤ a) : whittakerNormCS P.alpha P.qCard = 0 ∧ asymptoticSumCS P lam
    = 0 ∧ deltaHalf qHalf ![(a : ℤ), (b : ℤ)] * schurPoly2 a b qHalf qHalf⁻¹ = ∑ k ∈ Finset.range (a
    - b + 1), ((q : K)⁻¹) ^ k := by
  have hnorm_zero : whittakerNormCS P.alpha P.qCard = 0 := by
    rw [whittakerNormCS]
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr
      (show i < (⟨i.val + 1, hi⟩ : Fin n) from Fin.lt_def.mpr (Nat.lt_succ_self i.val))) ?_)
    have hq_ne : (P.qCard : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj_ne : P.alpha ⟨i.val + 1, hi⟩ ≠ 0 := hα ⟨i.val + 1, hi⟩
    change 1 - (P.qCard : K)⁻¹ * P.alpha i * (P.alpha ⟨i.val + 1, hi⟩)⁻¹ = 0
    rw [hstein]
    field_simp
    ring
  refine ⟨hnorm_zero, by rw [asymptoticSumCS_eq_norm_mul_schurWeyl P lam hα hdist, hnorm_zero,
                            zero_mul], ?_⟩
  simp only [schurPoly2, hba, ↓reduceIte, mul_inv_cancel₀ hqh, one_pow, one_mul]
  rw [deltaHalf, modulusExp_fin2, show (b : ℤ) - (a : ℤ) = -((a - b : ℕ) : ℤ) by omega]
  have hgeom : ∀ d : ℕ, qHalf ^ (-(d : ℤ)) * completeHomog2 d qHalf qHalf⁻¹ =
      ∑ k ∈ Finset.range (d + 1), ((q : K)⁻¹) ^ k := fun d => by
    induction d with
    | zero => simp [completeHomog2_zero]
    | succ m ih =>
      rw [completeHomog2_succ, mul_add, Finset.sum_range_succ,
        show qHalf ^ (-(((m + 1 : ℕ) : ℤ))) * (qHalf⁻¹) ^ (m + 1) = ((q : K)⁻¹) ^ (m + 1) by
          rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, ← mul_inv, ← sq, hsq],
        ← mul_assoc, ← zpow_add_one₀ hqh, show (-(((m + 1 : ℕ) : ℤ))) + 1 = -(m : ℤ) by omega, ih,
        add_comm]
  exact hgeom (a - b)
/-! ### Closed Rational and Finite-Characteristic Ground Realizations -/
/-- Closed rational `GL_2` Satake parameter at `q = 4` (`q_{half} = 2`, `α = (3, 5)`). -/
def satakeParamGL2Q4 : SatakeParam 2 ℚ := { alpha := ![3, 5], qCard := 4, qHalf := 2 }
/-- Closed rational `GL_2` Satake parameter at `q = 9` (`q_{half} = 3`, `α = (2, 7)`). -/
def satakeParamGL2Q9 : SatakeParam 2 ℚ := { alpha := ![2, 7], qCard := 9, qHalf := 3 }
/-- Closed rational `GL_3` Satake parameter at `q = 25` (`q_{half} = 5`, `α = (2, 3, 5)`). -/
def satakeParamGL3Q25 : SatakeParam 3 ℚ := { alpha := ![2, 3, 5], qCard := 25, qHalf := 5 }
/-- Closed mod-`p` unipotent root kernel for `ZMod 3` valued in `ZMod 7` (`2^3 = 1`). -/
def unipotentKernelZMod3 : UnipotentRootKernel 3 (ZMod 7) :=
  { zeta := 2, addChar := zmodRootAddChar 3 (2 : ZMod 7) (by decide), coweightJump := -1 }
/-- Closed mod-`p` unipotent root kernel for `ZMod 5` valued in `ZMod 11` (`3^5 = 1`). -/
def unipotentKernelZMod5 : UnipotentRootKernel 5 (ZMod 11) :=
  { zeta := 3, addChar := zmodRootAddChar 5 (3 : ZMod 11) (by decide), coweightJump := -2 }
/-- Closed mod-`p` unipotent root kernel for `ZMod 7` valued in `ZMod 29` (`16^7 = 1`). -/
def unipotentKernelZMod7 : UnipotentRootKernel 7 (ZMod 29) :=
  { zeta := 16, addChar := zmodRootAddChar 7 (16 : ZMod 29) (by decide), coweightJump := -3 }
theorem satakeParamGL2Q4_profile : satakeParamGL2Q4.qHalf ^ 2 = (satakeParamGL2Q4.qCard : ℚ) ∧
    sphericalWhittaker satakeParamGL2Q4 ![2, 0] = 49 / 4 ∧ sphericalWhittaker satakeParamGL2Q4 ![0,
    2] = 0 ∧ heckeT1 satakeParamGL2Q4.qCard (sphericalWhittaker satakeParamGL2Q4) ![1, 0] =
    satakeParamGL2Q4.qHalf * elemSym1 satakeParamGL2Q4.alpha * sphericalWhittaker satakeParamGL2Q4
    ![1, 0] := by
  refine ⟨by norm_num [satakeParamGL2Q4], ?_,
    by simp [sphericalWhittaker, (by decide : ¬ IsDominantCoweight (![0, 2] : Fin 2 → ℤ))], ?_⟩
  · simp only [sphericalWhittaker, (by decide : IsDominantCoweight ![(2 : ℤ), 0]), ↓reduceIte]
    have hschur : schurPoly2 2 0 3 5 = schurWeyl ![2, 0] satakeParamGL2Q4.alpha :=
      (schurPoly2_alternant_and_confluent (by omega : 0 ≤ 2) (3 : ℚ) 5).2.2.2 (by norm_num)
    rw [← hschur, deltaHalf, modulusExp_fin2]
    simp only [satakeParamGL2Q4, schurPoly2, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero,
      one_mul, completeHomog2_succ 1, completeHomog2_succ 0, completeHomog2_zero]
    norm_num
  · simpa using heckeT1_sphericalWhittaker (by omega) satakeParamGL2Q4
      (by norm_num [satakeParamGL2Q4]) (by norm_num [satakeParamGL2Q4]) (by decide) (by decide)
      (by decide)
theorem satakeParamGL2Q9_profile : satakeParamGL2Q9.qHalf ^ 2 = (satakeParamGL2Q9.qCard : ℚ) ∧
    sphericalWhittaker satakeParamGL2Q9 ![2, 1] = 42 ∧ asymptoticSumCS satakeParamGL2Q9 ![1, 0] /
    whittakerNormCS satakeParamGL2Q9.alpha satakeParamGL2Q9.qCard = 3 ∧
    conductorShiftedWhittaker 1 satakeParamGL2Q9 ![1, 0] = 1 := by
  refine ⟨by norm_num [satakeParamGL2Q9], ?_, ?_, ?_⟩
  · simp only [sphericalWhittaker, (by decide : IsDominantCoweight ![(2 : ℤ), 1]), ↓reduceIte]
    have hschur : schurPoly2 2 1 2 7 = schurWeyl ![2, 1] satakeParamGL2Q9.alpha :=
      (schurPoly2_alternant_and_confluent (by omega : 1 ≤ 2) (2 : ℚ) 7).2.2.2 (by norm_num)
    rw [← hschur, deltaHalf, modulusExp_fin2]
    simp only [satakeParamGL2Q9, schurPoly2, show 1 ≤ 2 by omega, ↓reduceIte,
      show 2 - 1 = 1 by rfl, pow_one, completeHomog2_succ 0, completeHomog2_zero]
    norm_num
  · rw [casselman_shalika_weyl_cancelation satakeParamGL2Q9 ![1, 0] (by decide) (by decide)
      (by decide) (fin2_reg_of_ne (by norm_num [satakeParamGL2Q9]))]
    have hschur : schurPoly2 1 0 2 7 = schurWeyl ![1, 0] satakeParamGL2Q9.alpha :=
      (schurPoly2_alternant_and_confluent (by omega : 0 ≤ 1) (2 : ℚ) 7).2.2.2 (by norm_num)
    rw [← hschur, deltaHalf, modulusExp_fin2]
    simp only [satakeParamGL2Q9, schurPoly2, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero,
      one_mul, completeHomog2_succ 0, completeHomog2_zero]
    norm_num
  · exact (sharpness_conductorShift_support (by omega) one_ne_zero satakeParamGL2Q9 (by decide)
      (1 : AddChar (ZMod 9) ℚ)).2.1
theorem satakeParamGL3Q25_profile : satakeParamGL3Q25.qHalf ^ 2 = (satakeParamGL3Q25.qCard : ℚ) ∧
    sphericalWhittaker satakeParamGL3Q25 ![1, 0, 0] = 2 / 5 ∧ sphericalWhittaker satakeParamGL3Q25
    ![2, 1, 0] = 56 / 125 ∧ heckeT1 satakeParamGL3Q25.qCard (sphericalWhittaker satakeParamGL3Q25)
    ![1, 0, 0] = satakeParamGL3Q25.qHalf ^ 2 * elemSym1 satakeParamGL3Q25.alpha * sphericalWhittaker
    satakeParamGL3Q25 ![1, 0, 0] := by
  have hdom100 : IsDominantCoweight (![1, 0, 0] : Fin 3 → ℤ) := by decide
  refine ⟨by norm_num [satakeParamGL3Q25], ?_, ?_, ?_⟩
  · simp only [sphericalWhittaker, hdom100, ↓reduceIte]
    have hschur : schurPoly3 1 0 0 2 3 5 = schurWeyl ![1, 0, 0] satakeParamGL3Q25.alpha :=
      schurPoly3_eq_schurWeyl (le_refl 0) (by omega) (by norm_num) (by norm_num) (by norm_num)
    rw [← hschur, schurPoly3_top, completeHomog3_succ 0, completeHomog2_succ 0,
      completeHomog3_zero, completeHomog2_zero, deltaHalf, modulusExp_fin3]
    norm_num [satakeParamGL3Q25]
  · simp only [sphericalWhittaker, (by decide : IsDominantCoweight (![2, 1, 0] : Fin 3 → ℤ)),
      ↓reduceIte]
    have hschur : schurPoly3 2 1 0 2 3 5 = schurWeyl ![2, 1, 0] satakeParamGL3Q25.alpha :=
      schurPoly3_eq_schurWeyl (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    rw [← hschur, deltaHalf, modulusExp_fin3, (schurPoly3_elemSym_and_pieri (le_refl 0) (le_refl 0)
      (2 : ℚ) 3 5).1]
    norm_num [satakeParamGL3Q25]
  · simpa using heckeT1_sphericalWhittaker (by omega) satakeParamGL3Q25
      (by norm_num [satakeParamGL3Q25]) (by norm_num [satakeParamGL3Q25]) (by decide) (by decide)
      hdom100
theorem unipotentKernelZMod3_profile :
    (unipotentKernelZMod3).zeta ^ 3 = 1 ∧ (unipotentKernelZMod3).zeta ≠ 1 ∧
      (unipotentKernelZMod3).coweightJump < 0 ∧
      (∑ x : ZMod 3, (unipotentKernelZMod3).addChar x) = 0 := by decide
theorem unipotentKernelZMod5_profile :
    (unipotentKernelZMod5).zeta ^ 5 = 1 ∧ (unipotentKernelZMod5).zeta ≠ 1 ∧
      (unipotentKernelZMod5).coweightJump < 0 ∧
      (∑ x : ZMod 5, (unipotentKernelZMod5).addChar x) = 0 := by decide
theorem unipotentKernelZMod7_profile :
    (unipotentKernelZMod7).zeta ^ 7 = 1 ∧ (unipotentKernelZMod7).zeta ≠ 1 ∧
      (unipotentKernelZMod7).coweightJump < 0 ∧
      (∑ x : ZMod 7, (unipotentKernelZMod7).addChar x) = 0 := by decide
end RepresentationTheory.PAdicGroups.CasselmanShalikaW
