module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Cycle Traces and Taylor–Rouquier Symmetric Multilinear Traces

This file develops the characteristic-free combinatorial theory of Taylor–Rouquier symmetric
multilinear traces `S_m(T)` attached to an `A`-linear map `T : R →ₗ[A] A` on an associative
unital `A`-algebra `R`.

## Main Definitions

* `PolynomialLaw.cycleTrace`: for a linear map `T : R →ₗ[A] A` and permutation
  `σ : Equiv.Perm (Fin m)`, the product over orbit-minimal indices of `T` applied to the
  ordered cyclic product along each orbit of `σ`.
* `PolynomialLaw.symmTrace`: the signed sum `S_m(T)(x) = ∑ σ, sgn(σ) * cycleTrace T σ x`.
* `PolynomialLaw.symmTraceMultilinearMap`: `symmTrace T m` packaged as an `A`-multilinear map.
* `PolynomialLaw.baseChangeTrace`: scalar extension `S ⊗[A] R →ₗ[S] S` of `T : R →ₗ[A] A`.

## Main Results

* `PolynomialLaw.symmTrace_zero`, `PolynomialLaw.symmTrace_one`, `PolynomialLaw.symmTrace_two`:
  low-degree evaluations of `S_m(T)`.
* `PolynomialLaw.symmTrace_succ`: the Taylor–Rouquier recursion expressing `S_{m+1}(T)` in
  terms of `S_m(T)`.
* `PolynomialLaw.symmTrace_comp_equiv`: full `S_m`-symmetry of `symmTrace T m` when `T` is
  central (`T (a * b) = T (b * a)`).
* `PolynomialLaw.symmTrace_map` and `PolynomialLaw.symmTrace_baseChange`: functoriality along
  intertwining ring homomorphisms and compatibility with arbitrary scalar extension `A → S`.
* `PolynomialLaw.exists_nontrivial_symmTrace_fin_two_int`: concrete non-vacuity witness on
  `M_2(ℤ)` verifying `S_2(tr)(M, M) = -2` and `S_3(tr)(M, M, M) = 0`.
-/

open scoped TensorProduct
open TensorProduct

namespace PolynomialLaw

public noncomputable section

universe u v w

/-! ### Cycle Trace and Taylor–Rouquier Symmetric Multilinear Trace -/

section CycleAndSymmTrace

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R]

/-- The cycle trace of a linear map `T : R →ₗ[A] A` along a permutation `σ : Equiv.Perm (Fin m)`
evaluated on `x : Fin m → R`: the product over orbit-minimal indices `i` of `T` applied to the
ordered product of `x ((σ ^ j) i)` for `0 ≤ j < minimalPeriod σ i`. -/
def cycleTrace (T : R →ₗ[A] A) {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → R) : A :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ∀ k : ℕ, k < m → i ≤ (σ ^ k) i),
    T (((List.range (Function.minimalPeriod σ i)).map fun j ↦ x ((σ ^ j) i)).prod)

theorem cycleTrace_def (T : R →ₗ[A] A) {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → R) :
    cycleTrace T σ x =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ∀ k : ℕ, k < m → i ≤ (σ ^ k) i),
        T (((List.range (Function.minimalPeriod σ i)).map fun j ↦ x ((σ ^ j) i)).prod) := by rfl

/-- The `m`-th Taylor–Rouquier symmetric multilinear trace `S_m(T)(x)`. -/
def symmTrace (T : R →ₗ[A] A) (m : ℕ) (x : Fin m → R) : A :=
  ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : A) * cycleTrace T σ x

theorem symmTrace_def (T : R →ₗ[A] A) (m : ℕ) (x : Fin m → R) :
    symmTrace T m x =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : A) * cycleTrace T σ x := by rfl

/-! #### Elementary Permutation and Orbit Helpers -/

private lemma perm_pow_apply {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (i : α) :
    (σ ^ k) i = σ^[k] i := by rw [Equiv.Perm.coe_pow]

private lemma perm_minimalPeriod_pos {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    0 < Function.minimalPeriod σ i :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf σ, orderOf_pos σ, by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← perm_pow_apply, pow_orderOf_eq_one]; rfl⟩

private lemma perm_pow_minimalPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (σ ^ Function.minimalPeriod σ i) i = i := by
  rw [perm_pow_apply]; exact Function.iterate_minimalPeriod

private lemma perm_pow_mod_minimalPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (k : ℕ) :
    (σ ^ k) i = (σ ^ (k % Function.minimalPeriod σ i)) i := by
  rw [perm_pow_apply, perm_pow_apply]
  exact (Function.iterate_mod_minimalPeriod_eq (f := σ) (x := i) (n := k)).symm

private lemma perm_pow_injOn_minimalPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m)
    {a b : ℕ} (ha : a < Function.minimalPeriod σ i) (hb : b < Function.minimalPeriod σ i)
    (h : (σ ^ a) i = (σ ^ b) i) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (le_of_not_ge hab)).symm
  by_contra hne
  have hper : Function.IsPeriodicPt σ (b - a) i := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← perm_pow_apply]
    exact (σ ^ a).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, h])
  have hle := hper.minimalPeriod_le (Nat.sub_pos_of_lt (lt_of_le_of_ne hab hne))
  omega

private lemma perm_minimalPeriod_le {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    Function.minimalPeriod σ i ≤ m := by
  let f : Fin (Function.minimalPeriod σ i) → Fin m := fun j ↦ (σ ^ j.val) i
  have hinj : Function.Injective f := fun j₁ j₂ hj ↦
    Fin.ext (perm_pow_injOn_minimalPeriod σ i j₁.isLt j₂.isLt hj)
  simpa using Fintype.card_le_of_injective f hinj

private lemma isOrbitMin_iff_forall {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (∀ k : ℕ, k < m → i ≤ (σ ^ k) i) ↔ (∀ k : ℕ, i ≤ (σ ^ k) i) :=
  ⟨fun h k ↦ by
    rw [perm_pow_mod_minimalPeriod]
    exact h _ (lt_of_lt_of_le (Nat.mod_lt k (perm_minimalPeriod_pos σ i))
      (perm_minimalPeriod_le σ i)),
   fun h k _ ↦ h k⟩

private lemma minimalPeriod_eq_of_eq_pow_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m)
    {p : ℕ} (hp : 0 < p) (hper : (σ ^ p) i = i)
    (hinj : ∀ a b, a < p → b < p → (σ ^ a) i = (σ ^ b) i → a = b) :
    Function.minimalPeriod σ i = p := by
  have h1 : Function.IsPeriodicPt σ p i := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← perm_pow_apply]; exact hper
  have hle : Function.minimalPeriod σ i ≤ p := h1.minimalPeriod_le hp
  by_contra hne
  exact Nat.ne_of_gt (perm_minimalPeriod_pos σ i)
    (hinj _ 0 (lt_of_le_of_ne hle hne) hp (by simpa using perm_pow_minimalPeriod σ i))

private def permLift {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (τ.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp

@[simp] private lemma permLift_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    permLift τ (Fin.last m) = Fin.last m := by simp [permLift]

@[simp] private lemma permLift_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    permLift τ i.castSucc = (τ i).castSucc := by simp [permLift]

@[simp] private lemma permLift_symm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (permLift τ).symm = permLift τ.symm := rfl

private lemma permLift_one {m : ℕ} : permLift (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private lemma permLift_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    permLift (τ₁ * τ₂) = permLift τ₁ * permLift τ₂ := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private lemma permLift_pow {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : ℕ) :
    permLift (τ ^ k) = (permLift τ) ^ k := by
  induction k with
  | zero => exact permLift_one
  | succ k ih => rw [pow_succ, pow_succ, permLift_mul, ih]

private lemma sign_permLift {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (permLift τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => rw [permLift_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    have hsw : permLift (Equiv.swap x y) = Equiv.swap x.castSucc y.castSucc := by
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last x).symm
          (Fin.castSucc_ne_last y).symm]
      · intro j
        by_cases h1 : j = x
        · subst h1; simp
        · by_cases h2 : j = y
          · subst h2; simp
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Fin.castSucc_injective m h))
                (fun h ↦ h2 (Fin.castSucc_injective m h))]
    rw [permLift_mul, hsw, map_mul, map_mul, ih, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (fun h ↦ hxy (Fin.castSucc_injective m h))]

private def permRestrictLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (h : σ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun i := (σ i.castSucc).castPred fun hlast ↦
    Fin.castSucc_ne_last i (σ.injective (hlast.trans h.symm))
  invFun i := (σ.symm i.castSucc).castPred fun hlast ↦
    Fin.castSucc_ne_last i (σ.symm.injective
      (hlast.trans ((Equiv.symm_apply_eq σ).mpr h.symm).symm))
  left_inv i := Fin.castSucc_injective m (by simp [Fin.castSucc_castPred])
  right_inv i := Fin.castSucc_injective m (by simp [Fin.castSucc_castPred])

private lemma permLift_permRestrictLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (h : σ (Fin.last m) = Fin.last m) : permLift (permRestrictLast σ h) = σ := by
  ext i; refine Fin.lastCases (by simp [h]) (fun j ↦ by simp [permRestrictLast]) i

private lemma permRestrictLast_permLift {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    permRestrictLast (permLift τ) (permLift_last τ) = τ := by
  ext i; simp [permRestrictLast]

private def permDecompEquiv (m : ℕ) :
    Option (Fin m) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := match p.1 with
    | none => permLift p.2
    | some k => permLift p.2 * Equiv.swap k.castSucc (Fin.last m)
  invFun σ :=
    if h : σ.symm (Fin.last m) = Fin.last m then
      (none, permRestrictLast σ ((Equiv.eq_symm_apply σ).mp h.symm))
    else
      let k : Fin m := (σ.symm (Fin.last m)).castPred h
      (some k, permRestrictLast (σ * Equiv.swap k.castSucc (Fin.last m)) (by
        simp [k, Fin.castSucc_castPred]))
  left_inv := by
    rintro ⟨o, τ⟩
    cases o with
    | none => simp [permRestrictLast_permLift]
    | some k =>
      have hval : (permLift τ * Equiv.swap k.castSucc (Fin.last m)).symm (Fin.last m) =
          k.castSucc := by
        change (permLift τ * Equiv.swap k.castSucc (Fin.last m))⁻¹ (Fin.last m) = k.castSucc
        rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def,
          permLift_symm, permLift_last]
        simp
      have hne : (permLift τ * Equiv.swap k.castSucc (Fin.last m)).symm (Fin.last m) ≠
          Fin.last m := hval.symm ▸ Fin.castSucc_ne_last k
      have hcast : ((permLift τ * Equiv.swap k.castSucc (Fin.last m)).symm
          (Fin.last m)).castPred hne = k :=
        Fin.castSucc_injective m (by rw [Fin.castSucc_castPred, hval])
      simp only [hne, ↓reduceDIte, Prod.mk.injEq, Option.some.injEq]
      refine ⟨hcast, ?_⟩
      have hinj : Function.Injective (permLift (m := m)) := fun τ₁ τ₂ hτ ↦ by
        rw [← permRestrictLast_permLift τ₁, ← permRestrictLast_permLift τ₂]; congr 1
      apply hinj
      rw [permLift_permRestrictLast, hcast, mul_assoc, Equiv.swap_mul_self, mul_one]
  right_inv σ := by
    by_cases h : σ.symm (Fin.last m) = Fin.last m
    · simp only [h, ↓reduceDIte]; exact permLift_permRestrictLast σ _
    · simp only [h, ↓reduceDIte]
      rw [permLift_permRestrictLast, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma list_prod_insert_mul {r p : ℕ} (hr : r < p) (f : ℕ → R) (z : R) :
    ((List.range (p + 1)).map fun j ↦
      if j < r then f j else if j = r then f r else if j = r + 1 then z else f (j - 1)).prod =
    ((List.range p).map fun t ↦ if t = r then f r * z else f t).prod := by
  have h1 : List.range (p + 1) =
      List.range r ++ [r, r + 1] ++ (List.range (p - r - 1)).map (fun s ↦ s + (r + 2)) := by
    conv_lhs => rw [show p + 1 = r + 2 + (p - r - 1) by omega, List.range_add]
    rw [List.range_add, show List.range 2 = [0, 1] from rfl]; simp [Nat.add_comm]
  have h2 : List.range p =
      List.range r ++ [r] ++ (List.range (p - r - 1)).map (fun s ↦ s + (r + 1)) := by
    conv_lhs => rw [show p = r + 1 + (p - r - 1) by omega, List.range_add]
    rw [List.range_add, show List.range 1 = [0] from rfl]; simp [Nat.add_comm]
  rw [h1, h2]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.map_map]
  congr 1
  · congr 1
    · congr 1
      exact List.map_congr_left fun j hj ↦ by
        have hlt : j < r := List.mem_range.mp hj; simp [hlt, Nat.ne_of_lt hlt]
    · simp [show ¬ (r + 1 < r) by omega]
  · congr 1
    exact List.map_congr_left fun s _ ↦ by
      simp [show ¬ (s + (r + 2) < r) by omega, show s + (r + 2) ≠ r by omega,
        show s + (r + 2) ≠ r + 1 by omega, show s + (r + 1) ≠ r by omega,
        show s + (r + 2) - 1 = s + (r + 1) by omega]

private lemma cycleTrace_permLift (T : R →ₗ[A] A) {m : ℕ} (τ : Equiv.Perm (Fin m))
    (x : Fin (m + 1) → R) :
    cycleTrace T (permLift τ) x =
      cycleTrace T τ (x ∘ Fin.castSucc) * T (x (Fin.last m)) := by
  rw [cycleTrace, cycleTrace]
  have hpow_c : ∀ (i : Fin m) (k : ℕ), ((permLift τ) ^ k) i.castSucc = ((τ ^ k) i).castSucc :=
    fun i k ↦ by rw [← permLift_pow, permLift_castSucc]
  have hpow_l : ∀ k : ℕ, ((permLift τ) ^ k) (Fin.last m) = Fin.last m :=
    fun k ↦ by rw [← permLift_pow, permLift_last]
  have hper_c : ∀ i : Fin m,
      Function.minimalPeriod (permLift τ) i.castSucc = Function.minimalPeriod τ i := fun i ↦
    minimalPeriod_eq_of_eq_pow_eq _ _ (perm_minimalPeriod_pos τ i)
      (by rw [hpow_c, perm_pow_minimalPeriod])
      (fun a b ha hb h ↦ by
        rw [hpow_c, hpow_c] at h
        exact perm_pow_injOn_minimalPeriod τ i ha hb (Fin.castSucc_injective m h))
  have hper_l : Function.minimalPeriod (permLift τ) (Fin.last m) = 1 :=
    minimalPeriod_eq_of_eq_pow_eq _ _ Nat.zero_lt_one (by rw [hpow_l]) (fun a b ha hb _ ↦ by omega)
  have hmin_c : ∀ i : Fin m,
      (∀ k : ℕ, k < m + 1 → i.castSucc ≤ ((permLift τ) ^ k) i.castSucc) ↔
      (∀ k : ℕ, k < m → i ≤ (τ ^ k) i) := fun i ↦ by
    rw [isOrbitMin_iff_forall, isOrbitMin_iff_forall]
    exact ⟨fun h k ↦ Fin.castSucc_le_castSucc_iff.mp (by rw [← hpow_c]; exact h k),
      fun h k ↦ by rw [hpow_c]; exact Fin.castSucc_le_castSucc_iff.mpr (h k)⟩
  let S_cast : Finset (Fin (m + 1)) :=
    (Finset.univ.filter (fun i : Fin m ↦ ∀ k : ℕ, k < m → i ≤ (τ ^ k) i)).map
      (Fin.castSuccEmb (n := m))
  have hS : Finset.univ.filter
        (fun i : Fin (m + 1) ↦ ∀ k : ℕ, k < m + 1 → i ≤ ((permLift τ) ^ k) i) =
      insert (Fin.last m) S_cast := by
    ext j; refine Fin.lastCases ?_ ?_ j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, iff_true]
      intro k _; rw [hpow_l]
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, S_cast, Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun h ↦ ⟨i, (hmin_c i).mp h, rfl⟩,
        fun ⟨i', hi', heq⟩ ↦ by
          have := Fin.castSucc_injective m heq; subst this; exact (hmin_c i').mpr hi'⟩
  have hnotmem : Fin.last m ∉ S_cast := by
    simp only [S_cast, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun i _ ↦ Fin.castSucc_ne_last i
  rw [hS, Finset.prod_insert hnotmem, mul_comm]
  congr 1
  · simp only [S_cast, Finset.prod_map, Fin.castSuccEmb_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hper_c i]; congr 2
    exact List.map_congr_left fun j _ ↦ by rw [hpow_c, Function.comp_apply]
  · rw [hper_l]; simp

private lemma cycleTrace_permLift_mul_swap (T : R →ₗ[A] A) {m : ℕ}
    (τ : Equiv.Perm (Fin m)) (k : Fin m) (x : Fin (m + 1) → R) :
    cycleTrace T (permLift τ * Equiv.swap k.castSucc (Fin.last m)) x =
      cycleTrace T τ
        (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m))) := by
  let σ : Equiv.Perm (Fin (m + 1)) := permLift τ * Equiv.swap k.castSucc (Fin.last m)
  have hm : 0 < m := Fin.pos k
  have hσ_k : σ k.castSucc = Fin.last m := by simp [σ]
  have hσ_l : σ (Fin.last m) = (τ k).castSucc := by simp [σ]
  have hσ_ne : ∀ i : Fin m, i ≠ k → σ i.castSucc = (τ i).castSucc := fun i hi ↦ by
    simp [σ, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi (Fin.castSucc_injective m h))
      (Fin.castSucc_ne_last i)]
  have hpow_not : ∀ (i : Fin m), (∀ n : ℕ, (τ ^ n) i ≠ k) →
      ∀ n : ℕ, (σ ^ n) i.castSucc = ((τ ^ n) i).castSucc := by
    intro i hne n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ_ne _ (hne n), pow_succ', Equiv.Perm.mul_apply]
  have hpow_mem : ∀ (i : Fin m) (r : ℕ), r < Function.minimalPeriod τ i → (τ ^ r) i = k →
      (∀ n ≤ r, (σ ^ n) i.castSucc = ((τ ^ n) i).castSucc) ∧
      (σ ^ (r + 1)) i.castSucc = Fin.last m ∧
      (∀ n, r + 2 ≤ n → n ≤ Function.minimalPeriod τ i + 1 →
        (σ ^ n) i.castSucc = ((τ ^ (n - 1)) i).castSucc) := by
    intro i r hr hkr
    have hle : ∀ n ≤ r, (σ ^ n) i.castSucc = ((τ ^ n) i).castSucc := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hne : (τ ^ n) i ≠ k := fun heq ↦ by
          have := perm_pow_injOn_minimalPeriod τ i (by omega) hr (heq.trans hkr.symm); omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hσ_ne _ hne,
          pow_succ', Equiv.Perm.mul_apply]
    have hr1 : (σ ^ (r + 1)) i.castSucc = Fin.last m := by
      rw [pow_succ', Equiv.Perm.mul_apply, hle r (le_refl r), hkr, hσ_k]
    have hge : ∀ n, r + 2 ≤ n → n ≤ Function.minimalPeriod τ i + 1 →
        (σ ^ n) i.castSucc = ((τ ^ (n - 1)) i).castSucc := by
      intro n hn1 hn2
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hc : n = r + 1
        · subst hc
          rw [pow_succ', Equiv.Perm.mul_apply, hr1, hσ_l, ← hkr, Nat.add_sub_cancel,
            pow_succ', Equiv.Perm.mul_apply]
        · have hne : (τ ^ (n - 1)) i ≠ k := fun heq ↦ by
            have := perm_pow_injOn_minimalPeriod τ i (by omega) hr (heq.trans hkr.symm); omega
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega), hσ_ne _ hne,
            Nat.add_sub_cancel, ← Equiv.Perm.mul_apply, ← pow_succ', show n - 1 + 1 = n by omega]
    exact ⟨hle, hr1, hge⟩
  have hper_mem : ∀ (i : Fin m) (r : ℕ), r < Function.minimalPeriod τ i → (τ ^ r) i = k →
      Function.minimalPeriod σ i.castSucc = Function.minimalPeriod τ i + 1 := by
    intro i r hr hkr
    obtain ⟨hle, hr1, hge⟩ := hpow_mem i r hr hkr
    set p := Function.minimalPeriod τ i
    apply minimalPeriod_eq_of_eq_pow_eq σ i.castSucc (Nat.succ_pos p)
    · rw [hge (p + 1) (by omega) (le_refl _), Nat.add_sub_cancel, perm_pow_minimalPeriod]
    · intro a b ha hb hab
      have hidx : ∀ n < p + 1, n ≠ r + 1 →
          (σ ^ n) i.castSucc = ((τ ^ (if n ≤ r then n else n - 1)) i).castSucc := fun n hn hne ↦ by
        split_ifs with hnr
        · exact hle n hnr
        · exact hge n (by omega) (by omega)
      by_cases ha' : a = r + 1 <;> by_cases hb' : b = r + 1
      · omega
      · rw [ha', hr1, hidx b hb hb'] at hab; exact absurd hab.symm (Fin.castSucc_ne_last _)
      · rw [hb', hr1, hidx a ha ha'] at hab; exact absurd hab (Fin.castSucc_ne_last _)
      · rw [hidx a ha ha', hidx b hb hb'] at hab
        have heq := perm_pow_injOn_minimalPeriod τ i (by split_ifs <;> omega)
          (by split_ifs <;> omega) (Fin.castSucc_injective m hab)
        split_ifs at heq <;> omega
  have hmin_c : ∀ i : Fin m,
      (∀ n : ℕ, n < m + 1 → i.castSucc ≤ (σ ^ n) i.castSucc) ↔
      (∀ n : ℕ, n < m → i ≤ (τ ^ n) i) := by
    intro i; rw [isOrbitMin_iff_forall, isOrbitMin_iff_forall]
    by_cases hmem : ∃ n : ℕ, (τ ^ n) i = k
    · rcases hmem with ⟨n₀, hn₀⟩
      let r := n₀ % Function.minimalPeriod τ i
      have hr : r < Function.minimalPeriod τ i := Nat.mod_lt n₀ (perm_minimalPeriod_pos τ i)
      have hkr : (τ ^ r) i = k := by rw [← perm_pow_mod_minimalPeriod, hn₀]
      obtain ⟨hle, hr1, hge⟩ := hpow_mem i r hr hkr
      have hper := hper_mem i r hr hkr
      refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
      · rw [perm_pow_mod_minimalPeriod τ i n]
        set t := n % Function.minimalPeriod τ i
        have ht : t < Function.minimalPeriod τ i := Nat.mod_lt n (perm_minimalPeriod_pos τ i)
        by_cases htr : t ≤ r
        · exact Fin.castSucc_le_castSucc_iff.mp (by rw [← hle t htr]; exact h t)
        · exact Fin.castSucc_le_castSucc_iff.mp (by
            have h1 := h (t + 1)
            rw [hge (t + 1) (by omega) (by omega), Nat.add_sub_cancel] at h1; exact h1)
      · rw [perm_pow_mod_minimalPeriod σ i.castSucc n, hper]
        set q := n % (Function.minimalPeriod τ i + 1)
        have hq : q < Function.minimalPeriod τ i + 1 := Nat.mod_lt n (Nat.succ_pos _)
        rcases lt_trichotomy q (r + 1) with h1 | h1 | h1
        · rw [hle q (by omega)]; exact Fin.castSucc_le_castSucc_iff.mpr (h q)
        · rw [h1, hr1]; exact le_of_lt (Fin.castSucc_lt_last i)
        · rw [hge q (by omega) (by omega)]; exact Fin.castSucc_le_castSucc_iff.mpr (h (q - 1))
    · push Not at hmem
      exact ⟨fun h n ↦ Fin.castSucc_le_castSucc_iff.mp (by rw [← hpow_not i hmem n]; exact h n),
        fun h n ↦ by rw [hpow_not i hmem n]; exact Fin.castSucc_le_castSucc_iff.mpr (h n)⟩
  let S_cast : Finset (Fin (m + 1)) :=
    (Finset.univ.filter (fun i : Fin m ↦ ∀ n : ℕ, n < m → i ≤ (τ ^ n) i)).map
      (Fin.castSuccEmb (n := m))
  have hS : Finset.univ.filter (fun i : Fin (m + 1) ↦ ∀ n : ℕ, n < m + 1 → i ≤ (σ ^ n) i) =
      S_cast := by
    ext j; refine Fin.lastCases ?_ ?_ j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_cast, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun h ↦ False.elim (by
          have h1 := h 1 (by omega); rw [pow_one, hσ_l] at h1
          exact not_lt_of_ge h1 (Fin.castSucc_lt_last (τ k))),
        fun ⟨i, _, hi⟩ ↦ False.elim (Fin.castSucc_ne_last i hi)⟩
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_cast, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun h ↦ ⟨i, (hmin_c i).mp h, rfl⟩,
        fun ⟨i', hi', heq⟩ ↦ by
          have := Fin.castSucc_injective m heq; subst this; exact (hmin_c i').mpr hi'⟩
  rw [cycleTrace, cycleTrace, hS, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.castSuccEmb_apply]; congr 1
  by_cases hmem : ∃ n : ℕ, (τ ^ n) i = k
  · rcases hmem with ⟨n₀, hn₀⟩
    let r := n₀ % Function.minimalPeriod τ i
    have hr : r < Function.minimalPeriod τ i := Nat.mod_lt n₀ (perm_minimalPeriod_pos τ i)
    have hkr : (τ ^ r) i = k := by rw [← perm_pow_mod_minimalPeriod, hn₀]
    obtain ⟨hle, hr1, hge⟩ := hpow_mem i r hr hkr
    rw [hper_mem i r hr hkr]
    have hmap1 :
        ((List.range (Function.minimalPeriod τ i + 1)).map fun j ↦ x ((σ ^ j) i.castSucc)) =
        (List.range (Function.minimalPeriod τ i + 1)).map (fun j ↦
          if j < r then x (((τ ^ j) i).castSucc)
          else if j = r then x (((τ ^ r) i).castSucc)
          else if j = r + 1 then x (Fin.last m)
          else x (((τ ^ (j - 1)) i).castSucc)) :=
      List.map_congr_left fun j hj ↦ by
        have hjlt : j < Function.minimalPeriod τ i + 1 := List.mem_range.mp hj
        by_cases h1 : j < r
        · simp [h1, hle j (le_of_lt h1)]
        · by_cases h2 : j = r
          · subst h2
            simp only [lt_self_iff_false, ↓reduceIte]
            exact congrArg x (hle _ (le_refl _))
          · by_cases h3 : j = r + 1
            · subst h3; simp [h1, hr1]
            · simp [h1, h2, h3, hge j (by omega) (by omega)]
    have hmap2 :
        ((List.range (Function.minimalPeriod τ i)).map fun t ↦
          Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m)) ((τ ^ t) i)) =
        (List.range (Function.minimalPeriod τ i)).map (fun t ↦
          if t = r then x (((τ ^ r) i).castSucc) * x (Fin.last m)
          else x (((τ ^ t) i).castSucc)) :=
      List.map_congr_left fun t ht ↦ by
        have htlt : t < Function.minimalPeriod τ i := List.mem_range.mp ht
        by_cases htr : t = r
        · subst htr; simp [hkr]
        · simp [htr, show (τ ^ t) i ≠ k from fun heq ↦
            htr (perm_pow_injOn_minimalPeriod τ i htlt hr (heq.trans hkr.symm))]
    rw [hmap1, hmap2]
    exact list_prod_insert_mul hr (fun j ↦ x (((τ ^ j) i).castSucc)) (x (Fin.last m))
  · push Not at hmem
    have hper : Function.minimalPeriod σ i.castSucc = Function.minimalPeriod τ i :=
      minimalPeriod_eq_of_eq_pow_eq σ i.castSucc (perm_minimalPeriod_pos τ i)
        (by rw [hpow_not i hmem, perm_pow_minimalPeriod])
        (fun a b ha hb hab ↦ by
          rw [hpow_not i hmem, hpow_not i hmem] at hab
          exact perm_pow_injOn_minimalPeriod τ i ha hb (Fin.castSucc_injective m hab))
    rw [hper]; congr 1
    exact List.map_congr_left fun j _ ↦ by
      rw [hpow_not i hmem j, Function.update_of_ne (hmem j), Function.comp_apply]

@[simp]
theorem symmTrace_zero (T : R →ₗ[A] A) (x : Fin 0 → R) : symmTrace T 0 x = 1 := by
  rw [symmTrace, show (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} by
    ext σ; simp [Subsingleton.elim σ 1], Finset.sum_singleton]
  simp [cycleTrace]

/-- The Taylor–Rouquier recursion for `symmTrace T (m + 1) x`. -/
theorem symmTrace_succ (T : R →ₗ[A] A) (m : ℕ) (x : Fin (m + 1) → R) :
    symmTrace T (m + 1) x =
      symmTrace T m (x ∘ Fin.castSucc) * T (x (Fin.last m)) -
        ∑ k : Fin m,
          symmTrace T m (Function.update (x ∘ Fin.castSucc) k
            (x k.castSucc * x (Fin.last m))) := by
  rw [symmTrace, ← Equiv.sum_comp (permDecompEquiv m), Fintype.sum_prod_type, Fintype.sum_option]
  have hnone :
      ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign (permDecompEquiv m (none, τ)) : ℤ) : A) *
          cycleTrace T (permDecompEquiv m (none, τ)) x =
      symmTrace T m (x ∘ Fin.castSucc) * T (x (Fin.last m)) := by
    rw [symmTrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change ((Equiv.Perm.sign (permLift τ) : ℤ) : A) * cycleTrace T (permLift τ) x = _
    rw [sign_permLift, cycleTrace_permLift, mul_assoc]
  have hsome :
      ∑ k : Fin m, ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign (permDecompEquiv m (some k, τ)) : ℤ) : A) *
          cycleTrace T (permDecompEquiv m (some k, τ)) x =
      - ∑ k : Fin m,
          symmTrace T m (Function.update (x ∘ Fin.castSucc) k
            (x k.castSucc * x (Fin.last m))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [symmTrace, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change ((Equiv.Perm.sign (permLift τ * Equiv.swap k.castSucc (Fin.last m)) : ℤ) : A) *
        cycleTrace T (permLift τ * Equiv.swap k.castSucc (Fin.last m)) x = _
    rw [map_mul, sign_permLift, Equiv.Perm.sign_swap (Fin.castSucc_ne_last k),
      Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one, Int.cast_neg, neg_mul,
      cycleTrace_permLift_mul_swap]
  rw [hnone, hsome, sub_eq_add_neg]

@[simp]
theorem symmTrace_one (T : R →ₗ[A] A) (x : Fin 1 → R) : symmTrace T 1 x = T (x 0) := by
  rw [symmTrace_succ, symmTrace_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rfl

theorem symmTrace_two (T : R →ₗ[A] A) (x : Fin 2 → R) :
    symmTrace T 2 x = T (x 0) * T (x 1) - T (x 0 * x 1) := by
  rw [symmTrace_succ, Fin.sum_univ_one]
  simp only [symmTrace_one, Function.comp_apply, Function.update_self]; rfl

/-! #### Multilinearity, Centrality Symmetry, and Functoriality -/

private lemma symmTrace_update_add (T : R →ₗ[A] A) :
    ∀ (m : ℕ) (x : Fin m → R) (i : Fin m) (a b : R),
      symmTrace T m (Function.update x i (a + b)) =
        symmTrace T m (Function.update x i a) + symmTrace T m (Function.update x i b) := by
  intro m; induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro x i a b
    refine Fin.lastCases ?_ ?_ i
    · have hcast : ∀ z : R,
          Function.update x (Fin.last m) z ∘ Fin.castSucc = x ∘ Fin.castSucc :=
        fun z ↦ by ext t; simp [Fin.castSucc_ne_last]
      rw [symmTrace_succ, symmTrace_succ, symmTrace_succ]
      simp only [hcast, Function.update_self, map_add,
        Function.update_of_ne (Fin.castSucc_ne_last _)]
      have hsum :
          ∑ k : Fin m,
            symmTrace T m (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * (a + b))) =
          (∑ k : Fin m,
            symmTrace T m (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * a))) +
          (∑ k : Fin m,
            symmTrace T m (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * b))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_add]; exact ih (x ∘ Fin.castSucc) k (x k.castSucc * a) (x k.castSucc * b)
      rw [hsum]; ring
    · intro j
      have hcast : ∀ z : R,
          Function.update x j.castSucc z ∘ Fin.castSucc =
            Function.update (x ∘ Fin.castSucc) j z := fun z ↦ by
        ext t; by_cases ht : t = j
        · subst ht; simp
        · simp [ht]
      rw [symmTrace_succ, symmTrace_succ, symmTrace_succ]
      simp only [hcast, Function.update_of_ne (Fin.castSucc_ne_last j).symm]
      rw [ih (x ∘ Fin.castSucc) j a b]
      have hsum :
          ∑ k : Fin m,
            symmTrace T m (Function.update (Function.update (x ∘ Fin.castSucc) j (a + b)) k
              (Function.update x j.castSucc (a + b) k.castSucc * x (Fin.last m))) =
          (∑ k : Fin m,
            symmTrace T m (Function.update (Function.update (x ∘ Fin.castSucc) j a) k
              (Function.update x j.castSucc a k.castSucc * x (Fin.last m)))) +
          (∑ k : Fin m,
            symmTrace T m (Function.update (Function.update (x ∘ Fin.castSucc) j b) k
              (Function.update x j.castSucc b k.castSucc * x (Fin.last m)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_idem, Function.update_self, add_mul]
          exact ih (x ∘ Fin.castSucc) k (a * x (Fin.last m)) (b * x (Fin.last m))
        · have hne : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective m h)
          simp only [Function.update_of_ne hne]
          rw [Function.update_comm (Ne.symm hkj), Function.update_comm (Ne.symm hkj),
            Function.update_comm (Ne.symm hkj)]
          exact ih (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m))) j a b
      rw [hsum]; ring

private lemma symmTrace_update_smul (T : R →ₗ[A] A) :
    ∀ (m : ℕ) (x : Fin m → R) (i : Fin m) (c : A) (a : R),
      symmTrace T m (Function.update x i (c • a)) =
        c * symmTrace T m (Function.update x i a) := by
  intro m; induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro x i c a
    refine Fin.lastCases ?_ ?_ i
    · have hcast : ∀ z : R,
          Function.update x (Fin.last m) z ∘ Fin.castSucc = x ∘ Fin.castSucc :=
        fun z ↦ by ext t; simp [Fin.castSucc_ne_last]
      rw [symmTrace_succ, symmTrace_succ]
      simp only [hcast, Function.update_self, map_smul, smul_eq_mul,
        Function.update_of_ne (Fin.castSucc_ne_last _)]
      have hsum :
          ∑ k : Fin m,
            symmTrace T m (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * (c • a))) =
          c * ∑ k : Fin m,
            symmTrace T m (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * a)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_smul_comm]; exact ih (x ∘ Fin.castSucc) k c (x k.castSucc * a)
      rw [hsum]; ring
    · intro j
      have hcast : ∀ z : R,
          Function.update x j.castSucc z ∘ Fin.castSucc =
            Function.update (x ∘ Fin.castSucc) j z := fun z ↦ by
        ext t; by_cases ht : t = j
        · subst ht; simp
        · simp [ht]
      rw [symmTrace_succ, symmTrace_succ]
      simp only [hcast, Function.update_of_ne (Fin.castSucc_ne_last j).symm]
      rw [ih (x ∘ Fin.castSucc) j c a]
      have hsum :
          ∑ k : Fin m,
            symmTrace T m (Function.update (Function.update (x ∘ Fin.castSucc) j (c • a)) k
              (Function.update x j.castSucc (c • a) k.castSucc * x (Fin.last m))) =
          c * ∑ k : Fin m,
            symmTrace T m (Function.update (Function.update (x ∘ Fin.castSucc) j a) k
              (Function.update x j.castSucc a k.castSucc * x (Fin.last m))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_idem, Function.update_self, smul_mul_assoc]
          exact ih (x ∘ Fin.castSucc) k c (a * x (Fin.last m))
        · have hne : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective m h)
          simp only [Function.update_of_ne hne]
          rw [Function.update_comm (Ne.symm hkj), Function.update_comm (Ne.symm hkj)]
          exact ih (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m))) j c a
      rw [hsum]; ring

/-- The `m`-th Taylor–Rouquier trace `symmTrace T m` packaged as an `A`-multilinear map. -/
def symmTraceMultilinearMap (T : R →ₗ[A] A) (m : ℕ) :
    (Fin m → R) →ₘₗ[A] A where
  toFun := symmTrace T m
  map_update_add' x i a b := by convert symmTrace_update_add T m x i a b
  map_update_smul' x i c a := by
    rw [RingHom.id_apply, smul_eq_mul]; convert symmTrace_update_smul T m x i c a

@[simp]
theorem symmTraceMultilinearMap_apply (T : R →ₗ[A] A) (m : ℕ) (x : Fin m → R) :
    symmTraceMultilinearMap T m x = symmTrace T m x := by rfl

private lemma symmTrace_swap_last_two (T : R →ₗ[A] A)
    (hcomm : ∀ a b : R, T (a * b) = T (b * a)) {n : ℕ} (y : Fin n → R) (u v : R) :
    symmTrace T (n + 2) (Fin.lastCases v (Fin.lastCases u y)) =
      symmTrace T (n + 2) (Fin.lastCases u (Fin.lastCases v y)) := by
  have hexpand : ∀ (a b : R),
      symmTrace T (n + 2) (Fin.lastCases b (Fin.lastCases a y)) =
        symmTrace T n y * (T a * T b - T (a * b)) -
        (∑ j : Fin n, symmTrace T n (Function.update y j (y j * a)) * T b) -
        (∑ j : Fin n, symmTrace T n (Function.update y j (y j * b)) * T a) +
        (∑ j : Fin n, symmTrace T n (Function.update y j (y j * (a * b)))) +
        (∑ j : Fin n, symmTrace T n (Function.update y j (y j * b * a))) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          symmTrace T n (Function.update (Function.update y j (y j * b)) k (y k * a)) := by
    intro a b
    let x : Fin (n + 2) → R := Fin.lastCases b (Fin.lastCases a y)
    have hxc : x ∘ Fin.castSucc = Fin.lastCases a y := by ext i; simp [x]
    have hxl : x (Fin.last (n + 1)) = b := by simp [x]
    rw [show (Fin.lastCases b (Fin.lastCases a y) : Fin (n + 2) → R) = x from rfl,
      symmTrace_succ, hxc, hxl, Fin.sum_univ_castSucc]
    have hlast_upd :
        Function.update (Fin.lastCases (motive := fun _ ↦ R) a y) (Fin.last n)
            (x (Fin.last n).castSucc * b) =
          Fin.lastCases (motive := fun _ ↦ R) (a * b) y := by
      ext i; refine Fin.lastCases (by simp [x]) (fun j ↦ by simp [Fin.castSucc_ne_last]) i
    have hcast_upd : ∀ j : Fin n,
        Function.update (Fin.lastCases (motive := fun _ ↦ R) a y) j.castSucc
            (x j.castSucc.castSucc * b) =
          Fin.lastCases (motive := fun _ ↦ R) a (Function.update y j (y j * b)) := fun j ↦ by
      ext i; refine Fin.lastCases (by simp [(Fin.castSucc_ne_last j).symm]) (fun t ↦ ?_) i
      by_cases ht : t = j
      · subst ht; simp [x]
      · simp [ht]
    have hstep1 : ∀ (w : Fin n → R) (c : R),
        symmTrace T (n + 1) (Fin.lastCases c w) =
          symmTrace T n w * T c - ∑ j : Fin n, symmTrace T n (Function.update w j (w j * c)) :=
      fun w c ↦ by
        rw [symmTrace_succ]
        have hc : (Fin.lastCases c w : Fin (n + 1) → R) ∘ Fin.castSucc = w := by ext i; simp
        simp only [hc, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [hlast_upd, hstep1 y a, hstep1 y (a * b)]
    have hsum_cast :
        ∑ j : Fin n, symmTrace T (n + 1)
          (Function.update (Fin.lastCases a y) j.castSucc (x j.castSucc.castSucc * b)) =
        (∑ j : Fin n, symmTrace T n (Function.update y j (y j * b)) * T a) -
        (∑ j : Fin n, symmTrace T n (Function.update y j (y j * b * a))) -
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          symmTrace T n (Function.update (Function.update y j (y j * b)) k (y k * a)) := by
      have h1 : ∀ j : Fin n,
          symmTrace T (n + 1)
            (Function.update (Fin.lastCases a y) j.castSucc (x j.castSucc.castSucc * b)) =
          symmTrace T n (Function.update y j (y j * b)) * T a -
            (symmTrace T n (Function.update y j (y j * b * a)) +
              ∑ k ∈ Finset.univ.erase j,
                symmTrace T n (Function.update (Function.update y j (y j * b)) k (y k * a))) := by
        intro j
        rw [hcast_upd j, hstep1 _ a, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self, Function.update_idem]
        congr 2
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hsum_cast, sub_mul, Finset.sum_mul]; ring
  rw [hexpand u v, hexpand v u, hcomm u v]
  have hdbl :
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
        symmTrace T n (Function.update (Function.update y j (y j * v)) k (y k * u)) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
        symmTrace T n (Function.update (Function.update y j (y j * u)) k (y k * v)) := by
    have hite : ∀ (a b : R),
        (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          symmTrace T n (Function.update (Function.update y j (y j * b)) k (y k * a))) =
        ∑ j : Fin n, ∑ k : Fin n,
          if k = j then 0
          else symmTrace T n (Function.update (Function.update y j (y j * b)) k (y k * a)) :=
      fun a b ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        congr 1; ext k; simp
    rw [hite u v, hite v u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, Ne.symm hkj, ↓reduceIte]; rw [Function.update_comm hkj]
  rw [hdbl]; simp only [mul_assoc]; ring

/-- When `T` is central (`T (a * b) = T (b * a)`), `symmTrace T m` is symmetric under all
permutations of its arguments. -/
theorem symmTrace_comp_equiv (T : R →ₗ[A] A) (hcomm : ∀ a b : R, T (a * b) = T (b * a))
    {m : ℕ} (τ : Equiv.Perm (Fin m)) (x : Fin m → R) :
    symmTrace T m (x ∘ τ) = symmTrace T m x := by
  induction m with
  | zero => rw [Subsingleton.elim τ 1]; rfl
  | succ m ih =>
    have hlift : ∀ (ρ : Equiv.Perm (Fin m)) (z : Fin (m + 1) → R),
        symmTrace T (m + 1) (z ∘ permLift ρ) = symmTrace T (m + 1) z := by
      intro ρ z
      rw [symmTrace_succ, symmTrace_succ]
      have hc : (z ∘ permLift ρ) ∘ Fin.castSucc = (z ∘ Fin.castSucc) ∘ ρ := by ext i; simp
      rw [hc, show (z ∘ permLift ρ) (Fin.last m) = z (Fin.last m) by simp, ih ρ (z ∘ Fin.castSucc)]
      congr 1
      rw [← Equiv.sum_comp ρ.symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ih ρ (Function.update (z ∘ Fin.castSucc) k (z k.castSucc * z (Fin.last m)))]
      congr 1; ext i
      by_cases hi : i = ρ.symm k
      · subst hi; simp
      · have hne : ρ i ≠ k := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
        simp [hi, hne]
    rcases m with _ | n
    · have hτ : τ = 1 := Equiv.ext fun i ↦ Fin.ext (by omega)
      rw [hτ]; rfl
    · have hbase : ∀ w : Fin (n + 2) → R,
          symmTrace T (n + 2) (w ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) =
            symmTrace T (n + 2) w := by
        intro w
        let y : Fin n → R := fun i ↦ w i.castSucc.castSucc
        have hw : w = Fin.lastCases (w (Fin.last (n + 1)))
            (Fin.lastCases (w (Fin.last n).castSucc) y) := by
          ext i; refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (by simp [y]) j) i
        have hw' : w ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
            Fin.lastCases (w (Fin.last n).castSucc)
              (Fin.lastCases (w (Fin.last (n + 1))) y) := by
          ext i
          refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun t ↦ by
            have h1 : t.castSucc.castSucc ≠ (Fin.last n).castSucc :=
              fun h ↦ Fin.castSucc_ne_last t (Fin.castSucc_injective _ h)
            simp [y, Equiv.swap_apply_of_ne_of_ne h1 (Fin.castSucc_ne_last _)]) j) i
        rw [hw', symmTrace_swap_last_two T hcomm, ← hw]
      have hswap_last : ∀ (k : Fin (n + 1)) (z : Fin (n + 2) → R),
          symmTrace T (n + 2) (z ∘ Equiv.swap k.castSucc (Fin.last (n + 1))) =
            symmTrace T (n + 2) z := by
        intro k z
        by_cases hk : k = Fin.last n
        · subst hk; exact hbase z
        · let s : Equiv.Perm (Fin (n + 1)) := Equiv.swap k (Fin.last n)
          have hconj : Equiv.swap k.castSucc (Fin.last (n + 1)) =
              permLift s * Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) * permLift s := by
            ext i; simp only [Equiv.Perm.mul_apply]
            refine Fin.lastCases ?_ ?_ i
            · simp [s]
            · intro j
              by_cases hjk : j = k
              · subst hjk; simp [s]
              · by_cases hjl : j = Fin.last n
                · subst hjl
                  have hne : k.castSucc ≠ (Fin.last n).castSucc :=
                    fun h ↦ hk (Fin.castSucc_injective _ h)
                  simp [s, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _),
                    Equiv.swap_apply_of_ne_of_ne hne.symm (Fin.castSucc_ne_last _)]
                · simp [s, Equiv.swap_apply_of_ne_of_ne hjk hjl,
                    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hjk (Fin.castSucc_injective _ h))
                      (Fin.castSucc_ne_last _),
                    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hjl (Fin.castSucc_injective _ h))
                      (Fin.castSucc_ne_last _)]
          rw [hconj]
          change symmTrace T (n + 2) (((z ∘ permLift s) ∘
            Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) ∘ permLift s) = _
          rw [hlift, hbase, hlift]
      rcases (permDecompEquiv (n + 1)).surjective τ with ⟨⟨o, ρ⟩, rfl⟩
      cases o with
      | none => exact hlift ρ x
      | some k =>
        change symmTrace T (n + 2)
          ((x ∘ permLift ρ) ∘ Equiv.swap k.castSucc (Fin.last (n + 1))) = _
        rw [hswap_last k (x ∘ permLift ρ), hlift ρ x]

/-- Functoriality of `symmTrace` along any pair of ring homomorphisms intertwining `T₁` and `T₂`. -/
theorem symmTrace_map {A' : Type*} [CommRing A'] {R' : Type*} [Ring R'] [Algebra A' R']
    (T₁ : R →ₗ[A] A) (T₂ : R' →ₗ[A'] A') (g : A →+* A') (f : R →+* R')
    (hinter : ∀ r : R, T₂ (f r) = g (T₁ r)) (m : ℕ) (x : Fin m → R) :
    symmTrace T₂ m (f ∘ x) = g (symmTrace T₁ m x) := by
  rw [symmTrace, symmTrace, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_intCast]; congr 1
  rw [cycleTrace, cycleTrace, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← hinter]; congr 1; rw [map_list_prod, List.map_map]; rfl

/-- Scalar extension of a linear form `T : R →ₗ[A] A` to `S ⊗[A] R →ₗ[S] S`. -/
def baseChangeTrace (S : Type w) [CommRing S] [Algebra A S] (T : R →ₗ[A] A) :
    (S ⊗[A] R) →ₗ[S] S where
  toFun := TensorProduct.lift
    (LinearMap.mk₂ A (fun (s : S) (r : R) ↦ s * algebraMap A S (T r))
      (fun s₁ s₂ r ↦ add_mul _ _ _)
      (fun a s r ↦ by simp [Algebra.smul_def, mul_assoc])
      (fun s r₁ r₂ ↦ by simp [map_add, mul_add])
      (fun a s r ↦ by rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]; ring))
  map_add' x y := map_add _ x y
  map_smul' s x := by
    induction x using TensorProduct.inductionOn with
    | tmul s' r =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply, smul_eq_mul]
      simp [mul_assoc]
    | add x₁ x₂ h₁ h₂ =>
      simp only [smul_add, map_add, RingHom.id_apply, smul_eq_mul, mul_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

@[simp]
theorem baseChangeTrace_tmul (S : Type w) [CommRing S] [Algebra A S] (T : R →ₗ[A] A)
    (s : S) (r : R) :
    baseChangeTrace S T (s ⊗ₜ[A] r) = s * algebraMap A S (T r) := by
  simp [baseChangeTrace]

theorem baseChangeTrace_one_tmul (S : Type w) [CommRing S] [Algebra A S] (T : R →ₗ[A] A)
    (r : R) :
    baseChangeTrace S T ((1 : S) ⊗ₜ[A] r) = algebraMap A S (T r) := by simp

/-- Compatibility of `symmTrace` with scalar extension `A → S`. -/
theorem symmTrace_baseChange (S : Type w) [CommRing S] [Algebra A S]
    (T : R →ₗ[A] A) (m : ℕ) (x : Fin m → R) :
    symmTrace (baseChangeTrace S T) m (fun i ↦ (1 : S) ⊗ₜ[A] x i) =
      algebraMap A S (symmTrace T m x) := by
  rw [symmTrace, symmTrace, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_intCast]; congr 1
  rw [cycleTrace, cycleTrace, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hprod : ∀ l : List R,
      (l.map fun r : R ↦ (1 : S) ⊗ₜ[A] r).prod = (1 : S) ⊗ₜ[A] l.prod := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hmap : ((List.range (Function.minimalPeriod σ i)).map fun j ↦ (1 : S) ⊗ₜ[A] x ((σ ^ j) i)) =
      ((List.range (Function.minimalPeriod σ i)).map fun j ↦ x ((σ ^ j) i)).map
        (fun r : R ↦ (1 : S) ⊗ₜ[A] r) := by
    rw [List.map_map]; rfl
  rw [hmap, hprod, baseChangeTrace_one_tmul]

end CycleAndSymmTrace

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `symmTrace` on `M_2(ℤ)`: with the standard matrix trace
`T = Matrix.traceLinearMap`, evaluating on `M = !![2, 3; 5, 7]` gives `S_2(T)(M, M) = -2`
(recovering `2 * det M`) and `S_3(T)(M, M, M) = 0`. -/
theorem exists_nontrivial_symmTrace_fin_two_int :
    ∃ T : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ,
      symmTrace T 2 (fun _ ↦ !![(2 : ℤ), 3; 5, 7]) = -2 ∧
      symmTrace T 3 (fun _ ↦ !![(2 : ℤ), 3; 5, 7]) = 0 := by
  refine ⟨Matrix.traceLinearMap (Fin 2) ℤ ℤ, ?_, ?_⟩
  · rw [symmTrace_two]
    simp only [Matrix.traceLinearMap_apply]
    decide
  · rw [symmTrace_succ, Fin.sum_univ_two]
    simp only [symmTrace_two, Function.comp_apply, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.traceLinearMap_apply]
    decide

end

end PolynomialLaw
