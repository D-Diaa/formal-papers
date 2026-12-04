/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Equiv

import Mathlib.Tactic.Ring

/-!
# Twisted (Skew) Polynomial Rings, Functorial Maps, Adjoint, and Semilinear Evaluation

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms), this
module builds the twisted (skew) polynomial ring `TwistedPoly R σ` with commutation rule
`S * c = σ(c) * S`, its ring structure, degree and monicity API, functorial `map`, anti-homomorphic
`adjoint`, and semilinear operator evaluation `evalOp` (Kedlaya, Ann. of Math. 160, 2004,
MR2119719; Kedlaya, Doc. Math. 10, 2005, MR2184462).
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.LocalField.FarguesSlopeFiltration

/-! ### 1. Twisted Polynomial Ring `TwistedPoly R σ` -/

section TwistedPolyRing

theorem ringHom_iterate_zero {R : Type*} [Semiring R] (σ : R →+* R) (n : ℕ) :
    (σ^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem ringHom_iterate_one {R : Type*} [Semiring R] (σ : R →+* R) (n : ℕ) :
    (σ^[n]) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]

theorem ringHom_iterate_add {R : Type*} [Semiring R] (σ : R →+* R) (n : ℕ) (a b : R) :
    (σ^[n]) (a + b) = (σ^[n]) a + (σ^[n]) b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

theorem ringHom_iterate_sub {R : Type*} [Ring R] (σ : R →+* R) (n : ℕ) (a b : R) :
    (σ^[n]) (a - b) = (σ^[n]) a - (σ^[n]) b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_sub]

theorem ringHom_iterate_mul {R : Type*} [Semiring R] (σ : R →+* R) (n : ℕ) (a b : R) :
    (σ^[n]) (a * b) = (σ^[n]) a * (σ^[n]) b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_mul]

theorem ringHom_iterate_pow {R : Type*} [Semiring R] (σ : R →+* R) (n k : ℕ) (a : R) :
    (σ^[n]) (a ^ k) = ((σ^[n]) a) ^ k := by
  induction n with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_pow]

theorem ringHom_iterate_natCast {R : Type*} [Semiring R] (σ : R →+* R) (n k : ℕ) :
    (σ^[n]) (k : R) = (k : R) := by
  induction n with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_natCast]

theorem ringHom_iterate_sum {R ι : Type*} [Semiring R] (σ : R →+* R) (n : ℕ)
    (s : Finset ι) (f : ι → R) :
    (σ^[n]) (∑ i ∈ s, f i) = ∑ i ∈ s, (σ^[n]) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ringHom_iterate_zero σ n
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ringHom_iterate_add, ih]

/-- Skew (twisted) polynomial ring `R{S; σ}` with commutation `S * c = σ(c) * S`, represented as
finitely supported coefficient sequences `ℕ →₀ R`. -/
structure TwistedPoly (R : Type*) [Semiring R] (σ : R →+* R) where
  /-- Finitely supported sequence of twisted-polynomial coefficients. -/
  coeffs : ℕ →₀ R

namespace TwistedPoly

section SemiringOps

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Coefficient of degree `n`. -/
@[expose] def coeff (f : TwistedPoly R σ) (n : ℕ) : R := f.coeffs n

@[ext] theorem ext {f g : TwistedPoly R σ} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr 1; exact Finsupp.ext h

/-- Monomial `a * S^n`. -/
@[expose] def monomial (n : ℕ) (a : R) : TwistedPoly R σ := ⟨Finsupp.single n a⟩

@[simp] theorem coeff_monomial (n : ℕ) (a : R) (k : ℕ) :
    (monomial (σ := σ) n a).coeff k = if n = k then a else 0 := by
  simp [monomial, coeff, Finsupp.single_apply]

/-- Twisted multiplication with commutation rule `S * c = σ(c) * S`. -/
@[expose] def mul (f g : TwistedPoly R σ) : TwistedPoly R σ :=
  ⟨f.coeffs.sum fun i a ↦ g.coeffs.sum fun j b ↦ Finsupp.single (i + j) (a * (σ^[i]) b)⟩

private lemma mul_zero_aux (f : TwistedPoly R σ) : mul f ⟨0⟩ = ⟨0⟩ := by
  simp [mul]

private lemma zero_mul_aux (g : TwistedPoly R σ) : mul ⟨0⟩ g = ⟨0⟩ := by
  simp [mul]

private lemma add_mul_aux (f₁ f₂ g : TwistedPoly R σ) :
    mul ⟨f₁.coeffs + f₂.coeffs⟩ g = ⟨(mul f₁ g).coeffs + (mul f₂ g).coeffs⟩ := by
  simp only [mul]
  congr 1
  refine Finsupp.sum_add_index' (fun i ↦ ?_) (fun i a₁ a₂ ↦ ?_)
  · simp
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun j b ↦ ?_
    rw [add_mul, Finsupp.single_add]

private lemma mul_add_aux (f g₁ g₂ : TwistedPoly R σ) :
    mul f ⟨g₁.coeffs + g₂.coeffs⟩ = ⟨(mul f g₁).coeffs + (mul f g₂).coeffs⟩ := by
  simp only [mul]
  congr 1
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i a ↦ ?_
  refine Finsupp.sum_add_index' (fun j ↦ ?_) (fun j b₁ b₂ ↦ ?_)
  · rw [ringHom_iterate_zero, mul_zero, Finsupp.single_zero]
  · rw [ringHom_iterate_add, mul_add, Finsupp.single_add]

private lemma monomial_mul_monomial_aux (i j : ℕ) (a b : R) :
    mul (monomial (σ := σ) i a) (monomial (σ := σ) j b) =
      monomial (σ := σ) (i + j) (a * (σ^[i]) b) := by
  simp only [mul, monomial]
  rw [Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by rw [ringHom_iterate_zero, mul_zero, Finsupp.single_zero])]

private lemma one_mul_aux (f : TwistedPoly R σ) : mul (monomial 0 1) f = f := by
  cases f with | mk c =>
  refine Finsupp.induction_linear c (by simp [mul]) (fun c₁ c₂ h₁ h₂ ↦ ?_) (fun n a ↦ ?_)
  · rw [mul_add_aux, h₁, h₂]
  · change mul (monomial 0 1) (monomial n a) = monomial n a
    rw [monomial_mul_monomial_aux]; simp

private lemma mul_one_aux (f : TwistedPoly R σ) : mul f (monomial 0 1) = f := by
  cases f with | mk c =>
  refine Finsupp.induction_linear c (by simp [mul]) (fun c₁ c₂ h₁ h₂ ↦ ?_) (fun n a ↦ ?_)
  · rw [add_mul_aux, h₁, h₂]
  · change mul (monomial n a) (monomial 0 1) = monomial n a
    rw [monomial_mul_monomial_aux, add_zero, ringHom_iterate_one, mul_one]

private lemma mul_assoc_aux (f g h : TwistedPoly R σ) : mul (mul f g) h = mul f (mul g h) := by
  cases f with | mk cf =>
  refine Finsupp.induction_linear cf (by simp [zero_mul_aux]) (fun f₁ f₂ h₁ h₂ ↦ ?_)
    (fun i a ↦ ?_)
  · rw [add_mul_aux, add_mul_aux, add_mul_aux, h₁, h₂]
  · cases g with | mk cg =>
    refine Finsupp.induction_linear cg (by simp [zero_mul_aux, mul_zero_aux])
      (fun g₁ g₂ h₁ h₂ ↦ ?_) (fun j b ↦ ?_)
    · rw [mul_add_aux, add_mul_aux, add_mul_aux, mul_add_aux, h₁, h₂]
    · cases h with | mk ch =>
      refine Finsupp.induction_linear ch (by simp [mul_zero_aux]) (fun k₁ k₂ h₁ h₂ ↦ ?_)
        (fun k c ↦ ?_)
      · rw [mul_add_aux, mul_add_aux, mul_add_aux, h₁, h₂]
      · change mul (mul (monomial i a) (monomial j b)) (monomial k c) =
          mul (monomial i a) (mul (monomial j b) (monomial k c))
        rw [monomial_mul_monomial_aux, monomial_mul_monomial_aux,
          monomial_mul_monomial_aux, monomial_mul_monomial_aux, add_assoc, mul_assoc,
          ringHom_iterate_mul, ← Function.iterate_add_apply σ i j c]

end SemiringOps

section RingOps

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- Ring instance on `TwistedPoly R σ`. -/
instance instRingTwistedPoly : Ring (TwistedPoly R σ) :=
  let _ : Zero (TwistedPoly R σ) := ⟨⟨0⟩⟩
  let _ : Add (TwistedPoly R σ) := ⟨fun f g ↦ ⟨f.coeffs + g.coeffs⟩⟩
  let _ : Neg (TwistedPoly R σ) := ⟨fun f ↦ ⟨-f.coeffs⟩⟩
  let _ : Sub (TwistedPoly R σ) := ⟨fun f g ↦ ⟨f.coeffs - g.coeffs⟩⟩
  let _ : SMul ℕ (TwistedPoly R σ) := ⟨fun n f ↦ ⟨n • f.coeffs⟩⟩
  let _ : SMul ℤ (TwistedPoly R σ) := ⟨fun z f ↦ ⟨z • f.coeffs⟩⟩
  let ag : AddCommGroup (TwistedPoly R σ) :=
    Function.Injective.addCommGroup TwistedPoly.coeffs (fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { ag with
    one := monomial 0 1
    mul := mul
    mul_assoc := fun f g h ↦ by exact mul_assoc_aux f g h
    one_mul := fun f ↦ by exact one_mul_aux f
    mul_one := fun f ↦ by exact mul_one_aux f
    left_distrib := fun f g₁ g₂ ↦ by exact mul_add_aux f g₁ g₂
    right_distrib := fun f₁ f₂ g ↦ by exact add_mul_aux f₁ f₂ g
    zero_mul := fun g ↦ by exact zero_mul_aux g
    mul_zero := fun f ↦ by exact mul_zero_aux f }

@[simp] theorem coeff_zero (k : ℕ) : (0 : TwistedPoly R σ).coeff k = 0 := rfl

@[simp] theorem coeff_one (k : ℕ) : (1 : TwistedPoly R σ).coeff k = if 0 = k then 1 else 0 :=
  coeff_monomial 0 1 k

@[simp] theorem coeff_add (f g : TwistedPoly R σ) (k : ℕ) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl

@[simp] theorem coeff_neg (f : TwistedPoly R σ) (k : ℕ) : (-f).coeff k = -f.coeff k := rfl

@[simp] theorem coeff_sub (f g : TwistedPoly R σ) (k : ℕ) :
    (f - g).coeff k = f.coeff k - g.coeff k := rfl

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → TwistedPoly R σ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem monomial_mul_monomial (i j : ℕ) (a b : R) :
    monomial (σ := σ) i a * monomial (σ := σ) j b = monomial (σ := σ) (i + j) (a * (σ^[i]) b) :=
  monomial_mul_monomial_aux i j a b

/-- Constant polynomial embedding `R →+* TwistedPoly R σ`. -/
@[expose] def C (σ : R →+* R) : R →+* TwistedPoly R σ where
  toFun := monomial 0
  map_one' := rfl
  map_mul' a b := by rw [monomial_mul_monomial]; simp
  map_zero' := by ext k; simp
  map_add' a b := by ext k; simp only [coeff_add, coeff_monomial]; split_ifs <;> simp

/-- The twisted indeterminate `S`. -/
@[expose] def X (σ : R →+* R) : TwistedPoly R σ := monomial 1 1

@[simp] theorem coeff_C (a : R) (k : ℕ) : (C σ a).coeff k = if 0 = k then a else 0 :=
  coeff_monomial 0 a k

@[simp] theorem coeff_X (k : ℕ) : (X σ).coeff k = if 1 = k then 1 else 0 :=
  coeff_monomial 1 1 k

theorem X_pow_eq (n : ℕ) : (X σ) ^ n = monomial n 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, X, monomial_mul_monomial, ringHom_iterate_one, mul_one]

@[simp] theorem coeff_X_pow (n k : ℕ) : ((X σ) ^ n).coeff k = if n = k then 1 else 0 := by
  rw [X_pow_eq, coeff_monomial]

theorem X_mul_C (a : R) : X σ * C σ a = C σ (σ a) * X σ := by
  rw [X, C, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, monomial_mul_monomial,
    monomial_mul_monomial]; simp

theorem X_pow_mul_C (n : ℕ) (a : R) : (X σ) ^ n * C σ a = C σ ((σ^[n]) a) * (X σ) ^ n := by
  rw [X_pow_eq, C, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, monomial_mul_monomial,
    monomial_mul_monomial]; simp

theorem coeff_mul (f g : TwistedPoly R σ) (k : ℕ) :
    (f * g).coeff k = ∑ x ∈ Finset.antidiagonal k, f.coeff x.1 * (σ^[x.1]) (g.coeff x.2) := by
  cases f with | mk cf =>
  refine Finsupp.induction_linear cf (by
      change ((0 : TwistedPoly R σ) * g).coeff k =
        ∑ x ∈ Finset.antidiagonal k, (0 : TwistedPoly R σ).coeff x.1 * (σ^[x.1]) (g.coeff x.2)
      simp) (fun f₁ f₂ h₁ h₂ ↦ ?_) (fun i a ↦ ?_)
  · change ((⟨f₁⟩ + ⟨f₂⟩ : TwistedPoly R σ) * g).coeff k = _
    rw [add_mul, coeff_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [← add_mul]; rfl
  · cases g with | mk cg =>
    refine Finsupp.induction_linear cg (by
        change (monomial (σ := σ) i a * 0).coeff k =
          ∑ x ∈ Finset.antidiagonal k, (monomial (σ := σ) i a).coeff x.1 *
            (σ^[x.1]) ((0 : TwistedPoly R σ).coeff x.2)
        rw [mul_zero, coeff_zero]; symm
        refine Finset.sum_eq_zero fun x _ ↦ by rw [coeff_zero, ringHom_iterate_zero, mul_zero])
      (fun g₁ g₂ h₁ h₂ ↦ ?_) (fun j b ↦ ?_)
    · change (monomial (σ := σ) i a * (⟨g₁⟩ + ⟨g₂⟩ : TwistedPoly R σ)).coeff k = _
      rw [mul_add, coeff_add]; dsimp only [monomial]
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by
        change _ = _ * (σ^[x.1]) (g₁ x.2 + g₂ x.2)
        rw [ringHom_iterate_add, mul_add]; rfl
    · change (monomial (σ := σ) i a * monomial (σ := σ) j b).coeff k =
        ∑ x ∈ Finset.antidiagonal k, (monomial (σ := σ) i a).coeff x.1 *
          (σ^[x.1]) ((monomial (σ := σ) j b).coeff x.2)
      rw [monomial_mul_monomial, coeff_monomial]
      by_cases hijk : i + j = k
      · simp only [hijk, ↓reduceIte]
        rw [Finset.sum_eq_single (i, j) (fun x hx hne ↦ by
          by_cases h1 : i = x.1
          · have h2 : j ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
            rw [coeff_monomial j b, ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ringHom_iterate_zero, mul_zero]
          · rw [coeff_monomial i a, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul])
          (fun h ↦ absurd (Finset.mem_antidiagonal.mpr hijk) h)]
        rw [coeff_monomial, coeff_monomial]; simp
      · simp only [hijk, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_cases h1 : i = x.1
        · have h2 : j ≠ x.2 := fun h2 ↦ hijk (by rw [h1, h2]; exact Finset.mem_antidiagonal.mp hx)
          rw [coeff_monomial j b, ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ringHom_iterate_zero, mul_zero]
        · rw [coeff_monomial i a, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

theorem coeff_mul_X_pow (f : TwistedPoly R σ) (m k : ℕ) :
    (f * (X σ) ^ m).coeff k = if m ≤ k then f.coeff (k - m) else 0 := by
  rw [coeff_mul]
  by_cases hmk : m ≤ k
  · simp only [hmk, ↓reduceIte]
    rw [Finset.sum_eq_single (k - m, m) (fun x hx hne ↦ by
      have h2 : m ≠ x.2 := fun h2 ↦ hne <| Prod.ext (by
        have := Finset.mem_antidiagonal.mp hx; omega) h2.symm
      rw [coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h h2, ringHom_iterate_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hmk)) h)]
    rw [coeff_X_pow]; simp only [↓reduceIte, ringHom_iterate_one, mul_one]
  · simp only [hmk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h2 : m ≠ x.2 := fun h2 ↦ hmk (by have := Finset.mem_antidiagonal.mp hx; omega)
    rw [coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h h2, ringHom_iterate_zero, mul_zero]

theorem coeff_C_mul (a : R) (f : TwistedPoly R σ) (k : ℕ) :
    (C σ a * f).coeff k = a * f.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (0, k) (fun x hx hne ↦ by
    have h1 : 0 ≠ x.1 := fun h1 ↦ hne <| Prod.ext h1.symm (by
      have := Finset.mem_antidiagonal.mp hx; omega)
    simp [h1]) (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h)]
  simp

/-- Degree of a twisted polynomial (`0` for the zero polynomial). -/
@[expose] def natDegree (f : TwistedPoly R σ) : ℕ := f.coeffs.support.sup id

theorem coeff_eq_zero_of_natDegree_lt {f : TwistedPoly R σ} {n : ℕ} (h : f.natDegree < n) :
    f.coeff n = 0 := by
  by_contra hne
  have hmem : n ∈ f.coeffs.support := Finsupp.mem_support_iff.mpr hne
  exact h.not_ge (Finset.le_sup (f := id) hmem)

theorem natDegree_le_of_coeff_eq_zero {f : TwistedPoly R σ} {n : ℕ}
    (h : ∀ k, n < k → f.coeff k = 0) : f.natDegree ≤ n := by
  refine Finset.sup_le fun k hk ↦ ?_
  by_contra hgt; push Not at hgt
  exact (Finsupp.mem_support_iff.mp hk) (h k hgt)

theorem natDegree_eq_of_coeff {f : TwistedPoly R σ} {n : ℕ} (hn : f.coeff n ≠ 0)
    (hhi : ∀ k, n < k → f.coeff k = 0) : f.natDegree = n :=
  le_antisymm (natDegree_le_of_coeff_eq_zero hhi)
    (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn))

/-- Leading coefficient of a twisted polynomial. -/
@[expose] def leadingCoeff (f : TwistedPoly R σ) : R := f.coeff f.natDegree

/-- Monicity predicate (`leadingCoeff = 1`). -/
@[expose] def Monic (f : TwistedPoly R σ) : Prop := f.leadingCoeff = 1

/-- Construct a twisted polynomial of degree `< n` from a coefficient vector `Fin n → R`. -/
@[expose] def ofFin (σ : R →+* R) (n : ℕ) (c : Fin n → R) : TwistedPoly R σ :=
  ∑ i : Fin n, monomial (i : ℕ) (c i)

theorem coeff_ofFin (n : ℕ) (c : Fin n → R) (k : ℕ) :
    (ofFin σ n c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  rw [ofFin, coeff_sum]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hne ↦ by
      have : (j : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
      simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : (j : ℕ) ≠ k := fun h ↦ hk (h ▸ j.2)
    simp [this]

/-- Functorial ring homomorphism `TwistedPoly R σ →+* TwistedPoly S τ` induced by a commuting
ring hom `ψ : R →+* S` (`τ ∘ ψ = ψ ∘ σ`). -/
@[expose] def map {S : Type*} [Ring S] {τ : S →+* S} (ψ : R →+* S)
    (hcomm : ∀ r, τ (ψ r) = ψ (σ r)) : TwistedPoly R σ →+* TwistedPoly S τ where
  toFun f := ⟨f.coeffs.mapRange ψ (map_zero ψ)⟩
  map_one' := by
    ext k; change ψ ((1 : TwistedPoly R σ).coeff k) = (1 : TwistedPoly S τ).coeff k
    rw [coeff_one, coeff_one]; split_ifs <;> simp
  map_zero' := by ext k; change ψ 0 = 0; exact map_zero ψ
  map_add' f g := by
    ext k; change ψ (f.coeff k + g.coeff k) = ψ (f.coeff k) + ψ (g.coeff k); exact map_add ψ _ _
  map_mul' f g := by
    have hiter : ∀ (n : ℕ) (r : R), (τ^[n]) (ψ r) = ψ ((σ^[n]) r) := fun n ↦ by
      induction n with
      | zero => intro r; rfl
      | succ k ih => intro r; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, hcomm]
    ext k
    change ψ ((f * g).coeff k) = _
    rw [coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ψ (f.coeff x.1 * (σ^[x.1]) (g.coeff x.2)) = ψ (f.coeff x.1) * (τ^[x.1]) (ψ (g.coeff x.2))
    rw [map_mul, hiter]

@[simp] theorem coeff_map {S : Type*} [Ring S] {τ : S →+* S} (ψ : R →+* S)
    (hcomm : ∀ r, τ (ψ r) = ψ (σ r)) (f : TwistedPoly R σ) (k : ℕ) :
    (map ψ hcomm f).coeff k = ψ (f.coeff k) := rfl

/-- Evaluation of a twisted polynomial `f ∈ TwistedPoly R σ` at an additive endomorphism
`F : M →+ M` (`m ↦ ∑_i f_i • F^i(m)`). -/
@[expose] def evalOp {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M)
    (f : TwistedPoly R σ) : M →+ M where
  toFun m := f.coeffs.sum fun i a ↦ a • (F^[i]) m
  map_zero' := by
    have hFz (i : ℕ) : (F^[i]) 0 = 0 := by
      induction i with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [hFz]
  map_add' m₁ m₂ := by
    have hFa (i : ℕ) : (F^[i]) (m₁ + m₂) = (F^[i]) m₁ + (F^[i]) m₂ := by
      induction i with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun i a ↦ by rw [hFa, smul_add]

theorem evalOp_zero {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M) (m : M) :
    evalOp (σ := σ) F 0 m = 0 := by
  change (0 : ℕ →₀ R).sum (fun i a ↦ a • (F^[i]) m) = 0; simp

theorem evalOp_add {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M)
    (f g : TwistedPoly R σ) (m : M) :
    evalOp F (f + g) m = evalOp F f m + evalOp F g m := by
  change (f.coeffs + g.coeffs).sum (fun i a ↦ a • (F^[i]) m) = _
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

theorem evalOp_monomial {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M) (i : ℕ) (a : R)
    (m : M) : evalOp (σ := σ) F (monomial i a) m = a • (F^[i]) m := by
  simp [evalOp, monomial]

theorem evalOp_C {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M) (a : R) (m : M) :
    evalOp F (C σ a) m = a • m := by
  change evalOp (σ := σ) F (monomial 0 a) m = a • m
  rw [evalOp_monomial]; simp

theorem evalOp_X {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M) (m : M) :
    evalOp F (X σ) m = F m := by
  change evalOp (σ := σ) F (monomial 1 1) m = F m
  rw [evalOp_monomial]; simp

theorem evalOp_mul {M : Type*} [AddCommGroup M] [Module R M] (F : M →+ M)
    (hF : ∀ r m, F (r • m) = σ r • F m) (f g : TwistedPoly R σ) (m : M) :
    evalOp F (f * g) m = evalOp F f (evalOp F g m) := by
  have hF_iter (i : ℕ) (r : R) (x : M) : (F^[i]) (r • x) = (σ^[i]) r • (F^[i]) x := by
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, hF]
  cases f with | mk cf =>
  refine Finsupp.induction_linear cf (by
      change evalOp F (0 * g) m = evalOp F 0 (evalOp F g m)
      rw [zero_mul, evalOp_zero, evalOp_zero]) (fun f₁ f₂ h₁ h₂ ↦ ?_) (fun i a ↦ ?_)
  · change evalOp F ((⟨f₁⟩ + ⟨f₂⟩) * g) m = evalOp F (⟨f₁⟩ + ⟨f₂⟩) _
    rw [add_mul, evalOp_add, evalOp_add, h₁, h₂]
  · cases g with | mk cg =>
    refine Finsupp.induction_linear cg (by
        change evalOp F (monomial i a * 0) m = evalOp F (monomial i a) (evalOp F 0 m)
        rw [mul_zero, evalOp_zero, map_zero]) (fun g₁ g₂ h₁ h₂ ↦ ?_) (fun j b ↦ ?_)
    · change evalOp F (monomial i a * (⟨g₁⟩ + ⟨g₂⟩)) m =
        evalOp F (monomial i a) (evalOp F (⟨g₁⟩ + ⟨g₂⟩) m)
      rw [mul_add, evalOp_add, evalOp_add, map_add]; dsimp only [monomial]; rw [h₁, h₂]
    · change evalOp F (monomial i a * monomial j b) m =
        evalOp F (monomial i a) (evalOp F (monomial j b) m)
      rw [monomial_mul_monomial, evalOp_monomial, evalOp_monomial, evalOp_monomial, hF_iter,
        smul_smul, Function.iterate_add_apply]

end RingOps

section Adjoint

variable {R : Type*} [CommRing R]

/-- Anti-isomorphism `TwistedPoly R σ → TwistedPoly R σ⁻¹` sending `∑ a_i S^i` to
`∑ σ^{-i}(a_i) T^i`, reversing multiplication `(f * g)^† = g^† * f^†`. -/
@[expose] def adjoint (σ : R ≃+* R) (f : TwistedPoly R σ.toRingHom) :
    TwistedPoly R σ.symm.toRingHom :=
  ⟨f.coeffs.sum fun i a ↦ Finsupp.single i ((σ.symm.toRingHom^[i]) a)⟩

@[simp] theorem coeff_adjoint (σ : R ≃+* R) (f : TwistedPoly R σ.toRingHom) (k : ℕ) :
    (adjoint σ f).coeff k = (σ.symm.toRingHom^[k]) (f.coeff k) := by
  cases f with | mk cf =>
  refine Finsupp.induction_linear cf (by
      change ((0 : ℕ →₀ R).sum fun i a ↦ Finsupp.single i ((σ.symm.toRingHom^[i]) a)) k =
        (σ.symm.toRingHom^[k]) 0
      rw [Finsupp.sum_zero_index, ringHom_iterate_zero]; rfl) (fun f₁ f₂ h₁ h₂ ↦ ?_) (fun i a ↦ ?_)
  · change ((f₁ + f₂).sum _ : ℕ →₀ R) k = _
    rw [Finsupp.sum_add_index' (fun _ ↦ by rw [ringHom_iterate_zero, Finsupp.single_zero])
      (fun _ _ _ ↦ by rw [ringHom_iterate_add, Finsupp.single_add])]
    change (adjoint σ ⟨f₁⟩).coeff k + (adjoint σ ⟨f₂⟩).coeff k =
      (σ.symm.toRingHom^[k]) (f₁ k + f₂ k)
    rw [h₁, h₂, ringHom_iterate_add]; rfl
  · change ((Finsupp.single i a).sum _ : ℕ →₀ R) k =
      (σ.symm.toRingHom^[k]) (Finsupp.single i a k)
    rw [Finsupp.sum_single_index (by rw [ringHom_iterate_zero, Finsupp.single_zero]),
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : i = k
    · subst h; simp
    · simp only [h, ↓reduceIte]; exact (ringHom_iterate_zero σ.symm.toRingHom k).symm

theorem adjoint_adjoint (σ : R ≃+* R) (f : TwistedPoly R σ.toRingHom) :
    adjoint σ.symm (adjoint σ f) = f := by
  ext k; rw [coeff_adjoint, coeff_adjoint]
  exact Function.LeftInverse.iterate σ.apply_symm_apply k (f.coeff k)

theorem adjoint_mul (σ : R ≃+* R) (f g : TwistedPoly R σ.toRingHom) :
    adjoint σ (f * g) = adjoint σ g * adjoint σ f := by
  have hcomm (i j : ℕ) (a : R) :
      (σ.symm.toRingHom^[i + j]) ((σ.toRingHom^[i]) a) = (σ.symm.toRingHom^[j]) a := by
    rw [add_comm, Function.iterate_add_apply]
    exact congrArg (σ.symm.toRingHom^[j]) (Function.LeftInverse.iterate σ.symm_apply_apply i a)
  ext k
  rw [coeff_adjoint, coeff_mul, coeff_mul, ringHom_iterate_sum]
  refine Finset.sum_bij (fun x _ ↦ (x.2, x.1))
    (fun x hx ↦ Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hx))
    (fun x _ y _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun y hy ↦ ⟨(y.2, y.1), Finset.mem_antidiagonal.mpr (by
      rw [add_comm]; exact Finset.mem_antidiagonal.mp hy), rfl⟩)
    fun x hx ↦ ?_
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  rw [coeff_adjoint, coeff_adjoint, ringHom_iterate_mul, ← hsum, hcomm,
    ← Function.iterate_add_apply, add_comm x.2 x.1, mul_comm]

theorem natDegree_adjoint (σ : R ≃+* R) (f : TwistedPoly R σ.toRingHom) :
    (adjoint σ f).natDegree = f.natDegree := by
  have hsupp : (adjoint σ f).coeffs.support = f.coeffs.support := by
    ext k; simp only [Finsupp.mem_support_iff, ne_eq]
    change (adjoint σ f).coeff k ≠ 0 ↔ f.coeff k ≠ 0
    rw [coeff_adjoint]
    constructor
    · intro h h0; exact h (by rw [h0]; exact ringHom_iterate_zero σ.symm.toRingHom k)
    · intro h h0; exact h <| by
        have := congrArg (σ.toRingHom^[k]) h0
        rw [show (σ.toRingHom^[k]) ((σ.symm.toRingHom^[k]) (f.coeff k)) = f.coeff k from
            Function.LeftInverse.iterate σ.apply_symm_apply k (f.coeff k),
          ringHom_iterate_zero σ.toRingHom k] at this
        exact this
  simp [natDegree, hsupp]

theorem monic_adjoint (σ : R ≃+* R) {f : TwistedPoly R σ.toRingHom} (hf : f.Monic) :
    (adjoint σ f).Monic := by
  rw [Monic, leadingCoeff, natDegree_adjoint, coeff_adjoint, show f.coeff f.natDegree = 1 from hf]
  exact ringHom_iterate_one σ.symm.toRingHom f.natDegree

end Adjoint

end TwistedPoly

end TwistedPolyRing

end PaperLib.NumberTheory.LocalField.FarguesSlopeFiltration
