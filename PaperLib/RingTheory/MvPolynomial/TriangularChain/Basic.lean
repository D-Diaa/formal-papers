module

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Triangular Chains, Main Variables, Initials, and Resultants

This module establishes the foundational algebraic infrastructure for ordered multivariate
polynomials `MvPolynomial (Fin n) R` (`X 0 < X 1 < ⋯ < X (n - 1)`), variable splitting, main
variables, initials, main-variable partial derivatives, variable resultants, iterated resultants,
regularity modulo an ideal, triangular sets, saturated ideals, and quasi-components.

## Main declarations

* `PaperLib.MvPolynomial.splitVarEquiv`, `PaperLib.MvPolynomial.splitVarEquiv_X_self`,
  `PaperLib.MvPolynomial.splitVarEquiv_X_ne`, `PaperLib.MvPolynomial.splitVarEquiv_C`,
  `PaperLib.MvPolynomial.splitVarEquiv_symm_C_mul_X_pow`,
  `PaperLib.MvPolynomial.aeval_eq_eval_splitVarEquiv`:
  `R`-algebra equivalence isolating variable `v : Fin n` as the univariate indeterminate over the
  remaining variables `{j : Fin n // j ≠ v}`.
* `PaperLib.MvPolynomial.mainVar`, `PaperLib.MvPolynomial.degVar`,
  `PaperLib.MvPolynomial.init`, `PaperLib.MvPolynomial.mainDeriv`,
  `PaperLib.MvPolynomial.splitVarEquiv_pderiv`, `PaperLib.MvPolynomial.vars_init_subset`,
  `PaperLib.MvPolynomial.vars_mainDeriv_subset`, `PaperLib.MvPolynomial.degVar_mainDeriv`,
  `PaperLib.MvPolynomial.mainDeriv_ne_zero`: main variable (`Option (Fin n)`), degree in a
  variable, initial, and main-variable partial derivative.
* `PaperLib.MvPolynomial.varResultant`, `PaperLib.MvPolynomial.vars_varResultant_subset`,
  `PaperLib.MvPolynomial.varResultant_mem_ideal_span`,
  `PaperLib.MvPolynomial.init_dvd_varResultant_mainDeriv`,
  `PaperLib.MvPolynomial.varResultant_eq_pow_of_notMem_vars`,
  `PaperLib.MvPolynomial.aeval_varResultant_eq_zero_iff`,
  `PaperLib.MvPolynomial.iteratedResultant`, `PaperLib.MvPolynomial.iteratedResultant_empty`,
  `PaperLib.MvPolynomial.iteratedResultant_mem_ideal_span`,
  `PaperLib.MvPolynomial.vars_iteratedResultant_subset`: Sylvester resultants in a distinguished
  variable and iterated resultants along a finite polynomial family.
* `PaperLib.MvPolynomial.IsRegularMod`, `PaperLib.Ideal.IsPrime.isRegularMod_iff`,
  `PaperLib.MvPolynomial.isRegularMod_iff_elemSaturation_eq`,
  `PaperLib.MvPolynomial.IsTriangularSet`, `PaperLib.MvPolynomial.initProd`,
  `PaperLib.MvPolynomial.satIdeal`, `PaperLib.MvPolynomial.quasiComponent`,
  `PaperLib.MvPolynomial.quasiComponent_subset_zeroLocus_satIdeal`,
  `PaperLib.MvPolynomial.isRegularMod_initProd_satIdeal`: regularity modulo an ideal, triangular
  sets, principal-initial saturation, and quasi-components.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Variable splitting -/

section SplitVar

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- The `R`-algebra equivalence isolating variable `v : Fin n` as the univariate polynomial
indeterminate over the remaining variables `{j : Fin n // j ≠ v}`. -/
def splitVarEquiv (v : Fin n) :
    MvPolynomial (Fin n) R ≃ₐ[R] Polynomial (MvPolynomial {j : Fin n // j ≠ v} R) :=
  (renameEquiv R (Equiv.optionSubtypeNe v).symm).trans
    (optionEquivLeft R {j : Fin n // j ≠ v})

/-- Definitional formula for `PaperLib.MvPolynomial.splitVarEquiv`. -/
theorem splitVarEquiv_def (v : Fin n) :
    splitVarEquiv R v =
      (renameEquiv R (Equiv.optionSubtypeNe v).symm).trans
        (optionEquivLeft R {j : Fin n // j ≠ v}) := by
  rfl

/-- Splitting at `v` sends the distinguished indeterminate `X v` to `Polynomial.X`. -/
@[simp, grind =]
theorem splitVarEquiv_X_self (v : Fin n) :
    splitVarEquiv R v (X v) = Polynomial.X := by
  simp [splitVarEquiv_def]

/-- Splitting at `v` sends an indeterminate `X j` with `j ≠ v` to the constant polynomial
`Polynomial.C (X ⟨j, hj⟩)`. -/
@[simp, grind =]
theorem splitVarEquiv_X_ne (v : Fin n) {j : Fin n} (hj : j ≠ v) :
    splitVarEquiv R v (X j) = Polynomial.C (X ⟨j, hj⟩) := by
  simp [splitVarEquiv_def, Equiv.optionSubtypeNe_symm_of_ne hj]

/-- Splitting at `v` sends a scalar constant `C r` to `Polynomial.C (C r)`. -/
@[simp, grind =]
theorem splitVarEquiv_C (v : Fin n) (r : R) :
    splitVarEquiv R v (C r) = Polynomial.C (C r) := by
  simp [splitVarEquiv_def]

/-- Splitting at `v` sends `rename Subtype.val q` to the constant polynomial `Polynomial.C q`. -/
@[simp, grind =]
theorem splitVarEquiv_rename_val (v : Fin n) (q : MvPolynomial {j : Fin n // j ≠ v} R) :
    splitVarEquiv R v (rename Subtype.val q) = Polynomial.C q := by
  have hcomp : ((Equiv.optionSubtypeNe v).symm ∘ Subtype.val :
      {j : Fin n // j ≠ v} → Option {j : Fin n // j ≠ v}) = some := by
    funext j
    exact Equiv.optionSubtypeNe_symm_of_ne j.2
  rw [splitVarEquiv_def, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename, hcomp]
  apply (optionEquivLeft R {j : Fin n // j ≠ v}).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  change rename some q = Polynomial.aevalTower (rename some) (X none) (Polynomial.C q)
  rw [Polynomial.aevalTower_C]

/-- The inverse of `splitVarEquiv R v` sends a constant polynomial `Polynomial.C q` to
`rename Subtype.val q`. -/
@[simp, grind =]
theorem splitVarEquiv_symm_C (v : Fin n) (q : MvPolynomial {j : Fin n // j ≠ v} R) :
    (splitVarEquiv R v).symm (Polynomial.C q) = rename Subtype.val q :=
  (splitVarEquiv R v).injective (by simp)

/-- The inverse of `splitVarEquiv R v` sends `Polynomial.X` to `X v`. -/
@[simp, grind =]
theorem splitVarEquiv_symm_X (v : Fin n) :
    (splitVarEquiv R v).symm Polynomial.X = X v :=
  (splitVarEquiv R v).injective (by simp)

/-- The inverse of `splitVarEquiv R v` sends `Polynomial.C q * Polynomial.X ^ k` to
`rename Subtype.val q * X v ^ k`. -/
theorem splitVarEquiv_symm_C_mul_X_pow (v : Fin n)
    (q : MvPolynomial {j : Fin n // j ≠ v} R) (k : ℕ) :
    (splitVarEquiv R v).symm (Polynomial.C q * Polynomial.X ^ k) =
      rename Subtype.val q * X v ^ k := by
  simp [map_mul, map_pow]

variable {R}

/-- Evaluating `p` at `x : Fin n → S` agrees with mapping coefficients of `splitVarEquiv R v p`
by `aeval (x ∘ Subtype.val)` and evaluating at `x v`. -/
theorem aeval_eq_eval_splitVarEquiv {S : Type*} [CommSemiring S] [Algebra R S] (v : Fin n)
    (x : Fin n → S) (p : MvPolynomial (Fin n) R) :
    aeval x p =
      Polynomial.eval (x v)
        ((splitVarEquiv R v p).map (aeval (R := R) (x ∘ Subtype.val)).toRingHom) := by
  induction p using _root_.MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rcases eq_or_ne j v with rfl | hj
    · simp [hp]
    · simp [hp, hj]

/-- Evaluating `p` at `Function.update x v yv` agrees with mapping coefficients of
`splitVarEquiv R v p` by `aeval (x ∘ Subtype.val)` and evaluating at `yv`. -/
theorem aeval_update_eq_eval_splitVarEquiv {S : Type*} [CommSemiring S] [Algebra R S]
    (v : Fin n) (x : Fin n → S) (yv : S) (p : MvPolynomial (Fin n) R) :
    aeval (Function.update x v yv) p =
      Polynomial.eval yv
        ((splitVarEquiv R v p).map (aeval (R := R) (x ∘ Subtype.val)).toRingHom) := by
  rw [aeval_eq_eval_splitVarEquiv v (Function.update x v yv) p, Function.update_self]
  have hcomp : Function.update x v yv ∘ (Subtype.val : {j : Fin n // j ≠ v} → Fin n) =
      x ∘ Subtype.val := by
    funext j
    exact Function.update_of_ne j.2 yv x
  rw [hcomp]

private lemma coeff_coeff_splitVarEquiv (v : Fin n) (p : MvPolynomial (Fin n) R) (k : ℕ)
    (d : {j : Fin n // j ≠ v} →₀ ℕ) :
    ((splitVarEquiv R v p).coeff k).coeff d =
      p.coeff ((d.optionElim k).mapDomain (Equiv.optionSubtypeNe v)) := by
  rw [splitVarEquiv_def, AlgEquiv.trans_apply, renameEquiv_apply, optionEquivLeft_coeff_coeff]
  have hmap : d.optionElim k =
      ((d.optionElim k).mapDomain (Equiv.optionSubtypeNe v)).mapDomain
        (Equiv.optionSubtypeNe v).symm := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  conv_rhs => rw [← coeff_rename_mapDomain _ (Equiv.optionSubtypeNe v).symm.injective, ← hmap]

private lemma vars_coeff_splitVarEquiv_subset (v : Fin n) (p : MvPolynomial (Fin n) R)
    (k : ℕ) {i : {j : Fin n // j ≠ v}} (hi : i ∈ ((splitVarEquiv R v p).coeff k).vars) :
    i.1 ∈ p.vars := by
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  rw [mem_support_iff, coeff_coeff_splitVarEquiv] at hd
  refine (mem_vars_iff_mem_support i.1).mpr ⟨_, mem_support_iff.mpr hd, ?_⟩
  rw [Finsupp.mem_support_iff] at hid ⊢
  rw [← Equiv.optionSubtypeNe_some v i,
    Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe v).injective]
  simpa using hid

end SplitVar

/-! ### 2. Main variable, variable degree, initial, and main derivative -/

section MainVarAndInit

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The main variable of `p : MvPolynomial (Fin n) R`, returning `some v` for the largest variable
appearing in `p`, or `none` if `p` is constant. -/
def mainVar (p : MvPolynomial (Fin n) R) : Option (Fin n) :=
  if h : p.vars.Nonempty then some (p.vars.max' h) else none

/-- Definitional formula for `PaperLib.MvPolynomial.mainVar`. -/
theorem mainVar_def (p : MvPolynomial (Fin n) R) :
    mainVar p = if h : p.vars.Nonempty then some (p.vars.max' h) else none := by
  rfl

/-- `mainVar p = none` if and only if `p` has no variables. -/
@[simp, grind =]
theorem mainVar_eq_none_iff {p : MvPolynomial (Fin n) R} :
    mainVar p = none ↔ p.vars = ∅ := by
  rw [mainVar_def]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- `mainVar p = some v` if and only if `v` appears in `p` and bounds every variable of `p`. -/
theorem mainVar_eq_some_iff {p : MvPolynomial (Fin n) R} {v : Fin n} :
    mainVar p = some v ↔ v ∈ p.vars ∧ ∀ j ∈ p.vars, j ≤ v := by
  rw [mainVar_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun hv ↦ hv ▸ ⟨Finset.max'_mem _ h, fun j hj ↦ Finset.le_max' _ j hj⟩,
      fun ⟨hv, hle⟩ ↦ le_antisymm (Finset.max'_le _ _ _ hle) (Finset.le_max' _ v hv)⟩
  · exact ⟨fun hno ↦ False.elim hno, fun ⟨hv, _⟩ ↦ absurd ⟨v, hv⟩ h⟩

/-- Every variable appearing in `p` is at most its main variable. -/
theorem le_of_mem_vars_of_mainVar_eq_some {p : MvPolynomial (Fin n) R} {v j : Fin n}
    (hp : mainVar p = some v) (hj : j ∈ p.vars) : j ≤ v :=
  (mainVar_eq_some_iff.mp hp).2 j hj

/-- When `mainVar p = some v`, the main variable `v` belongs to `p.vars`. -/
theorem mainVar_mem_vars_of_mainVar_eq_some {p : MvPolynomial (Fin n) R} {v : Fin n}
    (hp : mainVar p = some v) : v ∈ p.vars :=
  (mainVar_eq_some_iff.mp hp).1

/-- `mainVar p` is `some` if and only if `p.vars` is nonempty. -/
theorem isSome_mainVar_iff {p : MvPolynomial (Fin n) R} :
    (mainVar p).isSome ↔ p.vars.Nonempty := by
  rw [mainVar_def]
  split_ifs with h <;> simp [h]

/-- A polynomial with a main variable is nonzero. -/
theorem ne_zero_of_isSome_mainVar {p : MvPolynomial (Fin n) R} (hp : (mainVar p).isSome) :
    p ≠ 0 := by
  intro h0
  rw [h0] at hp
  simp [isSome_mainVar_iff] at hp

/-- The main variable of a constant polynomial is `none`. -/
@[simp, grind =]
theorem mainVar_C (r : R) : mainVar (C r : MvPolynomial (Fin n) R) = none := by
  simp

/-- The main variable of `0` is `none`. -/
@[simp, grind =]
theorem mainVar_zero : mainVar (0 : MvPolynomial (Fin n) R) = none := by
  simp

/-- The main variable of `1` is `none`. -/
@[simp, grind =]
theorem mainVar_one : mainVar (1 : MvPolynomial (Fin n) R) = none := by
  simp

/-- Over a nontrivial coefficient ring, the main variable of `X v` is `some v`. -/
@[simp, grind =]
theorem mainVar_X [Nontrivial R] (v : Fin n) :
    mainVar (X v : MvPolynomial (Fin n) R) = some v := by
  rw [mainVar_eq_some_iff]
  simp

/-- The degree of `p` with respect to the distinguished variable `v : Fin n`. -/
def degVar (v : Fin n) (p : MvPolynomial (Fin n) R) : ℕ :=
  (splitVarEquiv R v p).natDegree

/-- Definitional formula for `PaperLib.MvPolynomial.degVar`. -/
theorem degVar_def (v : Fin n) (p : MvPolynomial (Fin n) R) :
    degVar v p = (splitVarEquiv R v p).natDegree := by
  rfl

/-- `degVar v p` agrees with Mathlib's `p.degreeOf v`. -/
theorem degVar_eq_degreeOf (v : Fin n) (p : MvPolynomial (Fin n) R) :
    degVar v p = p.degreeOf v := by
  rw [degVar_def, splitVarEquiv_def]
  exact (degreeOf_eq_natDegree v p).symm

/-- The degree of `0` in any variable is `0`. -/
@[simp, grind =]
theorem degVar_zero (v : Fin n) : degVar v (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [degVar_def]

/-- The degree of a constant polynomial `C r` in any variable is `0`. -/
@[simp, grind =]
theorem degVar_C (v : Fin n) (r : R) : degVar v (C r : MvPolynomial (Fin n) R) = 0 := by
  simp [degVar_def]

/-- Over a nontrivial coefficient ring, `X v` has degree `1` in `v`. -/
@[simp, grind =]
theorem degVar_X_self [Nontrivial R] (v : Fin n) :
    degVar v (X v : MvPolynomial (Fin n) R) = 1 := by
  simp [degVar_def]

/-- `degVar v p = 0` if and only if `v` does not appear in `p`. -/
theorem degVar_eq_zero_iff_notMem_vars {v : Fin n} {p : MvPolynomial (Fin n) R} :
    degVar v p = 0 ↔ v ∉ p.vars := by
  rw [degVar_eq_degreeOf, mem_vars_iff_degreeOf_ne_zero, not_not]

/-- A polynomial with main variable `v` has degree at least `1` in `v`. -/
theorem degVar_pos_of_mainVar_eq_some {p : MvPolynomial (Fin n) R} {v : Fin n}
    (hp : mainVar p = some v) : 1 ≤ degVar v p := by
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero
    (mt degVar_eq_zero_iff_notMem_vars.mp (not_not.mpr (mainVar_mem_vars_of_mainVar_eq_some hp))))

/-- The initial (leading coefficient with respect to the main variable) of `p`, returning `p`
itself when `p` is constant. -/
def init (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  if h : p.vars.Nonempty then
    rename Subtype.val (splitVarEquiv R (p.vars.max' h) p).leadingCoeff
  else
    p

/-- Definitional formula for `PaperLib.MvPolynomial.init`. -/
theorem init_def (p : MvPolynomial (Fin n) R) :
    init p =
      if h : p.vars.Nonempty then
        rename Subtype.val (splitVarEquiv R (p.vars.max' h) p).leadingCoeff
      else
        p := by
  rfl

/-- If `p` has no variables, then `init p = p`. -/
theorem init_eq_of_vars_empty {p : MvPolynomial (Fin n) R} (hp : p.vars = ∅) :
    init p = p := by
  rw [init_def, dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hp)]

/-- If `mainVar p = none`, then `init p = p`. -/
theorem init_eq_of_mainVar_eq_none {p : MvPolynomial (Fin n) R} (hp : mainVar p = none) :
    init p = p :=
  init_eq_of_vars_empty (mainVar_eq_none_iff.mp hp)

/-- If `mainVar p = some v`, then `init p` is the leading coefficient of `splitVarEquiv R v p`
embedded back into `MvPolynomial (Fin n) R`. -/
theorem init_eq_of_mainVar_eq_some {p : MvPolynomial (Fin n) R} {v : Fin n}
    (hp : mainVar p = some v) :
    init p = rename Subtype.val (splitVarEquiv R v p).leadingCoeff := by
  have hne : p.vars.Nonempty := ⟨v, mainVar_mem_vars_of_mainVar_eq_some hp⟩
  have hmax : p.vars.max' hne = v := by
    have hm := hp
    rw [mainVar_def, dite_eq_left hne] at hm
    exact Option.some.inj hm
  rw [init_def, dite_eq_left hne, hmax]

/-- The initial of a constant polynomial `C r` is `C r`. -/
@[simp, grind =]
theorem init_C (r : R) : init (C r : MvPolynomial (Fin n) R) = C r :=
  init_eq_of_vars_empty vars_C

/-- The initial of `0` is `0`. -/
@[simp, grind =]
theorem init_zero : init (0 : MvPolynomial (Fin n) R) = 0 :=
  init_eq_of_vars_empty vars_0

/-- The initial of `1` is `1`. -/
@[simp, grind =]
theorem init_one : init (1 : MvPolynomial (Fin n) R) = 1 :=
  init_eq_of_vars_empty vars_one

/-- Over a nontrivial coefficient ring, the initial of `X v` is `1`. -/
@[simp, grind =]
theorem init_X [Nontrivial R] (v : Fin n) :
    init (X v : MvPolynomial (Fin n) R) = 1 := by
  rw [init_eq_of_mainVar_eq_some (mainVar_X v), splitVarEquiv_X_self, Polynomial.leadingCoeff_X,
    map_one]

/-- When `mainVar p = some v`, every variable appearing in `init p` belongs to `p.vars.erase v`. -/
theorem vars_init_subset_erase {p : MvPolynomial (Fin n) R} {v : Fin n}
    (hp : mainVar p = some v) : (init p).vars ⊆ p.vars.erase v := by
  intro j hj
  rw [init_eq_of_mainVar_eq_some hp] at hj
  obtain ⟨i, hi, rfl⟩ := mem_vars_rename Subtype.val _ hj
  exact Finset.mem_erase.mpr ⟨i.2, vars_coeff_splitVarEquiv_subset v p _ hi⟩

/-- When `mainVar p = some v`, every variable appearing in `init p` is strictly less than `v`. -/
theorem vars_init_subset {p : MvPolynomial (Fin n) R} {v : Fin n} (hp : mainVar p = some v) :
    ∀ j ∈ (init p).vars, j < v := by
  intro j hj
  have hmem := vars_init_subset_erase hp hj
  exact lt_of_le_of_ne (le_of_mem_vars_of_mainVar_eq_some hp (Finset.mem_of_mem_erase hmem))
    (Finset.ne_of_mem_erase hmem)

/-- The initial of any nonzero polynomial is nonzero. -/
theorem init_ne_zero_of_ne_zero {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) : init p ≠ 0 := by
  by_cases h : p.vars.Nonempty
  · obtain ⟨v, hv⟩ : ∃ v, mainVar p = some v := ⟨p.vars.max' h, by rw [mainVar_def, dite_eq_left h]⟩
    rw [init_eq_of_mainVar_eq_some hv, ne_eq,
      rename_eq_zero_iff_of_injective _ Subtype.val_injective,
      Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    exact hp
  · rwa [init_def, dite_eq_right h]

/-- The partial derivative of `p` with respect to its main variable, returning `0` if `p` is
constant. -/
def mainDeriv (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  match mainVar p with
  | none => 0
  | some v => pderiv v p

/-- Definitional formula for `PaperLib.MvPolynomial.mainDeriv`. -/
theorem mainDeriv_def (p : MvPolynomial (Fin n) R) :
    mainDeriv p = match mainVar p with | none => 0 | some v => pderiv v p := by
  rfl

/-- If `mainVar p = none`, then `mainDeriv p = 0`. -/
theorem mainDeriv_eq_zero_of_mainVar_eq_none {p : MvPolynomial (Fin n) R} (hp : mainVar p = none) :
    mainDeriv p = 0 := by
  rw [mainDeriv_def, hp]

/-- If `mainVar p = some v`, then `mainDeriv p = pderiv v p`. -/
theorem mainDeriv_eq_pderiv_of_mainVar_eq_some {p : MvPolynomial (Fin n) R} {v : Fin n}
    (hp : mainVar p = some v) : mainDeriv p = pderiv v p := by
  rw [mainDeriv_def, hp]

/-- The main derivative of a constant polynomial is `0`. -/
@[simp, grind =]
theorem mainDeriv_C (r : R) : mainDeriv (C r : MvPolynomial (Fin n) R) = 0 :=
  mainDeriv_eq_zero_of_mainVar_eq_none (mainVar_C r)

/-- The main derivative of `0` is `0`. -/
@[simp, grind =]
theorem mainDeriv_zero : mainDeriv (0 : MvPolynomial (Fin n) R) = 0 :=
  mainDeriv_eq_zero_of_mainVar_eq_none mainVar_zero

/-- Variable splitting intertwines `pderiv v` with univariate `Polynomial.derivative`. -/
theorem splitVarEquiv_pderiv (v : Fin n) (p : MvPolynomial (Fin n) R) :
    splitVarEquiv R v (pderiv v p) = (splitVarEquiv R v p).derivative := by
  induction p using _root_.MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [pderiv_mul, map_add, map_mul, hp, Polynomial.derivative_mul]
    rcases eq_or_ne j v with rfl | hj
    · simp
    · simp [hj]

/-- The main derivative of `p` involves only variables of `p`. -/
theorem vars_mainDeriv_subset (p : MvPolynomial (Fin n) R) : (mainDeriv p).vars ⊆ p.vars := by
  rcases h : mainVar p with _ | v
  · simp [mainDeriv_eq_zero_of_mainVar_eq_none h]
  · rw [mainDeriv_eq_pderiv_of_mainVar_eq_some h]
    intro j hj
    obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).mp hj
    rw [mem_support_iff, coeff_pderiv] at hd
    have hne : p.coeff (d + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hd
    refine (mem_vars_iff_mem_support j).mpr ⟨d + Finsupp.single v 1, mem_support_iff.mpr hne, ?_⟩
    rw [Finsupp.mem_support_iff] at hjd ⊢
    simp [hjd]

end MainVarAndInit

section MainDerivCharZero

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

/-- Over a field of characteristic zero, if `mainVar p = some v`, then differentiating `p` with
respect to `v` drops `degVar v` by `1`. -/
theorem degVar_mainDeriv {p : MvPolynomial (Fin n) k} {v : Fin n} (hp : mainVar p = some v) :
    degVar v (mainDeriv p) = degVar v p - 1 := by
  rw [degVar_def, mainDeriv_eq_pderiv_of_mainVar_eq_some hp, splitVarEquiv_pderiv,
    Polynomial.natDegree_derivative, degVar_def]

/-- Over a field of characteristic zero, any polynomial with a main variable has nonzero main
derivative. -/
theorem mainDeriv_ne_zero {p : MvPolynomial (Fin n) k} {v : Fin n} (hp : mainVar p = some v) :
    mainDeriv p ≠ 0 := by
  rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hp]
  intro h0
  have hderiv : (splitVarEquiv k v p).derivative = 0 := by
    rw [← splitVarEquiv_pderiv, h0, map_zero]
  have hdeg : (splitVarEquiv k v p).natDegree = 0 := Polynomial.derivative_eq_zero.mp hderiv
  exact Nat.not_le.mpr (degVar_pos_of_mainVar_eq_some hp) (by rw [degVar_def, hdeg])

end MainDerivCharZero

/-! ### 3. Regularity modulo an ideal and triangular sets -/

section RegularAndTriangular

variable {R σ : Type*} [CommSemiring R]

/-- A polynomial `p` is *regular modulo an ideal `I`* if `p ∉ I` and `p` is a nonzerodivisor in
the quotient modulo `I` (`p * q ∈ I → q ∈ I`). -/
def IsRegularMod (p : MvPolynomial σ R) (I : Ideal (MvPolynomial σ R)) : Prop :=
  p ∉ I ∧ ∀ q, p * q ∈ I → q ∈ I

/-- Definitional equality for `PaperLib.MvPolynomial.IsRegularMod`. -/
theorem isRegularMod_def (p : MvPolynomial σ R) (I : Ideal (MvPolynomial σ R)) :
    IsRegularMod p I = (p ∉ I ∧ ∀ q, p * q ∈ I → q ∈ I) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsRegularMod`. -/
theorem isRegularMod_iff {p : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)} :
    IsRegularMod p I ↔ p ∉ I ∧ ∀ q, p * q ∈ I → q ∈ I := by
  exact Iff.rfl

/-- If `p` is regular modulo `I`, then `p ∉ I`. -/
theorem IsRegularMod.notMem {p : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)}
    (hp : IsRegularMod p I) : p ∉ I :=
  hp.1

/-- If `p` is regular modulo `I` and `p * q ∈ I`, then `q ∈ I`. -/
theorem IsRegularMod.mem_of_mul_mem {p q : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)}
    (hp : IsRegularMod p I) (hpq : p * q ∈ I) : q ∈ I :=
  hp.2 q hpq

/-- Any ideal admitting a regular element modulo it is proper (`I ≠ ⊤`). -/
theorem IsRegularMod.ne_top {p : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)}
    (hp : IsRegularMod p I) : I ≠ ⊤ :=
  fun htop ↦ hp.notMem (htop ▸ Submodule.mem_top)

/-- `0` is never regular modulo any ideal. -/
@[simp]
theorem isRegularMod_zero_iff (I : Ideal (MvPolynomial σ R)) :
    ¬ IsRegularMod (0 : MvPolynomial σ R) I :=
  fun h ↦ h.notMem I.zero_mem

/-- `1` is regular modulo `I` if and only if `I ≠ ⊤`. -/
@[simp]
theorem isRegularMod_one_iff (I : Ideal (MvPolynomial σ R)) :
    IsRegularMod (1 : MvPolynomial σ R) I ↔ I ≠ ⊤ := by
  refine ⟨IsRegularMod.ne_top, fun hne ↦ ⟨?_, fun q hq ↦ by simpa using hq⟩⟩
  rwa [Ideal.ne_top_iff_one] at hne

/-- A product `p * q` is regular modulo `I` if and only if both `p` and `q` are regular modulo
`I`. -/
@[simp]
theorem isRegularMod_mul_iff {p q : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)} :
    IsRegularMod (p * q) I ↔ IsRegularMod p I ∧ IsRegularMod q I := by
  refine ⟨fun hpq ↦ ⟨⟨fun hp ↦ hpq.notMem (I.mul_mem_right q hp), fun r hr ↦ hpq.mem_of_mul_mem ?_⟩,
    ⟨fun hq ↦ hpq.notMem (I.mul_mem_left p hq), fun r hr ↦ hpq.mem_of_mul_mem ?_⟩⟩,
    fun ⟨hp, hq⟩ ↦ ⟨fun h ↦ hq.notMem (hp.mem_of_mul_mem h),
      fun r hr ↦ hq.mem_of_mul_mem (hp.mem_of_mul_mem (by rwa [← mul_assoc]))⟩⟩
  · rw [mul_assoc, mul_comm q r, ← mul_assoc]
    exact I.mul_mem_right q hr
  · rw [mul_assoc]
    exact I.mul_mem_left p hr

/-- For any positive exponent `k ≠ 0`, `p ^ k` is regular modulo `I` if and only if `p` is regular
modulo `I`. -/
theorem isRegularMod_pow_iff {p : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)}
    {k : ℕ} (hk : k ≠ 0) : IsRegularMod (p ^ k) I ↔ IsRegularMod p I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, isRegularMod_mul_iff, ih (Nat.succ_ne_zero m), and_self]

/-- A finite product `∏ i ∈ s, f i` is regular modulo `I` if and only if `I ≠ ⊤` and every factor
`f i` (`i ∈ s`) is regular modulo `I`. -/
theorem isRegularMod_prod_iff {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (I : Ideal (MvPolynomial σ R)) :
    IsRegularMod (∏ i ∈ s, f i) I ↔ I ≠ ⊤ ∧ ∀ i ∈ s, IsRegularMod (f i) I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, isRegularMod_mul_iff, ih, Finset.forall_mem_insert]
    exact ⟨fun ⟨hfa, hne, hs⟩ ↦ ⟨hne, hfa, hs⟩, fun ⟨hne, hfa, hs⟩ ↦ ⟨hfa, hne, hs⟩⟩

/-- For a proper ideal `I ≠ ⊤`, `p` is regular modulo `I` if and only if saturating `I` with
respect to `p` leaves `I` unchanged (`I.elemSaturation p = I`). -/
theorem isRegularMod_iff_elemSaturation_eq {I : Ideal (MvPolynomial σ R)} (hI : I ≠ ⊤)
    {p : MvPolynomial σ R} : IsRegularMod p I ↔ I.elemSaturation p = I := by
  constructor
  · intro hp
    refine le_antisymm (fun q hq ↦ ?_) (Ideal.le_idealSaturation I (Ideal.span {p}))
    obtain ⟨m, hm⟩ := Ideal.mem_elemSaturation_iff.mp hq
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      apply ih
      apply hp.mem_of_mul_mem
      rwa [pow_succ', mul_assoc] at hm
  · intro hsat
    refine ⟨fun hp ↦ hI ?_, fun q hpq ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one, ← hsat]
      exact Ideal.mem_elemSaturation_iff.mpr ⟨1, by simpa using hp⟩
    · rw [← hsat]
      exact Ideal.mem_elemSaturation_iff.mpr ⟨1, by simpa using hpq⟩

variable {n : ℕ}

/-- A finite set `T ⊆ MvPolynomial (Fin n) R` is a *triangular set* if every polynomial in `T` is
non-constant (`(mainVar t).isSome`) and `mainVar` is injective on `T`. -/
def IsTriangularSet (T : Finset (MvPolynomial (Fin n) R)) : Prop :=
  (∀ t ∈ T, (mainVar t).isSome) ∧ Set.InjOn mainVar (T : Set (MvPolynomial (Fin n) R))

/-- Definitional equality for `PaperLib.MvPolynomial.IsTriangularSet`. -/
theorem isTriangularSet_def (T : Finset (MvPolynomial (Fin n) R)) :
    IsTriangularSet T =
      ((∀ t ∈ T, (mainVar t).isSome) ∧ Set.InjOn mainVar (T : Set (MvPolynomial (Fin n) R))) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsTriangularSet`. -/
theorem isTriangularSet_iff {T : Finset (MvPolynomial (Fin n) R)} :
    IsTriangularSet T ↔
      (∀ t ∈ T, (mainVar t).isSome) ∧ Set.InjOn mainVar (T : Set (MvPolynomial (Fin n) R)) := by
  exact Iff.rfl

/-- The empty finset is a triangular set. -/
@[simp]
theorem isTriangularSet_empty : IsTriangularSet (∅ : Finset (MvPolynomial (Fin n) R)) :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩

/-- Every subset of a triangular set is a triangular set. -/
theorem IsTriangularSet.subset {S T : Finset (MvPolynomial (Fin n) R)} (hST : S ⊆ T)
    (hT : IsTriangularSet T) : IsTriangularSet S :=
  ⟨fun t ht ↦ hT.1 t (hST ht), hT.2.mono hST⟩

/-- Erasing an element from a triangular set yields a triangular set. -/
theorem isTriangularSet_erase [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    (t : MvPolynomial (Fin n) R) : IsTriangularSet (T.erase t) :=
  hT.subset (Finset.erase_subset t T)

/-- Every member of a triangular set is nonzero. -/
theorem IsTriangularSet.ne_zero_of_mem {T : Finset (MvPolynomial (Fin n) R)}
    (hT : IsTriangularSet T) {t : MvPolynomial (Fin n) R} (ht : t ∈ T) : t ≠ 0 :=
  ne_zero_of_isSome_mainVar (hT.1 t ht)

/-- Every nonempty triangular set has an element of maximum main variable. -/
theorem IsTriangularSet.exists_max_mvar {T : Finset (MvPolynomial (Fin n) R)}
    (hT : IsTriangularSet T) (hne : T.Nonempty) :
    ∃ tMax ∈ T, ∃ v : Fin n, mainVar tMax = some v ∧
      ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v := by
  classical
  let f : {t // t ∈ T} → Fin n := fun t ↦ (mainVar t.1).get (hT.1 t.1 t.2)
  obtain ⟨tMax, -, hmax⟩ := Finset.exists_max_image T.attach f (Finset.attach_nonempty_iff.mpr hne)
  refine ⟨tMax.1, tMax.2, f tMax, (Option.some_get (hT.1 tMax.1 tMax.2)).symm, ?_⟩
  intro t ht w hw
  have hle := hmax ⟨t, ht⟩ (Finset.mem_attach T ⟨t, ht⟩)
  have hwt : f ⟨t, ht⟩ = w := by
    apply Option.some.inj
    rw [Option.some_get, hw]
  rwa [hwt] at hle

end RegularAndTriangular

/-! ### 4. Variable resultant and iterated resultant -/

section Resultant

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The Sylvester resultant of `p` and `q` with respect to the variable `v : Fin n`. -/
def varResultant (v : Fin n) (p q : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  rename Subtype.val ((splitVarEquiv R v p).resultant (splitVarEquiv R v q))

/-- Definitional formula for `PaperLib.MvPolynomial.varResultant`. -/
theorem varResultant_def (v : Fin n) (p q : MvPolynomial (Fin n) R) :
    varResultant v p q =
      rename Subtype.val ((splitVarEquiv R v p).resultant (splitVarEquiv R v q)) := by
  rfl

/-- Symmetry sign law for `PaperLib.MvPolynomial.varResultant`. -/
theorem varResultant_comm (v : Fin n) (p q : MvPolynomial (Fin n) R) :
    varResultant v p q = (-1) ^ (degVar v p * degVar v q) * varResultant v q p := by
  rw [varResultant_def, Polynomial.resultant_comm, map_mul, map_pow, map_neg, map_one,
    degVar_def, degVar_def, varResultant_def]

/-- `varResultant v p q` eliminates the variable `v` and introduces no variables outside
`p.vars ∪ q.vars`. -/
theorem vars_varResultant_subset (v : Fin n) (p q : MvPolynomial (Fin n) R) :
    (varResultant v p q).vars ⊆ (p.vars ∪ q.vars).erase v := by
  classical
  intro j hj
  rw [varResultant_def] at hj
  obtain ⟨i, hi, rfl⟩ := mem_vars_rename Subtype.val _ hj
  refine Finset.mem_erase.mpr ⟨i.2, ?_⟩
  let P := splitVarEquiv R v p
  let Q := splitVarEquiv R v q
  change i ∈ (P.resultant Q).vars at hi
  rw [Polynomial.resultant, Matrix.det_apply] at hi
  obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hi)
  have hprod : i ∈ (∏ r : Fin (P.natDegree + Q.natDegree),
      P.sylvester Q P.natDegree Q.natDegree (σ r) r).vars := by
    have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial {j : Fin n // j ≠ v} R) =
        C ((Equiv.Perm.sign σ : ℤ) : R) := by
      simp
    rw [Units.smul_def, zsmul_eq_mul, hcast] at hσ
    have hmul := vars_mul (C ((Equiv.Perm.sign σ : ℤ) : R))
      (∏ r, P.sylvester Q P.natDegree Q.natDegree (σ r) r) hσ
    rwa [vars_C, Finset.empty_union] at hmul
  obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp (vars_prod _ hprod)
  have hmem :
      ∀ x ∈ (P.sylvester Q P.natDegree Q.natDegree (σ r) r).vars, x.1 ∈ p.vars ∪ q.vars := by
    intro x hx
    rw [Polynomial.sylvester, Matrix.of_apply] at hx
    induction r using Fin.addCases with
    | left j₁ =>
      rw [Fin.addCases_left] at hx
      split_ifs at hx with hmem
      · exact Finset.mem_union_right _ (vars_coeff_splitVarEquiv_subset v q _ hx)
      · simp at hx
    | right j₁ =>
      rw [Fin.addCases_right] at hx
      split_ifs at hx with hmem
      · exact Finset.mem_union_left _ (vars_coeff_splitVarEquiv_subset v p _ hx)
      · simp at hx
  exact hmem i hr

/-- Whenever at least one of `p` or `q` has positive degree in `v`, `varResultant v p q` lies in
the ideal generated by `p` and `q`. -/
theorem varResultant_mem_ideal_span {v : Fin n} {p q : MvPolynomial (Fin n) R}
    (hdeg : degVar v p ≠ 0 ∨ degVar v q ≠ 0) :
    varResultant v p q ∈ Ideal.span ({p, q} : Set (MvPolynomial (Fin n) R)) := by
  let P := splitVarEquiv R v p
  let Q := splitVarEquiv R v q
  have hPQ : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0 := by
    simpa only [degVar_def] using hdeg
  obtain ⟨A, B, -, -, hres⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl hPQ
  have hP : (splitVarEquiv R v).symm P = p := (splitVarEquiv R v).symm_apply_apply p
  have hQ : (splitVarEquiv R v).symm Q = q := (splitVarEquiv R v).symm_apply_apply q
  have hsymm := congrArg (splitVarEquiv R v).symm hres
  simp only [map_add, map_mul, splitVarEquiv_symm_C, hP, hQ] at hsymm
  rw [varResultant_def, ← hsymm]
  exact Ideal.add_mem _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert p {q})))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem p rfl)))

/-- If `v` does not appear in `p`, then `varResultant v p q = p ^ degVar v q`. -/
theorem varResultant_eq_pow_of_notMem_vars {v : Fin n} {p q : MvPolynomial (Fin n) R}
    (hv : v ∉ p.vars) : varResultant v p q = p ^ degVar v q := by
  have hdeg0 : (splitVarEquiv R v p).natDegree = 0 := by
    rw [← degVar_def, degVar_eq_zero_iff_notMem_vars]
    exact hv
  have hpC : splitVarEquiv R v p = Polynomial.C ((splitVarEquiv R v p).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hren : rename Subtype.val ((splitVarEquiv R v p).coeff 0) = p := by
    rw [← splitVarEquiv_symm_C R v, ← hpC, AlgEquiv.symm_apply_apply]
  rw [varResultant_def, Polynomial.resultant, hpC, ← Polynomial.resultant]
  rw [Polynomial.natDegree_C, Polynomial.resultant_C_zero_left, map_pow, hren, degVar_def]

section ResultantCharZero

variable {k : Type*} [Field k] [CharZero k]

/-- Over a field of characteristic zero, if `mainVar t = some v`, then `init t` divides
`varResultant v (mainDeriv t) t`. -/
theorem init_dvd_varResultant_mainDeriv {t : MvPolynomial (Fin n) k} {v : Fin n}
    (ht : mainVar t = some v) : init t ∣ varResultant v (mainDeriv t) t := by
  let T := splitVarEquiv k v t
  have hpos : 0 < T.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (degVar_pos_of_mainVar_eq_some ht)
  have hderiv : splitVarEquiv k v (mainDeriv t) = T.derivative := by
    rw [mainDeriv_eq_pderiv_of_mainVar_eq_some ht, splitVarEquiv_pderiv]
  have hnat : T.derivative.natDegree = T.natDegree - 1 := Polynomial.natDegree_derivative T
  rw [init_eq_of_mainVar_eq_some ht, varResultant_def, hderiv]
  change rename Subtype.val T.leadingCoeff ∣
    rename Subtype.val (T.derivative.resultant T T.derivative.natDegree T.natDegree)
  rw [hnat, Polynomial.resultant_comm, Polynomial.resultant_deriv hpos]
  refine map_dvd (rename Subtype.val) ?_
  refine ⟨(-1) ^ ((T.natDegree - 1) * T.natDegree) *
    ((-1) ^ (T.natDegree * (T.natDegree - 1) / 2) * T.discr), ?_⟩
  ring

end ResultantCharZero

section ResultantAlgClosed

private lemma not_isCoprime_iff_exists_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {P T : Polynomial K} (hT : T ≠ 0) :
    ¬ IsCoprime P T ↔ ∃ yv : K, P.eval yv = 0 ∧ T.eval yv = 0 := by
  classical
  constructor
  · intro hnc
    have hgcd_ne : EuclideanDomain.gcd P T ≠ 0 := by
      intro h0
      exact hT (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    have hnu : ¬ IsUnit (EuclideanDomain.gcd P T) := by
      intro hu
      apply hnc
      refine ⟨hu.unit⁻¹.1 * EuclideanDomain.gcdA P T, hu.unit⁻¹.1 * EuclideanDomain.gcdB P T, ?_⟩
      calc
        hu.unit⁻¹.1 * EuclideanDomain.gcdA P T * P + hu.unit⁻¹.1 * EuclideanDomain.gcdB P T * T
          = hu.unit⁻¹.1 * (P * EuclideanDomain.gcdA P T + T * EuclideanDomain.gcdB P T) := by ring
        _ = hu.unit⁻¹.1 * EuclideanDomain.gcd P T := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = 1 := hu.val_inv_mul
    have hdeg_ne : (EuclideanDomain.gcd P T).degree ≠ 0 := by
      intro hdeg0
      exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0)
    obtain ⟨yv, hy⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd P T) hdeg_ne
    refine ⟨yv, ?_, ?_⟩
    · exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (EuclideanDomain.gcd_dvd_left P T) hy
    · exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (EuclideanDomain.gcd_dvd_right P T) hy
  · rintro ⟨yv, hPy, hTy⟩ ⟨a, b, hab⟩
    have hdvd : Polynomial.X - Polynomial.C yv ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hPy) a)
        (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hTy) b)
    have hdeg : (Polynomial.X - Polynomial.C yv).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact Nat.one_ne_zero hdeg

/-- Over an algebraically closed extension `K` of `k`, if `mainVar t = some v` and `init t` does not
vanish at `x : Fin n → K`, then `varResultant v p t` vanishes at `x` if and only if `x` extends in
coordinate `v` to a common zero `yv : K` of `p` and `t`. -/
theorem aeval_varResultant_eq_zero_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {v : Fin n} {p t : MvPolynomial (Fin n) k} (x : Fin n → K)
    (ht : mainVar t = some v) (hinit : aeval x (init t) ≠ 0) :
    aeval x (varResultant v p t) = 0 ↔
      ∃ yv : K, aeval (Function.update x v yv) p = 0 ∧ aeval (Function.update x v yv) t = 0 := by
  let φ : MvPolynomial {j : Fin n // j ≠ v} k →+* K := (aeval (R := k) (x ∘ Subtype.val)).toRingHom
  let P : Polynomial K := (splitVarEquiv k v p).map φ
  let T : Polynomial K := (splitVarEquiv k v t).map φ
  have hres_eq : aeval x (varResultant v p t) =
      P.resultant T (splitVarEquiv k v p).natDegree (splitVarEquiv k v t).natDegree := by
    rw [varResultant_def, aeval_rename]
    exact (Polynomial.resultant_map_map (splitVarEquiv k v p) (splitVarEquiv k v t) _ _ φ).symm
  have hlead_ne : φ (splitVarEquiv k v t).leadingCoeff ≠ 0 := by
    simpa only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, init_eq_of_mainVar_eq_some ht,
      aeval_rename] using hinit
  have hT_deg : T.natDegree = (splitVarEquiv k v t).natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hlead_ne
  have hT_coeff_ne : T.coeff T.natDegree ≠ 0 := by
    rw [hT_deg, Polynomial.coeff_map]
    exact hlead_ne
  have hT_ne : T ≠ 0 := by
    intro h0
    have hpos := degVar_pos_of_mainVar_eq_some ht
    rw [degVar_def, ← hT_deg, h0, Polynomial.natDegree_zero] at hpos
    exact Nat.not_succ_le_zero 0 hpos
  have hP_le : P.natDegree ≤ (splitVarEquiv k v p).natDegree := Polynomial.natDegree_map_le
  let d : ℕ := (splitVarEquiv k v p).natDegree - P.natDegree
  have hP_eq : (splitVarEquiv k v p).natDegree = P.natDegree + d := (Nat.add_sub_cancel' hP_le).symm
  have hmul : P.resultant T (splitVarEquiv k v p).natDegree (splitVarEquiv k v t).natDegree =
      (-1) ^ (T.natDegree * d) * T.coeff T.natDegree ^ d * P.resultant T := by
    rw [hP_eq, ← hT_deg]
    exact Polynomial.resultant_add_left_deg P T P.natDegree T.natDegree d le_rfl
  have hfac_ne : (-1 : K) ^ (T.natDegree * d) * T.coeff T.natDegree ^ d ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hT_coeff_ne)
  rw [hres_eq, hmul, mul_eq_zero, or_iff_right hfac_ne,
    Polynomial.resultant_eq_zero_iff, and_iff_right (Or.inr hT_ne),
    not_isCoprime_iff_exists_common_root hT_ne]
  refine exists_congr fun yv ↦ ?_
  rw [aeval_update_eq_eval_splitVarEquiv v x yv p, aeval_update_eq_eval_splitVarEquiv v x yv t]

end ResultantAlgClosed

/-- The iterated resultant of `p` with respect to a finite family `T` of multivariate polynomials,
successively eliminating `p` against the member of `T` of maximum main variable. -/
def iteratedResultant (p : MvPolynomial (Fin n) R)
    (T : Finset (MvPolynomial (Fin n) R)) : MvPolynomial (Fin n) R := by
  classical
  exact
    let S := T.filter fun t ↦ (mainVar t).isSome
    if hS : S.Nonempty then
      let f : {t // t ∈ S} → Fin n := fun t ↦ (mainVar t.1).get (Finset.mem_filter.mp t.2).2
      let h := Finset.exists_max_image S.attach f (Finset.attach_nonempty_iff.mpr hS)
      let tMax := h.choose.1
      let v := f h.choose
      iteratedResultant (varResultant v p tMax) (T.erase tMax)
    else
      p
termination_by T.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp h.choose.2).1

/-- Iterated resultant with respect to the empty set returns `p`. -/
@[simp, grind =]
theorem iteratedResultant_empty (p : MvPolynomial (Fin n) R) :
    iteratedResultant p (∅ : Finset (MvPolynomial (Fin n) R)) = p := by
  rw [iteratedResultant]
  simp

/-- If no member of `T` has a main variable, then `iteratedResultant p T = p`. -/
theorem iteratedResultant_of_forall_mainVar_eq_none (p : MvPolynomial (Fin n) R)
    {T : Finset (MvPolynomial (Fin n) R)} (hT : ∀ t ∈ T, mainVar t = none) :
    iteratedResultant p T = p := by
  rw [iteratedResultant]
  have hempty : T.filter (fun t ↦ (mainVar t).isSome) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t ht
    simp [hT t ht]
  simp [hempty]

private lemma exists_max_iteratedResultant_eq (p : MvPolynomial (Fin n) R)
    {T : Finset (MvPolynomial (Fin n) R)}
    (hS : (T.filter fun t ↦ (mainVar t).isSome).Nonempty) :
    ∃ tMax ∈ T, ∃ v : Fin n, mainVar tMax = some v ∧
      (∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v) ∧
      ∃ (_ : DecidableEq (MvPolynomial (Fin n) R)),
        iteratedResultant p T = iteratedResultant (varResultant v p tMax) (T.erase tMax) := by
  classical
  let S := T.filter fun t ↦ (mainVar t).isSome
  let f : {t // t ∈ S} → Fin n := fun t ↦ (mainVar t.1).get (Finset.mem_filter.mp t.2).2
  let h := Finset.exists_max_image S.attach f (Finset.attach_nonempty_iff.mpr hS)
  let tMax := h.choose.1
  let v := f h.choose
  have htMaxS : tMax ∈ S := h.choose.2
  refine ⟨tMax, (Finset.mem_filter.mp htMaxS).1, v, (Option.some_get _).symm, ?_,
    Classical.decEq _, ?_⟩
  · intro t ht w hw
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, by simp [hw]⟩
    have hle := h.choose_spec.2 ⟨t, htS⟩ (Finset.mem_attach S ⟨t, htS⟩)
    have hwt : f ⟨t, htS⟩ = w := Option.some.inj (by rw [Option.some_get, hw])
    rwa [hwt] at hle
  · conv_lhs => rw [iteratedResultant]
    rw [dite_eq_left hS]
    convert rfl

/-- Single-step recursive unfolding of `iteratedResultant p T` at the unique member `tMax` of a
triangular set `T` maximizing `mainVar`. -/
theorem iteratedResultant_eq_of_max [DecidableEq (MvPolynomial (Fin n) R)]
    (p : MvPolynomial (Fin n) R) {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    {tMax : MvPolynomial (Fin n) R} (htMax : tMax ∈ T) {v : Fin n} (hv : mainVar tMax = some v)
    (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v) :
    iteratedResultant p T = iteratedResultant (varResultant v p tMax) (T.erase tMax) := by
  have hS : (T.filter fun t ↦ (mainVar t).isSome).Nonempty := ⟨tMax, by simp [htMax, hv]⟩
  obtain ⟨tMax', htMax', v', hv', hmax', inst', heq⟩ := exists_max_iteratedResultant_eq p hS
  have hvv' : v = v' := le_antisymm (hmax' tMax htMax v hv) (hmax tMax' htMax' v' hv')
  have htt' : tMax = tMax' := hT.2 htMax htMax' (by rw [hv, hv', hvv'])
  obtain rfl := htt'
  obtain rfl := hvv'
  convert heq

private lemma iteratedResultant_mem_ideal_span_aux :
    ∀ (m : ℕ) (p : MvPolynomial (Fin n) R) (T : Finset (MvPolynomial (Fin n) R)),
      T.card ≤ m →
      iteratedResultant p T ∈ Ideal.span (insert p (T : Set (MvPolynomial (Fin n) R))) := by
  intro m
  induction m with
  | zero =>
    intro p T hcard
    have hempty : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hempty
    rw [iteratedResultant_empty]
    exact Ideal.subset_span (Set.mem_insert p _)
  | succ m ih =>
    intro p T hcard
    by_cases hS : (T.filter fun t ↦ (mainVar t).isSome).Nonempty
    · obtain ⟨tMax, htMax, v, hv, -, inst', heq⟩ := exists_max_iteratedResultant_eq p hS
      rw [heq]
      have hcard' : (T.erase tMax).card ≤ m := by
        have hlt := Finset.card_erase_lt_of_mem htMax
        omega
      have hih := ih (varResultant v p tMax) (T.erase tMax) hcard'
      have hspan : Ideal.span (insert (varResultant v p tMax)
          ((T.erase tMax : Finset (MvPolynomial (Fin n) R)) : Set _)) ≤
          Ideal.span (insert p (T : Set _)) := by
        refine Ideal.span_le.mpr ?_
        rintro q (rfl | hq)
        · have hres : varResultant v p tMax ∈ Ideal.span ({p, tMax} : Set _) :=
            varResultant_mem_ideal_span (Or.inr (Nat.ne_of_gt (degVar_pos_of_mainVar_eq_some hv)))
          refine Ideal.span_mono ?_ hres
          rintro x (rfl | rfl)
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ htMax
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Finset.erase_subset _ _ hq))
      exact hspan hih
    · have hnone : ∀ t ∈ T, mainVar t = none := by
        intro t ht
        by_contra hne
        exact hS ⟨t, Finset.mem_filter.mpr ⟨ht, Option.isSome_iff_ne_none.mpr hne⟩⟩
      rw [iteratedResultant_of_forall_mainVar_eq_none p hnone]
      exact Ideal.subset_span (Set.mem_insert p _)

/-- `iteratedResultant p T` lies in the ideal generated by `p` and `T`. -/
theorem iteratedResultant_mem_ideal_span (p : MvPolynomial (Fin n) R)
    (T : Finset (MvPolynomial (Fin n) R)) :
    iteratedResultant p T ∈ Ideal.span (insert p (T : Set (MvPolynomial (Fin n) R))) :=
  iteratedResultant_mem_ideal_span_aux T.card p T le_rfl

/-- If `p` and all members of `T` lie in an ideal `I`, then `iteratedResultant p T ∈ I`. -/
theorem iteratedResultant_mem_of_mem {I : Ideal (MvPolynomial (Fin n) R)}
    {p : MvPolynomial (Fin n) R} {T : Finset (MvPolynomial (Fin n) R)}
    (hp : p ∈ I) (hT : ∀ t ∈ T, t ∈ I) : iteratedResultant p T ∈ I := by
  have hle : Ideal.span (insert p (T : Set (MvPolynomial (Fin n) R))) ≤ I := by
    refine Ideal.span_le.mpr ?_
    rintro q (rfl | hq)
    · exact hp
    · exact hT q hq
  exact hle (iteratedResultant_mem_ideal_span p T)

private lemma vars_iteratedResultant_subset_sdiff_eraseNone_aux :
    ∀ (m : ℕ) (p : MvPolynomial (Fin n) R) (T : Finset (MvPolynomial (Fin n) R)),
      T.card ≤ m →
      (iteratedResultant p T).vars ⊆
        (p.vars ∪ T.biUnion vars) \ (T.image mainVar).eraseNone := by
  intro m
  induction m with
  | zero =>
    intro p T hcard
    have hempty : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hempty
    simp
  | succ m ih =>
    intro p T hcard
    by_cases hS : (T.filter fun t ↦ (mainVar t).isSome).Nonempty
    · obtain ⟨tMax, htMax, v, hv, hmax, inst', heq⟩ := exists_max_iteratedResultant_eq p hS
      rw [heq]
      have hcard' : (T.erase tMax).card ≤ m := by
        have hlt := Finset.card_erase_lt_of_mem htMax
        omega
      have hih := ih (varResultant v p tMax) (T.erase tMax) hcard'
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp (hih hx)
      have hne_v : x ≠ v := by
        intro hxv
        subst x
        rcases Finset.mem_union.mp hx1 with hxp | hxT
        · exact Finset.notMem_erase v _ (vars_varResultant_subset v p tMax hxp)
        · obtain ⟨t, ht', hvt⟩ := Finset.mem_biUnion.mp hxT
          have hsome : (mainVar t).isSome := isSome_mainVar_iff.mpr ⟨v, hvt⟩
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
          have hvw : v ≤ w := le_of_mem_vars_of_mainVar_eq_some hw hvt
          have hwv : w ≤ v := hmax t (Finset.mem_of_mem_erase ht') w hw
          have hmv : mainVar t = some v := hw.trans (congrArg some (le_antisymm hwv hvw))
          apply hx2
          rw [Finset.mem_eraseNone, Finset.mem_image]
          exact ⟨t, ht', hmv⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rcases Finset.mem_union.mp hx1 with hxp | hxT
        · have hsub := Finset.mem_of_mem_erase (vars_varResultant_subset v p tMax hxp)
          rcases Finset.mem_union.mp hsub with hpv | htv
          · exact Finset.mem_union_left _ hpv
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨tMax, htMax, htv⟩)
        · obtain ⟨t, ht', hxt⟩ := Finset.mem_biUnion.mp hxT
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_of_mem_erase ht', hxt⟩)
      · intro hxm
        rw [Finset.mem_eraseNone, Finset.mem_image] at hxm
        obtain ⟨t, ht, hmt⟩ := hxm
        have hne_t : t ≠ tMax := by
          rintro rfl
          rw [hv] at hmt
          exact hne_v (Option.some.inj hmt).symm
        apply hx2
        rw [Finset.mem_eraseNone, Finset.mem_image]
        exact ⟨t, Finset.mem_erase.mpr ⟨hne_t, ht⟩, hmt⟩
    · have hnone : ∀ t ∈ T, mainVar t = none := by
        intro t ht
        by_contra hne
        exact hS ⟨t, Finset.mem_filter.mpr ⟨ht, Option.isSome_iff_ne_none.mpr hne⟩⟩
      rw [iteratedResultant_of_forall_mainVar_eq_none p hnone]
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx, ?_⟩
      rw [Finset.mem_eraseNone, Finset.mem_image]
      rintro ⟨t, ht, hmt⟩
      rw [hnone t ht] at hmt
      cases hmt

/-- The variables of `iteratedResultant p T` lie in `(p.vars ∪ T.biUnion vars)` and exclude all
main variables of members of `T`. -/
theorem vars_iteratedResultant_subset_sdiff_eraseNone (p : MvPolynomial (Fin n) R)
    (T : Finset (MvPolynomial (Fin n) R)) :
    (iteratedResultant p T).vars ⊆ (p.vars ∪ T.biUnion vars) \ (T.image mainVar).eraseNone :=
  vars_iteratedResultant_subset_sdiff_eraseNone_aux T.card p T le_rfl

/-- For a triangular set `T`, the variables of `iteratedResultant p T` are contained in
`(p.vars ∪ T.biUnion vars) \ T.attach.filterMap (fun t ↦ mainVar t.1) _`. -/
theorem vars_iteratedResultant_subset (p : MvPolynomial (Fin n) R)
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T) :
    (iteratedResultant p T).vars ⊆
      (p.vars ∪ T.biUnion vars) \
        T.attach.filterMap (fun t ↦ mainVar t.1) (fun a b _ ha hb ↦
          Subtype.ext ((isTriangularSet_iff.mp hT).2 a.2 b.2
            ((Option.mem_def.mp ha).trans (Option.mem_def.mp hb).symm))) := by
  intro x hx
  have hx' := vars_iteratedResultant_subset_sdiff_eraseNone p T hx
  rw [Finset.mem_sdiff] at hx' ⊢
  refine ⟨hx'.1, fun hfm ↦ hx'.2 ?_⟩
  rw [Finset.mem_filterMap] at hfm
  obtain ⟨t, -, hmt⟩ := hfm
  rw [Finset.mem_eraseNone, Finset.mem_image]
  exact ⟨t.1, t.2, hmt⟩

/-- No main variable of any member of `T` appears in `iteratedResultant p T`. -/
theorem notMem_vars_iteratedResultant_of_mainVar_eq_some (p : MvPolynomial (Fin n) R)
    {T : Finset (MvPolynomial (Fin n) R)} {t : MvPolynomial (Fin n) R} (ht : t ∈ T)
    {v : Fin n} (hv : mainVar t = some v) : v ∉ (iteratedResultant p T).vars := by
  intro hv_mem
  have hv' := (Finset.mem_sdiff.mp (vars_iteratedResultant_subset_sdiff_eraseNone p T hv_mem)).2
  apply hv'
  rw [Finset.mem_eraseNone, Finset.mem_image]
  exact ⟨t, ht, hv⟩

end Resultant

/-! ### 5. Initial product, saturated ideal, and quasi-component -/

section SaturatedAndQuasiComponent

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The product of the initials of all polynomials in `T`. -/
def initProd (T : Finset (MvPolynomial (Fin n) R)) : MvPolynomial (Fin n) R :=
  ∏ t ∈ T, init t

/-- Definitional formula for `PaperLib.MvPolynomial.initProd`. -/
theorem initProd_def (T : Finset (MvPolynomial (Fin n) R)) :
    initProd T = ∏ t ∈ T, init t := by
  rfl

/-- The initial product of the empty set is `1`. -/
@[simp, grind =]
theorem initProd_empty : initProd (∅ : Finset (MvPolynomial (Fin n) R)) = 1 :=
  Finset.prod_empty

/-- The saturated ideal `(Ideal.span T : (initProd T)^∞)` of a finite family `T`. -/
def satIdeal (T : Finset (MvPolynomial (Fin n) R)) : Ideal (MvPolynomial (Fin n) R) :=
  (Ideal.span (T : Set (MvPolynomial (Fin n) R))).elemSaturation (initProd T)

/-- Definitional formula for `PaperLib.MvPolynomial.satIdeal`. -/
theorem satIdeal_def (T : Finset (MvPolynomial (Fin n) R)) :
    satIdeal T = (Ideal.span (T : Set (MvPolynomial (Fin n) R))).elemSaturation (initProd T) := by
  rfl

/-- The saturated ideal of the empty set is `⊥`. -/
@[simp, grind =]
theorem satIdeal_empty : satIdeal (∅ : Finset (MvPolynomial (Fin n) R)) = ⊥ := by
  rw [satIdeal_def, Finset.coe_empty, Ideal.span_empty, initProd_empty]
  ext r
  simp [Ideal.mem_elemSaturation_iff]

/-- The ideal generated by `T` is contained in `satIdeal T`. -/
theorem span_le_satIdeal (T : Finset (MvPolynomial (Fin n) R)) :
    Ideal.span (T : Set (MvPolynomial (Fin n) R)) ≤ satIdeal T :=
  Ideal.le_idealSaturation _ _

/-- Membership characterization for `satIdeal T`. -/
theorem mem_satIdeal_iff {T : Finset (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n) R} :
    p ∈ satIdeal T ↔
      ∃ m : ℕ, initProd T ^ m * p ∈ Ideal.span (T : Set (MvPolynomial (Fin n) R)) :=
  Ideal.mem_elemSaturation_iff

/-- Whenever `satIdeal T ≠ ⊤`, `initProd T` is regular modulo `satIdeal T`. -/
theorem isRegularMod_initProd_satIdeal {T : Finset (MvPolynomial (Fin n) R)}
    (hT : satIdeal T ≠ ⊤) : IsRegularMod (initProd T) (satIdeal T) := by
  rw [isRegularMod_iff_elemSaturation_eq hT, satIdeal_def, Ideal.elemSaturation_idem]

/-- Whenever `satIdeal T ≠ ⊤`, the initial of each `t ∈ T` is regular modulo `satIdeal T`. -/
theorem isRegularMod_init_of_mem_satIdeal {T : Finset (MvPolynomial (Fin n) R)}
    (hT : satIdeal T ≠ ⊤) {t : MvPolynomial (Fin n) R} (ht : t ∈ T) :
    IsRegularMod (init t) (satIdeal T) :=
  ((isRegularMod_prod_iff T init (satIdeal T)).mp (isRegularMod_initProd_satIdeal hT)).2 t ht

/-- The quasi-component `W(T) = V(T) \ V(initProd T)` of `T` in `Fin n → K`. -/
def quasiComponent (K : Type*) [Field K] [Algebra R K]
    (T : Finset (MvPolynomial (Fin n) R)) : Set (Fin n → K) :=
  {x : Fin n → K | (∀ t ∈ T, aeval x t = 0) ∧ aeval x (initProd T) ≠ 0}

/-- Definitional formula for `PaperLib.MvPolynomial.quasiComponent`. -/
theorem quasiComponent_def (K : Type*) [Field K] [Algebra R K]
    (T : Finset (MvPolynomial (Fin n) R)) :
    quasiComponent K T =
      {x : Fin n → K | (∀ t ∈ T, aeval x t = 0) ∧ aeval x (initProd T) ≠ 0} := by
  rfl

/-- Membership characterization for `PaperLib.MvPolynomial.quasiComponent`. -/
@[grind =]
theorem mem_quasiComponent_iff {K : Type*} [Field K] [Algebra R K]
    {T : Finset (MvPolynomial (Fin n) R)} {x : Fin n → K} :
    x ∈ quasiComponent K T ↔ (∀ t ∈ T, aeval x t = 0) ∧ aeval x (initProd T) ≠ 0 := by
  exact Iff.rfl

/-- The quasi-component of the empty set is the entire affine space `Set.univ`. -/
@[simp, grind =]
theorem quasiComponent_empty (K : Type*) [Field K] [Algebra R K] :
    quasiComponent K (∅ : Finset (MvPolynomial (Fin n) R)) = Set.univ := by
  ext x
  simp [mem_quasiComponent_iff]

/-- Every point of `quasiComponent K T` annihilates all elements of `satIdeal T`. -/
theorem aeval_eq_zero_of_mem_quasiComponent_of_mem_satIdeal {K : Type*} [Field K] [Algebra R K]
    {T : Finset (MvPolynomial (Fin n) R)} {x : Fin n → K} (hx : x ∈ quasiComponent K T)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ satIdeal T) : aeval x p = 0 := by
  obtain ⟨hxT, hxinit⟩ := mem_quasiComponent_iff.mp hx
  obtain ⟨m, hm⟩ := mem_satIdeal_iff.mp hp
  have hle : Ideal.span (T : Set (MvPolynomial (Fin n) R)) ≤ RingHom.ker (aeval (R := R) x) :=
    Ideal.span_le.mpr fun t ht ↦ RingHom.mem_ker.mpr (hxT t ht)
  have hzero : aeval x (initProd T ^ m * p) = 0 := RingHom.mem_ker.mp (hle hm)
  rw [map_mul, map_pow, mul_eq_zero] at hzero
  rcases hzero with h0 | hp0
  · exact absurd h0 (pow_ne_zero m hxinit)
  · exact hp0

section FieldBase

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Over a base field `k`, `quasiComponent K T` coincides with the difference of affine zero loci
`zeroLocus K (Ideal.span (T : Set _)) \ zeroLocus K (Ideal.span {initProd T})`. -/
theorem quasiComponent_eq_zeroLocus_sdiff (T : Finset (MvPolynomial (Fin n) k)) :
    quasiComponent K T =
      zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) k))) \
        zeroLocus K (Ideal.span {initProd T}) := by
  ext x
  simp [mem_quasiComponent_iff, zeroLocus_span]

/-- Over a base field `k`, the quasi-component `quasiComponent K T` is contained in the zero
locus `zeroLocus K (satIdeal T)` of the saturated ideal. -/
theorem quasiComponent_subset_zeroLocus_satIdeal (T : Finset (MvPolynomial (Fin n) k)) :
    quasiComponent K T ⊆ zeroLocus K (satIdeal T) :=
  fun _ hx _ hp ↦ aeval_eq_zero_of_mem_quasiComponent_of_mem_satIdeal hx hp

end FieldBase

end SaturatedAndQuasiComponent

end PaperLib.MvPolynomial

namespace PaperLib.Ideal.IsPrime

/-- Over a prime ideal `I`, `p` is regular modulo `I` if and only if `p ∉ I`. -/
theorem isRegularMod_iff {R σ : Type*} [CommSemiring R] {I : Ideal (MvPolynomial σ R)}
    [hI : I.IsPrime] {p : MvPolynomial σ R} :
    PaperLib.MvPolynomial.IsRegularMod p I ↔ p ∉ I :=
  ⟨PaperLib.MvPolynomial.IsRegularMod.notMem,
    fun hp ↦ ⟨hp, fun _ hpq ↦ (hI.mem_or_mem hpq).resolve_left hp⟩⟩

end PaperLib.Ideal.IsPrime
