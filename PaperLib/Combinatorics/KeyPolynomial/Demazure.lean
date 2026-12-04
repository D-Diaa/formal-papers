module

public import PaperLib.Algebra.MvPolynomial.MultiplicityFree
public import PaperLib.Combinatorics.KeyPolynomial.Basic
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference

/-!
# Isobaric Demazure Operators and Key Polynomials

This module develops the isobaric Demazure operators `π_r` on `MvPolynomial (Fin n) R` over an
arbitrary commutative ring `R`, built directly on `PaperLib.MvPolynomial.adjDividedDiff`,
together with the type-$A$ key polynomials (Demazure characters) `KeyPolynomial.keyPolynomial R α`
indexed by weak compositions `α : Fin n → ℕ`.

## Main declarations

- `KeyPolynomial.isobaricDemazure`, `KeyPolynomial.isobaricDemazure_def`,
  `KeyPolynomial.isobaricDemazure_apply`, `KeyPolynomial.mul_isobaricDemazure`,
  `KeyPolynomial.isobaricDemazure_eq_iff`: the isobaric Demazure operator
  `π_r(f) = ∂_r(x_r f)` and its defining identity
  `(x_r - x_{r+1}) π_r(f) = x_r f - x_{r+1} s_r(f)`.
- `KeyPolynomial.isobaricDemazure_of_rename_eq`, `KeyPolynomial.isobaricDemazure_C`,
  `KeyPolynomial.isobaricDemazure_one`, `KeyPolynomial.rename_isobaricDemazure_self`,
  `KeyPolynomial.isobaricDemazure_isobaricDemazure`, `KeyPolynomial.isobaricDemazure_sq`,
  `KeyPolynomial.isobaricDemazure_mul_of_rename_eq`,
  `KeyPolynomial.isobaricDemazure_prod_X_pow_mul`, `KeyPolynomial.map_isobaricDemazure`:
  idempotence, `s_r`-invariance, invariant linearity, and scalar base change.
- `KeyPolynomial.isobaricDemazure_comm`, `KeyPolynomial.isobaricDemazure_braid`: the $0$-Hecke
  distant commutation and adjacent braid relations.
- `KeyPolynomial.isobaricDemazure_compMonomial_of_ge`,
  `KeyPolynomial.isobaricDemazure_compMonomial_of_succ_eq`,
  `KeyPolynomial.isobaricDemazure_compMonomial_of_lt`: explicit monomial action formulas for `π_r`.
- `KeyPolynomial.keyPolynomial`, `KeyPolynomial.keyPolynomial_of_antitone`,
  `KeyPolynomial.keyPolynomial_eq_isobaricDemazure_of_lt`,
  `KeyPolynomial.isobaricDemazure_keyPolynomial_of_le`,
  `KeyPolynomial.isobaricDemazure_keyPolynomial_of_gt`,
  `KeyPolynomial.isobaricDemazure_keyPolynomial`, `KeyPolynomial.keyPolynomial_eq_of_ind`:
  well-defined key polynomials `κ_α` with full confluence across all adjacent ascents and
  uniqueness characterization.
- `KeyPolynomial.map_keyPolynomial`, `KeyPolynomial.keyPolynomial_eq_map_int`,
  `KeyPolynomial.keyPolynomial_compShiftRight`,
  `KeyPolynomial.isMultiplicityFree_keyPolynomial_compShiftRight_iff`: scalar base change,
  uniform-shift multiplicativity, and invariance of multiplicity-freeness under uniform shifts.
- `KeyPolynomial.keyPolynomial_int_zero_one_one`,
  `KeyPolynomial.isMultiplicityFree_keyPolynomial_int_zero_one_one`: concrete computation and
  multiplicity-freeness witness for `κ_{(0,1,1)} = x_1 x_2 + x_0 x_2 + x_0 x_1`.
-/

@[expose] public section

namespace KeyPolynomial

open MvPolynomial PaperLib.MvPolynomial TauCeti.BraidGroup

/-! ### Isobaric Demazure Operators -/

section IsobaricDemazure

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The isobaric Demazure operator `π_r : f ↦ ∂_r(x_r * f)` on `MvPolynomial (Fin n) R`,
defined as an `R`-linear endomorphism built on `PaperLib.MvPolynomial.adjDividedDiff`. -/
noncomputable def isobaricDemazure (r : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  PaperLib.MvPolynomial.adjDividedDiff R r ∘ₗ
    Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X (TauCeti.BraidGroup.strand r))

variable (R) in
/-- Definitional unfolding of `KeyPolynomial.isobaricDemazure`. -/
lemma isobaricDemazure_def (r : Fin (n - 1)) :
    isobaricDemazure R r =
      PaperLib.MvPolynomial.adjDividedDiff R r ∘ₗ
        Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X (TauCeti.BraidGroup.strand r)) :=
  rfl

/-- Evaluation of `isobaricDemazure R r` on a polynomial `f`. -/
theorem isobaricDemazure_apply (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r f = PaperLib.MvPolynomial.adjDividedDiff R r (X (strand r) * f) :=
  rfl

/-- Defining identity `(X (strand r) - X (strandSucc r)) * π_r(f) = X (strand r) * f -
X (strandSucc r) * s_r(f)` for the isobaric Demazure operator. -/
theorem mul_isobaricDemazure (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    (X (strand r) - X (strandSucc r)) * isobaricDemazure R r f =
      X (strand r) * f - X (strandSucc r) * rename (transposition r) f := by
  rw [isobaricDemazure_apply, mul_adjDividedDiff, map_mul, rename_X, transposition_apply_strand]

/-- Uniqueness characterization of `KeyPolynomial.isobaricDemazure`. -/
theorem isobaricDemazure_eq_iff (r : Fin (n - 1)) {f g : MvPolynomial (Fin n) R} :
    isobaricDemazure R r f = g ↔
      (X (strand r) - X (strandSucc r)) * g =
        X (strand r) * f - X (strandSucc r) * rename (transposition r) f := by
  rw [isobaricDemazure_apply, adjDividedDiff_eq_iff, map_mul, rename_X, transposition_apply_strand]

/-- Expansion `π_r(f) = f + X (strandSucc r) * ∂_r(f)` relating the isobaric Demazure operator to
the ordinary adjacent divided-difference operator. -/
theorem isobaricDemazure_eq_add_X_mul_adjDividedDiff (r : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r f = f + X (strandSucc r) * adjDividedDiff R r f := by
  rw [isobaricDemazure_eq_iff, mul_add, mul_left_comm (X (strand r) - X (strandSucc r)),
    mul_adjDividedDiff]
  ring

/-- Any polynomial fixed by `transposition r` is fixed by `isobaricDemazure R r`. -/
theorem isobaricDemazure_of_rename_eq (r : Fin (n - 1)) {f : MvPolynomial (Fin n) R}
    (hf : rename (transposition r) f = f) :
    isobaricDemazure R r f = f := by
  rw [isobaricDemazure_eq_iff, hf]
  ring

/-- `isobaricDemazure R r` fixes scalar constants `C c`. -/
@[simp]
theorem isobaricDemazure_C (r : Fin (n - 1)) (c : R) :
    isobaricDemazure R r (C c) = C c :=
  isobaricDemazure_of_rename_eq r (rename_C _ c)

/-- `isobaricDemazure R r` fixes `1`. -/
@[simp]
theorem isobaricDemazure_one (r : Fin (n - 1)) :
    isobaricDemazure R r (1 : MvPolynomial (Fin n) R) = 1 :=
  isobaricDemazure_of_rename_eq r (map_one _)

/-- Every polynomial in the image of `isobaricDemazure R r` is symmetric in `strand r` and
`strandSucc r`. -/
@[simp]
theorem rename_isobaricDemazure_self (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    rename (transposition r) (isobaricDemazure R r f) = isobaricDemazure R r f := by
  rw [isobaricDemazure_apply, adjDividedDiff_apply, transposition_eq_swap,
    rename_swap_swapDividedDiff_self]

/-- Pointwise idempotence `π_r(π_r(f)) = π_r(f)`. -/
@[simp]
theorem isobaricDemazure_isobaricDemazure (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r (isobaricDemazure R r f) = isobaricDemazure R r f :=
  isobaricDemazure_of_rename_eq r (rename_isobaricDemazure_self r f)

/-- Operator idempotence `π_r * π_r = π_r` in `Module.End R (MvPolynomial (Fin n) R)`. -/
@[simp]
theorem isobaricDemazure_sq (r : Fin (n - 1)) :
    isobaricDemazure R r * isobaricDemazure R r = isobaricDemazure R r :=
  LinearMap.ext fun f ↦ isobaricDemazure_isobaricDemazure r f

/-- Linearity over `s_r`-invariant polynomials: if `s_r(g) = g`, then `π_r(g * f) = g * π_r(f)`. -/
theorem isobaricDemazure_mul_of_rename_eq (r : Fin (n - 1)) {g : MvPolynomial (Fin n) R}
    (hg : rename (transposition r) g = g) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r (g * f) = g * isobaricDemazure R r f := by
  rw [isobaricDemazure_eq_iff, map_mul, hg, mul_left_comm, mul_isobaricDemazure]
  ring

private lemma rename_transposition_prod_X_pow (r : Fin (n - 1)) (k : ℕ) :
    rename (transposition r) (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ k) =
      ∏ i : Fin n, X i ^ k := by
  rw [map_prod]
  simp only [map_pow, rename_X]
  exact Fintype.prod_equiv (transposition r)
    (fun i ↦ (X (transposition r i) : MvPolynomial (Fin n) R) ^ k)
    (fun j ↦ (X j : MvPolynomial (Fin n) R) ^ k) (fun _ ↦ rfl)

/-- The symmetric monomial `∏ i, X i ^ k` pulls out of `isobaricDemazure R r`. -/
theorem isobaricDemazure_prod_X_pow_mul (r : Fin (n - 1)) (k : ℕ)
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r ((∏ i : Fin n, X i ^ k) * f) =
      (∏ i : Fin n, X i ^ k) * isobaricDemazure R r f :=
  isobaricDemazure_mul_of_rename_eq r (rename_transposition_prod_X_pow r k) f

/-- `isobaricDemazure` commutes with scalar base change along any ring homomorphism
`φ : R →+* S`. -/
theorem map_isobaricDemazure {S : Type*} [CommRing S] (φ : R →+* S) (r : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (isobaricDemazure R r f) = isobaricDemazure S r (MvPolynomial.map φ f) := by
  symm
  rw [isobaricDemazure_eq_iff]
  have h := congrArg (MvPolynomial.map φ) (mul_isobaricDemazure r f)
  simpa only [map_mul, map_sub, map_X, map_rename] using h

private lemma strand_ne_of_dist_ge_two {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    strand r ≠ strand s ∧ strand r ≠ strandSucc s ∧
      strand s ≠ strand r ∧ strand s ≠ strandSucc r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro he; have := congrArg Fin.val he; simp only [val_strand, val_strandSucc] at this; omega)

/-- Distant isobaric Demazure operators (`|r - s| ≥ 2`) commute. -/
theorem isobaricDemazure_comm {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    isobaricDemazure R r * isobaricDemazure R s =
      isobaricDemazure R s * isobaricDemazure R r := by
  rcases strand_ne_of_dist_ge_two h with ⟨hrs, hrs', hsr, hsr'⟩
  let dr := adjDividedDiff R r
  let ds := adjDividedDiff R s
  let mr := Algebra.lmul R (MvPolynomial (Fin n) R) (X (strand r))
  let ms := Algebra.lmul R (MvPolynomial (Fin n) R) (X (strand s))
  have hcomm_dr_ms : dr * ms = ms * dr := adjDividedDiff_mul_lmul_X_of_ne (R := R) r hsr hsr'
  have hcomm_ds_mr : ds * mr = mr * ds := adjDividedDiff_mul_lmul_X_of_ne (R := R) s hrs hrs'
  have hcomm_d : dr * ds = ds * dr := adjDividedDiff_comm (R := R) h
  have hcomm_m : mr * ms = ms * mr := LinearMap.ext fun f ↦ by
    change X (strand r) * (X (strand s) * f) = X (strand s) * (X (strand r) * f); ring
  change (dr * mr) * (ds * ms) = (ds * ms) * (dr * mr)
  calc
    (dr * mr) * (ds * ms) = dr * (mr * ds) * ms := by simp only [mul_assoc]
    _ = (dr * ds) * (mr * ms) := by rw [← hcomm_ds_mr]; simp only [mul_assoc]
    _ = (ds * dr) * (ms * mr) := by rw [hcomm_d, hcomm_m]
    _ = ds * (dr * ms) * mr := by simp only [mul_assoc]
    _ = (ds * ms) * (dr * mr) := by rw [hcomm_dr_ms]; simp only [mul_assoc]

/-- Neighbouring isobaric Demazure operators (`|r - s| = 1`) satisfy the $0$-Hecke braid
relation `π_r * π_s * π_r = π_s * π_r * π_s`. -/
theorem isobaricDemazure_braid {r s : Fin (n - 1)}
    (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) :
    isobaricDemazure R r * isobaricDemazure R s * isobaricDemazure R r =
      isobaricDemazure R s * isobaricDemazure R r * isobaricDemazure R s := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      isobaricDemazure R i * isobaricDemazure R j * isobaricDemazure R i =
        isobaricDemazure R j * isobaricDemazure R i * isobaricDemazure R j from
    h.elim hfwd fun h' ↦ (hfwd h').symm
  intro i j hij
  refine LinearMap.ext fun f ↦ ?_
  change isobaricDemazure R i (isobaricDemazure R j (isobaricDemazure R i f)) =
    isobaricDemazure R j (isobaricDemazure R i (isobaricDemazure R j f))
  have hjs : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hi_ne_j : strand i ≠ strand j := by rw [hjs]; exact strand_ne_strandSucc i
  have hi_ne_js : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hdj_Xi : ∀ g : MvPolynomial (Fin n) R,
      X (strand i) * adjDividedDiff R j g = adjDividedDiff R j (X (strand i) * g) := fun g ↦
    (congrArg (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T g)
      (adjDividedDiff_mul_lmul_X_of_ne (R := R) j hi_ne_j hi_ne_js)).symm
  have hinv_XiXj : rename (transposition i) (X (strand i) * X (strand j) : MvPolynomial (Fin n) R) =
      X (strand i) * X (strand j) := by
    rw [map_mul, rename_X, rename_X, transposition_apply_strand, hjs,
      transposition_apply_strandSucc, mul_comm]
  have hdi_XiXj : ∀ g : MvPolynomial (Fin n) R,
      X (strand i) * X (strand j) * adjDividedDiff R i g =
        adjDividedDiff R i (X (strand i) * X (strand j) * g) := fun g ↦ by
    rw [adjDividedDiff_apply, adjDividedDiff_apply,
      swapDividedDiff_mul_of_rename_swap_eq (strand_ne_strandSucc i)
        (transposition_eq_swap i ▸ hinv_XiXj)]
  have hlhs :
      isobaricDemazure R i (isobaricDemazure R j (isobaricDemazure R i f)) =
        adjDividedDiff R i
          (adjDividedDiff R j (adjDividedDiff R i (X (strand i) ^ 2 * X (strand j) * f))) := by
    simp only [isobaricDemazure_apply]; rw [hdj_Xi, ← mul_assoc, hdi_XiXj]; congr 3; ring
  have hdot : ∀ g : MvPolynomial (Fin n) R,
      X (strand j) * adjDividedDiff R i g = adjDividedDiff R i (X (strand i) * g) - g := fun g ↦ by
    have hsub := congrArg (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T g)
      (adjDividedDiff_mul_lmul_X_strand_sub (R := R) i)
    change adjDividedDiff R i (X (strand i) * g) - X (strandSucc i) * adjDividedDiff R i g = g
      at hsub
    rw [hjs]; linear_combination -hsub
  have hzero :
      adjDividedDiff R j (X (strand i) * adjDividedDiff R j (X (strand j) * f)) = 0 := by
    rw [hdj_Xi, adjDividedDiff_apply, adjDividedDiff_apply, swapDividedDiff_swapDividedDiff_self]
  have hrhs :
      isobaricDemazure R j (isobaricDemazure R i (isobaricDemazure R j f)) =
        adjDividedDiff R j
          (adjDividedDiff R i (adjDividedDiff R j (X (strand i) ^ 2 * X (strand j) * f))) := by
    simp only [isobaricDemazure_apply]; rw [hdot, map_sub, hzero, sub_zero, hdj_Xi, hdj_Xi]
    congr 3; ring
  rw [hlhs, hrhs]
  exact congrArg
    (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T (X (strand i) ^ 2 * X (strand j) * f))
    (adjDividedDiff_braid (R := R) (Or.inl hij))

/-! ### Monomial Action Formulas -/

private lemma rename_transposition_compMonomial (r : Fin (n - 1)) (α : Fin n → ℕ) :
    rename (transposition r) (compMonomial R α) = compMonomial R (adjSwap α r) := by
  rw [rename_compMonomial]
  congr 1
  ext i
  simp [adjSwap_apply, transposition_eq_swap]

private lemma compMonomial_eq_rest_mul (r : Fin (n - 1)) (α : Fin n → ℕ) :
    compMonomial R α =
      (∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r), X i ^ α i) *
        (X (strand r) ^ α (strand r) * X (strandSucc r) ^ α (strandSucc r)) := by
  rw [compMonomial_eq_prod_X_pow]
  have h1 : strand r ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have h2 : strandSucc r ∈ (Finset.univ : Finset (Fin n)).erase (strand r) :=
    Finset.mem_erase.mpr ⟨(strand_ne_strandSucc r).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2]
  ring

private lemma rename_transposition_rest (r : Fin (n - 1)) (α : Fin n → ℕ) :
    rename (transposition r)
        (∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r),
          (X i : MvPolynomial (Fin n) R) ^ α i) =
      ∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r), X i ^ α i := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [map_pow, rename_X, transposition_eq_swap]
  rcases Finset.mem_erase.mp hi with ⟨h2, hi'⟩
  rcases Finset.mem_erase.mp hi' with ⟨h1, _⟩
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma compMonomial_update_pair (r : Fin (n - 1)) (α : Fin n → ℕ) (u v : ℕ) :
    compMonomial R (Function.update (Function.update α (strand r) u) (strandSucc r) v) =
      (∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r), X i ^ α i) *
        (X (strand r) ^ u * X (strandSucc r) ^ v) := by
  rw [compMonomial_eq_rest_mul r]
  have hne : strand r ≠ strandSucc r := strand_ne_strandSucc r
  have hprod :
      (∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r),
        (X i : MvPolynomial (Fin n) R) ^
          Function.update (Function.update α (strand r) u) (strandSucc r) v i) =
        ∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r), X i ^ α i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨h2, hi'⟩
    rcases Finset.mem_erase.mp hi' with ⟨h1, _⟩
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  rw [hprod, Function.update_of_ne hne, Function.update_self, Function.update_self]

/-- Monomial action of `isobaricDemazure R r` when `α (strandSucc r) ≤ α (strand r)`:
`π_r(x^α)` is the unweighted sum of `α_r - α_{r+1} + 1` composition monomials interpolating
between `α` and `adjSwap α r`. -/
theorem isobaricDemazure_compMonomial_of_ge (r : Fin (n - 1)) {α : Fin n → ℕ}
    (h : α (strandSucc r) ≤ α (strand r)) :
    isobaricDemazure R r (compMonomial R α) =
      ∑ k ∈ Finset.range (α (strand r) - α (strandSucc r) + 1),
        compMonomial R
          (Function.update (Function.update α (strand r) (α (strand r) - k))
            (strandSucc r) (α (strandSucc r) + k)) := by
  set a := α (strand r)
  set b := α (strandSucc r)
  set p := a - b
  have hap : a = b + p := by omega
  let xr : MvPolynomial (Fin n) R := X (strand r)
  let xs : MvPolynomial (Fin n) R := X (strandSucc r)
  let rest : MvPolynomial (Fin n) R :=
    ∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r), X i ^ α i
  have hsum_eq :
      (∑ k ∈ Finset.range (p + 1),
          compMonomial R (Function.update (Function.update α (strand r) (a - k))
            (strandSucc r) (b + k))) =
        rest * ((xr * xs) ^ b * ∑ k ∈ Finset.range (p + 1), xr ^ (p - k) * xs ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ p := by have := Finset.mem_range.mp hk; omega
    rw [compMonomial_update_pair r α, mul_pow]
    have hexp : a - k = b + (p - k) := by omega
    rw [hexp, pow_add, pow_add]
    ring
  rw [compMonomial_eq_rest_mul r α,
    isobaricDemazure_mul_of_rename_eq r (rename_transposition_rest r α), hsum_eq]
  congr 1
  rw [isobaricDemazure_eq_iff, map_mul, map_pow, map_pow, rename_X, rename_X,
    transposition_apply_strand, transposition_apply_strandSucc]
  have hrefl :
      (∑ k ∈ Finset.range (p + 1), xr ^ (p - k) * xs ^ k) =
        ∑ k ∈ Finset.range (p + 1), xr ^ k * xs ^ (p - k) := by
    rw [← Finset.sum_range_reflect (fun k ↦ xr ^ k * xs ^ (p - k)) (p + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < p + 1 := Finset.mem_range.mp hk
    rw [show p + 1 - 1 - k = p - k by omega, show p - (p - k) = k by omega]
  have hgeom : (xr - xs) * ∑ k ∈ Finset.range (p + 1), xr ^ (p - k) * xs ^ k =
      xr ^ (p + 1) - xs ^ (p + 1) := by
    rw [hrefl, mul_comm]; simpa only [Nat.add_sub_cancel] using geom_sum₂_mul xr xs (p + 1)
  have hpow_l : (xr * xs) ^ b * xr ^ (p + 1) = xr * (xr ^ a * xs ^ b) := by
    rw [mul_pow, hap, pow_add, pow_succ]; ring
  have hpow_r : (xr * xs) ^ b * xs ^ (p + 1) = xs * (xs ^ a * xr ^ b) := by
    rw [mul_pow, hap, pow_add, pow_succ]; ring
  change (xr - xs) * ((xr * xs) ^ b * ∑ k ∈ Finset.range (p + 1), xr ^ (p - k) * xs ^ k) =
    xr * (xr ^ a * xs ^ b) - xs * (xs ^ a * xr ^ b)
  linear_combination (xr * xs) ^ b * hgeom + hpow_l - hpow_r

/-- Monomial action of `isobaricDemazure R r` when `α (strand r) < α (strandSucc r)`:
`π_r(x^α)` is the negated unweighted sum of `α_{r+1} - α_r - 1` composition monomials. -/
theorem isobaricDemazure_compMonomial_of_lt (r : Fin (n - 1)) {α : Fin n → ℕ}
    (h : α (strand r) < α (strandSucc r)) :
    isobaricDemazure R r (compMonomial R α) =
      - ∑ k ∈ Finset.range (α (strandSucc r) - α (strand r) - 1),
          compMonomial R
            (Function.update (Function.update α (strand r) (α (strand r) + 1 + k))
              (strandSucc r) (α (strandSucc r) - 1 - k)) := by
  set a := α (strand r)
  set b := α (strandSucc r)
  set m := b - a - 1
  have hbm : b = a + 1 + m := by omega
  let xr : MvPolynomial (Fin n) R := X (strand r)
  let xs : MvPolynomial (Fin n) R := X (strandSucc r)
  let rest : MvPolynomial (Fin n) R :=
    ∏ i ∈ (Finset.univ.erase (strand r)).erase (strandSucc r), X i ^ α i
  have hsum_eq :
      (∑ k ∈ Finset.range m,
          compMonomial R (Function.update (Function.update α (strand r) (a + 1 + k))
            (strandSucc r) (b - 1 - k))) =
        rest * ((xr * xs) ^ (a + 1) * ∑ k ∈ Finset.range m, xr ^ k * xs ^ (m - 1 - k)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < m := Finset.mem_range.mp hk
    rw [compMonomial_update_pair r α, mul_pow,
      show b - 1 - k = a + 1 + (m - 1 - k) by omega, pow_add, pow_add]
    ring
  rw [compMonomial_eq_rest_mul r α,
    isobaricDemazure_mul_of_rename_eq r (rename_transposition_rest r α), hsum_eq, ← mul_neg]
  congr 1
  rw [isobaricDemazure_eq_iff, map_mul, map_pow, map_pow, rename_X, rename_X,
    transposition_apply_strand, transposition_apply_strandSucc]
  have hgeom : (xr - xs) * ∑ k ∈ Finset.range m, xr ^ k * xs ^ (m - 1 - k) = xr ^ m - xs ^ m := by
    rw [mul_comm]; exact geom_sum₂_mul xr xs m
  have hpow_l : (xr * xs) ^ (a + 1) * xs ^ m = xr * (xr ^ a * xs ^ b) := by
    rw [mul_pow, hbm, pow_add, pow_succ]; ring
  have hpow_r : (xr * xs) ^ (a + 1) * xr ^ m = xs * (xs ^ a * xr ^ b) := by
    rw [mul_pow, hbm, pow_add, pow_succ]; ring
  change (xr - xs) * -((xr * xs) ^ (a + 1) * ∑ k ∈ Finset.range m, xr ^ k * xs ^ (m - 1 - k)) =
    xr * (xr ^ a * xs ^ b) - xs * (xs ^ a * xr ^ b)
  linear_combination -(xr * xs) ^ (a + 1) * hgeom + hpow_l - hpow_r

/-- `isobaricDemazure R r` annihilates `compMonomial R α` when
`α (strand r) + 1 = α (strandSucc r)`. -/
theorem isobaricDemazure_compMonomial_of_succ_eq (r : Fin (n - 1)) {α : Fin n → ℕ}
    (h : α (strand r) + 1 = α (strandSucc r)) :
    isobaricDemazure R r (compMonomial R α) = 0 := by
  rw [isobaricDemazure_compMonomial_of_lt r (by omega),
    show α (strandSucc r) - α (strand r) - 1 = 0 by omega]
  simp

end IsobaricDemazure

/-! ### Key Polynomials -/

section KeyPolynomials

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Every weak composition that is not weakly decreasing (antitone) admits an adjacent ascent
`α (strand r) < α (strandSucc r)`. -/
theorem exists_ascent_of_not_antitone {α : Fin n → ℕ} (h : ¬ Antitone α) :
    ∃ r : Fin (n - 1), α (strand r) < α (strandSucc r) := by
  by_contra hno; push Not at hno; apply h; intro i j hij
  have hstep : ∀ k : ℕ, ∀ (a : Fin n) (ha : (a : ℕ) + k < n), α ⟨(a : ℕ) + k, ha⟩ ≤ α a := by
    intro k; induction k with
    | zero => intro a _; exact le_rfl
    | succ k ih =>
      intro a ha
      let r : Fin (n - 1) := ⟨(a : ℕ) + k, by omega⟩
      have h1 := hno r
      rw [show strand r = ⟨(a : ℕ) + k, by omega⟩ from Fin.ext (by simp only [val_strand, r]),
        show strandSucc r = ⟨(a : ℕ) + (k + 1), ha⟩ from
          Fin.ext (by simp only [val_strandSucc, r]; omega)] at h1
      exact h1.trans (ih a (by omega))
  have hdiff : (i : ℕ) + ((j : ℕ) - (i : ℕ)) < n := by
    have := j.isLt; have := Fin.le_def.mp hij; omega
  have hj_eq : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), hdiff⟩ : Fin n) = j :=
    Fin.ext (by dsimp; have := Fin.le_def.mp hij; omega)
  simpa only [hj_eq] using hstep ((j : ℕ) - (i : ℕ)) i hdiff

variable (R) in
/-- The key polynomial (type-$A$ Demazure character) `κ_α ∈ MvPolynomial (Fin n) R` associated to
a weak composition `α : Fin n → ℕ`. For weakly decreasing `α`, `κ_α = x^α`; otherwise `κ_α` is
obtained by applying the isobaric Demazure operator `π_r` to `κ_{s_r α}` at an adjacent ascent. -/
noncomputable def keyPolynomial (α : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  if h : compInvCount α = 0 then
    compMonomial R α
  else
    let r := (exists_ascent_of_not_antitone (mt (compInvCount_eq_zero_iff_antitone α).mpr h)).choose
    isobaricDemazure R r (keyPolynomial (adjSwap α r))
termination_by compInvCount α
decreasing_by
  have hr := (exists_ascent_of_not_antitone
    (mt (compInvCount_eq_zero_iff_antitone α).mpr h)).choose_spec
  have := compInvCount_adjSwap_of_lt hr; omega

/-- On any weakly decreasing (antitone) weak composition `α`,
`keyPolynomial R α = compMonomial R α`. -/
theorem keyPolynomial_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    keyPolynomial R α = compMonomial R α := by
  rw [keyPolynomial]; split_ifs with h0
  · rfl
  · exact absurd ((compInvCount_eq_zero_iff_antitone α).mpr hα) h0

/-- The key polynomial of the zero weak composition is `1`. -/
@[simp]
theorem keyPolynomial_zero : keyPolynomial R (0 : Fin n → ℕ) = 1 := by
  rw [keyPolynomial_of_antitone (fun _ _ _ ↦ le_rfl), compMonomial_zero]

private lemma adjSwap_comm {α : Fin n → ℕ} {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    adjSwap (adjSwap α r) s = adjSwap (adjSwap α s) r := by
  ext i
  change α ((transposition r * transposition s) i) = α ((transposition s * transposition r) i)
  rw [transposition_mul_transposition_comm h]

private lemma adjSwap_braid {α : Fin n → ℕ} {r s : Fin (n - 1)}
    (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) :
    adjSwap (adjSwap (adjSwap α r) s) r = adjSwap (adjSwap (adjSwap α s) r) s := by
  ext i
  change α ((transposition r * transposition s * transposition r) i) =
    α ((transposition s * transposition r * transposition s) i)
  rw [transposition_braid h]

private lemma adjSwap_apply_of_dist_ge_two (α : Fin n → ℕ) {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    adjSwap α s (strand r) = α (strand r) ∧ adjSwap α s (strandSucc r) = α (strandSucc r) := by
  rcases strand_ne_of_dist_ge_two h with ⟨hrs, hrs', _, _⟩
  have hsr_ne1 : strandSucc r ≠ strand s := by
    intro he; have := congrArg Fin.val he; simp only [val_strand, val_strandSucc] at this; omega
  have hsr_ne2 : strandSucc r ≠ strandSucc s := by
    intro he; have := congrArg Fin.val he; simp only [val_strandSucc] at this; omega
  refine ⟨?_, ?_⟩ <;> simp only [adjSwap_apply, transposition_eq_swap]
  · rw [Equiv.swap_apply_of_ne_of_ne hrs hrs']
  · rw [Equiv.swap_apply_of_ne_of_ne hsr_ne1 hsr_ne2]

private lemma isobaricDemazure_comm_apply {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r (isobaricDemazure R s f) =
      isobaricDemazure R s (isobaricDemazure R r f) :=
  congrArg (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T f) (isobaricDemazure_comm h)

private lemma isobaricDemazure_braid_apply {r s : Fin (n - 1)}
    (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R r (isobaricDemazure R s (isobaricDemazure R r f)) =
      isobaricDemazure R s (isobaricDemazure R r (isobaricDemazure R s f)) :=
  congrArg (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T f) (isobaricDemazure_braid h)

private lemma keyPolynomial_diamond_adj {α : Fin n → ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j)
    (hi : α (strand i) < α (strandSucc i)) (hj : α (strand j) < α (strandSucc j))
    (ih : ∀ (β : Fin n → ℕ), compInvCount β < compInvCount α →
      ∀ t : Fin (n - 1), β (strand t) < β (strandSucc t) →
        keyPolynomial R β = isobaricDemazure R t (keyPolynomial R (adjSwap β t))) :
    isobaricDemazure R i (keyPolynomial R (adjSwap α i)) =
      isobaricDemazure R j (keyPolynomial R (adjSwap α j)) := by
  have hjs : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hi_ne_js : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hsi_ne_js : strandSucc i ≠ strandSucc j := by rw [← hjs]; exact strand_ne_strandSucc j
  have hsi_ne_i : strandSucc i ≠ strand i := (strand_ne_strandSucc i).symm
  let α₁ := adjSwap α i
  let α₂ := adjSwap α₁ j
  let α₃ := adjSwap α₂ i
  have hc₁ : compInvCount α₁ < compInvCount α :=
    Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hi).le
  have hα₁j : α₁ (strand j) < α₁ (strandSucc j) := by
    simp only [α₁, adjSwap_apply, hjs, transposition_eq_swap, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hi_ne_js.symm hsi_ne_js.symm]
    exact hi.trans (hjs ▸ hj)
  have hc₂ : compInvCount α₂ < compInvCount α :=
    (Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hα₁j).le).trans hc₁
  have hα₂i : α₂ (strand i) < α₂ (strandSucc i) := by
    simp only [α₂, α₁, adjSwap_apply, transposition_eq_swap, hjs]
    rw [Equiv.swap_apply_of_ne_of_ne hsi_ne_i.symm hi_ne_js, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi_ne_js.symm hsi_ne_js.symm]
    exact hjs ▸ hj
  let β₁ := adjSwap α j
  let β₂ := adjSwap β₁ i
  let β₃ := adjSwap β₂ j
  have hcb₁ : compInvCount β₁ < compInvCount α :=
    Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hj).le
  have hβ₁i : β₁ (strand i) < β₁ (strandSucc i) := by
    simp only [β₁, adjSwap_apply, transposition_eq_swap, hjs]
    rw [Equiv.swap_apply_of_ne_of_ne hsi_ne_i.symm hi_ne_js, Equiv.swap_apply_left]
    exact hi.trans (hjs ▸ hj)
  have hcb₂ : compInvCount β₂ < compInvCount α :=
    (Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hβ₁i).le).trans hcb₁
  have hβ₂j : β₂ (strand j) < β₂ (strandSucc j) := by
    simp only [β₂, β₁, adjSwap_apply, transposition_eq_swap, hjs]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hsi_ne_i.symm hi_ne_js,
      Equiv.swap_apply_of_ne_of_ne hi_ne_js.symm hsi_ne_js.symm, Equiv.swap_apply_right]
    exact hi
  have h3eq : α₃ = β₃ := adjSwap_braid (Or.inl hij)
  change isobaricDemazure R i (keyPolynomial R α₁) = isobaricDemazure R j (keyPolynomial R β₁)
  rw [ih α₁ hc₁ j hα₁j, ih α₂ hc₂ i hα₂i, ih β₁ hcb₁ i hβ₁i, ih β₂ hcb₂ j hβ₂j]
  change isobaricDemazure R i (isobaricDemazure R j (isobaricDemazure R i (keyPolynomial R α₃))) =
    isobaricDemazure R j (isobaricDemazure R i (isobaricDemazure R j (keyPolynomial R β₃)))
  rw [h3eq, isobaricDemazure_braid_apply (Or.inl hij)]

/-- Recursion for `keyPolynomial` at ANY adjacent ascent `α (strand r) < α (strandSucc r)`:
`κ_α = π_r(κ_{s_r α})`. -/
theorem keyPolynomial_eq_isobaricDemazure_of_lt {α : Fin n → ℕ} {r : Fin (n - 1)}
    (hr : α (strand r) < α (strandSucc r)) :
    keyPolynomial R α = isobaricDemazure R r (keyPolynomial R (adjSwap α r)) := by
  suffices hmain : ∀ m : ℕ, ∀ (β : Fin n → ℕ), compInvCount β = m →
      ∀ t : Fin (n - 1), β (strand t) < β (strandSucc t) →
        keyPolynomial R β = isobaricDemazure R t (keyPolynomial R (adjSwap β t)) from
    hmain (compInvCount α) α rfl r hr
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro β hm t ht
    have h0 : compInvCount β ≠ 0 := by have := compInvCount_adjSwap_of_lt ht; omega
    have hih : ∀ γ : Fin n → ℕ, compInvCount γ < compInvCount β →
        ∀ u : Fin (n - 1), γ (strand u) < γ (strandSucc u) →
          keyPolynomial R γ = isobaricDemazure R u (keyPolynomial R (adjSwap γ u)) :=
      fun γ hγ ↦ ih (compInvCount γ) (hm ▸ hγ) γ rfl
    rw [keyPolynomial]
    split_ifs with h0'
    · exact absurd h0' h0
    set s :=
      (exists_ascent_of_not_antitone (mt (compInvCount_eq_zero_iff_antitone β).mpr h0')).choose
    have hs : β (strand s) < β (strandSucc s) :=
      (exists_ascent_of_not_antitone (mt (compInvCount_eq_zero_iff_antitone β).mpr h0')).choose_spec
    dsimp only
    rcases eq_or_ne t s with rfl | hts
    · rfl
    have hv : (t : ℕ) ≠ (s : ℕ) := fun h ↦ hts (Fin.ext h)
    by_cases hadj : (t : ℕ) + 1 = s ∨ (s : ℕ) + 1 = t
    · rcases hadj with hts1 | hst1
      · exact (keyPolynomial_diamond_adj hts1 ht hs hih).symm
      · exact keyPolynomial_diamond_adj hst1 hs ht hih
    · have hdist : (t : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ t := by omega
      have hcs : compInvCount (adjSwap β s) < compInvCount β :=
        Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hs).le
      have hct : compInvCount (adjSwap β t) < compInvCount β :=
        Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt ht).le
      have hst_lt : adjSwap β s (strand t) < adjSwap β s (strandSucc t) := by
        rcases adjSwap_apply_of_dist_ge_two β hdist with ⟨h1, h2⟩; rwa [h1, h2]
      have hts_lt : adjSwap β t (strand s) < adjSwap β t (strandSucc s) := by
        rcases adjSwap_apply_of_dist_ge_two β hdist.symm with ⟨h1, h2⟩; rwa [h1, h2]
      rw [hih (adjSwap β s) hcs t hst_lt, hih (adjSwap β t) hct s hts_lt, adjSwap_comm hdist,
        isobaricDemazure_comm_apply hdist.symm]

private lemma isobaricDemazure_keyPolynomial_of_eq {α : Fin n → ℕ} {r : Fin (n - 1)}
    (hr : α (strand r) = α (strandSucc r)) :
    isobaricDemazure R r (keyPolynomial R α) = keyPolynomial R α := by
  suffices hmain : ∀ m : ℕ, ∀ (β : Fin n → ℕ), compInvCount β = m →
      ∀ u : Fin (n - 1), β (strand u) = β (strandSucc u) →
        isobaricDemazure R u (keyPolynomial R β) = keyPolynomial R β from
    hmain (compInvCount α) α rfl r hr
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro β hm u hu
    by_cases h0 : compInvCount β = 0
    · have hanti : Antitone β := (compInvCount_eq_zero_iff_antitone β).mp h0
      rw [keyPolynomial_of_antitone hanti]
      refine isobaricDemazure_of_rename_eq u ?_
      rw [rename_transposition_compMonomial]; congr 1; ext i
      simp only [adjSwap_apply, transposition_eq_swap]
      by_cases h1 : i = strand u
      · subst h1; simp [hu]
      · by_cases h2 : i = strandSucc u
        · subst h2; simp [hu]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · obtain ⟨t, ht⟩ :=
        exists_ascent_of_not_antitone (mt (compInvCount_eq_zero_iff_antitone β).mpr h0)
      have htu : t ≠ u := by rintro rfl; exact absurd hu (ne_of_lt ht)
      have hv : (t : ℕ) ≠ (u : ℕ) := fun h ↦ htu (Fin.ext h)
      have hct : compInvCount (adjSwap β t) < m :=
        hm ▸ Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt ht).le
      rw [keyPolynomial_eq_isobaricDemazure_of_lt ht]
      by_cases hadj : (u : ℕ) + 1 = t ∨ (t : ℕ) + 1 = u
      · let β₁ := adjSwap β t
        let γ := adjSwap β₁ u
        have hstep : β₁ (strand u) < β₁ (strandSucc u) ∧ γ (strand t) = γ (strandSucc t) := by
          rcases hadj with hut | htu1
          · have hts : strand t = strandSucc u := strand_eq_strandSucc_of_succ hut
            have hu_ne_ts : strand u ≠ strandSucc t := strand_ne_strandSucc_of_succ hut
            have hsu_ne_ts : strandSucc u ≠ strandSucc t := by
              rw [← hts]; exact strand_ne_strandSucc t
            have hsu_ne_u : strandSucc u ≠ strand u := (strand_ne_strandSucc u).symm
            refine ⟨?_, ?_⟩
            · simp only [β₁, adjSwap_apply, transposition_eq_swap, hts]
              rw [Equiv.swap_apply_of_ne_of_ne hsu_ne_u.symm hu_ne_ts, Equiv.swap_apply_left, hu]
              exact hts ▸ ht
            · simp only [γ, β₁, adjSwap_apply, transposition_eq_swap, hts]
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hsu_ne_u.symm hu_ne_ts,
                Equiv.swap_apply_of_ne_of_ne hu_ne_ts.symm hsu_ne_ts.symm, Equiv.swap_apply_right,
                hu]
          · have hus : strand u = strandSucc t := strand_eq_strandSucc_of_succ htu1
            have ht_ne_us : strand t ≠ strandSucc u := strand_ne_strandSucc_of_succ htu1
            have hst_ne_us : strandSucc t ≠ strandSucc u := by
              rw [← hus]; exact strand_ne_strandSucc u
            have hst_ne_t : strandSucc t ≠ strand t := (strand_ne_strandSucc t).symm
            refine ⟨?_, ?_⟩
            · simp only [β₁, adjSwap_apply, transposition_eq_swap, hus]
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ht_ne_us.symm hst_ne_us.symm,
                ← hu]
              exact hus ▸ ht
            · simp only [γ, β₁, adjSwap_apply, transposition_eq_swap, hus]
              rw [Equiv.swap_apply_of_ne_of_ne hst_ne_t.symm ht_ne_us, Equiv.swap_apply_left,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ht_ne_us.symm hst_ne_us.symm]
              exact hus ▸ hu
        have hcγ : compInvCount γ < m :=
          (Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hstep.1).le).trans hct
        rw [keyPolynomial_eq_isobaricDemazure_of_lt hstep.1,
          isobaricDemazure_braid_apply hadj, ih (compInvCount γ) hcγ γ rfl t hstep.2]
      · have hdist : (u : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ u := by omega
        have heq_t : adjSwap β t (strand u) = adjSwap β t (strandSucc u) := by
          rcases adjSwap_apply_of_dist_ge_two β hdist with ⟨h1, h2⟩; rw [h1, h2, hu]
        rw [isobaricDemazure_comm_apply hdist,
          ih (compInvCount (adjSwap β t)) hct (adjSwap β t) rfl u heq_t]

/-- If `α (strand r) ≤ α (strandSucc r)`, then `π_r` fixes `keyPolynomial R α`. -/
theorem isobaricDemazure_keyPolynomial_of_le (r : Fin (n - 1)) {α : Fin n → ℕ}
    (h : α (strand r) ≤ α (strandSucc r)) :
    isobaricDemazure R r (keyPolynomial R α) = keyPolynomial R α := by
  rcases h.eq_or_lt with heq | hlt
  · exact isobaricDemazure_keyPolynomial_of_eq heq
  · rw [keyPolynomial_eq_isobaricDemazure_of_lt hlt, isobaricDemazure_isobaricDemazure]

/-- If `α (strandSucc r) < α (strand r)`, then `π_r` sends `keyPolynomial R α` to
`keyPolynomial R (adjSwap α r)`. -/
theorem isobaricDemazure_keyPolynomial_of_gt (r : Fin (n - 1)) {α : Fin n → ℕ}
    (h : α (strandSucc r) < α (strand r)) :
    isobaricDemazure R r (keyPolynomial R α) = keyPolynomial R (adjSwap α r) := by
  have hlt : adjSwap α r (strand r) < adjSwap α r (strandSucc r) := by
    simpa only [adjSwap_apply, transposition_apply_strand, transposition_apply_strandSucc] using h
  simpa only [adjSwap_adjSwap] using (keyPolynomial_eq_isobaricDemazure_of_lt (R := R) hlt).symm

/-- Complete action of `isobaricDemazure R r` on `keyPolynomial R α`. -/
theorem isobaricDemazure_keyPolynomial (r : Fin (n - 1)) (α : Fin n → ℕ) :
    isobaricDemazure R r (keyPolynomial R α) =
      if α (strandSucc r) < α (strand r) then keyPolynomial R (adjSwap α r)
      else keyPolynomial R α := by
  split_ifs with h
  · exact isobaricDemazure_keyPolynomial_of_gt r h
  · exact isobaricDemazure_keyPolynomial_of_le r (le_of_not_gt h)

/-- If `α (strand r) ≤ α (strandSucc r)`, then `keyPolynomial R α` is symmetric in `strand r` and
`strandSucc r`. -/
theorem rename_keyPolynomial_of_le (r : Fin (n - 1)) {α : Fin n → ℕ}
    (h : α (strand r) ≤ α (strandSucc r)) :
    rename (transposition r) (keyPolynomial R α) = keyPolynomial R α := by
  rw [← isobaricDemazure_keyPolynomial_of_le r h, rename_isobaricDemazure_self]

private lemma compInvCount_ind {P : (Fin n → ℕ) → Prop}
    (h_anti : ∀ α, Antitone α → P α)
    (h_step : ∀ (α : Fin n → ℕ) (r : Fin (n - 1)),
      α (strand r) < α (strandSucc r) → P (adjSwap α r) → P α) (α : Fin n → ℕ) : P α := by
  suffices hmain : ∀ m : ℕ, ∀ β : Fin n → ℕ, compInvCount β = m → P β from
    hmain (compInvCount α) α rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro β hm
    by_cases h0 : compInvCount β = 0
    · exact h_anti β ((compInvCount_eq_zero_iff_antitone β).mp h0)
    · obtain ⟨r, hr⟩ :=
        exists_ascent_of_not_antitone (mt (compInvCount_eq_zero_iff_antitone β).mpr h0)
      have hcr : compInvCount (adjSwap β r) < m :=
        hm ▸ Nat.lt_of_succ_le (compInvCount_adjSwap_of_lt hr).le
      exact h_step β r hr (ih (compInvCount (adjSwap β r)) hcr (adjSwap β r) rfl)

/-- Uniqueness characterization of `keyPolynomial`: any family matching `compMonomial R` on
antitone compositions and satisfying the `isobaricDemazure` ascent recursion equals
`keyPolynomial R`. -/
theorem keyPolynomial_eq_of_ind {f : (Fin n → ℕ) → MvPolynomial (Fin n) R}
    (h_anti : ∀ α : Fin n → ℕ, Antitone α → f α = compMonomial R α)
    (h_step : ∀ (α : Fin n → ℕ) (r : Fin (n - 1)),
      α (strand r) < α (strandSucc r) → f α = isobaricDemazure R r (f (adjSwap α r)))
    (α : Fin n → ℕ) :
    f α = keyPolynomial R α :=
  compInvCount_ind (P := fun β ↦ f β = keyPolynomial R β)
    (fun β hβ ↦ by rw [h_anti β hβ, keyPolynomial_of_antitone hβ])
    (fun β r hr ih ↦ by rw [h_step β r hr, keyPolynomial_eq_isobaricDemazure_of_lt hr, ih]) α

/-- Key polynomials commute with scalar base change along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_keyPolynomial {S : Type*} [CommRing S] (φ : R →+* S) (α : Fin n → ℕ) :
    MvPolynomial.map φ (keyPolynomial R α) = keyPolynomial S α :=
  keyPolynomial_eq_of_ind (f := fun β ↦ MvPolynomial.map φ (keyPolynomial R β))
    (fun β hβ ↦ by rw [keyPolynomial_of_antitone hβ, map_compMonomial])
    (fun β r hr ↦ by rw [keyPolynomial_eq_isobaricDemazure_of_lt hr, map_isobaricDemazure]) α

/-- Every key polynomial over `R` is the base change of the integral key polynomial over `ℤ`. -/
theorem keyPolynomial_eq_map_int (α : Fin n → ℕ) :
    keyPolynomial R α = MvPolynomial.map (Int.castRingHom R) (keyPolynomial ℤ α) :=
  (map_keyPolynomial (Int.castRingHom R) α).symm

/-- Uniformly shifting a weak composition `α` by `k` multiplies its key polynomial by
`∏ i : Fin n, X i ^ k`. -/
theorem keyPolynomial_compShiftRight (α : Fin n → ℕ) (k : ℕ) :
    keyPolynomial R (compShiftRight α k) = (∏ i : Fin n, X i ^ k) * keyPolynomial R α :=
  compInvCount_ind
    (P := fun β ↦ keyPolynomial R (compShiftRight β k) = (∏ i : Fin n, X i ^ k) * keyPolynomial R β)
    (fun β hβ ↦ by
      have hβ' : Antitone (compShiftRight β k) := fun _ _ hij ↦ Nat.add_le_add_right (hβ hij) k
      rw [keyPolynomial_of_antitone hβ', keyPolynomial_of_antitone hβ, compMonomial_compShiftRight])
    (fun β r hr ih ↦ by
      have hr' : compShiftRight β k (strand r) < compShiftRight β k (strandSucc r) :=
        Nat.add_lt_add_right hr k
      rw [keyPolynomial_eq_isobaricDemazure_of_lt hr', adjSwap_compShiftRight, ih,
        isobaricDemazure_prod_X_pow_mul, ← keyPolynomial_eq_isobaricDemazure_of_lt hr]) α

/-- Uniformly shifting a weak composition preserves and reflects multiplicity-freeness of its key
polynomial. -/
theorem isMultiplicityFree_keyPolynomial_compShiftRight_iff (α : Fin n → ℕ) (k : ℕ) :
    (keyPolynomial R (compShiftRight α k)).IsMultiplicityFree ↔
      (keyPolynomial R α).IsMultiplicityFree := by
  rw [keyPolynomial_compShiftRight, isMultiplicityFree_prod_univ_X_pow_mul_iff]

end KeyPolynomials

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete key polynomial witness: `κ_{(0, 1, 1)} = x_1 x_2 + x_0 x_2 + x_0 x_1` in
`ℤ[x_0, x_1, x_2]`. -/
theorem keyPolynomial_int_zero_one_one :
    keyPolynomial ℤ (![0, 1, 1] : Fin 3 → ℕ) =
      X 1 * X 2 + X 0 * X 2 + X 0 * X 1 := by
  have hs0 : strand (n := 3) (0 : Fin 2) = 0 := Fin.ext (by simp)
  have hss0 : strandSucc (n := 3) (0 : Fin 2) = 1 := Fin.ext (by simp)
  have hs1 : strand (n := 3) (1 : Fin 2) = 1 := Fin.ext (by simp)
  have hss1 : strandSucc (n := 3) (1 : Fin 2) = 2 := Fin.ext (by simp)
  have ht0 : ∀ x : Fin 3, transposition (n := 3) (0 : Fin 2) x = Equiv.swap (0 : Fin 3) 1 x := by
    intro x; rw [transposition_eq_swap, hs0, hss0]
  have ht1 : ∀ x : Fin 3, transposition (n := 3) (1 : Fin 2) x = Equiv.swap (1 : Fin 3) 2 x := by
    intro x; rw [transposition_eq_swap, hs1, hss1]
  have h110_anti : Antitone (![1, 1, 0] : Fin 3 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have h110 : keyPolynomial ℤ (![1, 1, 0] : Fin 3 → ℕ) = X 0 * X 1 := by
    rw [keyPolynomial_of_antitone h110_anti, compMonomial_eq_prod_X_pow, Fin.prod_univ_three]
    simp
  have h101_swap : adjSwap (![1, 0, 1] : Fin 3 → ℕ) (1 : Fin 2) = ![1, 1, 0] := by
    ext i; simp only [adjSwap_apply, ht1]; fin_cases i <;> decide
  have h101_lt : (![1, 0, 1] : Fin 3 → ℕ) (strand (1 : Fin 2)) <
      (![1, 0, 1] : Fin 3 → ℕ) (strandSucc (1 : Fin 2)) := by
    rw [hs1, hss1]; decide
  have h101 : keyPolynomial ℤ (![1, 0, 1] : Fin 3 → ℕ) = X 0 * X 1 + X 0 * X 2 := by
    rw [keyPolynomial_eq_isobaricDemazure_of_lt h101_lt, h101_swap, h110, isobaricDemazure_eq_iff,
      map_mul, rename_X, rename_X, ht1, ht1, hs1, hss1]
    simp only [
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_left]
    ring
  have h011_swap : adjSwap (![0, 1, 1] : Fin 3 → ℕ) (0 : Fin 2) = ![1, 0, 1] := by
    ext i; simp only [adjSwap_apply, ht0]; fin_cases i <;> decide
  have h011_lt : (![0, 1, 1] : Fin 3 → ℕ) (strand (0 : Fin 2)) <
      (![0, 1, 1] : Fin 3 → ℕ) (strandSucc (0 : Fin 2)) := by
    rw [hs0, hss0]; decide
  rw [keyPolynomial_eq_isobaricDemazure_of_lt h011_lt, h011_swap, h101, isobaricDemazure_eq_iff,
    map_add, map_mul, map_mul, rename_X, rename_X, rename_X, ht0, ht0, ht0, hs0, hss0]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- Non-vacuity witness: the key polynomial `κ_{(0, 1, 1)}` over `ℤ` is multiplicity-free. -/
theorem isMultiplicityFree_keyPolynomial_int_zero_one_one :
    (keyPolynomial ℤ (![0, 1, 1] : Fin 3 → ℕ)).IsMultiplicityFree := by
  rw [keyPolynomial_int_zero_one_one]
  let w : Fin 3 → (Fin 3 →₀ ℕ) :=
    ![compToFinsupp ![0, 1, 1], compToFinsupp ![1, 0, 1], compToFinsupp ![1, 1, 0]]
  have hsum :
      (X 1 * X 2 + X 0 * X 2 + X 0 * X 1 : MvPolynomial (Fin 3) ℤ) =
        ∑ i : Fin 3, monomial (w i) (1 : ℤ) := by
    rw [Fin.sum_univ_three]
    have hm : ∀ (α : Fin 3 → ℕ),
        monomial (compToFinsupp α) (1 : ℤ) =
          X 0 ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 := fun α ↦ by
      change compMonomial ℤ α = _
      rw [compMonomial_eq_prod_X_pow, Fin.prod_univ_three]
    simp [w, hm]
  rw [hsum]
  refine isMultiplicityFree_sum_monomial_one_of_injOn fun i _ j _ hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢

end Witnesses

end KeyPolynomial
