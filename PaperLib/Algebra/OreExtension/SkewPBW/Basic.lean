module

public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Tactic.Abel

/-!
# Skew Poincaré–Birkhoff–Witt Extensions: Core Structure and Basic API

Foundational structure and basic API for skew Poincaré–Birkhoff–Witt (SPBW) extensions
`SkewPBWExtension R A n` over an arbitrary (not necessarily commutative) unital associative ring
`R` in `n` indeterminates, formalized under standard Lean axioms.

## Main declarations

- `SkewPBWExtension`: bundled structure for an SPBW extension `A = σ(R)⟨x₁, …, xₙ⟩` over `R`
  equipped with an injective ring homomorphism `toRingHom : R →+* A`, generators
  `var : Fin n → A`, unique left-coefficient PBW monomial representation
  `existsUnique_finsupp_sum`, variable–scalar skew commutation `comm_var_scalar`, and
  variable–variable skew commutation `comm_var_var`.
- `SkewPBWExtension.monomial`, `SkewPBWExtension.monomialPrefix`,
  `SkewPBWExtension.monomialSuffix`, `SkewPBWExtension.coeff`, `SkewPBWExtension.leftModule`,
  `SkewPBWExtension.monomialBasis`: standard ordered monomials `x₁^{α₁} ⋯ xₙ^{αₙ}`,
  prefix/suffix factorizations, left-coefficient extraction, left `R`-module structure, and free
  `R`-basis.
- `SkewPBWExtension.sigma`, `SkewPBWExtension.delta`, `SkewPBWExtension.var_mul_toRingHom`,
  `SkewPBWExtension.sigma_injective`, `SkewPBWExtension.delta_mul`, `SkewPBWExtension.delta_one`,
  `SkewPBWExtension.sigma_delta_unique`: canonical injective ring endomorphisms `σᵢ : R →+* R`
  and `σᵢ`-derivations `δᵢ : R →+ R` governing `xᵢ r = σᵢ(r) xᵢ + δᵢ(r)`.
- `SkewPBWExtension.commCoeff`, `SkewPBWExtension.IsQuasiCommutative`,
  `SkewPBWExtension.IsBijective`, `SkewPBWExtension.IsDerivationType`,
  `SkewPBWExtension.IsEndomorphismType`: commutation coefficients `d_{i,j}` and structural
  subclasses of SPBW extensions.
-/

public section

universe u v

/-- A skew Poincaré–Birkhoff–Witt (SPBW) extension `A = σ(R)⟨x₁, …, xₙ⟩` over a unital associative
ring `R` in `n` ordered indeterminates `var 0, …, var (n - 1)`, characterized by an injective
scalar ring homomorphism `toRingHom : R →+* A`, unique left-coefficient representation in the
standard ordered monomials `x₁^{α₁} ⋯ xₙ^{αₙ}`, and skew commutation relations between
indeterminates and scalars and between pairs of indeterminates. -/
@[ext]
structure SkewPBWExtension (R : Type u) (A : Type v) [Ring R] [Ring A] (n : ℕ) where
  /-- The injective ring homomorphism embedding the coefficient ring `R` into `A`. -/
  toRingHom : R →+* A
  /-- Injectivity of the scalar embedding `toRingHom`. -/
  injective_toRingHom : Function.Injective toRingHom
  /-- The `n` ordered indeterminates of the extension. -/
  var : Fin n → A
  /-- Every element of `A` has a unique finite left-coefficient expansion in standard monomials. -/
  existsUnique_finsupp_sum :
    ∀ f : A, ∃! c : (Fin n → ℕ) →₀ R,
      f = c.sum (fun α r ↦ toRingHom r * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod)
  /-- Skew commutation between each indeterminate and nonzero scalars. -/
  comm_var_scalar :
    ∀ (i : Fin n) (r : R), r ≠ 0 →
      ∃ c : R, c ≠ 0 ∧ ∃ b : R, var i * toRingHom r - toRingHom c * var i = toRingHom b
  /-- Skew commutation between pairs of indeterminates up to affine left-linear terms. -/
  comm_var_var :
    ∀ (i j : Fin n),
      ∃ d : R, d ≠ 0 ∧ ∃ (r₀ : R) (r : Fin n → R),
        var j * var i - toRingHom d * (var i * var j) =
          toRingHom r₀ + ∑ k : Fin n, toRingHom (r k) * var k

namespace SkewPBWExtension

section MonomialsAndCoeffs

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

/-- The standard ordered monomial `var 0 ^ α 0 * ⋯ * var (n - 1) ^ α (n - 1)` associated with
multi-index `α : Fin n → ℕ`. -/
def monomial (E : SkewPBWExtension R A n) (α : Fin n → ℕ) : A :=
  (List.ofFn fun i : Fin n ↦ E.var i ^ α i).prod

/-- Definitional unfolding of `SkewPBWExtension.monomial`. -/
theorem monomial_def (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.monomial α = (List.ofFn fun i : Fin n ↦ E.var i ^ α i).prod := by
  rw [monomial]

/-- Expression of `E.monomial α` as a product over `List.finRange n`. -/
theorem monomial_eq_finRange_prod (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.monomial α = ((List.finRange n).map fun i : Fin n ↦ E.var i ^ α i).prod := by
  rw [monomial, List.ofFn_eq_map]

/-- The prefix product `var 0 ^ α 0 * ⋯ * var (k - 1) ^ α (k - 1)` of a standard monomial. -/
def monomialPrefix (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) : A :=
  (((List.finRange n).take k).map fun i : Fin n ↦ E.var i ^ α i).prod

/-- The suffix product `var k ^ α k * ⋯ * var (n - 1) ^ α (n - 1)` of a standard monomial. -/
def monomialSuffix (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) : A :=
  (((List.finRange n).drop k).map fun i : Fin n ↦ E.var i ^ α i).prod

/-- Definitional unfolding of `SkewPBWExtension.monomialPrefix`. -/
theorem monomialPrefix_def (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) :
    E.monomialPrefix α k =
      (((List.finRange n).take k).map fun i : Fin n ↦ E.var i ^ α i).prod := by
  rw [monomialPrefix]

/-- Definitional unfolding of `SkewPBWExtension.monomialSuffix`. -/
theorem monomialSuffix_def (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) :
    E.monomialSuffix α k =
      (((List.finRange n).drop k).map fun i : Fin n ↦ E.var i ^ α i).prod := by
  rw [monomialSuffix]

/-- The empty prefix `E.monomialPrefix α 0` is `1`. -/
@[simp]
theorem monomialPrefix_zero (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.monomialPrefix α 0 = 1 := by
  simp [monomialPrefix]

/-- Extending `E.monomialPrefix α k.val` by one factor `E.var k ^ α k`. -/
theorem monomialPrefix_succ (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : Fin n) :
    E.monomialPrefix α (k.val + 1) = E.monomialPrefix α k.val * E.var k ^ α k := by
  rw [monomialPrefix, monomialPrefix, List.take_succ_eq_append_getElem (by simp), List.map_append,
    List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.getElem_finRange]
  rfl

/-- The full suffix `E.monomialSuffix α 0` equals `E.monomial α`. -/
@[simp]
theorem monomialSuffix_zero (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.monomialSuffix α 0 = E.monomial α := by
  rw [monomialSuffix, List.drop_zero, monomial_eq_finRange_prod]

/-- Any suffix `E.monomialSuffix α k` with `n ≤ k` is `1`. -/
theorem monomialSuffix_of_le (E : SkewPBWExtension R A n) (α : Fin n → ℕ) {k : ℕ} (hk : n ≤ k) :
    E.monomialSuffix α k = 1 := by
  have hk' : (List.finRange n).length ≤ k := by simpa using hk
  rw [monomialSuffix, List.drop_of_length_le hk', List.map_nil, List.prod_nil]

/-- Splitting a standard monomial into its length-`k` prefix product and remaining suffix product.
-/
theorem monomialPrefix_mul_monomialSuffix (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) :
    E.monomialPrefix α k * E.monomialSuffix α k = E.monomial α := by
  rw [monomialPrefix, monomialSuffix, ← List.prod_append, ← List.map_append,
    List.take_append_drop, monomial_eq_finRange_prod]

/-- Peeling off the `k`-th variable power from `E.monomialSuffix α k.val`. -/
theorem monomialSuffix_eq_pow_mul (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : Fin n) :
    E.monomialSuffix α k.val = E.var k ^ α k * E.monomialSuffix α (k.val + 1) := by
  rw [monomialSuffix, monomialSuffix]
  have hk : k.val < (List.finRange n).length := by simp
  conv_lhs => rw [List.drop_eq_getElem_cons hk]
  simp

/-- Factoring a standard monomial around index `k : Fin n` as prefix times `var k ^ α k` times
suffix. -/
theorem monomial_eq_prefix_mul_pow_mul_suffix (E : SkewPBWExtension R A n)
    (α : Fin n → ℕ) (k : Fin n) :
    E.monomial α = E.monomialPrefix α k.val * E.var k ^ α k * E.monomialSuffix α (k.val + 1) := by
  rw [← E.monomialPrefix_mul_monomialSuffix α k.val, E.monomialSuffix_eq_pow_mul α k, mul_assoc]

private theorem prod_map_eq_one_of_forall {ι : Type*} (l : List ι) (f : ι → A)
    (hf : ∀ i ∈ l, f i = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [hf x (by simp), one_mul, ih (fun i hi ↦ hf i (by simp [hi]))]

/-- The standard monomial of the zero multi-index is `1`. -/
@[simp, grind =]
theorem monomial_zero (E : SkewPBWExtension R A n) : E.monomial 0 = 1 := by
  rw [monomial_eq_finRange_prod]
  exact prod_map_eq_one_of_forall _ _ (fun i _ ↦ by simp)

/-- The standard monomial of a single-index multi-index `Pi.single i k` is `E.var i ^ k`. -/
@[simp, grind =]
theorem monomial_single (E : SkewPBWExtension R A n) (i : Fin n) (k : ℕ) :
    E.monomial (Pi.single i k) = E.var i ^ k := by
  rw [E.monomial_eq_prefix_mul_pow_mul_suffix (Pi.single i k) i]
  have hpre : E.monomialPrefix (Pi.single i k) i.val = 1 := by
    refine prod_map_eq_one_of_forall _ _ fun j hj ↦ ?_
    rw [List.mem_take_iff_getElem] at hj
    rcases hj with ⟨m, hm, rfl⟩
    simp at hm
    have hne : (⟨m, by omega⟩ : Fin n) ≠ i := fun h ↦ by
      have := congr_arg Fin.val h
      simp at this
      omega
    simp [hne]
  have hsuf : E.monomialSuffix (Pi.single i k) (i.val + 1) = 1 := by
    refine prod_map_eq_one_of_forall _ _ fun j hj ↦ ?_
    rw [List.mem_drop_iff_getElem] at hj
    rcases hj with ⟨m, hm, rfl⟩
    simp at hm
    have hne : (⟨i.val + 1 + m, by omega⟩ : Fin n) ≠ i := fun h ↦ by
      have := congr_arg Fin.val h
      simp at this
      omega
    simp [hne]
  rw [hpre, hsuf, one_mul, mul_one, Pi.single_eq_same]

/-- The standard monomial of `Pi.single i 1` is `E.var i`. -/
theorem monomial_single_one (E : SkewPBWExtension R A n) (i : Fin n) :
    E.monomial (Pi.single i 1) = E.var i := by
  rw [monomial_single, pow_one]

/-- For `i < j`, the standard monomial of `Pi.single i 1 + Pi.single j 1` is `E.var i * E.var j`.
-/
theorem monomial_pair_of_lt (E : SkewPBWExtension R A n) {i j : Fin n} (hij : i < j) :
    E.monomial (Pi.single i 1 + Pi.single j 1) = E.var i * E.var j := by
  let α : Fin n → ℕ := Pi.single i 1 + Pi.single j 1
  rw [E.monomial_eq_prefix_mul_pow_mul_suffix α i]
  have hpre : E.monomialPrefix α i.val = 1 := by
    refine prod_map_eq_one_of_forall _ _ fun m hm ↦ ?_
    rw [List.mem_take_iff_getElem] at hm
    rcases hm with ⟨t, ht, rfl⟩
    simp at ht
    have hmi : (⟨t, by omega⟩ : Fin n) ≠ i := fun h ↦ by
      have := congr_arg Fin.val h; simp at this; omega
    have hmj : (⟨t, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congr_arg Fin.val h; simp at this; omega
    simp [α, hmi, hmj]
  have hsuf : E.monomialSuffix α (i.val + 1) = E.var j := by
    let f : Fin n → A := fun m ↦ E.var m ^ α m
    change (((List.finRange n).drop (i.val + 1)).map f).prod = E.var j
    have hsplit : (List.finRange n).drop (i.val + 1) =
        ((List.finRange n).drop (i.val + 1)).take (j.val - (i.val + 1)) ++
          (List.finRange n).drop j.val := by
      conv_lhs =>
        rw [← List.take_append_drop (j.val - (i.val + 1)) ((List.finRange n).drop (i.val + 1))]
      rw [List.drop_drop]
      have hadd : i.val + 1 + (j.val - (i.val + 1)) = j.val := by omega
      rw [hadd]
    have hjlt : j.val < (List.finRange n).length := by simp
    rw [hsplit, List.drop_eq_getElem_cons hjlt, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons]
    have hmid : ((((List.finRange n).drop (i.val + 1)).take (j.val - (i.val + 1))).map f).prod =
        1 := by
      refine prod_map_eq_one_of_forall _ _ fun m hm ↦ ?_
      rw [List.mem_take_iff_getElem] at hm
      rcases hm with ⟨t, ht, rfl⟩
      simp at ht
      simp only [List.getElem_drop, List.getElem_finRange]
      have hmi : (⟨i.val + 1 + t, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      have hmj : (⟨i.val + 1 + t, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      simp [f, α, hmi, hmj]
    have htail : (((List.finRange n).drop (j.val + 1)).map f).prod = 1 := by
      refine prod_map_eq_one_of_forall _ _ fun m hm ↦ ?_
      rw [List.mem_drop_iff_getElem] at hm
      rcases hm with ⟨t, ht, rfl⟩
      simp at ht
      have hmi : (⟨j.val + 1 + t, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      have hmj : (⟨j.val + 1 + t, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      simp [f, α, hmi, hmj]
    have hfj : f (List.finRange n)[j.val] = E.var j := by
      have hij' : j ≠ i := ne_of_gt hij
      simp [f, α, hij']
    rw [hmid, htail, hfj, one_mul, mul_one]
  have hai : α i = 1 := by
    have hij' : i ≠ j := ne_of_lt hij
    simp [α, hij']
  rw [hpre, hsuf, hai, pow_one, one_mul]

/-- The finitely supported left-coefficient function of `f : A` in the standard monomial basis.
-/
noncomputable def coeff (E : SkewPBWExtension R A n) (f : A) : (Fin n → ℕ) →₀ R :=
  Classical.choose (E.existsUnique_finsupp_sum f)

/-- Every element of `A` equals the finite left-linear combination of standard monomials
indexed by `E.coeff f`. -/
theorem sum_monomial_eq (E : SkewPBWExtension R A n) (f : A) :
    (E.coeff f).sum (fun α r ↦ E.toRingHom r * E.monomial α) = f :=
  (Classical.choose_spec (E.existsUnique_finsupp_sum f)).1.symm

/-- Uniqueness of left coefficients: if `f` is a finite left-linear combination of standard
monomials with coefficients `c`, then `E.coeff f = c`. -/
theorem coeff_eq_of_sum_eq (E : SkewPBWExtension R A n) {f : A} {c : (Fin n → ℕ) →₀ R}
    (hc : f = c.sum (fun α r ↦ E.toRingHom r * E.monomial α)) : E.coeff f = c :=
  ((Classical.choose_spec (E.existsUnique_finsupp_sum f)).2 c hc).symm

/-- Two elements of `A` are equal if and only if all their left coefficients agree. -/
theorem ext_coeff (E : SkewPBWExtension R A n) {f g : A}
    (h : ∀ α : Fin n → ℕ, E.coeff f α = E.coeff g α) : f = g := by
  rw [← E.sum_monomial_eq f, ← E.sum_monomial_eq g, Finsupp.ext h]

/-- Left coefficients of `0` vanish. -/
@[simp, grind =]
theorem coeff_zero (E : SkewPBWExtension R A n) : E.coeff 0 = 0 :=
  E.coeff_eq_of_sum_eq (by simp)

/-- Left coefficients are additive. -/
@[simp, grind =]
theorem coeff_add (E : SkewPBWExtension R A n) (f g : A) :
    E.coeff (f + g) = E.coeff f + E.coeff g := by
  refine E.coeff_eq_of_sum_eq ?_
  rw [Finsupp.sum_add_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul]),
    E.sum_monomial_eq, E.sum_monomial_eq]

/-- Left coefficients commute with negation. -/
@[simp, grind =]
theorem coeff_neg (E : SkewPBWExtension R A n) (f : A) : E.coeff (-f) = -E.coeff f := by
  refine E.coeff_eq_of_sum_eq ?_
  rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
  simp_rw [map_neg, neg_mul]
  rw [Finsupp.sum_neg, E.sum_monomial_eq]

/-- Left coefficients commute with subtraction. -/
@[simp, grind =]
theorem coeff_sub (E : SkewPBWExtension R A n) (f g : A) :
    E.coeff (f - g) = E.coeff f - E.coeff g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]

/-- Left coefficients of a finite sum of elements of `A`. -/
@[simp, grind =]
theorem coeff_finset_sum {ι : Type*} (E : SkewPBWExtension R A n) (s : Finset ι) (f : ι → A) :
    E.coeff (∑ i ∈ s, f i) = ∑ i ∈ s, E.coeff (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- Left multiplication by a scalar `E.toRingHom r` acts scalar-wise on left coefficients. -/
@[simp, grind =]
theorem coeff_mul_toRingHom_left (E : SkewPBWExtension R A n) (r : R) (f : A) :
    E.coeff (E.toRingHom r * f) = r • E.coeff f := by
  refine E.coeff_eq_of_sum_eq ?_
  change E.toRingHom r * f =
    ((E.coeff f).mapRange (r * ·) (mul_zero r)).sum (fun α s ↦ E.toRingHom s * E.monomial α)
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  simp_rw [map_mul, mul_assoc]
  rw [← Finsupp.mul_sum, E.sum_monomial_eq]

/-- The left coefficients of `E.toRingHom r * E.monomial α` are concentrated at `α` with value `r`.
-/
@[simp 1100, grind =]
theorem coeff_toRingHom_mul_monomial (E : SkewPBWExtension R A n) (r : R) (α : Fin n → ℕ) :
    E.coeff (E.toRingHom r * E.monomial α) = Finsupp.single α r := by
  refine E.coeff_eq_of_sum_eq ?_
  rw [Finsupp.sum_single_index (by simp)]

/-- The left coefficients of a standard monomial `E.monomial α` are concentrated at `α` with
value `1`. -/
@[simp, grind =]
theorem coeff_monomial (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.coeff (E.monomial α) = Finsupp.single α 1 := by
  simpa using E.coeff_toRingHom_mul_monomial 1 α

/-- The left coefficients of `E.toRingHom r` are concentrated at `0` with value `r`. -/
@[simp, grind =]
theorem coeff_toRingHom (E : SkewPBWExtension R A n) (r : R) :
    E.coeff (E.toRingHom r) = Finsupp.single 0 r := by
  simpa using E.coeff_toRingHom_mul_monomial r 0

/-- The left coefficients of `1 : A` are concentrated at `0` with value `1`. -/
@[simp, grind =]
theorem coeff_one (E : SkewPBWExtension R A n) :
    E.coeff 1 = Finsupp.single 0 1 := by
  simpa using E.coeff_toRingHom 1

/-- The left coefficients of `E.var i` are concentrated at `Pi.single i 1` with value `1`. -/
@[simp, grind =]
theorem coeff_var (E : SkewPBWExtension R A n) (i : Fin n) :
    E.coeff (E.var i) = Finsupp.single (Pi.single i 1) 1 := by
  simpa [monomial_single_one] using E.coeff_monomial (Pi.single i 1)

/-- An element `f : A` is zero if and only if its left-coefficient function `E.coeff f` is zero.
-/
theorem coeff_eq_zero_iff (E : SkewPBWExtension R A n) (f : A) : E.coeff f = 0 ↔ f = 0 :=
  ⟨fun h ↦ E.ext_coeff (fun α ↦ by simp [h]), fun h ↦ by simp [h]⟩

/-- The canonical left `R`-module structure on `A` induced by `E.toRingHom`. -/
@[expose, instance_reducible]
def leftModule (E : SkewPBWExtension R A n) : Module R A :=
  Module.compHom A E.toRingHom

/-- The free left `R`-module basis of `A` consisting of all standard ordered monomials. -/
noncomputable def monomialBasis (E : SkewPBWExtension R A n) :
    @Module.Basis (Fin n → ℕ) R A _ _ E.leftModule :=
  let _ := E.leftModule
  Module.Basis.ofRepr
    { toFun := E.coeff
      invFun := fun c ↦ c.sum (fun α r ↦ E.toRingHom r * E.monomial α)
      left_inv := E.sum_monomial_eq
      right_inv := fun _ ↦ E.coeff_eq_of_sum_eq rfl
      map_add' := E.coeff_add
      map_smul' := E.coeff_mul_toRingHom_left }

/-- Evaluating `E.monomialBasis` at multi-index `α` yields `E.monomial α`. -/
@[simp]
theorem monomialBasis_apply (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    (let _ := E.leftModule; E.monomialBasis α) = E.monomial α := by
  let _ := E.leftModule
  rw [Module.Basis.apply_eq_iff]
  change E.coeff (E.monomial α) = Finsupp.single α 1
  exact E.coeff_monomial α

end MonomialsAndCoeffs

section SigmaAndDelta

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

private theorem single_var_ne_zero (i : Fin n) : (Pi.single i 1 : Fin n → ℕ) ≠ 0 := by
  intro h
  have := congr_fun h i
  simp at this

private theorem exists_var_mul_toRingHom_eq (E : SkewPBWExtension R A n) (i : Fin n) (r : R) :
    ∃ c b : R, E.var i * E.toRingHom r = E.toRingHom c * E.var i + E.toRingHom b := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, 0, by simp⟩
  · rcases E.comm_var_scalar i r hr with ⟨c, _, b, hcb⟩
    exact ⟨c, b, eq_add_of_sub_eq' hcb⟩

private theorem sigma_delta_coeff_eq (E : SkewPBWExtension R A n) (i : Fin n) {r c b : R}
    (h : E.var i * E.toRingHom r = E.toRingHom c * E.var i + E.toRingHom b) :
    c = E.coeff (E.var i * E.toRingHom r) (Pi.single i 1) ∧
      b = E.coeff (E.var i * E.toRingHom r) 0 := by
  have h1 := congr_arg (fun x ↦ E.coeff x (Pi.single i 1)) h
  have h0 := congr_arg (fun x ↦ E.coeff x 0) h
  have hne : (Pi.single i 1 : Fin n → ℕ) ≠ 0 := single_var_ne_zero i
  simp only [coeff_add, coeff_mul_toRingHom_left, coeff_var, coeff_toRingHom,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply] at h1 h0
  have h1' : (E.coeff (E.var i * E.toRingHom r)) (Pi.single i 1) = c := by
    simpa [hne.symm] using h1
  have h0' : (E.coeff (E.var i * E.toRingHom r)) 0 = b := by
    simpa [hne] using h0
  exact ⟨h1'.symm, h0'.symm⟩

/-- The canonical injective ring endomorphism `σᵢ : R →+* R` associated with indeterminate `i`.
-/
noncomputable def sigma (E : SkewPBWExtension R A n) (i : Fin n) : R →+* R where
  toFun r := E.coeff (E.var i * E.toRingHom r) (Pi.single i 1)
  map_one' := by
    have h : E.var i * E.toRingHom 1 = E.toRingHom 1 * E.var i + E.toRingHom 0 := by simp
    exact (sigma_delta_coeff_eq E i h).1.symm
  map_mul' r s := by
    rcases exists_var_mul_toRingHom_eq E i r with ⟨cr, br, hr⟩
    rcases exists_var_mul_toRingHom_eq E i s with ⟨cs, bs, hs⟩
    have hcr : cr = E.coeff (E.var i * E.toRingHom r) (Pi.single i 1) :=
      (sigma_delta_coeff_eq E i hr).1
    have hcs : cs = E.coeff (E.var i * E.toRingHom s) (Pi.single i 1) :=
      (sigma_delta_coeff_eq E i hs).1
    have hrs : E.var i * E.toRingHom (r * s) =
        E.toRingHom (cr * cs) * E.var i + E.toRingHom (cr * bs + br * s) := by
      calc
        E.var i * E.toRingHom (r * s) = (E.var i * E.toRingHom r) * E.toRingHom s := by
          rw [map_mul, mul_assoc]
        _ = (E.toRingHom cr * E.var i + E.toRingHom br) * E.toRingHom s := by rw [hr]
        _ = E.toRingHom cr * (E.var i * E.toRingHom s) + E.toRingHom (br * s) := by
          rw [add_mul, mul_assoc, map_mul]
        _ = E.toRingHom cr * (E.toRingHom cs * E.var i + E.toRingHom bs) +
            E.toRingHom (br * s) := by rw [hs]
        _ = E.toRingHom (cr * cs) * E.var i + E.toRingHom (cr * bs + br * s) := by
          simp [mul_add, mul_assoc, add_assoc]
    rw [← hcr, ← hcs]
    exact (sigma_delta_coeff_eq E i hrs).1.symm
  map_zero' := by simp
  map_add' r s := by simp [map_add, mul_add]

/-- The canonical `σᵢ`-derivation `δᵢ : R →+ R` associated with indeterminate `i`. -/
noncomputable def delta (E : SkewPBWExtension R A n) (i : Fin n) : R →+ R where
  toFun r := E.coeff (E.var i * E.toRingHom r) 0
  map_zero' := by simp
  map_add' r s := by simp [map_add, mul_add]

/-- The fundamental skew commutation identity `var i * toRingHom r = toRingHom (σᵢ r) * var i +
toRingHom (δᵢ r)`. -/
theorem var_mul_toRingHom (E : SkewPBWExtension R A n) (i : Fin n) (r : R) :
    E.var i * E.toRingHom r =
      E.toRingHom (E.sigma i r) * E.var i + E.toRingHom (E.delta i r) := by
  rcases exists_var_mul_toRingHom_eq E i r with ⟨c, b, h⟩
  obtain ⟨hc, hb⟩ := sigma_delta_coeff_eq E i h
  change c = E.sigma i r at hc
  change b = E.delta i r at hb
  rw [← hc, ← hb, h]

/-- Each structure endomorphism `E.sigma i : R →+* R` is injective. -/
theorem sigma_injective (E : SkewPBWExtension R A n) (i : Fin n) :
    Function.Injective (E.sigma i) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  rcases E.comm_var_scalar i r hr0 with ⟨c, hc0, b, hcb⟩
  have h : E.var i * E.toRingHom r = E.toRingHom c * E.var i + E.toRingHom b :=
    eq_add_of_sub_eq' hcb
  have hc : c = E.sigma i r := (sigma_delta_coeff_eq E i h).1
  exact hc0 (hc.trans hr)

/-- Skew Leibniz rule `δᵢ (r * s) = σᵢ r * δᵢ s + δᵢ r * s`. -/
theorem delta_mul (E : SkewPBWExtension R A n) (i : Fin n) (r s : R) :
    E.delta i (r * s) = E.sigma i r * E.delta i s + E.delta i r * s := by
  have hrs : E.var i * E.toRingHom (r * s) =
      E.toRingHom (E.sigma i r * E.sigma i s) * E.var i +
        E.toRingHom (E.sigma i r * E.delta i s + E.delta i r * s) := by
    calc
      E.var i * E.toRingHom (r * s) = (E.var i * E.toRingHom r) * E.toRingHom s := by
        rw [map_mul, mul_assoc]
      _ = (E.toRingHom (E.sigma i r) * E.var i + E.toRingHom (E.delta i r)) *
          E.toRingHom s := by rw [E.var_mul_toRingHom i r]
      _ = E.toRingHom (E.sigma i r) * (E.var i * E.toRingHom s) +
          E.toRingHom (E.delta i r * s) := by rw [add_mul, mul_assoc, map_mul]
      _ = E.toRingHom (E.sigma i r) *
          (E.toRingHom (E.sigma i s) * E.var i + E.toRingHom (E.delta i s)) +
          E.toRingHom (E.delta i r * s) := by rw [E.var_mul_toRingHom i s]
      _ = E.toRingHom (E.sigma i r * E.sigma i s) * E.var i +
          E.toRingHom (E.sigma i r * E.delta i s + E.delta i r * s) := by
        simp [mul_add, mul_assoc, add_assoc]
  exact (sigma_delta_coeff_eq E i hrs).2.symm

/-- Each skew derivation `E.delta i` vanishes at `1`. -/
@[simp]
theorem delta_one (E : SkewPBWExtension R A n) (i : Fin n) : E.delta i 1 = 0 := by
  have h : E.var i * E.toRingHom 1 = E.toRingHom 1 * E.var i + E.toRingHom 0 := by simp
  exact (sigma_delta_coeff_eq E i h).2.symm

/-- Uniqueness of the pair `(σᵢ, δᵢ)` satisfying `var i * toRingHom r = toRingHom (σ' r) * var i +
toRingHom (δ' r)` for all `r : R`. -/
theorem sigma_delta_unique (E : SkewPBWExtension R A n) (i : Fin n)
    (σ' : R →+* R) (δ' : R → R)
    (h : ∀ r : R, E.var i * E.toRingHom r = E.toRingHom (σ' r) * E.var i + E.toRingHom (δ' r)) :
    σ' = E.sigma i ∧ ∀ r : R, δ' r = E.delta i r := by
  refine ⟨RingHom.ext fun r ↦ ?_, fun r ↦ ?_⟩
  · exact (sigma_delta_coeff_eq E i (h r)).1
  · exact (sigma_delta_coeff_eq E i (h r)).2

end SigmaAndDelta

section CommCoeffAndClasses

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

private theorem pair_ne_zero (i j : Fin n) :
    (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) ≠ 0 := by
  intro h
  have := congr_fun h i
  simp at this

private theorem pair_ne_single (i j k : Fin n) :
    (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := by
  intro h
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne k j with rfl | hkj
    · have h0 := congr_fun h k
      simp at h0
    · have hj := congr_fun h j
      simp [hkj] at hj
  · have hi := congr_fun h i
    simp [Ne.symm hki] at hi

private theorem coeff_sum_single_var (E : SkewPBWExtension R A n) (r : Fin n → R)
    (α : Fin n → ℕ) (hα : ∀ k : Fin n, α ≠ Pi.single k 1) :
    E.coeff (∑ k : Fin n, E.toRingHom (r k) * E.var k) α = 0 := by
  rw [coeff_finset_sum]
  have h0 : (∑ k : Fin n, E.coeff (E.toRingHom (r k) * E.var k)) α =
      ∑ k : Fin n, E.coeff (E.toRingHom (r k) * E.var k) α := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp
    | insert k s hk _ => simp [hk]
  rw [h0]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [(hα k).symm]

/-- The commutation coefficient `d_{i,j} : R`, defined as the left coefficient of the standard
monomial `Pi.single i 1 + Pi.single j 1` in `E.var j * E.var i`. -/
noncomputable def commCoeff (E : SkewPBWExtension R A n) (i j : Fin n) : R :=
  E.coeff (E.var j * E.var i) (Pi.single i 1 + Pi.single j 1)

/-- Definitional unfolding of `SkewPBWExtension.commCoeff`. -/
theorem commCoeff_def (E : SkewPBWExtension R A n) (i j : Fin n) :
    E.commCoeff i j = E.coeff (E.var j * E.var i) (Pi.single i 1 + Pi.single j 1) := by
  rw [commCoeff]

/-- Diagonal commutation coefficients equal `1`. -/
@[simp]
theorem commCoeff_self (E : SkewPBWExtension R A n) (i : Fin n) : E.commCoeff i i = 1 := by
  have h2 : (Pi.single i 1 + Pi.single i 1 : Fin n → ℕ) = Pi.single i 2 := by
    ext k
    by_cases hk : k = i <;> simp [hk]
  rw [commCoeff, h2, ← sq, ← E.monomial_single i 2, coeff_monomial, Finsupp.single_eq_same]

/-- When `j < i`, `E.var j * E.var i` is already a standard monomial, so `E.commCoeff i j = 1`. -/
theorem commCoeff_of_lt (E : SkewPBWExtension R A n) (i j : Fin n) (hij : j < i) :
    E.commCoeff i j = 1 := by
  have hcomm : (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) = Pi.single j 1 + Pi.single i 1 :=
    add_comm _ _
  rw [commCoeff, hcomm, ← E.monomial_pair_of_lt hij, coeff_monomial, Finsupp.single_eq_same]

private theorem commCoeff_eq_of_lt (E : SkewPBWExtension R A n) {i j : Fin n} (hij : i < j)
    {d r₀ : R} {r : Fin n → R}
    (h : E.var j * E.var i - E.toRingHom d * (E.var i * E.var j) =
      E.toRingHom r₀ + ∑ k : Fin n, E.toRingHom (r k) * E.var k) :
    E.commCoeff i j = d := by
  have h' : E.var j * E.var i =
      E.toRingHom d * E.monomial (Pi.single i 1 + Pi.single j 1) +
        (E.toRingHom r₀ + ∑ k : Fin n, E.toRingHom (r k) * E.var k) := by
    rw [E.monomial_pair_of_lt hij]
    exact eq_add_of_sub_eq' h
  have hc := congr_arg (fun x ↦ E.coeff x (Pi.single i 1 + Pi.single j 1)) h'
  have hne0 := pair_ne_zero i j
  have hne1 := pair_ne_single i j
  simp only [coeff_add, coeff_toRingHom_mul_monomial, coeff_toRingHom,
    Finsupp.coe_add, Pi.add_apply] at hc
  rw [E.coeff_sum_single_var r _ hne1, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne0, add_zero, add_zero] at hc
  exact hc

/-- When `i < j`, `E.commCoeff i j` is the scalar coefficient `d` in the variable–variable
commutation relation `var j * var i - toRingHom d * (var i * var j) ∈ R + ∑ k, R * var k`. -/
theorem exists_comm_var_var_of_lt (E : SkewPBWExtension R A n) (i j : Fin n) (hij : i < j) :
    ∃ (r₀ : R) (r : Fin n → R),
      E.var j * E.var i - E.toRingHom (E.commCoeff i j) * (E.var i * E.var j) =
        E.toRingHom r₀ + ∑ k : Fin n, E.toRingHom (r k) * E.var k := by
  rcases E.comm_var_var i j with ⟨d, _, r₀, r, h⟩
  rw [E.commCoeff_eq_of_lt hij h]
  exact ⟨r₀, r, h⟩

/-- Every commutation coefficient `E.commCoeff i j` is nonzero. -/
theorem commCoeff_ne_zero (E : SkewPBWExtension R A n) (i j : Fin n) : E.commCoeff i j ≠ 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases E.comm_var_var i j with ⟨d, hd, r₀, r, h⟩
    rw [E.commCoeff_eq_of_lt hij h]
    exact hd
  · rcases E.comm_var_var i i with ⟨d, hd, _⟩
    have hnt : Nontrivial R := ⟨⟨d, 0, hd⟩⟩
    rw [E.commCoeff_self i]
    exact one_ne_zero
  · rcases E.comm_var_var i j with ⟨d, hd, _⟩
    have hnt : Nontrivial R := ⟨⟨d, 0, hd⟩⟩
    rw [E.commCoeff_of_lt i j hji]
    exact one_ne_zero

/-- For `i < j`, `E.commCoeff i j` is left-invertible: there exists `d' : R` (witnessing
`comm_var_var j i`) such that `d' * E.commCoeff i j = 1`. -/
theorem exists_left_inv_commCoeff (E : SkewPBWExtension R A n) (i j : Fin n) (hij : i < j) :
    ∃ d' : R, d' * E.commCoeff i j = 1 := by
  rcases E.exists_comm_var_var_of_lt i j hij with ⟨r₀, r, h1⟩
  rcases E.comm_var_var j i with ⟨d', _, s₀, s, h2⟩
  have hvji : E.var j * E.var i =
      E.toRingHom (E.commCoeff i j) * (E.var i * E.var j) +
        (E.toRingHom r₀ + ∑ k : Fin n, E.toRingHom (r k) * E.var k) :=
    eq_add_of_sub_eq' h1
  have hvij : E.var i * E.var j =
      E.toRingHom d' * (E.var j * E.var i) +
        (E.toRingHom s₀ + ∑ k : Fin n, E.toRingHom (s k) * E.var k) :=
    eq_add_of_sub_eq' h2
  have hcomb : E.monomial (Pi.single i 1 + Pi.single j 1) =
      E.toRingHom (d' * E.commCoeff i j) * E.monomial (Pi.single i 1 + Pi.single j 1) +
        (E.toRingHom (d' * r₀ + s₀) +
          ∑ k : Fin n, E.toRingHom (d' * r k + s k) * E.var k) := by
    rw [E.monomial_pair_of_lt hij]
    calc
      E.var i * E.var j = E.toRingHom d' * (E.var j * E.var i) +
          (E.toRingHom s₀ + ∑ k : Fin n, E.toRingHom (s k) * E.var k) := hvij
      _ = E.toRingHom d' * (E.toRingHom (E.commCoeff i j) * (E.var i * E.var j) +
          (E.toRingHom r₀ + ∑ k : Fin n, E.toRingHom (r k) * E.var k)) +
          (E.toRingHom s₀ + ∑ k : Fin n, E.toRingHom (s k) * E.var k) := by rw [hvji]
      _ = E.toRingHom (d' * E.commCoeff i j) * (E.var i * E.var j) +
          (E.toRingHom (d' * r₀ + s₀) +
            ∑ k : Fin n, E.toRingHom (d' * r k + s k) * E.var k) := by
        simp only [mul_add, ← mul_assoc, ← map_mul, Finset.mul_sum]
        simp only [map_add, add_mul, Finset.sum_add_distrib]
        abel
  have hc := congr_arg (fun x ↦ E.coeff x (Pi.single i 1 + Pi.single j 1)) hcomb
  have hne0 := pair_ne_zero i j
  have hne1 := pair_ne_single i j
  simp only [coeff_monomial, coeff_add, coeff_toRingHom_mul_monomial, coeff_toRingHom,
    Finsupp.coe_add, Pi.add_apply] at hc
  rw [E.coeff_sum_single_var _ _ hne1, Finsupp.single_eq_same, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne0, add_zero, add_zero] at hc
  exact ⟨d', hc.symm⟩

/-- An SPBW extension is quasi-commutative if `var i * toRingHom r = toRingHom c * var i` for
every nonzero scalar `r`, and `var j * var i = toRingHom d * (var i * var j)` for all `i, j`. -/
def IsQuasiCommutative (E : SkewPBWExtension R A n) : Prop :=
  (∀ (i : Fin n) (r : R), r ≠ 0 →
    ∃ c : R, c ≠ 0 ∧ E.var i * E.toRingHom r = E.toRingHom c * E.var i) ∧
  (∀ i j : Fin n, ∃ d : R, d ≠ 0 ∧ E.var j * E.var i = E.toRingHom d * (E.var i * E.var j))

/-- Definitional unfolding of `SkewPBWExtension.IsQuasiCommutative`. -/
theorem isQuasiCommutative_def (E : SkewPBWExtension R A n) :
    E.IsQuasiCommutative ↔
      (∀ (i : Fin n) (r : R), r ≠ 0 →
        ∃ c : R, c ≠ 0 ∧ E.var i * E.toRingHom r = E.toRingHom c * E.var i) ∧
      (∀ i j : Fin n,
        ∃ d : R, d ≠ 0 ∧ E.var j * E.var i = E.toRingHom d * (E.var i * E.var j)) :=
  Iff.rfl

/-- An SPBW extension is quasi-commutative if and only if every skew derivation `E.delta i` is
zero and every pair of indeterminates commutes up to a nonzero left scalar factor. -/
theorem isQuasiCommutative_iff_delta_eq_zero_and (E : SkewPBWExtension R A n) :
    E.IsQuasiCommutative ↔
      (∀ i : Fin n, E.delta i = 0) ∧
      (∀ i j : Fin n,
        ∃ d : R, d ≠ 0 ∧ E.var j * E.var i = E.toRingHom d * (E.var i * E.var j)) := by
  refine and_congr_left' ⟨fun h i ↦ ?_, fun h i r hr ↦ ?_⟩
  · ext r
    by_cases hr : r = 0
    · subst hr
      simp
    · rcases h i r hr with ⟨c, _, hc⟩
      have h' : E.var i * E.toRingHom r = E.toRingHom c * E.var i + E.toRingHom 0 := by simp [hc]
      exact (sigma_delta_coeff_eq E i h').2.symm
  · refine ⟨E.sigma i r, ?_, ?_⟩
    · intro h0
      exact hr (E.sigma_injective i (h0.trans (map_zero (E.sigma i)).symm))
    · rw [E.var_mul_toRingHom i r, h i]
      simp

/-- An SPBW extension is bijective if every `E.sigma i` is bijective and `E.commCoeff i j` is a
two-sided unit whenever `i < j`. -/
def IsBijective (E : SkewPBWExtension R A n) : Prop :=
  (∀ i : Fin n, Function.Bijective (E.sigma i)) ∧
    (∀ i j : Fin n, i < j → IsUnit (E.commCoeff i j))

/-- Definitional unfolding of `SkewPBWExtension.IsBijective`. -/
theorem isBijective_def (E : SkewPBWExtension R A n) :
    E.IsBijective ↔
      (∀ i : Fin n, Function.Bijective (E.sigma i)) ∧
        (∀ i j : Fin n, i < j → IsUnit (E.commCoeff i j)) :=
  Iff.rfl

/-- Characterization of `SkewPBWExtension.IsBijective`. -/
@[simp, grind =]
theorem isBijective_iff (E : SkewPBWExtension R A n) :
    E.IsBijective ↔
      (∀ i : Fin n, Function.Bijective (E.sigma i)) ∧
        (∀ i j : Fin n, i < j → IsUnit (E.commCoeff i j)) :=
  Iff.rfl

/-- In a bijective SPBW extension, `E.commCoeff i j` is a unit for all `i, j : Fin n`. -/
theorem IsBijective.isUnit_commCoeff {E : SkewPBWExtension R A n} (hE : E.IsBijective)
    (i j : Fin n) : IsUnit (E.commCoeff i j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hE.2 i j hij
  · rw [E.commCoeff_self]
    exact isUnit_one
  · rw [E.commCoeff_of_lt i j hji]
    exact isUnit_one

/-- In a bijective SPBW extension, each `E.sigma i` promotes to a ring automorphism `R ≃+* R`.
-/
noncomputable def IsBijective.sigmaEquiv {E : SkewPBWExtension R A n} (hE : E.IsBijective)
    (i : Fin n) : R ≃+* R :=
  RingEquiv.ofBijective (E.sigma i) (hE.1 i)

/-- Applying `hE.sigmaEquiv i` agrees with `E.sigma i`. -/
@[simp]
theorem IsBijective.sigmaEquiv_apply {E : SkewPBWExtension R A n} (hE : E.IsBijective)
    (i : Fin n) (r : R) : hE.sigmaEquiv i r = E.sigma i r := by
  rw [sigmaEquiv]
  rfl

/-- An SPBW extension is of derivation type if every `E.sigma i` is the identity on `R`. -/
def IsDerivationType (E : SkewPBWExtension R A n) : Prop :=
  ∀ i : Fin n, E.sigma i = RingHom.id R

/-- Definitional unfolding of `SkewPBWExtension.IsDerivationType`. -/
theorem isDerivationType_def (E : SkewPBWExtension R A n) :
    E.IsDerivationType ↔ ∀ i : Fin n, E.sigma i = RingHom.id R :=
  Iff.rfl

/-- Pointwise characterization of `SkewPBWExtension.IsDerivationType`. -/
theorem isDerivationType_iff (E : SkewPBWExtension R A n) :
    E.IsDerivationType ↔ ∀ (i : Fin n) (r : R), E.sigma i r = r :=
  ⟨fun h i r ↦ by rw [h i, RingHom.id_apply], fun h i ↦ RingHom.ext (h i)⟩

/-- An SPBW extension is of endomorphism type if every skew derivation `E.delta i` vanishes. -/
def IsEndomorphismType (E : SkewPBWExtension R A n) : Prop :=
  ∀ i : Fin n, E.delta i = 0

/-- Definitional unfolding of `SkewPBWExtension.IsEndomorphismType`. -/
theorem isEndomorphismType_def (E : SkewPBWExtension R A n) :
    E.IsEndomorphismType ↔ ∀ i : Fin n, E.delta i = 0 :=
  Iff.rfl

/-- Pointwise characterization of `SkewPBWExtension.IsEndomorphismType`. -/
theorem isEndomorphismType_iff (E : SkewPBWExtension R A n) :
    E.IsEndomorphismType ↔ ∀ (i : Fin n) (r : R), E.delta i r = 0 :=
  ⟨fun h i r ↦ by rw [h i, AddMonoidHom.zero_apply], fun h i ↦ AddMonoidHom.ext (h i)⟩

end CommCoeffAndClasses

end SkewPBWExtension
