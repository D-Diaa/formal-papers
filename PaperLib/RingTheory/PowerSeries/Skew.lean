module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.OreExtension.Basic

import PaperLib.Algebra.OreExtension.Basic

/-!
# Skew Formal Power Series Rings

Given an associative unital semiring `R` and a semiring endomorphism `σ : R →+* R`, this module
constructs the skew formal power series semiring (and ring, when `R` is a ring) `R⟦x; σ⟧`
(`UnivariateSkewPowerSeries σ`), whose elements are formal left-coefficient series `∑ n ≥ 0, aₙ xⁿ`
multiplied according to the twisted commutation law `x a = σ(a) x`:

`(p * q)ₙ = ∑_{i + j = n} pᵢ σⁱ(qⱼ)`.

Unlike polynomial Ore extensions, formal completion in positive powers of `x` yields an
unconditional two-sided invertibility reflection principle: over any associative unital ring `R`
and any ring endomorphism `σ : R →+* R` (without assuming `σ` is injective or surjective), an
element `f ∈ R⟦x; σ⟧` is a two-sided unit if and only if its constant coefficient `f₀ ∈ R` is a
two-sided unit. We also establish characteristic-free rigidity for idempotent skew power series
whose constant term is central and `σ`-fixed, and construct explicit witnesses over `ℤ × ℤ` with
the coordinate-swap automorphism demonstrating both noncommutativity over a commutative base ring
and the sharpness of `σ`-fixedness in idempotent rigidity.

## Main declarations

* `UnivariateSkewPowerSeries`, `UnivariateSkewPowerSeries.coeff`, `UnivariateSkewPowerSeries.ext`:
  carrier of `R⟦x; σ⟧` with
  `Semiring`, `Ring`, `Subsingleton`, and `Nontrivial` instances.
* `UnivariateSkewPowerSeries.C`, `UnivariateSkewPowerSeries.constantCoeff`,
  `UnivariateSkewPowerSeries.X`,
  `UnivariateSkewPowerSeries.monomial`, `UnivariateSkewPowerSeries.X_mul_C`,
  `UnivariateSkewPowerSeries.X_pow_mul_C`: scalar
  embedding, constant-term retraction, skew indeterminate, left monomials, and twisted commutation
  calculus.
* `UnivariateSkewPowerSeries.ringEquivPowerSeries`, `UnivariateSkewPowerSeries.ofOreExtension`,
  `UnivariateSkewPowerSeries.map`,
  `UnivariateSkewPowerSeries.mapRingEquiv`: canonical isomorphism `R⟦x; id⟧ ≃+* R⟦X⟧`, injective
  coefficient
  embedding `R[x; σ] ↪+* R⟦x; σ⟧`, and functoriality in intertwining homomorphisms and
  isomorphisms.
* `UnivariateSkewPowerSeries.invOfUnit`, `UnivariateSkewPowerSeries.isUnit_iff_coeff_zero`,
  `UnivariateSkewPowerSeries.isUnit_iff_constantCoeff`: unconditional two-sided unit criterion
  `IsUnit f ↔ IsUnit (f.coeff 0)` over any ring `R` and any endomorphism `σ : R →+* R`.
* `UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_central_fixed`,
  `UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_mem_center`,
  `UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_isIdempotentCentral`,
  `UnivariateSkewPowerSeries.isIdempotentCentral_of_map_idempotent`: characteristic-free central
  `σ`-fixed
  idempotent rigidity and induced abelianness of `R⟦x; σ⟧`.
* `UnivariateSkewPowerSeries.prodComm_X_mul_C_ne_C_mul_X`,
  `UnivariateSkewPowerSeries.isIdempotentElem_prodComm_C_add_C_mul_X`,
  `UnivariateSkewPowerSeries.notMem_range_C_prodComm_C_add_C_mul_X`,
  `UnivariateSkewPowerSeries.sharpness_fixed_isIdempotentElem_prodComm`: concrete nontrivial
  witnesses on
  `ℤ × ℤ` under `RingEquiv.prodComm`.
-/

public section

/-- The skew formal power series semiring `R⟦x; σ⟧` associated to a semiring endomorphism
`σ : R →+* R`, represented by its sequence of left coefficients `∑ n ≥ 0, aₙ xⁿ` with twisted
commutation rule `x a = σ(a) x`. -/
structure UnivariateSkewPowerSeries {R : Type*} [Semiring R] (σ : R →+* R) where
  /-- Construct a skew formal power series from its left-coefficient sequence `ℕ → R`. -/
  mk ::
  /-- The sequence of left coefficients `n ↦ aₙ` of a skew formal power series `∑ n ≥ 0, aₙ xⁿ`. -/
  coeff : ℕ → R

namespace UnivariateSkewPowerSeries

/-! ### 1. Carrier, Extensionality, and Semiring / Ring Instances -/

section Semiring

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Two skew formal power series are equal if all of their left coefficients agree. -/
@[ext]
theorem ext {p q : UnivariateSkewPowerSeries σ} (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q := by
  cases p
  cases q
  simpa [mk.injEq] using funext h

/-- The coefficient map `UnivariateSkewPowerSeries.coeff` is injective. -/
theorem coeff_injective : Function.Injective (coeff (σ := σ)) := by
  intro p q h
  exact ext (congrFun h)

@[simp, grind =]
theorem coeff_inj {p q : UnivariateSkewPowerSeries σ} : p.coeff = q.coeff ↔ p = q :=
  coeff_injective.eq_iff

theorem coeff_mk (f : ℕ → R) (n : ℕ) : (mk (σ := σ) f).coeff n = f n := by
  rfl

/-- Over a subsingleton semiring, `UnivariateSkewPowerSeries σ` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (UnivariateSkewPowerSeries σ) :=
  coeff_injective.subsingleton

/-- Zero skew formal power series. -/
instance instZero : Zero (UnivariateSkewPowerSeries σ) :=
  ⟨mk fun _ ↦ 0⟩

/-- Multiplicative identity `1` of `UnivariateSkewPowerSeries σ`. -/
instance instOne : One (UnivariateSkewPowerSeries σ) :=
  ⟨mk fun n ↦ if n = 0 then 1 else 0⟩

/-- Pointwise addition of skew formal power series. -/
instance instAdd : Add (UnivariateSkewPowerSeries σ) :=
  ⟨fun p q ↦ mk fun n ↦ p.coeff n + q.coeff n⟩

/-- Pointwise `ℕ`-scalar multiplication on skew formal power series. -/
instance instSMulNat : SMul ℕ (UnivariateSkewPowerSeries σ) :=
  ⟨fun k p ↦ mk fun n ↦ k • p.coeff n⟩

/-- Canonical `ℕ`-cast into `UnivariateSkewPowerSeries σ` concentrated in degree `0`. -/
instance instNatCast : NatCast (UnivariateSkewPowerSeries σ) :=
  ⟨fun k ↦ mk fun n ↦ if n = 0 then (k : R) else 0⟩

/-- Twisted Cauchy multiplication `(p * q)ₙ = ∑_{i + j = n} pᵢ σⁱ(qⱼ)` on `UnivariateSkewPowerSeries
σ`. -/
instance instMul : Mul (UnivariateSkewPowerSeries σ) :=
  ⟨fun p q ↦ mk fun n ↦
    ∑ ij ∈ Finset.antidiagonal n, p.coeff ij.1 * σ^[ij.1] (q.coeff ij.2)⟩

@[simp, grind =] theorem coeff_zero (n : ℕ) : (0 : UnivariateSkewPowerSeries σ).coeff n = 0 :=
  by rfl

@[simp, grind =]
theorem coeff_one (n : ℕ) : (1 : UnivariateSkewPowerSeries σ).coeff n = if n = 0 then 1 else 0 :=
  by rfl

@[grind =] theorem coeff_one_zero : (1 : UnivariateSkewPowerSeries σ).coeff 0 = 1 := by rfl

@[grind =] theorem coeff_one_succ (n : ℕ) : (1 : UnivariateSkewPowerSeries σ).coeff (n + 1) = 0 :=
  by rfl

@[simp, grind =]
theorem coeff_add (p q : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by rfl

@[grind =]
theorem coeff_nsmul (k : ℕ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (k • p).coeff n = k • p.coeff n := by rfl

@[simp, grind =]
theorem coeff_natCast (k n : ℕ) :
    ((k : UnivariateSkewPowerSeries σ)).coeff n = if n = 0 then (k : R) else 0 := by rfl

/-- Twisted Cauchy multiplication formula for the `n`-th coefficient of `p * q`. -/
@[grind =]
theorem coeff_mul (p q : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p * q).coeff n =
      ∑ ij ∈ Finset.antidiagonal n, p.coeff ij.1 * σ^[ij.1] (q.coeff ij.2) := by rfl

@[simp, grind =]
theorem coeff_mul_zero (p q : UnivariateSkewPowerSeries σ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by simp [coeff_mul]

private theorem iterate_map_add (f : R →+* R) (k : ℕ) (a b : R) :
    f^[k] (a + b) = f^[k] a + f^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem iterate_map_mul (f : R →+* R) (k : ℕ) (a b : R) :
    f^[k] (a * b) = f^[k] a * f^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]

private theorem iterate_map_sum {ι : Type*} (f : R →+* R) (k : ℕ) (s : Finset ι) (g : ι → R) :
    f^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[k] (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, iterate_map_add, ih, Finset.sum_insert ha]

/-- Additive commutative monoid structure on `UnivariateSkewPowerSeries σ`. -/
instance instAddCommMonoid : AddCommMonoid (UnivariateSkewPowerSeries σ) where
  add_assoc p q r := ext fun n ↦ add_assoc (p.coeff n) (q.coeff n) (r.coeff n)
  zero_add p := ext fun n ↦ zero_add (p.coeff n)
  add_zero p := ext fun n ↦ add_zero (p.coeff n)
  nsmul := (· • ·)
  nsmul_zero p := ext fun n ↦ zero_nsmul (p.coeff n)
  nsmul_succ k p := ext fun n ↦ succ_nsmul (p.coeff n) k
  add_comm p q := ext fun n ↦ add_comm (p.coeff n) (q.coeff n)

private theorem mul_assoc_aux (p q r : UnivariateSkewPowerSeries σ) : p * q * r = p * (q * r) := by
  ext n
  simp only [coeff_mul, Finset.sum_mul, iterate_map_sum, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hx
    rw [Finset.mem_sigma] at hx ⊢
    dsimp only at hx ⊢
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx ⊢
    omega
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hx
    rw [Finset.mem_sigma] at hx ⊢
    dsimp only at hx ⊢
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx ⊢
    omega
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hx
    rw [Finset.mem_sigma] at hx
    dsimp only at hx ⊢
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx
    rw [hx.2]
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hx
    rw [Finset.mem_sigma] at hx
    dsimp only at hx ⊢
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx
    rw [hx.2]
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hx
    rw [Finset.mem_sigma] at hx
    dsimp only at hx
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨_, hijk⟩
    dsimp only
    rw [← hijk, mul_assoc, iterate_map_mul, ← Function.iterate_add_apply]

/-- Associative unital semiring structure on `UnivariateSkewPowerSeries σ`. -/
instance instSemiring : Semiring (UnivariateSkewPowerSeries σ) where
  __ := instAddCommMonoid
  one := 1
  mul := (· * ·)
  npow := npowRec
  natCast := Nat.cast
  natCast_zero := by ext n; by_cases hn : n = 0 <;> simp [hn]
  natCast_succ k := by ext n; by_cases hn : n = 0 <;> simp [hn]
  zero_mul p := by ext n; simp [coeff_mul]
  mul_zero p := by ext n; simp [coeff_mul]
  left_distrib p q r := by ext n; simp [coeff_mul, mul_add, Finset.sum_add_distrib]
  right_distrib p q r := by ext n; simp [coeff_mul, add_mul, Finset.sum_add_distrib]
  mul_assoc p q r := by exact mul_assoc_aux p q r
  one_mul p := by
    ext n
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have h0 : ij.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
      simp [h0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add n)))
  mul_one p := by
    ext n
    rw [coeff_mul, Finset.sum_eq_single (n, 0)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have h0 : ij.2 ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
      simp [h0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (add_zero n)))

/-- Over a nontrivial semiring `R`, `UnivariateSkewPowerSeries σ` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (UnivariateSkewPowerSeries σ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congr_arg (fun p ↦ p.coeff 0) h)⟩⟩

/-- `UnivariateSkewPowerSeries σ` is a subsingleton if and only if `R` is a subsingleton. -/
protected theorem subsingleton_iff : Subsingleton (UnivariateSkewPowerSeries σ) ↔
    Subsingleton R := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hab : (mk (fun _ ↦ a) : UnivariateSkewPowerSeries σ) = mk (fun _ ↦ b) :=
    Subsingleton.elim _ _
  exact congr_arg (fun p ↦ p.coeff 0) hab

/-- `UnivariateSkewPowerSeries σ` is nontrivial if and only if `R` is nontrivial. -/
protected theorem nontrivial_iff : Nontrivial (UnivariateSkewPowerSeries σ) ↔ Nontrivial R := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    UnivariateSkewPowerSeries.subsingleton_iff]

/-- Extracting the `n`-th left coefficient as an additive monoid homomorphism. -/
def coeffAddMonoidHom (n : ℕ) : UnivariateSkewPowerSeries σ →+ R where
  toFun p := p.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem coeffAddMonoidHom_apply (n : ℕ) (p : UnivariateSkewPowerSeries σ) :
    coeffAddMonoidHom n p = p.coeff n := by
  rfl

@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → UnivariateSkewPowerSeries σ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (coeffAddMonoidHom (σ := σ) n) f s

end Semiring

section Ring

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- Pointwise negation of skew formal power series. -/
instance instNeg : Neg (UnivariateSkewPowerSeries σ) :=
  ⟨fun p ↦ mk fun n ↦ -p.coeff n⟩

/-- Pointwise subtraction of skew formal power series. -/
instance instSub : Sub (UnivariateSkewPowerSeries σ) :=
  ⟨fun p q ↦ mk fun n ↦ p.coeff n - q.coeff n⟩

/-- Pointwise `ℤ`-scalar multiplication on skew formal power series. -/
instance instSMulInt : SMul ℤ (UnivariateSkewPowerSeries σ) :=
  ⟨fun z p ↦ mk fun n ↦ z • p.coeff n⟩

/-- Canonical `ℤ`-cast into `UnivariateSkewPowerSeries σ` concentrated in degree `0`. -/
instance instIntCast : IntCast (UnivariateSkewPowerSeries σ) :=
  ⟨fun z ↦ mk fun n ↦ if n = 0 then (z : R) else 0⟩

@[simp, grind =]
theorem coeff_neg (p : UnivariateSkewPowerSeries σ) (n : ℕ) : (-p).coeff n = -p.coeff n := by rfl

@[simp, grind =]
theorem coeff_sub (p q : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p - q).coeff n = p.coeff n - q.coeff n := by rfl

@[grind =]
theorem coeff_zsmul (z : ℤ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (z • p).coeff n = z • p.coeff n := by rfl

@[simp, grind =]
theorem coeff_intCast (z : ℤ) (n : ℕ) :
    ((z : UnivariateSkewPowerSeries σ)).coeff n = if n = 0 then (z : R) else 0 := by rfl

/-- Additive commutative group structure on `UnivariateSkewPowerSeries σ` over a ring `R`. -/
instance instAddCommGroup : AddCommGroup (UnivariateSkewPowerSeries σ) where
  __ := instAddCommMonoid
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg p q := ext fun n ↦ sub_eq_add_neg (p.coeff n) (q.coeff n)
  zsmul := (· • ·)
  zsmul_zero' p := ext fun n ↦ zero_zsmul (p.coeff n)
  zsmul_succ' k p := ext fun n ↦ SubNegMonoid.zsmul_succ' k (p.coeff n)
  zsmul_neg' k p := ext fun n ↦ SubNegMonoid.zsmul_neg' k (p.coeff n)
  neg_add_cancel p := ext fun n ↦ neg_add_cancel (p.coeff n)

/-- Associative unital ring structure on `UnivariateSkewPowerSeries σ` over a ring `R`. -/
instance instRing : Ring (UnivariateSkewPowerSeries σ) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast := Int.cast
  intCast_ofNat k := by
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  intCast_negSucc k := by
    ext n
    by_cases hn : n = 0 <;> simp [hn, Int.cast_negSucc]

end Ring

/-! ### 2. Constants, Constant Term, Variable, Monomials, and Commutation Calculus -/

section Calculus

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Canonical constant-series ring homomorphism `C : R →+* UnivariateSkewPowerSeries σ`. -/
def C : R →+* UnivariateSkewPowerSeries σ where
  toFun r := mk fun n ↦ if n = 0 then r else 0
  map_one' := rfl
  map_mul' a b := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [coeff_mul]
    · simp only [hn, ↓reduceIte, coeff_mul]
      refine (Finset.sum_eq_zero fun ij hij ↦ ?_).symm
      rw [Finset.mem_antidiagonal] at hij
      by_cases h1 : ij.1 = 0
      · have h2 : ij.2 ≠ 0 := by omega
        simp [h1, h2]
      · simp [h1]
  map_zero' := by
    ext n
    simp
  map_add' a b := by
    ext n
    by_cases hn : n = 0 <;> simp [hn]

/-- Explicit `mk` formula for `UnivariateSkewPowerSeries.C`. -/
theorem C_def (r : R) : (C r : UnivariateSkewPowerSeries σ) = mk fun n ↦ if n = 0 then r else 0 :=
  by rfl

@[simp, grind =]
theorem coeff_C (r : R) (n : ℕ) :
    (C r : UnivariateSkewPowerSeries σ).coeff n = if n = 0 then r else 0 := by rfl

@[grind =] theorem coeff_C_zero (r : R) : (C r : UnivariateSkewPowerSeries σ).coeff 0 = r := by rfl

@[grind =]
theorem coeff_C_succ (r : R) (n : ℕ) : (C r : UnivariateSkewPowerSeries σ).coeff (n + 1) = 0 :=
  by rfl

theorem coeff_C_of_ne_zero {r : R} {n : ℕ} (hn : n ≠ 0) :
    (C r : UnivariateSkewPowerSeries σ).coeff n = 0 := by simp [hn]

/-- The constant-series embedding `UnivariateSkewPowerSeries.C` is injective. -/
theorem C_injective : Function.Injective (C (σ := σ)) := fun _ _ h ↦
  by simpa using congr_arg (fun p ↦ p.coeff 0) h

@[simp, grind =]
theorem C_inj {a b : R} : (C a : UnivariateSkewPowerSeries σ) = C b ↔ a = b := C_injective.eq_iff

@[simp, grind =]
theorem C_eq_zero_iff {a : R} : (C a : UnivariateSkewPowerSeries σ) = 0 ↔ a = 0 := by
  rw [← map_zero C, C_inj]

/-- Constant-coefficient ring homomorphism `constantCoeff : UnivariateSkewPowerSeries σ →+* R`
sending
`p ↦ p.coeff 0`. -/
def constantCoeff : UnivariateSkewPowerSeries σ →+* R where
  toFun p := p.coeff 0
  map_one' := rfl
  map_mul' p q := coeff_mul_zero p q
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit definition of `UnivariateSkewPowerSeries.constantCoeff`. -/
theorem constantCoeff_def (p : UnivariateSkewPowerSeries σ) : constantCoeff p = p.coeff 0 := by rfl

@[grind =]
theorem constantCoeff_apply (p : UnivariateSkewPowerSeries σ) : constantCoeff p = p.coeff 0 :=
  by rfl

@[simp, grind =]
theorem constantCoeff_C (r : R) : constantCoeff (C r : UnivariateSkewPowerSeries σ) = r := by rfl

@[grind =] theorem constantCoeff_one : constantCoeff (1 : UnivariateSkewPowerSeries σ) = 1 := by rfl

@[grind =] theorem constantCoeff_zero : constantCoeff (0 : UnivariateSkewPowerSeries σ) = 0 :=
  by rfl

/-- The skew indeterminate `X` of `UnivariateSkewPowerSeries σ`. -/
def X : UnivariateSkewPowerSeries σ := mk fun n ↦ if n = 1 then 1 else 0

/-- Explicit `mk` formula for `UnivariateSkewPowerSeries.X`. -/
theorem X_def : (X : UnivariateSkewPowerSeries σ) = mk fun n ↦ if n = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem coeff_X (n : ℕ) : (X : UnivariateSkewPowerSeries σ).coeff n = if n = 1 then 1 else 0 :=
  by rfl

@[grind =] theorem coeff_X_zero : (X : UnivariateSkewPowerSeries σ).coeff 0 = 0 := by rfl

@[grind =] theorem coeff_X_one : (X : UnivariateSkewPowerSeries σ).coeff 1 = 1 := by rfl

@[simp, grind =] theorem constantCoeff_X : constantCoeff (X : UnivariateSkewPowerSeries σ) = 0 :=
  by rfl

@[simp]
theorem X_ne_zero [Nontrivial R] : (X : UnivariateSkewPowerSeries σ) ≠ 0 := fun h ↦
  by simpa using congr_arg (fun p ↦ p.coeff 1) h

/-- Left-coefficient monomial `r xⁿ` in `UnivariateSkewPowerSeries σ`. -/
def monomial (n : ℕ) (r : R) : UnivariateSkewPowerSeries σ := mk fun m ↦ if m = n then r else 0

/-- Explicit `mk` formula for `UnivariateSkewPowerSeries.monomial`. -/
theorem monomial_def (n : ℕ) (r : R) :
    monomial (σ := σ) n r = mk fun m ↦ if m = n then r else 0 := by rfl

@[simp, grind =]
theorem coeff_monomial (n : ℕ) (r : R) (m : ℕ) :
    (monomial (σ := σ) n r).coeff m = if m = n then r else 0 := by rfl

@[simp, grind =]
theorem monomial_zero_eq_C (r : R) : monomial (σ := σ) 0 r = C r := by rfl

theorem X_eq_monomial : (X : UnivariateSkewPowerSeries σ) = monomial 1 1 := by rfl

@[simp, grind =]
theorem coeff_C_mul (r : R) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (C r * p).coeff n = r * p.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · simp
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have h0 : ij.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
    simp [h0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add n)))

@[simp, grind =]
theorem coeff_mul_C (p : UnivariateSkewPowerSeries σ) (r : R) (n : ℕ) :
    (p * C r).coeff n = p.coeff n * σ^[n] r := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have h0 : ij.2 ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
    simp [h0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr (add_zero n)))

@[grind =]
theorem coeff_X_mul_zero (p : UnivariateSkewPowerSeries σ) : (X * p).coeff 0 = 0 := by
  simp

@[simp, grind =]
theorem coeff_X_mul_succ (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (X * p).coeff (n + 1) = σ (p.coeff n) := by
  rw [coeff_mul, Finset.sum_eq_single (1, n)]
  · simp
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have h1 : ij.1 ≠ 1 := fun h ↦ hne (Prod.ext h (by omega))
    simp [h1]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr (Nat.add_comm 1 n)))

@[grind =]
theorem coeff_mul_X_zero (p : UnivariateSkewPowerSeries σ) : (p * X).coeff 0 = 0 := by
  simp

@[simp, grind =]
theorem coeff_mul_X_succ (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p * X).coeff (n + 1) = p.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (n, 1)]
  · simp
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have h1 : ij.2 ≠ 1 := fun h ↦ hne (Prod.ext (by omega) h)
    simp [h1]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

theorem X_pow_eq_monomial (k : ℕ) : (X : UnivariateSkewPowerSeries σ) ^ k = monomial k 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext n
    rcases n with _ | n
    · rw [pow_succ, coeff_mul_X_zero, coeff_monomial]
      simp
    · rw [pow_succ, coeff_mul_X_succ, ih, coeff_monomial, coeff_monomial]
      simp

@[simp, grind =]
theorem coeff_X_pow (k n : ℕ) :
    ((X : UnivariateSkewPowerSeries σ) ^ k).coeff n = if n = k then 1 else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial]

/-- Left-monomial factorization `monomial n r = C r * X ^ n`. -/
@[grind =]
theorem monomial_eq_C_mul_X_pow (n : ℕ) (r : R) :
    monomial (σ := σ) n r = C r * X ^ n := by
  ext m
  rw [coeff_monomial, coeff_C_mul, coeff_X_pow]
  by_cases h : m = n <;> simp [h]

@[simp, grind =]
theorem coeff_X_pow_mul (k : ℕ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (X ^ k * p).coeff n = if k ≤ n then σ^[k] (p.coeff (n - k)) else 0 := by
  rw [coeff_mul]
  by_cases hle : k ≤ n
  · simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (k, n - k)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hk : ij.1 ≠ k := fun h ↦ hne (Prod.ext h (by omega))
      simp [hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle)))
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    have hk : ij.1 ≠ k := by omega
    simp [hk]

@[simp, grind =]
theorem coeff_mul_X_pow (p : UnivariateSkewPowerSeries σ) (k n : ℕ) :
    (p * X ^ k).coeff n = if k ≤ n then p.coeff (n - k) else 0 := by
  rw [coeff_mul]
  by_cases hle : k ≤ n
  · simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (n - k, k)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hk : ij.2 ≠ k := fun h ↦ hne (Prod.ext (by omega) h)
      simp [hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hle)))
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    have hk : ij.2 ≠ k := by omega
    simp [hk]

/-- Fundamental skew commutation law `X * C a = C (σ a) * X` in `UnivariateSkewPowerSeries σ`. -/
theorem X_mul_C (a : R) : (X : UnivariateSkewPowerSeries σ) * C a = C (σ a) * X := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul_succ, coeff_mul_X_succ]
    by_cases hn : n = 0 <;> simp [hn]

/-- Iterated skew commutation law `X ^ n * C a = C (σ^[n] a) * X ^ n` in `UnivariateSkewPowerSeries
σ`. -/
theorem X_pow_mul_C (n : ℕ) (a : R) :
    (X : UnivariateSkewPowerSeries σ) ^ n * C a = C (σ^[n] a) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, X_mul_C, mul_assoc, ← pow_succ',
      Function.iterate_succ_apply']

/-- Twisted product rule for left monomials in `UnivariateSkewPowerSeries σ`. -/
@[grind =]
theorem monomial_mul_monomial (i j : ℕ) (a b : R) :
    monomial (σ := σ) i a * monomial j b = monomial (i + j) (a * σ^[i] b) := by
  rw [monomial_eq_C_mul_X_pow, monomial_eq_C_mul_X_pow, monomial_eq_C_mul_X_pow,
    mul_assoc, ← mul_assoc (X ^ i), X_pow_mul_C, mul_assoc (C _), ← pow_add, ← mul_assoc,
    ← map_mul]

end Calculus

/-! ### 3. Untwisted Isomorphism, Ore Extension Embedding, and Functoriality -/

section EmbeddingsAndFunctoriality

/-- When `σ = RingHom.id R`, `UnivariateSkewPowerSeries (RingHom.id R)` is canonically isomorphic as
a
semiring to the ordinary univariate formal power series semiring `PowerSeries R`. -/
noncomputable def ringEquivPowerSeries (R : Type*) [Semiring R] :
    UnivariateSkewPowerSeries (RingHom.id R) ≃+* PowerSeries R where
  toFun p := PowerSeries.mk p.coeff
  invFun f := mk fun n ↦ PowerSeries.coeff n f
  left_inv p := ext fun n ↦ PowerSeries.coeff_mk n p.coeff
  right_inv f := PowerSeries.ext fun n ↦ PowerSeries.coeff_mk n _
  map_add' p q := PowerSeries.ext fun n ↦ by simp
  map_mul' p q := PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_mul, coeff_mul]

/-- Explicit `PowerSeries.mk` formula for `UnivariateSkewPowerSeries.ringEquivPowerSeries`. -/
theorem ringEquivPowerSeries_def (R : Type*) [Semiring R]
    (p : UnivariateSkewPowerSeries (RingHom.id R)) :
    ringEquivPowerSeries R p = PowerSeries.mk p.coeff := by
  rfl

@[simp, grind =]
theorem coeff_ringEquivPowerSeries {R : Type*} [Semiring R]
    (p : UnivariateSkewPowerSeries (RingHom.id R)) (n : ℕ) :
    PowerSeries.coeff n (ringEquivPowerSeries R p) = p.coeff n :=
  PowerSeries.coeff_mk n p.coeff

@[simp, grind =]
theorem ringEquivPowerSeries_symm_coeff {R : Type*} [Semiring R]
    (f : PowerSeries R) (n : ℕ) :
    ((ringEquivPowerSeries R).symm f).coeff n = PowerSeries.coeff n f := by
  rfl

@[simp, grind =]
theorem ringEquivPowerSeries_C {R : Type*} [Semiring R] (r : R) :
    ringEquivPowerSeries R (C r) = PowerSeries.C r :=
  PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_C]

@[simp, grind =]
theorem ringEquivPowerSeries_X {R : Type*} [Semiring R] :
    ringEquivPowerSeries R X = PowerSeries.X :=
  PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_X]

@[simp, grind =]
theorem ringEquivPowerSeries_symm_C {R : Type*} [Semiring R] (r : R) :
    (ringEquivPowerSeries R).symm (PowerSeries.C r) = C r :=
  ext fun n ↦ by simp [PowerSeries.coeff_C]

@[simp, grind =]
theorem ringEquivPowerSeries_symm_X {R : Type*} [Semiring R] :
    (ringEquivPowerSeries R).symm PowerSeries.X = X :=
  ext fun n ↦ by simp [PowerSeries.coeff_X]

@[simp, grind =]
theorem ringEquivPowerSeries_monomial {R : Type*} [Semiring R] (n : ℕ) (r : R) :
    ringEquivPowerSeries R (monomial n r) = PowerSeries.monomial n r :=
  PowerSeries.ext fun m ↦ by simp [PowerSeries.coeff_monomial]

/-- Canonical coefficient-preserving ring embedding from the pure-twist Ore extension
`TauCeti.OreExtension σ.toIntAlgHom 0` (`R[x; σ]`) into `UnivariateSkewPowerSeries σ`
(`R⟦x; σ⟧`). -/
noncomputable def ofOreExtension {R : Type*} [Ring R] (σ : R →+* R) :
    TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) →+*
      UnivariateSkewPowerSeries σ where
  toFun p := mk p.coeff
  map_one' := ext fun n ↦ by
    change TauCeti.OreExtension.coeff 1 n = (1 : UnivariateSkewPowerSeries σ).coeff n
    rw [← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C, coeff_one]
  map_mul' p q := ext fun n ↦ by
    change TauCeti.OreExtension.coeff (p * q) n = (mk p.coeff * mk q.coeff).coeff n
    rw [coeff_mul, TauCeti.OreExtension.coeff_mul_zero_derivation]
    rfl
  map_zero' := ext fun n ↦ TauCeti.OreExtension.coeff_zero n
  map_add' p q := ext fun n ↦ TauCeti.OreExtension.coeff_add p q n

/-- Explicit coefficient-sequence formula for `UnivariateSkewPowerSeries.ofOreExtension`. -/
theorem ofOreExtension_def {R : Type*} [Ring R] (σ : R →+* R)
    (p : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) :
    ofOreExtension σ p = mk p.coeff := by
  rfl

@[simp, grind =]
theorem coeff_ofOreExtension {R : Type*} [Ring R] (σ : R →+* R)
    (p : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom))
    (n : ℕ) :
    (ofOreExtension σ p).coeff n = p.coeff n := by
  rfl

@[simp, grind =]
theorem ofOreExtension_C {R : Type*} [Ring R] (σ : R →+* R) (r : R) :
    ofOreExtension σ (TauCeti.OreExtension.C r) = C r :=
  ext fun n ↦ by simp

@[simp, grind =]
theorem ofOreExtension_X {R : Type*} [Ring R] (σ : R →+* R) :
    ofOreExtension σ TauCeti.OreExtension.X = X :=
  ext fun n ↦ by simp

@[simp, grind =]
theorem ofOreExtension_monomial {R : Type*} [Ring R] (σ : R →+* R) (n : ℕ) (r : R) :
    ofOreExtension σ (TauCeti.OreExtension.monomial n r) = monomial n r :=
  ext fun m ↦ by simp [eq_comm]

/-- The canonical ring homomorphism `UnivariateSkewPowerSeries.ofOreExtension σ` is injective. -/
theorem ofOreExtension_injective {R : Type*} [Ring R] (σ : R →+* R) :
    Function.Injective (ofOreExtension σ) := fun _ _ h ↦
  TauCeti.OreExtension.ext fun n ↦ by
    simpa only [coeff_ofOreExtension] using congr_arg (fun s ↦ s.coeff n) h

section Map

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
  {σ : R →+* R} {τ : S →+* S} {υ : T →+* T}

/-- Functorial pushforward `UnivariateSkewPowerSeries σ →+* UnivariateSkewPowerSeries τ` induced by
a semiring
homomorphism `φ : R →+* S` satisfying the intertwining identity `φ.comp σ = τ.comp φ`. -/
def map (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) :
    UnivariateSkewPowerSeries σ →+* UnivariateSkewPowerSeries τ where
  toFun p := mk fun n ↦ φ (p.coeff n)
  map_one' := ext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]
  map_mul' p q := ext fun n ↦ by
    have hsemi : Function.Semiconj φ σ τ := fun r ↦ congr_arg (fun f : R →+* S ↦ f r) hφ
    simp only [coeff_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hsemi.iterate_right ij.1 (q.coeff ij.2)]
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' p q := ext fun n ↦ map_add φ (p.coeff n) (q.coeff n)

/-- Explicit coefficientwise formula for `UnivariateSkewPowerSeries.map`. -/
theorem map_def (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) (p : UnivariateSkewPowerSeries σ) :
    map φ hφ p = mk fun n ↦ φ (p.coeff n) := by
  rfl

@[simp, grind =]
theorem coeff_map (φ :
    R →+* S) (hφ : φ.comp σ = τ.comp φ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (map φ hφ p).coeff n = φ (p.coeff n) := by
  rfl

@[simp, grind =]
theorem map_C (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) (r : R) :
    map φ hφ (C r) = C (φ r) :=
  ext fun n ↦ by by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =]
theorem map_X (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) :
    map φ hφ X = X :=
  ext fun n ↦ by by_cases hn : n = 1 <;> simp [hn]

@[simp, grind =]
theorem map_monomial (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) (n : ℕ) (r : R) :
    map φ hφ (monomial n r) = monomial n (φ r) :=
  ext fun m ↦ by by_cases hm : m = n <;> simp [hm]

@[simp, grind =]
theorem constantCoeff_map (φ :
    R →+* S) (hφ : φ.comp σ = τ.comp φ) (p : UnivariateSkewPowerSeries σ) :
    constantCoeff (map φ hφ p) = φ (constantCoeff p) := by
  rfl

@[simp, grind =]
theorem map_id :
    map (σ := σ) (τ := σ) (RingHom.id R) rfl = RingHom.id (UnivariateSkewPowerSeries σ) := by
  ext p n
  rfl

theorem map_comp (ψ : S →+* T) (hψ : ψ.comp τ = υ.comp ψ)
    (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) :
    (map ψ hψ).comp (map φ hφ) =
      map (ψ.comp φ)
        (by rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hψ, RingHom.comp_assoc]) := by
  ext p n
  rfl

theorem map_injective {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (hinj : Function.Injective φ) :
    Function.Injective (map φ hφ) := fun _ _ h ↦
  ext fun n ↦ hinj (congr_arg (fun s ↦ s.coeff n) h)

theorem map_surjective {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (hsurj : Function.Surjective φ) :
    Function.Surjective (map φ hφ) := fun q ↦
  ⟨mk fun n ↦ (hsurj (q.coeff n)).choose, ext fun n ↦ (hsurj (q.coeff n)).choose_spec⟩

/-- Semiring isomorphism `UnivariateSkewPowerSeries σ ≃+* UnivariateSkewPowerSeries τ` induced by a
semiring
isomorphism `e : R ≃+* S` intertwining `σ` and `τ`. -/
def mapRingEquiv (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    UnivariateSkewPowerSeries σ ≃+* UnivariateSkewPowerSeries τ :=
  have he' : e.symm.toRingHom.comp τ = σ.comp e.symm.toRingHom := by
    ext s
    have hsemi : Function.Semiconj e σ τ := fun r ↦ congr_arg (fun f : R →+* S ↦ f r) he
    exact Function.Semiconj.inverse_left hsemi e.symm_apply_apply e.apply_symm_apply s
  RingEquiv.ofRingHom
    (map e.toRingHom he)
    (map e.symm.toRingHom he')
    (RingHom.ext fun q ↦ ext fun n ↦ e.apply_symm_apply (q.coeff n))
    (RingHom.ext fun p ↦ ext fun n ↦ e.symm_apply_apply (p.coeff n))

/-- Explicit description of `UnivariateSkewPowerSeries.mapRingEquiv` via
`UnivariateSkewPowerSeries.map`. -/
theorem mapRingEquiv_def (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (p : UnivariateSkewPowerSeries σ) :
    mapRingEquiv e he p = map e.toRingHom he p := by
  rfl

@[simp, grind =]
theorem coeff_mapRingEquiv (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (mapRingEquiv e he p).coeff n = e (p.coeff n) := by
  rfl

@[simp, grind =]
theorem coeff_mapRingEquiv_symm (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (q : UnivariateSkewPowerSeries τ) (n : ℕ) :
    ((mapRingEquiv e he).symm q).coeff n = e.symm (q.coeff n) := by
  rfl

@[simp, grind =]
theorem mapRingEquiv_C (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) (r : R) :
    mapRingEquiv e he (C r) = C (e r) :=
  map_C e.toRingHom he r

@[simp, grind =]
theorem mapRingEquiv_X (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    mapRingEquiv e he X = X :=
  map_X e.toRingHom he

@[simp, grind =]
theorem mapRingEquiv_symm_C (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (s : S) :
    (mapRingEquiv e he).symm (C s) = C (e.symm s) :=
  ext fun n ↦ by by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =]
theorem mapRingEquiv_symm_X (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (mapRingEquiv e he).symm X = X :=
  ext fun n ↦ by by_cases hn : n = 1 <;> simp [hn]

@[simp, grind =]
theorem mapRingEquiv_refl :
    mapRingEquiv (σ := σ) (τ := σ) (RingEquiv.refl R) rfl =
      RingEquiv.refl (UnivariateSkewPowerSeries σ) :=
  RingEquiv.ext fun _ ↦ rfl

end Map

end EmbeddingsAndFunctoriality

/-! ### 4. Unconditional Two-Sided Unit Criterion and Central `σ`-Fixed Idempotent Rigidity -/

section Units

section SemiringUnits

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Over any semiring `R`, if `f : UnivariateSkewPowerSeries σ` is a two-sided unit, then `f.coeff
0` is a
two-sided unit in `R`. -/
theorem isUnit_coeff_zero_of_isUnit {f : UnivariateSkewPowerSeries σ} (hf : IsUnit f) :
    IsUnit (f.coeff 0) :=
  hf.map (constantCoeff (σ := σ))

end SemiringUnits

section RingUnits

variable {R : Type*} [Ring R] {σ : R →+* R}

private def rightInvCoeff (f : UnivariateSkewPowerSeries σ) (u₀ : R) : ℕ → R
  | 0 => u₀
  | n + 1 =>
    -u₀ * ∑ i : Fin (n + 1),
      f.coeff ((i : ℕ) + 1) * σ^[(i : ℕ) + 1] (rightInvCoeff f u₀ (n - (i : ℕ)))
termination_by n => n
decreasing_by omega

private theorem rightInvCoeff_zero (f : UnivariateSkewPowerSeries σ) (u₀ : R) :
    rightInvCoeff f u₀ 0 = u₀ := by
  rw [rightInvCoeff]

private theorem rightInvCoeff_succ (f : UnivariateSkewPowerSeries σ) (u₀ : R) (n : ℕ) :
    rightInvCoeff f u₀ (n + 1) =
      -u₀ * ∑ i ∈ Finset.range (n + 1),
        f.coeff (i + 1) * σ^[i + 1] (rightInvCoeff f u₀ (n - i)) := by
  rw [rightInvCoeff,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ f.coeff (i + 1) * σ^[i + 1] (rightInvCoeff f u₀ (n - i))) (n + 1)]

/-- Explicit two-sided inverse series of `f : UnivariateSkewPowerSeries σ` given a unit `u : Rˣ`
witnessing
`f.coeff 0 = u`. -/
def invOfUnit (f : UnivariateSkewPowerSeries σ) (u : Rˣ) : UnivariateSkewPowerSeries σ :=
  mk (rightInvCoeff f ↑u⁻¹)

/-- Explicit recursive characterization of `UnivariateSkewPowerSeries.invOfUnit`. -/
theorem invOfUnit_def (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    (invOfUnit f u).coeff 0 = ↑u⁻¹ ∧
      ∀ n : ℕ, (invOfUnit f u).coeff (n + 1) =
        -(↑u⁻¹ : R) * ∑ i ∈ Finset.range (n + 1),
          f.coeff (i + 1) * σ^[i + 1] ((invOfUnit f u).coeff (n - i)) :=
  ⟨rightInvCoeff_zero f ↑u⁻¹, rightInvCoeff_succ f ↑u⁻¹⟩

@[simp, grind =]
theorem coeff_invOfUnit_zero (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    (invOfUnit f u).coeff 0 = ↑u⁻¹ :=
  rightInvCoeff_zero f ↑u⁻¹

@[simp, grind =]
theorem constantCoeff_invOfUnit (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    constantCoeff (invOfUnit f u) = ↑u⁻¹ :=
  rightInvCoeff_zero f ↑u⁻¹

theorem coeff_invOfUnit_succ (f : UnivariateSkewPowerSeries σ) (u : Rˣ) (n : ℕ) :
    (invOfUnit f u).coeff (n + 1) =
      -(↑u⁻¹ : R) * ∑ i ∈ Finset.range (n + 1),
        f.coeff (i + 1) * σ^[i + 1] ((invOfUnit f u).coeff (n - i)) :=
  rightInvCoeff_succ f ↑u⁻¹ n

/-- Right-inverse identity `f * invOfUnit f u = 1` whenever `f.coeff 0 = u`. -/
@[simp, grind =]
theorem mul_invOfUnit (f : UnivariateSkewPowerSeries σ) (u : Rˣ) (hu : f.coeff 0 = u) :
    f * invOfUnit f u = 1 := by
  ext m
  rcases m with _ | n
  · simp [hu]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Function.iterate_zero_apply,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ f.coeff (i + 1) * σ^[i + 1] ((invOfUnit f u).coeff j)) n,
      coeff_invOfUnit_succ, hu, neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul,
      neg_add_cancel, coeff_one]
    simp

/-- Left-inverse identity `invOfUnit f u * f = 1` whenever `f.coeff 0 = u`, proved unconditionally
without any injectivity or surjectivity hypothesis on `σ`. -/
@[simp, grind =]
theorem invOfUnit_mul (f : UnivariateSkewPowerSeries σ) (u : Rˣ) (hu : f.coeff 0 = u) :
    invOfUnit f u * f = 1 := by
  let g := invOfUnit f u
  have hfg : f * g = 1 := mul_invOfUnit f u hu
  let k := invOfUnit g u⁻¹
  have hgk : g * k = 1 := mul_invOfUnit g u⁻¹ (coeff_invOfUnit_zero f u)
  have hfk : f = k := by
    calc f = f * 1 := (mul_one f).symm
      _ = f * (g * k) := by rw [hgk]
      _ = (f * g) * k := (mul_assoc f g k).symm
      _ = 1 * k := by rw [hfg]
      _ = k := one_mul k
  change g * f = 1
  rwa [hfk]

/-- **Unconditional Two-Sided Unit Criterion**: over any associative unital ring `R` and any ring
endomorphism `σ : R →+* R`, a skew formal power series `f : UnivariateSkewPowerSeries σ` is a
two-sided unit
if and only if its degree-`0` coefficient `f.coeff 0` is a two-sided unit in `R`. -/
@[grind =]
theorem isUnit_iff_coeff_zero {f : UnivariateSkewPowerSeries σ} :
    IsUnit f ↔ IsUnit (f.coeff 0) := by
  refine ⟨isUnit_coeff_zero_of_isUnit, ?_⟩
  rintro ⟨u, hu⟩
  exact ⟨⟨f, invOfUnit f u, mul_invOfUnit f u hu.symm, invOfUnit_mul f u hu.symm⟩, rfl⟩

/-- Reformulation of `UnivariateSkewPowerSeries.isUnit_iff_coeff_zero` via
`UnivariateSkewPowerSeries.constantCoeff`. -/
@[grind =]
theorem isUnit_iff_constantCoeff {f : UnivariateSkewPowerSeries σ} :
    IsUnit f ↔ IsUnit (constantCoeff f) :=
  isUnit_iff_coeff_zero

end RingUnits

end Units

section Idempotents

section SemiringIdempotents

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- The constant coefficient of an idempotent skew power series is idempotent in `R`. -/
theorem isIdempotentElem_coeff_zero {p : UnivariateSkewPowerSeries σ} (hp : IsIdempotentElem p) :
    IsIdempotentElem (p.coeff 0) :=
  hp.map (constantCoeff (σ := σ))

@[simp, grind =]
theorem isIdempotentElem_C_iff {e : R} :
    IsIdempotentElem (C e : UnivariateSkewPowerSeries σ) ↔ IsIdempotentElem e :=
  ⟨isIdempotentElem_coeff_zero, fun he ↦ he.map C⟩

/-- A scalar `r : R` that commutes with every element of `R` and is fixed by `σ` embeds via `C`
into the center of `UnivariateSkewPowerSeries σ`. -/
theorem commute_C_of_commute_of_fixed {r : R} (hc : ∀ s : R, Commute r s) (hfix : σ r = r)
    (q : UnivariateSkewPowerSeries σ) : Commute (C r) q := by
  ext n
  rw [coeff_C_mul, coeff_mul_C, Function.iterate_fixed hfix n, (hc (q.coeff n)).eq]

end SemiringIdempotents

section RingIdempotents

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- **Central `σ`-Fixed Idempotent Rigidity**: over any associative unital ring `R` (of arbitrary
characteristic) and any ring endomorphism `σ : R →+* R`, if `p : UnivariateSkewPowerSeries σ` is
idempotent
and its constant term `p.coeff 0` commutes with every element of `R` and satisfies
`σ (p.coeff 0) = p.coeff 0`, then `p = C (p.coeff 0)`. -/
theorem isIdempotentElem_eq_C_of_central_fixed {p : UnivariateSkewPowerSeries σ}
    (hp : IsIdempotentElem p) (hc : ∀ r : R, Commute (p.coeff 0) r)
    (hfix : σ (p.coeff 0) = p.coeff 0) :
    p = C (p.coeff 0) := by
  have he₀ : IsIdempotentElem (p.coeff 0) := isIdempotentElem_coeff_zero hp
  have hvanish : ∀ n : ℕ, 1 ≤ n → p.coeff n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hpp : (p * p).coeff n = p.coeff n := congr_arg (fun q ↦ q.coeff n) hp.eq
      rw [coeff_mul] at hpp
      have hsum :
          ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * σ^[x.1] (p.coeff x.2) =
            p.coeff 0 * p.coeff n + p.coeff n * p.coeff 0 := by
        have hsub : ({(0, n), (n, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal n := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
        rw [← Finset.sum_subset hsub]
        · have hne : (0, n) ≠ (n, 0) := fun h ↦ by
            have hfst := congr_arg Prod.fst h
            omega
          rw [Finset.sum_pair hne, Function.iterate_zero_apply,
            Function.iterate_fixed hfix n]
        · intro x hx hnot
          have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
          have hx1_ne0 : x.1 ≠ 0 := fun h0 ↦
            hnot (Finset.mem_insert.mpr (Or.inl (Prod.ext h0 (by omega))))
          have hx1_nen : x.1 ≠ n := fun hn' ↦
            hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext hn' (by omega))))
          rw [ih x.1 (by omega) (by omega), zero_mul]
      rw [hsum, (hc (p.coeff n)).symm.eq] at hpp
      have hmul : p.coeff 0 * (p.coeff 0 * p.coeff n + p.coeff 0 * p.coeff n) =
          p.coeff 0 * p.coeff n := congr_arg (p.coeff 0 * ·) hpp
      rw [mul_add, ← mul_assoc, he₀.eq] at hmul
      have hzero : p.coeff 0 * p.coeff n = 0 := by
        have hsub := congr_arg (· - p.coeff 0 * p.coeff n) hmul
        simpa only [add_sub_cancel_right, sub_self] using hsub
      rw [← hpp, hzero, add_zero]
  ext n
  rcases n with _ | n
  · simp
  · rw [hvanish (n + 1) (Nat.succ_pos n), coeff_C]
    simp

/-- Central `σ`-fixed idempotent rigidity phrased via membership `p.coeff 0 ∈ Subring.center R`. -/
theorem isIdempotentElem_eq_C_of_mem_center {p : UnivariateSkewPowerSeries σ}
    (hp : IsIdempotentElem p) (hc : p.coeff 0 ∈ Subring.center R)
    (hfix : σ (p.coeff 0) = p.coeff 0) :
    p = C (p.coeff 0) :=
  isIdempotentElem_eq_C_of_central_fixed hp
    (fun r ↦ (Subring.mem_center_iff.mp hc r).symm) hfix

/-- Over an abelian (`Ring.IsIdempotentCentral`) ring `R`, every idempotent skew power series
`p : UnivariateSkewPowerSeries σ` whose constant term is fixed by `σ` equals `C (p.coeff 0)`. -/
theorem isIdempotentElem_eq_C_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {p : UnivariateSkewPowerSeries σ} (hp : IsIdempotentElem p)
    (hfix : σ (p.coeff 0) = p.coeff 0) :
    p = C (p.coeff 0) :=
  isIdempotentElem_eq_C_of_central_fixed hp
    (Ring.IsIdempotentCentral.commute_of_isIdempotentElem (isIdempotentElem_coeff_zero hp)) hfix

/-- If `R` is abelian (`Ring.IsIdempotentCentral R`) and `σ` fixes every idempotent of `R`, then
`UnivariateSkewPowerSeries σ` is also abelian (`Ring.IsIdempotentCentral (UnivariateSkewPowerSeries
σ)`). -/
theorem isIdempotentCentral_of_map_idempotent [Ring.IsIdempotentCentral R]
    (hσ : ∀ e : R, IsIdempotentElem e → σ e = e) :
    Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ) where
  mem_center_of_isIdempotentElem {p} hp := by
    have he₀ : IsIdempotentElem (p.coeff 0) := isIdempotentElem_coeff_zero hp
    have hpC : p = C (p.coeff 0) := isIdempotentElem_eq_C_of_isIdempotentCentral hp (hσ _ he₀)
    rw [hpC]
    exact Subsemiring.mem_center_iff.mpr fun q ↦
      (commute_C_of_commute_of_fixed
        (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he₀) (hσ _ he₀) q).symm.eq

end RingIdempotents

end Idempotents

/-! ### 5. Concrete Nontrivial Witnesses and Sharpness on `ℤ × ℤ` -/

section Witnesses

/-- Over the nontrivial commutative ring `ℤ × ℤ` equipped with the coordinate-swap automorphism
`σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, `X` and `C (1, 0)` fail to commute in
`UnivariateSkewPowerSeries σ`: `X * C (1, 0) ≠ C (1, 0) * X`. -/
theorem prodComm_X_mul_C_ne_C_mul_X :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    (X : UnivariateSkewPowerSeries σ) * C (1, 0) ≠ C (1, 0) * X := by
  intro σ h
  rw [X_mul_C] at h
  have h1 := congr_arg (fun p ↦ (p.coeff 1).1) h
  simp only [coeff_C_mul, coeff_X, ↓reduceIte, mul_one] at h1
  exact zero_ne_one h1

/-- On `ℤ × ℤ` with `σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, the degree-`1` series
`C (1, 0) + C (1, 0) * X` is idempotent in `UnivariateSkewPowerSeries σ`. -/
theorem isIdempotentElem_prodComm_C_add_C_mul_X :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    IsIdempotentElem ((C (1, 0) + C (1, 0) * X : UnivariateSkewPowerSeries σ)) := by
  intro σ
  have he : ((1, 0) : ℤ × ℤ) * (1, 0) = (1, 0) := Prod.ext (mul_one 1) (mul_zero 0)
  have horth : ((1, 0) : ℤ × ℤ) * σ (1, 0) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  have hCX : (C ((1, 0) : ℤ × ℤ) * X : UnivariateSkewPowerSeries σ) * C (1, 0) = 0 := by
    rw [mul_assoc, X_mul_C, ← mul_assoc, ← map_mul, horth, map_zero, zero_mul]
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, ← map_mul, he, ← mul_assoc, ← map_mul, he,
    hCX, ← mul_assoc (C (1, 0) * X), hCX, zero_mul, add_zero, add_zero]

/-- On `ℤ × ℤ` with `σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, the idempotent series
`C (1, 0) + C (1, 0) * X` does not belong to `Set.range C`. -/
theorem notMem_range_C_prodComm_C_add_C_mul_X :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    (C (1, 0) + C (1, 0) * X : UnivariateSkewPowerSeries σ) ∉ Set.range C := by
  rintro σ ⟨r, hr⟩
  have h1 := congr_arg (fun p ↦ (p.coeff 1).1) hr
  simp only [coeff_C, Nat.one_ne_zero, ↓reduceIte, Prod.fst_zero, coeff_add, coeff_C_mul,
    coeff_X, mul_one, zero_add] at h1
  exact zero_ne_one h1

/-- Sharpness of the `σ`-fixedness hypothesis `σ (p.coeff 0) = p.coeff 0` in
`UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_central_fixed`: over the nontrivial commutative
ring
`ℤ × ℤ` with `σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, the series
`p = C (1, 0) + C (1, 0) * X` has central idempotent constant term `(1, 0)` not fixed by `σ`, and
is a nonconstant idempotent (`p ∉ Set.range C`). -/
theorem sharpness_fixed_isIdempotentElem_prodComm :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    let p : UnivariateSkewPowerSeries σ := C (1, 0) + C (1, 0) * X
    Nontrivial (UnivariateSkewPowerSeries σ) ∧
      Ring.IsIdempotentCentral (ℤ × ℤ) ∧
      (∀ r : ℤ × ℤ, Commute (p.coeff 0) r) ∧
      σ (p.coeff 0) ≠ p.coeff 0 ∧
      IsIdempotentElem p ∧
      p ∉ Set.range C := by
  intro σ p
  refine ⟨inferInstance, inferInstance, fun r ↦ mul_comm _ r, ?_,
    isIdempotentElem_prodComm_C_add_C_mul_X, notMem_range_C_prodComm_C_add_C_mul_X⟩
  intro hfix
  have hp0 : p.coeff 0 = (1, 0) := by
    change (C (1, 0) + C (1, 0) * X : UnivariateSkewPowerSeries σ).coeff 0 = (1, 0)
    rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero]
  rw [hp0] at hfix
  exact zero_ne_one (congr_arg Prod.fst hfix)

end Witnesses

end UnivariateSkewPowerSeries
