module

public import PaperLib.AlgebraicGeometry.Prismatization.DeltaRing
public import Mathlib.Algebra.DualNumber

/-!
# `δ`-Ring Structures on Dual Numbers and `p`-Torsion Square-Zero Extensions

For a commutative ring `R`, the dual numbers `DualNumber R` (`R[ε] = TrivSqZeroExt R R`) carry
explicit `δ`-ring lifts of `DeltaRing p R` controlled by the `n`-th power formula and the
first-order Taylor expansion of the `p`-adic addition carry polynomial `DeltaRing.carry`.

1. **Powers and carry polynomial on `DualNumber R`**: `(a + b ε) ^ n = a ^ n + n a ^ (n - 1) b ε`
   for `n ≠ 0` (`DualNumber.pow_eq_inl_add_inr`), `(carry p x y).fst = carry p x.fst y.fst` over
   any commutative semiring, and at a prime `p` over any commutative ring `R`,
   `(carry p x y).snd = (x.fst + y.fst) ^ (p - 1) * (x.snd + y.snd) - x.fst ^ (p - 1) * x.snd -
     y.fst ^ (p - 1) * y.snd`.
2. **Infinitesimal scaling and functoriality (`DualNumber.scaleSndAlgHom`,
   `DualNumber.mapRingHom`)**: the `R`-algebra endomorphism `a + b ε ↦ a + (c * b) ε` (satisfying
   `s_1 = id`, `s_0 = inl ∘ fst`, and `s_{c₁} ∘ s_{c₂} = s_{c₁ c₂}`) and the functorial ring
   homomorphism `DualNumber A →+* DualNumber B`.
3. **Universal trivial-lift `δ`-ring (`DeltaRing.dualNumberTrivial`)**: over any `δ`-ring `R`,
   `δ(a + b ε) = δ(a) - a ^ (p - 1) b ε` defines a `δ`-ring structure with Frobenius lift
   `a + b ε ↦ φ(a)`, compatible with `TrivSqZeroExt.inlHom`, `TrivSqZeroExt.fstHom`,
   `DualNumber.scaleSndAlgHom`, and `δ`-ring homomorphisms `A →δ[p] B`.
4. **Scalar-parameterized `δ`-ring family (`DeltaRing.dualNumberParam`)**: when
   `frobeniusLift p = RingHom.id R`, every `c : R` defines a `δ`-ring structure
   `δ_c(a + b ε) = δ(a) + (c - a ^ (p - 1)) b ε` with `δ_c(ε) = c ε` and Frobenius lift
   `a + b ε ↦ a + p c b ε`, compatible with `TrivSqZeroExt.inlHom`, `TrivSqZeroExt.fstHom`, and
   `DualNumber.scaleSndAlgHom`, instantiated at `p = 2` on `DualNumber ℤ` for `c = 0` and `c = 1`.
5. **`p`-torsion non-uniqueness (`DeltaRing.trivSqZeroExtIntZMod`)**: descending along
   `DualNumber ℤ →+* TrivSqZeroExt ℤ (ZMod p)` produces a `ZMod p`-indexed family of pairwise
   distinct `DeltaRing p (TrivSqZeroExt ℤ (ZMod p))` structures sharing the identical Frobenius
   lift `a + b ε ↦ a`.

## Main declarations

* `DualNumber.pow_eq_inl_add_inr`, `DeltaRing.carry_dualNumber_fst`,
  `DeltaRing.carry_dualNumber_snd`.
* `DualNumber.scaleSndAlgHom`, `DualNumber.scaleSndAlgHom_zero`, `DualNumber.scaleSndAlgHom_comp`,
  `DualNumber.scaleSndAlgHom_eq_trivSqZeroExt_map`, `DualNumber.mapRingHom`,
  `DualNumber.mapRingHom_id`, `DualNumber.mapRingHom_comp`.
* `DeltaRing.dualNumberTrivial`, `DeltaRing.delta_dualNumberTrivial`,
  `DeltaRing.frobeniusLift_dualNumberTrivial`, `DeltaRing.dualNumberInlDeltaRingHom`,
  `DeltaRing.dualNumberFstDeltaRingHom`, `DeltaRing.dualNumberScaleTrivialDeltaRingHom`,
  `DeltaRing.dualNumberMapTrivialDeltaRingHom`.
* `DeltaRing.dualNumberParam`, `DeltaRing.delta_dualNumberParam`,
  `DeltaRing.frobeniusLift_dualNumberParam`, `DeltaRing.dualNumberParam_eq_iff`,
  `DeltaRing.dualNumberParamInlDeltaRingHom`, `DeltaRing.dualNumberParamFstDeltaRingHom`,
  `DeltaRing.dualNumberParamScaleDeltaRingHom`, `DeltaRing.dualNumberIntTwoZero`,
  `DeltaRing.dualNumberIntTwoOne`.
* `DeltaRing.trivSqZeroExtIntZMod`, `DeltaRing.delta_trivSqZeroExtIntZMod`,
  `DeltaRing.frobeniusLift_trivSqZeroExtIntZMod`, `DeltaRing.trivSqZeroExtIntZMod_eq_iff`,
  `DeltaRing.exists_ne_deltaRing_eq_frobeniusLift`.
-/

@[expose] public section

namespace ZMod

/-- Right `ℤ`-module structure on `ZMod n` for `n ≠ 0`, agreeing with left `ℤ`-multiplication. -/
@[nolint unusedArguments]
scoped instance instModuleIntOpposite (n : ℕ) [NeZero n] : Module ℤᵐᵒᵖ (ZMod n) where
  smul r x := r.unop • x
  one_smul x := one_smul ℤ x
  mul_smul r s x := by
    change (s.unop * r.unop) • x = r.unop • s.unop • x
    rw [mul_comm, mul_smul]
  smul_zero r := smul_zero r.unop
  smul_add r x y := smul_add r.unop x y
  add_smul r s x := add_smul r.unop s.unop x
  zero_smul x := zero_smul ℤ x

/-- Centrality of the `ℤ`-action on `ZMod n` for `n ≠ 0`, enabling
`CommRing (TrivSqZeroExt ℤ (ZMod n))`. -/
scoped instance instIsCentralScalarInt (n : ℕ) [NeZero n] : IsCentralScalar ℤ (ZMod n) where
  op_smul_eq_smul _ _ := rfl

end ZMod

namespace DualNumber

section ScaleAndMap

variable {R : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `DualNumber R` fixing the scalar coordinate `x.fst` and
scaling the infinitesimal coordinate `x.snd` by `c : R`. -/
def scaleSndAlgHom (c : R) : DualNumber R →ₐ[R] DualNumber R where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (c * x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring
  commutes' r := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- Explicit coordinate expansion of `DualNumber.scaleSndAlgHom`. -/
theorem scaleSndAlgHom_def (c : R) (x : DualNumber R) :
    scaleSndAlgHom c x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (c * x.snd) := rfl

/-- The scalar coordinate of `DualNumber.scaleSndAlgHom c x` is `x.fst`. -/
@[simp, grind =]
theorem fst_scaleSndAlgHom (c : R) (x : DualNumber R) :
    (scaleSndAlgHom c x).fst = x.fst := add_zero x.fst

/-- The infinitesimal coordinate of `DualNumber.scaleSndAlgHom c x` is `c * x.snd`. -/
@[simp, grind =]
theorem snd_scaleSndAlgHom (c : R) (x : DualNumber R) :
    (scaleSndAlgHom c x).snd = c * x.snd := zero_add (c * x.snd)

/-- `DualNumber.scaleSndAlgHom c` fixes `TrivSqZeroExt.inl r`. -/
@[simp, grind =]
theorem scaleSndAlgHom_inl (c r : R) :
    scaleSndAlgHom c (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl r := by ext <;> simp

/-- `DualNumber.scaleSndAlgHom c` scales `TrivSqZeroExt.inr r` by `c`. -/
@[grind =]
theorem scaleSndAlgHom_inr (c r : R) :
    scaleSndAlgHom c (TrivSqZeroExt.inr r) = TrivSqZeroExt.inr (c * r) := by
  ext <;> simp [mul_comm]

/-- `DualNumber.scaleSndAlgHom c` sends `DualNumber.eps` to `TrivSqZeroExt.inr c`. -/
@[simp, grind =]
theorem scaleSndAlgHom_eps (c : R) :
    scaleSndAlgHom c (eps : DualNumber R) = TrivSqZeroExt.inr c := by ext <;> simp

/-- At scalar `0`, `DualNumber.scaleSndAlgHom` projects onto the scalar coordinate via `inl`. -/
@[simp, grind =]
theorem scaleSndAlgHom_zero (x : DualNumber R) :
    scaleSndAlgHom (0 : R) x = TrivSqZeroExt.inl x.fst := by
  ext <;> simp

/-- At scalar `1`, `DualNumber.scaleSndAlgHom` is the identity `R`-algebra endomorphism. -/
@[simp, grind =]
theorem scaleSndAlgHom_one : scaleSndAlgHom (1 : R) = AlgHom.id R (DualNumber R) :=
  AlgHom.ext fun x ↦ by ext <;> simp

/-- Multiplicativity of `DualNumber.scaleSndAlgHom` in the scaling scalar. -/
theorem scaleSndAlgHom_comp (c₁ c₂ : R) :
    (scaleSndAlgHom c₁).comp (scaleSndAlgHom c₂) = scaleSndAlgHom (c₁ * c₂) :=
  AlgHom.ext fun x ↦ by ext <;> simp [mul_assoc]

/-- `DualNumber.scaleSndAlgHom c` agrees with `TrivSqZeroExt.map (c • LinearMap.id)`. -/
theorem scaleSndAlgHom_eq_trivSqZeroExt_map (c : R) (x : DualNumber R) :
    scaleSndAlgHom c x = TrivSqZeroExt.map (c • LinearMap.id) x := by ext <;> simp

/-- Ring homomorphism `DualNumber A →+* DualNumber B` induced coordinatewise by `f : A →+* B`. -/
def mapRingHom {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Explicit coordinate formula for `DualNumber.mapRingHom`. -/
theorem mapRingHom_def {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (x : DualNumber A) :
    mapRingHom f x = TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd) := rfl

/-- The scalar coordinate of `DualNumber.mapRingHom f x` is `f x.fst`. -/
@[simp, grind =]
theorem fst_mapRingHom {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (x : DualNumber A) :
    (mapRingHom f x).fst = f x.fst := add_zero (f x.fst)

/-- The infinitesimal coordinate of `DualNumber.mapRingHom f x` is `f x.snd`. -/
@[simp, grind =]
theorem snd_mapRingHom {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (x : DualNumber A) :
    (mapRingHom f x).snd = f x.snd := zero_add (f x.snd)

/-- Identity functoriality for `DualNumber.mapRingHom`. -/
@[simp, grind =]
theorem mapRingHom_id (A : Type*) [CommSemiring A] :
    mapRingHom (RingHom.id A) = RingHom.id (DualNumber A) := by
  ext x <;> simp

/-- Composition law for `DualNumber.mapRingHom`. -/
theorem mapRingHom_comp {A B C : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring C]
    (g : B →+* C) (f : A →+* B) :
    (mapRingHom g).comp (mapRingHom f) = mapRingHom (g.comp f) := by
  ext x <;> simp

/-- For every nonzero natural exponent `n`, `(a + b ε) ^ n = a ^ n + n * a ^ (n - 1) * b ε` in
`DualNumber R`. -/
theorem pow_eq_inl_add_inr (x : DualNumber R) {n : ℕ} (hn : n ≠ 0) :
    x ^ n = TrivSqZeroExt.inl (x.fst ^ n) + TrivSqZeroExt.inr ((n : R) * x.fst ^ (n - 1) * x.snd) :=
  by
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · ext <;> simp
    · rw [pow_succ, ih hk]
      have hpow : x.fst ^ (k - 1) * x.fst = x.fst ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      ext
      · simp [pow_succ]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        calc
          ((TrivSqZeroExt.inl (x.fst ^ k) +
              TrivSqZeroExt.inr ((k : R) * x.fst ^ (k - 1) * x.snd)) * x).snd =
              x.fst ^ k * x.snd + (k : R) * (x.fst ^ (k - 1) * x.fst) * x.snd := by
            simp only [snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add]
            ring
          _ = (((k + 1 : ℕ) : R) * x.fst ^ (k + 1 - 1) * x.snd) := by
            rw [hpow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring

end ScaleAndMap

end DualNumber

namespace DeltaRing

section CarryDualNumber

private theorem snd_pow_dualNumber {R : Type*} [CommSemiring R] (x : DualNumber R) (p : ℕ) :
    (x ^ p).snd = (p : R) * x.fst ^ (p - 1) * x.snd := by
  rw [TrivSqZeroExt.snd_pow, Nat.pred_eq_sub_one, smul_eq_mul, nsmul_eq_mul, mul_assoc]

private theorem pow_p_eq_mul_pow_sub_one {p : ℕ} [Fact p.Prime] {R : Type*} [Monoid R] (a : R) :
    a ^ p = a * a ^ (p - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]

/-- Scalar coordinate of `DeltaRing.carry p x y` in `DualNumber R`. -/
@[simp, grind =]
theorem carry_dualNumber_fst (p : ℕ) {R : Type*} [CommSemiring R] (x y : DualNumber R) :
    (carry p x y).fst = carry p x.fst y.fst :=
  map_carry p (TrivSqZeroExt.fstHom R R R) x y

/-- At a prime `p`, the infinitesimal coordinate of `DeltaRing.carry p x y` in `DualNumber R` is
`(x.fst + y.fst) ^ (p - 1) * (x.snd + y.snd) - x.fst ^ (p - 1) * x.snd -
  y.fst ^ (p - 1) * y.snd`. -/
theorem carry_dualNumber_snd (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x y : DualNumber R) :
    (carry p x y).snd =
      (x.fst + y.fst) ^ (p - 1) * (x.snd + y.snd) - x.fst ^ (p - 1) * x.snd -
        y.fst ^ (p - 1) * y.snd := by
  let P := MvPolynomial (Fin 4) ℤ
  let X₀ : DualNumber P :=
    TrivSqZeroExt.inl (MvPolynomial.X 0) + TrivSqZeroExt.inr (MvPolynomial.X 1)
  let Y₀ : DualNumber P :=
    TrivSqZeroExt.inl (MvPolynomial.X 2) + TrivSqZeroExt.inr (MvPolynomial.X 3)
  have hP : (carry p X₀ Y₀).snd =
      (X₀.fst + Y₀.fst) ^ (p - 1) * (X₀.snd + Y₀.snd) - X₀.fst ^ (p - 1) * X₀.snd -
        Y₀.fst ^ (p - 1) * Y₀.snd := by
    have hg := congrArg TrivSqZeroExt.snd (add_pow_eq_add_pow_add_p_mul_carry (p := p) X₀ Y₀)
    simp only [TrivSqZeroExt.snd_add, snd_pow_dualNumber, TrivSqZeroExt.fst_add,
      DualNumber.snd_mul, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, zero_mul,
      add_zero] at hg
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by linear_combination -hg)
  let vals : Fin 4 → R := fun i ↦
    if i = 0 then x.fst else if i = 1 then x.snd else if i = 2 then y.fst else y.snd
  let ev : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) vals
  have h0 : ev (MvPolynomial.X 0) = x.fst := MvPolynomial.eval₂_X _ _ 0
  have h1 : ev (MvPolynomial.X 1) = x.snd := MvPolynomial.eval₂_X _ _ 1
  have h2 : ev (MvPolynomial.X 2) = y.fst := MvPolynomial.eval₂_X _ _ 2
  have h3 : ev (MvPolynomial.X 3) = y.snd := MvPolynomial.eval₂_X _ _ 3
  have hX : DualNumber.mapRingHom ev X₀ = x := by ext <;> simp [X₀, h0, h1]
  have hY : DualNumber.mapRingHom ev Y₀ = y := by ext <;> simp [Y₀, h2, h3]
  have hev := congrArg ev hP
  rw [← DualNumber.snd_mapRingHom ev (carry p X₀ Y₀), map_carry, hX, hY] at hev
  simpa [X₀, Y₀, h0, h1, h2, h3] using hev

end CarryDualNumber

section DualNumberTrivial

/-- Universal trivial-lift `δ`-ring structure on `DualNumber R` over any `δ`-ring `R` at a prime
`p`, sending `a + b ε` to `δ(a) - a ^ (p - 1) b ε`. -/
@[instance_reducible]
def dualNumberTrivial (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [DeltaRing p R] :
    DeltaRing p (DualNumber R) where
  delta' x := TrivSqZeroExt.inl (delta p x.fst) + TrivSqZeroExt.inr (-x.fst ^ (p - 1) * x.snd)
  delta_zero' := by ext <;> simp
  delta_one' := by ext <;> simp
  delta_add' x y := by
    ext
    · simp [delta_add, carry_dualNumber_fst]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.fst_add, carry_dualNumber_snd]
      ring
  delta_mul' x y := by
    ext
    · simp [delta_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        DualNumber.snd_mul, TrivSqZeroExt.fst_pow, snd_pow_dualNumber, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, mul_pow]
      rw [pow_p_eq_mul_pow_sub_one (p := p) x.fst, pow_p_eq_mul_pow_sub_one (p := p) y.fst]
      ring

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [DeltaRing p R]

/-- Explicit coordinate formula for `DeltaRing.delta` on `DeltaRing.dualNumberTrivial p R`. -/
theorem delta_dualNumberTrivial (x : DualNumber R) :
    @delta p _ (DualNumber R) _ (dualNumberTrivial p R) x =
      TrivSqZeroExt.inl (delta p x.fst) + TrivSqZeroExt.inr (-x.fst ^ (p - 1) * x.snd) := rfl

/-- Scalar coordinate of `DeltaRing.delta` on `DeltaRing.dualNumberTrivial p R`. -/
@[simp]
theorem delta_dualNumberTrivial_fst (x : DualNumber R) :
    (@delta p _ (DualNumber R) _ (dualNumberTrivial p R) x).fst = delta p x.fst :=
  add_zero (delta p x.fst)

/-- Infinitesimal coordinate of `DeltaRing.delta` on `DeltaRing.dualNumberTrivial p R`. -/
@[simp]
theorem delta_dualNumberTrivial_snd (x : DualNumber R) :
    (@delta p _ (DualNumber R) _ (dualNumberTrivial p R) x).snd = -x.fst ^ (p - 1) * x.snd :=
  zero_add (-x.fst ^ (p - 1) * x.snd)

/-- On `DeltaRing.dualNumberTrivial p R`, the Frobenius lift sends `a + b ε` to `φ(a)`. -/
theorem frobeniusLift_dualNumberTrivial (x : DualNumber R) :
    @frobeniusLift p _ (DualNumber R) _ (dualNumberTrivial p R) x =
      TrivSqZeroExt.inl (frobeniusLift p x.fst) := by
  ext
  · simp [frobeniusLift_apply]
  · simp only [frobeniusLift_apply, TrivSqZeroExt.snd_add, snd_pow_dualNumber, DualNumber.snd_mul,
      TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, delta_dualNumberTrivial_snd, zero_mul,
      add_zero, TrivSqZeroExt.snd_inl]
    ring

/-- On `DeltaRing.dualNumberTrivial p R`, `δ(ε) = 0`. -/
@[simp]
theorem delta_dualNumberTrivial_eps :
    @delta p _ (DualNumber R) _ (dualNumberTrivial p R) (DualNumber.eps : DualNumber R) = 0 := by
  ext
  · simp
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]

/-- On `DeltaRing.dualNumberTrivial p R`, `δ(1 + ε) = -ε`. -/
theorem delta_dualNumberTrivial_one_add_eps :
    @delta p _ (DualNumber R) _ (dualNumberTrivial p R) (1 + DualNumber.eps : DualNumber R) =
      -DualNumber.eps := by
  ext <;> simp

/-- Over a nontrivial `δ`-ring `R`, `δ(1 + ε) ≠ 0` in `DeltaRing.dualNumberTrivial p R`. -/
theorem delta_dualNumberTrivial_one_add_eps_ne_zero [Nontrivial R] :
    @delta p _ (DualNumber R) _ (dualNumberTrivial p R) (1 + DualNumber.eps : DualNumber R) ≠
      0 := by
  rw [delta_dualNumberTrivial_one_add_eps]
  intro h
  have hsnd := congrArg TrivSqZeroExt.snd h
  simp at hsnd

variable (p R) in
/-- Canonical scalar inclusion `R → DualNumber R` as a bundled `δ`-ring homomorphism into
`DeltaRing.dualNumberTrivial p R`. -/
def dualNumberInlDeltaRingHom :
    @DeltaRingHom p _ R (DualNumber R) _ _ inferInstance (dualNumberTrivial p R) :=
  let _ : DeltaRing p (DualNumber R) := dualNumberTrivial p R
  { toRingHom := TrivSqZeroExt.inlHom R R
    map_delta' := fun r ↦ by
      change TrivSqZeroExt.inl (delta p r) =
        @delta p _ (DualNumber R) _ (dualNumberTrivial p R) (TrivSqZeroExt.inl r)
      ext <;> simp }

/-- Underlying function characterization of `DeltaRing.dualNumberInlDeltaRingHom`. -/
theorem dualNumberInlDeltaRingHom_def :
    ⇑(dualNumberInlDeltaRingHom p R) = TrivSqZeroExt.inl := rfl

/-- Evaluation of `DeltaRing.dualNumberInlDeltaRingHom p R` at `r : R`. -/
@[simp, grind =]
theorem dualNumberInlDeltaRingHom_apply (r : R) :
    dualNumberInlDeltaRingHom p R r = TrivSqZeroExt.inl r := rfl

variable (p R) in
/-- Scalar projection `DualNumber R → R` as a bundled `δ`-ring homomorphism out of
`DeltaRing.dualNumberTrivial p R`. -/
def dualNumberFstDeltaRingHom :
    @DeltaRingHom p _ (DualNumber R) R _ _ (dualNumberTrivial p R) inferInstance :=
  let _ : DeltaRing p (DualNumber R) := dualNumberTrivial p R
  { toRingHom := (TrivSqZeroExt.fstHom R R R).toRingHom
    map_delta' := fun x ↦ delta_dualNumberTrivial_fst x }

/-- Underlying function characterization of `DeltaRing.dualNumberFstDeltaRingHom`. -/
theorem dualNumberFstDeltaRingHom_def :
    ⇑(dualNumberFstDeltaRingHom p R) = TrivSqZeroExt.fst := rfl

/-- Evaluation of `DeltaRing.dualNumberFstDeltaRingHom p R` at `x : DualNumber R`. -/
@[simp, grind =]
theorem dualNumberFstDeltaRingHom_apply (x : DualNumber R) :
    dualNumberFstDeltaRingHom p R x = x.fst := rfl

variable (p) in
/-- Infinitesimal scaling `DualNumber.scaleSndAlgHom c` as a bundled `δ`-ring endomorphism of
`DeltaRing.dualNumberTrivial p R`. -/
def dualNumberScaleTrivialDeltaRingHom (c : R) :
    @DeltaRingHom p _ (DualNumber R) (DualNumber R) _ _
      (dualNumberTrivial p R) (dualNumberTrivial p R) :=
  let _ : DeltaRing p (DualNumber R) := dualNumberTrivial p R
  { toRingHom := (DualNumber.scaleSndAlgHom c).toRingHom
    map_delta' := fun x ↦ by
      change DualNumber.scaleSndAlgHom c (@delta p _ (DualNumber R) _ (dualNumberTrivial p R) x) =
        @delta p _ (DualNumber R) _ (dualNumberTrivial p R) (DualNumber.scaleSndAlgHom c x)
      ext
      · simp
      · simp; ring }

/-- Underlying function characterization of `DeltaRing.dualNumberScaleTrivialDeltaRingHom`. -/
theorem dualNumberScaleTrivialDeltaRingHom_def (c : R) :
    ⇑(dualNumberScaleTrivialDeltaRingHom p c) = DualNumber.scaleSndAlgHom c := rfl

/-- Evaluation of `DeltaRing.dualNumberScaleTrivialDeltaRingHom p c` at `x : DualNumber R`. -/
@[simp, grind =]
theorem dualNumberScaleTrivialDeltaRingHom_apply (c : R) (x : DualNumber R) :
    dualNumberScaleTrivialDeltaRingHom p c x = DualNumber.scaleSndAlgHom c x := rfl

/-- Functorial lift of a `δ`-ring homomorphism `f : A →δ[p] B` to
`DualNumber A → DualNumber B` for `DeltaRing.dualNumberTrivial`. -/
def dualNumberMapTrivialDeltaRingHom {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (f : A →δ[p] B) :
    @DeltaRingHom p _ (DualNumber A) (DualNumber B) _ _
      (dualNumberTrivial p A) (dualNumberTrivial p B) :=
  let _ : DeltaRing p (DualNumber A) := dualNumberTrivial p A
  let _ : DeltaRing p (DualNumber B) := dualNumberTrivial p B
  { toRingHom := DualNumber.mapRingHom f.toRingHom
    map_delta' := fun x ↦ by
      change DualNumber.mapRingHom f.toRingHom
          (@delta p _ (DualNumber A) _ (dualNumberTrivial p A) x) =
        @delta p _ (DualNumber B) _ (dualNumberTrivial p B)
          (DualNumber.mapRingHom f.toRingHom x)
      ext <;> simp }

/-- Explicit coordinate formula for `DeltaRing.dualNumberMapTrivialDeltaRingHom`. -/
theorem dualNumberMapTrivialDeltaRingHom_def {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (f : A →δ[p] B) (x : DualNumber A) :
    dualNumberMapTrivialDeltaRingHom f x =
      TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd) := rfl

/-- The scalar coordinate of `DeltaRing.dualNumberMapTrivialDeltaRingHom f x` is `f x.fst`. -/
@[simp, grind =]
theorem fst_dualNumberMapTrivialDeltaRingHom {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (f : A →δ[p] B) (x : DualNumber A) :
    (dualNumberMapTrivialDeltaRingHom f x).fst = f x.fst := add_zero (f x.fst)

/-- The infinitesimal coordinate of `DeltaRing.dualNumberMapTrivialDeltaRingHom f x` is
`f x.snd`. -/
@[simp, grind =]
theorem snd_dualNumberMapTrivialDeltaRingHom {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (f : A →δ[p] B) (x : DualNumber A) :
    (dualNumberMapTrivialDeltaRingHom f x).snd = f x.snd := zero_add (f x.snd)

/-- Identity functoriality of `DeltaRing.dualNumberMapTrivialDeltaRingHom`. -/
theorem dualNumberMapTrivialDeltaRingHom_id (A : Type*) [CommRing A] [DeltaRing p A] :
    dualNumberMapTrivialDeltaRingHom (DeltaRingHom.id p A) =
      @DeltaRingHom.id p _ (DualNumber A) _ (dualNumberTrivial p A) := by
  let _ : DeltaRing p (DualNumber A) := dualNumberTrivial p A
  ext x <;> simp

/-- Composition functoriality of `DeltaRing.dualNumberMapTrivialDeltaRingHom`. -/
theorem dualNumberMapTrivialDeltaRingHom_comp {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
    (g : B →δ[p] C) (f : A →δ[p] B) :
    dualNumberMapTrivialDeltaRingHom (g.comp f) =
      @DeltaRingHom.comp p _ (DualNumber A) (DualNumber B) (DualNumber C) _ _ _
        (dualNumberTrivial p A) (dualNumberTrivial p B) (dualNumberTrivial p C)
        (dualNumberMapTrivialDeltaRingHom g) (dualNumberMapTrivialDeltaRingHom f) := by
  let _ : DeltaRing p (DualNumber A) := dualNumberTrivial p A
  let _ : DeltaRing p (DualNumber B) := dualNumberTrivial p B
  let _ : DeltaRing p (DualNumber C) := dualNumberTrivial p C
  ext x <;> simp

end DualNumberTrivial

section DualNumberParam

/-- Scalar-parameterized `δ`-ring structure on `DualNumber R` over an identity-Frobenius `δ`-ring
(`frobeniusLift p = RingHom.id R`), sending `a + b ε` to `δ(a) + (c - a ^ (p - 1)) b ε`. -/
@[instance_reducible]
def dualNumberParam (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [DeltaRing p R]
    (hφ : frobeniusLift p = RingHom.id R) (c : R) : DeltaRing p (DualNumber R) where
  delta' x := TrivSqZeroExt.inl (delta p x.fst) + TrivSqZeroExt.inr ((c - x.fst ^ (p - 1)) * x.snd)
  delta_zero' := by ext <;> simp
  delta_one' := by ext <;> simp
  delta_add' x y := by
    ext
    · simp [delta_add, carry_dualNumber_fst]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.fst_add, carry_dualNumber_snd]
      ring
  delta_mul' x y := by
    have ha : x.fst ^ p + (p : R) * delta p x.fst = x.fst := by
      simpa only [frobeniusLift_apply, RingHom.id_apply] using RingHom.congr_fun hφ x.fst
    have hb : y.fst ^ p + (p : R) * delta p y.fst = y.fst := by
      simpa only [frobeniusLift_apply, RingHom.id_apply] using RingHom.congr_fun hφ y.fst
    have hxp := pow_p_eq_mul_pow_sub_one (p := p) x.fst
    have hyp := pow_p_eq_mul_pow_sub_one (p := p) y.fst
    ext
    · simp [delta_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        DualNumber.snd_mul, TrivSqZeroExt.fst_pow, snd_pow_dualNumber, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, mul_pow]
      linear_combination -(c * y.snd) * ha - (c * x.snd) * hb +
        (y.fst ^ (p - 1) * y.snd) * hxp + (x.fst ^ (p - 1) * x.snd) * hyp

section ParamAPI

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [DeltaRing p R]

/-- Explicit coordinate formula for `DeltaRing.delta` on `DeltaRing.dualNumberParam p hφ c`. -/
theorem delta_dualNumberParam (hφ : frobeniusLift p = RingHom.id R) (c : R) (x : DualNumber R) :
    @delta p _ (DualNumber R) _ (dualNumberParam p hφ c) x =
      TrivSqZeroExt.inl (delta p x.fst) +
        TrivSqZeroExt.inr ((c - x.fst ^ (p - 1)) * x.snd) := rfl

/-- Scalar coordinate of `DeltaRing.delta` on `DeltaRing.dualNumberParam p hφ c`. -/
@[simp]
theorem delta_dualNumberParam_fst (hφ : frobeniusLift p = RingHom.id R) (c : R)
    (x : DualNumber R) :
    (@delta p _ (DualNumber R) _ (dualNumberParam p hφ c) x).fst = delta p x.fst :=
  add_zero (delta p x.fst)

/-- Infinitesimal coordinate of `DeltaRing.delta` on `DeltaRing.dualNumberParam p hφ c`. -/
@[simp]
theorem delta_dualNumberParam_snd (hφ : frobeniusLift p = RingHom.id R) (c : R)
    (x : DualNumber R) :
    (@delta p _ (DualNumber R) _ (dualNumberParam p hφ c) x).snd =
      (c - x.fst ^ (p - 1)) * x.snd :=
  zero_add ((c - x.fst ^ (p - 1)) * x.snd)

/-- On `DeltaRing.dualNumberParam p hφ c`, the Frobenius lift sends `a + b ε` to `a + p c b ε`. -/
theorem frobeniusLift_dualNumberParam (hφ : frobeniusLift p = RingHom.id R) (c : R)
    (x : DualNumber R) :
    @frobeniusLift p _ (DualNumber R) _ (dualNumberParam p hφ c) x =
      TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr ((p : R) * c * x.snd) := by
  have hx : x.fst ^ p + (p : R) * delta p x.fst = x.fst := by
    simpa only [frobeniusLift_apply, RingHom.id_apply] using RingHom.congr_fun hφ x.fst
  ext
  · simpa [frobeniusLift_apply] using hx
  · simp only [frobeniusLift_apply, TrivSqZeroExt.snd_add, snd_pow_dualNumber, DualNumber.snd_mul,
      TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, delta_dualNumberParam_snd, zero_mul,
      add_zero, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr]
    ring

/-- On `DeltaRing.dualNumberParam p hφ c`, `δ(ε) = TrivSqZeroExt.inr c`. -/
@[simp]
theorem delta_dualNumberParam_eps (hφ : frobeniusLift p = RingHom.id R) (c : R) :
    @delta p _ (DualNumber R) _ (dualNumberParam p hφ c) (DualNumber.eps : DualNumber R) =
      TrivSqZeroExt.inr c := by
  ext
  · simp
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]

/-- At `c = 0`, `DeltaRing.dualNumberParam` specializes to `DeltaRing.dualNumberTrivial`. -/
theorem dualNumberParam_zero_eq_dualNumberTrivial (hφ : frobeniusLift p = RingHom.id R) :
    dualNumberParam p hφ (0 : R) = dualNumberTrivial p R := by
  ext x
  · rfl
  · simp [delta_dualNumberParam_snd, delta_dualNumberTrivial_snd]

/-- Two `DeltaRing.dualNumberParam` structures coincide if and only if their parameters coincide. -/
@[simp, grind =]
theorem dualNumberParam_eq_iff (hφ : frobeniusLift p = RingHom.id R) (c₁ c₂ : R) :
    dualNumberParam p hφ c₁ = dualNumberParam p hφ c₂ ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have heps :
      @delta p _ (DualNumber R) _ (dualNumberParam p hφ c₁) DualNumber.eps =
        @delta p _ (DualNumber R) _ (dualNumberParam p hφ c₂) DualNumber.eps := by
    rw [h]
  rw [delta_dualNumberParam_eps, delta_dualNumberParam_eps] at heps
  exact TrivSqZeroExt.inr_injective heps

/-- Over a nontrivial identity-Frobenius `δ`-ring `R`, `c = 0` and `c = 1` yield distinct `δ`-ring
structures on `DualNumber R`. -/
theorem dualNumberParam_zero_ne_one [Nontrivial R] (hφ : frobeniusLift p = RingHom.id R) :
    dualNumberParam p hφ (0 : R) ≠ dualNumberParam p hφ (1 : R) := by
  rw [ne_eq, dualNumberParam_eq_iff]
  exact zero_ne_one

/-- Canonical scalar inclusion `R → DualNumber R` as a bundled `δ`-ring homomorphism into
`DeltaRing.dualNumberParam p hφ c`. -/
def dualNumberParamInlDeltaRingHom (hφ : frobeniusLift p = RingHom.id R) (c : R) :
    @DeltaRingHom p _ R (DualNumber R) _ _ inferInstance (dualNumberParam p hφ c) :=
  let _ : DeltaRing p (DualNumber R) := dualNumberParam p hφ c
  { toRingHom := TrivSqZeroExt.inlHom R R
    map_delta' := fun r ↦ by
      change TrivSqZeroExt.inl (delta p r) =
        @delta p _ (DualNumber R) _ (dualNumberParam p hφ c) (TrivSqZeroExt.inl r)
      ext <;> simp }

/-- Underlying function characterization of `DeltaRing.dualNumberParamInlDeltaRingHom`. -/
theorem dualNumberParamInlDeltaRingHom_def (hφ : frobeniusLift p = RingHom.id R) (c : R) :
    ⇑(dualNumberParamInlDeltaRingHom hφ c) = TrivSqZeroExt.inl := rfl

/-- Evaluation of `DeltaRing.dualNumberParamInlDeltaRingHom hφ c` at `r : R`. -/
@[simp, grind =]
theorem dualNumberParamInlDeltaRingHom_apply (hφ : frobeniusLift p = RingHom.id R) (c r : R) :
    dualNumberParamInlDeltaRingHom hφ c r = TrivSqZeroExt.inl r := rfl

/-- Scalar projection `DualNumber R → R` as a bundled `δ`-ring homomorphism out of
`DeltaRing.dualNumberParam p hφ c`. -/
def dualNumberParamFstDeltaRingHom (hφ : frobeniusLift p = RingHom.id R) (c : R) :
    @DeltaRingHom p _ (DualNumber R) R _ _ (dualNumberParam p hφ c) inferInstance :=
  let _ : DeltaRing p (DualNumber R) := dualNumberParam p hφ c
  { toRingHom := (TrivSqZeroExt.fstHom R R R).toRingHom
    map_delta' := fun x ↦ delta_dualNumberParam_fst hφ c x }

/-- Underlying function characterization of `DeltaRing.dualNumberParamFstDeltaRingHom`. -/
theorem dualNumberParamFstDeltaRingHom_def (hφ : frobeniusLift p = RingHom.id R) (c : R) :
    ⇑(dualNumberParamFstDeltaRingHom hφ c) = TrivSqZeroExt.fst := rfl

/-- Evaluation of `DeltaRing.dualNumberParamFstDeltaRingHom hφ c` at `x : DualNumber R`. -/
@[simp, grind =]
theorem dualNumberParamFstDeltaRingHom_apply (hφ : frobeniusLift p = RingHom.id R) (c : R)
    (x : DualNumber R) :
    dualNumberParamFstDeltaRingHom hφ c x = x.fst := rfl

/-- For all `k, c : R`, `DualNumber.scaleSndAlgHom k` upgrades to a bundled `δ`-ring endomorphism
of `DeltaRing.dualNumberParam p hφ c`. -/
def dualNumberParamScaleDeltaRingHom (hφ : frobeniusLift p = RingHom.id R) (c k : R) :
    @DeltaRingHom p _ (DualNumber R) (DualNumber R) _ _
      (dualNumberParam p hφ c) (dualNumberParam p hφ c) :=
  let _ : DeltaRing p (DualNumber R) := dualNumberParam p hφ c
  { toRingHom := (DualNumber.scaleSndAlgHom k).toRingHom
    map_delta' := fun x ↦ by
      change DualNumber.scaleSndAlgHom k (@delta p _ (DualNumber R) _ (dualNumberParam p hφ c) x) =
        @delta p _ (DualNumber R) _ (dualNumberParam p hφ c) (DualNumber.scaleSndAlgHom k x)
      ext
      · simp
      · simp; ring }

/-- Underlying function characterization of `DeltaRing.dualNumberParamScaleDeltaRingHom`. -/
theorem dualNumberParamScaleDeltaRingHom_def (hφ : frobeniusLift p = RingHom.id R) (c k : R) :
    ⇑(dualNumberParamScaleDeltaRingHom hφ c k) = DualNumber.scaleSndAlgHom k := rfl

/-- Evaluation of `DeltaRing.dualNumberParamScaleDeltaRingHom hφ c k` at `x : DualNumber R`. -/
@[simp, grind =]
theorem dualNumberParamScaleDeltaRingHom_apply (hφ : frobeniusLift p = RingHom.id R) (c k : R)
    (x : DualNumber R) :
    dualNumberParamScaleDeltaRingHom hφ c k x = DualNumber.scaleSndAlgHom k x := rfl

end ParamAPI

section IntTwoSpecializations

/-- Specialization of `DeltaRing.dualNumberParam` to `DualNumber ℤ` at `p = 2` and `c = 0`. -/
@[instance_reducible]
def dualNumberIntTwoZero : DeltaRing 2 (DualNumber ℤ) :=
  dualNumberParam 2 frobeniusLift_int 0

/-- Formula `δ(a + b ε) = ((a - a ^ 2) / 2) - a b ε` for `DeltaRing.dualNumberIntTwoZero`. -/
theorem delta_dualNumberIntTwoZero (x : DualNumber ℤ) :
    @delta 2 _ (DualNumber ℤ) _ dualNumberIntTwoZero x =
      TrivSqZeroExt.inl ((x.fst - x.fst ^ 2) / 2) + TrivSqZeroExt.inr (-x.fst * x.snd) := by
  rw [show dualNumberIntTwoZero = dualNumberParam 2 frobeniusLift_int 0 from rfl,
    delta_dualNumberParam, delta_int_def]
  ext <;> simp

/-- Frobenius lift `φ(a + b ε) = a` for `DeltaRing.dualNumberIntTwoZero`. -/
theorem frobeniusLift_dualNumberIntTwoZero (x : DualNumber ℤ) :
    @frobeniusLift 2 _ (DualNumber ℤ) _ dualNumberIntTwoZero x = TrivSqZeroExt.inl x.fst := by
  rw [show dualNumberIntTwoZero = dualNumberParam 2 frobeniusLift_int 0 from rfl,
    frobeniusLift_dualNumberParam]
  simp

/-- Non-vacuity evaluation `δ(1 + ε) = -ε ≠ 0` on `DeltaRing.dualNumberIntTwoZero`. -/
theorem delta_dualNumberIntTwoZero_one_add_eps :
    @delta 2 _ (DualNumber ℤ) _ dualNumberIntTwoZero (1 + DualNumber.eps) = -DualNumber.eps ∧
      (-DualNumber.eps : DualNumber ℤ) ≠ 0 := by
  refine ⟨?_, fun h ↦ by have hs := congrArg TrivSqZeroExt.snd h; simp at hs⟩
  rw [delta_dualNumberIntTwoZero]
  ext <;> simp

/-- Specialization of `DeltaRing.dualNumberParam` to `DualNumber ℤ` at `p = 2` and `c = 1`. -/
@[instance_reducible]
def dualNumberIntTwoOne : DeltaRing 2 (DualNumber ℤ) :=
  dualNumberParam 2 frobeniusLift_int 1

/-- Formula `δ(a + b ε) = ((a - a ^ 2) / 2) + (1 - a) b ε` for `DeltaRing.dualNumberIntTwoOne`. -/
theorem delta_dualNumberIntTwoOne (x : DualNumber ℤ) :
    @delta 2 _ (DualNumber ℤ) _ dualNumberIntTwoOne x =
      TrivSqZeroExt.inl ((x.fst - x.fst ^ 2) / 2) + TrivSqZeroExt.inr ((1 - x.fst) * x.snd) := by
  rw [show dualNumberIntTwoOne = dualNumberParam 2 frobeniusLift_int 1 from rfl,
    delta_dualNumberParam, delta_int_def]
  ext <;> simp

/-- Frobenius lift `φ(a + b ε) = a + 2 b ε` for `DeltaRing.dualNumberIntTwoOne`. -/
theorem frobeniusLift_dualNumberIntTwoOne (x : DualNumber ℤ) :
    @frobeniusLift 2 _ (DualNumber ℤ) _ dualNumberIntTwoOne x =
      TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (2 * x.snd) := by
  rw [show dualNumberIntTwoOne = dualNumberParam 2 frobeniusLift_int 1 from rfl,
    frobeniusLift_dualNumberParam]
  simp

/-- Non-vacuity evaluation `δ(ε) = ε ≠ 0` on `DeltaRing.dualNumberIntTwoOne`. -/
theorem delta_dualNumberIntTwoOne_eps :
    @delta 2 _ (DualNumber ℤ) _ dualNumberIntTwoOne DualNumber.eps = DualNumber.eps ∧
      (DualNumber.eps : DualNumber ℤ) ≠ 0 := by
  refine ⟨?_, fun h ↦ by have hs := congrArg TrivSqZeroExt.snd h; simp at hs⟩
  rw [delta_dualNumberIntTwoOne]
  ext <;> simp

/-- `DeltaRing.dualNumberIntTwoZero` and `DeltaRing.dualNumberIntTwoOne` are distinct. -/
theorem dualNumberIntTwoZero_ne_dualNumberIntTwoOne :
    dualNumberIntTwoZero ≠ dualNumberIntTwoOne :=
  dualNumberParam_zero_ne_one frobeniusLift_int

end IntTwoSpecializations

end DualNumberParam

section TorsionNonuniqueness

open scoped ZMod DeltaRing

private def intDualToZModHom (p : ℕ) [Fact p.Prime] :
    DualNumber ℤ →+* TrivSqZeroExt ℤ (ZMod p) where
  toFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd : ZMod p)
  map_one' := by ext <;> simp
  map_mul' z w := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        DualNumber.snd_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul, zsmul_eq_mul, Int.cast_add,
        Int.cast_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

private theorem intDualToZModHom_lift (p : ℕ) [Fact p.Prime] (x : TrivSqZeroExt ℤ (ZMod p)) :
    intDualToZModHom p
        (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd.val : ℤ) : DualNumber ℤ) =
      x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext
  · simp [intDualToZModHom]
  · simp only [intDualToZModHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem intDualToZModHom_delta (p : ℕ) [Fact p.Prime] (u : ZMod p) (z : DualNumber ℤ) :
    intDualToZModHom p
        (@delta p _ (DualNumber ℤ) _ (dualNumberParam p frobeniusLift_int (u.val : ℤ)) z) =
      TrivSqZeroExt.inl (delta p (intDualToZModHom p z).fst) +
        TrivSqZeroExt.inr ((u - ((intDualToZModHom p z).fst : ZMod p) ^ (p - 1)) *
          (intDualToZModHom p z).snd) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext
  · simp [intDualToZModHom, delta_dualNumberParam_fst]
  · simp only [intDualToZModHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      delta_dualNumberParam_snd, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val]

/-- `ZMod p`-parameterized family of `δ`-ring structures on `TrivSqZeroExt ℤ (ZMod p)` at a prime
`p`, sending `a + b ε` to `δ(a) + (u - (a : ZMod p) ^ (p - 1)) b ε`. -/
@[instance_reducible]
def trivSqZeroExtIntZMod (p : ℕ) [Fact p.Prime] (u : ZMod p) :
    DeltaRing p (TrivSqZeroExt ℤ (ZMod p)) where
  delta' x :=
    TrivSqZeroExt.inl (delta p x.fst) +
      TrivSqZeroExt.inr ((u - (x.fst : ZMod p) ^ (p - 1)) * x.snd)
  delta_zero' := by ext <;> simp
  delta_one' := by ext <;> simp
  delta_add' x y := by
    let zx : DualNumber ℤ := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd.val : ℤ)
    let zy : DualNumber ℤ := TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr (y.snd.val : ℤ)
    have hx : intDualToZModHom p zx = x := intDualToZModHom_lift p x
    have hy : intDualToZModHom p zy = y := intDualToZModHom_lift p y
    let instZ : DeltaRing p (DualNumber ℤ) := dualNumberParam p frobeniusLift_int (u.val : ℤ)
    have hadd := congrArg (intDualToZModHom p) (@delta_add p _ (DualNumber ℤ) _ instZ zx zy)
    rw [map_sub, map_add, map_carry, intDualToZModHom_delta, intDualToZModHom_delta,
      intDualToZModHom_delta, map_add, hx, hy] at hadd
    exact hadd
  delta_mul' x y := by
    let zx : DualNumber ℤ := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd.val : ℤ)
    let zy : DualNumber ℤ := TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr (y.snd.val : ℤ)
    have hx : intDualToZModHom p zx = x := intDualToZModHom_lift p x
    have hy : intDualToZModHom p zy = y := intDualToZModHom_lift p y
    let instZ : DeltaRing p (DualNumber ℤ) := dualNumberParam p frobeniusLift_int (u.val : ℤ)
    have hmul := congrArg (intDualToZModHom p) (@delta_mul p _ (DualNumber ℤ) _ instZ zx zy)
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast,
      intDualToZModHom_delta, intDualToZModHom_delta, intDualToZModHom_delta, map_mul,
      hx, hy] at hmul
    exact hmul

/-- Explicit coordinate formula for `DeltaRing.delta` on `DeltaRing.trivSqZeroExtIntZMod p u`. -/
theorem delta_trivSqZeroExtIntZMod (p : ℕ) [Fact p.Prime] (u : ZMod p)
    (x : TrivSqZeroExt ℤ (ZMod p)) :
    @delta p _ (TrivSqZeroExt ℤ (ZMod p)) _ (trivSqZeroExtIntZMod p u) x =
      TrivSqZeroExt.inl (delta p x.fst) +
        TrivSqZeroExt.inr ((u - (x.fst : ZMod p) ^ (p - 1)) * x.snd) := rfl

/-- Evaluation of `DeltaRing.delta` at the square-zero generator `inr 1` in
`DeltaRing.trivSqZeroExtIntZMod p u` equals `inr u`. -/
@[simp]
theorem delta_trivSqZeroExtIntZMod_inr_one (p : ℕ) [Fact p.Prime] (u : ZMod p) :
    @delta p _ (TrivSqZeroExt ℤ (ZMod p)) _ (trivSqZeroExtIntZMod p u)
        (TrivSqZeroExt.inr (1 : ZMod p)) =
      TrivSqZeroExt.inr u := by
  ext
  · simp [delta_trivSqZeroExtIntZMod]
  · simp [delta_trivSqZeroExtIntZMod,
      zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]

/-- Every `DeltaRing.trivSqZeroExtIntZMod p u` induces the identical Frobenius lift
`a + b ε ↦ a`, independent of `u : ZMod p`. -/
theorem frobeniusLift_trivSqZeroExtIntZMod (p : ℕ) [Fact p.Prime] (u : ZMod p)
    (x : TrivSqZeroExt ℤ (ZMod p)) :
    @frobeniusLift p _ (TrivSqZeroExt ℤ (ZMod p)) _ (trivSqZeroExtIntZMod p u) x =
      TrivSqZeroExt.inl x.fst := by
  let _ : DeltaRing p (TrivSqZeroExt ℤ (ZMod p)) := trivSqZeroExtIntZMod p u
  have hx : x.fst ^ p + (p : ℤ) * delta p x.fst = x.fst := by
    simpa only [frobeniusLift_apply, RingHom.id_apply] using
      RingHom.congr_fun (frobeniusLift_int (p := p)) x.fst
  ext
  · simpa [frobeniusLift_apply, delta_trivSqZeroExtIntZMod] using hx
  · simp [frobeniusLift_apply, nsmul_eq_mul, zsmul_eq_mul]

/-- Two `DeltaRing.trivSqZeroExtIntZMod` structures coincide if and only if their parameters in
`ZMod p` coincide. -/
@[simp, grind =]
theorem trivSqZeroExtIntZMod_eq_iff {p : ℕ} [Fact p.Prime] (u₁ u₂ : ZMod p) :
    trivSqZeroExtIntZMod p u₁ = trivSqZeroExtIntZMod p u₂ ↔ u₁ = u₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hinr :
      @delta p _ (TrivSqZeroExt ℤ (ZMod p)) _ (trivSqZeroExtIntZMod p u₁)
          (TrivSqZeroExt.inr 1) =
        @delta p _ (TrivSqZeroExt ℤ (ZMod p)) _ (trivSqZeroExtIntZMod p u₂)
          (TrivSqZeroExt.inr 1) := by
    rw [h]
  rw [delta_trivSqZeroExtIntZMod_inr_one, delta_trivSqZeroExtIntZMod_inr_one] at hinr
  exact TrivSqZeroExt.inr_injective hinr

/-- In the presence of `p`-torsion, a `δ`-ring structure is not determined by its Frobenius lift:
`TrivSqZeroExt ℤ (ZMod p)` is nontrivial and carries distinct `DeltaRing p` structures (`u = 0`
and `u = 1`) with identical `DeltaRing.frobeniusLift`. -/
theorem exists_ne_deltaRing_eq_frobeniusLift (p : ℕ) [Fact p.Prime] :
    Nontrivial (TrivSqZeroExt ℤ (ZMod p)) ∧
      ∃ inst₁ inst₂ : DeltaRing p (TrivSqZeroExt ℤ (ZMod p)),
        inst₁ ≠ inst₂ ∧
          @frobeniusLift p _ (TrivSqZeroExt ℤ (ZMod p)) _ inst₁ =
            @frobeniusLift p _ (TrivSqZeroExt ℤ (ZMod p)) _ inst₂ := by
  refine ⟨inferInstance, trivSqZeroExtIntZMod p 0, trivSqZeroExtIntZMod p 1, ?_,
    RingHom.ext fun x ↦ ?_⟩
  · rw [ne_eq, trivSqZeroExtIntZMod_eq_iff]
    exact zero_ne_one
  · rw [frobeniusLift_trivSqZeroExtIntZMod, frobeniusLift_trivSqZeroExtIntZMod]

end TorsionNonuniqueness

end DeltaRing
