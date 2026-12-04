module

public import PaperLib.Algebra.ClusterScattering.TropicalSeed
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Hom

/-!
# Tropical Coefficient Semifields, Normalized Ratios, and Fomin–Zelevinsky $Y$-Seed Dynamics

This module develops the coefficient-semifield and $Y$-seed foundations of Fomin–Zelevinsky cluster
algebras on top of `TauCeti.CoefficientSemifield`, `TauCeti.CoefficientSemifieldHom`,
`TauCeti.matrixMutation`, and `PaperLib.Algebra.ClusterScattering.TropicalSeed`:

1. **Tropical integer semifields (`TauCeti.TropicalInt`, `TauCeti.TropicalIntVec`)**: the
   multiplicative copy of `ℤ` equipped with `min` as auxiliary addition `+`, the identity
   `1 + ofAdd m = ofAdd (- (-m)⁺)`, the unconditional multiplicative universal equivalence
   `TropicalInt.liftMonoidHom : G ≃ (TropicalInt →* G)`, and the sharp characterization
   `TropicalInt.liftHom` / `TropicalInt.exists_hom_iff` of `CoefficientSemifieldHom`s out of
   `TropicalInt`.
2. **Normalized coefficient ratios (`TauCeti.CoefficientSemifield.posNormRatio`,
   `TauCeti.CoefficientSemifield.negNormRatio`)**: $\pi_+(y) = y / (1 + y)$ and
   $\pi_-(y) = (1 + y)^{-1}$ in any `CoefficientSemifield`, satisfying $\pi_+(y) + \pi_-(y) = 1$,
   $\pi_\pm(y^{-1}) = \pi_\mp(y)$, $\pi_+(y) / \pi_-(y) = y$, and `CoefficientSemifieldHom`
   equivariance.
3. **Vector monomials (`TauCeti.coeffVecProd`, `TauCeti.coeffPosProd`, `TauCeti.coeffNegProd`)**:
   finite products $y^v = \prod_i y_i^{v_i}$, $y^{[v]_+}$, and $y^{[-v]_+}$ in `P`, with
   $y^{[v]_+} / y^{[-v]_+} = y^v$ and homomorphism equivariance.
4. **Fomin–Zelevinsky $Y$-seeds (`TauCeti.yTupleMutation`, `TauCeti.YSeed`)**: $Y$-tuple and
   bundled $Y$-seed mutation, unconditional involutivity $\mu_k(\mu_k(y, B)) = (y, B)$, word
   mutation `YSeed.mutateWord`, equivariance under `CoefficientSemifieldHom`, and the tropical
   specialization bridge to `TauCeti.cMatrixMutation` and `TauCeti.ySeedAtWord`.

## Main declarations

- `TauCeti.TropicalInt`, `TauCeti.TropicalInt.ofAdd`, `TauCeti.TropicalInt.toAdd`,
  `TauCeti.TropicalInt.one_add_ofAdd`, `TauCeti.TropicalInt.liftMonoidHom`,
  `TauCeti.TropicalInt.liftHom`, `TauCeti.TropicalInt.powHom`, `TauCeti.TropicalIntVec`
- `TauCeti.CoefficientSemifield.posNormRatio`, `TauCeti.CoefficientSemifield.negNormRatio`,
  `TauCeti.CoefficientSemifield.posNormRatio_add_negNormRatio`,
  `TauCeti.CoefficientSemifield.one_add_inv`, `TauCeti.CoefficientSemifield.posNormRatio_inv`,
  `TauCeti.CoefficientSemifield.negNormRatio_inv`,
  `TauCeti.CoefficientSemifield.posNormRatio_div_negNormRatio`
- `TauCeti.coeffVecProd`, `TauCeti.coeffPosProd`, `TauCeti.coeffNegProd`,
  `TauCeti.coeffPosProd_div_coeffNegProd`
- `TauCeti.yTupleMutation`, `TauCeti.yTupleMutation_yTupleMutation`,
  `TauCeti.YSeed`, `TauCeti.YSeed.mutate`, `TauCeti.YSeed.mutate_mutate`,
  `TauCeti.YSeed.mutateWord`, `TauCeti.YSeed.map`, `TauCeti.YSeed.map_mutate`,
  `TauCeti.YSeed.map_mutateWord`
- `TauCeti.tropicalCMatrix`, `TauCeti.tropicalInitialYSeed`,
  `TauCeti.tropicalCMatrix_yTupleMutation_apply`,
  `TauCeti.tropicalCMatrix_yTupleMutation_eq_cMatrixMutation`,
  `TauCeti.tropicalCMatrix_mutateWord_eq_ySeedAtWord`

## Source correspondence

- `subsec:ca-semifield-yseed`: `TauCeti.TropicalInt`, `TauCeti.TropicalIntVec`,
  `TauCeti.CoefficientSemifield.posNormRatio`, `TauCeti.CoefficientSemifield.negNormRatio`,
  `TauCeti.coeffVecProd`, `TauCeti.coeffPosProd`, `TauCeti.coeffNegProd`,
  `TauCeti.yTupleMutation`, `TauCeti.YSeed`.
- `def:ca-tropical-and-yseed`: `TauCeti.TropicalInt`, `TauCeti.TropicalInt.ofAdd`,
  `TauCeti.TropicalIntVec`, `TauCeti.CoefficientSemifield.posNormRatio`,
  `TauCeti.CoefficientSemifield.negNormRatio`, `TauCeti.coeffVecProd`, `TauCeti.coeffPosProd`,
  `TauCeti.coeffNegProd`, `TauCeti.yTupleMutation`, `TauCeti.YSeed`, `TauCeti.YSeed.mutate`,
  `TauCeti.YSeed.mutateWord`.
- `prop:ca-yseed-involutivity`: `TauCeti.TropicalInt.instCoefficientSemifield`,
  `TauCeti.TropicalInt.one_add_ofAdd`, `TauCeti.TropicalInt.liftMonoidHom`,
  `TauCeti.TropicalInt.liftHom`, `TauCeti.CoefficientSemifield.posNormRatio_add_negNormRatio`,
  `TauCeti.CoefficientSemifield.one_add_inv`, `TauCeti.CoefficientSemifield.posNormRatio_inv`,
  `TauCeti.CoefficientSemifield.negNormRatio_inv`,
  `TauCeti.CoefficientSemifield.posNormRatio_div_negNormRatio`,
  `TauCeti.coeffPosProd_div_coeffNegProd`,
  `TauCeti.coeffPosProd_inv`, `TauCeti.coeffNegProd_neg`, `TauCeti.yTupleMutation_yTupleMutation`,
  `TauCeti.YSeed.mutate_mutate`, `TauCeti.YSeed.map_mutate`, `TauCeti.YSeed.map_mutateWord`.
- `rem:ca-tropical-and-markov-infinity`: `TauCeti.tropicalCMatrix`,
  `TauCeti.tropicalInitialYSeed`, `TauCeti.tropicalCMatrix_yTupleMutation_apply`,
  `TauCeti.tropicalCMatrix_yTupleMutation_eq_cMatrixMutation`,
  `TauCeti.tropicalCMatrix_mutateWord_eq_ySeedAtWord`.
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Tropical Integer Coefficient Semifields -/

/-- The tropical integer coefficient semifield `Trop(ℤ)`: the multiplicative copy of `(ℤ, +, 0, -)`
equipped with `min` as its auxiliary addition `+`. -/
@[ext]
structure TropicalInt where
  /-- The underlying integer exponent of an element of `Trop(ℤ)`. -/
  val : ℤ
  deriving DecidableEq

namespace TropicalInt

/-- Equivalence identifying `(ℤ, +)` with the underlying carrier of `Trop(ℤ)`. -/
def ofAdd : ℤ ≃ TropicalInt where
  toFun m := ⟨m⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence extracting the underlying integer exponent from `Trop(ℤ)`. -/
def toAdd : TropicalInt ≃ ℤ := ofAdd.symm

/-- Definitional unfolding of `TropicalInt.ofAdd`. -/
theorem ofAdd_def (m : ℤ) : ofAdd m = ⟨m⟩ := rfl

/-- Extracting the integer exponent of `ofAdd m` returns `m`. -/
@[simp, grind =] theorem val_ofAdd (m : ℤ) : (ofAdd m).val = m := rfl

/-- Wrapping the underlying exponent `a.val` via `ofAdd` recovers `a`. -/
@[simp, grind =] theorem ofAdd_val (a : TropicalInt) : ofAdd a.val = a := rfl

/-- Applying `toAdd` returns the underlying integer exponent `a.val`. -/
@[simp, grind =] theorem toAdd_apply (a : TropicalInt) : toAdd a = a.val := rfl

/-- Applying `ofAdd.symm` returns the underlying integer exponent `a.val`. -/
@[simp, grind =] theorem ofAdd_symm_apply (a : TropicalInt) : ofAdd.symm a = a.val := rfl

/-- Applying `toAdd.symm` wraps an integer exponent via `ofAdd`. -/
@[simp, grind =] theorem toAdd_symm_apply (m : ℤ) : toAdd.symm m = ofAdd m := rfl

/-- `TropicalInt` is a nontrivial type (`ofAdd 0 ≠ ofAdd 1`). -/
instance instNontrivial : Nontrivial TropicalInt where
  exists_pair_ne := ⟨ofAdd 0, ofAdd 1, fun h ↦ by
    have hval : (0 : ℤ) = 1 := congr_arg val h
    omega⟩

/-- The coefficient semifield structure on `TropicalInt`, with group multiplication given by integer
addition and auxiliary semifield addition given by `min`. -/
instance instCoefficientSemifield : CoefficientSemifield TropicalInt where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  inv a := ⟨-a.val⟩
  div a b := ⟨a.val - b.val⟩
  npow n a := ⟨(n : ℤ) * a.val⟩
  zpow n a := ⟨n * a.val⟩
  mul_assoc a b c := TropicalInt.ext (add_assoc a.val b.val c.val)
  one_mul a := TropicalInt.ext (zero_add a.val)
  mul_one a := TropicalInt.ext (add_zero a.val)
  npow_zero a := TropicalInt.ext (zero_mul a.val)
  npow_succ n a := TropicalInt.ext (by
    change ((n + 1 : ℕ) : ℤ) * a.val = (n : ℤ) * a.val + a.val
    push_cast; ring)
  zpow_zero' a := TropicalInt.ext (zero_mul a.val)
  zpow_succ' n a := TropicalInt.ext (by
    change ((n + 1 : ℕ) : ℤ) * a.val = ((n : ℕ) : ℤ) * a.val + a.val
    push_cast; ring)
  zpow_neg' n a := TropicalInt.ext (by
    change Int.negSucc n * a.val = -(((n + 1 : ℕ) : ℤ) * a.val)
    rw [Int.negSucc_eq]; push_cast; ring)
  div_eq_mul_inv a b := TropicalInt.ext (sub_eq_add_neg a.val b.val)
  inv_mul_cancel a := TropicalInt.ext (neg_add_cancel a.val)
  mul_comm a b := TropicalInt.ext (add_comm a.val b.val)
  add a b := ⟨min a.val b.val⟩
  add_assoc a b c := TropicalInt.ext (min_assoc a.val b.val c.val)
  add_comm a b := TropicalInt.ext (min_comm a.val b.val)
  left_distrib a b c := TropicalInt.ext (by
    change a.val + min b.val c.val = min (a.val + b.val) (a.val + c.val)
    omega)
  right_distrib a b c := TropicalInt.ext (by
    change min a.val b.val + c.val = min (a.val + c.val) (b.val + c.val)
    omega)

/-- The multiplicative identity `1 : TropicalInt` has exponent `0`. -/
@[simp, grind =] theorem val_one : (1 : TropicalInt).val = 0 := rfl

/-- The exponent of a product in `TropicalInt` is the sum of exponents. -/
@[simp, grind =] theorem val_mul (a b : TropicalInt) : (a * b).val = a.val + b.val := rfl

/-- The exponent of a multiplicative inverse in `TropicalInt` is the negated exponent. -/
@[simp, grind =] theorem val_inv (a : TropicalInt) : a⁻¹.val = -a.val := rfl

/-- The exponent of a quotient in `TropicalInt` is the difference of exponents. -/
@[simp, grind =] theorem val_div (a b : TropicalInt) : (a / b).val = a.val - b.val := rfl

/-- The exponent of a natural power `a ^ n` in `TropicalInt` is `(n : ℤ) * a.val`. -/
@[simp, grind =] theorem val_pow (a : TropicalInt) (n : ℕ) : (a ^ n).val = (n : ℤ) * a.val := rfl

/-- The exponent of an integer power `a ^ n` in `TropicalInt` is `n * a.val`. -/
@[simp, grind =] theorem val_zpow (a : TropicalInt) (n : ℤ) : (a ^ n).val = n * a.val := rfl

/-- The exponent of a tropical auxiliary sum `a + b` is `min a.val b.val`. -/
@[simp, grind =] theorem val_add (a b : TropicalInt) : (a + b).val = min a.val b.val := rfl

/-- `ofAdd 0` is the multiplicative identity `1` of `TropicalInt`. -/
@[simp, grind =] theorem ofAdd_zero : ofAdd 0 = 1 := rfl

/-- `ofAdd` sends integer addition to multiplication in `TropicalInt`. -/
@[simp, grind =]
theorem ofAdd_add (m n : ℤ) : ofAdd (m + n) = ofAdd m * ofAdd n := rfl

/-- `ofAdd` sends integer negation to multiplicative inversion in `TropicalInt`. -/
@[simp, grind =]
theorem ofAdd_neg (m : ℤ) : ofAdd (-m) = (ofAdd m)⁻¹ := rfl

/-- `ofAdd` sends integer subtraction to division in `TropicalInt`. -/
@[simp, grind =]
theorem ofAdd_sub (m n : ℤ) : ofAdd (m - n) = ofAdd m / ofAdd n := rfl

/-- Raising `ofAdd m` to a natural power `n` scales its exponent by `(n : ℤ)`. -/
@[simp, grind =]
theorem ofAdd_pow (m : ℤ) (n : ℕ) : (ofAdd m) ^ n = ofAdd ((n : ℤ) * m) := rfl

/-- Raising `ofAdd m` to an integer power `n` scales its exponent by `n`. -/
@[simp, grind =]
theorem ofAdd_zpow (m n : ℤ) : (ofAdd m) ^ n = ofAdd (n * m) := rfl

/-- Tropical addition of two `ofAdd` elements takes the minimum of their integer exponents. -/
theorem ofAdd_min (m n : ℤ) : ofAdd (min m n) = ofAdd m + ofAdd n := rfl

/-- Every element `ofAdd m` of `Trop(ℤ)` is the `m`-th integer power of the generator `ofAdd 1`. -/
theorem ofAdd_eq_zpow_one (m : ℤ) : ofAdd m = (ofAdd 1) ^ m := by
  ext
  simp

/-- Tropical auxiliary addition with the multiplicative identity `1 = ofAdd 0` extracts the
negated negative part: `1 + ofAdd m = ofAdd (- (-m)⁺)`. -/
theorem one_add_ofAdd (m : ℤ) : (1 : TropicalInt) + ofAdd m = ofAdd (- (-m)⁺) := by
  ext
  rcases le_total 0 m with hm | hm
  · have hnp : (-m)⁺ = 0 := posPart_eq_zero.mpr (by omega)
    simp [hnp, min_eq_left hm]
  · have hnp : (-m)⁺ = -m := posPart_eq_self.mpr (by omega)
    simp [hnp, min_eq_right hm]

section Universal

/-- Multiplicative universal property of `TropicalInt`: evaluating at `ofAdd 1` identifies
multiplicative group homomorphisms `TropicalInt →* G` with elements of `G`. -/
def liftMonoidHom {G : Type*} [Group G] : G ≃ (TropicalInt →* G) where
  toFun g :=
    { toFun := fun a ↦ g ^ a.val
      map_one' := zpow_zero g
      map_mul' := fun a b ↦ zpow_add g a.val b.val }
  invFun f := f (ofAdd 1)
  left_inv g := zpow_one g
  right_inv f := MonoidHom.ext fun a ↦ by
    change (f (ofAdd 1)) ^ a.val = f a
    rw [← map_zpow, ← ofAdd_eq_zpow_one, ofAdd_val]

/-- Evaluation formula for `TropicalInt.liftMonoidHom`: `(liftMonoidHom g) a = g ^ a.val`. -/
@[simp, grind =]
theorem liftMonoidHom_apply {G : Type*} [Group G] (g : G) (a : TropicalInt) :
    liftMonoidHom g a = g ^ a.val := rfl

/-- Inverse of `TropicalInt.liftMonoidHom` evaluates a monoid homomorphism at `ofAdd 1`. -/
@[simp, grind =]
theorem liftMonoidHom_symm_apply {G : Type*} [Group G] (f : TropicalInt →* G) :
    liftMonoidHom.symm f = f (ofAdd 1) := rfl

/-- Two coefficient semifield homomorphisms out of `TropicalInt` agree iff they agree on the
multiplicative generator `ofAdd 1`. -/
theorem hom_ext {P : Type*} [CoefficientSemifield P]
    {f g : CoefficientSemifieldHom TropicalInt P} (h : f (ofAdd 1) = g (ofAdd 1)) : f = g := by
  ext a
  have ha : a = (ofAdd 1) ^ a.val := by rw [← ofAdd_eq_zpow_one, ofAdd_val]
  rw [ha, map_zpow, map_zpow, h]

/-- Universal coefficient semifield homomorphism `TropicalInt → P` sending `ofAdd m ↦ p ^ m` for
any element `p : P` satisfying `∀ n : ℕ, 1 + p ^ n = 1`. -/
def liftHom {P : Type*} [CoefficientSemifield P] (p : P) (hp : ∀ n : ℕ, 1 + p ^ n = 1) :
    CoefficientSemifieldHom TropicalInt P where
  toMonoidHom := liftMonoidHom p
  map_add' a b := by
    change p ^ min a.val b.val = p ^ a.val + p ^ b.val
    rcases le_total a.val b.val with hab | hab
    · have hb : b.val = a.val + ((b.val - a.val).toNat : ℤ) := by omega
      rw [min_eq_left hab, hb, zpow_add, zpow_natCast]
      symm
      calc p ^ a.val + p ^ a.val * p ^ (b.val - a.val).toNat
          = p ^ a.val * 1 + p ^ a.val * p ^ (b.val - a.val).toNat := by rw [mul_one]
        _ = p ^ a.val * (1 + p ^ (b.val - a.val).toNat) := by rw [← mul_add]
        _ = p ^ a.val := by rw [hp, mul_one]
    · have ha : a.val = b.val + ((a.val - b.val).toNat : ℤ) := by omega
      rw [min_eq_right hab, add_comm, ha, zpow_add, zpow_natCast]
      symm
      calc p ^ b.val + p ^ b.val * p ^ (a.val - b.val).toNat
          = p ^ b.val * 1 + p ^ b.val * p ^ (a.val - b.val).toNat := by rw [mul_one]
        _ = p ^ b.val * (1 + p ^ (a.val - b.val).toNat) := by rw [← mul_add]
        _ = p ^ b.val := by rw [hp, mul_one]

/-- Evaluation formula for `TropicalInt.liftHom`: `(liftHom p hp) a = p ^ a.val`. -/
@[simp, grind =]
theorem liftHom_apply {P : Type*} [CoefficientSemifield P] (p : P) (hp : ∀ n : ℕ, 1 + p ^ n = 1)
    (a : TropicalInt) : liftHom p hp a = p ^ a.val := rfl

/-- Sharp existence criterion for coefficient semifield homomorphisms out of `TropicalInt`: an
element `p : P` is the image of `ofAdd 1` under a `CoefficientSemifieldHom TropicalInt P` if and
only if `1 + p ^ n = 1` for every `n : ℕ`. -/
theorem exists_hom_iff {P : Type*} [CoefficientSemifield P] (p : P) :
    (∃ f : CoefficientSemifieldHom TropicalInt P, f (ofAdd 1) = p) ↔ ∀ n : ℕ, 1 + p ^ n = 1 := by
  refine ⟨?_, fun hp ↦ ⟨liftHom p hp, by simp⟩⟩
  rintro ⟨f, rfl⟩ n
  have hmin : (1 : TropicalInt) + (ofAdd 1) ^ n = 1 := by
    ext
    simp
  calc 1 + f (ofAdd 1) ^ n
      = f 1 + f ((ofAdd 1) ^ n) := by rw [map_one f, map_pow f]
    _ = f (1 + (ofAdd 1) ^ n) := (map_add f _ _).symm
    _ = 1 := by rw [hmin, map_one f]

/-- Every nonnegative integer dilation `a ↦ a ^ n` (`n : ℕ`) is a coefficient semifield
endomorphism of `TropicalInt`. -/
def powHom (n : ℕ) : CoefficientSemifieldHom TropicalInt TropicalInt :=
  liftHom (ofAdd (n : ℤ)) fun k ↦ by
    ext
    simp only [val_add, val_one, val_pow, val_ofAdd]
    exact min_eq_left (by positivity)

/-- Evaluation formula for `TropicalInt.powHom`: `powHom n a = a ^ n`. -/
@[simp, grind =]
theorem powHom_apply (n : ℕ) (a : TropicalInt) : powHom n a = a ^ n := by
  ext
  simp [powHom, mul_comm]

/-- Nontrivial negative witness on `TropicalInt`: multiplicative inversion `a ↦ a⁻¹` does not
preserve tropical auxiliary addition (`ofAdd (-1)` violates `1 + p ^ 1 = 1`). -/
theorem not_exists_hom_ofAdd_neg_one :
    ¬ ∃ f : CoefficientSemifieldHom TropicalInt TropicalInt, f (ofAdd 1) = ofAdd (-1) := by
  rw [exists_hom_iff]
  intro h
  have h1 := congr_arg val (h 1)
  simp at h1

end Universal

end TropicalInt

/-- The `J`-indexed tropical coefficient semifield `Trop(ℤ)^J`, equipped with componentwise
multiplication and componentwise `min` addition via `CoefficientSemifield.instPi`. -/
abbrev TropicalIntVec (J : Type*) : Type _ := J → TropicalInt

/-! ### 2. Normalized Coefficient Ratios -/

namespace CoefficientSemifield

variable {P Q : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]

/-- The positive normalized coefficient ratio $\pi_+(y) = y / (1 + y)$ in a coefficient
semifield. -/
def posNormRatio (y : P) : P := y / (1 + y)

/-- The negative normalized coefficient ratio $\pi_-(y) = (1 + y)^{-1}$ in a coefficient
semifield. -/
def negNormRatio (y : P) : P := (1 + y)⁻¹

/-- Definitional unfolding of `CoefficientSemifield.posNormRatio`. -/
theorem posNormRatio_def (y : P) : posNormRatio y = y / (1 + y) := rfl

/-- Definitional unfolding of `CoefficientSemifield.negNormRatio`. -/
theorem negNormRatio_def (y : P) : negNormRatio y = (1 + y)⁻¹ := rfl

/-- In any coefficient semifield, `1 + y⁻¹ = y⁻¹ * (1 + y)`. -/
theorem one_add_inv (y : P) : 1 + y⁻¹ = y⁻¹ * (1 + y) := by
  rw [mul_add, mul_one, inv_mul_cancel, add_comm]

/-- The positive and negative normalized ratios sum to `1`: $\pi_+(y) + \pi_-(y) = 1$. -/
@[simp, grind =]
theorem posNormRatio_add_negNormRatio (y : P) : posNormRatio y + negNormRatio y = 1 := by
  rw [posNormRatio_def, negNormRatio_def, div_eq_mul_inv]
  calc y * (1 + y)⁻¹ + (1 + y)⁻¹
      = y * (1 + y)⁻¹ + 1 * (1 + y)⁻¹ := by rw [one_mul]
    _ = (y + 1) * (1 + y)⁻¹ := (add_mul y 1 (1 + y)⁻¹).symm
    _ = (1 + y) * (1 + y)⁻¹ := by rw [add_comm y 1]
    _ = 1 := mul_inv_cancel (1 + y)

/-- Inverting `y` swaps the negative normalized ratio to the positive normalized ratio:
$\pi_-(y^{-1}) = \pi_+(y)$. -/
@[simp, grind =]
theorem negNormRatio_inv (y : P) : negNormRatio y⁻¹ = posNormRatio y := by
  rw [negNormRatio_def, one_add_inv, mul_inv, inv_inv, posNormRatio_def, div_eq_mul_inv]

/-- Inverting `y` swaps the positive normalized ratio to the negative normalized ratio:
$\pi_+(y^{-1}) = \pi_-(y)$. -/
@[simp, grind =]
theorem posNormRatio_inv (y : P) : posNormRatio y⁻¹ = negNormRatio y := by
  calc posNormRatio y⁻¹
      = y⁻¹ * negNormRatio y⁻¹ := by rw [posNormRatio_def, negNormRatio_def, div_eq_mul_inv]
    _ = y⁻¹ * posNormRatio y := by rw [negNormRatio_inv]
    _ = y⁻¹ * (y * (1 + y)⁻¹) := by rw [posNormRatio_def, div_eq_mul_inv]
    _ = (1 + y)⁻¹ := inv_mul_cancel_left y (1 + y)⁻¹
    _ = negNormRatio y := rfl

/-- Dividing the positive normalized ratio by the negative normalized ratio recovers `y`:
$\pi_+(y) / \pi_-(y) = y$. -/
@[simp, grind =]
theorem posNormRatio_div_negNormRatio (y : P) : posNormRatio y / negNormRatio y = y := by
  rw [posNormRatio_def, negNormRatio_def, div_inv_eq_mul, div_mul_cancel]

/-- Every coefficient semifield homomorphism preserves `posNormRatio`. -/
@[simp, grind =]
theorem map_posNormRatio (f : CoefficientSemifieldHom P Q) (y : P) :
    f (posNormRatio y) = posNormRatio (f y) := by
  rw [posNormRatio_def, posNormRatio_def, map_div, map_add, map_one]

/-- Every coefficient semifield homomorphism preserves `negNormRatio`. -/
@[simp, grind =]
theorem map_negNormRatio (f : CoefficientSemifieldHom P Q) (y : P) :
    f (negNormRatio y) = negNormRatio (f y) := by
  rw [negNormRatio_def, negNormRatio_def, map_inv, map_add, map_one]

end CoefficientSemifield

/-! ### 3. Vector Monomials in a Coefficient Semifield -/

section CoeffMonomials

variable {K P Q : Type*} [Fintype K] [CoefficientSemifield P] [CoefficientSemifield Q]

/-- Vector-monomial evaluation $y^v = \prod_{i \in K} y_i^{v_i}$ in a coefficient semifield `P`. -/
def coeffVecProd (y : K → P) (v : K → ℤ) : P :=
  ∏ i : K, y i ^ v i

/-- Positive-part vector monomial $y^{[v]_+} = \prod_{i \in K} y_i^{[v_i]_+}$ in `P`. -/
def coeffPosProd (y : K → P) (v : K → ℤ) : P :=
  ∏ i : K, y i ^ ((v i)⁺ : ℤ)

/-- Negative-part vector monomial $y^{[-v]_+} = \prod_{i \in K} y_i^{[-v_i]_+}$ in `P`. -/
def coeffNegProd (y : K → P) (v : K → ℤ) : P :=
  ∏ i : K, y i ^ ((v i)⁻ : ℤ)

/-- Definitional unfolding of `coeffVecProd`. -/
theorem coeffVecProd_def (y : K → P) (v : K → ℤ) :
    coeffVecProd y v = ∏ i : K, y i ^ v i := rfl

/-- Definitional unfolding of `coeffPosProd`. -/
theorem coeffPosProd_def (y : K → P) (v : K → ℤ) :
    coeffPosProd y v = ∏ i : K, y i ^ ((v i)⁺ : ℤ) := rfl

/-- Definitional unfolding of `coeffNegProd`. -/
theorem coeffNegProd_def (y : K → P) (v : K → ℤ) :
    coeffNegProd y v = ∏ i : K, y i ^ ((v i)⁻ : ℤ) := rfl

/-- Evaluating `coeffVecProd` at the zero exponent vector gives `1`. -/
@[simp, grind =]
theorem coeffVecProd_zero (y : K → P) : coeffVecProd y 0 = 1 := by
  simp [coeffVecProd_def]

/-- Evaluating `coeffPosProd` at the zero exponent vector gives `1`. -/
@[simp, grind =]
theorem coeffPosProd_zero (y : K → P) : coeffPosProd y 0 = 1 := by
  simp [coeffPosProd_def]

/-- Evaluating `coeffNegProd` at the zero exponent vector gives `1`. -/
@[simp, grind =]
theorem coeffNegProd_zero (y : K → P) : coeffNegProd y 0 = 1 := by
  simp [coeffNegProd_def]

/-- Splitting an integer exponent vector `v = v⁺ - v⁻` factors $y^v$ as $y^{[v]_+} / y^{[-v]_+}$. -/
@[simp, grind =]
theorem coeffPosProd_div_coeffNegProd (y : K → P) (v : K → ℤ) :
    coeffPosProd y v / coeffNegProd y v = coeffVecProd y v := by
  rw [coeffPosProd_def, coeffNegProd_def, coeffVecProd_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, posPart_sub_negPart]

/-- Evaluating the positive-part monomial on `y⁻¹` inverts `coeffPosProd y v`. -/
@[simp, grind =]
theorem coeffPosProd_inv (y : K → P) (v : K → ℤ) :
    coeffPosProd y⁻¹ v = (coeffPosProd y v)⁻¹ := by
  rw [coeffPosProd_def, coeffPosProd_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.inv_apply, inv_zpow]

/-- Negating the exponent vector swaps `coeffPosProd` into `coeffNegProd`. -/
@[simp, grind =]
theorem coeffPosProd_neg (y : K → P) (v : K → ℤ) :
    coeffPosProd y (-v) = coeffNegProd y v := by
  rw [coeffPosProd_def, coeffNegProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, posPart_neg]

/-- Negating the exponent vector swaps `coeffNegProd` into `coeffPosProd`:
$y^{[-(-v)]_+} = y^{[v]_+}$. -/
@[simp, grind =]
theorem coeffNegProd_neg (y : K → P) (v : K → ℤ) :
    coeffNegProd y (-v) = coeffPosProd y v := by
  rw [coeffNegProd_def, coeffPosProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, negPart_neg]

/-- Coefficient semifield homomorphisms commute with `coeffVecProd`. -/
@[simp, grind =]
theorem map_coeffVecProd (f : CoefficientSemifieldHom P Q) (y : K → P) (v : K → ℤ) :
    f (coeffVecProd y v) = coeffVecProd (f ∘ y) v := by
  rw [coeffVecProd_def, coeffVecProd_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow, Function.comp_apply]

/-- Coefficient semifield homomorphisms commute with `coeffPosProd`. -/
@[simp, grind =]
theorem map_coeffPosProd (f : CoefficientSemifieldHom P Q) (y : K → P) (v : K → ℤ) :
    f (coeffPosProd y v) = coeffPosProd (f ∘ y) v := by
  rw [coeffPosProd_def, coeffPosProd_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow, Function.comp_apply]

/-- Coefficient semifield homomorphisms commute with `coeffNegProd`. -/
@[simp, grind =]
theorem map_coeffNegProd (f : CoefficientSemifieldHom P Q) (y : K → P) (v : K → ℤ) :
    f (coeffNegProd y v) = coeffNegProd (f ∘ y) v := by
  rw [coeffNegProd_def, coeffNegProd_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow, Function.comp_apply]

end CoeffMonomials

/-! ### 4. Fomin–Zelevinsky `Y`-Seeds and Mutation -/

section YSeed

/-- Fomin–Zelevinsky mutation of a coefficient tuple `y : K → P` in direction `k` with respect to a
square integer matrix `B : Matrix K K ℤ`. -/
def yTupleMutation {K P : Type*} [DecidableEq K] [CoefficientSemifield P]
    (y : K → P) (B : Matrix K K ℤ) (k : K) : K → P :=
  fun i ↦ if i = k then (y k)⁻¹ else y i * y k ^ ((B k i)⁺ : ℤ) * (1 + y k) ^ (-B k i)

section YTupleMutationAPI

variable {K P Q : Type*} [DecidableEq K] [CoefficientSemifield P] [CoefficientSemifield Q]

/-- Definitional unfolding of `yTupleMutation`. -/
theorem yTupleMutation_def (y : K → P) (B : Matrix K K ℤ) (k : K) :
    yTupleMutation y B k = fun i ↦
      if i = k then (y k)⁻¹ else y i * y k ^ ((B k i)⁺ : ℤ) * (1 + y k) ^ (-B k i) := rfl

/-- Coordinatewise formula for `yTupleMutation y B k i`. -/
@[grind =]
theorem yTupleMutation_apply (y : K → P) (B : Matrix K K ℤ) (k i : K) :
    yTupleMutation y B k i =
      if i = k then (y k)⁻¹ else y i * y k ^ ((B k i)⁺ : ℤ) * (1 + y k) ^ (-B k i) := rfl

/-- At the mutated index `k`, `yTupleMutation y B k k` inverts `y k`. -/
@[simp, grind =]
theorem yTupleMutation_apply_same (y : K → P) (B : Matrix K K ℤ) (k : K) :
    yTupleMutation y B k k = (y k)⁻¹ := by
  simp [yTupleMutation_apply]

/-- Away from the mutated index `k`, `yTupleMutation y B k i` multiplies `y i` by
`y k ^ (B k i)⁺ * (1 + y k) ^ (-B k i)`. -/
theorem yTupleMutation_apply_of_ne (y : K → P) (B : Matrix K K ℤ) {k i : K} (hik : i ≠ k) :
    yTupleMutation y B k i = y i * y k ^ ((B k i)⁺ : ℤ) * (1 + y k) ^ (-B k i) := by
  simp [yTupleMutation_apply, hik]

/-- Fomin–Zelevinsky `Y`-tuple mutation is unconditionally involutive in every direction `k`. -/
@[simp, grind =]
theorem yTupleMutation_yTupleMutation (y : K → P) (B : Matrix K K ℤ) (k : K) :
    yTupleMutation (yTupleMutation y B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = y := by
  funext i
  obtain rfl | hik := eq_or_ne i k
  · simp
  · rw [yTupleMutation_apply_of_ne _ _ hik, yTupleMutation_apply_same,
      yTupleMutation_apply_of_ne _ _ hik, matrixMutation_refl_apply_row, posPart_neg, neg_neg,
      CoefficientSemifield.one_add_inv, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg]
    calc y i * y k ^ (B k i)⁺ * (1 + y k) ^ (-B k i) * y k ^ (-(B k i)⁻) *
            (y k ^ (-B k i) * (1 + y k) ^ B k i)
        = y i * (y k ^ (B k i)⁺ * y k ^ (-(B k i)⁻) * y k ^ (-B k i)) *
            ((1 + y k) ^ (-B k i) * (1 + y k) ^ B k i) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = y i * y k ^ ((B k i)⁺ + -(B k i)⁻ + -B k i) * (1 + y k) ^ (-B k i + B k i) := by
          rw [← zpow_add, ← zpow_add, ← zpow_add]
      _ = y i := by
          have hexp : (B k i)⁺ + -(B k i)⁻ + -B k i = 0 := by
            have hsub := posPart_sub_negPart (B k i)
            omega
          rw [hexp, neg_add_cancel, zpow_zero, zpow_zero, mul_one, mul_one]

/-- Coefficient semifield homomorphisms commute entrywise with `yTupleMutation`. -/
theorem map_yTupleMutation (f : CoefficientSemifieldHom P Q) (y : K → P) (B : Matrix K K ℤ)
    (k : K) :
    (f ∘ yTupleMutation y B k) = yTupleMutation (f ∘ y) B k := by
  funext i
  obtain rfl | hik := eq_or_ne i k
  · simp
  · simp only [Function.comp_apply, yTupleMutation_apply_of_ne _ _ hik, map_mul, map_zpow, map_add,
      map_one]

end YTupleMutationAPI

/-- A bundled Fomin–Zelevinsky `Y`-seed `(y, B)` on index type `K` with coefficients in `P`. -/
@[ext]
structure YSeed (K P : Type*) where
  /-- The `K`-indexed tuple of semifield coefficients. -/
  y : K → P
  /-- The `K × K` integer exchange matrix. -/
  B : Matrix K K ℤ

namespace YSeed

section Mutation

variable {K P Q R : Type*} [DecidableEq K] [CoefficientSemifield P] [CoefficientSemifield Q]
  [CoefficientSemifield R]

/-- Mutate a `Y`-seed `s = (y, B)` in direction `k`, updating `y` by `yTupleMutation` and `B` by
square Fomin–Zelevinsky `matrixMutation`. -/
def mutate (s : YSeed K P) (k : K) : YSeed K P where
  y := yTupleMutation s.y s.B k
  B := matrixMutation (Function.Embedding.refl K) s.B k

/-- Definitional unfolding of `YSeed.mutate`. -/
theorem mutate_def (s : YSeed K P) (k : K) :
    s.mutate k = ⟨yTupleMutation s.y s.B k, matrixMutation (Function.Embedding.refl K) s.B k⟩ := rfl

/-- The coefficient tuple of `s.mutate k` is `yTupleMutation s.y s.B k`. -/
@[simp, grind =]
theorem mutate_y (s : YSeed K P) (k : K) : (s.mutate k).y = yTupleMutation s.y s.B k := rfl

/-- The exchange matrix of `s.mutate k` is `matrixMutation (Function.Embedding.refl K) s.B k`. -/
@[simp, grind =]
theorem mutate_B (s : YSeed K P) (k : K) :
    (s.mutate k).B = matrixMutation (Function.Embedding.refl K) s.B k := rfl

/-- Mutating any `Y`-seed twice in the same direction `k` recovers the original `Y`-seed. -/
@[simp, grind =]
theorem mutate_mutate (s : YSeed K P) (k : K) : (s.mutate k).mutate k = s := by
  ext1
  · exact yTupleMutation_yTupleMutation s.y s.B k
  · exact matrixMutation_matrixMutation (Function.Embedding.refl K) s.B k

/-- Single-step `Y`-seed mutation in direction `k` is an involution. -/
theorem mutate_involutive (k : K) : Function.Involutive fun s : YSeed K P ↦ s.mutate k :=
  fun s ↦ s.mutate_mutate k

/-- Mutate an initial `Y`-seed `s` left-to-right along a finite word `w : List K`. -/
def mutateWord (s : YSeed K P) (w : List K) : YSeed K P :=
  w.foldl YSeed.mutate s

/-- Definitional unfolding of `YSeed.mutateWord`. -/
theorem mutateWord_def (s : YSeed K P) (w : List K) :
    s.mutateWord w = w.foldl YSeed.mutate s := rfl

/-- Mutating a `Y`-seed along the empty word leaves it unchanged. -/
@[simp, grind =]
theorem mutateWord_nil (s : YSeed K P) : s.mutateWord [] = s := rfl

/-- Mutating along `k :: w` first mutates in direction `k` and then along `w`. -/
@[simp, grind =]
theorem mutateWord_cons (s : YSeed K P) (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := rfl

/-- Mutating along a singleton word `[k]` agrees with `s.mutate k`. -/
@[simp, grind =]
theorem mutateWord_singleton (s : YSeed K P) (k : K) :
    s.mutateWord [k] = s.mutate k := rfl

/-- Mutating along a concatenated word `w₁ ++ w₂` mutates along `w₁` and then along `w₂`. -/
@[simp, grind =]
theorem mutateWord_append (s : YSeed K P) (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ :=
  List.foldl_append

/-- Mutating `s.mutateWord w` along the reversed word `w.reverse` recovers `s`. -/
@[simp, grind =]
theorem mutateWord_reverse_mutateWord (s : YSeed K P) (w : List K) :
    (s.mutateWord w).mutateWord w.reverse = s := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    rw [mutateWord_cons, List.reverse_cons, mutateWord_append, ih, mutateWord_singleton,
      mutate_mutate]

/-- The exchange matrix of `s.mutateWord w` agrees with `TauCeti.matrixAtWord s.B w`. -/
@[simp, grind =]
theorem mutateWord_B (s : YSeed K P) (w : List K) :
    (s.mutateWord w).B = matrixAtWord s.B w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => exact ih (s.mutate k)

end Mutation

section Map

variable {K P Q R : Type*}

/-- Push forward the coefficients of a `Y`-seed along a `CoefficientSemifieldHom`. -/
def map [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) (s : YSeed K P) : YSeed K Q where
  y := f ∘ s.y
  B := s.B

/-- Definitional unfolding of `YSeed.map`. -/
theorem map_def [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) (s : YSeed K P) :
    s.map f = ⟨f ∘ s.y, s.B⟩ := rfl

/-- The coefficient tuple of `s.map f` is `f ∘ s.y`. -/
@[simp, grind =]
theorem map_y [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) (s : YSeed K P) :
    (s.map f).y = f ∘ s.y := rfl

/-- Pushing forward a `Y`-seed along `f` leaves its exchange matrix unchanged. -/
@[simp, grind =]
theorem map_B [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) (s : YSeed K P) :
    (s.map f).B = s.B := rfl

/-- Pushing forward a `Y`-seed along the identity homomorphism leaves it unchanged. -/
@[simp, grind =]
theorem map_id [CoefficientSemifield P] (s : YSeed K P) :
    s.map (CoefficientSemifieldHom.id P) = s := by
  ext1 <;> simp

/-- Pushing forward a `Y`-seed is functorial with respect to homomorphism composition. -/
theorem map_comp [CoefficientSemifield P] [CoefficientSemifield Q] [CoefficientSemifield R]
    (g : CoefficientSemifieldHom Q R) (f : CoefficientSemifieldHom P Q) (s : YSeed K P) :
    s.map (g.comp f) = (s.map f).map g := by
  ext1 <;> simp [Function.comp_def]

/-- `Y`-seed mutation commutes with every coefficient semifield homomorphism. -/
@[simp, grind =]
theorem map_mutate [DecidableEq K] [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) (s : YSeed K P) (k : K) :
    (s.mutate k).map f = (s.map f).mutate k := by
  ext1
  · exact map_yTupleMutation f s.y s.B k
  · rfl

/-- Iterated word mutation of `Y`-seeds commutes with every coefficient semifield homomorphism. -/
@[simp, grind =]
theorem map_mutateWord [DecidableEq K] [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) (s : YSeed K P) (w : List K) :
    (s.mutateWord w).map f = (s.map f).mutateWord w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => rw [mutateWord_cons, mutateWord_cons, ← map_mutate, ih]

end Map

end YSeed

end YSeed

/-! ### 5. Tropical `c`-Vector Specialization and Non-Vacuity Witnesses -/

section TropicalCMatrix

/-- Extract the `K × J` integer exponent matrix `C_{i, j} = (y_i(j)).val` of a tropical coefficient
tuple `y : K → TropicalIntVec J`. -/
def tropicalCMatrix {K J : Type*} (y : K → TropicalIntVec J) : Matrix K J ℤ :=
  Matrix.of fun i j ↦ (y i j).val

/-- Definitional unfolding of `tropicalCMatrix`. -/
theorem tropicalCMatrix_def {K J : Type*} (y : K → TropicalIntVec J) :
    tropicalCMatrix y = Matrix.of fun i j ↦ (y i j).val := rfl

/-- The `(i, j)`-entry of `tropicalCMatrix y` is `(y i j).val`. -/
@[simp, grind =]
theorem tropicalCMatrix_apply {K J : Type*} (y : K → TropicalIntVec J) (i : K) (j : J) :
    tropicalCMatrix y i j = (y i j).val := rfl

/-- The canonical initial tropical `Y`-seed `(y₀, B₀)` with `y₀ i = ofAdd ∘ e_i`, whose exponent
matrix is the identity matrix `1 : Matrix K K ℤ`. -/
def tropicalInitialYSeed {K : Type*} [DecidableEq K] (B₀ : Matrix K K ℤ) :
    YSeed K (TropicalIntVec K) where
  y i j := TropicalInt.ofAdd ((1 : Matrix K K ℤ) i j)
  B := B₀

/-- Definitional unfolding of `tropicalInitialYSeed`. -/
theorem tropicalInitialYSeed_def {K : Type*} [DecidableEq K] (B₀ : Matrix K K ℤ) :
    tropicalInitialYSeed B₀ =
      ⟨fun i j ↦ TropicalInt.ofAdd ((1 : Matrix K K ℤ) i j), B₀⟩ := rfl

/-- The exchange matrix of `tropicalInitialYSeed B₀` is `B₀`. -/
@[simp, grind =]
theorem tropicalInitialYSeed_B {K : Type*} [DecidableEq K] (B₀ : Matrix K K ℤ) :
    (tropicalInitialYSeed B₀).B = B₀ := rfl

/-- The tropical `c`-matrix of `tropicalInitialYSeed B₀` is the identity matrix `1`. -/
@[simp, grind =]
theorem tropicalCMatrix_tropicalInitialYSeed {K : Type*} [DecidableEq K] (B₀ : Matrix K K ℤ) :
    tropicalCMatrix (tropicalInitialYSeed B₀).y = 1 := by
  ext i j
  simp [tropicalInitialYSeed_def]

/-- Entrywise piecewise-linear tropical exponent update induced by `yTupleMutation` via
`1 + ofAdd m = ofAdd (- (-m)⁺)`. -/
theorem tropicalCMatrix_yTupleMutation_apply {K J : Type*} [DecidableEq K]
    (y : K → TropicalIntVec J) (B : Matrix K K ℤ) (k i : K) (j : J) :
    tropicalCMatrix (yTupleMutation y B k) i j =
      if i = k then -tropicalCMatrix y k j
      else tropicalCMatrix y i j + (B k i)⁺ * tropicalCMatrix y k j +
        B k i * (-tropicalCMatrix y k j)⁺ := by
  obtain rfl | hik := eq_or_ne i k
  · simp
  · simp only [hik, ↓reduceIte, tropicalCMatrix_apply, yTupleMutation_apply_of_ne _ _ hik,
      Pi.mul_apply, Pi.pow_apply]
    have hone : ((1 : TropicalIntVec J) + y k) j =
        TropicalInt.ofAdd (- (- (y k j).val)⁺) := by
      change (1 : TropicalInt) + TropicalInt.ofAdd (y k j).val = _
      exact TropicalInt.one_add_ofAdd (y k j).val
    change (y i j * (y k j) ^ ((B k i)⁺ : ℤ) * (((1 : TropicalIntVec J) + y k) j) ^ (-B k i)).val =
      _
    rw [hone]
    simp only [TropicalInt.val_mul, TropicalInt.val_zpow, TropicalInt.val_ofAdd]
    ring

/-- When the `k`-th tropical `c`-vector row is nonzero and sign-coherent, the exponent matrix of
`yTupleMutation` agrees identically with `TauCeti.cMatrixMutation`. -/
theorem tropicalCMatrix_yTupleMutation_eq_cMatrixMutation {K : Type*} [Fintype K] [DecidableEq K]
    (y : K → TropicalIntVec K) (B : Matrix K K ℤ) {k : K}
    (hc0 : tropicalCMatrix y k ≠ 0) (hc : IsSignCoherentVec (tropicalCMatrix y k)) :
    tropicalCMatrix (yTupleMutation y B k) = cMatrixMutation (tropicalCMatrix y) B k := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
  ext i j
  rw [tropicalCMatrix_yTupleMutation_apply, cMatrixMutation_apply]
  obtain rfl | hik := eq_or_ne i k
  · simp
  · simp only [hik, ↓reduceIte]
    rcases hc with hpos | hneg
    · have hsign : cVectorSign (tropicalCMatrix y k) = 1 :=
        cVectorSign_eq_one_iff.mpr ⟨j₀, lt_of_le_of_ne (hpos j₀) (Ne.symm hj₀)⟩
      have hnp : (-tropicalCMatrix y k j)⁺ = 0 := posPart_eq_zero.mpr (by have := hpos j; omega)
      rw [hsign, one_mul, hnp, mul_zero, add_zero]
    · have hsign : cVectorSign (tropicalCMatrix y k) = -1 :=
        cVectorSign_eq_neg_one_iff.mpr hneg
      have hnp : (-tropicalCMatrix y k j)⁺ = -tropicalCMatrix y k j :=
        posPart_eq_self.mpr (by have := hneg j; omega)
      have hsub : (B k i)⁺ - B k i = (-B k i)⁺ := by
        rw [posPart_neg]
        have := posPart_sub_negPart (B k i)
        omega
      rw [hsign, neg_one_mul, hnp, ← hsub]
      ring

/-- Under a sign-coherent `Y`-seed pattern on `B₀`, the tropical `Y`-seed coefficients along any
word `w` match `(ySeedAtWord B₀ w).cMatrix`. -/
theorem tropicalCMatrix_mutateWord_eq_ySeedAtWord {K : Type*} [Fintype K] [DecidableEq K]
    {B₀ : Matrix K K ℤ} (hpat : HasSignCoherentYSeedPattern B₀) (w : List K) :
    tropicalCMatrix ((tropicalInitialYSeed B₀).mutateWord w).y = (ySeedAtWord B₀ w).cMatrix := by
  have hall := (hasSignCoherentYSeedPattern_iff_forall_word B₀).mp hpat
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    rw [YSeed.mutateWord_append, YSeed.mutateWord_singleton, YSeed.mutate_y,
      YSeed.mutateWord_B, tropicalInitialYSeed_B, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange]
    have hCu := ih
    have hc0 : tropicalCMatrix ((tropicalInitialYSeed B₀).mutateWord u).y k ≠ 0 := by
      rw [hCu]
      exact ySeedAtWord_cMatrix_ne_zero B₀ u k
    have hc : IsSignCoherentVec (tropicalCMatrix ((tropicalInitialYSeed B₀).mutateWord u).y k) := by
      rw [hCu]
      exact hall u k
    rw [tropicalCMatrix_yTupleMutation_eq_cMatrixMutation _ _ hc0 hc, hCu]

/-- Nontrivial witness: on any `[Nontrivial K]`, there exists a `Y`-seed over `TropicalInt` and a
direction `k` for which `s.mutate k ≠ s` (showing `YSeed.mutate_mutate` is non-vacuous). -/
theorem exists_ySeed_mutate_ne_self {K : Type*} [DecidableEq K] [Nontrivial K] :
    ∃ (s : YSeed K TropicalInt) (k : K), s.mutate k ≠ s := by
  obtain ⟨k, _, _⟩ := exists_pair_ne K
  refine ⟨⟨fun _ ↦ TropicalInt.ofAdd 1, 0⟩, k, fun h ↦ ?_⟩
  have hk := congr_fun (congr_arg YSeed.y h) k
  simp [TropicalInt.ext_iff] at hk

end TropicalCMatrix

end TauCeti
