module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.KhovanskiiBasis
public import Mathlib.Algebra.Order.Group.Equiv

/-!
# Signed Monomial Orders and Opposite-Degree Valuations from Additive Equivalences

For any index type `σ` and any additive equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered
additive commutative monoid `S` (without assuming `WellFoundedLT S` or `0 ≤ e a`), cancellativity
of `σ →₀ ℕ` makes the induced order strictly translation-invariant and extends it uniquely to the
Grothendieck group `e.SignedSyn ≃+ (σ →₀ ℤ)` (`AddEquiv.SignedSyn`). Because every nonzero
multivariate polynomial `f : MvPolynomial σ k` has finite nonempty support, its `e`-leading exponent
`MvPolynomial.degreeOfAddEquiv e f` is well-defined without well-ordering, yielding the
one-dimensional-leaves valuation `MvPolynomial.oppositeDegreeValuationOfAddEquiv e k` whose
Khovanskii bases are governed by leading-exponent submonoids. On infinitely many variables `σ = ℕ`,
`toLexAddEquiv (ℕ →₀ ℕ)` satisfies `0 ≤ e a` yet fails well-founded ascent on the valuation
semigroup.

## Main declarations

* `AddEquiv`: `SignedSyn`, `instNontrivialSignedSyn`, `coeSignedSyn`, `exists_coeSignedSyn_sub_eq`,
  `signedLe`, `map_add_lt_map_add_iff_right`, `map_add_le_map_add_iff_right`,
  `coeSignedSyn_sub_le_coeSignedSyn_sub_iff`, `coeSignedSyn_nonneg`, `signedSyn_le_unique`.
* `MvPolynomial`: `degreeOfAddEquiv`, `degreeOfAddEquiv_mul`,
  `oppositeDegreeValuationOfAddEquiv`, `mem_semigroup_oppositeDegreeValuationOfAddEquiv_iff`,
  `hasOneDimLeaves_oppositeDegreeValuationOfAddEquiv`,
  `hasOneDimLeaves_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv`,
  `isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff`,
  `isKhovanskiiBasis_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv_iff`,
  `nonneg_toLexAddEquiv`,
  `not_wellFoundedGT_semigroup_oppositeDegreeValuationOfAddEquiv_toLexAddEquiv`.
-/

@[expose] public section

namespace AddEquiv

/-- The Grothendieck group `σ →₀ ℤ` equipped with the unique translation-invariant linear order
extending an additive equivalence `e : (σ →₀ ℕ) ≃+ S` via
`α₁ - β₁ ≤ α₂ - β₂ ↔ e (α₁ + β₂) ≤ e (α₂ + β₁)`. -/
structure SignedSyn {σ S : Type*} [Add S] (e : (σ →₀ ℕ) ≃+ S) where
  /-- Construct an element of `e.SignedSyn` from a signed exponent `σ →₀ ℤ`. -/
  ofFinsupp ::
  /-- Underlying signed exponent tuple in `σ →₀ ℤ`. -/
  toFinsupp : σ →₀ ℤ

section SignedSynBase
variable {σ S : Type*} [Add S] {e : (σ →₀ ℕ) ≃+ S}

/-- Extensionality for `e.SignedSyn`: two elements are equal iff their underlying signed exponents
coincide. -/
@[ext] theorem SignedSyn.ext {x y : e.SignedSyn} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

/-- Recovering the underlying signed exponent in `σ →₀ ℤ` from `SignedSyn.ofFinsupp f`. -/
@[simp] theorem SignedSyn.toFinsupp_ofFinsupp (f : σ →₀ ℤ) :
    (SignedSyn.ofFinsupp f : e.SignedSyn).toFinsupp = f := rfl

/-- Additive commutative group structure on `e.SignedSyn` pulled back from `σ →₀ ℤ`. -/
noncomputable instance instAddCommGroupSignedSyn : AddCommGroup e.SignedSyn where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩; add_assoc _ _ _ := SignedSyn.ext (add_assoc _ _ _)
  zero_add _ := SignedSyn.ext (zero_add _); add_zero _ := SignedSyn.ext (add_zero _)
  nsmul_zero _ := SignedSyn.ext (zero_nsmul _); nsmul_succ _ _ := SignedSyn.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := SignedSyn.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := SignedSyn.ext (zero_zsmul _)
  zsmul_succ' n x := SignedSyn.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := SignedSyn.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel _ := SignedSyn.ext (neg_add_cancel _); add_comm _ _ := SignedSyn.ext (add_comm _ _)

/-- Whenever `σ` is nonempty, `e.SignedSyn` is nontrivial. -/
instance instNontrivialSignedSyn [Nonempty σ] : Nontrivial e.SignedSyn :=
  let ⟨i⟩ := ‹Nonempty σ›
  ⟨⟨SignedSyn.ofFinsupp 0, SignedSyn.ofFinsupp (Finsupp.single i 1), fun h ↦ by
    have hi := DFunLike.congr_fun (congrArg SignedSyn.toFinsupp h) i
    simp at hi⟩⟩

/-- The underlying signed exponent of `0 : e.SignedSyn` is `0`. -/
@[simp, grind =] theorem SignedSyn.toFinsupp_zero : (0 : e.SignedSyn).toFinsupp = 0 := rfl

/-- Addition in `e.SignedSyn` acts componentwise on underlying signed exponents. -/
@[simp, grind =] theorem SignedSyn.toFinsupp_add (x y : e.SignedSyn) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Negation in `e.SignedSyn` acts componentwise on underlying signed exponents. -/
@[simp, grind =] theorem SignedSyn.toFinsupp_neg (x : e.SignedSyn) :
    (-x).toFinsupp = -x.toFinsupp := rfl

/-- Subtraction in `e.SignedSyn` acts componentwise on underlying signed exponents. -/
@[simp, grind =] theorem SignedSyn.toFinsupp_sub (x y : e.SignedSyn) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

variable (e) in
/-- Canonical additive embedding of `σ →₀ ℕ` into the Grothendieck group `e.SignedSyn`. -/
noncomputable def coeSignedSyn : (σ →₀ ℕ) →+ e.SignedSyn where
  toFun a := ⟨a.mapRange Int.ofNat rfl⟩
  map_zero' := SignedSyn.ext (by ext i; simp)
  map_add' a b := SignedSyn.ext (by ext i; simp)

/-- Definitional unfolding of `e.coeSignedSyn a`. -/
theorem coeSignedSyn_def (a : σ →₀ ℕ) :
    e.coeSignedSyn a = SignedSyn.ofFinsupp (a.mapRange Int.ofNat rfl) := rfl

/-- Evaluating the underlying signed exponent of `e.coeSignedSyn a` at `i` gives `(a i : ℤ)`. -/
@[simp, grind =] theorem toFinsupp_coeSignedSyn_apply (a : σ →₀ ℕ) (i : σ) :
    (e.coeSignedSyn a).toFinsupp i = (a i : ℤ) := by
  rw [coeSignedSyn_def, SignedSyn.toFinsupp_ofFinsupp, Finsupp.mapRange_apply, Int.ofNat_eq_natCast]

/-- The canonical embedding `e.coeSignedSyn : (σ →₀ ℕ) →+ e.SignedSyn` is injective. -/
theorem coeSignedSyn_injective : Function.Injective e.coeSignedSyn := fun _ _ h ↦ by
  ext i; exact Int.ofNat.inj (by simpa using DFunLike.congr_fun (congrArg SignedSyn.toFinsupp h) i)

private noncomputable def signedPos (x : σ →₀ ℤ) : σ →₀ ℕ := x.mapRange Int.toNat rfl

private noncomputable def signedNeg (x : σ →₀ ℤ) : σ →₀ ℕ := (-x).mapRange Int.toNat rfl

private noncomputable def natToInt (a : σ →₀ ℕ) : σ →₀ ℤ := a.mapRange Int.ofNat rfl

private lemma toFinsupp_coeSignedSyn_eq_natToInt (a : σ →₀ ℕ) :
    (e.coeSignedSyn a).toFinsupp = natToInt a := rfl

private lemma signedPos_sub_signedNeg (x : σ →₀ ℤ) :
    natToInt (signedPos x) - natToInt (signedNeg x) = x := by
  ext i; simp only [Finsupp.coe_sub, Pi.sub_apply, natToInt, signedPos, signedNeg,
    Finsupp.mapRange_apply, Finsupp.coe_neg, Pi.neg_apply, Int.ofNat_eq_natCast]; omega

private lemma rep_cross_eq {a b : σ →₀ ℕ} {x : σ →₀ ℤ} (h : natToInt a - natToInt b = x) :
    a + signedNeg x = signedPos x + b := by
  ext i; have hi := DFunLike.congr_fun h i
  simp only [Finsupp.coe_sub, Pi.sub_apply, natToInt, Finsupp.mapRange_apply,
    Int.ofNat_eq_natCast] at hi
  simp only [Finsupp.coe_add, Pi.add_apply, signedPos, signedNeg, Finsupp.mapRange_apply,
    Finsupp.coe_neg, Pi.neg_apply]; omega

/-- Every signed exponent in `e.SignedSyn` is a difference of two unsigned exponents in `σ →₀ ℕ`. -/
theorem exists_coeSignedSyn_sub_eq (x : e.SignedSyn) :
    ∃ a b : σ →₀ ℕ, e.coeSignedSyn a - e.coeSignedSyn b = x :=
  ⟨signedPos x.toFinsupp, signedNeg x.toFinsupp, SignedSyn.ext <| by
    rw [SignedSyn.toFinsupp_sub, toFinsupp_coeSignedSyn_eq_natToInt,
      toFinsupp_coeSignedSyn_eq_natToInt]
    exact signedPos_sub_signedNeg _⟩

end SignedSynBase

section SignedLe
variable {σ S : Type*} [Add S] [LE S] (e : (σ →₀ ℕ) ≃+ S)

/-- Total order relation on `e.SignedSyn` extending `e` from `σ →₀ ℕ` to `σ →₀ ℤ`. -/
def signedLe (x y : e.SignedSyn) : Prop :=
  e (x.toFinsupp.mapRange Int.toNat rfl + (-y.toFinsupp).mapRange Int.toNat rfl) ≤
    e (y.toFinsupp.mapRange Int.toNat rfl + (-x.toFinsupp).mapRange Int.toNat rfl)

/-- Definitional unfolding of the extended order relation `e.signedLe x y`. -/
theorem signedLe_def (x y : e.SignedSyn) : e.signedLe x y ↔
    e (x.toFinsupp.mapRange Int.toNat rfl + (-y.toFinsupp).mapRange Int.toNat rfl) ≤
      e (y.toFinsupp.mapRange Int.toNat rfl + (-x.toFinsupp).mapRange Int.toNat rfl) := Iff.rfl

end SignedLe

section SignedSynOrder
variable {σ S : Type*} [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S]

/-- For any additive equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered additive commutative
monoid `S`, cancellativity of addition in `σ →₀ ℕ` makes `<` strictly translation-invariant:
`e a < e b ↔ e (a + c) < e (b + c)`. -/
theorem map_add_lt_map_add_iff_right (e : (σ →₀ ℕ) ≃+ S) {a b : σ →₀ ℕ} (c : σ →₀ ℕ) :
    e (a + c) < e (b + c) ↔ e a < e b := by
  refine ⟨fun h ↦ lt_of_not_ge fun hba ↦ ?_, fun h ↦ lt_of_le_of_ne ?_ ?_⟩
  · have hle : e (b + c) ≤ e (a + c) := by
      rw [map_add, map_add]; exact add_le_add_left hba (e c)
    exact not_le_of_gt h hle
  · rw [map_add, map_add]; exact add_le_add_left h.le (e c)
  · intro heq
    exact h.ne (congrArg e (add_right_cancel (e.injective heq)))

/-- Weak translation-invariance equivalence `e (a + c) ≤ e (b + c) ↔ e a ≤ e b` for any additive
equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered additive commutative monoid `S`. -/
theorem map_add_le_map_add_iff_right (e : (σ →₀ ℕ) ≃+ S) {a b : σ →₀ ℕ} (c : σ →₀ ℕ) :
    e (a + c) ≤ e (b + c) ↔ e a ≤ e b := by
  rw [← not_lt, e.map_add_lt_map_add_iff_right c, not_lt]

private lemma add_le_add_iff_right_of_addEquiv (e : (σ →₀ ℕ) ≃+ S) {x y : S} (z : S) :
    x + z ≤ y + z ↔ x ≤ y := by
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  obtain ⟨c, rfl⟩ := e.surjective z
  rw [← map_add, ← map_add, e.map_add_le_map_add_iff_right c]

variable {e : (σ →₀ ℕ) ≃+ S}

private lemma syn_le_iff_of_sub_eq {a b c d : σ →₀ ℕ} {x y : σ →₀ ℤ}
    (hx : natToInt a - natToInt b = x) (hy : natToInt c - natToInt d = y) :
    e (signedPos x + signedNeg y) ≤ e (signedPos y + signedNeg x) ↔ e (a + d) ≤ e (c + b) := by
  have hx' := rep_cross_eq hx; have hy' := rep_cross_eq hy
  rw [← add_le_add_iff_right_of_addEquiv e (e (b + c)),
    show e (signedPos x + signedNeg y) + e (b + c) =
        e (a + d) + e (signedNeg x + signedPos y) by
      rw [← map_add, ← map_add]; congr 1
      calc (signedPos x + signedNeg y) + (b + c)
        _ = (signedPos x + b) + (c + signedNeg y) := by abel
        _ = (a + signedNeg x) + (signedPos y + d) := by rw [← hx', hy']
        _ = (a + d) + (signedNeg x + signedPos y) := by abel,
    show e (signedPos y + signedNeg x) + e (b + c) =
        e (c + b) + e (signedNeg x + signedPos y) by
      rw [← map_add, ← map_add]; congr 1; abel, add_le_add_iff_right_of_addEquiv e]

/-- Total order on `e.SignedSyn` uniquely extending `e` from `σ →₀ ℕ` to `σ →₀ ℤ`. -/
noncomputable instance instLinearOrderSignedSyn : LinearOrder e.SignedSyn where
  le x y := e.signedLe x y
  le_refl x := le_rfl
  le_trans x y z hxy hyz := by
    change e (signedPos x.toFinsupp + signedNeg y.toFinsupp) ≤
      e (signedPos y.toFinsupp + signedNeg x.toFinsupp) at hxy
    change e (signedPos y.toFinsupp + signedNeg z.toFinsupp) ≤
      e (signedPos z.toFinsupp + signedNeg y.toFinsupp) at hyz
    change e (signedPos x.toFinsupp + signedNeg z.toFinsupp) ≤
      e (signedPos z.toFinsupp + signedNeg x.toFinsupp)
    have hadd := add_le_add hxy hyz
    rwa [show e (signedPos x.toFinsupp + signedNeg y.toFinsupp) +
          e (signedPos y.toFinsupp + signedNeg z.toFinsupp) =
        e (signedPos x.toFinsupp + signedNeg z.toFinsupp) +
          e (signedPos y.toFinsupp + signedNeg y.toFinsupp) by
          rw [← map_add, ← map_add]; congr 1; abel,
      show e (signedPos y.toFinsupp + signedNeg x.toFinsupp) +
          e (signedPos z.toFinsupp + signedNeg y.toFinsupp) =
        e (signedPos z.toFinsupp + signedNeg x.toFinsupp) +
          e (signedPos y.toFinsupp + signedNeg y.toFinsupp) by
          rw [← map_add, ← map_add]; congr 1; abel,
      add_le_add_iff_right_of_addEquiv e] at hadd
  le_antisymm x y hxy hyx := by
    have heq := e.injective (le_antisymm hxy hyx)
    apply SignedSyn.ext; ext i; have hi := DFunLike.congr_fun heq i
    change (x.toFinsupp i).toNat + (-y.toFinsupp i).toNat =
      (y.toFinsupp i).toNat + (-x.toFinsupp i).toNat at hi; omega
  le_total x y := le_total _ _
  toDecidableLE := Classical.decRel _

/-- The relation `e.signedLe x y` is definitionally `x ≤ y` in `e.SignedSyn`. -/
@[simp, grind =] theorem signedLe_iff_le (x y : e.SignedSyn) : e.signedLe x y ↔ x ≤ y := Iff.rfl

private lemma signedSyn_le_iff_pos_neg (x y : e.SignedSyn) :
    x ≤ y ↔ e (signedPos x.toFinsupp + signedNeg y.toFinsupp) ≤
      e (signedPos y.toFinsupp + signedNeg x.toFinsupp) := Iff.rfl

/-- Translation invariance of the extended total order on `e.SignedSyn`. -/
noncomputable instance instIsOrderedAddMonoidSignedSyn : IsOrderedAddMonoid e.SignedSyn where
  add_le_add_left x y hxy z := by
    rw [signedSyn_le_iff_pos_neg] at hxy ⊢
    have hsub (w : e.SignedSyn) : natToInt (signedPos w.toFinsupp + signedPos z.toFinsupp) -
        natToInt (signedNeg w.toFinsupp + signedNeg z.toFinsupp) = (w + z).toFinsupp := by
      ext i; simp only [SignedSyn.toFinsupp_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
        Pi.add_apply, natToInt, signedPos, signedNeg, Finsupp.mapRange_apply, Finsupp.coe_neg,
        Pi.neg_apply, Int.ofNat_eq_natCast]; omega
    rwa [syn_le_iff_of_sub_eq (e := e) (hsub x) (hsub y),
      show e ((signedPos x.toFinsupp + signedPos z.toFinsupp) +
          (signedNeg y.toFinsupp + signedNeg z.toFinsupp)) =
        e (signedPos x.toFinsupp + signedNeg y.toFinsupp) +
          e (signedPos z.toFinsupp + signedNeg z.toFinsupp) by rw [← map_add]; congr 1; abel,
      show e ((signedPos y.toFinsupp + signedPos z.toFinsupp) +
          (signedNeg x.toFinsupp + signedNeg z.toFinsupp)) =
        e (signedPos y.toFinsupp + signedNeg x.toFinsupp) +
          e (signedPos z.toFinsupp + signedNeg z.toFinsupp) by rw [← map_add]; congr 1; abel,
      add_le_add_iff_right_of_addEquiv e]

/-- Difference comparisons in `e.SignedSyn` match cross-added comparisons under `e`:
`α₁ - β₁ ≤ α₂ - β₂ ↔ e (α₁ + β₂) ≤ e (α₂ + β₁)`. -/
@[grind =] theorem coeSignedSyn_sub_le_coeSignedSyn_sub_iff (a b c d : σ →₀ ℕ) :
    e.coeSignedSyn a - e.coeSignedSyn b ≤ e.coeSignedSyn c - e.coeSignedSyn d ↔
      e (a + d) ≤ e (c + b) := by
  rw [signedSyn_le_iff_pos_neg]
  exact syn_le_iff_of_sub_eq (e := e)
    (by rw [SignedSyn.toFinsupp_sub]; rfl) (by rw [SignedSyn.toFinsupp_sub]; rfl)

/-- The embedding `e.coeSignedSyn` preserves and reflects `(· ≤ ·)` relative to `e`. -/
@[simp, grind =] theorem coeSignedSyn_le_coeSignedSyn_iff {a b : σ →₀ ℕ} :
    e.coeSignedSyn a ≤ e.coeSignedSyn b ↔ e a ≤ e b := by
  simpa only [map_zero, sub_zero, add_zero] using e.coeSignedSyn_sub_le_coeSignedSyn_sub_iff a 0 b 0

/-- The embedding `e.coeSignedSyn` preserves and reflects `(· < ·)` relative to `e`. -/
@[simp, grind =] theorem coeSignedSyn_lt_coeSignedSyn_iff {a b : σ →₀ ℕ} :
    e.coeSignedSyn a < e.coeSignedSyn b ↔ e a < e b := by
  rw [lt_iff_le_not_ge, e.coeSignedSyn_le_coeSignedSyn_iff, e.coeSignedSyn_le_coeSignedSyn_iff,
    ← lt_iff_le_not_ge]

/-- Under the positive-cone condition `∀ a, 0 ≤ e a`, every unsigned exponent embeds nonnegatively
into `e.SignedSyn`. -/
theorem coeSignedSyn_nonneg (h0 : ∀ a, 0 ≤ e a) (a : σ →₀ ℕ) : 0 ≤ e.coeSignedSyn a := by
  rw [← map_zero e.coeSignedSyn, e.coeSignedSyn_le_coeSignedSyn_iff, map_zero]; exact h0 a

/-- **Uniqueness of the translation-invariant order extension on `e.SignedSyn`.** Any binary
relation `r` on `e.SignedSyn` that is invariant under right addition and restricts to `e · ≤ e ·`
on `e.coeSignedSyn` coincides with `(· ≤ ·)`. -/
theorem signedSyn_le_unique {r : e.SignedSyn → e.SignedSyn → Prop}
    (htrans : ∀ x y z : e.SignedSyn, r x y ↔ r (x + z) (y + z))
    (hcoe : ∀ a b : σ →₀ ℕ, r (e.coeSignedSyn a) (e.coeSignedSyn b) ↔ e a ≤ e b)
    (x y : e.SignedSyn) : r x y ↔ x ≤ y := by
  obtain ⟨a, b, rfl⟩ := e.exists_coeSignedSyn_sub_eq x
  obtain ⟨c, d, rfl⟩ := e.exists_coeSignedSyn_sub_eq y
  rw [htrans _ _ (e.coeSignedSyn b + e.coeSignedSyn d),
    show e.coeSignedSyn a - e.coeSignedSyn b + (e.coeSignedSyn b + e.coeSignedSyn d) =
        e.coeSignedSyn (a + d) by rw [map_add]; abel,
    show e.coeSignedSyn c - e.coeSignedSyn d + (e.coeSignedSyn b + e.coeSignedSyn d) =
        e.coeSignedSyn (c + b) by rw [map_add]; abel,
    hcoe, e.coeSignedSyn_sub_le_coeSignedSyn_sub_iff]

end SignedSynOrder
end AddEquiv

namespace MvPolynomial

section DegreeOfAddEquivLinearOrder
variable {σ k S : Type*} [Field k] [AddCommMonoid S] [LinearOrder S]

/-- The `e`-leading exponent of `f : MvPolynomial σ k` with respect to an arbitrary additive
equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered additive commutative monoid `S` (without
assuming `WellFoundedLT S` or `0 ≤ e a`), returning `0` when `f = 0` and maximizing `e` over the
finite nonempty support `f.support` when `f ≠ 0`. -/
noncomputable def degreeOfAddEquiv (e : (σ →₀ ℕ) ≃+ S) (f : MvPolynomial σ k) : σ →₀ ℕ := by
  classical
  exact if hf : f = 0 then 0
    else e.symm ((f.support.image e).max' ((support_nonempty.mpr hf).image e))

/-- Definitional unfolding of `degreeOfAddEquiv e f`. -/
theorem degreeOfAddEquiv_def (e : (σ →₀ ℕ) ≃+ S) (f : MvPolynomial σ k) :
    degreeOfAddEquiv e f = by
      classical
      exact if hf : f = 0 then 0
        else e.symm ((f.support.image e).max' ((support_nonempty.mpr hf).image e)) := rfl

/-- The `e`-leading exponent of `0` is `0`. -/
@[simp, grind =] theorem degreeOfAddEquiv_zero (e : (σ →₀ ℕ) ≃+ S) :
    degreeOfAddEquiv e (0 : MvPolynomial σ k) = 0 := by
  classical simp [degreeOfAddEquiv_def]

/-- For every nonzero polynomial `f`, `degreeOfAddEquiv e f` belongs to `f.support`. -/
theorem degreeOfAddEquiv_mem_support (e : (σ →₀ ℕ) ≃+ S) {f : MvPolynomial σ k} (hf : f ≠ 0) :
    degreeOfAddEquiv e f ∈ f.support := by
  classical
  have hmem : (f.support.image e).max' ((support_nonempty.mpr hf).image e) ∈ f.support.image e :=
    Finset.max'_mem _ _
  obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hmem
  rw [degreeOfAddEquiv_def]
  simp only [hf, ↓reduceDIte, ← ha_eq, e.symm_apply_apply]
  exact ha

/-- Every exponent `a` in `f.support` satisfies `e a ≤ e (degreeOfAddEquiv e f)`. -/
theorem le_degreeOfAddEquiv (e : (σ →₀ ℕ) ≃+ S) {f : MvPolynomial σ k} {a : σ →₀ ℕ}
    (ha : a ∈ f.support) : e a ≤ e (degreeOfAddEquiv e f) := by
  classical
  have hf : f ≠ 0 := support_nonempty.mp ⟨a, ha⟩
  rw [degreeOfAddEquiv_def]
  simp only [hf, ↓reduceDIte, e.apply_symm_apply]
  exact Finset.le_max' (f.support.image e) (e a) (Finset.mem_image_of_mem e ha)

/-- For `f ≠ 0`, `degreeOfAddEquiv e f = a` iff `a ∈ f.support` and `e b ≤ e a` for all
`b ∈ f.support`. -/
theorem degreeOfAddEquiv_eq_iff (e : (σ →₀ ℕ) ≃+ S) {f : MvPolynomial σ k} (hf : f ≠ 0)
    {a : σ →₀ ℕ} :
    degreeOfAddEquiv e f = a ↔ a ∈ f.support ∧ ∀ b ∈ f.support, e b ≤ e a := by
  refine ⟨fun h ↦ h ▸ ⟨degreeOfAddEquiv_mem_support e hf, fun _ hb ↦ le_degreeOfAddEquiv e hb⟩,
    fun ⟨ha, hmax⟩ ↦ e.injective (le_antisymm ?_ (le_degreeOfAddEquiv e ha))⟩
  exact hmax _ (degreeOfAddEquiv_mem_support e hf)

/-- The `e`-leading exponent of a nonzero monomial `monomial a c` is `a`. -/
@[simp, grind =] theorem degreeOfAddEquiv_monomial (e : (σ →₀ ℕ) ≃+ S) (a : σ →₀ ℕ) {c : k}
    (hc : c ≠ 0) : degreeOfAddEquiv e (monomial a c) = a := by
  classical
  rw [degreeOfAddEquiv_eq_iff e (monomial_eq_zero.not.mpr hc), support_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h hc]
  simp

/-- The `e`-leading exponent of `1` is `0`. -/
@[simp, grind =] theorem degreeOfAddEquiv_one (e : (σ →₀ ℕ) ≃+ S) :
    degreeOfAddEquiv e (1 : MvPolynomial σ k) = 0 :=
  degreeOfAddEquiv_monomial e 0 one_ne_zero

/-- The `e`-leading exponent of the variable `X i` is `Finsupp.single i 1`. -/
@[simp, grind =] theorem degreeOfAddEquiv_X (e : (σ →₀ ℕ) ≃+ S) (i : σ) :
    degreeOfAddEquiv e (X i : MvPolynomial σ k) = Finsupp.single i 1 :=
  degreeOfAddEquiv_monomial e (Finsupp.single i 1) one_ne_zero

private lemma coeff_eq_zero_of_degreeOfAddEquiv_lt (e : (σ →₀ ℕ) ≃+ S) {f : MvPolynomial σ k}
    {a : σ →₀ ℕ} (hlt : e (degreeOfAddEquiv e f) < e a) : f.coeff a = 0 := by
  by_contra hne
  exact not_le_of_gt hlt (le_degreeOfAddEquiv e (mem_support_iff.mpr hne))

end DegreeOfAddEquivLinearOrder

section DegreeOfAddEquivMul
variable {σ k S : Type*} [Field k] [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S]

private lemma coeff_mul_of_add_of_degreeOfAddEquiv_le (e : (σ →₀ ℕ) ≃+ S)
    {f g : MvPolynomial σ k} {a₀ b₀ : σ →₀ ℕ}
    (hfa₀ : e (degreeOfAddEquiv e f) ≤ e a₀) (hgb₀ : e (degreeOfAddEquiv e g) ≤ e b₀) :
    (f * g).coeff (a₀ + b₀) = f.coeff a₀ * g.coeff b₀ := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (a₀, b₀)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : e a₀ < e a
    · rw [coeff_eq_zero_of_degreeOfAddEquiv_lt e (hfa₀.trans_lt ha), zero_mul]
    · have hb : e b₀ < e b := by
        have ha_le : e a ≤ e a₀ := not_lt.mp ha
        by_contra hb_not_lt
        have hb_le : e b ≤ e b₀ := not_lt.mp hb_not_lt
        have heq_a : a = a₀ := by
          apply e.injective
          refine le_antisymm ha_le ?_
          rw [← e.map_add_le_map_add_iff_right b₀, ← hab, map_add, map_add]
          exact add_le_add_right hb_le (e a)
        have heq_b : b = b₀ := add_left_cancel (heq_a ▸ hab)
        exact hne (Prod.ext heq_a heq_b)
      rw [coeff_eq_zero_of_degreeOfAddEquiv_lt e (hgb₀.trans_lt hb), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a₀ + b₀ = a₀ + b₀)) hnot

/-- Over a field `k`, `degreeOfAddEquiv e` is additive on nonzero products:
`degreeOfAddEquiv e (f * g) = degreeOfAddEquiv e f + degreeOfAddEquiv e g`. -/
theorem degreeOfAddEquiv_mul (e : (σ →₀ ℕ) ≃+ S) {f g : MvPolynomial σ k} (hf : f ≠ 0)
    (hg : g ≠ 0) :
    degreeOfAddEquiv e (f * g) = degreeOfAddEquiv e f + degreeOfAddEquiv e g := by
  classical
  rw [degreeOfAddEquiv_eq_iff e (mul_ne_zero hf hg)]
  refine ⟨mem_support_iff.mpr ?_, fun c hc ↦ ?_⟩
  · rw [coeff_mul_of_add_of_degreeOfAddEquiv_le e le_rfl le_rfl]
    exact mul_ne_zero (mem_support_iff.mp (degreeOfAddEquiv_mem_support e hf))
      (mem_support_iff.mp (degreeOfAddEquiv_mem_support e hg))
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hc)
    rw [map_add, map_add]
    exact add_le_add (le_degreeOfAddEquiv e ha) (le_degreeOfAddEquiv e hb)

private lemma oppositeDegreeOfAddEquiv_inf_eq_of_ne_zero (e : (σ →₀ ℕ) ≃+ S)
    {f : MvPolynomial σ k} (hf : f ≠ 0) :
    (f.support.inf fun a ↦ ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn)) =
      ((-e.coeSignedSyn (degreeOfAddEquiv e f) : e.SignedSyn) : WithTop e.SignedSyn) :=
  le_antisymm
    (Finset.inf_le (f := fun a ↦ ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn))
      (degreeOfAddEquiv_mem_support e hf))
    (Finset.le_inf fun _ ha ↦ WithTop.coe_le_coe.mpr
      (neg_le_neg (e.coeSignedSyn_le_coeSignedSyn_iff.mpr (le_degreeOfAddEquiv e ha))))

end DegreeOfAddEquivMul

section OppositeDegreeValuationOfAddEquivDef
variable {σ S : Type*} [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S]

/-- The opposite-degree valuation `v_e : k[σ] → e.SignedSyn ∪ {⊤}` associated to an arbitrary
additive equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered additive commutative monoid `S`,
sending `0` to `⊤` and `f ≠ 0` to `-e.coeSignedSyn (degreeOfAddEquiv e f)`. -/
noncomputable def oppositeDegreeValuationOfAddEquiv (e : (σ →₀ ℕ) ≃+ S) (k : Type*) [Field k] :
    AlgebraValuation k (MvPolynomial σ k) e.SignedSyn where
  toFun f := f.support.inf fun a ↦ ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn)
  map_zero' := by simp
  eq_zero_of_map_eq_top' := by
    intro f hf
    exact by_contradiction fun hne ↦
      WithTop.coe_ne_top ((oppositeDegreeOfAddEquiv_inf_eq_of_ne_zero e hne).symm.trans hf)
  min_le_map_add' f g := by
    classical exact Finset.inf_union.symm.le.trans (Finset.inf_mono support_add)
  map_smul_ne_zero' {c} hc f := by rw [support_smul_eq hc f]
  map_one' := by
    classical
    rw [show (1 : MvPolynomial σ k) = monomial 0 1 from rfl, support_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Finset.inf_singleton, map_zero, neg_zero,
      WithTop.coe_zero]
  map_mul' := by
    intro f g
    by_cases hf : f = 0; · simp [hf]
    by_cases hg : g = 0; · simp [hg]
    rw [oppositeDegreeOfAddEquiv_inf_eq_of_ne_zero e (mul_ne_zero hf hg),
      oppositeDegreeOfAddEquiv_inf_eq_of_ne_zero e hf,
      oppositeDegreeOfAddEquiv_inf_eq_of_ne_zero e hg,
      degreeOfAddEquiv_mul e hf hg, map_add, neg_add_rev, add_comm, ← WithTop.coe_add]

/-- Definitional unfolding of `oppositeDegreeValuationOfAddEquiv e k f`. -/
theorem oppositeDegreeValuationOfAddEquiv_def (e : (σ →₀ ℕ) ≃+ S) (k : Type*) [Field k]
    (f : MvPolynomial σ k) :
    oppositeDegreeValuationOfAddEquiv e k f =
      f.support.inf fun a ↦ ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn) := rfl

/-- For `f ≠ 0`, `oppositeDegreeValuationOfAddEquiv e k f` equals
`-e.coeSignedSyn (degreeOfAddEquiv e f)`. -/
@[simp, grind =] theorem oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero (e : (σ →₀ ℕ) ≃+ S)
    {k : Type*} [Field k] {f : MvPolynomial σ k} (hf : f ≠ 0) :
    oppositeDegreeValuationOfAddEquiv e k f =
      ((-e.coeSignedSyn (degreeOfAddEquiv e f) : e.SignedSyn) : WithTop e.SignedSyn) :=
  oppositeDegreeOfAddEquiv_inf_eq_of_ne_zero e hf

/-- For `c ≠ 0`, `oppositeDegreeValuationOfAddEquiv e k (monomial a c)` equals
`-e.coeSignedSyn a`. -/
@[simp high, grind =] theorem oppositeDegreeValuationOfAddEquiv_monomial (e : (σ →₀ ℕ) ≃+ S)
    {k : Type*} [Field k] (a : σ →₀ ℕ) {c : k} (hc : c ≠ 0) :
    oppositeDegreeValuationOfAddEquiv e k (monomial a c) =
      ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn) := by
  rw [oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e (monomial_eq_zero.not.mpr hc),
    degreeOfAddEquiv_monomial e a hc]

/-- Evaluating `oppositeDegreeValuationOfAddEquiv e k` at `X i` gives
`-e.coeSignedSyn (Finsupp.single i 1)`. -/
@[simp high, grind =] theorem oppositeDegreeValuationOfAddEquiv_X (e : (σ →₀ ℕ) ≃+ S)
    (k : Type*) [Field k] (i : σ) :
    oppositeDegreeValuationOfAddEquiv e k (X i) =
      ((-e.coeSignedSyn (Finsupp.single i 1) : e.SignedSyn) : WithTop e.SignedSyn) :=
  oppositeDegreeValuationOfAddEquiv_monomial e (Finsupp.single i 1) one_ne_zero

end OppositeDegreeValuationOfAddEquivDef

section OppositeDegreeOfAddEquiv
variable {σ k S : Type*} [Field k] [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S]

/-- The valuation semigroup of `oppositeDegreeValuationOfAddEquiv e k` consists of
`-e.coeSignedSyn a` for `a : σ →₀ ℕ`. -/
theorem mem_semigroup_oppositeDegreeValuationOfAddEquiv_iff (e : (σ →₀ ℕ) ≃+ S)
    {x : e.SignedSyn} :
    x ∈ (oppositeDegreeValuationOfAddEquiv e k).semigroup ↔
      ∃ a : σ →₀ ℕ, -e.coeSignedSyn a = x := by
  rw [(oppositeDegreeValuationOfAddEquiv e k).mem_semigroup_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨monomial a 1,
    ha ▸ oppositeDegreeValuationOfAddEquiv_monomial e a one_ne_zero⟩⟩
  have hf0 : f ≠ 0 :=
    (oppositeDegreeValuationOfAddEquiv e k).map_ne_top_iff.mp (hf ▸ WithTop.coe_ne_top)
  rw [oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hf0, WithTop.coe_eq_coe] at hf
  exact ⟨degreeOfAddEquiv e f, hf⟩

private lemma lt_oppositeDegreeValuationOfAddEquiv_sub_monomial (e : (σ →₀ ℕ) ≃+ S)
    (a : σ →₀ ℕ) (f : MvPolynomial σ k)
    (hf : ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn) ≤
      oppositeDegreeValuationOfAddEquiv e k f) :
    ((-e.coeSignedSyn a : e.SignedSyn) : WithTop e.SignedSyn) <
      oppositeDegreeValuationOfAddEquiv e k (f - f.coeff a • monomial a 1) := by
  classical
  by_cases hrem : f - f.coeff a • monomial a 1 = 0
  · rw [hrem, (oppositeDegreeValuationOfAddEquiv e k).map_zero]; exact WithTop.coe_lt_top _
  · have hf0 : f ≠ 0 := fun hf0 ↦ hrem (by simp [hf0])
    rw [oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hf0, WithTop.coe_le_coe, neg_le_neg_iff,
      e.coeSignedSyn_le_coeSignedSyn_iff] at hf
    rw [oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hrem, WithTop.coe_lt_coe, neg_lt_neg_iff,
      e.coeSignedSyn_lt_coeSignedSyn_iff]
    let d := degreeOfAddEquiv e (f - f.coeff a • monomial a 1)
    have hdeg_mem : d ∈ (f - f.coeff a • monomial a 1).support :=
      degreeOfAddEquiv_mem_support e hrem
    have hdeg_ne : d ≠ a := fun heq ↦ by
      rw [heq, mem_support_iff] at hdeg_mem; exact hdeg_mem (by simp [smul_monomial])
    have hdeg_supp_f : d ∈ f.support := by
      rw [mem_support_iff] at hdeg_mem ⊢
      rwa [coeff_sub, smul_monomial, smul_eq_mul, mul_one, coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hdeg_ne, sub_zero] at hdeg_mem
    exact lt_of_le_of_ne ((le_degreeOfAddEquiv e hdeg_supp_f).trans hf) (e.injective.ne hdeg_ne)

/-- For every additive equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered additive commutative
monoid `S` and field `k`, `oppositeDegreeValuationOfAddEquiv e k` has leaves of dimension at most
one over `k`. -/
theorem hasOneDimLeaves_oppositeDegreeValuationOfAddEquiv (e : (σ →₀ ℕ) ≃+ S) :
    (oppositeDegreeValuationOfAddEquiv e k).HasOneDimLeaves := by
  intro γ u w hu
  let v := (oppositeDegreeValuationOfAddEquiv e k).toLinearValuation
  by_cases hγ : γ ∈ v.valueSet
  · obtain ⟨a, rfl⟩ := (mem_semigroup_oppositeDegreeValuationOfAddEquiv_iff (k := k) e).mp hγ
    let m₀ : v.leaf (-e.coeSignedSyn a) := v.leafMk (-e.coeSignedSyn a) ⟨monomial a 1,
      v.mem_filtration_iff.mpr (by rw [
        (oppositeDegreeValuationOfAddEquiv e k).toLinearValuation_apply,
        oppositeDegreeValuationOfAddEquiv_monomial e a one_ne_zero])⟩
    have hd : ∀ q : v.leaf (-e.coeSignedSyn a), ∃ c : k, q = c • m₀ := fun q ↦ by
      obtain ⟨x, rfl⟩ := v.leafMk_surjective (-e.coeSignedSyn a) q
      refine ⟨x.1.coeff a, sub_eq_zero.mp ?_⟩
      rw [← LinearMap.map_smul, ← LinearMap.map_sub, v.leafMk_eq_zero_iff]
      exact lt_oppositeDegreeValuationOfAddEquiv_sub_monomial e a x.1 x.2
    obtain ⟨cu, hcu⟩ := hd u; obtain ⟨cw, hcw⟩ := hd w
    exact ⟨cw * cu⁻¹, by rw [hcw, hcu, mul_smul, inv_smul_smul₀ (fun h0 ↦ hu (by simp [hcu, h0]))]⟩
  · have _ : Subsingleton (v.leaf γ) := v.subsingleton_leaf_iff_notMem_valueSet.mpr hγ
    exact absurd (Subsingleton.elim u 0) hu

/-- For every additive equivalence `e : (σ →₀ ℕ) ≃+ S` onto a linearly ordered additive commutative
monoid `S` and `k`-subalgebra `A ≤ MvPolynomial σ k`, the restricted valuation
`(oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A` has leaves of dimension at most one
over `k`. -/
theorem hasOneDimLeaves_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv
    (e : (σ →₀ ℕ) ≃+ S) (A : Subalgebra k (MvPolynomial σ k)) :
    ((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).HasOneDimLeaves :=
  AlgebraValuation.HasOneDimLeaves.restrictSubalgebra
    (hasOneDimLeaves_oppositeDegreeValuationOfAddEquiv (k := k) e) A

/-- **Leading-exponent characterization of Khovanskii bases (ambient form).** For any additive
equivalence `e : (σ →₀ ℕ) ≃+ S`, `B` is a subalgebra Khovanskii basis of `A` for
`oppositeDegreeValuationOfAddEquiv e k` iff `B ⊆ A` and the `e`-leading exponents of `B \ {0}`
generate `{degreeOfAddEquiv e f | f ∈ A, f ≠ 0}` as an additive submonoid. -/
theorem isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff
    (e : (σ →₀ ℕ) ≃+ S) (B : Set (MvPolynomial σ k)) (A : Subalgebra k (MvPolynomial σ k)) :
    (oppositeDegreeValuationOfAddEquiv e k).IsSubalgebraKhovanskiiBasis B A ↔
      B ⊆ A ∧ (AddSubmonoid.closure (degreeOfAddEquiv e '' (B \ {0})) : Set (σ →₀ ℕ)) =
        {a : σ →₀ ℕ | ∃ f ∈ A, f ≠ 0 ∧ degreeOfAddEquiv e f = a} := by
  rw [(oppositeDegreeValuationOfAddEquiv e k).isSubalgebraKhovanskiiBasis_iff_closure_eq]
  refine and_congr_right fun _ ↦ ?_
  let negEmbed : (σ →₀ ℕ) →+ e.SignedSyn := -e.coeSignedSyn
  have hneg_apply : ∀ a : σ →₀ ℕ, negEmbed a = -e.coeSignedSyn a := fun _ ↦ rfl
  have hneg_inj : Function.Injective negEmbed := fun _ _ h ↦ e.coeSignedSyn_injective (neg_inj.mp h)
  have himg_gen : {γ : e.SignedSyn | ∃ b ∈ B, b ≠ 0 ∧
        oppositeDegreeValuationOfAddEquiv e k b = (γ : WithTop e.SignedSyn)} =
      negEmbed '' (degreeOfAddEquiv e '' (B \ {0})) := Set.ext fun _ ↦
    ⟨fun ⟨b, hbB, hb0, hvb⟩ ↦ ⟨degreeOfAddEquiv e b, ⟨b, ⟨hbB, hb0⟩, rfl⟩,
      (hneg_apply _).trans (WithTop.coe_eq_coe.mp
        ((oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hb0).symm.trans hvb))⟩,
    fun ⟨a, ⟨b, ⟨hbB, hb0⟩, hdeg⟩, hna⟩ ↦ by
      subst hdeg; subst hna
      exact ⟨b, hbB, hb0, oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hb0⟩⟩
  have himg_semi : (((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).semigroup :
        Set e.SignedSyn) =
      negEmbed '' {a : σ →₀ ℕ | ∃ f ∈ A, f ≠ 0 ∧ degreeOfAddEquiv e f = a} := by
    ext γ
    rw [SetLike.mem_coe,
      ((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).mem_semigroup_iff]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨a, ⟨f, hfA, hf0, hdeg⟩, hγ⟩ ↦ ?_⟩
    · have hf0 : f.1 ≠ 0 := fun h0 ↦ WithTop.top_ne_coe <| by
        rwa [AlgebraValuation.restrictSubalgebra_apply, h0,
          (oppositeDegreeValuationOfAddEquiv e k).map_zero] at hf
      rw [AlgebraValuation.restrictSubalgebra_apply,
        oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hf0, WithTop.coe_eq_coe] at hf
      exact ⟨degreeOfAddEquiv e f.1, ⟨f.1, f.2, hf0, rfl⟩, (hneg_apply _).trans hf⟩
    · exact ⟨⟨f, hfA⟩, by rw [AlgebraValuation.restrictSubalgebra_apply,
        oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero e hf0, hdeg, ← hneg_apply a, hγ]⟩
  rw [← SetLike.coe_set_eq, himg_semi, himg_gen, ← AddMonoidHom.map_mclosure,
    AddSubmonoid.coe_map]
  exact Set.image_eq_image hneg_inj

/-- **Leading-exponent characterization of Khovanskii bases (intrinsic subalgebra form).** For any
`e : (σ →₀ ℕ) ≃+ S`, `B₀ : Set A` is a Khovanskii basis of
`((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A)` iff the `e`-leading exponents of
`(Subtype.val '' B₀) \ {0}` generate `{degreeOfAddEquiv e f | f ∈ A, f ≠ 0}` as an additive
submonoid. -/
theorem isKhovanskiiBasis_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv_iff
    (e : (σ →₀ ℕ) ≃+ S) (A : Subalgebra k (MvPolynomial σ k)) (B₀ : Set A) :
    ((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).IsKhovanskiiBasis B₀ ↔
      (AddSubmonoid.closure (degreeOfAddEquiv e '' (Subtype.val '' B₀ \ {0})) : Set (σ →₀ ℕ)) =
        {a : σ →₀ ℕ | ∃ f ∈ A, f ≠ 0 ∧ degreeOfAddEquiv e f = a} := by
  rw [← (oppositeDegreeValuationOfAddEquiv e k).isSubalgebraKhovanskiiBasis_image_val_iff,
    isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff,
    and_iff_right (by rintro _ ⟨b, _, rfl⟩; exact b.2)]

end OppositeDegreeOfAddEquiv

section InfiniteVariablesCounterexample
variable (k : Type*) [Field k]

/-- On infinitely many variables `σ = ℕ`, the lexicographic additive equivalence
`toLexAddEquiv (ℕ →₀ ℕ) : (ℕ →₀ ℕ) ≃+ Lex (ℕ →₀ ℕ)` satisfies the positive-cone condition
`0 ≤ toLexAddEquiv (ℕ →₀ ℕ) a` for all `a : ℕ →₀ ℕ`. -/
theorem nonneg_toLexAddEquiv (a : ℕ →₀ ℕ) :
    0 ≤ toLexAddEquiv (ℕ →₀ ℕ) a :=
  bot_le

/-- **Infinite-variable failure of well-founded ascent.** On `σ = ℕ`, even though
`toLexAddEquiv (ℕ →₀ ℕ)` satisfies `0 ≤ toLexAddEquiv (ℕ →₀ ℕ) a` for all `a`, the valuation
semigroup of `oppositeDegreeValuationOfAddEquiv (toLexAddEquiv (ℕ →₀ ℕ)) k` is not well-founded
under `(· > ·)`, witnessed by the strictly increasing valuation sequence of `X n`. -/
theorem not_wellFoundedGT_semigroup_oppositeDegreeValuationOfAddEquiv_toLexAddEquiv :
    ¬ WellFoundedGT
        (oppositeDegreeValuationOfAddEquiv (toLexAddEquiv (ℕ →₀ ℕ)) k).semigroup := by
  intro hwf
  let e : (ℕ →₀ ℕ) ≃+ Lex (ℕ →₀ ℕ) := toLexAddEquiv (ℕ →₀ ℕ)
  let seq : ℕ → (oppositeDegreeValuationOfAddEquiv e k).semigroup := fun n ↦
    ⟨-e.coeSignedSyn (Finsupp.single n 1),
      (mem_semigroup_oppositeDegreeValuationOfAddEquiv_iff (k := k) e).mpr
        ⟨Finsupp.single n 1, rfl⟩⟩
  have hstep : ∀ n : ℕ, seq n < seq (n + 1) := fun n ↦ by
    change -e.coeSignedSyn (Finsupp.single n 1) < -e.coeSignedSyn (Finsupp.single (n + 1) 1)
    rw [neg_lt_neg_iff, e.coeSignedSyn_lt_coeSignedSyn_iff]
    exact Finsupp.Lex.single_lt_iff.mpr (Nat.lt_succ_self n)
  have hwf' : WellFounded (fun x y : (oppositeDegreeValuationOfAddEquiv e k).semigroup ↦ x > y) :=
    hwf
  obtain ⟨n, hn⟩ := @WellFounded.not_rel_apply_succ _
    (fun x y : (oppositeDegreeValuationOfAddEquiv e k).semigroup ↦ x > y) hwf' seq
  exact hn (hstep n)

end InfiniteVariablesCounterexample
end MvPolynomial
