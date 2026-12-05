module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Half-Integer Theta Characteristics, Arf Parity, and Moret–Bailly Weights on Siegel Space

For a finite index type `I`, this module develops the combinatorial theory of half-integer theta
characteristics, their Arf parity enumeration, the Siegel real-coordinate transformation on
`Matrix.SiegelUpperHalfSpace I`, and the Moret–Bailly Hermitian metric weight factor:

1. **Half-integer theta characteristics and parity (`ThetaCharacteristic`, `thetaCharParity`)**:
   representations `(a, b) : (I → ZMod 2) × (I → ZMod 2)`, parity `e(a, b) = ∑ i, a i * b i`,
   even and odd characteristic predicates `IsEvenThetaChar` and `IsOddThetaChar` with decidability
   and parity-addition formulas, and non-vacuity / non-tautology witnesses.
2. **Exact Arf parity enumeration**: total count `2 ^ (2 * |I|)` and exact even/odd counts
   `2 ^ (2 * |I| - 1) + 2 ^ (|I| - 1)` and `2 ^ (|I| - 1) * (2 ^ |I| - 1)` for `1 ≤ |I|` (as
   well as the general doubled identities `2 * E = 2 ^ (2 * |I|) + 2 ^ |I|` and
   `2 * O = 2 ^ (2 * |I|) - 2 ^ |I|` valid for all `|I| ≥ 0`), proved via inductive coordinate
   splitting.
3. **Siegel real-coordinate transformation**: invertibility and positive definiteness of
   `τ.im⁻¹` for `τ : Matrix.SiegelUpperHalfSpace I`, real coordinates `τ.coordY1 y = τ.im⁻¹ *ᵥ y`
   and `τ.coordX1 x y = x - τ.re *ᵥ (τ.coordY1 y)`, complex reconstruction
   `x + i y = x₁ + τ y₁`, and the quadratic-form identity
   `y ⬝ᵥ (τ.im⁻¹ *ᵥ y) = y₁ ⬝ᵥ (τ.im *ᵥ y₁)`.
4. **Moret–Bailly metric weight (`SiegelUpperHalfSpace.moretBaillyWeight`)**: the positive real
   weight `(\det \mathrm{Im}\,\tau)^{1/4} \exp(-\pi {}^t y (\mathrm{Im}\,\tau)^{-1} y)`, its
   logarithm, basepoint evaluation at `Complex.I • 1`, and its products and powers over all even
   theta characteristics.

## Main declarations

- `Matrix.ThetaCharacteristic`, `Matrix.thetaCharParity`, `Matrix.thetaCharParity_add`,
  `Matrix.IsEvenThetaChar`, `Matrix.IsOddThetaChar`,
  `Matrix.isOddThetaChar_iff_not_isEvenThetaChar`, `Matrix.exists_isOddThetaChar`.
- `Matrix.card_thetaCharacteristic`, `Matrix.card_evenThetaChar_add_card_oddThetaChar`,
  `Matrix.card_evenThetaChar_eq_card_oddThetaChar_add`, `Matrix.two_mul_card_evenThetaChar`,
  `Matrix.two_mul_card_oddThetaChar`, `Matrix.card_evenThetaChar`, `Matrix.card_oddThetaChar`.
- `Matrix.SiegelUpperHalfSpace.im_posDef`, `Matrix.SiegelUpperHalfSpace.isUnit_im`,
  `Matrix.SiegelUpperHalfSpace.det_im_pos`, `Matrix.SiegelUpperHalfSpace.posDef_im_inv`,
  `Matrix.SiegelUpperHalfSpace.isSymm_im_inv`, `Matrix.SiegelUpperHalfSpace.coordY1`,
  `Matrix.SiegelUpperHalfSpace.coordX1`, `Matrix.SiegelUpperHalfSpace.coord_reconstruction`,
  `Matrix.SiegelUpperHalfSpace.dotProduct_im_inv_eq_coordY1`,
  `Matrix.SiegelUpperHalfSpace.dotProduct_im_inv_nonneg`,
  `Matrix.SiegelUpperHalfSpace.dotProduct_im_inv_pos`.
- `Matrix.SiegelUpperHalfSpace.moretBaillyWeight`,
  `Matrix.SiegelUpperHalfSpace.moretBaillyWeight_pos`,
  `Matrix.SiegelUpperHalfSpace.moretBaillyWeight_zero`,
  `Matrix.SiegelUpperHalfSpace.moretBaillyWeight_eq_coordY1`,
  `Matrix.SiegelUpperHalfSpace.log_moretBaillyWeight`,
  `Matrix.SiegelUpperHalfSpace.moretBaillyWeight_imagOne`,
  `Matrix.SiegelUpperHalfSpace.prod_moretBaillyWeight_zero_evenThetaChar`,
  `Matrix.SiegelUpperHalfSpace.prod_moretBaillyWeight_zero_evenThetaChar_of_one_le`,
  `Matrix.SiegelUpperHalfSpace.log_moretBaillyWeight_zero_pow_two_mul_card_even`,
  `Matrix.SiegelUpperHalfSpace.log_moretBaillyWeight_zero_pow_two_mul_card_even_of_one_le`.
-/

public section

namespace Matrix

/-! ### 1. Half-Integer Theta Characteristics and Parity -/

/-- A half-integer theta characteristic indexed by `I`, represented as a pair `(a, b)` of vectors
in `I → ZMod 2` corresponding to `(1/2) a, (1/2) b ∈ ((1/2) ℤ / ℤ)^I`. -/
abbrev ThetaCharacteristic (I : Type*) := (I → ZMod 2) × (I → ZMod 2)

section ThetaCharacteristics

variable {I : Type*} [Fintype I]

/-- The parity `e(a, b) = ∑ i, a i * b i ∈ ZMod 2` of a half-integer theta characteristic
`c = (a, b)`. -/
def thetaCharParity (c : ThetaCharacteristic I) : ZMod 2 :=
  ∑ i : I, c.1 i * c.2 i

theorem thetaCharParity_def (c : ThetaCharacteristic I) :
    thetaCharParity c = ∑ i : I, c.1 i * c.2 i := (rfl)

@[simp, grind =] theorem thetaCharParity_mk (a b : I → ZMod 2) :
    thetaCharParity (a, b) = ∑ i : I, a i * b i := (rfl)

@[simp] theorem thetaCharParity_zero : thetaCharParity (0 : ThetaCharacteristic I) = 0 := by
  simp [thetaCharParity_def]

/-- Quadratic bilinear expansion for `Matrix.thetaCharParity` under addition of characteristics. -/
theorem thetaCharParity_add (c₁ c₂ : ThetaCharacteristic I) :
    thetaCharParity (c₁ + c₂) =
      thetaCharParity c₁ + thetaCharParity c₂ + ∑ i : I, (c₁.1 i * c₂.2 i + c₂.1 i * c₁.2 i) := by
  simp only [thetaCharParity_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Reindexing across an index equivalence preserves `Matrix.thetaCharParity`. -/
theorem thetaCharParity_comp_equiv {J : Type*} [Fintype J] (e : J ≃ I)
    (c : ThetaCharacteristic I) :
    thetaCharParity ((c.1 ∘ e, c.2 ∘ e) : ThetaCharacteristic J) = thetaCharParity c := by
  simpa only [thetaCharParity_def, Function.comp_apply] using
    Fintype.sum_equiv e (fun j ↦ c.1 (e j) * c.2 (e j)) (fun i ↦ c.1 i * c.2 i) (fun _ ↦ rfl)

/-- A half-integer theta characteristic `c` is *even* if its parity `thetaCharParity c` vanishes
in `ZMod 2`. -/
def IsEvenThetaChar (c : ThetaCharacteristic I) : Prop :=
  thetaCharParity c = 0

theorem isEvenThetaChar_def (c : ThetaCharacteristic I) :
    IsEvenThetaChar c = (thetaCharParity c = 0) := (rfl)

@[simp, grind =] theorem isEvenThetaChar_iff {c : ThetaCharacteristic I} :
    IsEvenThetaChar c ↔ thetaCharParity c = 0 := Iff.rfl

/-- Decidability of evenness for half-integer theta characteristics. -/
instance instDecidablePredIsEvenThetaChar : DecidablePred (IsEvenThetaChar (I := I)) :=
  fun c ↦ inferInstanceAs (Decidable (thetaCharParity c = 0))

/-- The zero theta characteristic `(0, 0)` is even. -/
theorem isEvenThetaChar_zero : IsEvenThetaChar (0 : ThetaCharacteristic I) := by
  simp [isEvenThetaChar_iff]

/-- A half-integer theta characteristic `c` is *odd* if its parity `thetaCharParity c` equals `1`
in `ZMod 2`. -/
def IsOddThetaChar (c : ThetaCharacteristic I) : Prop :=
  thetaCharParity c = 1

theorem isOddThetaChar_def (c : ThetaCharacteristic I) :
    IsOddThetaChar c = (thetaCharParity c = 1) := (rfl)

@[simp, grind =] theorem isOddThetaChar_iff {c : ThetaCharacteristic I} :
    IsOddThetaChar c ↔ thetaCharParity c = 1 := Iff.rfl

/-- Decidability of oddness for half-integer theta characteristics. -/
instance instDecidablePredIsOddThetaChar : DecidablePred (IsOddThetaChar (I := I)) :=
  fun c ↦ inferInstanceAs (Decidable (thetaCharParity c = 1))

/-- A half-integer theta characteristic is odd if and only if it is not even. -/
theorem isOddThetaChar_iff_not_isEvenThetaChar {c : ThetaCharacteristic I} :
    IsOddThetaChar c ↔ ¬ IsEvenThetaChar c := by
  rw [isOddThetaChar_iff, isEvenThetaChar_iff]
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (thetaCharParity c) with h | h <;> simp [h]

/-- A half-integer theta characteristic is even if and only if it is not odd. -/
theorem isEvenThetaChar_iff_not_isOddThetaChar {c : ThetaCharacteristic I} :
    IsEvenThetaChar c ↔ ¬ IsOddThetaChar c :=
  (not_iff_comm.mp isOddThetaChar_iff_not_isEvenThetaChar.symm).symm

/-- The zero theta characteristic `(0, 0)` is not odd. -/
theorem not_isOddThetaChar_zero : ¬ IsOddThetaChar (0 : ThetaCharacteristic I) := by simp

/-- Non-vacuity witness for odd theta characteristics: for every nonempty finite index set `I`,
there exists an odd half-integer theta characteristic. -/
theorem exists_isOddThetaChar [Nonempty I] : ∃ c : ThetaCharacteristic I, IsOddThetaChar c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨(fun _ ↦ 1, fun i ↦ if i = i₀ then 1 else 0), ?_⟩
  simp [isOddThetaChar_iff, thetaCharParity_mk]

/-- Non-tautology witness for even theta characteristics: for every nonempty finite index set `I`,
there exists a non-even half-integer theta characteristic. -/
theorem exists_not_isEvenThetaChar [Nonempty I] :
    ∃ c : ThetaCharacteristic I, ¬ IsEvenThetaChar c := by
  obtain ⟨c, hc⟩ := exists_isOddThetaChar (I := I)
  exact ⟨c, isOddThetaChar_iff_not_isEvenThetaChar.mp hc⟩

end ThetaCharacteristics

/-! ### 2. Exact Arf Parity Enumeration -/

section ThetaCharEnumeration

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private def thetaCharSuccEquiv (g : ℕ) :
    (ZMod 2 × ZMod 2) × ThetaCharacteristic (Fin g) ≃ ThetaCharacteristic (Fin (g + 1)) where
  toFun p := (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
  invFun c := ((c.1 0, c.2 0), (Fin.tail c.1, Fin.tail c.2))
  left_inv p := by rcases p with ⟨⟨u, v⟩, ⟨a, b⟩⟩; simp [Fin.tail_cons]
  right_inv c := by
    rcases c with ⟨a, b⟩
    exact Prod.ext (Fin.cons_self_tail a) (Fin.cons_self_tail b)

private lemma thetaCharParity_thetaCharSuccEquiv (g : ℕ)
    (p : (ZMod 2 × ZMod 2) × ThetaCharacteristic (Fin g)) :
    thetaCharParity (thetaCharSuccEquiv g p) = p.1.1 * p.1.2 + thetaCharParity p.2 := by
  rcases p with ⟨⟨u, v⟩, ⟨a, b⟩⟩
  simp only [thetaCharSuccEquiv, Equiv.coe_fn_mk, thetaCharParity_mk, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

/-- The total number of half-integer theta characteristics on a finite index set `I` is
`2 ^ (2 * Fintype.card I)`. -/
theorem card_thetaCharacteristic (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (ThetaCharacteristic I) = 2 ^ (2 * Fintype.card I) := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, two_mul, pow_add]

/-- The counts of even and odd half-integer theta characteristics sum to `2 ^ (2 * Fintype.card I)`.
-/
theorem card_evenThetaChar_add_card_oddThetaChar (I : Type*) [Fintype I] [DecidableEq I] :
    (Finset.univ.filter (IsEvenThetaChar (I := I))).card +
      (Finset.univ.filter (IsOddThetaChar (I := I))).card =
        2 ^ (2 * Fintype.card I) := by
  have hodd : Finset.univ.filter (IsOddThetaChar (I := I)) =
      Finset.univ.filter (fun c : ThetaCharacteristic I ↦ ¬ IsEvenThetaChar c) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isOddThetaChar_iff_not_isEvenThetaChar]
  rw [hodd, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_thetaCharacteristic]

private lemma card_evenThetaChar_fin_succ (g : ℕ) :
    (Finset.univ.filter (IsEvenThetaChar (I := Fin (g + 1)))).card =
      3 * (Finset.univ.filter (IsEvenThetaChar (I := Fin g))).card +
        (Finset.univ.filter (IsOddThetaChar (I := Fin g))).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Fintype.sum_equiv (thetaCharSuccEquiv g)
    (fun q ↦ if IsEvenThetaChar (thetaCharSuccEquiv g q) then 1 else 0)
    (fun c ↦ if IsEvenThetaChar c then 1 else 0) (fun _ ↦ rfl)]
  simp_rw [isEvenThetaChar_iff, thetaCharParity_thetaCharSuccEquiv, Fintype.sum_prod_type,
    sum_zmod_two, zero_mul, mul_zero, one_mul, zero_add]
  have h11 : ∀ c : ThetaCharacteristic (Fin g),
      (1 + thetaCharParity c = 0) ↔ IsOddThetaChar c := fun c ↦ by
    rw [isOddThetaChar_iff]
    exact (by decide : ∀ z : ZMod 2, 1 + z = 0 ↔ z = 1) (thetaCharParity c)
  simp only [h11, isOddThetaChar_iff]
  ring

private lemma card_evenThetaChar_fin_eq_card_oddThetaChar_add (g : ℕ) :
    (Finset.univ.filter (IsEvenThetaChar (I := Fin g))).card =
      (Finset.univ.filter (IsOddThetaChar (I := Fin g))).card + 2 ^ g := by
  induction g with
  | zero =>
    have heven : (Finset.univ.filter (IsEvenThetaChar (I := Fin 0))).card = 1 := by
      have hsub : Finset.univ.filter (IsEvenThetaChar (I := Fin 0)) = Finset.univ := by
        ext c; simp [isEvenThetaChar_iff, thetaCharParity_def]
      rw [hsub, Finset.card_univ, card_thetaCharacteristic]; simp
    have hsum := card_evenThetaChar_add_card_oddThetaChar (Fin 0)
    simp only [Fintype.card_fin, mul_zero, pow_zero] at hsum ⊢
    omega
  | succ g ih =>
    have he := card_evenThetaChar_fin_succ g
    have hsum_g := card_evenThetaChar_add_card_oddThetaChar (Fin g)
    have hsum_succ := card_evenThetaChar_add_card_oddThetaChar (Fin (g + 1))
    simp only [Fintype.card_fin] at hsum_g hsum_succ
    have hpow : 2 ^ (2 * (g + 1)) = 4 * 2 ^ (2 * g) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [hpow, ← hsum_g] at hsum_succ
    rw [pow_succ']
    omega

/-- For every finite index set `I`, the number of even half-integer theta characteristics exceeds
the number of odd half-integer theta characteristics by `2 ^ Fintype.card I`. -/
theorem card_evenThetaChar_eq_card_oddThetaChar_add (I : Type*) [Fintype I] [DecidableEq I] :
    (Finset.univ.filter (IsEvenThetaChar (I := I))).card =
      (Finset.univ.filter (IsOddThetaChar (I := I))).card + 2 ^ Fintype.card I := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eθ : ThetaCharacteristic I ≃ ThetaCharacteristic (Fin (Fintype.card I)) :=
    { toFun := fun c ↦ (c.1 ∘ e.symm, c.2 ∘ e.symm)
      invFun := fun c ↦ (c.1 ∘ e, c.2 ∘ e)
      left_inv := fun c ↦ by ext i <;> simp
      right_inv := fun c ↦ by ext i <;> simp }
  have hparity : ∀ c : ThetaCharacteristic I, thetaCharParity (eθ c) = thetaCharParity c :=
    fun c ↦ by simpa [eθ] using thetaCharParity_comp_equiv e.symm c
  have heven : (Finset.univ.filter (IsEvenThetaChar (I := I))).card =
      (Finset.univ.filter (IsEvenThetaChar (I := Fin (Fintype.card I)))).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv eθ _ _ fun c ↦ by simp [isEvenThetaChar_iff, hparity c]
  have hodd : (Finset.univ.filter (IsOddThetaChar (I := I))).card =
      (Finset.univ.filter (IsOddThetaChar (I := Fin (Fintype.card I)))).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv eθ _ _ fun c ↦ by simp [isOddThetaChar_iff, hparity c]
  rw [heven, hodd]
  exact card_evenThetaChar_fin_eq_card_oddThetaChar_add (Fintype.card I)

/-- Doubled count of even half-integer theta characteristics, valid for every finite index set `I`
(including `Fintype.card I = 0`). -/
theorem two_mul_card_evenThetaChar (I : Type*) [Fintype I] [DecidableEq I] :
    2 * (Finset.univ.filter (IsEvenThetaChar (I := I))).card =
      2 ^ (2 * Fintype.card I) + 2 ^ Fintype.card I := by
  have hsum := card_evenThetaChar_add_card_oddThetaChar I
  have hdiff := card_evenThetaChar_eq_card_oddThetaChar_add I
  omega

/-- Doubled count of odd half-integer theta characteristics, valid for every finite index set `I`
(including `Fintype.card I = 0`). -/
theorem two_mul_card_oddThetaChar (I : Type*) [Fintype I] [DecidableEq I] :
    2 * (Finset.univ.filter (IsOddThetaChar (I := I))).card =
      2 ^ (2 * Fintype.card I) - 2 ^ Fintype.card I := by
  have hsum := card_evenThetaChar_add_card_oddThetaChar I
  have hdiff := card_evenThetaChar_eq_card_oddThetaChar_add I
  omega

/-- Exact Arf enumeration of even half-integer theta characteristics for `1 ≤ Fintype.card I`
(`g = Fintype.card I`): `2 ^ (2 * g - 1) + 2 ^ (g - 1)`. -/
theorem card_evenThetaChar {I : Type*} [Fintype I] [DecidableEq I] (hI : 1 ≤ Fintype.card I) :
    (Finset.univ.filter (IsEvenThetaChar (I := I))).card =
      2 ^ (2 * Fintype.card I - 1) + 2 ^ (Fintype.card I - 1) := by
  have h2 := two_mul_card_evenThetaChar I
  have hp1 : 2 ^ (2 * Fintype.card I) = 2 * 2 ^ (2 * Fintype.card I - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp2 : 2 ^ Fintype.card I = 2 * 2 ^ (Fintype.card I - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hI]
  omega

/-- Exact Arf enumeration of odd half-integer theta characteristics for `1 ≤ Fintype.card I`
(`g = Fintype.card I`): `2 ^ (g - 1) * (2 ^ g - 1)`. -/
theorem card_oddThetaChar {I : Type*} [Fintype I] [DecidableEq I] (hI : 1 ≤ Fintype.card I) :
    (Finset.univ.filter (IsOddThetaChar (I := I))).card =
      2 ^ (Fintype.card I - 1) * (2 ^ Fintype.card I - 1) := by
  have h2 := two_mul_card_oddThetaChar I
  have hp1 : 2 ^ (2 * Fintype.card I) = 2 * 2 ^ (2 * Fintype.card I - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp2 : 2 ^ Fintype.card I = 2 * 2 ^ (Fintype.card I - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hI]
  have hp3 : 2 ^ (2 * Fintype.card I - 1) =
      2 ^ (Fintype.card I - 1) * 2 ^ Fintype.card I := by
    rw [← pow_add, show Fintype.card I - 1 + Fintype.card I = 2 * Fintype.card I - 1 by omega]
  have hfact : 2 ^ (Fintype.card I - 1) * 2 ^ Fintype.card I - 2 ^ (Fintype.card I - 1) =
      2 ^ (Fintype.card I - 1) * (2 ^ Fintype.card I - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hp1, hp2, hp3, ← Nat.mul_sub_left_distrib, hfact] at h2
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2

/-- On an empty index set `I`, there is `1` even theta characteristic (namely `(0, 0)`). -/
theorem card_evenThetaChar_of_isEmpty (I : Type*) [Fintype I] [DecidableEq I] [IsEmpty I] :
    (Finset.univ.filter (IsEvenThetaChar (I := I))).card = 1 := by
  simp [isEvenThetaChar_iff, thetaCharParity_def]

/-- On an empty index set `I`, there are `0` odd theta characteristics. -/
theorem card_oddThetaChar_of_isEmpty (I : Type*) [Fintype I] [DecidableEq I] [IsEmpty I] :
    (Finset.univ.filter (IsOddThetaChar (I := I))).card = 0 := by
  simp [isOddThetaChar_iff, thetaCharParity_def]

end ThetaCharEnumeration

/-! ### 3. Siegel Real-Coordinate Transformation and Positive-Definite Imaginary Inverse -/

namespace SiegelUpperHalfSpace

section ImPosDef
variable {I : Type*} [Fintype I]

/-- The entrywise imaginary part `τ.im` of `τ : Matrix.SiegelUpperHalfSpace I` is positive
definite. -/
theorem im_posDef (τ : SiegelUpperHalfSpace I) : τ.im.PosDef := τ.im_def ▸ τ.posDef_im

end ImPosDef

section RealCoordinates
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The imaginary part `τ.im` of `τ : Matrix.SiegelUpperHalfSpace I` is invertible. -/
theorem isUnit_im (τ : SiegelUpperHalfSpace I) : IsUnit τ.im := τ.im_posDef.isUnit

/-- The determinant of `τ.im` is strictly positive on `Matrix.SiegelUpperHalfSpace I`. -/
theorem det_im_pos (τ : SiegelUpperHalfSpace I) : 0 < τ.im.det := τ.im_posDef.det_pos

/-- The determinant of `τ.im` is nonzero on `Matrix.SiegelUpperHalfSpace I`. -/
theorem det_im_ne_zero (τ : SiegelUpperHalfSpace I) : τ.im.det ≠ 0 := τ.det_im_pos.ne'

/-- The determinant of `τ.im` is a unit in `ℝ`. -/
theorem isUnit_det_im (τ : SiegelUpperHalfSpace I) : IsUnit τ.im.det := τ.det_im_ne_zero.isUnit

/-- The inverse imaginary part `τ.im⁻¹` is positive definite on `Matrix.SiegelUpperHalfSpace I`. -/
theorem posDef_im_inv (τ : SiegelUpperHalfSpace I) : τ.im⁻¹.PosDef := τ.im_posDef.inv

/-- The inverse imaginary part `τ.im⁻¹` is symmetric on `Matrix.SiegelUpperHalfSpace I`. -/
theorem isSymm_im_inv (τ : SiegelUpperHalfSpace I) : τ.im⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, τ.isSymm_im.eq]

@[simp] theorem im_mul_im_inv (τ : SiegelUpperHalfSpace I) : τ.im * τ.im⁻¹ = 1 :=
  mul_nonsing_inv τ.im τ.isUnit_det_im

@[simp] theorem im_inv_mul_im (τ : SiegelUpperHalfSpace I) : τ.im⁻¹ * τ.im = 1 :=
  nonsing_inv_mul τ.im τ.isUnit_det_im

@[simp] theorem re_imagOne : (imagOne : SiegelUpperHalfSpace I).re = 0 := by
  ext i j; by_cases hij : i = j <;> simp [re_apply, hij]

@[simp] theorem im_imagOne : (imagOne : SiegelUpperHalfSpace I).im = 1 := by
  ext i j; by_cases hij : i = j <;> simp [im_apply, Matrix.one_apply, hij]

/-- The Siegel real-coordinate imaginary component `y₁ = (Im τ)⁻¹ y` associated to
`y : I → ℝ`. -/
noncomputable def coordY1 (τ : SiegelUpperHalfSpace I) (y : I → ℝ) : I → ℝ :=
  τ.im⁻¹ *ᵥ y

theorem coordY1_def (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    τ.coordY1 y = τ.im⁻¹ *ᵥ y := (rfl)

@[simp, grind =] theorem coordY1_apply (τ : SiegelUpperHalfSpace I) (y : I → ℝ) (i : I) :
    τ.coordY1 y i = (τ.im⁻¹ *ᵥ y) i := (rfl)

@[simp] theorem coordY1_zero (τ : SiegelUpperHalfSpace I) : τ.coordY1 0 = 0 := by
  simp [coordY1_def]

/-- `SiegelUpperHalfSpace.coordY1` is additive in `y`. -/
theorem coordY1_add (τ : SiegelUpperHalfSpace I) (y₁ y₂ : I → ℝ) :
    τ.coordY1 (y₁ + y₂) = τ.coordY1 y₁ + τ.coordY1 y₂ := by simp [coordY1_def, mulVec_add]

/-- `SiegelUpperHalfSpace.coordY1` is `ℝ`-homogeneous in `y`. -/
theorem coordY1_smul (τ : SiegelUpperHalfSpace I) (c : ℝ) (y : I → ℝ) :
    τ.coordY1 (c • y) = c • τ.coordY1 y := by simp [coordY1_def, mulVec_smul]

@[simp] theorem im_mulVec_coordY1 (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    τ.im *ᵥ τ.coordY1 y = y := by
  rw [coordY1_def, mulVec_mulVec, im_mul_im_inv, one_mulVec]

@[simp] theorem coordY1_im_mulVec (τ : SiegelUpperHalfSpace I) (y₁ : I → ℝ) :
    τ.coordY1 (τ.im *ᵥ y₁) = y₁ := by
  rw [coordY1_def, mulVec_mulVec, im_inv_mul_im, one_mulVec]

/-- The Siegel real-coordinate real component `x₁ = x - (Re τ) (Im τ)⁻¹ y` associated to
`x, y : I → ℝ`. -/
noncomputable def coordX1 (τ : SiegelUpperHalfSpace I) (x y : I → ℝ) : I → ℝ :=
  x - τ.re *ᵥ (τ.coordY1 y)

theorem coordX1_def (τ : SiegelUpperHalfSpace I) (x y : I → ℝ) :
    τ.coordX1 x y = x - τ.re *ᵥ (τ.coordY1 y) := (rfl)

@[simp, grind =] theorem coordX1_apply (τ : SiegelUpperHalfSpace I) (x y : I → ℝ) (i : I) :
    τ.coordX1 x y i = x i - (τ.re *ᵥ τ.coordY1 y) i := (rfl)

@[simp] theorem coordX1_zero_snd (τ : SiegelUpperHalfSpace I) (x : I → ℝ) :
    τ.coordX1 x 0 = x := by simp [coordX1_def]

/-- Reconstruction identity for the Siegel real coordinate transformation:
`x + i y = x₁ + τ y₁` where `y₁ = (Im τ)⁻¹ y` and `x₁ = x - (Re τ) y₁`. -/
theorem coord_reconstruction (τ : SiegelUpperHalfSpace I) (x y : I → ℝ) :
    (fun i ↦ ((x i : ℂ) + Complex.I * (y i : ℂ))) =
      (fun i ↦ (τ.coordX1 x y i : ℂ)) + τ.val *ᵥ (fun i ↦ (τ.coordY1 y i : ℂ)) := by
  ext i
  have hy : (τ.im *ᵥ τ.coordY1 y) i = y i := congrFun (τ.im_mulVec_coordY1 y) i
  simp only [Pi.add_apply, coordX1_apply, mulVec, dotProduct, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_mul]
  have hsplit : ∑ j : I, τ.val i j * (τ.coordY1 y j : ℂ) =
      ∑ j : I, ((τ.re i j : ℂ) * (τ.coordY1 y j : ℂ) +
        Complex.I * ((τ.im i j : ℂ) * (τ.coordY1 y j : ℂ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [τ.re_apply, τ.im_apply]
    apply Complex.ext <;> simp
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have himsum : ∑ j : I, (τ.im i j : ℂ) * (τ.coordY1 y j : ℂ) = (y i : ℂ) := by
    rw [← hy]; simp [mulVec, dotProduct]
  rw [himsum]
  ring

/-- Quadratic-form change-of-variables identity:
`y ⬝ᵥ ((Im τ)⁻¹ *ᵥ y) = y₁ ⬝ᵥ (Im τ *ᵥ y₁)` where `y₁ = τ.coordY1 y`. -/
theorem dotProduct_im_inv_eq_coordY1 (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    y ⬝ᵥ (τ.im⁻¹ *ᵥ y) = (τ.coordY1 y) ⬝ᵥ (τ.im *ᵥ (τ.coordY1 y)) := by
  rw [im_mulVec_coordY1, coordY1_def, _root_.dotProduct_comm]

/-- Nonnegativity of the inverse-imaginary quadratic form `y ⬝ᵥ (τ.im⁻¹ *ᵥ y)` on `I → ℝ`. -/
theorem dotProduct_im_inv_nonneg (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    0 ≤ y ⬝ᵥ (τ.im⁻¹ *ᵥ y) := by
  simpa using τ.posDef_im_inv.posSemidef.dotProduct_mulVec_nonneg y

/-- Strict positivity of the inverse-imaginary quadratic form `y ⬝ᵥ (τ.im⁻¹ *ᵥ y)` for nonzero
`y : I → ℝ`. -/
theorem dotProduct_im_inv_pos (τ : SiegelUpperHalfSpace I) {y : I → ℝ} (hy : y ≠ 0) :
    0 < y ⬝ᵥ (τ.im⁻¹ *ᵥ y) := by
  simpa using τ.posDef_im_inv.dotProduct_mulVec_pos hy

/-! ### 4. Moret–Bailly Metric Weight on the Siegel Upper Half-Space -/

/-- The Moret–Bailly Hermitian metric weight factor
`(\det \mathrm{Im}\,\tau)^{1/4} \exp(-\pi {}^t y (\mathrm{Im}\,\tau)^{-1} y)` on
`Matrix.SiegelUpperHalfSpace I` at `y : I → ℝ`. -/
noncomputable def moretBaillyWeight (τ : SiegelUpperHalfSpace I) (y : I → ℝ) : ℝ :=
  (τ.im.det) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * (y ⬝ᵥ (τ.im⁻¹ *ᵥ y)))

theorem moretBaillyWeight_def (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    τ.moretBaillyWeight y =
      (τ.im.det) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * (y ⬝ᵥ (τ.im⁻¹ *ᵥ y))) := (rfl)

/-- The Moret–Bailly metric weight `τ.moretBaillyWeight y` is strictly positive for all
`τ : Matrix.SiegelUpperHalfSpace I` and `y : I → ℝ`. -/
theorem moretBaillyWeight_pos (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    0 < τ.moretBaillyWeight y := by
  rw [moretBaillyWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos τ.det_im_pos _) (Real.exp_pos _)

/-- At `y = 0`, the Moret–Bailly metric weight reduces to `(τ.im.det) ^ ((1 : ℝ) / 4)`. -/
@[simp] theorem moretBaillyWeight_zero (τ : SiegelUpperHalfSpace I) :
    τ.moretBaillyWeight 0 = (τ.im.det) ^ ((1 : ℝ) / 4) := by simp [moretBaillyWeight_def]

/-- Expression of the Moret–Bailly metric weight in terms of the Siegel coordinate `τ.coordY1 y`.
-/
theorem moretBaillyWeight_eq_coordY1 (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    τ.moretBaillyWeight y =
      (τ.im.det) ^ ((1 : ℝ) / 4) *
        Real.exp (-Real.pi * ((τ.coordY1 y) ⬝ᵥ (τ.im *ᵥ (τ.coordY1 y)))) := by
  rw [moretBaillyWeight_def, dotProduct_im_inv_eq_coordY1]

/-- Logarithm of the Moret–Bailly metric weight. -/
theorem log_moretBaillyWeight (τ : SiegelUpperHalfSpace I) (y : I → ℝ) :
    Real.log (τ.moretBaillyWeight y) =
      (1 / 4 : ℝ) * Real.log (τ.im.det) - Real.pi * (y ⬝ᵥ (τ.im⁻¹ *ᵥ y)) := by
  rw [moretBaillyWeight_def, Real.log_mul (Real.rpow_pos_of_pos τ.det_im_pos _).ne'
    (Real.exp_pos _).ne', Real.log_rpow τ.det_im_pos, Real.log_exp]
  ring

/-- At the basepoint `imagOne = Complex.I • 1`, the Moret–Bailly weight reduces to the standard
Gaussian `Real.exp (-Real.pi * (y ⬝ᵥ y))`. -/
@[simp] theorem moretBaillyWeight_imagOne (y : I → ℝ) :
    (imagOne : SiegelUpperHalfSpace I).moretBaillyWeight y = Real.exp (-Real.pi * (y ⬝ᵥ y)) := by
  simp [moretBaillyWeight_def]

/-- Product of squared Moret–Bailly weights at `y = 0` over all even half-integer theta
characteristics equals `(τ.im.det) ^ (cardEven / 2)`. -/
theorem prod_moretBaillyWeight_zero_evenThetaChar (τ : SiegelUpperHalfSpace I) :
    ∏ _c ∈ Finset.univ.filter (IsEvenThetaChar (I := I)), (τ.moretBaillyWeight 0) ^ 2 =
      (τ.im.det) ^ (((Finset.univ.filter (IsEvenThetaChar (I := I))).card : ℝ) / 2) := by
  rw [Finset.prod_const, moretBaillyWeight_zero, ← pow_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul τ.det_im_pos.le]
  congr 1; push_cast; ring

/-- For `1 ≤ Fintype.card I`, the product of squared Moret–Bailly weights at `y = 0` over all even
theta characteristics equals `(τ.im.det) ^ ((2 ^ (2 * g - 1) + 2 ^ (g - 1)) / 2)` where
`g = Fintype.card I`. -/
theorem prod_moretBaillyWeight_zero_evenThetaChar_of_one_le (τ : SiegelUpperHalfSpace I)
    (hI : 1 ≤ Fintype.card I) :
    ∏ _c ∈ Finset.univ.filter (IsEvenThetaChar (I := I)), (τ.moretBaillyWeight 0) ^ 2 =
      (τ.im.det) ^
        (((2 : ℝ) ^ (2 * Fintype.card I - 1) + (2 : ℝ) ^ (Fintype.card I - 1)) / 2) := by
  rw [prod_moretBaillyWeight_zero_evenThetaChar, card_evenThetaChar hI]
  push_cast; rfl

/-- Logarithmic form of the Moret–Bailly zero-weight power over twice the number of even
half-integer theta characteristics. -/
theorem log_moretBaillyWeight_zero_pow_two_mul_card_even (τ : SiegelUpperHalfSpace I) :
    Real.log ((τ.moretBaillyWeight 0) ^
        (2 * (Finset.univ.filter (IsEvenThetaChar (I := I))).card)) =
      ((Finset.univ.filter (IsEvenThetaChar (I := I))).card : ℝ) / 2 * Real.log (τ.im.det) := by
  rw [Real.log_pow, log_moretBaillyWeight]
  simp only [dotProduct_zero, mulVec_zero, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For `1 ≤ Fintype.card I`, logarithmic evaluation of the Moret–Bailly zero-weight power over
twice the number of even half-integer theta characteristics (`g = Fintype.card I`). -/
theorem log_moretBaillyWeight_zero_pow_two_mul_card_even_of_one_le (τ : SiegelUpperHalfSpace I)
    (hI : 1 ≤ Fintype.card I) :
    Real.log ((τ.moretBaillyWeight 0) ^
        (2 * (Finset.univ.filter (IsEvenThetaChar (I := I))).card)) =
      (((2 : ℝ) ^ (2 * Fintype.card I - 1) + (2 : ℝ) ^ (Fintype.card I - 1)) / 2) *
        Real.log (τ.im.det) := by
  rw [log_moretBaillyWeight_zero_pow_two_mul_card_even, card_evenThetaChar hI]; push_cast; rfl

end RealCoordinates

end SiegelUpperHalfSpace

end Matrix
