module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Colored Permutations and Wreath-Product Structure

This module defines the group of `c`-colored permutations on `n` letters
(`PaperLib.ColoredPerm c n`, modeling $G_{c,n} \cong C_c \wr S_n$), proves its finite cardinality
$c^n n!$, develops its group structure, underlying permutation projection
`PaperLib.ColoredPerm.permHom`, color sum `PaperLib.ColoredPerm.colorSum`, faithful imprimitive
action `PaperLib.ColoredPerm.toPermHom` on `Fin n × Fin c`, canonical wreath-product isomorphism
`PaperLib.ColoredPerm.wreathEquiv`, specializations to `Equiv.Perm` (`c = 1`) and `SignedPerm`
(`c = 2`), the total ordering on colored letters
$1^{[c-1]} < \dots < n^{[c-1]} < \dots < 1^{[1]} < \dots < n^{[1]} < 1 < \dots < n$, and the
canonical embedding `PaperLib.ColoredPerm.embedSucc` from `n` to `n + 1` letters.

## Main definitions

- `PaperLib.ColoredPerm`: `c`-colored permutations on `Fin n` (`perm : Equiv.Perm (Fin n)` and
  `color : Fin n → Fin c`).
- `PaperLib.ColoredPerm.equivProd`, `PaperLib.ColoredPerm.instGroup`: equivalence with
  `Equiv.Perm (Fin n) × (Fin n → Fin c)` and the wreath-product group structure on
  `PaperLib.ColoredPerm c n`.
- `PaperLib.ColoredPerm.permHom`: forgetful group homomorphism to `Equiv.Perm (Fin n)`.
- `PaperLib.ColoredPerm.colorSum`: total color weight $\mathrm{col}(\pi) = \sum_i t_i$.
- `PaperLib.ColoredPerm.toPermHom`, `PaperLib.ColoredPerm.wreathEquiv`: imprimitive permutation
  representation on `Fin n × Fin c` and isomorphism with
  `TauCeti.WreathProduct (Multiplicative (Fin c)) (Fin n)`.
- `PaperLib.ColoredPerm.equivPerm`, `PaperLib.ColoredPerm.equivSignedPerm`: canonical group
  isomorphisms `PaperLib.ColoredPerm 1 n ≃* Equiv.Perm (Fin n)` and
  `PaperLib.ColoredPerm 2 n ≃* SignedPerm n`.
- `PaperLib.ColoredPerm.letter`, `PaperLib.ColoredPerm.uncoloredLetter`: colored-letter embedding
  into the total order `(Fin c)ᵒᵈ ×ₗ Fin n`.
- `PaperLib.ColoredPerm.embedSucc`: canonical group embedding
  `PaperLib.ColoredPerm c n →* PaperLib.ColoredPerm c (n + 1)` fixing `Fin.last n` with color
  `0`.

## Main results

- `PaperLib.ColoredPerm.card_eq`: cardinality `c ^ n * n!`.
- `PaperLib.ColoredPerm.permHom_surjective`, `PaperLib.ColoredPerm.toPermHom_injective`:
  surjectivity of `permHom` and injectivity of `toPermHom`.
- `PaperLib.ColoredPerm.colorSum_one`, `PaperLib.ColoredPerm.colorSum_of_c_one`,
  `PaperLib.ColoredPerm.colorSum_le`: color-sum identities and sharp upper bound `n * (c - 1)`.
- `PaperLib.ColoredPerm.letter_lt_letter_iff`, `PaperLib.ColoredPerm.letter_eq_iff`,
  `PaperLib.ColoredPerm.letter_lt_uncoloredLetter_iff`,
  `PaperLib.ColoredPerm.uncoloredLetter_lt_letter_iff`,
  `PaperLib.ColoredPerm.letter_eq_uncoloredLetter_iff`,
  `PaperLib.ColoredPerm.letter_injective`, `PaperLib.ColoredPerm.letter_one`: order, equality,
  and injectivity laws on colored letters.
- `PaperLib.ColoredPerm.embedSucc_injective`, `PaperLib.ColoredPerm.embedSucc_colorSum`:
  injectivity and color-sum preservation of `embedSucc`.
- `PaperLib.ColoredPerm.exists_not_comm_finThreeTwo`: non-commutativity of
  `PaperLib.ColoredPerm 3 2`.

## References

- Ron M. Adin and Yuval Roichman, *The Flag Major Index and Group Actions on Polynomial Rings*,
  European Journal of Combinatorics (2001), doi:`10.1006/eujc.2000.0469`.
- Anders Björner and Francesco Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in
  Mathematics 231, Springer (2005), ISBN `3-540-44238-3`.
- Miklós Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC (2022),
  doi:`10.1201/9780429274107`.
- James Haglund, Nicholas Loehr, and Jeffrey B. Remmel, *Statistics on wreath products, perfect
  matchings, and signed words*, European Journal of Combinatorics (2005),
  doi:`10.1016/j.ejc.2004.06.004`.
- Einar Steingrímsson, *Permutation Statistics of Indexed Permutations*, European Journal of
  Combinatorics (1994), doi:`10.1006/eujc.1994.1021`.
-/

public section

namespace PaperLib

/-- A `c`-colored permutation on `n` elements (element of the wreath-product group
$G_{c,n} \cong C_c \wr S_n$), given by an underlying permutation `perm : Equiv.Perm (Fin n)` and a
color assignment `color : Fin n → Fin c`. -/
@[ext]
structure ColoredPerm (c n : ℕ) where
  /-- The underlying permutation on `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The color assigned to each position `i : Fin n`. -/
  color : Fin n → Fin c

namespace ColoredPerm

section BasicAndGroup

/-- Equivalence between `ColoredPerm c n` and `Equiv.Perm (Fin n) × (Fin n → Fin c)`. -/
@[expose] def equivProd (c n : ℕ) :
    ColoredPerm c n ≃ Equiv.Perm (Fin n) × (Fin n → Fin c) where
  toFun π := (π.perm, π.color)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivProd_apply {c n : ℕ} (π : ColoredPerm c n) :
    equivProd c n π = (π.perm, π.color) := rfl

@[simp, grind =] lemma equivProd_symm_apply {c n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → Fin c)) :
    (equivProd c n).symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `ColoredPerm c n` via its underlying permutation and color vector. -/
instance instDecidableEq (c n : ℕ) : DecidableEq (ColoredPerm c n) :=
  fun a b ↦ decidable_of_iff (a.perm = b.perm ∧ a.color = b.color)
    ⟨fun ⟨hp, hc⟩ ↦ ColoredPerm.ext hp hc, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite type structure on `ColoredPerm c n` induced by `Equiv.Perm (Fin n) × (Fin n → Fin c)`.
-/
instance instFintype (c n : ℕ) : Fintype (ColoredPerm c n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → Fin c)) (equivProd c n).symm

/-- The cardinality of `ColoredPerm c n` is `c ^ n * n!`. -/
@[simp] theorem card_eq (c n : ℕ) : Fintype.card (ColoredPerm c n) = c ^ n * n.factorial := by
  rw [Fintype.card_congr (equivProd c n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- The wreath-product group structure on `ColoredPerm c n` ($G_{c,n} \cong C_c \wr S_n$). -/
instance instGroup (c n : ℕ) [NeZero c] : Group (ColoredPerm c n) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.perm * b.perm, fun i ↦ a.color (b.perm i) + b.color i⟩
  inv a := ⟨a.perm⁻¹, fun i ↦ -(a.color (a.perm⁻¹ i))⟩
  mul_assoc a b d := ColoredPerm.ext (mul_assoc a.perm b.perm d.perm) (funext fun i ↦ by
    change (a.color (b.perm (d.perm i)) + b.color (d.perm i)) + d.color i =
        a.color ((b.perm * d.perm) i) + (b.color (d.perm i) + d.color i)
    rw [Equiv.Perm.mul_apply, add_assoc])
  one_mul a := ColoredPerm.ext (one_mul a.perm) (funext fun i ↦ zero_add (a.color i))
  mul_one a := ColoredPerm.ext (mul_one a.perm) (funext fun i ↦ by
    change a.color ((1 : Equiv.Perm (Fin n)) i) + 0 = a.color i
    rw [Equiv.Perm.one_apply, add_zero])
  inv_mul_cancel a := ColoredPerm.ext (inv_mul_cancel a.perm) (funext fun i ↦ by
    change -(a.color (a.perm⁻¹ (a.perm i))) + a.color i = 0
    simp)

/-- Default element of `ColoredPerm c n` is the identity colored permutation `1`. -/
instance instInhabited (c n : ℕ) [NeZero c] : Inhabited (ColoredPerm c n) := ⟨1⟩

lemma one_def (c n : ℕ) [NeZero c] : (1 : ColoredPerm c n) = ⟨1, 0⟩ := rfl

lemma mul_def {c n : ℕ} [NeZero c] (a b : ColoredPerm c n) :
    a * b = ⟨a.perm * b.perm, fun i ↦ a.color (b.perm i) + b.color i⟩ := rfl

lemma inv_def {c n : ℕ} [NeZero c] (a : ColoredPerm c n) :
    a⁻¹ = ⟨a.perm⁻¹, fun i ↦ -(a.color (a.perm⁻¹ i))⟩ := rfl

@[simp, grind =] lemma one_perm (c n : ℕ) [NeZero c] : (1 : ColoredPerm c n).perm = 1 := rfl

@[simp, grind =] lemma one_color (c n : ℕ) [NeZero c] (i : Fin n) :
    (1 : ColoredPerm c n).color i = 0 := rfl

@[simp, grind =] lemma mul_perm {c n : ℕ} [NeZero c] (a b : ColoredPerm c n) :
    (a * b).perm = a.perm * b.perm := rfl

@[simp, grind =] lemma mul_color {c n : ℕ} [NeZero c] (a b : ColoredPerm c n) (i : Fin n) :
    (a * b).color i = a.color (b.perm i) + b.color i := rfl

@[simp, grind =] lemma inv_perm {c n : ℕ} [NeZero c] (a : ColoredPerm c n) :
    a⁻¹.perm = a.perm⁻¹ := rfl

@[simp, grind =] lemma inv_color {c n : ℕ} [NeZero c] (a : ColoredPerm c n) (i : Fin n) :
    a⁻¹.color i = -(a.color (a.perm⁻¹ i)) := rfl

/-- The canonical surjective group homomorphism `ColoredPerm c n →* Equiv.Perm (Fin n)` forgetting
the colors. -/
def permHom (c n : ℕ) [NeZero c] : ColoredPerm c n →* Equiv.Perm (Fin n) where
  toFun := ColoredPerm.perm
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma permHom_apply {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    permHom c n π = π.perm := by rfl

/-- The forgetful projection `permHom c n` is surjective onto `Equiv.Perm (Fin n)`. -/
theorem permHom_surjective (c n : ℕ) [NeZero c] : Function.Surjective (permHom c n) :=
  fun σ ↦ ⟨⟨σ, 0⟩, rfl⟩

/-- The total color sum $\mathrm{col}(\pi) = \sum_{i} \pi.\mathrm{color}(i)$ in `ℕ`. -/
@[expose] def colorSum {c n : ℕ} (π : ColoredPerm c n) : ℕ :=
  ∑ i : Fin n, (π.color i).val

lemma colorSum_def {c n : ℕ} (π : ColoredPerm c n) :
    π.colorSum = ∑ i : Fin n, (π.color i).val := rfl

/-- The identity colored permutation has color sum `0`. -/
@[simp, grind =] theorem colorSum_one (c n : ℕ) [NeZero c] :
    (1 : ColoredPerm c n).colorSum = 0 := by
  simp [colorSum_def]

/-- Every `1`-colored permutation has color sum `0`. -/
@[simp, grind =] theorem colorSum_of_c_one {n : ℕ} (π : ColoredPerm 1 n) : π.colorSum = 0 := by
  simp [colorSum_def, Fin.val_eq_zero]

/-- Upper bound on the color sum: `π.colorSum ≤ n * (c - 1)`. -/
theorem colorSum_le {c n : ℕ} (π : ColoredPerm c n) : π.colorSum ≤ n * (c - 1) := by
  rw [colorSum_def]
  calc
    ∑ i : Fin n, (π.color i).val ≤ ∑ _i : Fin n, (c - 1) :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (π.color i).isLt
    _ = n * (c - 1) := by simp

end BasicAndGroup

section WreathAndActions

/-- Faithful imprimitive permutation representation `ColoredPerm c n →* Equiv.Perm (Fin n × Fin c)`
acting by `(i, k) ↦ (π.perm i, π.color i + k)`. -/
def toPermHom (c n : ℕ) [NeZero c] : ColoredPerm c n →* Equiv.Perm (Fin n × Fin c) where
  toFun π :=
    { toFun := fun x ↦ (π.perm x.1, π.color x.1 + x.2)
      invFun := fun x ↦ (π.perm.symm x.1, -(π.color (π.perm.symm x.1)) + x.2)
      left_inv := fun ⟨i, k⟩ ↦ Prod.ext (π.perm.symm_apply_apply i) (by simp)
      right_inv := fun ⟨j, m⟩ ↦ Prod.ext (π.perm.apply_symm_apply j) (by simp) }
  map_one' := Equiv.Perm.ext fun ⟨i, k⟩ ↦ by simp
  map_mul' a b := Equiv.Perm.ext fun ⟨i, k⟩ ↦ by
    simp [Equiv.Perm.mul_apply, add_assoc]

@[simp, grind =] lemma toPermHom_apply {c n : ℕ} [NeZero c] (π : ColoredPerm c n)
    (x : Fin n × Fin c) : toPermHom c n π x = (π.perm x.1, π.color x.1 + x.2) := by rfl

/-- The imprimitive permutation representation `toPermHom c n` is injective. -/
theorem toPermHom_injective (c n : ℕ) [NeZero c] : Function.Injective (toPermHom c n) := by
  intro a b hab
  refine ColoredPerm.ext (Equiv.Perm.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa using congrArg Prod.fst (Equiv.Perm.congr_fun hab (i, 0))
  · simpa using congrArg Prod.snd (Equiv.Perm.congr_fun hab (i, 0))

/-- Canonical group isomorphism between `ColoredPerm c n` and the permutation wreath product
`TauCeti.WreathProduct (Multiplicative (Fin c)) (Fin n)`. -/
def wreathEquiv (c n : ℕ) [NeZero c] :
    ColoredPerm c n ≃* TauCeti.WreathProduct (Multiplicative (Fin c)) (Fin n) where
  toFun a := ⟨fun i ↦ Multiplicative.ofAdd (a.color (a.perm.symm i)), a.perm⟩
  invFun w := ⟨w.right, fun i ↦ Multiplicative.toAdd (w.left (w.right i))⟩
  left_inv a := ColoredPerm.ext rfl (funext fun i ↦ by simp)
  right_inv w := SemidirectProduct.ext (funext fun i ↦ by simp) rfl
  map_mul' a b := by
    refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
    rw [TauCeti.PermutationWreathProduct.mul_left]
    simp [Equiv.Perm.smul_def,
      show (a.perm * b.perm).symm i = b.perm.symm (a.perm.symm i) from rfl]

@[simp, grind =] lemma wreathEquiv_apply {c n : ℕ} [NeZero c] (a : ColoredPerm c n) :
    wreathEquiv c n a = ⟨fun i ↦ Multiplicative.ofAdd (a.color (a.perm.symm i)), a.perm⟩ := by rfl

@[simp, grind =] lemma wreathEquiv_symm_apply {c n : ℕ} [NeZero c]
    (w : TauCeti.WreathProduct (Multiplicative (Fin c)) (Fin n)) :
    (wreathEquiv c n).symm w = ⟨w.right, fun i ↦ Multiplicative.toAdd (w.left (w.right i))⟩ := by
  rfl

end WreathAndActions

section Specializations

/-- Canonical group isomorphism between `1`-colored permutations and `Equiv.Perm (Fin n)`. -/
@[expose] def equivPerm (n : ℕ) : ColoredPerm 1 n ≃* Equiv.Perm (Fin n) where
  toFun a := a.perm
  invFun σ := ⟨σ, 0⟩
  left_inv _ := ColoredPerm.ext rfl (funext fun _ ↦ Subsingleton.elim _ _)
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma equivPerm_apply {n : ℕ} (a : ColoredPerm 1 n) :
    equivPerm n a = a.perm := rfl

@[simp, grind =] lemma equivPerm_symm_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((equivPerm n).symm σ).perm = σ := rfl

@[simp, grind =] lemma equivPerm_symm_color {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((equivPerm n).symm σ).color i = 0 := rfl

private lemma finTwo_decide_add (x y : Fin 2) :
    decide (x + y = 1) = xor (decide (x = 1)) (decide (y = 1)) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Canonical group isomorphism between `2`-colored permutations and signed permutations
`SignedPerm n`, sending color `0` to `false` (positive) and color `1` to `true` (negative). -/
@[expose] def equivSignedPerm (n : ℕ) : ColoredPerm 2 n ≃* SignedPerm n where
  toFun a := ⟨a.perm, fun i ↦ decide (a.color i = 1)⟩
  invFun s := ⟨s.perm, fun i ↦ if s.sign i then 1 else 0⟩
  left_inv a := ColoredPerm.ext rfl (funext fun i ↦ by
    by_cases h : a.color i = 1
    · simp [h]
    · have h0 : a.color i = 0 := Fin.ext (by omega)
      simp [h0])
  right_inv s := SignedPerm.ext rfl (funext fun i ↦ by cases h : s.sign i <;> simp [h])
  map_mul' a b := SignedPerm.ext rfl (funext fun i ↦ by
    simp only [mul_color, SignedPerm.mul_sign]
    exact finTwo_decide_add (a.color (b.perm i)) (b.color i))

@[simp, grind =] lemma equivSignedPerm_perm {n : ℕ} (a : ColoredPerm 2 n) :
    (equivSignedPerm n a).perm = a.perm := rfl

@[simp, grind =] lemma equivSignedPerm_sign {n : ℕ} (a : ColoredPerm 2 n) (i : Fin n) :
    (equivSignedPerm n a).sign i = decide (a.color i = 1) := rfl

@[simp, grind =] lemma equivSignedPerm_symm_perm {n : ℕ} (s : SignedPerm n) :
    ((equivSignedPerm n).symm s).perm = s.perm := rfl

@[simp, grind =] lemma equivSignedPerm_symm_color {n : ℕ} (s : SignedPerm n) (i : Fin n) :
    ((equivSignedPerm n).symm s).color i = if s.sign i then 1 else 0 := rfl

end Specializations

section TotalOrder

/-- The colored letter at position `i : Fin n` of `π : ColoredPerm c n` in `(Fin c)ᵒᵈ ×ₗ Fin n`,
realizing the total order $1^{[c-1]} < \dots < n^{[c-1]} < \dots < 1 < \dots < n$. -/
@[expose] def letter {c n : ℕ} (π : ColoredPerm c n) (i : Fin n) : (Fin c)ᵒᵈ ×ₗ Fin n :=
  toLex (OrderDual.toDual (π.color i), π.perm i)

/-- The uncolored (color-`0`) reference letter for index `i : Fin n` in `(Fin c)ᵒᵈ ×ₗ Fin n`. -/
@[expose] def uncoloredLetter (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) : (Fin c)ᵒᵈ ×ₗ Fin n :=
  toLex (OrderDual.toDual 0, i)

lemma letter_def {c n : ℕ} (π : ColoredPerm c n) (i : Fin n) :
    π.letter i = toLex (OrderDual.toDual (π.color i), π.perm i) := rfl

lemma uncoloredLetter_def (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) :
    uncoloredLetter c i = toLex (OrderDual.toDual 0, i) := rfl

/-- Order comparison between two colored letters `π.letter i` and `σ.letter j`: higher color is
smaller, and ties in color break by the underlying position in `Fin n`. -/
theorem letter_lt_letter_iff {c n : ℕ} (π σ : ColoredPerm c n) (i j : Fin n) :
    π.letter i < σ.letter j ↔
      σ.color j < π.color i ∨ π.color i = σ.color j ∧ π.perm i < σ.perm j := by
  simp only [letter_def, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]

/-- Equality characterization between two colored letters `π.letter i` and `σ.letter j`. -/
theorem letter_eq_iff {c n : ℕ} (π σ : ColoredPerm c n) (i j : Fin n) :
    π.letter i = σ.letter j ↔ π.color i = σ.color j ∧ π.perm i = σ.perm j := by
  simp [letter_def, Prod.ext_iff]

/-- A colored letter `π.letter i` is less than the uncolored letter `j` iff either `π.color i ≠ 0`
or `π.perm i < j`. -/
theorem letter_lt_uncoloredLetter_iff {c n : ℕ} [NeZero c] (π : ColoredPerm c n) (i j : Fin n) :
    π.letter i < uncoloredLetter c j ↔ π.color i ≠ 0 ∨ π.perm i < j := by
  simp only [letter_def, uncoloredLetter_def, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, Fin.pos_iff_ne_zero]
  by_cases h : π.color i = 0 <;> simp [h]

/-- An uncolored letter `i` is less than `π.letter j` iff `π.color j = 0` and `i < π.perm j`. -/
theorem uncoloredLetter_lt_letter_iff {c n : ℕ} [NeZero c] (π : ColoredPerm c n) (i j : Fin n) :
    uncoloredLetter c i < π.letter j ↔ π.color j = 0 ∧ i < π.perm j := by
  simp only [letter_def, uncoloredLetter_def, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, Fin.not_lt_zero, false_or]
  rw [eq_comm]

/-- A colored letter `π.letter i` equals the uncolored letter `j` iff `π.color i = 0` and
`π.perm i = j`. -/
theorem letter_eq_uncoloredLetter_iff {c n : ℕ} [NeZero c] (π : ColoredPerm c n) (i j : Fin n) :
    π.letter i = uncoloredLetter c j ↔ π.color i = 0 ∧ π.perm i = j := by
  simp [letter_def, uncoloredLetter_def, Prod.ext_iff]

/-- The map `i ↦ π.letter i` is injective for every colored permutation `π`. -/
theorem letter_injective {c n : ℕ} (π : ColoredPerm c n) : Function.Injective π.letter := by
  intro i j hij
  exact π.perm.injective ((letter_eq_iff π π i j).mp hij).2

/-- Equality characterization for letters of the same colored permutation `π`. -/
@[simp, grind =] theorem letter_inj {c n : ℕ} (π : ColoredPerm c n) {i j : Fin n} :
    π.letter i = π.letter j ↔ i = j :=
  π.letter_injective.eq_iff

/-- Each letter of the identity colored permutation `1` is the corresponding uncolored letter. -/
@[simp, grind =] theorem letter_one (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) :
    (1 : ColoredPerm c n).letter i = uncoloredLetter c i := rfl

end TotalOrder

section Embedding

/-- Canonical injective group homomorphism `ColoredPerm c n →* ColoredPerm c (n + 1)` acting on
the first `n` coordinates via `Fin.castSucc` and fixing `Fin.last n` with color `0`. -/
@[expose] def embedSucc {c n : ℕ} [NeZero c] :
    ColoredPerm c n →* ColoredPerm c (n + 1) where
  toFun π :=
    { perm :=
        { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.perm i).castSucc)
          invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.perm.symm i).castSucc)
          left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
          right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
      color := Fin.lastCases 0 π.color }
  map_one' :=
    ColoredPerm.ext (Equiv.Perm.ext (Fin.lastCases (by simp) fun i ↦ by simp))
      (funext (Fin.lastCases (by simp) fun i ↦ by simp))
  map_mul' a b :=
    ColoredPerm.ext (Equiv.Perm.ext (Fin.lastCases (by simp) fun i ↦ by simp))
      (funext (Fin.lastCases (by simp) fun i ↦ by simp))

lemma embedSucc_def {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    embedSucc π =
      ⟨{ toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.perm i).castSucc)
         invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.perm.symm i).castSucc)
         left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
         right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) },
       Fin.lastCases 0 π.color⟩ := rfl

@[simp, grind =] lemma embedSucc_perm_castSucc {c n : ℕ} [NeZero c]
    (π : ColoredPerm c n) (i : Fin n) :
    (embedSucc π).perm i.castSucc = (π.perm i).castSucc := by
  rw [embedSucc_def]; simp

@[simp, grind =] lemma embedSucc_perm_last {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).perm (Fin.last n) = Fin.last n := by
  rw [embedSucc_def]; simp

@[simp, grind =] lemma embedSucc_color_castSucc {c n : ℕ} [NeZero c]
    (π : ColoredPerm c n) (i : Fin n) :
    (embedSucc π).color i.castSucc = π.color i := by
  rw [embedSucc_def]; simp

@[simp, grind =] lemma embedSucc_color_last {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).color (Fin.last n) = 0 := by
  rw [embedSucc_def]; simp

/-- Injectivity of the canonical embedding `ColoredPerm.embedSucc`. -/
theorem embedSucc_injective {c n : ℕ} [NeZero c] :
    Function.Injective (@embedSucc c n _) := by
  intro a b hab
  refine ColoredPerm.ext (Equiv.Perm.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have hp := congrArg (fun x : ColoredPerm c (n + 1) ↦ x.perm i.castSucc) hab
    simpa only [embedSucc_perm_castSucc, Fin.castSucc_inj] using hp
  · have hc := congrArg (fun x : ColoredPerm c (n + 1) ↦ x.color i.castSucc) hab
    simpa only [embedSucc_color_castSucc] using hc

/-- Equality characterization for `embedSucc`. -/
@[simp, grind =] theorem embedSucc_inj {c n : ℕ} [NeZero c] {a b : ColoredPerm c n} :
    embedSucc a = embedSucc b ↔ a = b :=
  embedSucc_injective.eq_iff

/-- Embedding via `embedSucc` preserves the total color sum. -/
@[simp, grind =] theorem embedSucc_colorSum {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).colorSum = π.colorSum := by
  rw [colorSum_def, Fin.sum_univ_castSucc, embedSucc_color_last, Fin.val_zero, add_zero]
  simp [colorSum_def]

end Embedding

section Witnesses

/-- Non-commutativity witness on `ColoredPerm 3 2`. -/
theorem exists_not_comm_finThreeTwo :
    ∃ a b : ColoredPerm 3 2, a * b ≠ b * a := by
  let a : ColoredPerm 3 2 := ⟨Equiv.swap 0 1, 0⟩
  let b : ColoredPerm 3 2 := ⟨1, fun i ↦ if i = 0 then 1 else 0⟩
  refine ⟨a, b, fun h ↦ ?_⟩
  have hc := congrArg (fun x : ColoredPerm 3 2 ↦ x.color 0) h
  simp [a, b] at hc

/-- Concrete `colorSum` evaluation witness on `ColoredPerm 3 2`, achieving `colorSum = 3`. -/
private theorem colorSum_witness_finThreeTwo :
    (⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 2 else 1⟩ : ColoredPerm 3 2).colorSum = 3 := by
  simp [colorSum_def, Fin.sum_univ_two]

/-- Concrete letter-comparison witness on `ColoredPerm 3 2`: `2^{[2]} < 1^{[1]} < 1` under the
total order on `(Fin 3)ᵒᵈ ×ₗ Fin 2`. -/
private theorem letter_lt_witness_finThreeTwo :
    let π : ColoredPerm 3 2 := ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 2 else 1⟩
    π.letter 0 < π.letter 1 ∧ π.letter 1 < uncoloredLetter 3 0 := by
  intro π
  refine ⟨?_, ?_⟩
  · rw [letter_lt_letter_iff]; left; decide
  · rw [letter_lt_uncoloredLetter_iff]; left; decide

/-- Concrete comparison between `ColoredPerm 2 2` and `SignedPerm 2`: the all-color-`1` swap
maps to `⟨Equiv.swap 0 1, fun _ ↦ true⟩` (`-2, -1`). -/
private theorem equivSignedPerm_finTwoTwo_negRev :
    equivSignedPerm 2 ⟨Equiv.swap 0 1, fun _ ↦ 1⟩ = ⟨Equiv.swap 0 1, fun _ ↦ true⟩ := by
  ext <;> simp

/-- Concrete comparison between `ColoredPerm 2 2` and `SignedPerm 2`: coloring only position `0`
maps to `⟨Equiv.swap 0 1, fun i ↦ i == 0⟩` (`-2, +1`). -/
private theorem equivSignedPerm_finTwoTwo_flipZeroRev :
    equivSignedPerm 2 ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 1 else 0⟩ =
      ⟨Equiv.swap 0 1, fun i ↦ i == 0⟩ := by
  refine SignedPerm.ext rfl (funext fun i ↦ ?_)
  fin_cases i <;> rfl

end Witnesses

end ColoredPerm

end PaperLib
