module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular Algebraic Weights, Hodge-Tate Shifts, Purity Walls, and Middle-Degree Cohomology

This module develops the arithmetic-combinatorial theory of algebraic highest weights
`ξ = (a₀ ≥ a₁ ≥ … ≥ aₙ₋₁) ∈ ℤⁿ` of `GLₙ`, their Harish-Chandra / Hodge-Tate `ρ`-shifted weight
tuples `hᵢ = aₙ₋₁₋ᵢ + i`, Clozel's conjugate self-dual purity condition, positive-root Weyl
dimension formulas, and graded Euler-Poincaré middle-degree concentration for compact PEL unitary
Shimura varieties of signature `(1, n - 1)`. All results are proved under standard Lean axioms.

## Main declarations

* `DominantWeight`: antitone integral highest-weight tuples `a : Fin n → ℤ`, equipped with zero,
  determinant twists `twist`, contragredient duality `dual`, and `rhoDominantWeight`.
* `rawHodgeTateVec`, `hodgeTateVec`, `hodgeTateToWeightVec`: the Hodge-Tate `ρ`-shift map
  `hᵢ = aₙ₋₁₋ᵢ + i` and its inverse `aᵢ = hₙ₋₁₋ᵢ - (n - 1 - i)`.
* `antitone_iff_strictMono_hodgeTateShift`, `antitoneEquivStrictMono`,
  `dominantWeightEquivStrictMono`: the order-isomorphism between dominant integral highest weights
  (`Antitone a`) and strictly increasing integral Hodge-Tate tuples (`StrictMono h`).
* `IsSlightlyRegularWeight`, `IsRegularWeight`, `IsStronglyRegularWeight`: Shin's hierarchy of
  weight regularity conditions and their exact Hodge-Tate gap characterizations.
* `IsPureDualWeight`, `IsPureWeight`, `motivicWeight`: Clozel's purity wall `aᵢ + aₙ₋₁₋ᵢ = c`,
  contragredient twist equivalence, Hodge-Tate reflection symmetry `hᵢ + hₙ₋₁₋ᵢ = c + (n - 1)`,
  and total Hodge-Tate sum formula.
* `weylNumerator`, `weylDim`: positive-root Weyl dimension formula over `ℚ`, strict positivity,
  Steinberg's `2 ^ (n(n-1)/2)` lower bound for regular weights, and rank-`1, 2, 3` formulas.
* `middleDegree`, `eulerChar`, `totalBetti`, `IsMiddleConcentrated`, `IsPoincareSymmetric`,
  `MiddleDegreeCohomology`: graded Betti concentration and sign-definite Euler-Poincaré
  multiplicity `(-1)^d * χ = b_d`, together with concrete producers and sharpness counterexamples.

## Source correspondence

* Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité* (1990),
  Lemma 4.9 (`\ref{def:ag05-rwc-purity}`, `\ref{thm:ag05-rwc-purity-symmetry}`).
* Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  173 (2011), §§2.2, 6.1-6.2 and Theorem 1.2(iv) (`\ref{sec:ag05-rwc-main}`).
* Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. 161 (2012), §2.1 and Theorem 1.1 (`\ref{thm:ag05-rwc-ht-bijection}`,
  `\ref{thm:ag05-rwc-weyl-small}`, `\ref{thm:ag05-rwc-middle-concentration}`).
-/

@[expose] public section

namespace GaloisRepresentations.RamanujanWeightPurity.RegularWeightCohomology

/-! ### 1. Dominant Integral Highest Weights, Twists, and Contragredient Duality -/

/-- A dominant integral algebraic highest weight `ξ = (a₀ ≥ a₁ ≥ … ≥ aₙ₋₁) ∈ ℤⁿ` for `GLₙ`,
represented as an antitone integer tuple indexed by `Fin n`. -/
@[ext]
structure DominantWeight (n : ℕ) where
  /-- The underlying coordinate tuple `a : Fin n → ℤ` satisfying `a₀ ≥ a₁ ≥ … ≥ aₙ₋₁`. -/
  a : Fin n → ℤ
  /-- Dominance condition asserting `i ≤ j → a j ≤ a i`. -/
  antitone_a : Antitone a

/-- The trivial algebraic highest weight `0 = (0, …, 0)` on `Fin n`. -/
instance instZeroDominantWeight {n : ℕ} : Zero (DominantWeight n) := ⟨⟨0, antitone_const⟩⟩

/-- `DominantWeight n` is canonically inhabited by the trivial weight `0`. -/
instance instInhabitedDominantWeight {n : ℕ} : Inhabited (DominantWeight n) := ⟨0⟩

/-- The coordinate tuple of the trivial dominant weight `0` is identically zero. -/
@[simp]
theorem zero_a (n : ℕ) : (0 : DominantWeight n).a = 0 := rfl

/-- Determinant twist `ξ ⊗ det^k` of a dominant weight `ξ`, shifting every coordinate by `k`. -/
def DominantWeight.twist {n : ℕ} (k : ℤ) (ξ : DominantWeight n) : DominantWeight n where
  a i := ξ.a i + k
  antitone_a _ _ hij := add_le_add_left (ξ.antitone_a hij) k

/-- Unfolding identity for `DominantWeight.twist`. -/
theorem DominantWeight.twist_def {n : ℕ} (k : ℤ) (ξ : DominantWeight n) :
    ξ.twist k = ⟨fun i ↦ ξ.a i + k, fun _ _ hij ↦ add_le_add_left (ξ.antitone_a hij) k⟩ := rfl

/-- Coordinate evaluation of a determinant-twisted dominant weight. -/
@[simp]
theorem DominantWeight.twist_a {n : ℕ} (k : ℤ) (ξ : DominantWeight n) (i : Fin n) :
    (ξ.twist k).a i = ξ.a i + k := rfl

/-- Twisting a dominant weight by `0` acts as the identity. -/
@[simp]
theorem DominantWeight.twist_zero {n : ℕ} (ξ : DominantWeight n) : ξ.twist 0 = ξ := by
  ext i
  simp

/-- Contragredient (dual) dominant highest weight `ξ∨ = (-aₙ₋₁ ≥ … ≥ -a₀)`. -/
def DominantWeight.dual {n : ℕ} (ξ : DominantWeight n) : DominantWeight n where
  a i := -ξ.a (Fin.rev i)
  antitone_a _ _ hij := Int.neg_le_neg (ξ.antitone_a (Fin.rev_le_rev.mpr hij))

/-- Unfolding identity for `DominantWeight.dual`. -/
theorem DominantWeight.dual_def {n : ℕ} (ξ : DominantWeight n) :
    ξ.dual =
      ⟨fun i ↦ -ξ.a (Fin.rev i),
        fun _ _ hij ↦ Int.neg_le_neg (ξ.antitone_a (Fin.rev_le_rev.mpr hij))⟩ := rfl

/-- Coordinate evaluation of the contragredient dominant weight `ξ.dual`. -/
@[simp]
theorem DominantWeight.dual_a {n : ℕ} (ξ : DominantWeight n) (i : Fin n) :
    ξ.dual.a i = -ξ.a (Fin.rev i) := rfl

/-- Contragredient duality on dominant weights is an involution. -/
@[simp]
theorem DominantWeight.dual_dual {n : ℕ} (ξ : DominantWeight n) : ξ.dual.dual = ξ := by
  ext i
  simp [Fin.rev_rev]

/-- The contragredient dual of the trivial dominant weight `0` is `0`. -/
@[simp]
theorem DominantWeight.dual_zero (n : ℕ) : (0 : DominantWeight n).dual = 0 := by
  ext i
  simp

/-- The canonical staircase regular dominant weight `(n - 1, n - 2, …, 0)` on `Fin n`. -/
def rhoDominantWeight (n : ℕ) : DominantWeight n where
  a i := (n : ℤ) - 1 - (i : ℤ)
  antitone_a _ _ hij := Int.sub_le_sub_left (Int.ofNat_le.mpr hij) ((n : ℤ) - 1)

/-- Unfolding identity for `rhoDominantWeight`. -/
theorem rhoDominantWeight_def (n : ℕ) :
    rhoDominantWeight n =
      ⟨fun i ↦ (n : ℤ) - 1 - (i : ℤ),
        fun _ _ hij ↦ Int.sub_le_sub_left (Int.ofNat_le.mpr hij) ((n : ℤ) - 1)⟩ := rfl

/-- Coordinate evaluation of `rhoDominantWeight`. -/
@[simp]
theorem rhoDominantWeight_a {n : ℕ} (i : Fin n) :
    (rhoDominantWeight n).a i = (n : ℤ) - 1 - (i : ℤ) := rfl

/-! ### 2. Hodge-Tate `ρ`-Shift and the Dominant-to-StrictMono Bijection -/

private theorem coe_rev_eq {n : ℕ} (i : Fin n) :
    ((Fin.rev i : Fin n) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
  have hi : (i : ℕ) < n := i.isLt
  rw [Fin.val_rev]
  omega

/-- Raw Hodge-Tate `ρ`-shift `hᵢ = aₙ₋₁₋ᵢ + i` of an integer tuple `a : Fin n → ℤ`. -/
def rawHodgeTateVec {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : ℤ := a (Fin.rev i) + (i : ℤ)

/-- Unfolding identity for `rawHodgeTateVec`. -/
theorem rawHodgeTateVec_def {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    rawHodgeTateVec a i = a (Fin.rev i) + (i : ℤ) := rfl

/-- The Hodge-Tate number tuple `hᵢ = aₙ₋₁₋ᵢ + i` associated to a dominant weight `ξ`. -/
def hodgeTateVec {n : ℕ} (ξ : DominantWeight n) (i : Fin n) : ℤ := ξ.a (Fin.rev i) + (i : ℤ)

/-- Unfolding identity for `hodgeTateVec`. -/
theorem hodgeTateVec_def {n : ℕ} (ξ : DominantWeight n) (i : Fin n) :
    hodgeTateVec ξ i = ξ.a (Fin.rev i) + (i : ℤ) := rfl

/-- For the trivial weight `ξ = 0`, the Hodge-Tate numbers are `{0, 1, …, n - 1}`. -/
@[simp]
theorem hodgeTateVec_zero {n : ℕ} (i : Fin n) :
    hodgeTateVec (0 : DominantWeight n) i = (i : ℤ) := by
  simp [hodgeTateVec]

/-- Twisting `ξ` by `det^k` shifts every Hodge-Tate number by `k`. -/
@[simp]
theorem hodgeTateVec_twist {n : ℕ} (k : ℤ) (ξ : DominantWeight n) (i : Fin n) :
    hodgeTateVec (ξ.twist k) i = hodgeTateVec ξ i + k := by
  simp [hodgeTateVec]
  ring

/-- Contragredient duality transforms Hodge-Tate numbers via `hᵢ(ξ∨) = (n - 1) - hₙ₋₁₋ᵢ(ξ)`. -/
theorem hodgeTateVec_dual {n : ℕ} (ξ : DominantWeight n) (i : Fin n) :
    hodgeTateVec ξ.dual i = ((n : ℤ) - 1) - hodgeTateVec ξ (Fin.rev i) := by
  rw [hodgeTateVec, DominantWeight.dual_a, Fin.rev_rev, hodgeTateVec, Fin.rev_rev, coe_rev_eq]
  ring

/-- On the staircase dominant weight `rhoDominantWeight n`, the Hodge-Tate numbers are `2 * i`. -/
@[simp]
theorem hodgeTateVec_rhoDominantWeight {n : ℕ} (i : Fin n) :
    hodgeTateVec (rhoDominantWeight n) i = 2 * (i : ℤ) := by
  rw [hodgeTateVec, rhoDominantWeight_a, coe_rev_eq]
  ring

private theorem two_mul_sum_of_add_rev_eq {n : ℕ} (f : Fin n → ℤ) (w : ℤ)
    (hw : ∀ i : Fin n, f i + f (Fin.rev i) = w) :
    2 * ∑ i : Fin n, f i = (n : ℤ) * w := by
  have hrev : ∑ i : Fin n, f (Fin.rev i) = ∑ i : Fin n, f i := Equiv.sum_comp Fin.revPerm f
  calc
    2 * ∑ i : Fin n, f i = (∑ i : Fin n, f i) + ∑ i : Fin n, f (Fin.rev i) := by linarith
    _ = ∑ i : Fin n, (f i + f (Fin.rev i)) := Finset.sum_add_distrib.symm
    _ = ∑ _i : Fin n, w := Finset.sum_congr rfl fun i _ ↦ hw i
    _ = (n : ℤ) * w := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Twice the sum of the trivial-weight Hodge-Tate numbers `{0, …, n - 1}` equals `n * (n - 1)`. -/
theorem two_mul_sum_hodgeTateVec_zero (n : ℕ) :
    2 * ∑ i : Fin n, hodgeTateVec (0 : DominantWeight n) i = (n : ℤ) * ((n : ℤ) - 1) := by
  refine two_mul_sum_of_add_rev_eq _ _ fun i ↦ ?_
  rw [hodgeTateVec_zero, hodgeTateVec_zero, coe_rev_eq]
  ring

/-- The sum of the trivial-weight Hodge-Tate numbers `{0, …, n - 1}` is `n * (n - 1) / 2`. -/
theorem sum_hodgeTateVec_zero (n : ℕ) :
    ∑ i : Fin n, hodgeTateVec (0 : DominantWeight n) i = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have htwo := two_mul_sum_hodgeTateVec_zero n
  cases n with
  | zero => simp at htwo ⊢
  | succ m =>
    set k : ℕ := (m + 1) * m / 2
    have hmul : 2 * k = (m + 1) * m :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hcast : 2 * (k : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hmul
    simp only [Nat.add_sub_cancel] at ⊢
    push_cast at htwo hcast
    linarith

private theorem step_bound_fin {N : ℕ} (g : Fin N → ℤ) (s : ℤ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < N), s ≤ g ⟨k + 1, hk⟩ - g ⟨k, Nat.lt_of_succ_lt hk⟩)
    {i j : Fin N} (hij : i ≤ j) : s * ((j : ℤ) - (i : ℤ)) ≤ g j - g i := by
  have hdist : ∀ (d : ℕ) (hd : i.1 + d < N), s * (d : ℤ) ≤ g ⟨i.1 + d, hd⟩ - g i := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hud : i.1 + d < N := by omega
      have h1 := ih hud
      have h2 := hstep (i.1 + d) (by omega)
      have heq1 : (⟨i.1 + d + 1, by omega⟩ : Fin N) = ⟨i.1 + (d + 1), hd⟩ :=
        Fin.ext (Nat.add_assoc _ _ _)
      rw [heq1] at h2
      push_cast
      linarith
  have heq : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
  have hd : i.1 + (j.1 - i.1) < N := by
    rw [heq]
    exact j.2
  have hres := hdist (j.1 - i.1) hd
  have hfin : (⟨i.1 + (j.1 - i.1), hd⟩ : Fin N) = j := Fin.ext heq
  rw [hfin, Nat.cast_sub hij] at hres
  exact hres

/-- Exact order-isomorphism criterion: an integer tuple `a : Fin n → ℤ` is antitone if and only if
its `ρ`-shifted Hodge-Tate tuple `i ↦ a (Fin.rev i) + i` is strictly increasing. -/
theorem antitone_iff_strictMono_hodgeTateShift {n : ℕ} (a : Fin n → ℤ) :
    Antitone a ↔ StrictMono (fun i : Fin n ↦ a (Fin.rev i) + (i : ℤ)) := by
  constructor
  · exact fun ha _ _ hij ↦
      add_lt_add_of_le_of_lt (ha (Fin.rev_le_rev.mpr hij.le)) (Nat.cast_lt.mpr hij)
  · intro hmono i j hij
    have h := step_bound_fin (fun k : Fin n ↦ a (Fin.rev k)) 0 (fun k hk ↦ by
      have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := by simp [Fin.lt_def]
      have h1 := Int.lt_iff_add_one_le.mp (hmono hlt)
      dsimp only at h1 ⊢
      push_cast at h1
      linarith) (Fin.rev_le_rev.mpr hij)
    simp only [zero_mul, Fin.rev_rev] at h
    linarith

/-- Every dominant integral highest weight `ξ` has strictly increasing Hodge-Tate numbers. -/
theorem hodgeTateVec_strictMono {n : ℕ} (ξ : DominantWeight n) : StrictMono (hodgeTateVec ξ) :=
  (antitone_iff_strictMono_hodgeTateShift ξ.a).mp ξ.antitone_a

/-- Every dominant integral highest weight `ξ` has `n` pairwise distinct Hodge-Tate numbers. -/
theorem hodgeTateVec_injective {n : ℕ} (ξ : DominantWeight n) :
    Function.Injective (hodgeTateVec ξ) :=
  (hodgeTateVec_strictMono ξ).injective

/-- For any dominant weight `ξ` and `i ≤ j`, the Hodge-Tate difference is at least `j - i`. -/
theorem sub_le_hodgeTateVec_sub {n : ℕ} (ξ : DominantWeight n) {i j : Fin n} (hij : i ≤ j) :
    (j : ℤ) - (i : ℤ) ≤ hodgeTateVec ξ j - hodgeTateVec ξ i := by
  have ha : ξ.a (Fin.rev i) ≤ ξ.a (Fin.rev j) := ξ.antitone_a (Fin.rev_le_rev.mpr hij)
  rw [hodgeTateVec, hodgeTateVec]
  linarith

/-- Inverse reconstruction map `aᵢ = hₙ₋₁₋ᵢ - (n - 1 - i)` from a Hodge-Tate tuple `h`. -/
def hodgeTateToWeightVec {n : ℕ} (h : Fin n → ℤ) (i : Fin n) : ℤ :=
  h (Fin.rev i) - ((n : ℤ) - 1 - (i : ℤ))

/-- Unfolding identity for `hodgeTateToWeightVec`. -/
theorem hodgeTateToWeightVec_def {n : ℕ} (h : Fin n → ℤ) (i : Fin n) :
    hodgeTateToWeightVec h i = h (Fin.rev i) - ((n : ℤ) - 1 - (i : ℤ)) := rfl

/-- Left inverse law: `hodgeTateToWeightVec` recovers `a` from `rawHodgeTateVec a`. -/
@[simp]
theorem hodgeTateToWeightVec_rawHodgeTateVec {n : ℕ} (a : Fin n → ℤ) :
    hodgeTateToWeightVec (rawHodgeTateVec a) = a := by
  ext i
  rw [hodgeTateToWeightVec, rawHodgeTateVec, Fin.rev_rev, coe_rev_eq]
  ring

/-- Right inverse law: `rawHodgeTateVec` recovers `h` from `hodgeTateToWeightVec h`. -/
@[simp]
theorem rawHodgeTateVec_hodgeTateToWeightVec {n : ℕ} (h : Fin n → ℤ) :
    rawHodgeTateVec (hodgeTateToWeightVec h) = h := by
  ext i
  rw [rawHodgeTateVec, hodgeTateToWeightVec, Fin.rev_rev, coe_rev_eq]
  ring

/-- Reconstructing highest-weight coordinates from a strictly increasing integer tuple yields an
antitone tuple. -/
theorem antitone_hodgeTateToWeightVec_of_strictMono {n : ℕ} {h : Fin n → ℤ}
    (hh : StrictMono h) : Antitone (hodgeTateToWeightVec h) := by
  rw [antitone_iff_strictMono_hodgeTateShift]
  have heq : (fun i : Fin n ↦ hodgeTateToWeightVec h (Fin.rev i) + (i : ℤ)) = h :=
    rawHodgeTateVec_hodgeTateToWeightVec h
  rwa [heq]

/-- Explicit equivalence between `{a : Fin n → ℤ // Antitone a}` and
`{h : Fin n → ℤ // StrictMono h}`. -/
def antitoneEquivStrictMono (n : ℕ) :
    {a : Fin n → ℤ // Antitone a} ≃ {h : Fin n → ℤ // StrictMono h} where
  toFun a := ⟨rawHodgeTateVec a.1, (antitone_iff_strictMono_hodgeTateShift a.1).mp a.2⟩
  invFun h := ⟨hodgeTateToWeightVec h.1, antitone_hodgeTateToWeightVec_of_strictMono h.2⟩
  left_inv a := Subtype.ext (hodgeTateToWeightVec_rawHodgeTateVec a.1)
  right_inv h := Subtype.ext (rawHodgeTateVec_hodgeTateToWeightVec h.1)

/-- Unfolding identity for `antitoneEquivStrictMono`. -/
theorem antitoneEquivStrictMono_def (n : ℕ) :
    antitoneEquivStrictMono n =
      ⟨fun a ↦ ⟨rawHodgeTateVec a.1, (antitone_iff_strictMono_hodgeTateShift a.1).mp a.2⟩,
       fun h ↦ ⟨hodgeTateToWeightVec h.1, antitone_hodgeTateToWeightVec_of_strictMono h.2⟩,
       fun a ↦ Subtype.ext (hodgeTateToWeightVec_rawHodgeTateVec a.1),
       fun h ↦ Subtype.ext (rawHodgeTateVec_hodgeTateToWeightVec h.1)⟩ := rfl

/-- Underlying tuple of `antitoneEquivStrictMono n` in the forward direction. -/
theorem antitoneEquivStrictMono_apply_coe {n : ℕ} (a : {a : Fin n → ℤ // Antitone a}) :
    ((antitoneEquivStrictMono n a : {h : Fin n → ℤ // StrictMono h}) : Fin n → ℤ) =
      rawHodgeTateVec a.1 := rfl

/-- Explicit bijection between `DominantWeight n` and `{h : Fin n → ℤ // StrictMono h}`. -/
def dominantWeightEquivStrictMono (n : ℕ) :
    DominantWeight n ≃ {h : Fin n → ℤ // StrictMono h} where
  toFun ξ := ⟨hodgeTateVec ξ, hodgeTateVec_strictMono ξ⟩
  invFun h := ⟨hodgeTateToWeightVec h.1, antitone_hodgeTateToWeightVec_of_strictMono h.2⟩
  left_inv ξ := DominantWeight.ext (hodgeTateToWeightVec_rawHodgeTateVec ξ.a)
  right_inv h := Subtype.ext (rawHodgeTateVec_hodgeTateToWeightVec h.1)

/-- Unfolding identity for `dominantWeightEquivStrictMono`. -/
theorem dominantWeightEquivStrictMono_def (n : ℕ) :
    dominantWeightEquivStrictMono n =
      ⟨fun ξ ↦ ⟨hodgeTateVec ξ, hodgeTateVec_strictMono ξ⟩,
       fun h ↦ ⟨hodgeTateToWeightVec h.1, antitone_hodgeTateToWeightVec_of_strictMono h.2⟩,
       fun ξ ↦ DominantWeight.ext (hodgeTateToWeightVec_rawHodgeTateVec ξ.a),
       fun h ↦ Subtype.ext (rawHodgeTateVec_hodgeTateToWeightVec h.1)⟩ := rfl

/-- Inverse coordinate evaluation of `dominantWeightEquivStrictMono`. -/
@[simp]
theorem dominantWeightEquivStrictMono_symm_a {n : ℕ} (h : {h : Fin n → ℤ // StrictMono h}) :
    ((dominantWeightEquivStrictMono n).symm h).a = hodgeTateToWeightVec h.1 := rfl

/-! ### 3. Slightly Regular, Regular, and Strongly Regular Algebraic Weights -/

/-- A dominant weight `ξ` is regular (`a₀ > a₁ > … > aₙ₋₁`) if `StrictAnti ξ.a` holds,
corresponding to Hodge-Tate gaps `hᵢ₊₁ - hᵢ ≥ 2`. -/
def IsRegularWeight {n : ℕ} (ξ : DominantWeight n) : Prop := StrictAnti ξ.a

/-- Unfolding identity for `IsRegularWeight`. -/
theorem isRegularWeight_def {n : ℕ} (ξ : DominantWeight n) :
    IsRegularWeight ξ = StrictAnti ξ.a := rfl

/-- A dominant weight `ξ` is strongly regular if `2 * (j - i) ≤ aᵢ - aⱼ` for all `i < j`,
corresponding to consecutive Hodge-Tate gaps `hᵢ₊₁ - hᵢ ≥ 3`. -/
def IsStronglyRegularWeight {n : ℕ} (ξ : DominantWeight n) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j → 2 * ((j : ℤ) - (i : ℤ)) ≤ ξ.a i - ξ.a j

/-- Unfolding identity for `IsStronglyRegularWeight`. -/
theorem isStronglyRegularWeight_def {n : ℕ} (ξ : DominantWeight n) :
    IsStronglyRegularWeight ξ =
      ∀ ⦃i j : Fin n⦄, i < j → 2 * ((j : ℤ) - (i : ℤ)) ≤ ξ.a i - ξ.a j := rfl

/-- Shin's slight regularity condition: `n` is odd, or `n = 2m` (`m > 0`) is even and the middle
step is strict (`a_{m-1} > a_m`). -/
def IsSlightlyRegularWeight {n : ℕ} (ξ : DominantWeight n) : Prop :=
  Odd n ∨ ∀ (m : ℕ) (heq : 2 * m = n) (hm : 0 < m), ξ.a ⟨m, by omega⟩ < ξ.a ⟨m - 1, by omega⟩

/-- Unfolding identity for `IsSlightlyRegularWeight`. -/
theorem isSlightlyRegularWeight_def {n : ℕ} (ξ : DominantWeight n) :
    IsSlightlyRegularWeight ξ =
      (Odd n ∨ ∀ (m : ℕ) (heq : 2 * m = n) (hm : 0 < m),
        ξ.a ⟨m, by omega⟩ < ξ.a ⟨m - 1, by omega⟩) := rfl

/-- Regularity is invariant under determinant twists. -/
@[simp]
theorem isRegularWeight_twist {n : ℕ} (k : ℤ) (ξ : DominantWeight n) :
    IsRegularWeight (ξ.twist k) ↔ IsRegularWeight ξ := by
  constructor
  · intro h i j hij
    have hlt := h hij
    simp only [DominantWeight.twist_a] at hlt
    linarith
  · exact fun h _ _ hij ↦ add_lt_add_left (h hij) k

/-- Regularity is invariant under contragredient duality. -/
@[simp]
theorem isRegularWeight_dual {n : ℕ} (ξ : DominantWeight n) :
    IsRegularWeight ξ.dual ↔ IsRegularWeight ξ := by
  constructor
  · intro h i j hij
    have hlt := h (Fin.rev_lt_rev.mpr hij)
    simp only [DominantWeight.dual_a, Fin.rev_rev] at hlt
    linarith
  · exact fun h _ _ hij ↦ neg_lt_neg (h (Fin.rev_lt_rev.mpr hij))

/-- Strong regularity is invariant under determinant twists. -/
@[simp]
theorem isStronglyRegularWeight_twist {n : ℕ} (k : ℤ) (ξ : DominantWeight n) :
    IsStronglyRegularWeight (ξ.twist k) ↔ IsStronglyRegularWeight ξ := by
  constructor
  · intro h i j hij
    have hle := h hij
    simp only [DominantWeight.twist_a] at hle
    linarith
  · intro h i j hij
    have hle := h hij
    simp only [DominantWeight.twist_a]
    linarith

/-- Exact Hodge-Tate gap characterization of `IsRegularWeight`: `2 * (j - i) ≤ hⱼ - hᵢ` for all
`i < j` in `Fin n`. -/
theorem isRegularWeight_iff_hodgeTateVec_gap {n : ℕ} (ξ : DominantWeight n) :
    IsRegularWeight ξ ↔
      ∀ ⦃i j : Fin n⦄, i < j → 2 * ((j : ℤ) - (i : ℤ)) ≤ hodgeTateVec ξ j - hodgeTateVec ξ i := by
  constructor
  · intro hreg i j hij
    have hdiff := step_bound_fin (fun k : Fin n ↦ -ξ.a k) 1 (fun k hk ↦ by
      have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := by simp [Fin.lt_def]
      have h1 := Int.lt_iff_add_one_le.mp (hreg hlt)
      linarith) (Fin.rev_lt_rev.mpr hij).le
    rw [one_mul, coe_rev_eq, coe_rev_eq] at hdiff
    rw [hodgeTateVec, hodgeTateVec]
    linarith
  · intro hgap i j hij
    have hle := hgap (Fin.rev_lt_rev.mpr hij)
    rw [hodgeTateVec, hodgeTateVec, Fin.rev_rev, Fin.rev_rev, coe_rev_eq, coe_rev_eq] at hle
    have hij_z := Int.lt_iff_add_one_le.mp (Nat.cast_lt.mpr hij)
    exact Int.lt_iff_add_one_le.mpr (by linarith)

/-- Adjacent-step Hodge-Tate characterization of `IsRegularWeight` on `Fin (m + 1)`: `ξ` is regular
if and only if every consecutive gap satisfies `2 ≤ h_{k+1} - h_k`. -/
theorem isRegularWeight_succ_iff_adjacent_gap {m : ℕ} (ξ : DominantWeight (m + 1)) :
    IsRegularWeight ξ ↔
      ∀ k : Fin m, 2 ≤ hodgeTateVec ξ k.succ - hodgeTateVec ξ k.castSucc := by
  rw [isRegularWeight_iff_hodgeTateVec_gap]
  constructor
  · intro h k
    have hle := h (Fin.castSucc_lt_succ (i := k))
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hle
    linarith
  · intro hadj i j hij
    exact step_bound_fin (hodgeTateVec ξ) 2 (fun k hk ↦ by
      have hkm : k < m := Nat.lt_of_succ_lt_succ hk
      simpa only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] using hadj ⟨k, hkm⟩) hij.le

/-- Exact Hodge-Tate gap characterization of `IsStronglyRegularWeight`: `3 * (j - i) ≤ hⱼ - hᵢ`
for all `i < j`. -/
theorem isStronglyRegularWeight_iff_hodgeTateVec_gap {n : ℕ} (ξ : DominantWeight n) :
    IsStronglyRegularWeight ξ ↔
      ∀ ⦃i j : Fin n⦄, i < j → 3 * ((j : ℤ) - (i : ℤ)) ≤ hodgeTateVec ξ j - hodgeTateVec ξ i := by
  constructor
  · intro hstrong i j hij
    have hle := hstrong (Fin.rev_lt_rev.mpr hij)
    rw [coe_rev_eq, coe_rev_eq] at hle
    rw [hodgeTateVec, hodgeTateVec]
    linarith
  · intro hgap i j hij
    have hle := hgap (Fin.rev_lt_rev.mpr hij)
    rw [hodgeTateVec, hodgeTateVec, Fin.rev_rev, Fin.rev_rev, coe_rev_eq, coe_rev_eq] at hle
    linarith

/-- Every strongly regular dominant weight is regular. -/
theorem IsStronglyRegularWeight.isRegularWeight {n : ℕ} {ξ : DominantWeight n}
    (h : IsStronglyRegularWeight ξ) : IsRegularWeight ξ := by
  intro i j hij
  have hle := h hij
  have hij_z := Int.lt_iff_add_one_le.mp (Nat.cast_lt.mpr hij)
  exact Int.lt_iff_add_one_le.mpr (by linarith)

/-- Every regular dominant weight is slightly regular in Shin's sense. -/
theorem IsRegularWeight.isSlightlyRegularWeight {n : ℕ} {ξ : DominantWeight n}
    (h : IsRegularWeight ξ) : IsSlightlyRegularWeight ξ := by
  refine Or.inr fun m heq hm_pos ↦ h ?_
  simp [Fin.lt_def]
  omega

/-- In odd rank `n`, every dominant weight is automatically slightly regular. -/
theorem isSlightlyRegularWeight_of_odd {n : ℕ} (ξ : DominantWeight n) (hodd : Odd n) :
    IsSlightlyRegularWeight ξ := Or.inl hodd

/-- The canonical staircase weight `rhoDominantWeight n` is regular for every `n`. -/
theorem isRegularWeight_rhoDominantWeight (n : ℕ) : IsRegularWeight (rhoDominantWeight n) := by
  intro i j hij
  rw [rhoDominantWeight_a, rhoDominantWeight_a]
  have hij_z : (i : ℤ) < (j : ℤ) := Nat.cast_lt.mpr hij
  linarith

/-! ### 4. Clozel Purity Wall and Motivic Hodge-Tate Reflection Symmetry -/

/-- Clozel's purity / conjugate self-duality condition up to twist `c ∈ ℤ`, requiring
`aᵢ + aₙ₋₁₋ᵢ = c` for all `i : Fin n`. -/
def IsPureDualWeight {n : ℕ} (c : ℤ) (ξ : DominantWeight n) : Prop :=
  ∀ i : Fin n, ξ.a i + ξ.a (Fin.rev i) = c

/-- Unfolding identity for `IsPureDualWeight`. -/
theorem isPureDualWeight_def {n : ℕ} (c : ℤ) (ξ : DominantWeight n) :
    IsPureDualWeight c ξ = ∀ i : Fin n, ξ.a i + ξ.a (Fin.rev i) = c := rfl

/-- Existential Clozel purity predicate asserting that `ξ` lies on a purity wall for some `c`. -/
def IsPureWeight {n : ℕ} (ξ : DominantWeight n) : Prop := ∃ c : ℤ, IsPureDualWeight c ξ

/-- Unfolding identity for `IsPureWeight`. -/
theorem isPureWeight_def {n : ℕ} (ξ : DominantWeight n) :
    IsPureWeight ξ = ∃ c : ℤ, IsPureDualWeight c ξ := rfl

/-- Total motivic weight `w_tot = c + (n - 1)` attached to a `c`-pure algebraic weight on `GLₙ`. -/
def motivicWeight (n : ℕ) (c : ℤ) : ℤ := c + ((n : ℤ) - 1)

/-- Unfolding identity for `motivicWeight`. -/
theorem motivicWeight_def (n : ℕ) (c : ℤ) : motivicWeight n c = c + ((n : ℤ) - 1) := rfl

/-- At purity constant `c = 0`, the motivic weight equals `n - 1`. -/
@[simp]
theorem motivicWeight_zero_right (n : ℕ) : motivicWeight n 0 = (n : ℤ) - 1 := by
  simp [motivicWeight]

/-- Representation-theoretic characterization of Clozel purity: `IsPureDualWeight c ξ` holds if and
only if `ξ∨ ⊗ det^c = ξ`. -/
theorem isPureDualWeight_iff_dual_twist_eq {n : ℕ} (c : ℤ) (ξ : DominantWeight n) :
    IsPureDualWeight c ξ ↔ ξ.dual.twist c = ξ := by
  constructor
  · intro hp
    ext i
    have hi := hp i
    simp only [DominantWeight.twist_a, DominantWeight.dual_a]
    linarith
  · intro heq i
    have hi : (ξ.dual.twist c).a i = ξ.a i := congrArg (fun η ↦ η.a i) heq
    simp only [DominantWeight.twist_a, DominantWeight.dual_a] at hi
    linarith

/-- The trivial dominant weight `0` is pure of purity weight `c = 0`. -/
theorem isPureDualWeight_zero_weight (n : ℕ) :
    IsPureDualWeight 0 (0 : DominantWeight n) := fun _ ↦ by simp

/-- The canonical staircase weight `rhoDominantWeight n` is pure of constant `n - 1`. -/
theorem isPureDualWeight_rhoDominantWeight (n : ℕ) :
    IsPureDualWeight ((n : ℤ) - 1) (rhoDominantWeight n) := fun i ↦ by
  rw [rhoDominantWeight_a, rhoDominantWeight_a, coe_rev_eq]
  ring

/-- Twisting a `c`-pure weight by `k` produces a `(c + 2k)`-pure weight. -/
theorem IsPureDualWeight.twist {n : ℕ} {c : ℤ} {ξ : DominantWeight n}
    (hp : IsPureDualWeight c ξ) (k : ℤ) : IsPureDualWeight (c + 2 * k) (ξ.twist k) := fun i ↦ by
  have hi := hp i
  simp only [DominantWeight.twist_a]
  linarith

/-- Contragredient duality negates the purity constant `c`. -/
theorem IsPureDualWeight.dual {n : ℕ} {c : ℤ} {ξ : DominantWeight n}
    (hp : IsPureDualWeight c ξ) : IsPureDualWeight (-c) ξ.dual := fun i ↦ by
  have hi := hp (Fin.rev i)
  simp only [DominantWeight.dual_a, Fin.rev_rev] at hi ⊢
  linarith

/-- In positive rank `0 < n`, the purity constant `c` of a pure weight `ξ` is unique. -/
theorem isPureDualWeight_unique {n : ℕ} {c₁ c₂ : ℤ} {ξ : DominantWeight n}
    (hn : 0 < n) (h₁ : IsPureDualWeight c₁ ξ) (h₂ : IsPureDualWeight c₂ ξ) : c₁ = c₂ := by
  have eq1 := h₁ ⟨0, hn⟩
  have eq2 := h₂ ⟨0, hn⟩
  linarith

/-- Clozel's odd-rank parity constraint: if `n` is odd and `ξ` is `c`-pure, then `c` is even. -/
theorem even_of_odd_rank_of_isPureDualWeight {n : ℕ} {c : ℤ} {ξ : DominantWeight n}
    (hodd : Odd n) (hp : IsPureDualWeight c ξ) : Even c := by
  rcases hodd with ⟨m, rfl⟩
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hrev : Fin.rev mid = mid := by
    ext
    simp [mid, Fin.val_rev]
    omega
  have hmid := hp mid
  rw [hrev] at hmid
  exact ⟨ξ.a mid, by linarith⟩

/-- Exact Hodge-Tate reflection symmetry under `IsPureDualWeight c ξ`:
`hᵢ + hₙ₋₁₋ᵢ = c + (n - 1)` for every `i : Fin n`. -/
theorem hodgeTateVec_add_rev_of_isPureDualWeight {n : ℕ} {c : ℤ} {ξ : DominantWeight n}
    (hp : IsPureDualWeight c ξ) (i : Fin n) :
    hodgeTateVec ξ i + hodgeTateVec ξ (Fin.rev i) = c + ((n : ℤ) - 1) := by
  have hi := hp (Fin.rev i)
  rw [Fin.rev_rev] at hi
  rw [hodgeTateVec, hodgeTateVec, Fin.rev_rev, coe_rev_eq]
  linarith

/-- Reflection sanity check at the trivial weight `ξ = 0`: `hᵢ + hₙ₋₁₋ᵢ = n - 1`. -/
theorem hodgeTateVec_zero_add_rev {n : ℕ} (i : Fin n) :
    hodgeTateVec (0 : DominantWeight n) i + hodgeTateVec (0 : DominantWeight n) (Fin.rev i) =
      (n : ℤ) - 1 := by
  simpa using hodgeTateVec_add_rev_of_isPureDualWeight (isPureDualWeight_zero_weight n) i

/-- Equivalence between `IsPureDualWeight c ξ` and Hodge-Tate reflection symmetry of motivic
weight `motivicWeight n c = c + (n - 1)`. -/
theorem isPureDualWeight_iff_hodgeTateVec_add_rev {n : ℕ} (c : ℤ) (ξ : DominantWeight n) :
    IsPureDualWeight c ξ ↔
      ∀ i : Fin n, hodgeTateVec ξ i + hodgeTateVec ξ (Fin.rev i) = motivicWeight n c := by
  constructor
  · exact fun hp i ↦ motivicWeight_def n c ▸ hodgeTateVec_add_rev_of_isPureDualWeight hp i
  · intro hht i
    have hi := hht (Fin.rev i)
    rw [hodgeTateVec, hodgeTateVec, Fin.rev_rev, coe_rev_eq, motivicWeight] at hi
    linarith

/-- Total Hodge-Tate sum under `IsPureDualWeight c ξ`: `2 * ∑ i, hᵢ = n * (c + (n - 1))`. -/
theorem two_mul_sum_hodgeTateVec_of_isPureDualWeight {n : ℕ} {c : ℤ} {ξ : DominantWeight n}
    (hp : IsPureDualWeight c ξ) :
    2 * ∑ i : Fin n, hodgeTateVec ξ i = (n : ℤ) * (c + ((n : ℤ) - 1)) :=
  two_mul_sum_of_add_rev_eq _ _ (hodgeTateVec_add_rev_of_isPureDualWeight hp)

/-! ### 5. Positive-Root Weyl Dimension Formula and Small-Rank Evaluations -/

/-- Positive-root Weyl numerator `∏_{i < j} (hⱼ(ξ) - hᵢ(ξ))` over `ℚ`. -/
def weylNumerator {n : ℕ} (ξ : DominantWeight n) : ℚ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· > i),
    ((hodgeTateVec ξ j - hodgeTateVec ξ i : ℤ) : ℚ)

/-- Unfolding identity for `weylNumerator`. -/
theorem weylNumerator_def {n : ℕ} (ξ : DominantWeight n) :
    weylNumerator ξ =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· > i),
        ((hodgeTateVec ξ j - hodgeTateVec ξ i : ℤ) : ℚ) := rfl

/-- Weyl dimension `dim V_ξ = weylNumerator ξ / weylNumerator 0` over `ℚ`. -/
def weylDim {n : ℕ} (ξ : DominantWeight n) : ℚ :=
  weylNumerator ξ / weylNumerator (0 : DominantWeight n)

/-- Unfolding identity for `weylDim`. -/
theorem weylDim_def {n : ℕ} (ξ : DominantWeight n) :
    weylDim ξ = weylNumerator ξ / weylNumerator (0 : DominantWeight n) := rfl

/-- Strict positivity of `weylNumerator ξ` for every dominant integral weight `ξ`. -/
theorem weylNumerator_pos {n : ℕ} (ξ : DominantWeight n) : 0 < weylNumerator ξ := by
  rw [weylNumerator_def]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  exact Int.cast_pos.mpr (sub_pos.mpr (hodgeTateVec_strictMono ξ (Finset.mem_filter.mp hj).2))

/-- `weylNumerator ξ` is strictly nonzero, ensuring division in `weylDim` never hits zero. -/
theorem weylNumerator_ne_zero {n : ℕ} (ξ : DominantWeight n) : weylNumerator ξ ≠ 0 :=
  (weylNumerator_pos ξ).ne'

/-- The Weyl dimension of the trivial algebraic representation `0` is `1`. -/
@[simp]
theorem weylDim_zero (n : ℕ) : weylDim (0 : DominantWeight n) = 1 :=
  div_self (weylNumerator_ne_zero (0 : DominantWeight n))

/-- Every dominant algebraic weight `ξ` has strictly positive Weyl dimension. -/
theorem weylDim_pos {n : ℕ} (ξ : DominantWeight n) : 0 < weylDim ξ :=
  div_pos (weylNumerator_pos ξ) (weylNumerator_pos (0 : DominantWeight n))

private theorem weylNumerator_le_of_gap_le {n : ℕ} {ξ η : DominantWeight n}
    (h : ∀ ⦃i j : Fin n⦄, i < j →
      hodgeTateVec ξ j - hodgeTateVec ξ i ≤ hodgeTateVec η j - hodgeTateVec η i) :
    weylNumerator ξ ≤ weylNumerator η := by
  rw [weylNumerator_def, weylNumerator_def]
  refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j hj ↦ ?_)
    (fun i _ ↦ Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_))
  · exact_mod_cast sub_nonneg.mpr (hodgeTateVec_strictMono ξ (Finset.mem_filter.mp hj).2).le
  · exact_mod_cast sub_nonneg.mpr (hodgeTateVec_strictMono ξ (Finset.mem_filter.mp hj).2).le
  · exact_mod_cast h (Finset.mem_filter.mp hj).2

/-- Every dominant algebraic weight `ξ` satisfies `1 ≤ weylDim ξ`. -/
theorem one_le_weylDim {n : ℕ} (ξ : DominantWeight n) : 1 ≤ weylDim ξ := by
  rw [weylDim_def, one_le_div (weylNumerator_pos (0 : DominantWeight n))]
  refine weylNumerator_le_of_gap_le fun i j hij ↦ ?_
  simpa [hodgeTateVec_zero] using sub_le_hodgeTateVec_sub ξ hij.le

/-- `weylNumerator` is invariant under determinant twists. -/
@[simp]
theorem weylNumerator_twist {n : ℕ} (k : ℤ) (ξ : DominantWeight n) :
    weylNumerator (ξ.twist k) = weylNumerator ξ := by
  rw [weylNumerator_def, weylNumerator_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [hodgeTateVec_twist]
  congr 1
  ring

/-- `weylDim` is invariant under determinant twists `ξ ⊗ det^k`. -/
@[simp]
theorem weylDim_twist {n : ℕ} (k : ℤ) (ξ : DominantWeight n) :
    weylDim (ξ.twist k) = weylDim ξ := by simp [weylDim_def]

/-- `weylNumerator` is invariant under contragredient duality. -/
@[simp]
theorem weylNumerator_dual {n : ℕ} (ξ : DominantWeight n) :
    weylNumerator ξ.dual = weylNumerator ξ := by
  rw [weylNumerator_def, weylNumerator_def, Finset.prod_sigma' Finset.univ,
    Finset.prod_sigma' Finset.univ]
  refine Finset.prod_bij (fun p _ ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, gt_iff_lt] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ heq
    rcases p₁ with ⟨i₁, j₁⟩
    rcases p₂ with ⟨i₂, j₂⟩
    injection heq with h1 h2
    have hi : i₁ = i₂ := (Fin.rev_rev i₁).symm.trans ((congrArg Fin.rev h2).trans (Fin.rev_rev i₂))
    have hj : j₁ = j₂ := (Fin.rev_rev j₁).symm.trans ((congrArg Fin.rev h1).trans (Fin.rev_rev j₂))
    subst hi hj
    rfl
  · rintro ⟨i, j⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, gt_iff_lt] at hq
    refine ⟨⟨Fin.rev j, Fin.rev i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, gt_iff_lt]
      exact Fin.rev_lt_rev.mpr hq
    · dsimp only
      rw [Fin.rev_rev, Fin.rev_rev]
  · intro p _
    dsimp only
    rw [hodgeTateVec_dual, hodgeTateVec_dual]
    push_cast
    ring

/-- `weylDim` is invariant under contragredient duality (`dim V_{ξ∨} = dim V_ξ`). -/
@[simp]
theorem weylDim_dual {n : ℕ} (ξ : DominantWeight n) : weylDim ξ.dual = weylDim ξ := by
  simp [weylDim_def]

private theorem two_mul_sum_card_pairs_lt (n : ℕ) :
    2 * ∑ i : Fin n, (Finset.univ.filter (· > i)).card = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast :
        ∀ i : Fin m,
          (Finset.univ.filter (fun j : Fin (m + 1) ↦ j > i.castSucc)).card =
            (Finset.univ.filter (fun j : Fin m ↦ j > i)).card + 1 := by
      intro i
      have hbij :
          Finset.univ.filter (fun j : Fin (m + 1) ↦ j > i.castSucc) =
            insert (Fin.last m)
              ((Finset.univ.filter (fun j : Fin m ↦ j > i)).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · constructor
          · exact fun hk ↦ Or.inr ⟨k, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩
          · rintro (hlast | ⟨k', hk', heq⟩)
            · exact False.elim (Fin.castSucc_ne_last k hlast)
            · have hk_eq : k' = k := Fin.castSucc_inj.mp heq
              subst hk_eq
              exact Fin.castSucc_lt_castSucc_iff.mpr hk'
      rw [hbij, Finset.card_insert_of_notMem, Finset.card_map]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun k _ ↦ Fin.castSucc_ne_last k
    have hlast :
        (Finset.univ.filter (fun j : Fin (m + 1) ↦ j > Fin.last m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ ↦ not_lt_of_ge (Fin.le_last j)
    simp only [hcast, hlast, add_zero, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    cases m with
    | zero => simp at ih ⊢
    | succ r =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

private theorem card_pairs_lt (n : ℕ) :
    ∑ i : Fin n, (Finset.univ.filter (· > i)).card = n * (n - 1) / 2 := by
  rw [← two_mul_sum_card_pairs_lt n, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Exact evaluation of `weylNumerator` on `rhoDominantWeight n`:
`weylNumerator (rhoDominantWeight n) = 2 ^ (n(n-1)/2) * weylNumerator 0`. -/
theorem weylNumerator_rhoDominantWeight (n : ℕ) :
    weylNumerator (rhoDominantWeight n) =
      (2 : ℚ) ^ (n * (n - 1) / 2) * weylNumerator (0 : DominantWeight n) := by
  rw [weylNumerator_def, weylNumerator_def]
  have hfac : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (· > i),
        ((hodgeTateVec (rhoDominantWeight n) j - hodgeTateVec (rhoDominantWeight n) i : ℤ) : ℚ)) =
        (2 : ℚ) ^ (Finset.univ.filter (· > i)).card *
          ∏ j ∈ Finset.univ.filter (· > i),
            ((hodgeTateVec (0 : DominantWeight n) j - hodgeTateVec (0 : DominantWeight n) i : ℤ) :
              ℚ) := fun i ↦ by
    rw [Finset.prod_congr (g := fun j ↦
      2 * ((hodgeTateVec (0 : DominantWeight n) j - hodgeTateVec (0 : DominantWeight n) i : ℤ) :
        ℚ)) rfl fun j _ ↦ ?_, Finset.prod_mul_distrib, Finset.prod_const]
    simp only [hodgeTateVec_rhoDominantWeight, hodgeTateVec_zero]
    push_cast
    ring
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, card_pairs_lt]

/-- Steinberg dimension identity: `weylDim (rhoDominantWeight n) = 2 ^ (n(n-1)/2)`. -/
@[simp]
theorem weylDim_rhoDominantWeight (n : ℕ) :
    weylDim (rhoDominantWeight n) = (2 : ℚ) ^ (n * (n - 1) / 2) := by
  rw [weylDim_def, weylNumerator_rhoDominantWeight,
    mul_div_cancel_right₀ _ (weylNumerator_ne_zero (0 : DominantWeight n))]

/-- Steinberg lower bound: every regular dominant weight `ξ` satisfies
`2 ^ (n(n-1)/2) ≤ weylDim ξ`. -/
theorem two_pow_le_weylDim_of_isRegularWeight {n : ℕ} {ξ : DominantWeight n}
    (hreg : IsRegularWeight ξ) :
    (2 : ℚ) ^ (n * (n - 1) / 2) ≤ weylDim ξ := by
  rw [← weylDim_rhoDominantWeight n, weylDim_def, weylDim_def,
    div_le_div_iff_of_pos_right (weylNumerator_pos (0 : DominantWeight n))]
  have hgap := (isRegularWeight_iff_hodgeTateVec_gap ξ).mp hreg
  refine weylNumerator_le_of_gap_le fun i j hij ↦ ?_
  simpa [hodgeTateVec_rhoDominantWeight, mul_sub] using hgap hij

/-- In rank `1`, every dominant weight has Weyl dimension `1`. -/
@[simp]
theorem weylDim_one (ξ : DominantWeight 1) : weylDim ξ = 1 := by
  have hnum : ∀ η : DominantWeight 1, weylNumerator η = 1 := fun η ↦ by
    rw [weylNumerator_def, Fin.prod_univ_one]
    have hemp : Finset.univ.filter (fun j : Fin 1 ↦ j > 0) = ∅ := by decide
    rw [hemp, Finset.prod_empty]
  rw [weylDim_def, hnum ξ, hnum 0, div_one]

/-- Explicit `GL₂` Weyl dimension formula: `weylDim (a₀, a₁) = a₀ - a₁ + 1`. -/
theorem weylDim_two (ξ : DominantWeight 2) :
    weylDim ξ = (ξ.a 0 : ℚ) - (ξ.a 1 : ℚ) + 1 := by
  have hnum : ∀ η : DominantWeight 2, weylNumerator η = (η.a 0 : ℚ) - (η.a 1 : ℚ) + 1 := fun η ↦ by
    rw [weylNumerator_def, Fin.prod_univ_two]
    rw [show Finset.univ.filter (fun j : Fin 2 ↦ j > 0) = {1} by decide,
      show Finset.univ.filter (fun j : Fin 2 ↦ j > 1) = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, mul_one,
      show hodgeTateVec η 0 = η.a 1 from add_zero (η.a 1),
      show hodgeTateVec η 1 = η.a 0 + 1 from rfl]
    push_cast
    ring
  rw [weylDim_def, hnum ξ, hnum 0]
  simp

private theorem weylNumerator_three_eq (η : DominantWeight 3) :
    weylNumerator η =
      ((η.a 0 : ℚ) - (η.a 1 : ℚ) + 1) * ((η.a 1 : ℚ) - (η.a 2 : ℚ) + 1) *
        ((η.a 0 : ℚ) - (η.a 2 : ℚ) + 2) := by
  rw [weylNumerator_def, Fin.prod_univ_three]
  rw [show Finset.univ.filter (fun j : Fin 3 ↦ j > 0) = {1, 2} by decide,
    show Finset.univ.filter (fun j : Fin 3 ↦ j > 1) = {2} by decide,
    show Finset.univ.filter (fun j : Fin 3 ↦ j > 2) = ∅ by decide,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_empty,
    show hodgeTateVec η 0 = η.a 2 from add_zero (η.a 2),
    show hodgeTateVec η 1 = η.a 1 + 1 from rfl,
    show hodgeTateVec η 2 = η.a 0 + 2 from rfl]
  push_cast
  ring

/-- Explicit `GL₃` Weyl dimension formula:
`weylDim (a₀, a₁, a₂) = (a₀ - a₁ + 1) * (a₁ - a₂ + 1) * (a₀ - a₂ + 2) / 2`. -/
theorem weylDim_three (ξ : DominantWeight 3) :
    weylDim ξ = ((ξ.a 0 : ℚ) - (ξ.a 1 : ℚ) + 1) * ((ξ.a 1 : ℚ) - (ξ.a 2 : ℚ) + 1) *
      ((ξ.a 0 : ℚ) - (ξ.a 2 : ℚ) + 2) / 2 := by
  rw [weylDim_def, weylNumerator_three_eq ξ, weylNumerator_three_eq 0]
  simp only [zero_a, Pi.zero_apply, Int.cast_zero]
  norm_num

/-! ### 6. Graded Cohomology Concentration on Compact Signature `(1, n - 1)` Shimura Varieties -/

/-- Middle cohomological degree `d` inside `Fin (2 * d + 1)` on a variety of dimension `d`. -/
def middleDegree (d : ℕ) : Fin (2 * d + 1) := ⟨d, by omega⟩

/-- Unfolding identity for `middleDegree`. -/
theorem middleDegree_def (d : ℕ) : middleDegree d = ⟨d, by omega⟩ := rfl

/-- Underlying natural degree of `middleDegree d`. -/
theorem val_middleDegree (d : ℕ) : (middleDegree d : ℕ) = d := rfl

/-- `middleDegree d` is fixed by the Poincaré duality involution `Fin.rev` on `Fin (2 * d + 1)`. -/
theorem rev_middleDegree (d : ℕ) : Fin.rev (middleDegree d) = middleDegree d := by
  ext
  simp [middleDegree, Fin.val_rev]
  omega

/-- Alternating Euler-Poincaré characteristic `χ(b) = ∑_{q=0}^{2d} (-1)^q b_q`. -/
def eulerChar {d : ℕ} (b : Fin (2 * d + 1) → ℕ) : ℤ :=
  ∑ q : Fin (2 * d + 1), (-1 : ℤ) ^ (q : ℕ) * (b q : ℤ)

/-- Unfolding identity for `eulerChar`. -/
theorem eulerChar_def {d : ℕ} (b : Fin (2 * d + 1) → ℕ) :
    eulerChar b = ∑ q : Fin (2 * d + 1), (-1 : ℤ) ^ (q : ℕ) * (b q : ℤ) := rfl

/-- Total graded Betti rank `∑_{q=0}^{2d} b_q`. -/
def totalBetti {d : ℕ} (b : Fin (2 * d + 1) → ℕ) : ℕ := ∑ q : Fin (2 * d + 1), b q

/-- Unfolding identity for `totalBetti`. -/
theorem totalBetti_def {d : ℕ} (b : Fin (2 * d + 1) → ℕ) :
    totalBetti b = ∑ q : Fin (2 * d + 1), b q := rfl

/-- Off-middle-degree vanishing predicate (`∀ q ≠ d, b_q = 0`), capturing Vogan-Zuckerman and
Matsushima vanishing outside middle degree `d = n - 1` for regular cohomological weights. -/
def IsMiddleConcentrated {d : ℕ} (b : Fin (2 * d + 1) → ℕ) : Prop :=
  ∀ q : Fin (2 * d + 1), q ≠ middleDegree d → b q = 0

/-- Unfolding identity for `IsMiddleConcentrated`. -/
theorem isMiddleConcentrated_def {d : ℕ} (b : Fin (2 * d + 1) → ℕ) :
    IsMiddleConcentrated b = ∀ q : Fin (2 * d + 1), q ≠ middleDegree d → b q = 0 := rfl

/-- Poincaré duality symmetry `b_{2d - q} = b_q` of a graded Betti sequence. -/
def IsPoincareSymmetric {d : ℕ} (b : Fin (2 * d + 1) → ℕ) : Prop :=
  ∀ q : Fin (2 * d + 1), b (Fin.rev q) = b q

/-- Unfolding identity for `IsPoincareSymmetric`. -/
theorem isPoincareSymmetric_def {d : ℕ} (b : Fin (2 * d + 1) → ℕ) :
    IsPoincareSymmetric b = ∀ q : Fin (2 * d + 1), b (Fin.rev q) = b q := rfl

/-- Under off-middle-degree vanishing, `χ(b)` collapses to `(-1)^d * b_d`. -/
theorem eulerChar_of_isMiddleConcentrated {d : ℕ} {b : Fin (2 * d + 1) → ℕ}
    (hvan : IsMiddleConcentrated b) :
    eulerChar b = (-1 : ℤ) ^ d * (b (middleDegree d) : ℤ) := by
  rw [eulerChar_def, Finset.sum_eq_single (middleDegree d)]
  · simp [val_middleDegree]
  · intro q _ hne
    rw [hvan q hne]
    simp
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ (middleDegree d)))

/-- Sign-definite middle-degree multiplicity formula: under off-middle-degree vanishing,
`(-1)^d * χ(b) = b_d`, eliminating all virtual sign cancellation across cohomological degrees. -/
theorem sign_mul_eulerChar_of_isMiddleConcentrated {d : ℕ} {b : Fin (2 * d + 1) → ℕ}
    (hvan : IsMiddleConcentrated b) :
    (-1 : ℤ) ^ d * eulerChar b = (b (middleDegree d) : ℤ) := by
  rw [eulerChar_of_isMiddleConcentrated hvan, ← mul_assoc, ← pow_add, ← two_mul]
  have h1 : (-1 : ℤ) ^ (2 * d) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h1, one_mul]

/-- Under off-middle-degree vanishing, the total graded Betti rank equals `b_d`. -/
theorem totalBetti_of_isMiddleConcentrated {d : ℕ} {b : Fin (2 * d + 1) → ℕ}
    (hvan : IsMiddleConcentrated b) :
    totalBetti b = b (middleDegree d) := by
  rw [totalBetti_def, Finset.sum_eq_single (middleDegree d)]
  · exact fun q _ hne ↦ hvan q hne
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ (middleDegree d)))

/-- Effective non-vanishing criterion: if `b` is concentrated in middle degree `d` and `χ(b) ≠ 0`,
then the middle-degree Betti multiplicity `b_d` is strictly positive. -/
theorem middle_betti_pos_of_eulerChar_ne_zero {d : ℕ} {b : Fin (2 * d + 1) → ℕ}
    (hvan : IsMiddleConcentrated b) (hχ : eulerChar b ≠ 0) :
    0 < b (middleDegree d) := by
  have hmul := sign_mul_eulerChar_of_isMiddleConcentrated hvan
  have hsign : (-1 : ℤ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hne : (b (middleDegree d) : ℤ) ≠ 0 := hmul ▸ mul_ne_zero hsign hχ
  exact Nat.pos_of_ne_zero fun hb0 ↦ hne (by simp [hb0])

/-- Under off-middle-degree vanishing, `χ(b) ≠ 0` is equivalent to `0 < b_d`. -/
theorem eulerChar_ne_zero_iff_middle_betti_pos {d : ℕ} {b : Fin (2 * d + 1) → ℕ}
    (hvan : IsMiddleConcentrated b) :
    eulerChar b ≠ 0 ↔ 0 < b (middleDegree d) := by
  constructor
  · exact middle_betti_pos_of_eulerChar_ne_zero hvan
  · intro _ hχ0
    have hmul := sign_mul_eulerChar_of_isMiddleConcentrated hvan
    rw [hχ0, mul_zero] at hmul
    omega

/-- Every middle-concentrated graded Betti sequence automatically satisfies Poincaré symmetry. -/
theorem isPoincareSymmetric_of_isMiddleConcentrated {d : ℕ} {b : Fin (2 * d + 1) → ℕ}
    (hvan : IsMiddleConcentrated b) : IsPoincareSymmetric b := by
  intro q
  by_cases hq : q = middleDegree d
  · subst hq
    rw [rev_middleDegree]
  · have hrev : Fin.rev q ≠ middleDegree d := fun heq ↦
      hq (by simpa [Fin.rev_rev, rev_middleDegree] using congrArg Fin.rev heq)
    rw [hvan (Fin.rev q) hrev, hvan q hq]

/-- A graded cohomology Betti table concentrated in middle degree `d` on a compact smooth
projective variety of complex dimension `d`. -/
@[ext]
structure MiddleDegreeCohomology (d : ℕ) where
  /-- Graded Betti numbers `b₀, b₁, …, b_{2d}`. -/
  betti : Fin (2 * d + 1) → ℕ
  /-- Vanishing of `betti q` for all `q ≠ middleDegree d`. -/
  vanish_off_middle : IsMiddleConcentrated betti

/-- Canonical constructor for `MiddleDegreeCohomology d` with middle-degree multiplicity `m`. -/
def singleMiddleCohomology (d m : ℕ) : MiddleDegreeCohomology d where
  betti q := if q = middleDegree d then m else 0
  vanish_off_middle q hq := by simp [hq]

/-- Unfolding identity for `singleMiddleCohomology`. -/
theorem singleMiddleCohomology_def (d m : ℕ) :
    singleMiddleCohomology d m =
      ⟨fun q ↦ if q = middleDegree d then m else 0, fun q hq ↦ by simp [hq]⟩ := rfl

/-- Middle-degree Betti evaluation of `singleMiddleCohomology d m`. -/
@[simp]
theorem singleMiddleCohomology_betti_middle (d m : ℕ) :
    (singleMiddleCohomology d m).betti (middleDegree d) = m := by
  simp [singleMiddleCohomology]

/-- Reconstructing a middle-concentrated cohomology object from its middle Betti number recovers
the original object. -/
theorem singleMiddleCohomology_betti_middle_eq {d : ℕ} (C : MiddleDegreeCohomology d) :
    singleMiddleCohomology d (C.betti (middleDegree d)) = C := by
  ext q
  by_cases hq : q = middleDegree d
  · subst hq
    simp
  · simp only [singleMiddleCohomology, hq, ↓reduceIte]
    exact (C.vanish_off_middle q hq).symm

/-- Canonical bijection between `MiddleDegreeCohomology d` and `ℕ`. -/
def middleDegreeCohomologyEquivNat (d : ℕ) : MiddleDegreeCohomology d ≃ ℕ where
  toFun C := C.betti (middleDegree d)
  invFun m := singleMiddleCohomology d m
  left_inv := singleMiddleCohomology_betti_middle_eq
  right_inv := singleMiddleCohomology_betti_middle d

/-- Unfolding identity for `middleDegreeCohomologyEquivNat`. -/
theorem middleDegreeCohomologyEquivNat_def (d : ℕ) :
    middleDegreeCohomologyEquivNat d =
      ⟨fun C ↦ C.betti (middleDegree d), singleMiddleCohomology d,
        singleMiddleCohomology_betti_middle_eq, singleMiddleCohomology_betti_middle d⟩ := rfl

/-- Signed Euler characteristic of any `MiddleDegreeCohomology d` equals its middle Betti number. -/
theorem MiddleDegreeCohomology.sign_mul_eulerChar {d : ℕ} (C : MiddleDegreeCohomology d) :
    (-1 : ℤ) ^ d * eulerChar C.betti = (C.betti (middleDegree d) : ℤ) :=
  sign_mul_eulerChar_of_isMiddleConcentrated C.vanish_off_middle

/-- Nonzero Euler characteristic on `MiddleDegreeCohomology d` forces positive middle Betti rank. -/
theorem MiddleDegreeCohomology.middle_betti_pos {d : ℕ} (C : MiddleDegreeCohomology d)
    (hχ : eulerChar C.betti ≠ 0) : 0 < C.betti (middleDegree d) :=
  middle_betti_pos_of_eulerChar_ne_zero C.vanish_off_middle hχ

/-! ### 7. Concrete Unconditional Producers and Sharpness Counterexamples -/

/-- Concrete strongly regular self-dual weight `ξ = (2, 0, -2)` on `Fin 3`, corresponding to the
27-dimensional representation `Sym²(Ad⁰)` of `GL₃`. -/
def symTwoAdjointWeight : DominantWeight 3 where
  a := ![2, 0, -2]
  antitone_a := by decide

/-- Unfolding identity for `symTwoAdjointWeight`. -/
theorem symTwoAdjointWeight_def : symTwoAdjointWeight.a = ![2, 0, -2] := rfl

/-- `symTwoAdjointWeight = (2, 0, -2)` is strongly regular, regular, slightly regular, and
`0`-pure, with Hodge-Tate numbers `(-2, 1, 4)` and Weyl dimension `27`. -/
theorem symTwoAdjointWeight_properties :
    IsStronglyRegularWeight symTwoAdjointWeight ∧ IsRegularWeight symTwoAdjointWeight ∧
      IsSlightlyRegularWeight symTwoAdjointWeight ∧ IsPureDualWeight 0 symTwoAdjointWeight ∧
      IsPureWeight symTwoAdjointWeight ∧ hodgeTateVec symTwoAdjointWeight = ![-2, 1, 4] ∧
      weylDim symTwoAdjointWeight = 27 := by
  have hstrong : IsStronglyRegularWeight symTwoAdjointWeight := by
    rw [isStronglyRegularWeight_def]
    decide
  have hpure : IsPureDualWeight 0 symTwoAdjointWeight := by
    rw [isPureDualWeight_def]
    decide
  refine ⟨hstrong, hstrong.isRegularWeight, hstrong.isRegularWeight.isSlightlyRegularWeight,
    hpure, ⟨0, hpure⟩, ?_, ?_⟩
  · ext i
    fin_cases i
    all_goals decide
  · rw [weylDim_three]
    norm_num [symTwoAdjointWeight]

/-- Concrete strongly regular pure weight `ξ = (3, -1)` on `Fin 2` with purity constant `c = 2`. -/
def regularWeightTwo : DominantWeight 2 where
  a := ![3, -1]
  antitone_a := by decide

/-- Unfolding identity for `regularWeightTwo`. -/
theorem regularWeightTwo_def : regularWeightTwo.a = ![3, -1] := rfl

/-- `regularWeightTwo = (3, -1)` is strongly regular, regular, slightly regular, and `2`-pure,
with Hodge-Tate numbers `(-1, 4)` and Weyl dimension `5`. -/
theorem regularWeightTwo_properties :
    IsStronglyRegularWeight regularWeightTwo ∧ IsRegularWeight regularWeightTwo ∧
      IsSlightlyRegularWeight regularWeightTwo ∧ IsPureDualWeight 2 regularWeightTwo ∧
      IsPureWeight regularWeightTwo ∧ hodgeTateVec regularWeightTwo = ![-1, 4] ∧
      weylDim regularWeightTwo = 5 := by
  have hstrong : IsStronglyRegularWeight regularWeightTwo := by
    rw [isStronglyRegularWeight_def]
    decide
  have hpure : IsPureDualWeight 2 regularWeightTwo := by
    rw [isPureDualWeight_def]
    decide
  refine ⟨hstrong, hstrong.isRegularWeight, hstrong.isRegularWeight.isSlightlyRegularWeight,
    hpure, ⟨2, hpure⟩, ?_, ?_⟩
  · ext i
    fin_cases i
    all_goals decide
  · rw [weylDim_two]
    norm_num [regularWeightTwo]

/-- Strictness of the regularity hierarchy: `rhoDominantWeight 3 = (2, 1, 0)` is regular without
being strongly regular, `0` on `Fin 3` is slightly regular without being regular, and `0` on
`Fin 2` is not slightly regular. -/
theorem regularity_hierarchy_strictness :
    ¬ IsStronglyRegularWeight (rhoDominantWeight 3) ∧
      IsSlightlyRegularWeight (0 : DominantWeight 3) ∧
      ¬ IsRegularWeight (0 : DominantWeight 3) ∧
      ¬ IsSlightlyRegularWeight (0 : DominantWeight 2) := by
  refine ⟨?_, isSlightlyRegularWeight_of_odd 0 ⟨1, rfl⟩, ?_, ?_⟩
  · intro hstrong
    have hle := hstrong (by decide : (0 : Fin 3) < 1)
    simp only [rhoDominantWeight_a, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hle
    omega
  · intro hreg
    have hlt := hreg (by decide : (0 : Fin 3) < 1)
    simp at hlt
  · rintro (⟨k, hk⟩ | heven)
    · omega
    · have hlt := heven 1 rfl Nat.one_pos
      simp at hlt

/-- Concrete `MiddleDegreeCohomology` producer in dimension `d = 1` (compact Shimura curve). -/
def shimuraCurveCohomology : MiddleDegreeCohomology 1 := singleMiddleCohomology 1 3

/-- Unfolding identity for `shimuraCurveCohomology`. -/
theorem shimuraCurveCohomology_def : shimuraCurveCohomology = singleMiddleCohomology 1 3 := rfl

/-- Concrete `MiddleDegreeCohomology` producer in dimension `d = 2` (Picard unitary surface). -/
def picardSurfaceCohomology : MiddleDegreeCohomology 2 := singleMiddleCohomology 2 27

/-- Unfolding identity for `picardSurfaceCohomology`. -/
theorem picardSurfaceCohomology_def : picardSurfaceCohomology = singleMiddleCohomology 2 27 := rfl

/-- Both `shimuraCurveCohomology` and `picardSurfaceCohomology` are Poincaré-symmetric with
nonzero Euler characteristics `-3` and `27`. -/
theorem concrete_cohomology_producers_poincare_and_eulerChar :
    eulerChar shimuraCurveCohomology.betti = -3 ∧
      IsPoincareSymmetric shimuraCurveCohomology.betti ∧
      eulerChar picardSurfaceCohomology.betti = 27 ∧
      IsPoincareSymmetric picardSurfaceCohomology.betti := by
  refine ⟨?_, isPoincareSymmetric_of_isMiddleConcentrated shimuraCurveCohomology.vanish_off_middle,
    ?_, isPoincareSymmetric_of_isMiddleConcentrated picardSurfaceCohomology.vanish_off_middle⟩
  · rw [shimuraCurveCohomology_def, eulerChar_of_isMiddleConcentrated
      (singleMiddleCohomology 1 3).vanish_off_middle]
    norm_num
  · rw [picardSurfaceCohomology_def, eulerChar_of_isMiddleConcentrated
      (singleMiddleCohomology 2 27).vanish_off_middle]
    norm_num

/-- Sharpness counterexample 1: non-dominant `![0, 1]` on `Fin 2` collides `h₀ = h₁ = 1`. -/
def nonDominantCollisionWeight : Fin 2 → ℤ := ![0, 1]

/-- Unfolding identity for `nonDominantCollisionWeight`. -/
theorem nonDominantCollisionWeight_def : nonDominantCollisionWeight = ![0, 1] := rfl

/-- `nonDominantCollisionWeight = ![0, 1]` fails dominance (`¬ Antitone`) and produces colliding,
non-injective Hodge-Tate numbers `h₀ = h₁ = 1`. -/
theorem nonDominantCollisionWeight_not_injective_hodgeTate :
    ¬ Antitone nonDominantCollisionWeight ∧ rawHodgeTateVec nonDominantCollisionWeight 0 = 1 ∧
      rawHodgeTateVec nonDominantCollisionWeight 1 = 1 ∧
      ¬ Function.Injective (rawHodgeTateVec nonDominantCollisionWeight) := by
  refine ⟨fun hant ↦ ?_, by decide, by decide, fun hinj ↦ (by decide : (0 : Fin 2) ≠ 1) (hinj ?_)⟩
  · have hbad := hant (by decide : (0 : Fin 2) ≤ 1)
    norm_num [nonDominantCollisionWeight] at hbad
  · decide

/-- Sharpness counterexample 2a: on `d = 1`, `b = ![1, 2, 1]` has `χ(b) = 0` despite
`b₁ = 2 > 0`. -/
def cancellingBettiExample : Fin (2 * 1 + 1) → ℕ := ![1, 2, 1]

/-- Unfolding identity for `cancellingBettiExample`. -/
theorem cancellingBettiExample_def : cancellingBettiExample = ![1, 2, 1] := rfl

/-- Without off-middle-degree vanishing, `cancellingBettiExample` satisfies Poincaré symmetry and
`b₁ = 2 > 0` while its Euler characteristic vanishes (`χ = 1 - 2 + 1 = 0`). -/
theorem cancellingBettiExample_eulerChar_zero :
    IsPoincareSymmetric cancellingBettiExample ∧ ¬ IsMiddleConcentrated cancellingBettiExample ∧
      eulerChar cancellingBettiExample = 0 ∧ cancellingBettiExample (middleDegree 1) = 2 := by
  refine ⟨?_, fun hconc ↦ ?_, ?_, rfl⟩
  · rw [isPoincareSymmetric_def]
    decide
  · have hb0 := hconc 0 (by decide : (0 : Fin 3) ≠ middleDegree 1)
    norm_num [cancellingBettiExample] at hb0
  · rw [eulerChar_def, Fin.sum_univ_three]
    norm_num [cancellingBettiExample]

/-- Sharpness counterexample 2b: on `d = 1`, `b = ![2, 1, 2]` has `(-1)^1 * χ(b) = -3 < 0`. -/
def signFlippedBettiExample : Fin (2 * 1 + 1) → ℕ := ![2, 1, 2]

/-- Unfolding identity for `signFlippedBettiExample`. -/
theorem signFlippedBettiExample_def : signFlippedBettiExample = ![2, 1, 2] := rfl

/-- When off-middle-degree cohomology dominates (`b = ![2, 1, 2]`), `(-1)^d * χ(b)` is strictly
negative even though `χ(b) ≠ 0` and `b_d = 1 > 0`. -/
theorem signFlippedBettiExample_opposite_sign :
    ¬ IsMiddleConcentrated signFlippedBettiExample ∧ eulerChar signFlippedBettiExample = 3 ∧
      (-1 : ℤ) ^ 1 * eulerChar signFlippedBettiExample < 0 := by
  have hχ : eulerChar signFlippedBettiExample = 3 := by
    rw [eulerChar_def, Fin.sum_univ_three]
    norm_num [signFlippedBettiExample]
  refine ⟨fun hconc ↦ ?_, hχ, ?_⟩
  · have hb0 := hconc 0 (by decide : (0 : Fin 3) ≠ middleDegree 1)
    norm_num [signFlippedBettiExample] at hb0
  · rw [hχ]
    norm_num

/-- Sharpness counterexample 3: regular impure weight `ξ = (3, 0, -1)` on `Fin 3`. -/
def impureRegularWeightThree : DominantWeight 3 := ⟨![3, 0, -1], by decide⟩

/-- Unfolding identity for `impureRegularWeightThree`. -/
theorem impureRegularWeightThree_def : impureRegularWeightThree.a = ![3, 0, -1] := rfl

/-- `impureRegularWeightThree = (3, 0, -1)` is regular, fails `IsPureWeight`, and admits no
constant `w ∈ ℤ` with `hᵢ + h_{2-i} = w` for all `i : Fin 3`. -/
theorem impureRegularWeightThree_not_pure_and_no_reflection_const :
    IsRegularWeight impureRegularWeightThree ∧ ¬ IsPureWeight impureRegularWeightThree ∧
      ¬ ∃ w : ℤ, ∀ i : Fin 3,
        hodgeTateVec impureRegularWeightThree i +
          hodgeTateVec impureRegularWeightThree (Fin.rev i) = w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isRegularWeight_def]
    decide
  · rintro ⟨c, hp⟩
    have e0 := hp 0
    have e1 := hp 1
    have v0 : impureRegularWeightThree.a 0 + impureRegularWeightThree.a (Fin.rev 0) = 2 := by decide
    have v1 : impureRegularWeightThree.a 1 + impureRegularWeightThree.a (Fin.rev 1) = 0 := by decide
    omega
  · rintro ⟨w, hw⟩
    have e0 := hw 0
    have e1 := hw 1
    have v0 : hodgeTateVec impureRegularWeightThree 0 +
      hodgeTateVec impureRegularWeightThree (Fin.rev 0) = 4 := by decide
    have v1 : hodgeTateVec impureRegularWeightThree 1 +
      hodgeTateVec impureRegularWeightThree (Fin.rev 1) = 2 := by decide
    omega

end GaloisRepresentations.RamanujanWeightPurity.RegularWeightCohomology
