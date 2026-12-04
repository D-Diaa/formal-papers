module

public import PaperLib.LinearAlgebra.TensorAlgebra.ShuffleGroup
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Truncation Tail Ideals, Augmentation Nilpotency, and Exponential-Logarithm Calculus

This module develops the nilpotent ideal filtration, finite exponential and logarithm calculus,
degree-1 exponential shuffle relations, and Baker–Campbell–Hausdorff (BCH) truncation congruences
on `TruncatedTensor R ι k` for an arbitrary alphabet `ι`:

1. **Truncation tail two-sided ideals (`TruncatedTensor.truncTailIdeal`)**: descending chain of
   two-sided ideals cutting out coordinates below level `m`, with monotonicity, vanishing above
   `k`, submultiplicativity `truncTailIdeal R ι k r * truncTailIdeal R ι k s ≤
   truncTailIdeal R ι k (r + s)`, and commutator containment.
2. **Augmentation ideal and nilpotency (`TruncatedTensor.augIdeal`)**: the stage-`1` ideal
   `augIdeal R ι k = truncTailIdeal R ι k 1` characterized by `X.levelZero = 0` (containing
   `TruncatedTensor.inclLinearMap R ι k v`), together with uniform nilpotency `X ^ (k + 1) = 0` on
   `augIdeal R ι k` and `(S - 1) ^ (k + 1) = 0` whenever `S.levelZero = 1`.
3. **Finite exponential and logarithm calculus**: explicit `Finset.range (k + 1)` formulas for
   `IsNilpotent.exp` and `IsNilpotent.log` without any global `Algebra ℚ (TruncatedTensor R ι k)`
   diamond, level-`0` augmentation laws, mutual inversion (`log_exp_of_mem_augIdeal`,
   `exp_log_of_levelZero_eq_one`), inverse laws, and naturality with respect to `antipode`,
   `mapRingHom`, and `tuckerCongr`.
4. **Degree-1 exponentials and shuffle relations**: exact coordinate formulas for
   `(inclLinearMap R ι k v) ^ m` and `IsNilpotent.exp (inclLinearMap R ι k v)`, and proof that
   `IsNilpotent.exp (inclLinearMap R ι k v)` satisfies Ree's shuffle relations
   (`hasShuffleRelations_exp_inclLinearMap`).
5. **BCH and truncation-ideal congruences**: congruence of `IsNilpotent.exp` modulo
   `truncTailIdeal R ι k m`, first-order multiplicativity modulo `truncTailIdeal R ι k (r + s)`, and
   the group-commutator BCH congruence `exp X * exp Y * exp (-X) * exp (-Y) ≡ 1 + (X * Y - Y * X)`
   modulo `truncTailIdeal R ι k (r + s + 1)`.
6. **Concrete rational witnesses in `TruncatedTensor ℚ (Fin 2) 2`**: rational pushforward
   `reeWitnessRat` of `reeWitness` with `IsNilpotent.log reeWitnessRat ∈ augIdeal ℚ (Fin 2) 2` and
   nonzero level-`2` Lévy area `2`, separated from all symmetric degree-`1` exponentials
   `IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v)`.

## Main declarations

- `TruncatedTensor.truncTailIdeal`, `TruncatedTensor.instIsTwoSidedTruncTailIdeal`,
  `TruncatedTensor.mem_truncTailIdeal_iff`, `TruncatedTensor.truncTailIdeal_zero`,
  `TruncatedTensor.truncTailIdeal_mono`, `TruncatedTensor.truncTailIdeal_eq_bot_of_lt`,
  `TruncatedTensor.mul_mem_truncTailIdeal`, `TruncatedTensor.commutator_mem_truncTailIdeal`.
- `TruncatedTensor.augIdeal`, `TruncatedTensor.instIsTwoSidedAugIdeal`,
  `TruncatedTensor.mem_augIdeal_iff`, `TruncatedTensor.inclLinearMap_mem_augIdeal`,
  `TruncatedTensor.pow_mem_truncTailIdeal_of_mem_augIdeal`,
  `TruncatedTensor.pow_succ_eq_zero_of_mem_augIdeal`, `TruncatedTensor.isNilpotent_of_mem_augIdeal`,
  `TruncatedTensor.sub_one_mem_augIdeal_of_levelZero_eq_one`,
  `TruncatedTensor.pow_succ_sub_one_eq_zero_of_levelZero_eq_one`,
  `TruncatedTensor.isNilpotent_sub_one_of_levelZero_eq_one`.
- `TruncatedTensor.exp_eq_sum_range`, `TruncatedTensor.log_eq_sum_range`,
  `TruncatedTensor.levelZero_exp`, `TruncatedTensor.exp_sub_one_mem_augIdeal`,
  `TruncatedTensor.levelZero_log`, `TruncatedTensor.log_mem_augIdeal`,
  `TruncatedTensor.log_exp_of_mem_augIdeal`, `TruncatedTensor.exp_log_of_levelZero_eq_one`,
  `TruncatedTensor.exp_neg_mul_exp`, `TruncatedTensor.exp_mul_exp_neg`,
  `TruncatedTensor.exp_antipode`, `TruncatedTensor.log_antipode`,
  `TruncatedTensor.mapRingHom_exp`, `TruncatedTensor.mapRingHom_log`,
  `TruncatedTensor.tuckerCongr_exp`, `TruncatedTensor.tuckerCongr_log`.
- `TruncatedTensor.coeff_pow_inclLinearMap`, `TruncatedTensor.coeff_exp_inclLinearMap`,
  `TruncatedTensor.hasShuffleRelations_exp_inclLinearMap`.
- `TruncatedTensor.exp_sub_exp_mem_truncTailIdeal`,
  `TruncatedTensor.exp_mul_exp_sub_exp_add_mem_truncTailIdeal`,
  `TruncatedTensor.exp_commutator_mem_truncTailIdeal`.
- `TruncatedTensor.reeWitnessRat`, `TruncatedTensor.log_reeWitnessRat_mem_augIdeal`,
  `TruncatedTensor.exp_log_reeWitnessRat`, `TruncatedTensor.log_reeWitnessRat_levyArea_eq_two`,
  `TruncatedTensor.reeWitnessRat_ne_exp_inclLinearMap`.
-/

@[expose] public section

namespace TruncatedTensor

/-! ### 1. Truncation tail two-sided ideals -/

section TruncTailIdeal

private lemma coeff_mul_eq_zero_of_lt {R ι : Type*} [Semiring R] {k r s : ℕ}
    {X Y : TruncatedTensor R ι k}
    (hX : ∀ j : Fin (k + 1), j.val < r → X.coeff j = 0)
    (hY : ∀ j : Fin (k + 1), j.val < s → Y.coeff j = 0)
    {j : Fin (k + 1)} (hj : j.val < r + s) :
    (X * Y).coeff j = 0 := by
  ext w
  rw [coeff_mul, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a.val < r
  · have hXa := congrFun (hX ⟨a.val, by omega⟩ (by dsimp; exact ha)) (Fin.take a.val (by omega) w)
    simp [hXa]
  · have hYb := congrFun (hY ⟨j.val - a.val, by omega⟩ (by dsimp; omega))
      (Fin.subword a.val (j.val - a.val) (by omega) w)
    simp [hYb]

/-- The two-sided ideal of `TruncatedTensor R ι k` consisting of tensors whose coordinates vanish
at all levels `j < m`. -/
def truncTailIdeal (R ι : Type*) [Semiring R] (k m : ℕ) : Ideal (TruncatedTensor R ι k) where
  carrier := { X | ∀ j : Fin (k + 1), j.val < m → X.coeff j = 0 }
  zero_mem' j _ := by ext w; simp
  add_mem' hX hY j hj := by ext w; simp [hX j hj, hY j hj]
  smul_mem' c X hX j hj := by
    ext w
    rw [smul_eq_mul, coeff_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hXa := congrFun (hX ⟨j.val - a.val, by omega⟩ (by dsimp; omega))
      (Fin.subword a.val (j.val - a.val) (by omega) w)
    simp [hXa]

/-- Definitional unfolding of `TruncatedTensor.truncTailIdeal R ι k m`. -/
lemma truncTailIdeal_def (R ι : Type*) [Semiring R] (k m : ℕ) :
    truncTailIdeal R ι k m =
      { carrier := { X | ∀ j : Fin (k + 1), j.val < m → X.coeff j = 0 }
        zero_mem' := (truncTailIdeal R ι k m).zero_mem'
        add_mem' := (truncTailIdeal R ι k m).add_mem'
        smul_mem' := (truncTailIdeal R ι k m).smul_mem' } := rfl

/-- Membership in `TruncatedTensor.truncTailIdeal R ι k m` is equivalent to vanishing of all
coordinates at levels `j < m`. -/
@[simp, grind =]
lemma mem_truncTailIdeal_iff {R ι : Type*} [Semiring R] {k m : ℕ} {X : TruncatedTensor R ι k} :
    X ∈ truncTailIdeal R ι k m ↔ ∀ j : Fin (k + 1), j.val < m → X.coeff j = 0 :=
  Iff.rfl

/-- Extracting pointwise vanishing at level `j` from membership in `truncTailIdeal R ι k m`. -/
lemma coeff_eq_zero_of_mem_truncTailIdeal {R ι : Type*} [Semiring R] {k m : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ truncTailIdeal R ι k m) {j : Fin (k + 1)}
    (hj : j.val < m) (w : Fin j.val → ι) :
    X.coeff j w = 0 :=
  congrFun (hX j hj) w

/-- Submultiplicativity of truncation tail ideals: if `X ∈ truncTailIdeal R ι k r` and
`Y ∈ truncTailIdeal R ι k s`, then `X * Y ∈ truncTailIdeal R ι k (r + s)`. -/
theorem mul_mem_truncTailIdeal {R ι : Type*} [Semiring R] {k r s : ℕ}
    {X Y : TruncatedTensor R ι k}
    (hX : X ∈ truncTailIdeal R ι k r) (hY : Y ∈ truncTailIdeal R ι k s) :
    X * Y ∈ truncTailIdeal R ι k (r + s) :=
  fun _ hj ↦ coeff_mul_eq_zero_of_lt hX hY hj

/-- Every `TruncatedTensor.truncTailIdeal R ι k m` is a two-sided ideal. -/
instance instIsTwoSidedTruncTailIdeal (R ι : Type*) [Semiring R] (k m : ℕ) :
    (truncTailIdeal R ι k m).IsTwoSided :=
  ⟨fun b hX _ hj ↦ coeff_mul_eq_zero_of_lt (r := m) (s := 0) hX
    (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) (by simpa using hj)⟩

/-- Ideal product inclusion `truncTailIdeal R ι k r * truncTailIdeal R ι k s ≤
truncTailIdeal R ι k (r + s)`. -/
theorem truncTailIdeal_mul_le (R ι : Type*) [Semiring R] (k r s : ℕ) :
    truncTailIdeal R ι k r * truncTailIdeal R ι k s ≤ truncTailIdeal R ι k (r + s) :=
  Ideal.mul_le.mpr fun _ hX _ hY ↦ mul_mem_truncTailIdeal hX hY

/-- At cutoff `m = 0`, `TruncatedTensor.truncTailIdeal R ι k 0` is the whole ring `⊤`. -/
@[simp, grind =]
theorem truncTailIdeal_zero (R ι : Type*) [Semiring R] (k : ℕ) :
    truncTailIdeal R ι k 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)

/-- Antitonicity of `TruncatedTensor.truncTailIdeal`: `m ≤ n` implies
`truncTailIdeal R ι k n ≤ truncTailIdeal R ι k m`. -/
theorem truncTailIdeal_mono {R ι : Type*} [Semiring R] {k m n : ℕ} (hmn : m ≤ n) :
    truncTailIdeal R ι k n ≤ truncTailIdeal R ι k m :=
  fun _ hX j hj ↦ hX j (lt_of_lt_of_le hj hmn)

/-- Whenever `k < m`, `TruncatedTensor.truncTailIdeal R ι k m` is the zero ideal `⊥`. -/
theorem truncTailIdeal_eq_bot_of_lt {R ι : Type*} [Semiring R] {k m : ℕ} (hkm : k < m) :
    truncTailIdeal R ι k m = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  ext j w
  exact coeff_eq_zero_of_mem_truncTailIdeal hX (by omega) w

/-- Zero-preserving scalar multiplication preserves `TruncatedTensor.truncTailIdeal R ι k m`. -/
theorem smul_mem_truncTailIdeal {M R ι : Type*} [Semiring R] [SMulZeroClass M R] {k m : ℕ}
    (c : M) {X : TruncatedTensor R ι k} (hX : X ∈ truncTailIdeal R ι k m) :
    c • X ∈ truncTailIdeal R ι k m := by
  intro j hj
  ext w
  rw [coeff_smul, coeff_eq_zero_of_mem_truncTailIdeal hX hj w, smul_zero, Pi.zero_apply]

/-- Powers of elements in `truncTailIdeal R ι k m` lie in `truncTailIdeal R ι k (n * m)`. -/
theorem pow_mem_truncTailIdeal {R ι : Type*} [Semiring R] {k m : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ truncTailIdeal R ι k m) (n : ℕ) :
    X ^ n ∈ truncTailIdeal R ι k (n * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_truncTailIdeal ih hX

/-- Over a ring `R`, the commutator `X * Y - Y * X` of elements in `truncTailIdeal R ι k r` and
`truncTailIdeal R ι k s` lies in `truncTailIdeal R ι k (r + s)`. -/
theorem commutator_mem_truncTailIdeal {R ι : Type*} [Ring R] {k r s : ℕ}
    {X Y : TruncatedTensor R ι k}
    (hX : X ∈ truncTailIdeal R ι k r) (hY : Y ∈ truncTailIdeal R ι k s) :
    X * Y - Y * X ∈ truncTailIdeal R ι k (r + s) :=
  (truncTailIdeal R ι k (r + s)).sub_mem (mul_mem_truncTailIdeal hX hY)
    (by rw [add_comm]; exact mul_mem_truncTailIdeal hY hX)

/-- Coefficient pushforward `TruncatedTensor.mapRingHom φ` preserves `truncTailIdeal`. -/
theorem mapRingHom_mem_truncTailIdeal {R R' ι : Type*} [Semiring R] [Semiring R'] {k m : ℕ}
    (φ : R →+* R') {X : TruncatedTensor R ι k} (hX : X ∈ truncTailIdeal R ι k m) :
    mapRingHom φ X ∈ truncTailIdeal R' ι k m := by
  intro j hj
  ext w
  rw [coeff_mapRingHom, coeff_eq_zero_of_mem_truncTailIdeal hX hj w, map_zero, Pi.zero_apply]

/-- Levelwise Tucker congruence preserves `truncTailIdeal`. -/
theorem tuckerCongr_mem_truncTailIdeal {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k m : ℕ}
    (A : Matrix ι κ R) {X : TruncatedTensor R κ k} (hX : X ∈ truncTailIdeal R κ k m) :
    tuckerCongr A X ∈ truncTailIdeal R ι k m := by
  intro j hj
  rw [coeff_tuckerCongr, hX j hj, LevelTensor.tuckerCongr_zero]

end TruncTailIdeal

/-! ### 2. Augmentation ideal and nilpotency -/

section AugIdeal

/-- The augmentation ideal of `TruncatedTensor R ι k`, defined as `truncTailIdeal R ι k 1`. -/
def augIdeal (R ι : Type*) [Semiring R] (k : ℕ) : Ideal (TruncatedTensor R ι k) :=
  truncTailIdeal R ι k 1

/-- Definitional unfolding of `TruncatedTensor.augIdeal R ι k`. -/
lemma augIdeal_def (R ι : Type*) [Semiring R] (k : ℕ) :
    augIdeal R ι k = truncTailIdeal R ι k 1 :=
  rfl

/-- `TruncatedTensor.augIdeal R ι k` is a two-sided ideal. -/
instance instIsTwoSidedAugIdeal (R ι : Type*) [Semiring R] (k : ℕ) :
    (augIdeal R ι k).IsTwoSided :=
  inferInstanceAs (truncTailIdeal R ι k 1).IsTwoSided

/-- Membership in `TruncatedTensor.augIdeal R ι k` is equivalent to `X.levelZero = 0`. -/
@[simp, grind =]
lemma mem_augIdeal_iff {R ι : Type*} [Semiring R] {k : ℕ} {X : TruncatedTensor R ι k} :
    X ∈ augIdeal R ι k ↔ X.levelZero = 0 := by
  rw [augIdeal_def, mem_truncTailIdeal_iff]
  refine ⟨fun h ↦ congrFun (h ⟨0, Nat.zero_lt_succ k⟩ Nat.zero_lt_one) Fin.elim0,
    fun h j hj ↦ ?_⟩
  have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
  subst hj0
  ext w
  rw [Pi.zero_apply, show w = Fin.elim0 from Subsingleton.elim w Fin.elim0]
  exact h

/-- `TruncatedTensor.augIdeal R ι k` equals the kernel of `TruncatedTensor.levelZeroRingHom`. -/
theorem augIdeal_eq_ker_levelZeroRingHom (R ι : Type*) [Semiring R] (k : ℕ) :
    augIdeal R ι k = RingHom.ker (levelZeroRingHom : TruncatedTensor R ι k →+* R) := by
  ext X
  simp

/-- Every level-`1` included vector `TruncatedTensor.inclLinearMap R ι k v` lies in `augIdeal`. -/
theorem inclLinearMap_mem_augIdeal {R ι : Type*} [CommSemiring R] {k : ℕ} (v : ι → R) :
    inclLinearMap R ι k v ∈ augIdeal R ι k := by
  simp

/-- Any `n`-th power of an element of `augIdeal R ι k` lies in `truncTailIdeal R ι k n`. -/
theorem pow_mem_truncTailIdeal_of_mem_augIdeal {R ι : Type*} [Semiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) (n : ℕ) :
    X ^ n ∈ truncTailIdeal R ι k n := by
  simpa [Nat.mul_one] using pow_mem_truncTailIdeal hX n

/-- Every element of `augIdeal R ι k` has `(k + 1)`-st power equal to `0`. -/
theorem pow_succ_eq_zero_of_mem_augIdeal {R ι : Type*} [Semiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    X ^ (k + 1) = 0 := by
  have hmem := pow_mem_truncTailIdeal_of_mem_augIdeal hX (k + 1)
  rwa [truncTailIdeal_eq_bot_of_lt (Nat.lt_succ_self k), Submodule.mem_bot] at hmem

/-- Every element of `TruncatedTensor.augIdeal R ι k` is nilpotent. -/
theorem isNilpotent_of_mem_augIdeal {R ι : Type*} [Semiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent X :=
  ⟨k + 1, pow_succ_eq_zero_of_mem_augIdeal hX⟩

/-- Over a ring `R`, any truncated tensor `S` with `S.levelZero = 1` satisfies
`S - 1 ∈ augIdeal R ι k`. -/
theorem sub_one_mem_augIdeal_of_levelZero_eq_one {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    S - 1 ∈ augIdeal R ι k := by
  simp [hS]

/-- Over a ring `R`, any truncated tensor `S` with `S.levelZero = 1` satisfies
`(S - 1) ^ (k + 1) = 0`. -/
theorem pow_succ_sub_one_eq_zero_of_levelZero_eq_one {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    (S - 1) ^ (k + 1) = 0 :=
  pow_succ_eq_zero_of_mem_augIdeal (sub_one_mem_augIdeal_of_levelZero_eq_one hS)

/-- Over a ring `R`, `S - 1` is nilpotent whenever `S.levelZero = 1`. -/
theorem isNilpotent_sub_one_of_levelZero_eq_one {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    IsNilpotent (S - 1) :=
  ⟨k + 1, pow_succ_sub_one_eq_zero_of_levelZero_eq_one hS⟩

end AugIdeal

/-! ### 3. Finite exponential and logarithm calculus -/

section NilpotentExpLog

private noncomputable abbrev ratAlgebra (R ι : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    Algebra ℚ (TruncatedTensor R ι k) :=
  Algebra.ofModule
    (fun q X Y ↦ by ext j w; simp [coeff_mul, Finset.smul_sum, smul_mul_assoc])
    (fun q X Y ↦ by ext j w; simp [coeff_mul, Finset.smul_sum, Algebra.mul_smul_comm])

/-- Coordinate evaluation commutes with finite sums in `TruncatedTensor R ι k`. -/
@[simp]
lemma coeff_sum {R ι α : Type*} [AddCommMonoid R] {k : ℕ}
    (s : Finset α) (f : α → TruncatedTensor R ι k) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (∑ a ∈ s, f a).coeff j w = ∑ a ∈ s, (f a).coeff j w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite exponential expansion up to degree `k` for elements of `TruncatedTensor.augIdeal`. -/
theorem exp_eq_sum_range {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent.exp X = ∑ j ∈ Finset.range (k + 1), (j.factorial : ℚ)⁻¹ • X ^ j :=
  IsNilpotent.exp_eq_sum (pow_succ_eq_zero_of_mem_augIdeal hX)

/-- Finite logarithm expansion up to degree `k` for tensors with `S.levelZero = 1`. -/
theorem log_eq_sum_range {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    IsNilpotent.log S =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (j + 1) / j) • (S - 1) ^ j :=
  IsNilpotent.log_eq_sum (pow_succ_sub_one_eq_zero_of_levelZero_eq_one hS)

/-- The level-`0` scalar augmentation of `IsNilpotent.exp X` equals `1` for `X ∈ augIdeal`. -/
@[simp]
theorem levelZero_exp {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    (IsNilpotent.exp X).levelZero = 1 := by
  have h0 : levelZeroRingHom (IsNilpotent.exp X) = IsNilpotent.exp (levelZeroRingHom X) :=
    IsNilpotent.map_exp (isNilpotent_of_mem_augIdeal hX) levelZeroRingHom
  simpa [mem_augIdeal_iff.mp hX] using h0

/-- For `X ∈ augIdeal R ι k`, `IsNilpotent.exp X - 1` lies in `augIdeal R ι k`. -/
theorem exp_sub_one_mem_augIdeal {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent.exp X - 1 ∈ augIdeal R ι k :=
  sub_one_mem_augIdeal_of_levelZero_eq_one (levelZero_exp hX)

/-- The level-`0` scalar augmentation of `IsNilpotent.log S` equals `0` whenever
`S.levelZero = 1`. -/
@[simp]
theorem levelZero_log {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    (IsNilpotent.log S).levelZero = 0 := by
  have h0 : levelZeroRingHom (IsNilpotent.log S) = IsNilpotent.log (levelZeroRingHom S) :=
    IsNilpotent.map_log (isNilpotent_sub_one_of_levelZero_eq_one hS) levelZeroRingHom
  simpa [hS] using h0

/-- Whenever `S.levelZero = 1`, `IsNilpotent.log S` lies in `TruncatedTensor.augIdeal R ι k`. -/
theorem log_mem_augIdeal {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    IsNilpotent.log S ∈ augIdeal R ι k := by
  simp [hS]

/-- On `augIdeal R ι k`, `IsNilpotent.log` is a left inverse to `IsNilpotent.exp`. -/
theorem log_exp_of_mem_augIdeal {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent.log (IsNilpotent.exp X) = X :=
  @IsNilpotent.log_exp (TruncatedTensor R ι k) _ (ratAlgebra R ι k) X
    (isNilpotent_of_mem_augIdeal hX)

/-- On level-`0`-normalized tensors (`S.levelZero = 1`), `IsNilpotent.exp` is a left inverse to
`IsNilpotent.log`. -/
theorem exp_log_of_levelZero_eq_one {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    IsNilpotent.exp (IsNilpotent.log S) = S :=
  @IsNilpotent.exp_log (TruncatedTensor R ι k) _ (ratAlgebra R ι k) S
    (isNilpotent_sub_one_of_levelZero_eq_one hS)

/-- Left inverse law `IsNilpotent.exp (-X) * IsNilpotent.exp X = 1` on `augIdeal R ι k`. -/
theorem exp_neg_mul_exp {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent.exp (-X) * IsNilpotent.exp X = 1 :=
  IsNilpotent.exp_neg_mul_exp_self (isNilpotent_of_mem_augIdeal hX)

/-- Right inverse law `IsNilpotent.exp X * IsNilpotent.exp (-X) = 1` on `augIdeal R ι k`. -/
theorem exp_mul_exp_neg {R ι : Type*} [Ring R] [Module ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent.exp X * IsNilpotent.exp (-X) = 1 :=
  IsNilpotent.exp_mul_exp_neg_self (isNilpotent_of_mem_augIdeal hX)

private lemma antipode_pow {R ι : Type*} [CommRing R] {k : ℕ}
    (X : TruncatedTensor R ι k) (n : ℕ) :
    X.antipode ^ n = (X ^ n).antipode := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', ih, antipode_mul]

/-- Over a commutative ring with a `ℚ`-module structure, `IsNilpotent.exp` commutes with
`TruncatedTensor.antipode` on `augIdeal`. -/
theorem exp_antipode {R ι : Type*} [CommRing R] [Module ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    IsNilpotent.exp X.antipode = (IsNilpotent.exp X).antipode := by
  have hX_ant : X.antipode ∈ augIdeal R ι k := by simpa using hX
  rw [exp_eq_sum_range hX_ant, exp_eq_sum_range hX]
  conv_rhs => rw [← antipodeAddEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_rat_smul, antipodeAddEquiv_apply, antipode_pow]

/-- Over a commutative ring with a `ℚ`-module structure, `IsNilpotent.log` commutes with
`TruncatedTensor.antipode` whenever `S.levelZero = 1`. -/
theorem log_antipode {R ι : Type*} [CommRing R] [Module ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    IsNilpotent.log S.antipode = (IsNilpotent.log S).antipode := by
  have hS_ant : S.antipode.levelZero = 1 := by simpa using hS
  rw [log_eq_sum_range hS_ant, log_eq_sum_range hS]
  conv_rhs => rw [← antipodeAddEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_rat_smul, antipodeAddEquiv_apply, ← antipode_pow]
  have hsub : S.antipode - 1 = (S - 1).antipode := by
    rw [← antipodeAddEquiv_apply S, ← antipodeAddEquiv_apply (S - 1), map_sub,
      antipodeAddEquiv_apply (1 : TruncatedTensor R ι k), antipode_one]
  rw [hsub]

/-- For `S : TruncatedTensor R ι k` satisfying Ree's shuffle relations over a commutative
`ℚ`-algebra, `(IsNilpotent.log S).antipode = -IsNilpotent.log S`. -/
theorem antipode_log_of_hasShuffleRelations {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.HasShuffleRelations) :
    (IsNilpotent.log S).antipode = -IsNilpotent.log S := by
  have hInv := hS.isAntipodeInvertible
  have hcomm : Commute S S.antipode := hInv.2.1.trans hInv.2.2.symm
  have hS0 : S.levelZero = 1 := hS.1
  have hS_ant0 : S.antipode.levelZero = 1 := by simpa using hS0
  let _ := ratAlgebra R ι k
  have hmul : IsNilpotent.log (S * S.antipode) =
      IsNilpotent.log S + IsNilpotent.log S.antipode :=
    IsNilpotent.log_mul_of_commute hcomm
      (isNilpotent_sub_one_of_levelZero_eq_one hS0)
      (isNilpotent_sub_one_of_levelZero_eq_one hS_ant0)
  rw [hInv.2.1, IsNilpotent.log_one, log_antipode hS0] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

/-- `TruncatedTensor.mapRingHom φ` commutes with `IsNilpotent.exp` on `augIdeal`. -/
theorem mapRingHom_exp {R R' ι : Type*} [Ring R] [Module ℚ R] [Ring R'] [Module ℚ R'] {k : ℕ}
    (φ : R →+* R') {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    mapRingHom φ (IsNilpotent.exp X) = IsNilpotent.exp (mapRingHom φ X) :=
  IsNilpotent.map_exp (isNilpotent_of_mem_augIdeal hX) (mapRingHom φ)

/-- `TruncatedTensor.mapRingHom φ` commutes with `IsNilpotent.log` whenever `S.levelZero = 1`. -/
theorem mapRingHom_log {R R' ι : Type*} [Ring R] [Module ℚ R] [Ring R'] [Module ℚ R'] {k : ℕ}
    (φ : R →+* R') {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    mapRingHom φ (IsNilpotent.log S) = IsNilpotent.log (mapRingHom φ S) :=
  IsNilpotent.map_log (isNilpotent_sub_one_of_levelZero_eq_one hS) (mapRingHom φ)

/-- Multi-mode Tucker congruence commutes with `IsNilpotent.exp` on `augIdeal`. -/
theorem tuckerCongr_exp {R ι κ : Type*} [CommRing R] [Module ℚ R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) {X : TruncatedTensor R κ k} (hX : X ∈ augIdeal R κ k) :
    tuckerCongr A (IsNilpotent.exp X) = IsNilpotent.exp (tuckerCongr A X) :=
  IsNilpotent.map_exp (isNilpotent_of_mem_augIdeal hX) (tuckerCongrAlgHom A k)

/-- Multi-mode Tucker congruence commutes with `IsNilpotent.log` whenever `S.levelZero = 1`. -/
theorem tuckerCongr_log {R ι κ : Type*} [CommRing R] [Module ℚ R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) {S : TruncatedTensor R κ k} (hS : S.levelZero = 1) :
    tuckerCongr A (IsNilpotent.log S) = IsNilpotent.log (tuckerCongr A S) :=
  IsNilpotent.map_log (isNilpotent_sub_one_of_levelZero_eq_one hS) (tuckerCongrAlgHom A k)

end NilpotentExpLog

/-! ### 4. Exponentials of level-1 vectors and shuffle relations -/

section InclExpShuffle

/-- Coordinate formula for the `m`-th power of `TruncatedTensor.inclLinearMap R ι k v`. -/
theorem coeff_pow_inclLinearMap {R ι : Type*} [CommSemiring R] {k m : ℕ}
    (v : ι → R) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    ((inclLinearMap R ι k v) ^ m).coeff j w =
      if j.val = m then ∏ u : Fin j.val, v (w u) else 0 := by
  have hpow : (inclLinearMap R ι k v) ^ m =
      ofTensorAlgebra R ι k (List.ofFn fun _ : Fin m ↦ TensorAlgebra.ι R v).prod := by
    rw [List.ofFn_const, List.prod_replicate, map_pow, ofTensorAlgebra_ι]
  rw [hpow, coeff_ofTensorAlgebra_ofFn_ι_prod]
  simp only [dite_eq_ite]

/-- Coordinate formula for `IsNilpotent.exp (TruncatedTensor.inclLinearMap R ι k v)` at every
level `j ≤ k`. -/
theorem coeff_exp_inclLinearMap {R ι : Type*} [CommRing R] [Module ℚ R] {k : ℕ}
    (v : ι → R) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (IsNilpotent.exp (inclLinearMap R ι k v)).coeff j w =
      (j.val.factorial : ℚ)⁻¹ • ∏ u : Fin j.val, v (w u) := by
  rw [exp_eq_sum_range (inclLinearMap_mem_augIdeal v), coeff_sum]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      ((m.factorial : ℚ)⁻¹ • (inclLinearMap R ι k v) ^ m).coeff j w =
        if m = j.val then (j.val.factorial : ℚ)⁻¹ • ∏ u : Fin j.val, v (w u) else 0 := by
    intro m _
    rw [coeff_smul, coeff_pow_inclLinearMap]
    by_cases hm : m = j.val
    · subst hm
      simp
    · have hne : j.val ≠ m := fun h ↦ hm h.symm
      simp [hm, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [j.isLt]

/-- Word evaluation of `IsNilpotent.exp (TruncatedTensor.inclLinearMap R ι k v)` on words of length
at most `k`. -/
theorem evalWord_exp_inclLinearMap_of_length_le {R ι : Type*} [CommRing R] [Module ℚ R] {k : ℕ}
    (v : ι → R) {u : List ι} (hu : u.length ≤ k) :
    (IsNilpotent.exp (inclLinearMap R ι k v)).evalWord u =
      (u.length.factorial : ℚ)⁻¹ • (u.map v).prod := by
  rw [evalWord_of_length_le _ hu, coeff_exp_inclLinearMap]
  congr 1
  have hofFn : (u.map v) = List.ofFn fun r : Fin u.length ↦ v u[r.val] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := u)]
    rw [List.map_ofFn]
    rfl
  rw [hofFn, List.prod_ofFn]

private lemma prod_map_mem_shuffleWords {R ι : Type*} [CommSemiring R] (v : ι → R) :
    ∀ {u₁ u₂ z : List ι}, z ∈ List.shuffleWords u₁ u₂ →
      (z.map v).prod = (u₁.map v).prod * (u₂.map v).prod
  | [], _, z, hz => by
    simp only [List.shuffleWords_nil_left, List.mem_singleton] at hz
    simp [hz]
  | a :: u₁, [], z, hz => by
    simp only [List.shuffleWords_nil_right, List.mem_singleton] at hz
    simp [hz]
  | a :: u₁, b :: u₂, z, hz => by
    rw [List.shuffleWords_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · simp [List.map_cons, List.prod_cons, prod_map_mem_shuffleWords v hw, mul_assoc]
    · simp [List.map_cons, List.prod_cons, prod_map_mem_shuffleWords v hw, mul_left_comm, mul_assoc]

private lemma length_shuffleWords {ι : Type*} :
    ∀ (u₁ u₂ : List ι), (List.shuffleWords u₁ u₂).length = (u₁.length + u₂.length).choose u₁.length
  | [], u₂ => by simp
  | a :: u₁, [] => by simp
  | a :: u₁, b :: u₂ => by
    rw [List.shuffleWords_cons_cons, List.length_append, List.length_map, List.length_map,
      length_shuffleWords u₁ (b :: u₂), length_shuffleWords (a :: u₁) u₂]
    simp only [List.length_cons]
    rw [show u₁.length + (u₂.length + 1) = u₁.length + u₂.length + 1 by omega,
      show u₁.length + 1 + u₂.length = u₁.length + u₂.length + 1 by omega,
      show u₁.length + 1 + (u₂.length + 1) = (u₁.length + u₂.length + 1) + 1 by omega,
      ← Nat.choose_succ_succ]

/-- For every level-`1` vector `v : ι → R`,
`IsNilpotent.exp (TruncatedTensor.inclLinearMap R ι k v)` satisfies Ree's shuffle relations. -/
theorem hasShuffleRelations_exp_inclLinearMap {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v : ι → R) :
    (IsNilpotent.exp (inclLinearMap R ι k v)).HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord]
  refine ⟨by rw [evalWord_nil, levelZero_exp (inclLinearMap_mem_augIdeal v)], fun u₁ u₂ hu ↦ ?_⟩
  have hu₁ : u₁.length ≤ k := by omega
  have hu₂ : u₂.length ≤ k := by omega
  rw [evalWord_exp_inclLinearMap_of_length_le v hu₁,
    evalWord_exp_inclLinearMap_of_length_le v hu₂,
    smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, List.shufSum_def]
  have hmap : (List.shuffleWords u₁ u₂).map (IsNilpotent.exp (inclLinearMap R ι k v)).evalWord =
      List.replicate (List.shuffleWords u₁ u₂).length
        (((u₁.length + u₂.length).factorial : ℚ)⁻¹ • ((u₁.map v).prod * (u₂.map v).prod)) := by
    refine List.eq_replicate_iff.mpr ⟨List.length_map _, fun y hy ↦ ?_⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hz_len := List.length_mem_shuffleWords hz
    rw [evalWord_exp_inclLinearMap_of_length_le v (hz_len.trans_le hu), hz_len,
      prod_map_mem_shuffleWords v hz]
  rw [hmap, List.sum_replicate, length_shuffleWords, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have hnat_nat : (u₁.length + u₂.length).choose u₁.length *
      u₁.length.factorial * u₂.length.factorial = (u₁.length + u₂.length).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u₁.length u₂.length)
  have hnat : ((u₁.length + u₂.length).choose u₁.length : ℚ) *
      (u₁.length.factorial : ℚ) * (u₂.length.factorial : ℚ) =
      ((u₁.length + u₂.length).factorial : ℚ) := by
    exact_mod_cast hnat_nat
  have hch : ((u₁.length + u₂.length).choose u₁.length : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _)))
  have hf1 : (u₁.length.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : (u₂.length.factorial : ℚ) ≠ 0 := by positivity
  have hf12 : ((u₁.length + u₂.length).factorial : ℚ) ≠ 0 := by positivity
  rw [← hnat]
  field_simp

/-- Every `IsNilpotent.exp (TruncatedTensor.inclLinearMap R ι k v)` is antipode-invertible. -/
theorem isAntipodeInvertible_exp_inclLinearMap {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v : ι → R) :
    (IsNilpotent.exp (inclLinearMap R ι k v)).IsAntipodeInvertible :=
  (hasShuffleRelations_exp_inclLinearMap v).isAntipodeInvertible

/-- The signed word-reversal antipode of `IsNilpotent.exp (inclLinearMap R ι k v)` is
`IsNilpotent.exp (-inclLinearMap R ι k v)`. -/
theorem antipode_exp_inclLinearMap {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v : ι → R) :
    (IsNilpotent.exp (inclLinearMap R ι k v)).antipode =
      IsNilpotent.exp (-inclLinearMap R ι k v) := by
  have hinv := isAntipodeInvertible_exp_inclLinearMap (k := k) v
  have h1 : (IsNilpotent.exp (inclLinearMap R ι k v)).antipode *
      IsNilpotent.exp (inclLinearMap R ι k v) = 1 := hinv.2.2
  calc
    (IsNilpotent.exp (inclLinearMap R ι k v)).antipode
        = (IsNilpotent.exp (inclLinearMap R ι k v)).antipode *
            (IsNilpotent.exp (inclLinearMap R ι k v) *
              IsNilpotent.exp (-inclLinearMap R ι k v)) := by
          rw [exp_mul_exp_neg (inclLinearMap_mem_augIdeal (k := k) v), mul_one]
    _ = ((IsNilpotent.exp (inclLinearMap R ι k v)).antipode *
            IsNilpotent.exp (inclLinearMap R ι k v)) *
          IsNilpotent.exp (-inclLinearMap R ι k v) := by
          rw [mul_assoc]
    _ = IsNilpotent.exp (-inclLinearMap R ι k v) := by
          rw [h1, one_mul]

end InclExpShuffle

/-! ### 5. BCH and truncation-ideal congruences -/

section BCHCongruences

/-- Congruence of `IsNilpotent.exp` modulo `truncTailIdeal R ι k m`: if `X, Y ∈ augIdeal R ι k`
and `X - Y ∈ truncTailIdeal R ι k m`, then
`IsNilpotent.exp X - IsNilpotent.exp Y ∈ truncTailIdeal R ι k m`. -/
theorem exp_sub_exp_mem_truncTailIdeal {R ι : Type*} [Ring R] [Module ℚ R] {k m : ℕ}
    {X Y : TruncatedTensor R ι k}
    (hX : X ∈ augIdeal R ι k) (hY : Y ∈ augIdeal R ι k)
    (hXY : X - Y ∈ truncTailIdeal R ι k m) :
    IsNilpotent.exp X - IsNilpotent.exp Y ∈ truncTailIdeal R ι k m := by
  rw [exp_eq_sum_range hX, exp_eq_sum_range hY, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [← smul_sub]
  refine smul_mem_truncTailIdeal _ ?_
  suffices hpow : ∀ n : ℕ, X ^ n - Y ^ n ∈ truncTailIdeal R ι k m from hpow j
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_sub_mul_mem _ ih hXY

private lemma quotient_exp_add_helper {A : Type*} [Ring A] [Algebra ℚ A] (I : Ideal A)
    [I.IsTwoSided] {X Y : A} (hX : IsNilpotent X) (hY : IsNilpotent Y)
    (hXY : IsNilpotent (X + Y)) (hcomm : X * Y - Y * X ∈ I) :
    IsNilpotent.exp X * IsNilpotent.exp Y - IsNilpotent.exp (X + Y) ∈ I := by
  let q := Ideal.Quotient.mk I
  have hq_comm : Commute (q X) (q Y) := by
    rw [Commute, SemiconjBy, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hcomm
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
    IsNilpotent.map_exp hX q, IsNilpotent.map_exp hY q, IsNilpotent.map_exp hXY q,
    map_add, ← IsNilpotent.exp_add_of_commute hq_comm (hX.map q) (hY.map q), sub_self]

/-- First-order BCH multiplicativity modulo `truncTailIdeal R ι k (r + s)`: if
`X ∈ truncTailIdeal R ι k r` (`1 ≤ r`) and `Y ∈ truncTailIdeal R ι k s` (`1 ≤ s`), then
`IsNilpotent.exp X * IsNilpotent.exp Y - IsNilpotent.exp (X + Y) ∈ truncTailIdeal R ι k (r + s)`. -/
theorem exp_mul_exp_sub_exp_add_mem_truncTailIdeal {R ι : Type*} [CommRing R] [Algebra ℚ R]
    {k r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {X Y : TruncatedTensor R ι k}
    (hX : X ∈ truncTailIdeal R ι k r) (hY : Y ∈ truncTailIdeal R ι k s) :
    IsNilpotent.exp X * IsNilpotent.exp Y - IsNilpotent.exp (X + Y) ∈
      truncTailIdeal R ι k (r + s) := by
  have hX_aug : X ∈ augIdeal R ι k := truncTailIdeal_mono hr hX
  have hY_aug : Y ∈ augIdeal R ι k := truncTailIdeal_mono hs hY
  have hXY_aug : X + Y ∈ augIdeal R ι k := (augIdeal R ι k).add_mem hX_aug hY_aug
  exact @quotient_exp_add_helper (TruncatedTensor R ι k) _ (ratAlgebra R ι k)
    (truncTailIdeal R ι k (r + s)) _ X Y
    (isNilpotent_of_mem_augIdeal hX_aug) (isNilpotent_of_mem_augIdeal hY_aug)
    (isNilpotent_of_mem_augIdeal hXY_aug) (commutator_mem_truncTailIdeal hX hY)

/-- Quadratic tail bound `IsNilpotent.exp Z - (1 + Z) ∈ truncTailIdeal R ι k (2 * m)` for
`Z ∈ truncTailIdeal R ι k m` with `1 ≤ m`. -/
theorem exp_sub_one_add_mem_truncTailIdeal {R ι : Type*} [Ring R] [Module ℚ R] {k m : ℕ}
    (hm : 1 ≤ m) {Z : TruncatedTensor R ι k} (hZ : Z ∈ truncTailIdeal R ι k m) :
    IsNilpotent.exp Z - (1 + Z) ∈ truncTailIdeal R ι k (2 * m) := by
  have hZ_aug : Z ∈ augIdeal R ι k := truncTailIdeal_mono hm hZ
  by_cases hk : k = 0
  · subst hk
    have hZ0 : Z = 0 := by
      have hbot := truncTailIdeal_eq_bot_of_lt (R := R) (ι := ι) (k := 0) (m := 1) Nat.zero_lt_one
      rwa [augIdeal_def, hbot, Submodule.mem_bot] at hZ_aug
    simp [hZ0]
  · have hk2 : 2 ≤ k + 1 := by omega
    rw [exp_eq_sum_range hZ_aug, ← Finset.sum_range_add_sum_Ico _ hk2,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun j hj ↦ smul_mem_truncTailIdeal _ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    exact truncTailIdeal_mono (Nat.mul_le_mul_right m hj2) (pow_mem_truncTailIdeal hZ j)

/-- Group-commutator BCH congruence modulo `truncTailIdeal R ι k (r + s + 1)`: if
`X ∈ truncTailIdeal R ι k r` (`1 ≤ r`) and `Y ∈ truncTailIdeal R ι k s` (`1 ≤ s`), then
`IsNilpotent.exp X * IsNilpotent.exp Y * IsNilpotent.exp (-X) * IsNilpotent.exp (-Y) -
  (1 + (X * Y - Y * X)) ∈ truncTailIdeal R ι k (r + s + 1)`. -/
theorem exp_commutator_mem_truncTailIdeal {R ι : Type*} [Ring R] [Module ℚ R] {k r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) {X Y : TruncatedTensor R ι k}
    (hX : X ∈ truncTailIdeal R ι k r) (hY : Y ∈ truncTailIdeal R ι k s) :
    IsNilpotent.exp X * IsNilpotent.exp Y * IsNilpotent.exp (-X) * IsNilpotent.exp (-Y) -
      (1 + (X * Y - Y * X)) ∈ truncTailIdeal R ι k (r + s + 1) := by
  have hX_aug : X ∈ augIdeal R ι k := truncTailIdeal_mono hr hX
  have hY_aug : Y ∈ augIdeal R ι k := truncTailIdeal_mono hs hY
  set EX := IsNilpotent.exp X
  set EY := IsNilpotent.exp Y
  set ENX := IsNilpotent.exp (-X)
  set ENY := IsNilpotent.exp (-Y)
  have hEX1 : EX - 1 ∈ truncTailIdeal R ι k r := by
    have hRX := truncTailIdeal_mono (by omega : r ≤ 2 * r)
      (exp_sub_one_add_mem_truncTailIdeal hr hX)
    simpa [EX, sub_add_eq_sub_sub, add_sub_cancel] using (truncTailIdeal R ι k r).add_mem hRX hX
  have hEY1 : EY - 1 ∈ truncTailIdeal R ι k s := by
    have hRY := truncTailIdeal_mono (by omega : s ≤ 2 * s)
      (exp_sub_one_add_mem_truncTailIdeal hs hY)
    simpa [EY, sub_add_eq_sub_sub, add_sub_cancel] using (truncTailIdeal R ι k s).add_mem hRY hY
  have hcomm_diff : (EX * EY - EY * EX) - (X * Y - Y * X) ∈ truncTailIdeal R ι k (r + s + 1) := by
    have hRX := truncTailIdeal_mono (by omega : r + s + 1 - s ≤ 2 * r)
      (exp_sub_one_add_mem_truncTailIdeal hr hX)
    have hRY := truncTailIdeal_mono (by omega : r + s + 1 - r ≤ 2 * s)
      (exp_sub_one_add_mem_truncTailIdeal hs hY)
    have ht1 : X * (EY - (1 + Y)) - (EY - (1 + Y)) * X ∈ truncTailIdeal R ι k (r + s + 1) :=
      truncTailIdeal_mono (by omega : r + s + 1 ≤ r + (r + s + 1 - r))
        (commutator_mem_truncTailIdeal hX hRY)
    have ht2 : (EX - (1 + X)) * (EY - 1) - (EY - 1) * (EX - (1 + X)) ∈
        truncTailIdeal R ι k (r + s + 1) :=
      truncTailIdeal_mono (by omega : r + s + 1 ≤ (r + s + 1 - s) + s)
        (commutator_mem_truncTailIdeal hRX hEY1)
    have halg : (EX * EY - EY * EX) - (X * Y - Y * X) =
        (X * (EY - (1 + Y)) - (EY - (1 + Y)) * X) +
          ((EX - (1 + X)) * (EY - 1) - (EY - 1) * (EX - (1 + X))) := by
      simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
      abel
    rw [halg]
    exact (truncTailIdeal R ι k (r + s + 1)).add_mem ht1 ht2
  have hcomm_exp : EX * EY - EY * EX ∈ truncTailIdeal R ι k (r + s) := by
    have halg : EX * EY - EY * EX = (EX - 1) * (EY - 1) - (EY - 1) * (EX - 1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [halg]
    exact commutator_mem_truncTailIdeal hEX1 hEY1
  have hEN_aug : ENX * ENY - 1 ∈ augIdeal R ι k := by
    refine sub_one_mem_augIdeal_of_levelZero_eq_one ?_
    rw [levelZero_mul, levelZero_exp ((augIdeal R ι k).neg_mem hX_aug),
      levelZero_exp ((augIdeal R ι k).neg_mem hY_aug), one_mul]
  have htail : (EX * EY - EY * EX) * (ENX * ENY - 1) ∈ truncTailIdeal R ι k (r + s + 1) :=
    mul_mem_truncTailIdeal hcomm_exp hEN_aug
  have htotal : EX * EY * ENX * ENY - (1 + (X * Y - Y * X)) =
      ((EX * EY - EY * EX) - (X * Y - Y * X)) + (EX * EY - EY * EX) * (ENX * ENY - 1) := by
    have hXinv : EX * ENX = 1 := exp_mul_exp_neg hX_aug
    have hYinv : EY * ENY = 1 := exp_mul_exp_neg hY_aug
    have h1 : EX * EY * ENX * ENY - (1 + (X * Y - Y * X)) =
        (EX * EY - EY * EX) * (ENX * ENY) - (X * Y - Y * X) := by
      rw [sub_mul]
      calc
        EX * EY * ENX * ENY - (1 + (X * Y - Y * X))
            = EX * EY * (ENX * ENY) - EY * (EX * ENX) * ENY - (X * Y - Y * X) := by
              rw [hXinv, mul_one, hYinv]
              simp only [mul_assoc]
              abel
        _ = EX * EY * (ENX * ENY) - EY * EX * (ENX * ENY) - (X * Y - Y * X) := by
              simp only [mul_assoc]
    rw [h1, mul_sub, mul_one]
    abel
  rw [htotal]
  exact (truncTailIdeal R ι k (r + s + 1)).add_mem hcomm_diff htail

end BCHCongruences

/-! ### 6. Concrete rational witnesses in `TruncatedTensor ℚ (Fin 2) 2` -/

section RationalWitnesses

/-- Rational pushforward of `TruncatedTensor.reeWitness` in `TruncatedTensor ℚ (Fin 2) 2`. -/
def reeWitnessRat : TruncatedTensor ℚ (Fin 2) 2 :=
  mapRingHom (Int.castRingHom ℚ) reeWitness

/-- Definitional unfolding of `TruncatedTensor.reeWitnessRat`. -/
lemma reeWitnessRat_def :
    reeWitnessRat = mapRingHom (Int.castRingHom ℚ) reeWitness := rfl

/-- Level-`0` coordinate of `TruncatedTensor.reeWitnessRat` equals `1`. -/
@[simp, grind =]
lemma coeff_reeWitnessRat_zero (w : Fin 0 → Fin 2) :
    reeWitnessRat.coeff 0 w = 1 := by
  simp [reeWitnessRat_def]

/-- Level-`1` coordinate of `TruncatedTensor.reeWitnessRat` equals `2`. -/
@[simp, grind =]
lemma coeff_reeWitnessRat_one (w : Fin 1 → Fin 2) :
    reeWitnessRat.coeff 1 w = 2 := by
  simp [reeWitnessRat_def]

/-- Level-`2` coordinate of `TruncatedTensor.reeWitnessRat` equals `[[2, 3], [1, 2]]`. -/
@[simp, grind =]
lemma coeff_reeWitnessRat_two (w : Fin 2 → Fin 2) :
    reeWitnessRat.coeff 2 w =
      if w 0 = 0 then (if w 1 = 0 then 2 else 3)
      else (if w 1 = 0 then 1 else 2) := by
  simp [reeWitnessRat_def]

/-- Level-`0` scalar augmentation of `TruncatedTensor.reeWitnessRat` equals `1`. -/
@[simp, grind =]
lemma levelZero_reeWitnessRat : reeWitnessRat.levelZero = 1 := by
  rw [reeWitnessRat_def, levelZero_mapRingHom, levelZero_reeWitness, map_one]

/-- `TruncatedTensor.reeWitnessRat` satisfies Ree's shuffle relations. -/
theorem hasShuffleRelations_reeWitnessRat : reeWitnessRat.HasShuffleRelations :=
  hasShuffleRelations_reeWitness.mapRingHom (Int.castRingHom ℚ)

/-- `IsNilpotent.log reeWitnessRat` lies in `augIdeal ℚ (Fin 2) 2`. -/
theorem log_reeWitnessRat_mem_augIdeal :
    IsNilpotent.log reeWitnessRat ∈ augIdeal ℚ (Fin 2) 2 :=
  log_mem_augIdeal levelZero_reeWitnessRat

/-- Exponentiating `IsNilpotent.log reeWitnessRat` recovers `reeWitnessRat`. -/
theorem exp_log_reeWitnessRat :
    IsNilpotent.exp (IsNilpotent.log reeWitnessRat) = reeWitnessRat :=
  exp_log_of_levelZero_eq_one levelZero_reeWitnessRat

private lemma coeff_sq_sub_one_reeWitnessRat (w : Fin 2 → Fin 2) :
    ((reeWitnessRat - 1) ^ 2).coeff 2 w = 4 := by
  have hsq : (reeWitnessRat - 1) ^ 2 =
      reeWitnessRat * reeWitnessRat - (2 : ℚ) • reeWitnessRat + 1 := by
    rw [sq, sub_mul, mul_sub, mul_one, one_mul, two_smul]
    abel
  have hmul : (reeWitnessRat * reeWitnessRat).coeff 2 w =
      reeWitnessRat.coeff 2 w + 4 + reeWitnessRat.coeff 2 w := by
    have h0 := coeff_mul_level_two le_rfl levelZero_reeWitnessRat levelZero_reeWitnessRat w
    change (reeWitnessRat * reeWitnessRat).coeff 2 w =
        reeWitnessRat.coeff 2 w +
          reeWitnessRat.coeff 1 (Fin.take 1 (by omega) w) *
            reeWitnessRat.coeff 1 (Fin.subword 1 1 (by omega) w) +
          reeWitnessRat.coeff 2 w at h0
    rw [coeff_reeWitnessRat_one, coeff_reeWitnessRat_one, show (2 : ℚ) * 2 = 4 by norm_num] at h0
    exact h0
  rw [hsq, coeff_add, coeff_sub, hmul, coeff_smul, coeff_one]
  simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
  ring

/-- Antisymmetric level-`2` Lévy-area entry of `IsNilpotent.log reeWitnessRat` equals `2`. -/
theorem log_reeWitnessRat_levyArea_eq_two :
    (IsNilpotent.log reeWitnessRat).coeff 2 ![0, 1] -
      (IsNilpotent.log reeWitnessRat).coeff 2 ![1, 0] = 2 := by
  rw [log_eq_sum_range levelZero_reeWitnessRat, coeff_sum, coeff_sum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, pow_zero, Nat.cast_zero, div_zero, zero_smul, coeff_zero,
    pow_one, Nat.cast_one, div_one, coeff_smul, smul_eq_mul, Nat.cast_ofNat,
    coeff_sq_sub_one_reeWitnessRat, coeff_sub, coeff_one, Fin.isValue, coeff_reeWitnessRat_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Antisymmetric level-`2` Lévy-area entry of `IsNilpotent.log reeWitnessRat` is nonzero. -/
theorem log_reeWitnessRat_levyArea_ne_zero :
    (IsNilpotent.log reeWitnessRat).coeff 2 ![0, 1] -
      (IsNilpotent.log reeWitnessRat).coeff 2 ![1, 0] ≠ 0 := by
  rw [log_reeWitnessRat_levyArea_eq_two]
  norm_num

/-- For any vector `v : Fin 2 → ℚ`, the level-`2` antisymmetric Lévy-area entry of
`IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v)` vanishes. -/
theorem exp_inclLinearMap_levyArea_eq_zero (v : Fin 2 → ℚ) :
    (IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v)).coeff 2 ![0, 1] -
      (IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v)).coeff 2 ![1, 0] = 0 := by
  rw [coeff_exp_inclLinearMap, coeff_exp_inclLinearMap]
  simp only [Fin.val_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_comm (v 0) (v 1), sub_self]

/-- For `v := ![1, 2]`, `IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v)` has nonzero level-`2`
entry `1` at `![0, 1]`. -/
theorem exp_inclLinearMap_witness_coeff_two_eq_one :
    (IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 ![1, 2])).coeff 2 ![0, 1] = 1 := by
  rw [coeff_exp_inclLinearMap]
  simp only [Fin.val_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `TruncatedTensor.reeWitnessRat` is not equal to `IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v)`
for any `v : Fin 2 → ℚ`. -/
theorem reeWitnessRat_ne_exp_inclLinearMap (v : Fin 2 → ℚ) :
    reeWitnessRat ≠ IsNilpotent.exp (inclLinearMap ℚ (Fin 2) 2 v) := by
  intro h
  have h1 : reeWitnessRat.coeff 2 ![0, 1] - reeWitnessRat.coeff 2 ![1, 0] = 0 := by
    rw [h]
    exact exp_inclLinearMap_levyArea_eq_zero v
  have h2 : reeWitnessRat.coeff 2 ![0, 1] - reeWitnessRat.coeff 2 ![1, 0] = 2 := by
    simp only [reeWitnessRat_def, coeff_mapRingHom, coeff_reeWitness_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  linarith

end RationalWitnesses

end TruncatedTensor
