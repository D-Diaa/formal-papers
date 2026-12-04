module

public import PaperLib.Computability.Primrec.Grzegorczyk

/-!
# Kalmár Elementary Functions, Closure Properties, and Iterated Base-`2` Tower Separation

This module develops Csillag and Kalmár's class of elementary recursive functions as level `3` of
the multivariate Grzegorczyk hierarchy (`Nat.KalmarElementary`, `Nat.KalmarElementary₁`,
`Nat.KalmarElementary₂`), together with the two-variable and unary iterated base-`2` exponential
towers (`Nat.iterExpTwo`, `Nat.expTowerTwo`). We establish closure of Kalmár elementary functions
under addition, truncated subtraction, multiplication, base-`2` and general exponentiation, bounded
finite-range sums and products, natural-number floor division and remainder, integer square root,
quadratic pairing and projections, factorials, and binomial coefficients, prove the fixed-height
base-`2` tower growth bound `f v < iterExpTwo d v.supNorm`, and separate `Nat.expTowerTwo` inside
`ℰ_4^{(1)} \ ℰ_3^{(1)}`.

## Main declarations

- `Nat.KalmarElementary`, `Nat.kalmarElementary_def`, `Nat.kalmarElementary_iff`,
  `Nat.KalmarElementary₁`, `Nat.kalmarElementary₁_def`, `Nat.kalmarElementary₁_iff`,
  `Nat.KalmarElementary₂`, `Nat.kalmarElementary₂_def`, `Nat.kalmarElementary₂_iff`.
- `Nat.iterExpTwo`, `Nat.iterExpTwo_def`, `Nat.iterExpTwo_zero`, `Nat.iterExpTwo_succ`,
  `Nat.iterExpTwo_add`, `Nat.strictMono_iterExpTwo`, `Nat.monotone_iterExpTwo`,
  `Nat.lt_iterExpTwo_succ_self`, `Nat.expTowerTwo`, `Nat.expTowerTwo_def`, `Nat.expTowerTwo_zero`,
  `Nat.expTowerTwo_succ`, `Nat.expTowerTwo_eq_iterExpTwo`.
- `Nat.KalmarElementary.primrec`, `Nat.KalmarElementary₁.primrec`,
  `Nat.KalmarElementary₂.primrec`, `Nat.kalmarElementary₂_add`, `Nat.kalmarElementary₂_sub`,
  `Nat.kalmarElementary₂_mul`, `Nat.kalmarElementary₁_two_pow`, `Nat.kalmarElementary₂_pow`,
  `Nat.KalmarElementary.finset_sum_range`, `Nat.KalmarElementary.finset_prod_range`,
  `Nat.kalmarElementary₂_div`, `Nat.kalmarElementary₂_mod`, `Nat.kalmarElementary₁_sqrt`,
  `Nat.kalmarElementary₂_pair`, `Nat.kalmarElementary₁_unpair_fst`,
  `Nat.kalmarElementary₁_unpair_snd`, `Nat.kalmarElementary₁_factorial`,
  `Nat.kalmarElementary₂_choose`.
- `Nat.KalmarElementary.exists_lt_iterExpTwo`, `Nat.KalmarElementary₁.exists_lt_iterExpTwo`,
  `Nat.grzegorczykRec₁_four_expTowerTwo`, `Nat.primrec_expTowerTwo`,
  `Nat.not_kalmarElementary₁_expTowerTwo`, `Nat.exists_kalmarElementary`,
  `Nat.exists_primrec_and_not_kalmarElementary`, `Nat.exists_kalmarElementary₁`,
  `Nat.exists_primrec_and_not_kalmarElementary₁`, `Nat.exists_kalmarElementary₂`,
  `Nat.exists_primrec₂_and_not_kalmarElementary₂`.
-/

public section

namespace Nat

/-- Multivariate Kalmár elementary functions (`ℰ_3^{(m)}`). -/
def KalmarElementary {m : ℕ} (f : List.Vector ℕ m → ℕ) : Prop := GrzegorczykRec 3 f

/-- Definitional unfolding of `Nat.KalmarElementary`. -/
theorem kalmarElementary_def {m : ℕ} (f : List.Vector ℕ m → ℕ) :
    KalmarElementary f = GrzegorczykRec 3 f := (rfl)

/-- Unfolding characterization of `Nat.KalmarElementary` as `Nat.GrzegorczykRec 3`. -/
@[simp, grind =]
theorem kalmarElementary_iff {m : ℕ} {f : List.Vector ℕ m → ℕ} :
    KalmarElementary f ↔ GrzegorczykRec 3 f := Iff.rfl

/-- Unary Kalmár elementary functions (`ℰ_3^{(1)}`). -/
def KalmarElementary₁ (f : ℕ → ℕ) : Prop := GrzegorczykRec₁ 3 f

/-- Definitional unfolding of `Nat.KalmarElementary₁`. -/
theorem kalmarElementary₁_def (f : ℕ → ℕ) : KalmarElementary₁ f = GrzegorczykRec₁ 3 f := (rfl)

/-- Unfolding characterization of `Nat.KalmarElementary₁` as `Nat.GrzegorczykRec₁ 3`. -/
@[simp, grind =]
theorem kalmarElementary₁_iff {f : ℕ → ℕ} :
    KalmarElementary₁ f ↔ GrzegorczykRec₁ 3 f := Iff.rfl

/-- Binary Kalmár elementary functions (`ℰ_3^{(2)}`). -/
def KalmarElementary₂ (f : ℕ → ℕ → ℕ) : Prop := GrzegorczykRec₂ 3 f

/-- Definitional unfolding of `Nat.KalmarElementary₂`. -/
theorem kalmarElementary₂_def (f : ℕ → ℕ → ℕ) :
    KalmarElementary₂ f = GrzegorczykRec₂ 3 f := (rfl)

/-- Unfolding characterization of `Nat.KalmarElementary₂` as `Nat.GrzegorczykRec₂ 3`. -/
@[simp, grind =]
theorem kalmarElementary₂_iff {f : ℕ → ℕ → ℕ} :
    KalmarElementary₂ f ↔ GrzegorczykRec₂ 3 f := Iff.rfl

/-- Two-variable iterated base-`2` exponential tower `tower_2^{(d)}(z)`. -/
def iterExpTwo : ℕ → ℕ → ℕ
  | 0, z => z
  | d + 1, z => 2 ^ iterExpTwo d z

/-- Definitional unfolding of `Nat.iterExpTwo`. -/
theorem iterExpTwo_def (d z : ℕ) :
    iterExpTwo d z = match d with | 0 => z | d + 1 => 2 ^ iterExpTwo d z := by cases d <;> rfl

/-- Height-`0` base-`2` tower evaluates to the input `z`. -/
@[simp, grind =]
theorem iterExpTwo_zero (z : ℕ) : iterExpTwo 0 z = z := (rfl)

/-- Height-`(d + 1)` base-`2` tower evaluates to `2 ^ iterExpTwo d z`. -/
@[simp, grind =]
theorem iterExpTwo_succ (d z : ℕ) :
    iterExpTwo (d + 1) z = 2 ^ iterExpTwo d z := (rfl)

/-- Addition law `iterExpTwo (a + b) z = iterExpTwo a (iterExpTwo b z)` for base-`2` towers. -/
theorem iterExpTwo_add (a b z : ℕ) : iterExpTwo (a + b) z = iterExpTwo a (iterExpTwo b z) := by
  induction a with | zero => simp | succ a ih => simp [Nat.succ_add, ih]

/-- Every fixed-height base-`2` tower `iterExpTwo d` is strictly increasing. -/
theorem strictMono_iterExpTwo (d : ℕ) : StrictMono (iterExpTwo d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih => exact fun _ _ hxy ↦ Nat.pow_lt_pow_right (by omega) (ih hxy)

/-- Every fixed-height base-`2` tower `iterExpTwo d` is monotone. -/
theorem monotone_iterExpTwo (d : ℕ) : Monotone (iterExpTwo d) := (strictMono_iterExpTwo d).monotone

/-- Increasing the height of `iterExpTwo` strictly increases its value at every input. -/
theorem lt_iterExpTwo_succ_self (d z : ℕ) : iterExpTwo d z < iterExpTwo (d + 1) z :=
  (iterExpTwo d z).lt_two_pow_self

/-- Unary iterated base-`2` exponential tower `tower_2(m)`. -/
def expTowerTwo : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 ^ expTowerTwo m

/-- Definitional unfolding of `Nat.expTowerTwo`. -/
theorem expTowerTwo_def (m : ℕ) :
    expTowerTwo m = match m with | 0 => 1 | m + 1 => 2 ^ expTowerTwo m := by cases m <;> rfl

/-- Base value `expTowerTwo 0 = 1`. -/
@[simp, grind =]
theorem expTowerTwo_zero : expTowerTwo 0 = 1 := (rfl)

/-- Successor recurrence `expTowerTwo (m + 1) = 2 ^ expTowerTwo m`. -/
@[simp, grind =]
theorem expTowerTwo_succ (m : ℕ) : expTowerTwo (m + 1) = 2 ^ expTowerTwo m := (rfl)

/-- `expTowerTwo m` coincides with `iterExpTwo (m + 1) 0`. -/
theorem expTowerTwo_eq_iterExpTwo (m : ℕ) : expTowerTwo m = iterExpTwo (m + 1) 0 := by
  induction m with | zero => rfl | succ m ih => simp [ih]

/-! ### Kalmár Elementary Closure Properties and Iterated Base-`2` Tower Separation -/

/-- Every multivariate Kalmár elementary function is primitive recursive. -/
theorem KalmarElementary.primrec {m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : KalmarElementary f) :
    _root_.Primrec f := GrzegorczykRec.primrec hf

/-- Every unary Kalmár elementary function is primitive recursive. -/
theorem KalmarElementary₁.primrec {f : ℕ → ℕ} (hf : KalmarElementary₁ f) :
    _root_.Primrec f := GrzegorczykRec₁.primrec hf

/-- Every binary Kalmár elementary function is binary primitive recursive. -/
theorem KalmarElementary₂.primrec {f : ℕ → ℕ → ℕ} (hf : KalmarElementary₂ f) :
    Primrec₂ f := GrzegorczykRec₂.primrec hf

/-- Addition is binary Kalmár elementary. -/
theorem kalmarElementary₂_add : KalmarElementary₂ (· + ·) := GrzegorczykRec.add (by omega)

/-- Truncated subtraction is binary Kalmár elementary. -/
theorem kalmarElementary₂_sub : KalmarElementary₂ (· - ·) := GrzegorczykRec.sub

/-- Multiplication is binary Kalmár elementary. -/
theorem kalmarElementary₂_mul : KalmarElementary₂ (· * ·) := GrzegorczykRec.mul (by omega)

/-- Base-`2` exponentiation `x ↦ 2 ^ x` is unary Kalmár elementary. -/
theorem kalmarElementary₁_two_pow : KalmarElementary₁ fun x ↦ 2 ^ x := grzegorczykRec₁_two_pow

/-- General natural-number exponentiation `(x, y) ↦ x ^ y` is binary Kalmár elementary. -/
theorem kalmarElementary₂_pow : KalmarElementary₂ (· ^ ·) := by
  rw [kalmarElementary₂_iff]
  have hrev : GrzegorczykRec₂ 3 fun y x ↦ x ^ y :=
    GrzegorczykRec₂.of_boundedPrec_step (base := fun _ ↦ 1) (B := fun y x ↦ 2 ^ (x * y))
      (GrzegorczykRec.const 1) kalmarElementary₂_mul
      (grzegorczykRec₁_two_pow.comp₁
        (kalmarElementary₂_mul.comp₂ (GrzegorczykRec.tail GrzegorczykRec.head)
          GrzegorczykRec.head))
      (fun _ ↦ by simp) (fun y x ↦ Nat.pow_succ x y)
      fun y x ↦ (Nat.pow_le_pow_left x.lt_two_pow_self.le y).trans_eq (Nat.pow_mul 2 x y).symm
  exact hrev.comp₂ (GrzegorczykRec.tail GrzegorczykRec.head) GrzegorczykRec.head

private lemma exists_kalmar_step_bound {m : ℕ} {g : List.Vector ℕ (m + 1) → ℕ}
    (hg : GrzegorczykRec 3 g) :
    ∃ M : List.Vector ℕ (m + 1) → ℕ, GrzegorczykRec 3 M ∧
      (@GrzegorczykRec 3 (m + 2) fun u ↦ g (u.head ::ᵥ u.tail.tail)) ∧
      ∀ (v : List.Vector ℕ (m + 1)), ∀ y < v.head, g (y ::ᵥ v.tail) ≤ M v := by
  obtain ⟨c, hc⟩ := GrzegorczykRec.exists_lt_iterate_grzegorczykTower (r := 0) hg
  have hiter : ∀ k, GrzegorczykRec₁ 3 ((grzegorczykTower 1)^[k]) := fun k ↦ by
    induction k with
    | zero => exact GrzegorczykRec.head
    | succ k ih =>
      exact (grzegorczykRec₁_three_tower_one.comp₁ ih).of_eq fun v ↦
        (Function.iterate_succ_apply' _ k v.head).symm
  refine ⟨fun v ↦ (grzegorczykTower 1)^[c] v.supNorm, (hiter c).comp₁ GrzegorczykRec.supNorm,
    hg.comp' (GrzegorczykRec.head.cons fun i ↦
      GrzegorczykRec.tail (GrzegorczykRec.tail (GrzegorczykRec.get i))), fun v y hy ↦ ?_⟩
  refine (hc _).le.trans (monotone_iterate_grzegorczykTower 1 c ?_)
  conv_rhs => rw [← List.Vector.cons_head_tail v]
  simp only [List.Vector.supNorm_cons]; exact max_le_max_right _ hy.le

/-- Bounded summation `∑ y ∈ Finset.range v.head, g (y ::ᵥ v.tail)` preserves
`KalmarElementary`. -/
theorem KalmarElementary.finset_sum_range {m : ℕ} {g : List.Vector ℕ (m + 1) → ℕ}
    (hg : KalmarElementary g) :
    @KalmarElementary (m + 1) fun v ↦ ∑ y ∈ Finset.range v.head, g (y ::ᵥ v.tail) := by
  rw [kalmarElementary_iff] at hg ⊢
  obtain ⟨M, hM, hg_step, hle⟩ := exists_kalmar_step_bound hg
  refine GrzegorczykRec.of_boundedPrec (GrzegorczykRec.const 0)
    (kalmarElementary₂_add.comp₂ (GrzegorczykRec.tail GrzegorczykRec.head) hg_step)
    (kalmarElementary₂_mul.comp₂ GrzegorczykRec.head hM)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp [Finset.sum_range_succ]) fun v ↦ ?_
  have hsum : ∀ n ≤ v.head, ∑ y ∈ Finset.range n, g (y ::ᵥ v.tail) ≤ n * M v := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (hle v n (by omega))
  exact hsum v.head le_rfl

/-- Bounded products `∏ y ∈ Finset.range v.head, g (y ::ᵥ v.tail)` preserve
`KalmarElementary`. -/
theorem KalmarElementary.finset_prod_range {m : ℕ} {g : List.Vector ℕ (m + 1) → ℕ}
    (hg : KalmarElementary g) :
    @KalmarElementary (m + 1) fun v ↦ ∏ y ∈ Finset.range v.head, g (y ::ᵥ v.tail) := by
  rw [kalmarElementary_iff] at hg ⊢
  obtain ⟨M, hM, hg_step, hle⟩ := exists_kalmar_step_bound hg
  refine GrzegorczykRec.of_boundedPrec (GrzegorczykRec.const 1)
    (kalmarElementary₂_mul.comp₂ (GrzegorczykRec.tail GrzegorczykRec.head) hg_step)
    (kalmarElementary₂_pow.comp₂ hM GrzegorczykRec.head)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp [Finset.prod_range_succ]) fun v ↦ ?_
  have hprod : ∀ n ≤ v.head, ∏ y ∈ Finset.range n, g (y ::ᵥ v.tail) ≤ M v ^ n := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (hle v n (by omega))
  exact hprod v.head le_rfl

/-- Natural-number floor division `(· / ·)` is binary Kalmár elementary. -/
theorem kalmarElementary₂_div : KalmarElementary₂ (· / ·) := by
  rw [kalmarElementary₂_iff]
  have hF : @GrzegorczykRec 3 3 fun u ↦ (u.tail.head + 1) - (u.head + 1) * u.tail.tail.head :=
    kalmarElementary₂_sub.comp₂
      (GrzegorczykRec.succ.comp₁ _ (GrzegorczykRec.tail GrzegorczykRec.head))
      (kalmarElementary₂_mul.comp₂ (GrzegorczykRec.succ.comp₁ _ GrzegorczykRec.head)
        (GrzegorczykRec.tail (GrzegorczykRec.tail GrzegorczykRec.head)))
  refine (GrzegorczykRec.condZero (GrzegorczykRec.tail GrzegorczykRec.head)
    (GrzegorczykRec.const 0) ((GrzegorczykRec.boundedMinZero hF).comp'
      ((GrzegorczykRec.succ.comp₁ _ GrzegorczykRec.head).cons GrzegorczykRec.idv))).of_eq fun v ↦ ?_
  dsimp only; split_ifs with hy
  · simp [hy]
  · simp only [List.Vector.head_cons, List.Vector.tail_cons, id_eq]
    rw [boundedMinZero_eq_iff_of_lt (Nat.lt_succ_of_le (Nat.div_le_self v.head v.tail.head))]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · have := Nat.div_add_mod v.head v.tail.head
      have := Nat.mod_lt v.head (Nat.pos_of_ne_zero hy)
      have : (v.head / v.tail.head + 1) * v.tail.head =
          v.tail.head * (v.head / v.tail.head) + v.tail.head := by ring
      omega
    · have : (z + 1) * v.tail.head ≤ (v.head / v.tail.head) * v.tail.head :=
        Nat.mul_le_mul_right v.tail.head hz
      have := Nat.div_mul_le_self v.head v.tail.head; omega

/-- Natural-number remainder `(· % ·)` is binary Kalmár elementary. -/
theorem kalmarElementary₂_mod : KalmarElementary₂ (· % ·) :=
  kalmarElementary₂_iff.2 <| (kalmarElementary₂_sub.comp₂ GrzegorczykRec.head
    (kalmarElementary₂_mul.comp₂ (GrzegorczykRec.tail GrzegorczykRec.head)
      kalmarElementary₂_div)).of_eq fun v ↦ by
    dsimp only; have := Nat.div_add_mod v.head v.tail.head; omega

/-- Integer square root `Nat.sqrt` is unary Kalmár elementary. -/
theorem kalmarElementary₁_sqrt : KalmarElementary₁ Nat.sqrt := by
  rw [kalmarElementary₁_iff]
  have hF : @GrzegorczykRec 3 2 fun u ↦ (u.tail.head + 1) - (u.head + 1) * (u.head + 1) :=
    kalmarElementary₂_sub.comp₂
      (GrzegorczykRec.succ.comp₁ _ (GrzegorczykRec.tail GrzegorczykRec.head))
      (kalmarElementary₂_mul.comp₂ (GrzegorczykRec.succ.comp₁ _ GrzegorczykRec.head)
        (GrzegorczykRec.succ.comp₁ _ GrzegorczykRec.head))
  refine ((GrzegorczykRec.boundedMinZero hF).comp'
    ((GrzegorczykRec.succ.comp₁ _ GrzegorczykRec.head).cons GrzegorczykRec.idv)).of_eq fun v ↦ ?_
  simp only [List.Vector.head_cons, List.Vector.tail_cons, id_eq]
  rw [boundedMinZero_eq_iff_of_lt (Nat.lt_succ_of_le (Nat.sqrt_le_self v.head))]
  refine ⟨by have h := Nat.lt_succ_sqrt v.head; simp only [succ_eq_add_one] at h; omega,
    fun z hz ↦ ?_⟩
  have : (z + 1) * (z + 1) ≤ v.head.sqrt * v.head.sqrt := Nat.mul_le_mul hz hz
  have := Nat.sqrt_le v.head; omega

/-- Quadratic pairing `Nat.pair` is binary Kalmár elementary. -/
theorem kalmarElementary₂_pair : KalmarElementary₂ Nat.pair := by
  rw [kalmarElementary₂_iff]
  have hx := @GrzegorczykRec.head 3 1; have hy := GrzegorczykRec.tail (@GrzegorczykRec.head 3 0)
  exact (GrzegorczykRec.if_lt hx hy
    (kalmarElementary₂_add.comp₂ (kalmarElementary₂_mul.comp₂ hy hy) hx)
    (kalmarElementary₂_add.comp₂
      (kalmarElementary₂_add.comp₂ (kalmarElementary₂_mul.comp₂ hx hx) hx) hy)).of_eq fun v ↦ by
    simp [Nat.pair]

/-- Left projection `(·.unpair.1)` of quadratic pairing is unary Kalmár elementary. -/
theorem kalmarElementary₁_unpair_fst : KalmarElementary₁ fun n ↦ n.unpair.1 := by
  rw [kalmarElementary₁_iff]
  have hs := kalmarElementary₁_sqrt.comp₁ (@GrzegorczykRec.head 3 0)
  have hd := kalmarElementary₂_sub.comp₂ GrzegorczykRec.head (kalmarElementary₂_mul.comp₂ hs hs)
  exact (GrzegorczykRec.if_lt hd hs hd hs).of_eq fun v ↦ by
    dsimp only [Nat.unpair]; split_ifs <;> rfl

/-- Right projection `(·.unpair.2)` of quadratic pairing is unary Kalmár elementary. -/
theorem kalmarElementary₁_unpair_snd : KalmarElementary₁ fun n ↦ n.unpair.2 := by
  rw [kalmarElementary₁_iff]
  have hs := kalmarElementary₁_sqrt.comp₁ (@GrzegorczykRec.head 3 0)
  have hd := kalmarElementary₂_sub.comp₂ GrzegorczykRec.head (kalmarElementary₂_mul.comp₂ hs hs)
  exact (GrzegorczykRec.if_lt hd hs hs (kalmarElementary₂_sub.comp₂ hd hs)).of_eq fun v ↦ by
    dsimp only [Nat.unpair]; split_ifs <;> rfl

/-- Factorial `Nat.factorial` is unary Kalmár elementary. -/
theorem kalmarElementary₁_factorial : KalmarElementary₁ Nat.factorial := by
  rw [kalmarElementary₁_iff, grzegorczykRec₁_iff]
  have hstep : @KalmarElementary (0 + 1) fun u ↦ u.head + 1 := GrzegorczykRec.succ
  refine GrzegorczykRec.of_eq (KalmarElementary.finset_prod_range (m := 0) hstep) fun v ↦ ?_
  change (∏ y ∈ Finset.range v.head, (y + 1)) = v.head.factorial
  induction v.head with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

/-- Binomial coefficients `Nat.choose` are binary Kalmár elementary. -/
theorem kalmarElementary₂_choose : KalmarElementary₂ Nat.choose := by
  rw [kalmarElementary₂_iff]
  have hn := @GrzegorczykRec.head 3 1; have hk := GrzegorczykRec.tail (@GrzegorczykRec.head 3 0)
  refine (GrzegorczykRec.if_lt hn hk (GrzegorczykRec.const 0)
    (kalmarElementary₂_div.comp₂ (kalmarElementary₁_factorial.comp₁ hn)
      (kalmarElementary₂_mul.comp₂ (kalmarElementary₁_factorial.comp₁ hk)
        (kalmarElementary₁_factorial.comp₁ (kalmarElementary₂_sub.comp₂ hn hk))))).of_eq fun v ↦ ?_
  change (if v.head < v.tail.head then 0
    else v.head.factorial / (v.tail.head.factorial * (v.head - v.tail.head).factorial)) =
    v.head.choose v.tail.head
  split_ifs with hlt
  · exact (Nat.choose_eq_zero_of_lt hlt).symm
  · exact (Nat.choose_eq_factorial_div_factorial (not_lt.1 hlt)).symm

private lemma iterate_grzegorczykTower_one_le_iterExpTwo (c z : ℕ) :
    (grzegorczykTower 1)^[c] z ≤ iterExpTwo (4 * c) z := by
  have hpow4 : ∀ {u : ℕ}, 2 ≤ u → grzegorczykTower 0 u ≤ u ^ 4 := fun {u} hu ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, u = t + 2 := ⟨u - 2, by omega⟩
    rw [grzegorczykTower_zero]
    have : ((t + 2 + 1) ^ 2 + 2) + (t ^ 4 + 8 * t ^ 3 + 23 * t ^ 2 + 26 * t + 5) =
        (t + 2) ^ 4 := by ring
    omega
  have hit0 : ∀ k, (grzegorczykTower 0)^[k] 2 ≤ 2 ^ (4 ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hpow4 (le_iterate_grzegorczykTower_self 0 k 2)).trans <|
        (Nat.pow_le_pow_left ih 4).trans_eq (by rw [← Nat.pow_mul, ← Nat.pow_succ])
  have h1 : ∀ w, grzegorczykTower 1 w ≤ iterExpTwo 4 w := fun w ↦ by
    have hw1 : w + 1 ≤ iterExpTwo 1 w := w.lt_two_pow_self
    have h2w : 2 * w + 2 ≤ iterExpTwo 2 w :=
      (show 2 * w + 2 = 2 * (w + 1) by ring) ▸ (Nat.mul_le_mul_left 2 hw1).trans
        ((show 2 * 2 ^ w = 2 ^ (w + 1) by ring).trans_le (Nat.pow_le_pow_right (by omega) hw1))
    have h4eq : 4 ^ (w + 1) = 2 ^ (2 * w + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_mul]; ring_nf
    exact (hit0 (w + 1)).trans
      (Nat.pow_le_pow_right (by omega) (h4eq ▸ Nat.pow_le_pow_right (by omega) h2w))
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Function.iterate_succ_apply', show 4 * (c + 1) = 4 + 4 * c by ring, iterExpTwo_add]
    exact (h1 _).trans (monotone_iterExpTwo 4 ih)

/-- Iterated base-`2` tower upper bound for Kalmár elementary functions. -/
theorem KalmarElementary.exists_lt_iterExpTwo {m : ℕ} {f : List.Vector ℕ m → ℕ}
    (hf : KalmarElementary f) : ∃ d, ∀ v, f v < iterExpTwo d v.supNorm :=
  let ⟨c, hc⟩ := GrzegorczykRec.exists_lt_iterate_grzegorczykTower (r := 0) hf
  ⟨4 * c + 1, fun v ↦ (hc v).trans_le <|
    (iterate_grzegorczykTower_one_le_iterExpTwo c v.supNorm).trans
      (lt_iterExpTwo_succ_self (4 * c) v.supNorm).le⟩

/-- Unary specialization of the iterated base-`2` tower bound for `KalmarElementary₁`. -/
theorem KalmarElementary₁.exists_lt_iterExpTwo {f : ℕ → ℕ} (hf : KalmarElementary₁ f) :
    ∃ d, ∀ x, f x < iterExpTwo d x :=
  let ⟨d, hd⟩ := KalmarElementary.exists_lt_iterExpTwo hf
  ⟨d, fun x ↦ by simpa using hd (x ::ᵥ List.Vector.nil)⟩

private lemma expTowerTwo_le_grzegorczykTower_two (m : ℕ) :
    expTowerTwo m ≤ grzegorczykTower 2 m := by
  induction m with
  | zero => have := sq_add_two_le_grzegorczykTower 2 0; simp only [expTowerTwo_zero]; omega
  | succ m ih =>
    exact ((Nat.pow_le_pow_right (by omega) (by omega : expTowerTwo m ≤ expTowerTwo m + 2)).trans
      (two_pow_succ_le_iterate_grzegorczykTower 0 (expTowerTwo m + 1))).trans
      ((monotone_grzegorczykTower 1 ih).trans_eq
        (by simp only [grzegorczykTower_succ, Function.iterate_succ_apply']))

/-- The iterated base-`2` tower `expTowerTwo` belongs to `GrzegorczykRec₁ 4` (`ℰ_4^{(1)}`). -/
theorem grzegorczykRec₁_four_expTowerTwo : GrzegorczykRec₁ 4 expTowerTwo :=
  GrzegorczykRec₁.of_boundedPrec (step := fun _ IH ↦ 2 ^ IH)
    ((grzegorczykRec₁_two_pow.mono (by omega)).comp₁ (GrzegorczykRec.tail GrzegorczykRec.head))
    (grzegorczykRec₁_tower 0) rfl (fun _ ↦ rfl) expTowerTwo_le_grzegorczykTower_two

/-- The iterated base-`2` tower `expTowerTwo` is unary primitive recursive. -/
theorem primrec_expTowerTwo : _root_.Primrec expTowerTwo :=
  grzegorczykRec₁_four_expTowerTwo.primrec

private lemma two_mul_le_expTowerTwo (d : ℕ) : 2 * d ≤ expTowerTwo d := by
  have hself : ∀ m : ℕ, m + 1 ≤ expTowerTwo m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => have := (expTowerTwo m).lt_two_pow_self; simp only [expTowerTwo_succ]; omega
  rcases d with _ | _ | d
  · simp
  · simp
  · have hpow : ∀ n : ℕ, 2 * (n + 2) ≤ 2 ^ (n + 2) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have := Nat.one_le_pow (n + 2) 2 (by omega)
        have : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by ring
        omega
    exact (hpow d).trans (Nat.pow_le_pow_right (by omega) (hself (d + 1)))

/-- The iterated base-`2` tower `expTowerTwo` is **not** Kalmár elementary. -/
theorem not_kalmarElementary₁_expTowerTwo : ¬ KalmarElementary₁ expTowerTwo := by
  intro hf; obtain ⟨d, hd⟩ := hf.exists_lt_iterExpTwo
  have hge := (monotone_iterExpTwo d (two_mul_le_expTowerTwo d)).trans_eq <| by
    rw [expTowerTwo_eq_iterExpTwo d, ← iterExpTwo_add, show d + (d + 1) = 2 * d + 1 by omega,
      ← expTowerTwo_eq_iterExpTwo (2 * d)]
  exact (not_lt_of_ge hge) (hd (2 * d))

/-- Non-vacuity witness: at every arity `m`, there exists a Kalmár elementary function on
`List.Vector ℕ m`. -/
theorem exists_kalmarElementary (m : ℕ) : ∃ f : List.Vector ℕ m → ℕ, KalmarElementary f :=
  ⟨List.Vector.supNorm, GrzegorczykRec.supNorm⟩

/-- Non-tautology witness: at every positive arity `m + 1`, there exists a primitive recursive
function on `List.Vector ℕ (m + 1)` that is not Kalmár elementary. -/
theorem exists_primrec_and_not_kalmarElementary (m : ℕ) :
    ∃ f : List.Vector ℕ (m + 1) → ℕ, _root_.Primrec f ∧ ¬ KalmarElementary f := by
  refine ⟨fun v ↦ expTowerTwo v.head,
    (grzegorczykRec₁_four_expTowerTwo.comp₁ GrzegorczykRec.head).primrec, fun h ↦ ?_⟩
  have hpad : GrzegorczykRec.Vec 3 fun u : List.Vector ℕ 1 ↦
      u.head ::ᵥ List.Vector.ofFn (fun _ : Fin m ↦ 0) :=
    GrzegorczykRec.head.cons fun _ ↦ (GrzegorczykRec.const 0).of_eq fun _ ↦ by simp
  exact not_kalmarElementary₁_expTowerTwo <|
    kalmarElementary₁_iff.2 ((kalmarElementary_iff.1 h).comp' hpad |>.of_eq fun u ↦ by simp)

/-- Non-vacuity witness: there exists a unary Kalmár elementary function on `ℕ`. -/
theorem exists_kalmarElementary₁ : ∃ f : ℕ → ℕ, KalmarElementary₁ f :=
  ⟨fun x ↦ 2 ^ x, kalmarElementary₁_two_pow⟩

/-- Non-tautology witness: there exists a unary primitive recursive function on `ℕ` that is not
Kalmár elementary. -/
theorem exists_primrec_and_not_kalmarElementary₁ :
    ∃ f : ℕ → ℕ, _root_.Primrec f ∧ ¬ KalmarElementary₁ f :=
  ⟨expTowerTwo, primrec_expTowerTwo, not_kalmarElementary₁_expTowerTwo⟩

/-- Non-vacuity witness: there exists a binary Kalmár elementary function on `ℕ`. -/
theorem exists_kalmarElementary₂ : ∃ f : ℕ → ℕ → ℕ, KalmarElementary₂ f :=
  ⟨(· ^ ·), kalmarElementary₂_pow⟩

/-- Non-tautology witness: there exists a binary primitive recursive function on `ℕ` that is not
Kalmár elementary. -/
theorem exists_primrec₂_and_not_kalmarElementary₂ :
    ∃ f : ℕ → ℕ → ℕ, Primrec₂ f ∧ ¬ KalmarElementary₂ f := by
  refine ⟨fun x _ ↦ expTowerTwo x, primrec_expTowerTwo.comp _root_.Primrec.fst, fun h ↦ ?_⟩
  exact not_kalmarElementary₁_expTowerTwo <|
    kalmarElementary₁_iff.2 <|
      ((kalmarElementary₂_iff.1 h).comp₂ GrzegorczykRec.head (GrzegorczykRec.const 0)).of_eq
        fun _ ↦ rfl

end Nat
