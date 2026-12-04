module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reid's Terminal Singularity Basket, Dedekind Sums, and Gorenstein Canonical Volumes

This module develops Reid's terminal cyclic quotient singularity basket
$\mathcal{B} = \{Q_i = \frac{1}{r_i}(1, -1, b_i)\}$ on projective terminal threefolds, unifying
Dedekind-sum plurigenus corrections, Bogomolov–Miyaoka weights, Weil-divisor orbifold Riemann–Roch
corrections, local Serre duality, universal subgroup torsion sums, and Reid's Gorenstein canonical
volume theorem:

1. **Reid basket points and Dedekind-sum plurigenus corrections**: `ReidBasketPoint`,
   `ReidBasketPoint.IsWellFormed`, `ReidBasketPoint.stepContribution`,
   `ReidBasketPoint.plurigenusCorrection`, `ReidBasketPoint.IsWellFormed.plurigenusCorrection_self`
   ($l_Q(r) = \frac{r^2 - 1}{12}$), `ReidBasketPoint.IsWellFormed.plurigenusCorrection_add_r`, and
   `ReidBasketPoint.basketCorrection`.
2. **Bogomolov–Miyaoka weights, Weil-divisor corrections, Serre duality, and torsion sums**:
   `ReidBasketPoint.bmWeight`, `ReidBasketPoint.basketBmWeight`, `ReidBasketPoint.localModNat`,
   `ReidBasketPoint.weilCorrection`, `ReidBasketPoint.scaledWeilCorrection`,
   `ReidBasketPoint.IsWellFormed.stepContribution_sub_self`,
   `ReidBasketPoint.IsWellFormed.plurigenusCorrection_compl`,
   `ReidBasketPoint.IsWellFormed.weilCorrection_add_one_sub`,
   `ReidBasketPoint.IsWellFormed.weilCorrection_sub_b`, and
   `ReidBasketPoint.IsWellFormed.sum_weilCorrection_torsion`.
3. **Reid's orbifold canonical Euler characteristic and Gorenstein canonical volume theorem**:
   `reidOrbifoldEulerChar`, `IsMinimalTerminalPlurigenus`,
   `IsMinimalTerminalPlurigenus.exists_even_kx3_of_basket_nil` ($K^3 = 2 k$, $k \ge 1$),
   `IsMinimalTerminalPlurigenus.two_le_kx3_of_basket_nil` ($K^3 \ge 2$), non-empty basket forced by
   $K^3 < 2$, and concrete realizations matching $X_{10}$, $X_6$, and Iano-Fletcher's $X_{6, 8}$.

## Main declarations

- `AlgebraicGeometry.ReidBasketPoint`, `AlgebraicGeometry.ReidBasketPoint.IsWellFormed`,
  `AlgebraicGeometry.ReidBasketPoint.stepContribution`,
  `AlgebraicGeometry.ReidBasketPoint.plurigenusCorrection`,
  `AlgebraicGeometry.ReidBasketPoint.basketCorrection`.
- `AlgebraicGeometry.ReidBasketPoint.IsWellFormed.plurigenusCorrection_self`,
  `AlgebraicGeometry.ReidBasketPoint.IsWellFormed.plurigenusCorrection_add_r`.
- `AlgebraicGeometry.ReidBasketPoint.bmWeight`, `AlgebraicGeometry.ReidBasketPoint.basketBmWeight`,
  `AlgebraicGeometry.ReidBasketPoint.localModNat`,
  `AlgebraicGeometry.ReidBasketPoint.weilCorrection`,
  `AlgebraicGeometry.ReidBasketPoint.scaledWeilCorrection`.
- `AlgebraicGeometry.ReidBasketPoint.IsWellFormed.weilCorrection_add_one_sub`,
  `AlgebraicGeometry.ReidBasketPoint.IsWellFormed.sum_weilCorrection_torsion`.
- `AlgebraicGeometry.reidOrbifoldEulerChar`, `AlgebraicGeometry.IsMinimalTerminalPlurigenus`,
  `AlgebraicGeometry.IsMinimalTerminalPlurigenus.exists_even_kx3_of_basket_nil`,
  `AlgebraicGeometry.IsMinimalTerminalPlurigenus.two_le_kx3_of_basket_nil`.
-/

@[expose] public section

namespace AlgebraicGeometry

section DedekindPlurigenera

/-- A terminal cyclic quotient singularity $\frac{1}{r}(1, -1, b)$ in Reid's orbifold basket of a
projective terminal threefold, specified by its local Gorenstein index $r \in \mathbb{N}$ and
terminal weight $b \in \mathbb{N}$. -/
@[ext]
structure ReidBasketPoint where
  /-- Local Gorenstein index $r \in \mathbb{N}$ of the cyclic quotient singularity. -/
  r : ℕ
  /-- Terminal basket weight $b \in \mathbb{N}$ in $\frac{1}{r}(1, -1, b)$. -/
  b : ℕ
  deriving DecidableEq, Repr

/-- The type of Reid basket points has at least two distinct elements. -/
instance instNontrivialReidBasketPoint : Nontrivial ReidBasketPoint :=
  ⟨⟨2, 1⟩, ⟨3, 1⟩, by decide⟩

namespace ReidBasketPoint

/-- Well-formedness of a terminal cyclic quotient basket point $\frac{1}{r}(1, -1, b)$: index
$r \ge 2$, normalized residue $1 \le b < r$, and $\gcd(r, b) = 1$. -/
def IsWellFormed (Q : ReidBasketPoint) : Prop :=
  2 ≤ Q.r ∧ 1 ≤ Q.b ∧ Q.b < Q.r ∧ Nat.Coprime Q.r Q.b

/-- Characterization of `ReidBasketPoint.IsWellFormed` by index, residue bounds, and
coprimality. -/
@[simp, grind =]
lemma isWellFormed_iff (Q : ReidBasketPoint) :
    Q.IsWellFormed ↔ 2 ≤ Q.r ∧ 1 ≤ Q.b ∧ Q.b < Q.r ∧ Nat.Coprime Q.r Q.b := Iff.rfl

/-- Every well-formed basket point has index $r \ge 2$. -/
lemma IsWellFormed.two_le_r {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) : 2 ≤ Q.r := hQ.1

/-- Every well-formed basket point has index $r \ge 1$. -/
lemma IsWellFormed.one_le_r {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) : 1 ≤ Q.r :=
  Nat.le_trans (by decide) hQ.two_le_r

/-- Every well-formed basket point has strictly positive index $r > 0$. -/
lemma IsWellFormed.r_pos {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) : 0 < Q.r :=
  Nat.lt_of_lt_of_le (by decide) hQ.two_le_r

/-- Every well-formed basket point has positive terminal weight $b \ge 1$. -/
lemma IsWellFormed.b_pos {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) : 1 ≤ Q.b := hQ.2.1

/-- Every well-formed basket point satisfies $b < r$. -/
lemma IsWellFormed.b_lt_r {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) : Q.b < Q.r := hQ.2.2.1

/-- Every well-formed basket point satisfies $\gcd(r, b) = 1$. -/
lemma IsWellFormed.coprime_r_b {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) :
    Nat.Coprime Q.r Q.b := hQ.2.2.2

/-- A well-formed Reid basket point has non-zero Gorenstein index (`NeZero Q.r`). -/
theorem neZero_r_of_isWellFormed {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) : NeZero Q.r :=
  ⟨hQ.r_pos.ne'⟩

/-- The $j$-th Dedekind-sum step contribution $\frac{\overline{j b}(r - \overline{j b})}{2 r}$ at a
basket point $Q = \frac{1}{r}(1, -1, b)$, where $\overline{j b} = (j b) \bmod r$ (evaluating to $0$
when $r = 0$). -/
def stepContribution (Q : ReidBasketPoint) (j : ℕ) : ℚ :=
  (((j * Q.b) % Q.r : ℕ) : ℚ) * ((Q.r : ℚ) - (((j * Q.b) % Q.r : ℕ) : ℚ)) / (2 * (Q.r : ℚ))

/-- Definitional unfolding of `ReidBasketPoint.stepContribution`. -/
lemma stepContribution_def (Q : ReidBasketPoint) (j : ℕ) :
    Q.stepContribution j =
      (((j * Q.b) % Q.r : ℕ) : ℚ) * ((Q.r : ℚ) - (((j * Q.b) % Q.r : ℕ) : ℚ)) /
        (2 * (Q.r : ℚ)) := rfl

/-- The zeroth Dedekind-sum step contribution vanishes: $s_Q(0) = 0$. -/
@[simp, grind =]
lemma stepContribution_zero (Q : ReidBasketPoint) : Q.stepContribution 0 = 0 := by
  rw [stepContribution_def]; simp

/-- The $r$-th Dedekind-sum step contribution vanishes: $s_Q(r) = 0$. -/
@[simp, grind =]
lemma stepContribution_self (Q : ReidBasketPoint) : Q.stepContribution Q.r = 0 := by
  rw [stepContribution_def]; simp

/-- Every Dedekind-sum step contribution $s_Q(j)$ is non-negative. -/
lemma stepContribution_nonneg (Q : ReidBasketPoint) (j : ℕ) : 0 ≤ Q.stepContribution j := by
  rw [stepContribution_def]
  by_cases hr : Q.r = 0
  · simp [hr]
  · have hlt : (j * Q.b) % Q.r < Q.r := Nat.mod_lt _ (Nat.pos_of_ne_zero hr)
    have hsub : 0 ≤ (Q.r : ℚ) - (((j * Q.b) % Q.r : ℕ) : ℚ) :=
      sub_nonneg.mpr (by exact_mod_cast hlt.le)
    positivity

/-- Reid's orbifold Riemann–Roch plurigenus correction
$l_Q(m) = \sum_{j=0}^{m-1} \frac{\overline{j b}(r - \overline{j b})}{2 r}$ contributed by a basket
point $Q = \frac{1}{r}(1, -1, b)$ to $\chi(X, m K_X)$. -/
def plurigenusCorrection (Q : ReidBasketPoint) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, Q.stepContribution j

/-- Definitional unfolding of `ReidBasketPoint.plurigenusCorrection`. -/
lemma plurigenusCorrection_def (Q : ReidBasketPoint) (m : ℕ) :
    Q.plurigenusCorrection m = ∑ j ∈ Finset.range m, Q.stepContribution j := rfl

/-- Single-step recurrence $l_Q(m + 1) = l_Q(m) + s_Q(m)$. -/
lemma plurigenusCorrection_succ (Q : ReidBasketPoint) (m : ℕ) :
    Q.plurigenusCorrection (m + 1) = Q.plurigenusCorrection m + Q.stepContribution m :=
  Finset.sum_range_succ _ m

/-- At $m = 0$, the basket plurigenus correction vanishes: $l_Q(0) = 0$. -/
@[simp, grind =]
lemma plurigenusCorrection_zero (Q : ReidBasketPoint) : Q.plurigenusCorrection 0 = 0 := by
  simp [plurigenusCorrection_def]

/-- At $m = 1$, the basket plurigenus correction vanishes: $l_Q(1) = 0$. -/
@[simp, grind =]
lemma plurigenusCorrection_one (Q : ReidBasketPoint) : Q.plurigenusCorrection 1 = 0 := by
  simp [plurigenusCorrection_succ]

/-- At $m = 2$, $l_Q(2) = \frac{(b \bmod r)(r - (b \bmod r))}{2 r}$. -/
lemma plurigenusCorrection_two (Q : ReidBasketPoint) :
    Q.plurigenusCorrection 2 =
      ((Q.b % Q.r : ℕ) : ℚ) * ((Q.r : ℚ) - ((Q.b % Q.r : ℕ) : ℚ)) / (2 * (Q.r : ℚ)) := by
  rw [plurigenusCorrection_succ, plurigenusCorrection_one, zero_add, stepContribution_def,
    Nat.one_mul]

/-- For every $m \in \mathbb{N}$, the basket plurigenus correction $l_Q(m)$ is non-negative. -/
lemma plurigenusCorrection_nonneg (Q : ReidBasketPoint) (m : ℕ) : 0 ≤ Q.plurigenusCorrection m :=
  Finset.sum_nonneg fun j _ ↦ Q.stepContribution_nonneg j

/-- The basket plurigenus correction $m \mapsto l_Q(m)$ is monotone on $\mathbb{N}$. -/
lemma plurigenusCorrection_mono (Q : ReidBasketPoint) : Monotone Q.plurigenusCorrection :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun j _ _ ↦ Q.stepContribution_nonneg j

/-- For any well-formed basket point $Q = \frac{1}{r}(1, -1, b)$, the bigenus correction is
strictly positive: $l_Q(2) = \frac{b(r - b)}{2 r} > 0$. -/
lemma IsWellFormed.plurigenusCorrection_two_pos {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) :
    0 < Q.plurigenusCorrection 2 := by
  have hr_pos : 0 < (Q.r : ℚ) := by exact_mod_cast hQ.r_pos
  rw [plurigenusCorrection_two, Nat.mod_eq_of_lt hQ.b_lt_r]
  have hb_pos : 0 < (Q.b : ℚ) := by exact_mod_cast hQ.b_pos
  have hsub_pos : 0 < (Q.r : ℚ) - (Q.b : ℚ) := sub_pos.mpr (by exact_mod_cast hQ.b_lt_r)
  exact div_pos (mul_pos hb_pos hsub_pos) (by positivity)

private lemma sum_range_natCast_and_quad (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2) ∧
      ∑ k ∈ Finset.range n, (k : ℚ) * ((n : ℚ) - (k : ℚ)) =
        (n : ℚ) * ((n : ℚ) ^ 2 - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    refine ⟨by rw [Finset.sum_range_succ, ih.1]; push_cast; ring, ?_⟩
    rw [Finset.sum_range_succ]
    have hsplit : ∑ k ∈ Finset.range m, (k : ℚ) * (((m + 1 : ℕ) : ℚ) - (k : ℚ)) =
        (∑ k ∈ Finset.range m, (k : ℚ) * ((m : ℚ) - (k : ℚ))) +
          ∑ k ∈ Finset.range m, (k : ℚ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [hsplit, ih.2, ih.1]; push_cast; ring

/-- **Dedekind-sum full-period identity**: for any well-formed terminal basket point
$Q = \frac{1}{r}(1, -1, b)$ ($\gcd(r, b) = 1$), summing the orbifold step contributions over a
complete residue system $0 \le j < r$ yields $l_Q(r) = \frac{r^2 - 1}{12}$. -/
theorem IsWellFormed.plurigenusCorrection_self {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) :
    Q.plurigenusCorrection Q.r = ((Q.r : ℚ) ^ 2 - 1) / 12 := by
  have hr_pos : 0 < Q.r := hQ.r_pos
  let f : ℕ → ℕ := fun j ↦ (j * Q.b) % Q.r
  let g : ℕ → ℚ := fun k ↦ (k : ℚ) * ((Q.r : ℚ) - (k : ℚ)) / (2 * (Q.r : ℚ))
  have hinj : Set.InjOn f (Finset.range Q.r) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmod : j₁ ≡ j₂ [MOD Q.r] := Nat.ModEq.cancel_right_of_coprime hQ.coprime_r_b heq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
  have himg : (Finset.range Q.r).image f = Finset.range Q.r := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) (by rw [Finset.card_image_of_injOn hinj])
    rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hr_pos)
  have hperm : Q.plurigenusCorrection Q.r = ∑ k ∈ Finset.range Q.r, g k := by
    symm; rw [← himg, Finset.sum_image hinj]; rfl
  have h2r_ne : 2 * (Q.r : ℚ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hr_pos.ne')
  rw [hperm]; refine (mul_left_inj' h2r_ne).mp ?_
  rw [Finset.sum_mul]
  have hcancel : ∑ k ∈ Finset.range Q.r, g k * (2 * (Q.r : ℚ)) =
      ∑ k ∈ Finset.range Q.r, (k : ℚ) * ((Q.r : ℚ) - (k : ℚ)) :=
    Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ h2r_ne
  rw [hcancel, (sum_range_natCast_and_quad Q.r).2]; ring

/-- **Periodicity of Reid's basket correction**: shifting the plurigenus index by the Gorenstein
index $r$ adds a full period $\frac{r^2 - 1}{12}$: $l_Q(m + r) = l_Q(m) + \frac{r^2 - 1}{12}$. -/
theorem IsWellFormed.plurigenusCorrection_add_r {Q : ReidBasketPoint} (hQ : Q.IsWellFormed)
    (m : ℕ) : Q.plurigenusCorrection (m + Q.r) =
      Q.plurigenusCorrection m + ((Q.r : ℚ) ^ 2 - 1) / 12 := by
  induction m with
  | zero => simp [hQ.plurigenusCorrection_self]
  | succ n ih =>
    have hstep : Q.stepContribution (n + Q.r) = Q.stepContribution n := by
      simp only [stepContribution_def]; rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    rw [Nat.succ_add, plurigenusCorrection_succ, ih, plurigenusCorrection_succ, hstep]; ring

/-- Total Reid basket plurigenus correction $\sum_{Q \in \mathcal{B}} l_Q(m)$ summed over a basket
list $\mathcal{B}$. -/
def basketCorrection (B : List ReidBasketPoint) (m : ℕ) : ℚ :=
  (B.map fun Q ↦ Q.plurigenusCorrection m).sum

/-- Definitional unfolding of `ReidBasketPoint.basketCorrection`. -/
lemma basketCorrection_def (B : List ReidBasketPoint) (m : ℕ) :
    basketCorrection B m = (B.map fun Q ↦ Q.plurigenusCorrection m).sum := rfl

/-- The empty basket contributes zero plurigenus correction. -/
@[simp, grind =]
lemma basketCorrection_nil (m : ℕ) : basketCorrection [] m = 0 := rfl

/-- Cons decomposition of `ReidBasketPoint.basketCorrection`. -/
@[simp, grind =]
lemma basketCorrection_cons (Q : ReidBasketPoint) (B : List ReidBasketPoint) (m : ℕ) :
    basketCorrection (Q :: B) m = Q.plurigenusCorrection m + basketCorrection B m := by
  simp [basketCorrection_def]

/-- At `m = 0`, the total basket correction vanishes. -/
@[simp, grind =]
lemma basketCorrection_zero (B : List ReidBasketPoint) : basketCorrection B 0 = 0 := by
  induction B with
  | nil => rfl
  | cons Q B ih => simp [ih]

/-- At $m = 1$, every basket contributes zero total plurigenus correction. -/
@[simp, grind =]
lemma basketCorrection_one (B : List ReidBasketPoint) : basketCorrection B 1 = 0 := by
  induction B with
  | nil => rfl
  | cons Q tail ih => simp [ih]

end ReidBasketPoint

/-- Non-vacuity witness for well-formed Reid basket points: the $\frac{1}{2}(1, -1, 1)$ point. -/
lemma exists_isWellFormed_reidBasketPoint : ∃ Q : ReidBasketPoint, Q.IsWellFormed :=
  ⟨⟨2, 1⟩, by rw [ReidBasketPoint.isWellFormed_iff]; decide⟩

/-- Non-tautology witness for well-formed Reid basket points: $(4, 2)$ fails coprimality. -/
lemma exists_not_isWellFormed_reidBasketPoint : ∃ Q : ReidBasketPoint, ¬ Q.IsWellFormed :=
  ⟨⟨4, 2⟩, by rw [ReidBasketPoint.isWellFormed_iff]; decide⟩

end DedekindPlurigenera

section WeilCorrectionsAndDuality

namespace ReidBasketPoint

/-- The Bogomolov–Miyaoka weight $w_{\mathrm{BM}}(Q) = \frac{r^2 - 1}{r} \in \mathbb{Q}$ of a
basket point $Q = (r, b)$ (evaluating to $0$ when $r = 0$ via rational division). -/
def bmWeight (Q : ReidBasketPoint) : ℚ := ((Q.r : ℚ) ^ 2 - 1) / (Q.r : ℚ)

/-- Definitional unfolding of `ReidBasketPoint.bmWeight`. -/
lemma bmWeight_def (Q : ReidBasketPoint) : Q.bmWeight = ((Q.r : ℚ) ^ 2 - 1) / (Q.r : ℚ) := rfl

/-- Evaluation of `ReidBasketPoint.bmWeight` on a pair `⟨r, b⟩`. -/
@[simp, grind =]
lemma bmWeight_mk (r b : ℕ) :
    (⟨r, b⟩ : ReidBasketPoint).bmWeight = ((r : ℚ) ^ 2 - 1) / (r : ℚ) := rfl

/-- Every basket point of index $r \ge 1$ has non-negative Bogomolov–Miyaoka weight. -/
lemma bmWeight_nonneg_of_one_le {Q : ReidBasketPoint} (hr : 1 ≤ Q.r) : 0 ≤ Q.bmWeight := by
  rw [bmWeight_def]
  have hq : (1 : ℚ) ≤ (Q.r : ℚ) := by exact_mod_cast hr
  exact div_nonneg (by nlinarith) (by positivity)

/-- Every basket point of index $r \ge 2$ has Bogomolov–Miyaoka weight
$w_{\mathrm{BM}}(Q) \ge \frac{3}{2}$. -/
lemma three_halves_le_bmWeight {Q : ReidBasketPoint} (hr : 2 ≤ Q.r) :
    (3 : ℚ) / 2 ≤ Q.bmWeight := by
  have hr0 : 0 < Q.r := Nat.lt_of_lt_of_le (by decide) hr
  rw [bmWeight_def, le_div_iff₀ (by exact_mod_cast hr0)]
  have hq : (2 : ℚ) ≤ (Q.r : ℚ) := by exact_mod_cast hr
  nlinarith

/-- Every basket point of index $r \ge 2$ has strictly positive Bogomolov–Miyaoka weight
$w_{\mathrm{BM}}(Q) > 0$. -/
lemma bmWeight_pos {Q : ReidBasketPoint} (hr : 2 ≤ Q.r) : 0 < Q.bmWeight :=
  lt_of_lt_of_le (by norm_num) (Q.three_halves_le_bmWeight hr)

/-- If $r \ge 2$ and $w_{\mathrm{BM}}(Q) < 24$, then $r \le 24$. -/
lemma r_le_twenty_four_of_bmWeight_lt {Q : ReidBasketPoint} (hr : 2 ≤ Q.r)
    (hlt : Q.bmWeight < 24) : Q.r ≤ 24 := by
  by_contra hgt
  have h25 : 25 ≤ Q.r := by omega
  have hr0 : 0 < Q.r := Nat.lt_of_lt_of_le (by decide) hr
  rw [bmWeight_def, div_lt_iff₀ (by exact_mod_cast hr0)] at hlt
  have hq : (25 : ℚ) ≤ (Q.r : ℚ) := by exact_mod_cast h25
  nlinarith

/-- Total Bogomolov–Miyaoka weight $\sum_{Q \in \mathcal{B}} w_{\mathrm{BM}}(Q)$ of a basket list
$\mathcal{B}$. -/
def basketBmWeight (B : List ReidBasketPoint) : ℚ := (B.map bmWeight).sum

/-- Definitional unfolding of `ReidBasketPoint.basketBmWeight`. -/
lemma basketBmWeight_def (B : List ReidBasketPoint) :
    basketBmWeight B = (B.map bmWeight).sum := rfl

/-- The empty basket has zero total Bogomolov–Miyaoka weight. -/
@[simp, grind =]
lemma basketBmWeight_nil : basketBmWeight [] = 0 := rfl

/-- Cons decomposition of `ReidBasketPoint.basketBmWeight`. -/
@[simp, grind =]
lemma basketBmWeight_cons (Q : ReidBasketPoint) (B : List ReidBasketPoint) :
    basketBmWeight (Q :: B) = Q.bmWeight + basketBmWeight B := by simp [basketBmWeight_def]

/-- If every point in a basket list $\mathcal{B}$ has index $r \ge 1$, then the total
Bogomolov–Miyaoka weight $w_{\mathrm{BM}}(\mathcal{B})$ is non-negative. -/
lemma basketBmWeight_nonneg {B : List ReidBasketPoint} (hB : ∀ Q ∈ B, 1 ≤ Q.r) :
    0 ≤ basketBmWeight B := by
  induction B with
  | nil => simp
  | cons Q tail ih =>
    rw [basketBmWeight_cons]
    exact add_nonneg (Q.bmWeight_nonneg_of_one_le (hB Q List.mem_cons_self))
      (ih fun P hP ↦ hB P (List.mem_cons_of_mem _ hP))

/-- Euclidean remainder $\overline{i} \in \{0, \dots, r - 1\}$ of $i \in \mathbb{Z}$ modulo $r$
(equal to $0$ when $r = 0$). -/
def localModNat (Q : ReidBasketPoint) (i : ℤ) : ℕ :=
  if Q.r = 0 then 0 else (i % (Q.r : ℤ)).toNat

/-- Definitional unfolding of `ReidBasketPoint.localModNat`. -/
lemma localModNat_def (Q : ReidBasketPoint) (i : ℤ) :
    Q.localModNat i = if Q.r = 0 then 0 else (i % (Q.r : ℤ)).toNat := rfl

/-- When $r > 0$, the Euclidean canonical residue satisfies $\overline{i} < r$. -/
lemma localModNat_lt {Q : ReidBasketPoint} (hr : 0 < Q.r) (i : ℤ) :
    Q.localModNat i < Q.r := by
  have hr_pos_z : (0 : ℤ) < (Q.r : ℤ) := by exact_mod_cast hr
  rw [localModNat_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne']
  have h0 : 0 ≤ i % (Q.r : ℤ) := Int.emod_nonneg i hr_pos_z.ne'
  have h1 : i % (Q.r : ℤ) < (Q.r : ℤ) := Int.emod_lt_of_pos i hr_pos_z
  omega

/-- The local Euclidean remainder of `0` is `0`. -/
@[simp, grind =]
lemma localModNat_zero (Q : ReidBasketPoint) : Q.localModNat 0 = 0 := by simp [localModNat_def]

/-- Shifting $i$ by any integer multiple of $r$ preserves `localModNat`. -/
lemma localModNat_add_mul_r (Q : ReidBasketPoint) (i k : ℤ) :
    Q.localModNat (i + k * (Q.r : ℤ)) = Q.localModNat i := by
  simp [localModNat_def, Int.add_mul_emod_self_right]

/-- For $0 \le i < r$, `localModNat` recovers `i.toNat`. -/
lemma localModNat_of_nonneg_lt {Q : ReidBasketPoint} {i : ℤ} (hi0 : 0 ≤ i)
    (hir : i < (Q.r : ℤ)) : Q.localModNat i = i.toNat := by
  have hr : Q.r ≠ 0 := by omega
  rw [localModNat_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr, Int.emod_eq_of_lt hi0 hir]

/-- Reid's orbifold Riemann–Roch correction
$c_Q(i) = -\frac{\overline{i}(r^2 - 1)}{12 r} + l_Q(\overline{i})$ for a Weil divisor locally
linearly equivalent to $i K_X$ at $Q = (r, b)$, where $\overline{i} = \mathrm{localModNat}(Q, i)$.
-/
def weilCorrection (Q : ReidBasketPoint) (i : ℤ) : ℚ :=
  -((Q.localModNat i : ℚ) * ((Q.r : ℚ) ^ 2 - 1)) / (12 * (Q.r : ℚ)) +
    Q.plurigenusCorrection (Q.localModNat i)

/-- Definitional unfolding of `ReidBasketPoint.weilCorrection`. -/
lemma weilCorrection_def (Q : ReidBasketPoint) (i : ℤ) :
    Q.weilCorrection i =
      -((Q.localModNat i : ℚ) * ((Q.r : ℚ) ^ 2 - 1)) / (12 * (Q.r : ℚ)) +
        Q.plurigenusCorrection (Q.localModNat i) := rfl

/-- At $i = 0$, the Weil-divisor basket correction vanishes: $c_Q(0) = 0$. -/
@[simp, grind =]
lemma weilCorrection_zero (Q : ReidBasketPoint) : Q.weilCorrection 0 = 0 := by
  simp [weilCorrection_def]

/-- Shifting the local canonical residue by any integer multiple of $r$ preserves $c_Q(i)$. -/
lemma weilCorrection_add_mul_r (Q : ReidBasketPoint) (i k : ℤ) :
    Q.weilCorrection (i + k * (Q.r : ℤ)) = Q.weilCorrection i := by
  simp [weilCorrection_def, localModNat_add_mul_r]

/-- Congruence of integer residues modulo $r$ preserves $c_Q$. -/
lemma weilCorrection_congr_emod {Q : ReidBasketPoint} {i₁ i₂ : ℤ}
    (h : i₁ % (Q.r : ℤ) = i₂ % (Q.r : ℤ)) :
    Q.weilCorrection i₁ = Q.weilCorrection i₂ := by
  simp only [weilCorrection_def, localModNat_def, h]

/-- Explicit formula for $c_Q(u)$ when $u \in \mathbb{N}$ satisfies $u < r$. -/
lemma weilCorrection_nat_of_lt {Q : ReidBasketPoint} {u : ℕ} (hu : u < Q.r) :
    Q.weilCorrection (u : ℤ) =
      -((u : ℚ) * ((Q.r : ℚ) ^ 2 - 1)) / (12 * (Q.r : ℚ)) + Q.plurigenusCorrection u := by
  have hmod : Q.localModNat (u : ℤ) = u := by
    rw [Q.localModNat_of_nonneg_lt (by positivity) (by exact_mod_cast hu)]
    exact Int.toNat_natCast u
  rw [weilCorrection_def, hmod]

/-- When $r \ge 2$, $c_Q(1) = -\frac{r^2 - 1}{12 r} = -\frac{w_{\mathrm{BM}}(Q)}{12}$. -/
lemma weilCorrection_one_of_two_le {Q : ReidBasketPoint} (hr : 2 ≤ Q.r) :
    Q.weilCorrection 1 = -Q.bmWeight / 12 := by
  have h1 : (1 : ℕ) < Q.r := Nat.lt_of_lt_of_le (by decide) hr
  have heq := Q.weilCorrection_nat_of_lt h1
  rw [Nat.cast_one] at heq
  rw [heq, plurigenusCorrection_one, bmWeight_def]; ring

/-- Exact integer numerator $12 r\,c_Q(i) = 6 \sum_{j=0}^{\overline{i}-1} ((j b) \bmod r)
(r - ((j b) \bmod r)) - \overline{i}\,(r^2 - 1) \in \mathbb{Z}$ of Reid's Weil-divisor basket
correction when $r \ge 1$ (evaluating to $0$ when $\overline{i} = 0$). -/
def scaledWeilCorrection (Q : ReidBasketPoint) (i : ℤ) : ℤ :=
  6 * (((List.range (Q.localModNat i)).map fun j ↦
      ((j * Q.b) % Q.r) * (Q.r - (j * Q.b) % Q.r)).sum : ℤ) -
    (Q.localModNat i : ℤ) * ((Q.r : ℤ) ^ 2 - 1)

/-- Definitional unfolding of `ReidBasketPoint.scaledWeilCorrection`. -/
lemma scaledWeilCorrection_def (Q : ReidBasketPoint) (i : ℤ) :
    Q.scaledWeilCorrection i =
      6 * (((List.range (Q.localModNat i)).map fun j ↦
          ((j * Q.b) % Q.r) * (Q.r - (j * Q.b) % Q.r)).sum : ℤ) -
        (Q.localModNat i : ℤ) * ((Q.r : ℤ) ^ 2 - 1) := rfl

/-- At $i = 0$, the scaled Weil-divisor basket correction vanishes. -/
@[simp, grind =]
lemma scaledWeilCorrection_zero (Q : ReidBasketPoint) : Q.scaledWeilCorrection 0 = 0 := by
  simp [scaledWeilCorrection_def]

/-- Shifting $i$ by any integer multiple of $r$ preserves $12 r\,c_Q(i)$. -/
lemma scaledWeilCorrection_add_mul_r (Q : ReidBasketPoint) (i k : ℤ) :
    Q.scaledWeilCorrection (i + k * (Q.r : ℤ)) = Q.scaledWeilCorrection i := by
  simp [scaledWeilCorrection_def, localModNat_add_mul_r]

/-- For $r \ge 1$, the rational cast of `ReidBasketPoint.scaledWeilCorrection` equals
$12 r\,c_Q(i)$. -/
theorem cast_scaledWeilCorrection {Q : ReidBasketPoint} (hr : 1 ≤ Q.r) (i : ℤ) :
    (Q.scaledWeilCorrection i : ℚ) = 12 * (Q.r : ℚ) * Q.weilCorrection i := by
  have hr_ne : (Q.r : ℚ) ≠ 0 := by exact_mod_cast (show Q.r ≠ 0 by omega)
  have hlist_sum : ∀ u : ℕ,
      ((((List.range u).map fun j ↦ ((j * Q.b) % Q.r) * (Q.r - (j * Q.b) % Q.r)).sum : ℕ) : ℚ) =
        ∑ j ∈ Finset.range u, 2 * (Q.r : ℚ) * Q.stepContribution j := fun u ↦ by
    induction u with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih,
        Finset.sum_range_succ]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Q.stepContribution_def]
      have hlt : (k * Q.b) % Q.r < Q.r := Nat.mod_lt _ (by omega)
      push_cast [Nat.cast_sub hlt.le]; field_simp [hr_ne]
  rw [scaledWeilCorrection_def, Q.weilCorrection_def, Q.plurigenusCorrection_def,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hlist_sum (Q.localModNat i)]
  push_cast; rw [mul_add]
  have h1 : 12 * (Q.r : ℚ) *
      (-((Q.localModNat i : ℚ) * ((Q.r : ℚ) ^ 2 - 1)) / (12 * (Q.r : ℚ))) =
      -((Q.localModNat i : ℚ) * ((Q.r : ℚ) ^ 2 - 1)) := by field_simp [hr_ne]
  have h2 : 6 * ∑ x ∈ Finset.range (Q.localModNat i), 2 * (Q.r : ℚ) * Q.stepContribution x =
      12 * (Q.r : ℚ) * ∑ x ∈ Finset.range (Q.localModNat i), Q.stepContribution x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2]; ring

/-- **Step reflection symmetry**: for a well-formed basket point $Q = (r, b)$ and $1 \le j < r$,
one has $s_Q(r - j) = s_Q(j)$. -/
theorem IsWellFormed.stepContribution_sub_self {Q : ReidBasketPoint} (hQ : Q.IsWellFormed)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < Q.r) :
    Q.stepContribution (Q.r - j) = Q.stepContribution j := by
  have hr_pos : 0 < Q.r := hQ.r_pos
  have hrem_ne : (j * Q.b) % Q.r ≠ 0 := fun h0 ↦ by
    have hjdvd : Q.r ∣ j := hQ.coprime_r_b.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hjdvd) hjr
  have hrem_lt : (j * Q.b) % Q.r < Q.r := Nat.mod_lt _ hr_pos
  have hmod_compl : ((Q.r - j) * Q.b) % Q.r = Q.r - (j * Q.b) % Q.r := by
    have hq_le : (j * Q.b) / Q.r + 1 ≤ Q.b := by
      by_contra hlt
      have hjb_lt : j * Q.b < Q.r * Q.b := Nat.mul_lt_mul_of_pos_right hjr hQ.b_pos
      have hrb_le : Q.r * Q.b ≤ Q.r * ((j * Q.b) / Q.r) := Nat.mul_le_mul_left Q.r (by omega)
      have hdiv_le : Q.r * ((j * Q.b) / Q.r) ≤ j * Q.b := Nat.mul_div_le (j * Q.b) Q.r
      omega
    have hsum : (Q.r - j) * Q.b + j * Q.b = Q.r * Q.b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hjr.le]
    have hdiv := (Nat.div_add_mod (j * Q.b) Q.r).symm
    have heq : (Q.r - j) * Q.b =
        Q.r * (Q.b - 1 - (j * Q.b) / Q.r) + (Q.r - (j * Q.b) % Q.r) := by
      have hr1 : Q.r * (Q.b - 1 - (j * Q.b) / Q.r) + Q.r * ((j * Q.b) / Q.r) + Q.r * 1 =
          Q.r * Q.b := by rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [Q.stepContribution_def, Q.stepContribution_def, hmod_compl, Nat.cast_sub hrem_lt.le]; ring

/-- **Complementary plurigenus sum identity**: for a well-formed basket point $Q = (r, b)$ and
$k \le r$, $l_Q(k) + s_Q(k) + l_Q(r - k) = \frac{r^2 - 1}{12}$. -/
theorem IsWellFormed.plurigenusCorrection_compl {Q : ReidBasketPoint} (hQ : Q.IsWellFormed)
    {k : ℕ} (hkr : k ≤ Q.r) :
    Q.plurigenusCorrection k + Q.stepContribution k + Q.plurigenusCorrection (Q.r - k) =
      ((Q.r : ℚ) ^ 2 - 1) / 12 := by
  rcases eq_or_lt_of_le hkr with rfl | hlt
  · simp [hQ.plurigenusCorrection_self]
  · rw [← hQ.plurigenusCorrection_self, Q.plurigenusCorrection_def, Q.plurigenusCorrection_def,
      Q.plurigenusCorrection_def]
    let m : ℕ := Q.r - 1 - k
    have hm_def : Q.r = (k + 1) + m := by omega
    rw [show Q.r - k = m + 1 by omega]
    conv_rhs => rw [hm_def, Finset.sum_range_add, Finset.sum_range_succ]
    rw [Finset.sum_range_succ', Q.stepContribution_zero, add_zero]
    have hbij : ∑ x ∈ Finset.range m, Q.stepContribution (k + 1 + x) =
        ∑ y ∈ Finset.range m, Q.stepContribution (y + 1) := by
      refine Finset.sum_bij (fun x _ ↦ m - 1 - x)
        (fun x hx ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [Finset.mem_range] at hx₁ hx₂; omega)
        (fun y hy ↦ ⟨m - 1 - y, Finset.mem_range.mpr (by rw [Finset.mem_range] at hy; omega),
          by rw [Finset.mem_range] at hy; omega⟩)
        fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [show k + 1 + x = (k + 1 + m) - (m - 1 - x + 1) by omega, ← hm_def]
      exact hQ.stepContribution_sub_self (by omega) (by omega)
    rw [hbij]

/-- **Local Serre duality for Weil-divisor basket corrections**: for any well-formed basket point
$Q = (r, b)$ and any $i \in \mathbb{Z}$,
$c_Q(i) + c_Q(1 - i) = -\frac{r^2 - 1}{12 r} = -\frac{w_{\mathrm{BM}}(Q)}{12}$. -/
theorem IsWellFormed.weilCorrection_add_one_sub {Q : ReidBasketPoint} (hQ : Q.IsWellFormed)
    (i : ℤ) : Q.weilCorrection i + Q.weilCorrection (1 - i) = -Q.bmWeight / 12 := by
  have hr2 : 2 ≤ Q.r := hQ.two_le_r
  have hr_pos : (0 : ℤ) < (Q.r : ℤ) := by exact_mod_cast hQ.r_pos
  let u : ℕ := Q.localModNat i
  have hu_lt : u < Q.r := Q.localModNat_lt hQ.r_pos i
  have hi_mod : i % (Q.r : ℤ) = (u : ℤ) := by
    dsimp only [u]
    rw [localModNat_def, ite_eq_right_iff.mpr fun h ↦ absurd h hQ.r_pos.ne',
      Int.toNat_of_nonneg (Int.emod_nonneg i hr_pos.ne')]
  have hci : Q.weilCorrection i = Q.weilCorrection (u : ℤ) :=
    Q.weilCorrection_congr_emod (by
      rw [hi_mod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu_lt)])
  have hc1i : Q.weilCorrection (1 - i) = Q.weilCorrection (1 - (u : ℤ)) := by
    have hdiv : 1 - i = (1 - (u : ℤ)) + (-(i / (Q.r : ℤ))) * (Q.r : ℤ) := by
      have := Int.mul_ediv_add_emod i (Q.r : ℤ); linarith
    rw [hdiv, Q.weilCorrection_add_mul_r]
  rw [hci, hc1i]
  rcases eq_or_lt_of_le (Nat.zero_le u) with hu0 | hu_pos
  · rw [← hu0]; simp [weilCorrection_one_of_two_le hr2]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu_pos) with hu1 | hu2
    · rw [← hu1]; simp [weilCorrection_one_of_two_le hr2]
    · have h1u : Q.weilCorrection (1 - (u : ℤ)) = Q.weilCorrection ((Q.r + 1 - u : ℕ) : ℤ) := by
        rw [← Q.weilCorrection_add_mul_r (1 - (u : ℤ)) 1,
          show (1 - (u : ℤ)) + 1 * (Q.r : ℤ) = ((Q.r + 1 - u : ℕ) : ℤ) by omega]
      rw [h1u, Q.weilCorrection_nat_of_lt hu_lt, Q.weilCorrection_nat_of_lt (by omega),
        show Q.r + 1 - u = (Q.r - u) + 1 by omega, Q.plurigenusCorrection_succ,
        hQ.stepContribution_sub_self (by omega) hu_lt, bmWeight_def,
        show ((Q.r - u + 1 : ℕ) : ℚ) = (Q.r : ℚ) - (u : ℚ) + 1 by
          rw [Nat.cast_add, Nat.cast_sub hu_lt.le, Nat.cast_one]]
      have hcompl := hQ.plurigenusCorrection_compl hu_lt.le
      have hr_ne : (Q.r : ℚ) ≠ 0 := by exact_mod_cast hQ.r_pos.ne'
      have hlin : -((u : ℚ) * ((Q.r : ℚ) ^ 2 - 1)) / (12 * (Q.r : ℚ)) +
          (-(((Q.r : ℚ) - (u : ℚ) + 1) * ((Q.r : ℚ) ^ 2 - 1)) / (12 * (Q.r : ℚ))) +
          ((Q.r : ℚ) ^ 2 - 1) / 12 = -(((Q.r : ℚ) ^ 2 - 1) / (Q.r : ℚ)) / 12 := by
        field_simp [hr_ne]; ring
      linarith

/-- **Universal subgroup torsion-sum identity**: for any well-formed basket point $Q = (r, b)$ and
any factorization $r = n m$ with $n \ge 2$ and $m \ge 1$, summing $c_Q(u m)$ over
$1 \le u \le n - 1$ gives $-\frac{r(n^2 - 1)}{24 n}$ independently of $b$. -/
theorem IsWellFormed.sum_weilCorrection_torsion {Q : ReidBasketPoint} (hQ : Q.IsWellFormed)
    {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hr : Q.r = n * m) :
    ∑ u ∈ Finset.Ico 1 n, Q.weilCorrection ((u * m : ℕ) : ℤ) =
      -(Q.r : ℚ) * ((n : ℚ) ^ 2 - 1) / (24 * (n : ℚ)) := by
  have hcop_n : Nat.Coprime n Q.b := Nat.Coprime.coprime_dvd_left ⟨m, hr⟩ hQ.coprime_r_b
  let Q' : ReidBasketPoint := ⟨n, Q.b % n⟩
  have hQ' : Q'.IsWellFormed := by
    rw [isWellFormed_iff]; refine ⟨hn, ?_, Nat.mod_lt _ (by omega), ?_⟩
    · change 1 ≤ Q.b % n; by_contra h0
      have hdvd : n ∣ Q.b := Nat.dvd_of_mod_eq_zero (by omega)
      have hn1 : n = 1 := Nat.dvd_one.mp (hcop_n.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd); omega
    · have hdiv_b := (Nat.div_add_mod Q.b n).symm; have hc := hcop_n
      rw [hdiv_b, mul_comm n (Q.b / n), add_comm, Nat.coprime_add_mul_right_right] at hc; exact hc
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hstep_scale : ∀ u : ℕ, Q.stepContribution (u * m) = (m : ℚ) * Q'.stepContribution u := by
    intro u; rw [Q.stepContribution_def, Q'.stepContribution_def]; simp only [Q', hr]
    have hmul_mod : (u * m * Q.b) % (n * m) = m * ((u * (Q.b % n)) % n) := by
      rw [show u * m * Q.b = m * (u * Q.b) by ring, show n * m = m * n by ring,
        Nat.mul_mod_mul_left]; congr 1
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
      rw [← Nat.mul_mod]
    rw [hmul_mod]; push_cast; field_simp [hm_ne, hn_ne]
  have hsplit_ico : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsum_step : ∑ u ∈ Finset.Ico 1 n, Q.stepContribution (u * m) =
      (m : ℚ) * ((n : ℚ) ^ 2 - 1) / 12 := by
    have hico : ∑ u ∈ Finset.Ico 1 n, Q.stepContribution (u * m) =
        ∑ u ∈ Finset.range n, (m : ℚ) * Q'.stepContribution u := by
      rw [Finset.range_eq_Ico, hsplit_ico, Finset.sum_insert (by simp), Q'.stepContribution_zero,
        mul_zero, zero_add]
      exact Finset.sum_congr rfl fun u _ ↦ hstep_scale u
    rw [hico, ← Finset.mul_sum, ← Q'.plurigenusCorrection_def, hQ'.plurigenusCorrection_self]; ring
  have hrev_pluri : ∑ u ∈ Finset.Ico 1 n, Q.plurigenusCorrection (Q.r - u * m) =
      ∑ u ∈ Finset.Ico 1 n, Q.plurigenusCorrection (u * m) := by
    refine Finset.sum_bij (fun u _ ↦ n - u)
      (fun u hu ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hu; omega))
      (fun u₁ hu₁ u₂ hu₂ heq ↦ by rw [Finset.mem_Ico] at hu₁ hu₂; omega)
      (fun v hv ↦ ⟨n - v, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hv; omega),
        by rw [Finset.mem_Ico] at hv; omega⟩)
      fun u hu ↦ ?_
    rw [Finset.mem_Ico] at hu; congr 1; rw [hr, Nat.sub_mul]
  have hsum_pluri : 2 * ∑ u ∈ Finset.Ico 1 n, Q.plurigenusCorrection (u * m) =
      ((n : ℚ) - 1) * (((Q.r : ℚ) ^ 2 - 1) / 12) - (m : ℚ) * ((n : ℚ) ^ 2 - 1) / 12 := by
    have h2 : 2 * ∑ u ∈ Finset.Ico 1 n, Q.plurigenusCorrection (u * m) =
        ∑ u ∈ Finset.Ico 1 n,
          (Q.plurigenusCorrection (u * m) + Q.plurigenusCorrection (Q.r - u * m)) := by
      rw [Finset.sum_add_distrib, hrev_pluri, two_mul]
    rw [h2, ← hsum_step]
    have hterm : ∀ u ∈ Finset.Ico 1 n,
        Q.plurigenusCorrection (u * m) + Q.plurigenusCorrection (Q.r - u * m) =
          ((Q.r : ℚ) ^ 2 - 1) / 12 - Q.stepContribution (u * m) := fun u hu ↦ by
      rw [Finset.mem_Ico] at hu
      linarith [hQ.plurigenusCorrection_compl (hr ▸ Nat.mul_le_mul_right m hu.2.le)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsum_lin : ∑ u ∈ Finset.Ico 1 n, (u : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [← (sum_range_natCast_and_quad n).1, Finset.range_eq_Ico, hsplit_ico,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have hexpand : ∑ u ∈ Finset.Ico 1 n, Q.weilCorrection ((u * m : ℕ) : ℤ) =
      -(m : ℚ) * (((Q.r : ℚ) ^ 2 - 1) / (12 * (Q.r : ℚ))) * (∑ u ∈ Finset.Ico 1 n, (u : ℚ)) +
        ∑ u ∈ Finset.Ico 1 n, Q.plurigenusCorrection (u * m) := by
    have hcongr : ∀ u ∈ Finset.Ico 1 n, Q.weilCorrection ((u * m : ℕ) : ℤ) =
        -(m : ℚ) * (((Q.r : ℚ) ^ 2 - 1) / (12 * (Q.r : ℚ))) * (u : ℚ) +
          Q.plurigenusCorrection (u * m) := fun u hu ↦ by
      rw [Finset.mem_Ico] at hu
      rw [Q.weilCorrection_nat_of_lt (hr ▸ Nat.mul_lt_mul_of_pos_right hu.2 hm)]; push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hr_cast : (Q.r : ℚ) = (n : ℚ) * (m : ℚ) := by exact_mod_cast hr
  have hpluri_eq : ∑ u ∈ Finset.Ico 1 n, Q.plurigenusCorrection (u * m) =
      (((n : ℚ) - 1) * (((Q.r : ℚ) ^ 2 - 1) / 12) - (m : ℚ) * ((n : ℚ) ^ 2 - 1) / 12) / 2 := by
    linarith [hsum_pluri]
  rw [hexpand, hsum_lin, hpluri_eq, hr_cast]; field_simp [hn_ne, hm_ne]; ring

/-- For any well-formed basket point $Q = (2 m, b)$ of even index, $c_Q(m) = -\frac{m}{8}$
independently of $b$. -/
theorem IsWellFormed.weilCorrection_half {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) {m : ℕ}
    (hm : 1 ≤ m) (hr : Q.r = 2 * m) : Q.weilCorrection (m : ℤ) = -(m : ℚ) / 8 := by
  have h := hQ.sum_weilCorrection_torsion (by decide : 2 ≤ 2) hm hr
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, Nat.one_mul, hr] at h
  push_cast at h; linarith

/-- For any well-formed basket point $Q = (2 m, b)$ of even index,
$c_Q(m + 1) = -\frac{m^2 - 1}{24 m}$ independently of $b$. -/
theorem IsWellFormed.weilCorrection_half_add_one {Q : ReidBasketPoint} (hQ : Q.IsWellFormed)
    {m : ℕ} (hm : 1 ≤ m) (hr : Q.r = 2 * m) :
    Q.weilCorrection ((m + 1 : ℕ) : ℤ) = -((m : ℚ) ^ 2 - 1) / (24 * (m : ℚ)) := by
  have hserre := hQ.weilCorrection_add_one_sub (m : ℤ)
  have h1m : Q.weilCorrection (1 - (m : ℤ)) = Q.weilCorrection ((m + 1 : ℕ) : ℤ) := by
    have hshift := (Q.weilCorrection_add_mul_r (1 - (m : ℤ)) 1).symm
    rwa [show 1 - (m : ℤ) + 1 * (Q.r : ℤ) = ((m + 1 : ℕ) : ℤ) by omega] at hshift
  rw [h1m, hQ.weilCorrection_half hm hr, bmWeight_def, hr,
    show ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) by push_cast; ring] at hserre
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hgoal : Q.weilCorrection ((m + 1 : ℕ) : ℤ) =
      -(((2 * (m : ℚ)) ^ 2 - 1) / (2 * (m : ℚ))) / 12 + (m : ℚ) / 8 := by linarith
  rw [hgoal]; field_simp [hm_ne]; ring

/-- **Weight conjugation symmetry**: for any well-formed basket point $Q = (r, b)$ and any
$i \in \mathbb{Z}$, replacing $b$ by $r - b$ preserves $s_Q(j)$ and hence $c_Q(i)$. -/
theorem IsWellFormed.weilCorrection_sub_b {Q : ReidBasketPoint} (hQ : Q.IsWellFormed) (i : ℤ) :
    (ReidBasketPoint.mk Q.r (Q.r - Q.b)).weilCorrection i = Q.weilCorrection i := by
  have hbr : Q.b < Q.r := hQ.b_lt_r
  have hstep : ∀ j : ℕ, (ReidBasketPoint.mk Q.r (Q.r - Q.b)).stepContribution j =
      Q.stepContribution j := fun j ↦ by
    by_cases hj : (j * Q.b) % Q.r = 0
    · have hdvd : Q.r ∣ j * (Q.r - Q.b) := by
        rcases Nat.dvd_of_mod_eq_zero hj with ⟨c, hc⟩
        have hsum : j * (Q.r - Q.b) + Q.r * c = Q.r * j := by
          calc j * (Q.r - Q.b) + Q.r * c = j * (Q.r - Q.b) + j * Q.b := by rw [← hc]
            _ = j * Q.r := by rw [← Nat.mul_add, Nat.sub_add_cancel hbr.le]
            _ = Q.r * j := Nat.mul_comm _ _
        have hc_le : c ≤ j := by
          by_contra hlt
          have := Nat.mul_le_mul_left Q.r (show j + 1 ≤ c by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        refine ⟨j - c, ?_⟩
        have : Q.r * (j - c) + Q.r * c = Q.r * j := by rw [← Nat.mul_add, Nat.sub_add_cancel hc_le]
        omega
      rw [stepContribution_def, stepContribution_def]; simp [hj, Nat.mod_eq_zero_of_dvd hdvd]
    · have hj_pos : 0 < j := by by_contra hj0; simp [show j = 0 by omega] at hj
      have hlt : (j * Q.b) % Q.r < Q.r := Nat.mod_lt _ hQ.r_pos
      have hmod : (j * (Q.r - Q.b)) % Q.r = Q.r - (j * Q.b) % Q.r := by
        have hsum : j * (Q.r - Q.b) + j * Q.b = Q.r * j := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hbr.le, Nat.mul_comm]
        have hdiv := (Nat.div_add_mod (j * Q.b) Q.r).symm
        have hq_lt : (j * Q.b) / Q.r < j := by
          by_contra hge
          have h1 : j * Q.b < Q.r * j :=
            Nat.mul_comm Q.r j ▸ Nat.mul_lt_mul_of_pos_left hbr hj_pos
          have h2 := Nat.mul_le_mul_left Q.r (show j ≤ (j * Q.b) / Q.r by omega)
          have h3 := Nat.mul_div_le (j * Q.b) Q.r; omega
        have heq : j * (Q.r - Q.b) =
            Q.r * (j - 1 - (j * Q.b) / Q.r) + (Q.r - (j * Q.b) % Q.r) := by
          have hr1 : Q.r * (j - 1 - (j * Q.b) / Q.r) + Q.r * ((j * Q.b) / Q.r) + Q.r * 1 =
              Q.r * j := by rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
          omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [stepContribution_def, stepContribution_def]
      dsimp only; rw [hmod, Nat.cast_sub hlt.le]; ring
  have hpluri : ∀ m : ℕ, (ReidBasketPoint.mk Q.r (Q.r - Q.b)).plurigenusCorrection m =
      Q.plurigenusCorrection m := fun m ↦ by
    rw [plurigenusCorrection_def, plurigenusCorrection_def]
    exact Finset.sum_congr rfl fun j _ ↦ hstep j
  simp only [weilCorrection_def, localModNat_def, hpluri]

end ReidBasketPoint

end WeilCorrectionsAndDuality

section GorensteinCanonicalVolume

/-- Reid's orbifold Riemann–Roch canonical Euler characteristic
$\chi_{\mathrm{orb}}(\chi_{\mathcal{O}}, K^3, \mathcal{B}, m) =
\frac{m(m - 1)(2 m - 1)}{12} K^3 - (2 m - 1)\chi_{\mathcal{O}} + \sum_{Q \in \mathcal{B}} l_Q(m)$.
-/
def reidOrbifoldEulerChar (chiO : ℤ) (kx3 : ℚ) (basket : List ReidBasketPoint) (m : ℕ) : ℚ :=
  (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 12 * kx3 -
    (2 * (m : ℚ) - 1) * (chiO : ℚ) + ReidBasketPoint.basketCorrection basket m

/-- Definitional unfolding of `reidOrbifoldEulerChar`. -/
lemma reidOrbifoldEulerChar_def (chiO : ℤ) (kx3 : ℚ) (basket : List ReidBasketPoint) (m : ℕ) :
    reidOrbifoldEulerChar chiO kx3 basket m =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 12 * kx3 -
        (2 * (m : ℚ) - 1) * (chiO : ℚ) + ReidBasketPoint.basketCorrection basket m := rfl

/-- At $m = 1$, Reid's orbifold Riemann–Roch formula recovers Serre duality
$\chi_{\mathrm{orb}}(\chi_{\mathcal{O}}, K^3, \mathcal{B}, 1) = -\chi_{\mathcal{O}}$. -/
@[simp, grind =]
lemma reidOrbifoldEulerChar_one (chiO : ℤ) (kx3 : ℚ) (basket : List ReidBasketPoint) :
    reidOrbifoldEulerChar chiO kx3 basket 1 = -(chiO : ℚ) := by
  rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_one]; push_cast; ring

/-- Evaluating Reid's bigenus formula at $m = 2$ expresses $K^3$ in terms of
$\chi_{\mathrm{orb}}(2)$, $\chi_{\mathcal{O}}$, and the bigenus basket correction:
$K^3 = 2\chi_{\mathrm{orb}}(2) + 6\chi_{\mathcal{O}} - 2 \sum_{Q \in \mathcal{B}} l_Q(2)$. -/
lemma kx3_eq_of_reidOrbifoldEulerChar_two (chiO : ℤ) (kx3 : ℚ) (basket : List ReidBasketPoint) :
    kx3 = 2 * reidOrbifoldEulerChar chiO kx3 basket 2 + 6 * (chiO : ℚ) -
      2 * ReidBasketPoint.basketCorrection basket 2 := by
  rw [reidOrbifoldEulerChar_def]; push_cast; ring

/-- Predicate asserting that an invariant triple $(\chi_{\mathcal{O}}, K^3, \mathcal{B})$ and
plurigenus sequence $P : \mathbb{N} \to \mathbb{N}$ satisfy Reid's minimal terminal general-type
plurigenus law: positive canonical volume $K^3 > 0$, well-formedness of every basket point
$Q \in \mathcal{B}$, and $P(m) = \chi_{\mathrm{orb}}(\chi_{\mathcal{O}}, K^3, \mathcal{B}, m)$
for all $m \ge 2$. -/
def IsMinimalTerminalPlurigenus (chiO : ℤ) (kx3 : ℚ) (basket : List ReidBasketPoint)
    (plurigenera : ℕ → ℕ) : Prop :=
  0 < kx3 ∧ (∀ Q ∈ basket, Q.IsWellFormed) ∧
    ∀ m : ℕ, 2 ≤ m → (plurigenera m : ℚ) = reidOrbifoldEulerChar chiO kx3 basket m

/-- Characterization of `IsMinimalTerminalPlurigenus` by positive volume, well-formed basket points,
and Reid's plurigenus identity for all $m \ge 2$. -/
@[grind =]
lemma isMinimalTerminalPlurigenus_iff (chiO : ℤ) (kx3 : ℚ) (basket : List ReidBasketPoint)
    (plurigenera : ℕ → ℕ) :
    IsMinimalTerminalPlurigenus chiO kx3 basket plurigenera ↔
      0 < kx3 ∧ (∀ Q ∈ basket, Q.IsWellFormed) ∧
        ∀ m : ℕ, 2 ≤ m → (plurigenera m : ℚ) = reidOrbifoldEulerChar chiO kx3 basket m :=
  Iff.rfl

namespace IsMinimalTerminalPlurigenus

/-- **Gorenstein even-integer canonical volume theorem**: if a minimal terminal plurigenus
realization has empty Reid basket (`basket = []`, the Gorenstein case), then $K^3 = 2 k$ for some
integer $k \ge 1$. -/
theorem exists_even_kx3_of_basket_nil {chiO : ℤ} {kx3 : ℚ} {basket : List ReidBasketPoint}
    {plurigenera : ℕ → ℕ} (hX : IsMinimalTerminalPlurigenus chiO kx3 basket plurigenera)
    (hb : basket = []) :
    ∃ k : ℕ, 1 ≤ k ∧ kx3 = 2 * (k : ℚ) := by
  rcases hX with ⟨hkx_pos, _, hpluri⟩
  have hP2 := (hpluri 2 (le_refl 2)).symm
  have hkx := kx3_eq_of_reidOrbifoldEulerChar_two chiO kx3 basket
  subst hb; rw [ReidBasketPoint.basketCorrection_nil, hP2] at hkx
  let z : ℤ := (plurigenera 2 : ℤ) + 3 * chiO
  have hkx_z : kx3 = 2 * (z : ℚ) := by rw [hkx]; push_cast [z]; ring
  have hz_pos : 0 < z := by
    have hq : 0 < 2 * (z : ℚ) := hkx_z ▸ hkx_pos
    exact_mod_cast (by linarith : 0 < (z : ℚ))
  refine ⟨z.toNat, by omega, ?_⟩
  have hcast : ((z.toNat : ℤ) : ℚ) = (z : ℚ) := by rw [Int.toNat_of_nonneg (by omega)]
  simpa using hkx_z.trans (by rw [← hcast]; norm_cast)

/-- Every Gorenstein minimal terminal plurigenus realization (`basket = []`) satisfies
$K^3 \ge 2$. -/
theorem two_le_kx3_of_basket_nil {chiO : ℤ} {kx3 : ℚ} {basket : List ReidBasketPoint}
    {plurigenera : ℕ → ℕ} (hX : IsMinimalTerminalPlurigenus chiO kx3 basket plurigenera)
    (hb : basket = []) :
    2 ≤ kx3 := by
  obtain ⟨k, hk1, hkx⟩ := hX.exists_even_kx3_of_basket_nil hb
  have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
  linarith

/-- Any minimal terminal plurigenus realization with canonical volume $K^3 < 2$ necessarily carries
a non-empty Reid basket (`basket ≠ []`). -/
theorem basket_ne_nil_of_kx3_lt_two {chiO : ℤ} {kx3 : ℚ} {basket : List ReidBasketPoint}
    {plurigenera : ℕ → ℕ} (hX : IsMinimalTerminalPlurigenus chiO kx3 basket plurigenera)
    (hlt : kx3 < 2) :
    basket ≠ [] :=
  fun hb ↦ not_le_of_gt hlt (hX.two_le_kx3_of_basket_nil hb)

/-- Any minimal terminal plurigenus realization with $K^3 < 2$ contains at least one well-formed
non-Gorenstein terminal basket point $Q \in \mathcal{B}$. -/
theorem exists_mem_basket_of_kx3_lt_two {chiO : ℤ} {kx3 : ℚ} {basket : List ReidBasketPoint}
    {plurigenera : ℕ → ℕ} (hX : IsMinimalTerminalPlurigenus chiO kx3 basket plurigenera)
    (hlt : kx3 < 2) :
    ∃ Q ∈ basket, Q.IsWellFormed := by
  obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil basket (hX.basket_ne_nil_of_kx3_lt_two hlt)
  exact ⟨Q, hQ, hX.2.1 Q hQ⟩

end IsMinimalTerminalPlurigenus

private lemma exists_gorenstein_plurigenera_of_step {chiO : ℤ} {kx3 : ℚ} (hkx : 0 < kx3)
    (P₂ : ℕ) (hbase : reidOrbifoldEulerChar chiO kx3 [] 2 = (P₂ : ℚ)) (step : ℕ → ℕ)
    (hstep : ∀ k : ℕ, reidOrbifoldEulerChar chiO kx3 [] (k + 1) =
      reidOrbifoldEulerChar chiO kx3 [] k + (step k : ℚ)) :
    ∃ P : ℕ → ℕ, IsMinimalTerminalPlurigenus chiO kx3 [] P := by
  have hex : ∀ m : ℕ, ∃ P : ℕ,
      (if 2 ≤ m then reidOrbifoldEulerChar chiO kx3 [] m else 0) = (P : ℚ) := fun m ↦ by
    by_cases hm : 2 ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      induction m, hm using Nat.le_induction with
      | base => exact ⟨P₂, hbase⟩
      | succ k _ ih =>
        obtain ⟨P, hP⟩ := ih
        exact ⟨P + step k, by rw [hstep k, hP]; push_cast; ring⟩
    · exact ⟨0, by simp [hm]⟩
  choose P hP using hex
  refine ⟨P, hkx, by simp, fun m hm ↦ ?_⟩
  have hm' := hP m
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hm'
  exact hm'.symm

/-- Concrete Gorenstein realization at minimal even volume $K^3 = 2$ ($\chi_{\mathcal{O}} = -3$,
$\mathcal{B} = []$), matching the extremal weighted hypersurface
$X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$. -/
theorem exists_isMinimalTerminalPlurigenus_gorenstein_two :
    ∃ P : ℕ → ℕ, IsMinimalTerminalPlurigenus (-3) 2 [] P :=
  exists_gorenstein_plurigenera_of_step (by norm_num) 10
    (by rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_nil]; norm_num)
    (fun k ↦ k ^ 2 + 6) fun k ↦ by
      simp only [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_nil]; push_cast; ring

/-- Concrete Gorenstein realization at canonical volume $K^3 = 6$ ($\chi_{\mathcal{O}} = -4$,
$\mathcal{B} = []$), matching the smooth sextic threefold $X_6 \subset \mathbb{P}^4$. -/
theorem exists_isMinimalTerminalPlurigenus_gorenstein_six :
    ∃ P : ℕ → ℕ, IsMinimalTerminalPlurigenus (-4) 6 [] P :=
  exists_gorenstein_plurigenera_of_step (by norm_num) 15
    (by rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_nil]; norm_num)
    (fun k ↦ 3 * k ^ 2 + 8) fun k ↦ by
      simp only [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_nil]; push_cast; ring

/-- Concrete non-Gorenstein realization with $K^3 = 1 < 2$ ($\chi_{\mathcal{O}} = -1$ and six
index-$2$ basket points $\frac{1}{2}(1, -1, 1)$), matching Iano-Fletcher's complete intersection
$X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$. -/
theorem exists_isMinimalTerminalPlurigenus_nonGorenstein_one :
    ∃ P : ℕ → ℕ, IsMinimalTerminalPlurigenus (-1) 1 (List.replicate 6 ⟨2, 1⟩) P := by
  have hex : ∀ m : ℕ, ∃ P : ℕ,
      (if 2 ≤ m then reidOrbifoldEulerChar (-1) 1 (List.replicate 6 ⟨2, 1⟩) m else 0) =
        (P : ℚ) := fun m ↦ by
    by_cases hm : 2 ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨5, ?_⟩
        rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_def, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul, ReidBasketPoint.plurigenusCorrection_two]
        norm_num
      | succ k _ ih =>
        obtain ⟨P, hP⟩ := ih
        have hdiff : reidOrbifoldEulerChar (-1) 1 (List.replicate 6 ⟨2, 1⟩) (k + 1) =
            reidOrbifoldEulerChar (-1) 1 (List.replicate 6 ⟨2, 1⟩) k +
              ((k : ℚ) ^ 2 / 2 + 2 + 6 * (ReidBasketPoint.mk 2 1).stepContribution k) := by
          simp only [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_def,
            List.map_replicate, List.sum_replicate, nsmul_eq_mul,
            ReidBasketPoint.plurigenusCorrection_succ]
          push_cast; ring
        rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
        · refine ⟨P + (2 * q ^ 2 + 2), ?_⟩
          have hrem : (ReidBasketPoint.mk 2 1).stepContribution (2 * q) = 0 := by
            rw [ReidBasketPoint.stepContribution_def]; simp
          rw [hdiff, hP, hrem]; push_cast; ring
        · refine ⟨P + (2 * q ^ 2 + 2 * q + 4), ?_⟩
          have hrem : (ReidBasketPoint.mk 2 1).stepContribution (2 * q + 1) = 1 / 4 := by
            rw [ReidBasketPoint.stepContribution_def]
            have hmod : (2 * q + 1) * 1 % 2 = 1 := by omega
            simp only [hmod]; norm_num
          rw [hdiff, hP, hrem]; push_cast; ring
    · exact ⟨0, by simp [hm]⟩
  choose P hP using hex
  refine ⟨P, by norm_num, fun Q hQ ↦ ?_, fun m hm ↦ ?_⟩
  · rcases List.mem_replicate.mp hQ with ⟨_, rfl⟩
    rw [ReidBasketPoint.isWellFormed_iff]; decide
  · have hm' := hP m
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hm'
    exact hm'.symm

/-- Non-tautology witness: odd canonical volume $K^3 = 1$ with empty Gorenstein basket `[]` admits
no integer plurigenus sequence satisfying `IsMinimalTerminalPlurigenus`. -/
theorem not_isMinimalTerminalPlurigenus_odd_gorenstein (chiO : ℤ) (P : ℕ → ℕ) :
    ¬ IsMinimalTerminalPlurigenus chiO 1 [] P :=
  fun h ↦ by have hge := h.two_le_kx3_of_basket_nil rfl; norm_num at hge

end GorensteinCanonicalVolume

end AlgebraicGeometry
