module

public import PaperLib.NumberTheory.Farey.Neighbors

/-!
# Subinterval Farey Counting Functions and Quadratic Lower Bounds

This module defines the closed subinterval slice $\mathcal{F}(Q; I)$, the half-open and closed
subinterval Farey counting functions $N_I(Q)$ and $\overline{N}_I(Q)$, the quadratic constant
$c_1(L) = \min(L / 64, L^2 / 784)$, unimodular linear combinations $x_{r_0, r_1}(m, n)$, and the
primitive unimodular sector sets $\mathcal{W}_Q(r_0, r_1)$, and proves unconditional quadratic lower
bounds on $N_I(Q)$ and $\overline{N}_I(Q)$ for every subset $I \subseteq \mathbb{R}$ containing a
nondegenerate subinterval $(\alpha, \beta) \subseteq [0, 1]$.

## Main declarations

- `Rat.fareySlice`, `Rat.fareySubintervalCount`, `Rat.fareyClosedSubintervalCount`,
  `Real.fareySubintervalConst`, `Rat.unimodularComb`, `Rat.unimodularSectorFinset`
- `Rat.reducedPair_unimodularComb`, `Rat.unimodularComb_num`, `Rat.unimodularComb_den`,
  `Rat.lt_unimodularComb`, `Rat.unimodularComb_lt`, `Rat.injOn_unimodularComb`,
  `Rat.unimodularSectorFinset_subset_fareyHalfOpenFinset`,
  `Rat.mul_le_card_unimodularSectorFinset`, `Rat.IsConsecutiveFarey.card_unimodularSectorFinset`
- `Rat.fareySubintervalCount_le_fareyClosedSubintervalCount`,
  `Rat.fareyClosedSubintervalCount_eq_fareySubintervalCount_of_forall_lt_one`,
  `Real.fareySubintervalConst_pos`,
  `Rat.length_div_mul_sq_le_fareySubintervalCount_Ioo`,
  `Rat.fareySubintervalConst_mul_sq_le_fareySubintervalCount`,
  `Rat.fareySubintervalConst_mul_sq_le_fareyClosedSubintervalCount`,
  `Rat.fareySubintervalConst_mul_sq_le_fareySubintervalCount_Ico`,
  `Rat.fareySubintervalConst_mul_sq_le_fareyClosedSubintervalCount_Icc`
-/

@[expose] public section

namespace Rat

/-! ### Subinterval Slices, Counting Functions, and Unimodular Sectors -/

/-- Closed subinterval slice $\mathcal{F}(Q; I) = \{r \in \mathcal{F}(Q) : (r : \mathbb{R}) \in I\}$
of the closed Farey set of order $Q \in \mathbb{N}$. -/
noncomputable def fareySlice (Q : ℕ) (I : Set ℝ) : Finset ℚ := by
  classical
  exact (fareyFinset Q).filter fun (r : ℚ) ↦ (r : ℝ) ∈ I

/-- Definitional unfolding of `Rat.fareySlice`. -/
lemma fareySlice_def (Q : ℕ) (I : Set ℝ) :
    fareySlice Q I = (by classical exact (fareyFinset Q).filter fun (r : ℚ) ↦ (r : ℝ) ∈ I) :=
  rfl

/-- Membership characterization for `Rat.fareySlice`. -/
@[simp, grind =]
lemma mem_fareySlice {Q : ℕ} {I : Set ℝ} {r : ℚ} :
    r ∈ fareySlice Q I ↔ r ∈ fareyFinset Q ∧ (r : ℝ) ∈ I := by
  classical
  change r ∈ (fareyFinset Q).filter (fun (s : ℚ) ↦ (s : ℝ) ∈ I) ↔ _
  exact Finset.mem_filter

/-- At order $Q = 0$, `Rat.fareySlice` is empty. -/
@[simp, grind =]
lemma fareySlice_zero (I : Set ℝ) : fareySlice 0 I = ∅ := by ext r; simp

/-- Over the empty set $\emptyset \subseteq \mathbb{R}$, `Rat.fareySlice` is empty. -/
@[simp, grind =]
lemma fareySlice_empty (Q : ℕ) : fareySlice Q ∅ = ∅ := by ext r; simp

/-- `Rat.fareySlice Q` is monotone in the subset $I \subseteq \mathbb{R}$. -/
lemma fareySlice_mono (Q : ℕ) : Monotone (fareySlice Q) := by
  intro _ _ hI _ hr; rw [mem_fareySlice] at hr ⊢; exact ⟨hr.1, hI hr.2⟩

/-- `Rat.fareySlice · I` is monotone in the Farey order $Q \in \mathbb{N}$. -/
lemma fareySlice_mono_order (I : Set ℝ) : Monotone (fun Q ↦ fareySlice Q I) := by
  intro _ _ hQ _ hr; rw [mem_fareySlice] at hr ⊢; exact ⟨fareyFinset_mono hQ hr.1, hr.2⟩

/-- Every element of `Rat.fareySlice Q I` belongs to `Rat.fareyFinset Q`. -/
lemma fareySlice_subset_fareyFinset (Q : ℕ) (I : Set ℝ) : fareySlice Q I ⊆ fareyFinset Q :=
  fun _ hr ↦ (mem_fareySlice.mp hr).1

/-- Every half-open slice `Rat.fareyHalfOpenSlice Q I` is contained in `Rat.fareySlice Q I`. -/
lemma fareyHalfOpenSlice_subset_fareySlice (Q : ℕ) (I : Set ℝ) :
    fareyHalfOpenSlice Q I ⊆ fareySlice Q I := fun _ hr ↦ by
  rcases mem_fareyHalfOpenSlice.mp hr with ⟨hrf, hrI⟩
  exact mem_fareySlice.mpr ⟨fareyHalfOpenFinset_subset_fareyFinset Q hrf, hrI⟩

/-- Whenever $I \subseteq (-\infty, 1)$, `Rat.fareySlice Q I` agrees with
`Rat.fareyHalfOpenSlice Q I`. -/
lemma fareySlice_eq_fareyHalfOpenSlice_of_forall_lt_one {Q : ℕ} {I : Set ℝ}
    (hI : ∀ x ∈ I, x < 1) : fareySlice Q I = fareyHalfOpenSlice Q I := by
  ext r
  simp only [mem_fareySlice, mem_fareyHalfOpenSlice, mem_fareyFinset, mem_fareyHalfOpenFinset]
  refine ⟨fun ⟨⟨⟨hr0, _⟩, hden⟩, hrI⟩ ↦ ⟨⟨⟨hr0, ?_⟩, hden⟩, hrI⟩,
    fun ⟨⟨⟨hr0, hr1⟩, hden⟩, hrI⟩ ↦ ⟨⟨⟨hr0, hr1.le⟩, hden⟩, hrI⟩⟩
  exact_mod_cast hI (r : ℝ) hrI

/-- Half-open subinterval Farey counting function $N_I(Q) = \#\mathcal{F}_{[0, 1)}(Q; I)$. -/
noncomputable def fareySubintervalCount (I : Set ℝ) (Q : ℕ) : ℕ :=
  (fareyHalfOpenSlice Q I).card

/-- Definitional unfolding of `Rat.fareySubintervalCount`. -/
lemma fareySubintervalCount_def (I : Set ℝ) (Q : ℕ) :
    fareySubintervalCount I Q = (fareyHalfOpenSlice Q I).card := rfl

/-- At order $Q = 0$, `Rat.fareySubintervalCount` vanishes. -/
@[simp, grind =]
lemma fareySubintervalCount_zero (I : Set ℝ) : fareySubintervalCount I 0 = 0 := by
  simp [fareySubintervalCount_def]

/-- Over the empty set $\emptyset \subseteq \mathbb{R}$, `Rat.fareySubintervalCount` vanishes. -/
@[simp, grind =]
lemma fareySubintervalCount_empty (Q : ℕ) : fareySubintervalCount ∅ Q = 0 := by
  simp [fareySubintervalCount_def]

/-- Over all of $\mathbb{R}$, `Rat.fareySubintervalCount` equals `Rat.fareyCard Q`. -/
@[simp, grind =]
lemma fareySubintervalCount_univ (Q : ℕ) : fareySubintervalCount Set.univ Q = fareyCard Q := by
  rw [fareySubintervalCount_def, fareyCard_def]
  congr 1; ext r; simp

/-- Monotonicity of `Rat.fareySubintervalCount` in the subset $I \subseteq \mathbb{R}$. -/
lemma fareySubintervalCount_mono_set {I J : Set ℝ} (h : I ⊆ J) (Q : ℕ) :
    fareySubintervalCount I Q ≤ fareySubintervalCount J Q :=
  Finset.card_le_card (fareyHalfOpenSlice_mono Q h)

/-- Monotonicity of `Rat.fareySubintervalCount` in the Farey order $Q \in \mathbb{N}$. -/
lemma fareySubintervalCount_mono_order (I : Set ℝ) : Monotone (fareySubintervalCount I) :=
  fun _ _ hQ ↦ Finset.card_le_card (fareyHalfOpenSlice_mono_order I hQ)

/-- Trivial upper bound $N_I(Q) \le N(Q)$ on `Rat.fareySubintervalCount`. -/
lemma fareySubintervalCount_le_fareyCard (I : Set ℝ) (Q : ℕ) :
    fareySubintervalCount I Q ≤ fareyCard Q :=
  Finset.card_le_card (fareyHalfOpenSlice_subset_fareyHalfOpenFinset Q I)

/-- Closed subinterval Farey counting function $\overline{N}_I(Q) = \#\mathcal{F}(Q; I)$. -/
noncomputable def fareyClosedSubintervalCount (I : Set ℝ) (Q : ℕ) : ℕ :=
  (fareySlice Q I).card

/-- Definitional unfolding of `Rat.fareyClosedSubintervalCount`. -/
lemma fareyClosedSubintervalCount_def (I : Set ℝ) (Q : ℕ) :
    fareyClosedSubintervalCount I Q = (fareySlice Q I).card := rfl

/-- At order $Q = 0$, `Rat.fareyClosedSubintervalCount` vanishes. -/
@[simp, grind =]
lemma fareyClosedSubintervalCount_zero (I : Set ℝ) : fareyClosedSubintervalCount I 0 = 0 := by
  simp [fareyClosedSubintervalCount_def]

/-- Over the empty set $\emptyset$, `Rat.fareyClosedSubintervalCount` vanishes. -/
@[simp, grind =]
lemma fareyClosedSubintervalCount_empty (Q : ℕ) : fareyClosedSubintervalCount ∅ Q = 0 := by
  simp [fareyClosedSubintervalCount_def]

/-- Over $\mathbb{R}$, `Rat.fareyClosedSubintervalCount` equals `(Rat.fareyFinset Q).card`. -/
@[simp, grind =]
lemma fareyClosedSubintervalCount_univ (Q : ℕ) :
    fareyClosedSubintervalCount Set.univ Q = (fareyFinset Q).card := by
  rw [fareyClosedSubintervalCount_def]
  congr 1; ext r; simp

/-- Monotonicity of `Rat.fareyClosedSubintervalCount` in the subset $I \subseteq \mathbb{R}$. -/
lemma fareyClosedSubintervalCount_mono_set {I J : Set ℝ} (h : I ⊆ J) (Q : ℕ) :
    fareyClosedSubintervalCount I Q ≤ fareyClosedSubintervalCount J Q :=
  Finset.card_le_card (fareySlice_mono Q h)

/-- Monotonicity of `Rat.fareyClosedSubintervalCount` in the Farey order $Q \in \mathbb{N}$. -/
lemma fareyClosedSubintervalCount_mono_order (I : Set ℝ) :
    Monotone (fareyClosedSubintervalCount I) :=
  fun _ _ hQ ↦ Finset.card_le_card (fareySlice_mono_order I hQ)

/-- Trivial upper bound $\overline{N}_I(Q) \le \#\mathcal{F}(Q)$. -/
lemma fareyClosedSubintervalCount_le_card_fareyFinset (I : Set ℝ) (Q : ℕ) :
    fareyClosedSubintervalCount I Q ≤ (fareyFinset Q).card :=
  Finset.card_le_card (fareySlice_subset_fareyFinset Q I)

end Rat

namespace Real

/-- Quadratic lower-bound constant $c_1(L) = \min(L / 64, L^2 / 784)$ for subinterval Farey counts
on intervals of length $L$. -/
noncomputable def fareySubintervalConst (L : ℝ) : ℝ :=
  min (L / 64) (L ^ 2 / 784)

/-- Definitional unfolding of `Real.fareySubintervalConst`. -/
lemma fareySubintervalConst_def (L : ℝ) :
    fareySubintervalConst L = min (L / 64) (L ^ 2 / 784) := rfl

/-- At length $L = 0$, `Real.fareySubintervalConst` vanishes. -/
@[simp, grind =]
lemma fareySubintervalConst_zero : fareySubintervalConst 0 = 0 := by
  simp [fareySubintervalConst_def]

/-- For every strictly positive length $L > 0$, `Real.fareySubintervalConst L > 0`. -/
theorem fareySubintervalConst_pos {L : ℝ} (hL : 0 < L) : 0 < fareySubintervalConst L := by
  rw [fareySubintervalConst_def]; exact lt_min (by positivity) (by positivity)

/-- For every nonnegative length $L \ge 0$, `0 ≤ Real.fareySubintervalConst L`. -/
lemma fareySubintervalConst_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ fareySubintervalConst L := by
  rw [fareySubintervalConst_def]; exact le_min (by positivity) (by positivity)

/-- Upper bound `Real.fareySubintervalConst L ≤ L / 64`. -/
lemma fareySubintervalConst_le_div_64 (L : ℝ) : fareySubintervalConst L ≤ L / 64 := by
  rw [fareySubintervalConst_def]; exact min_le_left _ _

/-- Upper bound `Real.fareySubintervalConst L ≤ L ^ 2 / 784`. -/
lemma fareySubintervalConst_le_sq_div_784 (L : ℝ) : fareySubintervalConst L ≤ L ^ 2 / 784 := by
  rw [fareySubintervalConst_def]; exact min_le_right _ _

end Real

namespace Rat

/-- Unimodular linear combination $x_{r_0, r_1}(m, n) = \frac{m p_0 + n p_1}{m q_0 + n q_1}$ of
the reduced numerators and denominators of $r_0, r_1 \in \mathbb{Q}$ with nonnegative integer
weights $m, n \in \mathbb{N}$ (returning $0$ when $m = n = 0$). -/
def unimodularComb (r₀ r₁ : ℚ) (m n : ℕ) : ℚ :=
  Int.pairToRat
    ((m : ℤ) * r₀.num + (n : ℤ) * r₁.num,
      (m : ℤ) * (r₀.den : ℤ) + (n : ℤ) * (r₁.den : ℤ))

/-- Definitional unfolding of `Rat.unimodularComb` in `ℚ`. -/
lemma unimodularComb_def (r₀ r₁ : ℚ) (m n : ℕ) :
    unimodularComb r₀ r₁ m n =
      ((m : ℚ) * (r₀.num : ℚ) + (n : ℚ) * (r₁.num : ℚ)) /
        ((m : ℚ) * (r₀.den : ℚ) + (n : ℚ) * (r₁.den : ℚ)) := by
  simp [unimodularComb, Int.pairToRat_def]

/-- At weights $(0, 0)$, `Rat.unimodularComb` vanishes. -/
@[simp, grind =]
lemma unimodularComb_zero_zero (r₀ r₁ : ℚ) : unimodularComb r₀ r₁ 0 0 = 0 := by
  simp [unimodularComb_def]

/-- At weights $(1, 0)$, `Rat.unimodularComb` evaluates to $r_0$. -/
@[simp, grind =]
lemma unimodularComb_one_zero (r₀ r₁ : ℚ) : unimodularComb r₀ r₁ 1 0 = r₀ := by
  simp [unimodularComb_def, Rat.num_div_den]

/-- At weights $(0, 1)$, `Rat.unimodularComb` evaluates to $r_1$. -/
@[simp, grind =]
lemma unimodularComb_zero_one (r₀ r₁ : ℚ) : unimodularComb r₀ r₁ 0 1 = r₁ := by
  simp [unimodularComb_def, Rat.num_div_den]

/-- At weights $(1, 1)$, `Rat.unimodularComb` evaluates to `Rat.mediant r₀ r₁`. -/
lemma unimodularComb_one_one (r₀ r₁ : ℚ) :
    unimodularComb r₀ r₁ 1 1 = mediant r₀ r₁ := by
  rw [unimodularComb_def, mediant_def]
  simp

/-- Primitive unimodular sector set $\mathcal{W}_Q(r_0, r_1)$ consisting of all
`Rat.unimodularComb r₀ r₁ m n` with $1 \le m \le \lfloor Q / (2 q_0) \rfloor$,
$1 \le n \le \lfloor Q / (2 q_1) \rfloor$, and $\gcd(m, n) = 1$. -/
def unimodularSectorFinset (Q : ℕ) (r₀ r₁ : ℚ) : Finset ℚ :=
  ((Finset.Icc 1 (Q / (2 * r₀.den)) ×ˢ Finset.Icc 1 (Q / (2 * r₁.den))).filter
    fun p ↦ Nat.Coprime p.1 p.2).image fun p ↦ unimodularComb r₀ r₁ p.1 p.2

/-- Definitional unfolding of `Rat.unimodularSectorFinset`. -/
lemma unimodularSectorFinset_def (Q : ℕ) (r₀ r₁ : ℚ) :
    unimodularSectorFinset Q r₀ r₁ =
      ((Finset.Icc 1 (Q / (2 * r₀.den)) ×ˢ Finset.Icc 1 (Q / (2 * r₁.den))).filter
        fun p ↦ Nat.Coprime p.1 p.2).image fun p ↦ unimodularComb r₀ r₁ p.1 p.2 := rfl

/-- Membership characterization for `Rat.unimodularSectorFinset`. -/
@[grind =]
lemma mem_unimodularSectorFinset {Q : ℕ} {r₀ r₁ x : ℚ} :
    x ∈ unimodularSectorFinset Q r₀ r₁ ↔
      ∃ m n : ℕ, 1 ≤ m ∧ m ≤ Q / (2 * r₀.den) ∧ 1 ≤ n ∧ n ≤ Q / (2 * r₁.den) ∧
        Nat.Coprime m n ∧ unimodularComb r₀ r₁ m n = x := by
  simp only [unimodularSectorFinset_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨m, n, ⟨⟨hm, hn⟩, hcop⟩, rfl⟩
    exact ⟨m, n, hm.1, hm.2, hn.1, hn.2, hcop, rfl⟩
  · rintro ⟨m, n, hm1, hm2, hn1, hn2, hcop, rfl⟩
    exact ⟨m, n, ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hcop⟩, rfl⟩

/-- At order $Q = 0$, `Rat.unimodularSectorFinset` is empty. -/
@[simp, grind =]
lemma unimodularSectorFinset_zero (r₀ r₁ : ℚ) : unimodularSectorFinset 0 r₀ r₁ = ∅ := by
  ext x; simp [mem_unimodularSectorFinset]

/-- Monotonicity of `Rat.unimodularSectorFinset` in the order $Q \in \mathbb{N}$. -/
lemma unimodularSectorFinset_mono {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) (r₀ r₁ : ℚ) :
    unimodularSectorFinset Q₁ r₀ r₁ ⊆ unimodularSectorFinset Q₂ r₀ r₁ := by
  intro x hx
  rcases mem_unimodularSectorFinset.mp hx with ⟨m, n, hm1, hm2, hn1, hn2, hcop, rfl⟩
  exact mem_unimodularSectorFinset.mpr
    ⟨m, n, hm1, hm2.trans (Nat.div_le_div_right hQ), hn1,
      hn2.trans (Nat.div_le_div_right hQ), hcop, rfl⟩

/-! ### Primitive Unimodular Sector Structure and Cardinality Lower Bound -/

private lemma det_of_areFareyNeighbors {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair) :
    r₁.num * (r₀.den : ℤ) - r₀.num * (r₁.den : ℤ) = 1 := by
  simpa [Int.areFareyNeighbors_iff, reducedPair_fst, reducedPair_snd] using h

private lemma unimodularComb_denom_pos {r₀ r₁ : ℚ} {m n : ℕ} (hmn : 1 ≤ m ∨ 1 ≤ n) :
    0 < (m : ℤ) * (r₀.den : ℤ) + (n : ℤ) * (r₁.den : ℤ) := by
  have h0 : (0 : ℤ) < (r₀.den : ℤ) := Int.natCast_pos.mpr r₀.pos
  have h1 : (0 : ℤ) < (r₁.den : ℤ) := Int.natCast_pos.mpr r₁.pos
  rcases hmn with hm | hn <;> nlinarith

private lemma unimodularComb_linear_id {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair) (m n : ℕ) :
    let P : ℤ := (m : ℤ) * r₀.num + (n : ℤ) * r₁.num
    let D : ℤ := (m : ℤ) * (r₀.den : ℤ) + (n : ℤ) * (r₁.den : ℤ)
    r₁.num * D - (r₁.den : ℤ) * P = m ∧ (r₀.den : ℤ) * P - r₀.num * D = n := by
  have hdet := det_of_areFareyNeighbors h
  exact ⟨by linear_combination (m : ℤ) * hdet, by linear_combination (n : ℤ) * hdet⟩

/-- For Farey neighbors $r_0, r_1 \in \mathbb{Q}$ and coprime weights $\gcd(m, n) = 1$,
`Rat.unimodularComb r₀ r₁ m n` has canonical reduced pair
$(m r_0.\mathrm{num} + n r_1.\mathrm{num},\, m r_0.\mathrm{den} + n r_1.\mathrm{den})$. -/
theorem reducedPair_unimodularComb {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair) {m n : ℕ} (hcop : Nat.Coprime m n) :
    (unimodularComb r₀ r₁ m n).reducedPair =
      ((m : ℤ) * r₀.num + (n : ℤ) * r₁.num,
        (m : ℤ) * (r₀.den : ℤ) + (n : ℤ) * (r₁.den : ℤ)) := by
  have hmn : 1 ≤ m ∨ 1 ≤ n := by
    by_contra hnone
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    simp [hm0, hn0] at hcop
  have hD : 0 < (m : ℤ) * (r₀.den : ℤ) + (n : ℤ) * (r₁.den : ℤ) :=
    unimodularComb_denom_pos hmn
  have hcopZ : IsCoprime (m : ℤ) (n : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hcop)
  rcases hcopZ with ⟨u, v, huv⟩
  rcases unimodularComb_linear_id h m n with ⟨hid1, hid2⟩
  set P : ℤ := (m : ℤ) * r₀.num + (n : ℤ) * r₁.num
  set D : ℤ := (m : ℤ) * (r₀.den : ℤ) + (n : ℤ) * (r₁.den : ℤ)
  have hPD_cop : IsCoprime P D :=
    ⟨v * (r₀.den : ℤ) - u * (r₁.den : ℤ), u * r₁.num - v * r₀.num,
      by linear_combination u * hid1 + v * hid2 + huv⟩
  exact Rat.reducedPair_pairToRat hD (Int.isCoprime_iff_gcd_eq_one.mp hPD_cop)

/-- Reduced numerator of `Rat.unimodularComb r₀ r₁ m n` for Farey neighbors $r_0, r_1$ and coprime
weights $\gcd(m, n) = 1$. -/
lemma unimodularComb_num {r₀ r₁ : ℚ} (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    (unimodularComb r₀ r₁ m n).num = (m : ℤ) * r₀.num + (n : ℤ) * r₁.num := by
  simpa using congrArg Prod.fst (reducedPair_unimodularComb h hcop)

/-- Reduced denominator of `Rat.unimodularComb r₀ r₁ m n` for Farey neighbors $r_0, r_1$ and
coprime weights $\gcd(m, n) = 1$. -/
lemma unimodularComb_den {r₀ r₁ : ℚ} (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    (unimodularComb r₀ r₁ m n).den = m * r₀.den + n * r₁.den := by
  have hpair := congrArg Prod.snd (reducedPair_unimodularComb h hcop)
  simp only [reducedPair_snd] at hpair
  exact_mod_cast hpair

/-- Strict left inequality $r_0 < x_{r_0, r_1}(m, n)$ for Farey neighbors $r_0, r_1$ and any
$n \ge 1$. -/
theorem lt_unimodularComb {r₀ r₁ : ℚ} (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) : r₀ < unimodularComb r₀ r₁ m n := by
  have hD_pos : (0 : ℚ) < (m : ℚ) * (r₀.den : ℚ) + (n : ℚ) * (r₁.den : ℚ) := by
    have : (0 : ℚ) < (r₁.den : ℚ) := Int.cast_pos.mpr r₁.reducedPair_snd_pos
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    positivity
  have hdet := det_of_areFareyNeighbors h
  have hdetQ : (r₁.num : ℚ) * (r₀.den : ℚ) - (r₀.num : ℚ) * (r₁.den : ℚ) = 1 := by
    exact_mod_cast hdet
  rw [unimodularComb_def]
  conv_lhs => rw [← Rat.num_div_den r₀]
  rw [div_lt_div_iff₀ (by exact_mod_cast r₀.pos) hD_pos]
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  nlinarith

/-- Strict right inequality $x_{r_0, r_1}(m, n) < r_1$ for Farey neighbors $r_0, r_1$ and any
$m \ge 1$. -/
theorem unimodularComb_lt {r₀ r₁ : ℚ} (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : unimodularComb r₀ r₁ m n < r₁ := by
  have hD_pos : (0 : ℚ) < (m : ℚ) * (r₀.den : ℚ) + (n : ℚ) * (r₁.den : ℚ) := by
    have : (0 : ℚ) < (r₀.den : ℚ) := Int.cast_pos.mpr r₀.reducedPair_snd_pos
    have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    positivity
  have hdet := det_of_areFareyNeighbors h
  have hdetQ : (r₁.num : ℚ) * (r₀.den : ℚ) - (r₀.num : ℚ) * (r₁.den : ℚ) = 1 := by
    exact_mod_cast hdet
  rw [unimodularComb_def]
  conv_rhs => rw [← Rat.num_div_den r₁]
  rw [div_lt_div_iff₀ hD_pos (by exact_mod_cast r₁.pos)]
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  nlinarith

/-- Injectivity of $(m, n) \mapsto x_{r_0, r_1}(m, n)$ on coprime pairs
$\{(m, n) \in \mathbb{N}^2 : \gcd(m, n) = 1\}$ whenever $r_0, r_1$ are Farey neighbors. -/
theorem injOn_unimodularComb {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair) :
    Set.InjOn (fun p : ℕ × ℕ ↦ unimodularComb r₀ r₁ p.1 p.2) {p : ℕ × ℕ | Nat.Coprime p.1 p.2} := by
  rintro ⟨m₁, n₁⟩ hcop₁ ⟨m₂, n₂⟩ hcop₂ heq
  dsimp only at heq
  have hnum_eq :
      (m₁ : ℤ) * r₀.num + (n₁ : ℤ) * r₁.num = (m₂ : ℤ) * r₀.num + (n₂ : ℤ) * r₁.num := by
    rw [← unimodularComb_num h hcop₁, ← unimodularComb_num h hcop₂, heq]
  have hden_eq :
      (m₁ : ℤ) * (r₀.den : ℤ) + (n₁ : ℤ) * (r₁.den : ℤ) =
        (m₂ : ℤ) * (r₀.den : ℤ) + (n₂ : ℤ) * (r₁.den : ℤ) := by
    have := congrArg Rat.den heq
    rw [unimodularComb_den h hcop₁, unimodularComb_den h hcop₂] at this
    exact_mod_cast this
  rcases unimodularComb_linear_id h m₁ n₁ with ⟨hm1, hn1⟩
  rcases unimodularComb_linear_id h m₂ n₂ with ⟨hm2, hn2⟩
  have hm_eq : (m₁ : ℤ) = (m₂ : ℤ) := by rw [← hm1, ← hm2, hnum_eq, hden_eq]
  have hn_eq : (n₁ : ℤ) = (n₂ : ℤ) := by rw [← hn1, ← hn2, hnum_eq, hden_eq]
  exact Prod.ext (Int.ofNat.inj hm_eq) (Int.ofNat.inj hn_eq)

/-- Every element of `Rat.unimodularSectorFinset Q r₀ r₁` lies strictly between $r_0$ and $r_1$
whenever $r_0, r_1$ are Farey neighbors. -/
lemma unimodularSectorFinset_subset_Ioo {Q : ℕ} {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair) :
    ∀ x ∈ unimodularSectorFinset Q r₀ r₁, r₀ < x ∧ x < r₁ := by
  intro x hx
  rcases mem_unimodularSectorFinset.mp hx with ⟨m, n, hm1, _, hn1, _, _, rfl⟩
  exact ⟨lt_unimodularComb h m hn1, unimodularComb_lt h hm1 n⟩

/-- Every element of `Rat.unimodularSectorFinset Q r₀ r₁` belongs to `Rat.fareyHalfOpenFinset Q`
whenever $r_0, r_1$ are Farey neighbors with $0 \le r_0$ and $r_1 \le 1$. -/
theorem unimodularSectorFinset_subset_fareyHalfOpenFinset {Q : ℕ} {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair) (hr₀ : 0 ≤ r₀) (hr₁ : r₁ ≤ 1) :
    unimodularSectorFinset Q r₀ r₁ ⊆ fareyHalfOpenFinset Q := by
  intro x hx
  rcases mem_unimodularSectorFinset.mp hx with ⟨m, n, hm1, hm2, hn1, hn2, hcop, rfl⟩
  refine mem_fareyHalfOpenFinset.mpr
    ⟨⟨(hr₀.trans_lt (lt_unimodularComb h m hn1)).le,
      (unimodularComb_lt h hm1 n).trans_le hr₁⟩, ?_⟩
  rw [unimodularComb_den h hcop]
  have hmul1 : m * r₀.den ≤ Q / 2 := by
    calc m * r₀.den ≤ (Q / (2 * r₀.den)) * r₀.den := Nat.mul_le_mul_right _ hm2
      _ = (Q / 2 / r₀.den) * r₀.den := by rw [Nat.div_div_eq_div_mul]
      _ ≤ Q / 2 := Nat.div_mul_le_self _ _
  have hmul2 : n * r₁.den ≤ Q / 2 := by
    calc n * r₁.den ≤ (Q / (2 * r₁.den)) * r₁.den := Nat.mul_le_mul_right _ hn2
      _ = (Q / 2 / r₁.den) * r₁.den := by rw [Nat.div_div_eq_div_mul]
      _ ≤ Q / 2 := Nat.div_mul_le_self _ _
  omega

/-- Natural-number quadratic cardinality lower bound for `Rat.unimodularSectorFinset Q r₀ r₁`:
whenever $4\,r_0.\mathrm{den} \le Q$ and $4\,r_1.\mathrm{den} \le Q$,
$Q^2 \le 32\,r_0.\mathrm{den}\,r_1.\mathrm{den}\,\#\mathcal{W}_Q(r_0, r_1)$. -/
theorem mul_le_card_unimodularSectorFinset {Q : ℕ} {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair)
    (h0 : 4 * r₀.den ≤ Q) (h1 : 4 * r₁.den ≤ Q) :
    Q ^ 2 ≤ 32 * r₀.den * r₁.den * (unimodularSectorFinset Q r₀ r₁).card := by
  let A := Q / (2 * r₀.den)
  let B := Q / (2 * r₁.den)
  have hcard :
      ((Finset.Icc 1 A ×ˢ Finset.Icc 1 B).filter fun p ↦ Nat.Coprime p.1 p.2).card =
        (unimodularSectorFinset Q r₀ r₁).card := by
    rw [unimodularSectorFinset_def, Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ heq
    exact injOn_unimodularComb h
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2 heq
  have hA2 : 2 ≤ A := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hB2 : 2 ≤ B := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hQA : Q ≤ 4 * r₀.den * A := by
    have hlt := Nat.lt_mul_div_succ Q (by positivity : 0 < 2 * r₀.den)
    change Q < 2 * r₀.den * (A + 1) at hlt
    have : A + 1 ≤ 2 * A := by omega
    nlinarith
  have hQB : Q ≤ 4 * r₁.den * B := by
    have hlt := Nat.lt_mul_div_succ Q (by positivity : 0 < 2 * r₁.den)
    change Q < 2 * r₁.den * (B + 1) at hlt
    have : B + 1 ≤ 2 * B := by omega
    nlinarith
  have hcop := Nat.mul_le_two_mul_card_coprime_Icc_product A B
  rw [hcard] at hcop
  calc Q ^ 2 = Q * Q := sq Q
    _ ≤ (4 * r₀.den * A) * (4 * r₁.den * B) := Nat.mul_le_mul hQA hQB
    _ = 16 * r₀.den * r₁.den * (A * B) := by ring
    _ ≤ 16 * r₀.den * r₁.den * (2 * (unimodularSectorFinset Q r₀ r₁).card) :=
        Nat.mul_le_mul_left _ hcop
    _ = 32 * r₀.den * r₁.den * (unimodularSectorFinset Q r₀ r₁).card := by ring

/-- Real-valued quadratic cardinality lower bound for `Rat.unimodularSectorFinset Q r₀ r₁`. -/
theorem div_le_card_unimodularSectorFinset {Q : ℕ} {r₀ r₁ : ℚ}
    (h : Int.AreFareyNeighbors r₀.reducedPair r₁.reducedPair)
    (h0 : 4 * r₀.den ≤ Q) (h1 : 4 * r₁.den ≤ Q) :
    (Q : ℝ) ^ 2 / 32 * (1 / ((r₀.den : ℝ) * (r₁.den : ℝ))) ≤
      ((unimodularSectorFinset Q r₀ r₁).card : ℝ) := by
  have hnat : (Q : ℝ) ^ 2 ≤
      32 * (r₀.den : ℝ) * (r₁.den : ℝ) * ((unimodularSectorFinset Q r₀ r₁).card : ℝ) := by
    exact_mod_cast mul_le_card_unimodularSectorFinset h h0 h1
  have hpos : (0 : ℝ) < 32 * (r₀.den : ℝ) * (r₁.den : ℝ) := by
    have : (0 : ℝ) < (r₀.den : ℝ) := by exact_mod_cast r₀.pos
    have : (0 : ℝ) < (r₁.den : ℝ) := by exact_mod_cast r₁.pos
    positivity
  calc (Q : ℝ) ^ 2 / 32 * (1 / ((r₀.den : ℝ) * (r₁.den : ℝ)))
      = (Q : ℝ) ^ 2 / (32 * (r₀.den : ℝ) * (r₁.den : ℝ)) := by ring
    _ ≤ ((unimodularSectorFinset Q r₀ r₁).card : ℝ) := (div_le_iff₀ hpos).mpr (by linarith)

namespace IsConsecutiveFarey

/-- For a consecutive Farey pair $(r_0, r_1)$ of order $M$, every element of
`Rat.unimodularSectorFinset Q r₀ r₁` lies in $(r_0, r_1) \cap \mathcal{F}_{[0, 1)}(Q)$, and when
$4\,r_0.\mathrm{den} \le Q$ and $4\,r_1.\mathrm{den} \le Q$,
$\#\mathcal{W}_Q(r_0, r_1) \ge \frac{Q^2}{32} \frac{1}{r_0.\mathrm{den}\, r_1.\mathrm{den}}$. -/
theorem card_unimodularSectorFinset {M Q : ℕ} {r₀ r₁ : ℚ} (h : IsConsecutiveFarey M r₀ r₁)
    (h0 : 4 * r₀.den ≤ Q) (h1 : 4 * r₁.den ≤ Q) :
    (∀ x ∈ unimodularSectorFinset Q r₀ r₁,
        r₀ < x ∧ x < r₁ ∧ x ∈ fareyHalfOpenFinset Q) ∧
      (Q : ℝ) ^ 2 / 32 * (1 / ((r₀.den : ℝ) * (r₁.den : ℝ))) ≤
        ((unimodularSectorFinset Q r₀ r₁).card : ℝ) := by
  refine ⟨fun x hx ↦ ?_, div_le_card_unimodularSectorFinset h.areFareyNeighbors_reducedPair h0 h1⟩
  have hioo := unimodularSectorFinset_subset_Ioo h.areFareyNeighbors_reducedPair x hx
  have hmem := unimodularSectorFinset_subset_fareyHalfOpenFinset h.areFareyNeighbors_reducedPair
    (mem_fareyFinset.mp h.left_mem).1.1 (mem_fareyFinset.mp h.right_mem).1.2 hx
  exact ⟨hioo.1, hioo.2, hmem⟩

end IsConsecutiveFarey

/-! ### Unconditional Quadratic Lower Bounds for Subinterval Farey Counts -/

/-- Comparison inequality $N_I(Q) \le \overline{N}_I(Q)$ for all $I \subseteq \mathbb{R}$ and
$Q \in \mathbb{N}$. -/
theorem fareySubintervalCount_le_fareyClosedSubintervalCount (I : Set ℝ) (Q : ℕ) :
    fareySubintervalCount I Q ≤ fareyClosedSubintervalCount I Q :=
  Finset.card_le_card (fareyHalfOpenSlice_subset_fareySlice Q I)

/-- Equality $\overline{N}_I(Q) = N_I(Q)$ whenever $I \subseteq (-\infty, 1)$. -/
theorem fareyClosedSubintervalCount_eq_fareySubintervalCount_of_forall_lt_one {I : Set ℝ}
    (hI : ∀ x ∈ I, x < 1) (Q : ℕ) :
    fareyClosedSubintervalCount I Q = fareySubintervalCount I Q := by
  rw [fareyClosedSubintervalCount_def, fareySubintervalCount_def,
    fareySlice_eq_fareyHalfOpenSlice_of_forall_lt_one hI]

private lemma pairwiseDisjoint_unimodularSectorFinset (M Q : ℕ) (S : Finset ℚ)
    (hS : S ⊆ fareyHalfOpenFinset M) :
    Set.PairwiseDisjoint (S : Set ℚ) (fun r ↦ unimodularSectorFinset Q r (fareySucc M r)) := by
  intro r₀ hr₀ r₁ hr₁ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₀ hx₁
  have hr₀' := unimodularSectorFinset_subset_Ioo
    (isConsecutiveFarey_fareySucc (hS hr₀)).areFareyNeighbors_reducedPair x hx₀
  have hr₁' := unimodularSectorFinset_subset_Ioo
    (isConsecutiveFarey_fareySucc (hS hr₁)).areFareyNeighbors_reducedPair x hx₁
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (isConsecutiveFarey_fareySucc (hS hr₀)).not_between
      (fareyHalfOpenFinset_subset_fareyFinset M (hS hr₁)) ⟨hlt, hr₁'.1.trans hr₀'.2⟩
  · exact (isConsecutiveFarey_fareySucc (hS hr₁)).not_between
      (fareyHalfOpenFinset_subset_fareyFinset M (hS hr₀)) ⟨hlt, hr₀'.1.trans hr₁'.2⟩

/-- Explicit quadratic lower bound $N_{(\alpha, \beta)}(Q) \ge \frac{\beta - \alpha}{64}\, Q^2$ for
every subinterval $(\alpha, \beta) \subseteq [0, 1]$ and order $Q \in \mathbb{N}$ satisfying
$Q (\beta - \alpha) \ge 28$. -/
theorem length_div_mul_sq_le_fareySubintervalCount_Ioo {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hβ : β ≤ 1) {Q : ℕ} (hQ : 28 ≤ (Q : ℝ) * (β - α)) :
    (β - α) / 64 * (Q : ℝ) ^ 2 ≤ (fareySubintervalCount (Set.Ioo α β) Q : ℝ) := by
  let L : ℝ := β - α
  have hL_eq : L = β - α := rfl
  have hL_pos : 0 < L := sub_pos.mpr hαβ
  have hL_le : L ≤ 1 := by dsimp only [L]; linarith
  have hQ_ge28_real : (28 : ℝ) ≤ (Q : ℝ) := by nlinarith
  have hQ_ge28 : 28 ≤ Q := by exact_mod_cast hQ_ge28_real
  let M : ℕ := Q / 4
  have hM_ge7 : 7 ≤ M := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hQ_le_4M3 : Q ≤ 4 * M + 3 := by
    have := Nat.div_add_mod Q 4
    have := Nat.mod_lt Q (by decide : 0 < 4)
    omega
  have h4ML : 24 ≤ 4 * (M : ℝ) * L := by
    have h1 : (Q : ℝ) ≤ 4 * (M : ℝ) + 3 := by exact_mod_cast hQ_le_4M3
    nlinarith
  have hML : 6 ≤ (M : ℝ) * L := by linarith
  have h3M : 3 * (1 / (M : ℝ)) ≤ L / 2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hM_pos]; linarith
  let α' : ℝ := α + 1 / (M : ℝ)
  let β' : ℝ := β - 1 / (M : ℝ)
  have hα'_nn : 0 ≤ α' := by dsimp only [α']; positivity
  have hα'β' : α' ≤ β' := by
    dsimp only [α', β']
    have h1M_nn : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith [hL_eq]
  have hβ'_le : β' ≤ 1 := by
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    dsimp only [β']; linarith
  let S : Finset ℚ := fareyHalfOpenSlice M (Set.Ico α' β')
  have hsub : S.biUnion (fun r ↦ unimodularSectorFinset Q r (fareySucc M r)) ⊆
      fareyHalfOpenSlice Q (Set.Ioo α β) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, hrS, hxr⟩
    rcases mem_fareyHalfOpenSlice.mp hrS with ⟨hrM, hr_I⟩
    have hcons := isConsecutiveFarey_fareySucc hrM
    have hmemQ := unimodularSectorFinset_subset_fareyHalfOpenFinset
      hcons.areFareyNeighbors_reducedPair
      (mem_fareyFinset.mp hcons.left_mem).1.1 (mem_fareyFinset.mp hcons.right_mem).1.2 hxr
    have hx_oo := unimodularSectorFinset_subset_Ioo hcons.areFareyNeighbors_reducedPair x hxr
    have hr_lt_x : (r : ℝ) < (x : ℝ) := Rat.cast_lt.mpr hx_oo.1
    have hx_lt_succ : (x : ℝ) < ((fareySucc M r : ℚ) : ℝ) := Rat.cast_lt.mpr hx_oo.2
    have hgap : ((fareySucc M r : ℚ) : ℝ) - (r : ℝ) ≤ 1 / (M : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr (hcons.sub_le_inv hM_ge1)
      push_cast at h; exact h
    have hα_lt_x : α < (x : ℝ) := by
      have : 0 < 1 / (M : ℝ) := by positivity
      linarith [hr_I.1]
    have hx_lt_β : (x : ℝ) < β := by linarith [hr_I.2]
    exact mem_fareyHalfOpenSlice.mpr ⟨hmemQ, ⟨hα_lt_x, hx_lt_β⟩⟩
  have hcard_le :
      ∑ r ∈ S, ((unimodularSectorFinset Q r (fareySucc M r)).card : ℝ) ≤
        (fareySubintervalCount (Set.Ioo α β) Q : ℝ) := by
    have hnat :
        ∑ r ∈ S, (unimodularSectorFinset Q r (fareySucc M r)).card ≤
          (fareyHalfOpenSlice Q (Set.Ioo α β)).card := by
      rw [← Finset.card_biUnion
        (pairwiseDisjoint_unimodularSectorFinset M Q S
          (fareyHalfOpenSlice_subset_fareyHalfOpenFinset M (Set.Ico α' β')))]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hterm_ge : ∀ r ∈ S,
      (Q : ℝ) ^ 2 / 32 * (1 / ((r.den : ℝ) * ((fareySucc M r).den : ℝ))) ≤
        ((unimodularSectorFinset Q r (fareySucc M r)).card : ℝ) := by
    intro r hrS
    have hrM := (mem_fareyHalfOpenSlice.mp hrS).1
    have hcons := isConsecutiveFarey_fareySucc hrM
    have h4M : 4 * M ≤ Q := Nat.mul_div_le Q 4
    have h0 : 4 * r.den ≤ Q := (Nat.mul_le_mul_left 4 (mem_fareyHalfOpenFinset.mp hrM).2).trans h4M
    have h1 : 4 * (fareySucc M r).den ≤ Q :=
      (Nat.mul_le_mul_left 4 (fareySucc_den_le hrM)).trans h4M
    exact div_le_card_unimodularSectorFinset hcons.areFareyNeighbors_reducedPair h0 h1
  have hsum_ge :
      (Q : ℝ) ^ 2 / 32 *
          ∑ r ∈ S, (1 : ℝ) / ((r.den : ℝ) * ((fareySucc M r).den : ℝ)) ≤
        (fareySubintervalCount (Set.Ioo α β) Q : ℝ) := by
    calc (Q : ℝ) ^ 2 / 32 * ∑ r ∈ S, (1 : ℝ) / ((r.den : ℝ) * ((fareySucc M r).den : ℝ))
        = ∑ r ∈ S, (Q : ℝ) ^ 2 / 32 * (1 / ((r.den : ℝ) * ((fareySucc M r).den : ℝ))) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ S, ((unimodularSectorFinset Q r (fareySucc M r)).card : ℝ) :=
            Finset.sum_le_sum hterm_ge
      _ ≤ (fareySubintervalCount (Set.Ioo α β) Q : ℝ) := hcard_le
  have hdisc := abs_sum_fareyHalfOpenSlice_inv_mul_den_sub_le hM_ge1 hα'_nn hα'β' hβ'_le
  have htail :
      L / 2 ≤ ∑ r ∈ S, (1 : ℝ) / ((r.den : ℝ) * ((fareySucc M r).den : ℝ)) := by
    have hlow :
        -(1 / (M : ℝ)) ≤
          ∑ r ∈ S, (1 : ℝ) / ((r.den : ℝ) * ((fareySucc M r).den : ℝ)) - (β' - α') :=
      (abs_le.mp hdisc).1
    have hdiff : β' - α' = L - 2 * (1 / (M : ℝ)) := by dsimp only [α', β', L]; ring
    linarith
  have hfinal : L / 64 * (Q : ℝ) ^ 2 ≤
      (Q : ℝ) ^ 2 / 32 * ∑ r ∈ S, (1 : ℝ) / ((r.den : ℝ) * ((fareySucc M r).den : ℝ)) := by
    have hq2_nn : (0 : ℝ) ≤ (Q : ℝ) ^ 2 / 32 := by positivity
    calc L / 64 * (Q : ℝ) ^ 2 = (Q : ℝ) ^ 2 / 32 * (L / 2) := by ring
      _ ≤ (Q : ℝ) ^ 2 / 32 * ∑ r ∈ S, (1 : ℝ) / ((r.den : ℝ) * ((fareySucc M r).den : ℝ)) :=
          mul_le_mul_of_nonneg_left htail hq2_nn
  exact hfinal.trans hsum_ge

/-- Unconditional quadratic lower bound $N_I(Q) \ge c_1(\beta - \alpha)\, Q^2$ for every subset
$I \subseteq \mathbb{R}$ containing $(\alpha, \beta) \subseteq [0, 1]$ and every $Q \in \mathbb{N}$
with $N_I(Q) > 0$. -/
theorem fareySubintervalConst_mul_sq_le_fareySubintervalCount {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) {I : Set ℝ} (hI : Set.Ioo α β ⊆ I) {Q : ℕ}
    (hpos : 0 < fareySubintervalCount I Q) :
    Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤ (fareySubintervalCount I Q : ℝ) := by
  by_cases hQ : 28 ≤ (Q : ℝ) * (β - α)
  · have hc : Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤ (β - α) / 64 * (Q : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.fareySubintervalConst_le_div_64 (β - α)) (sq_nonneg _)
    have hIoo := length_div_mul_sq_le_fareySubintervalCount_Ioo hα hαβ hβ hQ
    have hmono : (fareySubintervalCount (Set.Ioo α β) Q : ℝ) ≤ (fareySubintervalCount I Q : ℝ) := by
      exact_mod_cast fareySubintervalCount_mono_set hI Q
    exact (hc.trans hIoo).trans hmono
  · have hlt : (Q : ℝ) * (β - α) < 28 := lt_of_not_ge hQ
    have hnn : 0 ≤ (Q : ℝ) * (β - α) := mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hαβ).le
    have hsq : ((Q : ℝ) * (β - α)) ^ 2 / 784 ≤ 1 := by nlinarith
    have hc : Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤ 1 := by
      calc Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2
          ≤ ((β - α) ^ 2 / 784) * (Q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (Real.fareySubintervalConst_le_sq_div_784 (β - α))
              (sq_nonneg _)
        _ = ((Q : ℝ) * (β - α)) ^ 2 / 784 := by ring
        _ ≤ 1 := hsq
    have h1 : (1 : ℝ) ≤ (fareySubintervalCount I Q : ℝ) := by exact_mod_cast hpos
    exact hc.trans h1

/-- Unconditional quadratic lower bound $\overline{N}_I(Q) \ge c_1(\beta - \alpha)\, Q^2$ for
every subset $I \subseteq \mathbb{R}$ containing $(\alpha, \beta) \subseteq [0, 1]$ and every
$Q \in \mathbb{N}$ with $\overline{N}_I(Q) > 0$. -/
theorem fareySubintervalConst_mul_sq_le_fareyClosedSubintervalCount {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) {I : Set ℝ} (hI : Set.Ioo α β ⊆ I) {Q : ℕ}
    (hpos : 0 < fareyClosedSubintervalCount I Q) :
    Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤
      (fareyClosedSubintervalCount I Q : ℝ) := by
  by_cases hQ : 28 ≤ (Q : ℝ) * (β - α)
  · have hc : Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤ (β - α) / 64 * (Q : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.fareySubintervalConst_le_div_64 (β - α)) (sq_nonneg _)
    have hIoo := length_div_mul_sq_le_fareySubintervalCount_Ioo hα hαβ hβ hQ
    have hmono :
        (fareySubintervalCount (Set.Ioo α β) Q : ℝ) ≤ (fareyClosedSubintervalCount I Q : ℝ) := by
      exact_mod_cast (fareySubintervalCount_mono_set hI Q).trans
        (fareySubintervalCount_le_fareyClosedSubintervalCount I Q)
    exact (hc.trans hIoo).trans hmono
  · have hlt : (Q : ℝ) * (β - α) < 28 := lt_of_not_ge hQ
    have hnn : 0 ≤ (Q : ℝ) * (β - α) := mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hαβ).le
    have hsq : ((Q : ℝ) * (β - α)) ^ 2 / 784 ≤ 1 := by nlinarith
    have hc : Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤ 1 := by
      calc Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2
          ≤ ((β - α) ^ 2 / 784) * (Q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (Real.fareySubintervalConst_le_sq_div_784 (β - α))
              (sq_nonneg _)
        _ = ((Q : ℝ) * (β - α)) ^ 2 / 784 := by ring
        _ ≤ 1 := hsq
    have h1 : (1 : ℝ) ≤ (fareyClosedSubintervalCount I Q : ℝ) := by exact_mod_cast hpos
    exact hc.trans h1

/-- Half-open interval specialization $N_{[\alpha, \beta)}(Q) > 0 \implies N_{[\alpha, \beta)}(Q)
\ge c_1(\beta - \alpha)\, Q^2$ for $0 \le \alpha < \beta \le 1$. -/
theorem fareySubintervalConst_mul_sq_le_fareySubintervalCount_Ico {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) {Q : ℕ} (hpos : 0 < fareySubintervalCount (Set.Ico α β) Q) :
    Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤
      (fareySubintervalCount (Set.Ico α β) Q : ℝ) :=
  fareySubintervalConst_mul_sq_le_fareySubintervalCount hα hαβ hβ Set.Ioo_subset_Ico_self hpos

/-- Closed interval specialization $\overline{N}_{[\alpha, \beta]}(Q) > 0 \implies
\overline{N}_{[\alpha, \beta]}(Q) \ge c_1(\beta - \alpha)\, Q^2$ for
$0 \le \alpha < \beta \le 1$. -/
theorem fareySubintervalConst_mul_sq_le_fareyClosedSubintervalCount_Icc {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) {Q : ℕ}
    (hpos : 0 < fareyClosedSubintervalCount (Set.Icc α β) Q) :
    Real.fareySubintervalConst (β - α) * (Q : ℝ) ^ 2 ≤
      (fareyClosedSubintervalCount (Set.Icc α β) Q : ℝ) :=
  fareySubintervalConst_mul_sq_le_fareyClosedSubintervalCount hα hαβ hβ Set.Ioo_subset_Icc_self hpos

end Rat
