module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-!
# Borelian Root Multiplicities and Inert Cartan Modulus of Quasi-Split $U(n)$

Concrete graduate-textbook formalization of the Borelian unipotent Lie-algebra root-space
decomposition, split Cartan adjoint root-scaling laws, and the unified inert-prime modulus
character $\delta_B$ and integer-power half-modulus $\delta_B^{1/2}$ of quasi-split $U(n)(F_v)$ at
an unramified quadratic extension $E_v / F_v$ ($q_E = q^2$), together with compatibility under
$\mathrm{GL}_n(E_v)$ cocharacter base change (Cartier 1979, *Proc. Sympos. Pure Math.* 33.1,
pp. 111--155, §3.3; Goldberg 1994, *J. Reine Angew. Math.* 448, pp. 65--95, §2):

* **Anti-diagonal form and Borelian root-coordinate trichotomy**:
  `antiDiagMat`, `conjTrans`, `IsAntiDiagSkewHermitian`, `IsStrictUpperTriangular`, partition
  `strictUpperPairs_eq_union` into `upperAboveAntiDiag`, `upperBelowAntiDiag`, and
  `upperOnAntiDiag`, and exact $F$-dimension identities `borelUnip_card_eq_choose_two` and
  `borelUnip_row_dim_sum` ($n(n - 1)/2$);
* **Borelian $F$-linear parameterization and split Cartan adjoint root weights**:
  `skewTraceZero`, `unitaryBorelUnipSubmodule`, Lie commutator closure `unitaryBorelUnip_lie_mem`,
  $F$-linear parameterization `unitaryBorelUnipParamEquiv`, basis index cardinality
  `card_borelUnipBasisIdx`, and split Cartan root-scaling laws on `splitCartanDiag`;
* **Unified inert-prime modulus $\delta_B$ and integer half-modulus $\delta_B^{1/2}$**:
  `borelRootWeightSum`, `inertModulusExp`, `inertHalfModulusExp`, cancellation identity
  `borelRootWeightSum_eq_inertModulusExp`, integer halving `two_mul_inertHalfModulusExp`,
  cocharacter base change `baseChangeCochar`, $\mathrm{GL}_n$ positive-root identity
  `glPosRootSum_baseChangeCochar`, multiplicative character compatibility
  `inertHalfModulus_gl_baseChange_sq`, and concrete $\mathbb{Q}$-witnesses
  `witness_u2_u3_u4_rat_moduli`.

## Main declarations

- `UnramifiedUnitarySatake.InertCartanModulus.antiDiagMat`,
  `UnramifiedUnitarySatake.InertCartanModulus.unitaryBorelUnipSubmodule`,
  `UnramifiedUnitarySatake.InertCartanModulus.unitaryBorelUnipParamEquiv`
- `UnramifiedUnitarySatake.InertCartanModulus.borelUnip_card_eq_choose_two`,
  `UnramifiedUnitarySatake.InertCartanModulus.borelUnip_row_dim_sum`,
  `UnramifiedUnitarySatake.InertCartanModulus.splitCartanDiag`
- `UnramifiedUnitarySatake.InertCartanModulus.inertModulusExp`,
  `UnramifiedUnitarySatake.InertCartanModulus.inertHalfModulusExp`,
  `UnramifiedUnitarySatake.InertCartanModulus.inertHalfModulusHom`,
  `UnramifiedUnitarySatake.InertCartanModulus.inertHalfModulus_gl_baseChange_sq`
-/

@[expose] public section

namespace UnramifiedUnitarySatake.InertCartanModulus

open Finset Matrix

/-! ### Part 1: Anti-Diagonal Hermitian Form and Borelian Unipotent Root Coordinates -/

/-- The $n \times n$ anti-diagonal permutation matrix $J_n$ with $(J_n)_{i,j} = 1$ precisely on
the anti-diagonal $j = \mathrm{rev}(i)$, defining quasi-split $U(n)$. -/
def antiDiagMat (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

/-- Entry formula for `antiDiagMat`. -/
@[simp]
lemma antiDiagMat_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    antiDiagMat n R i j = if j = Fin.rev i then 1 else 0 := rfl

/-- Symmetry of the anti-diagonal matrix $J_n$. -/
@[simp]
lemma transpose_antiDiagMat (n : ℕ) (R : Type*) [Zero R] [One R] :
    (antiDiagMat n R)ᵀ = antiDiagMat n R := by
  ext i j
  simp only [transpose_apply, antiDiagMat_apply]
  by_cases h : j = Fin.rev i
  · subst h
    simp
  · have h' : i ≠ Fin.rev j := fun hi ↦ h (by rw [hi, Fin.rev_rev])
    simp [h, h']

/-- Involution identity $J_n^2 = I_n$ for the anti-diagonal form. -/
@[simp]
lemma antiDiagMat_mul_antiDiagMat (n : ℕ) (R : Type*) [Semiring R] :
    antiDiagMat n R * antiDiagMat n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp [eq_comm]
  · intro k _ hk
    simp [hk]
  · intro hm
    exact False.elim (hm (Finset.mem_univ _))

/-- Involutive conjugate transpose $(X^*)_{i,j} = \sigma(X_{j,i})$ with respect to $\sigma$. -/
def conjTrans {m n E : Type*} [NonAssocSemiring E] (σ : E →+* E) (X : Matrix m n E) :
    Matrix n m E :=
  Matrix.of fun i j ↦ σ (X j i)

/-- Entry formula for `conjTrans`. -/
@[simp]
lemma conjTrans_apply {m n E : Type*} [NonAssocSemiring E] (σ : E →+* E)
    (X : Matrix m n E) (i : n) (j : m) :
    conjTrans σ X i j = σ (X j i) := rfl

/-- `conjTrans` reverses matrix multiplication over a commutative semiring. -/
lemma conjTrans_mul {l m n E : Type*} [Fintype m] [CommSemiring E] (σ : E →+* E)
    (X : Matrix l m E) (Y : Matrix m n E) :
    conjTrans σ (X * Y) = conjTrans σ Y * conjTrans σ X := by
  ext i j
  rw [conjTrans_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, conjTrans_apply, conjTrans_apply, mul_comm]

/-- Skew-Hermitian Lie relation $X^* J_n + J_n X = 0$ for quasi-split $U(n)$. -/
def IsAntiDiagSkewHermitian {n : ℕ} {E : Type*} [Ring E] (σ : E →+* E)
    (X : Matrix (Fin n) (Fin n) E) : Prop :=
  conjTrans σ X * antiDiagMat n E + antiDiagMat n E * X = 0

/-- Coordinate characterization $X_{i,\mathrm{rev}(j)} + \sigma(X_{j,\mathrm{rev}(i)}) = 0$ of the
unitary Lie algebra condition $X^* J_n + J_n X = 0$. -/
theorem isAntiDiagSkewHermitian_iff {n : ℕ} {E : Type*} [Ring E] (σ : E →+* E)
    (X : Matrix (Fin n) (Fin n) E) :
    IsAntiDiagSkewHermitian σ X ↔
      ∀ i j : Fin n, X i (Fin.rev j) + σ (X j (Fin.rev i)) = 0 := by
  rw [IsAntiDiagSkewHermitian, ← Matrix.ext_iff]
  have hmulL : ∀ p q : Fin n, (conjTrans σ X * antiDiagMat n E) p q = σ (X (Fin.rev q) p) := by
    intro p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev q)]
    · simp
    · intro k _ hk
      have hqk : q ≠ Fin.rev k := fun hq ↦ hk (by rw [hq, Fin.rev_rev])
      simp [hqk]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hmulR : ∀ p q : Fin n, (antiDiagMat n E * X) p q = X (Fin.rev p) q := by
    intro p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev p)]
    · simp
    · exact fun k _ hk ↦ by simp [hk]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  constructor
  · intro h i j
    have hij := h (Fin.rev i) (Fin.rev j)
    rw [Matrix.add_apply, Matrix.zero_apply, hmulL, hmulR] at hij
    simp only [Fin.rev_rev] at hij
    rwa [add_comm] at hij
  · intro h p q
    rw [Matrix.add_apply, Matrix.zero_apply, hmulL, hmulR, add_comm]
    simpa [Fin.rev_rev] using h (Fin.rev p) (Fin.rev q)

/-- Entrywise reflection form $X_{i,j} + \sigma(X_{\mathrm{rev}(j),\mathrm{rev}(i)}) = 0$ of
`IsAntiDiagSkewHermitian`. -/
theorem isAntiDiagSkewHermitian_iff_entry {n : ℕ} {E : Type*} [Ring E] (σ : E →+* E)
    (X : Matrix (Fin n) (Fin n) E) :
    IsAntiDiagSkewHermitian σ X ↔
      ∀ i j : Fin n, X i j + σ (X (Fin.rev j) (Fin.rev i)) = 0 := by
  rw [isAntiDiagSkewHermitian_iff]
  exact ⟨fun h i j ↦ by simpa [Fin.rev_rev] using h i (Fin.rev j),
    fun h i j ↦ by simpa [Fin.rev_rev] using h i (Fin.rev j)⟩

/-- Strictly upper-triangular matrices ($X_{i,j} = 0$ whenever $j \le i$). -/
def IsStrictUpperTriangular {n : ℕ} {E : Type*} [Zero E] (X : Matrix (Fin n) (Fin n) E) : Prop :=
  ∀ i j : Fin n, j ≤ i → X i j = 0

/-- Product closure of strictly upper-triangular matrices. -/
lemma IsStrictUpperTriangular.mul {n : ℕ} {E : Type*} [Semiring E]
    {X Y : Matrix (Fin n) (Fin n) E} (hX : IsStrictUpperTriangular X)
    (hY : IsStrictUpperTriangular Y) : IsStrictUpperTriangular (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : k ≤ i
  · rw [hX i k hik, zero_mul]
  · rw [hY k j (le_trans hij (le_of_not_ge hik)), mul_zero]

/-- Finset of all strictly upper-triangular index pairs $(i, j)$ with $i < j$ in `Fin n`. -/
def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Short off-anti-diagonal representative pairs $(i, j)$ satisfying $i < j < \mathrm{rev}(i)$. -/
def upperAboveAntiDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 < Fin.rev p.1

/-- Partner short off-anti-diagonal pairs $(i, j)$ satisfying $i < j$ and $\mathrm{rev}(i) < j$. -/
def upperBelowAntiDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ Fin.rev p.1 < p.2

/-- Long anti-diagonal root coordinates $(i, \mathrm{rev}(i))$ with $i < \mathrm{rev}(i)$. -/
def upperOnAntiDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 = Fin.rev p.1

private def antiDiagSwap (n : ℕ) : Equiv.Perm (Fin n × Fin n) where
  toFun p := (Fin.rev p.2, Fin.rev p.1)
  invFun p := (Fin.rev p.2, Fin.rev p.1)
  left_inv _ := Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)
  right_inv _ := Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)

/-- Inclusion of the top $\lfloor n / 2 \rfloor$ indices into `Fin n`. -/
def embedHalf {n : ℕ} (k : Fin (n / 2)) : Fin n :=
  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.div_le_self n 2)⟩

/-- An index $i \in \mathrm{Fin}\,n$ satisfies $i < \mathrm{rev}(i)$ if and only if
$i < \lfloor n / 2 \rfloor$. -/
lemma lt_rev_self_iff {n : ℕ} (i : Fin n) : i < Fin.rev i ↔ (i : ℕ) < n / 2 := by
  rw [Fin.lt_def, Fin.val_rev]
  omega

/-- Trichotomy decomposition of `strictUpperPairs n` into short roots above the anti-diagonal,
partner short roots below the anti-diagonal, and long anti-diagonal roots. -/
theorem strictUpperPairs_eq_union (n : ℕ) :
    strictUpperPairs n =
      upperAboveAntiDiag n ∪ upperBelowAntiDiag n ∪ upperOnAntiDiag n := by
  ext p
  simp only [strictUpperPairs, upperAboveAntiDiag, upperBelowAntiDiag, upperOnAntiDiag,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases lt_trichotomy p.2 (Fin.rev p.1) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hp, hlt⟩)
    · exact Or.inr ⟨hp, heq⟩
    · exact Or.inl (Or.inr ⟨hp, hgt⟩)
  · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩)
    · exact hp
    · exact hp
    · exact hp

private lemma disjoint_above_below (n : ℕ) :
    Disjoint (upperAboveAntiDiag n) (upperBelowAntiDiag n) := by
  rw [Finset.disjoint_left]
  intro p ha hb
  exact lt_asymm (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2

private lemma disjoint_aboveBelow_on (n : ℕ) :
    Disjoint (upperAboveAntiDiag n ∪ upperBelowAntiDiag n) (upperOnAntiDiag n) := by
  rw [Finset.disjoint_left]
  intro p hab hon
  have heq := (Finset.mem_filter.mp hon).2.2
  rcases Finset.mem_union.mp hab with ha | hb
  · exact ne_of_lt (Finset.mem_filter.mp ha).2.2 heq
  · exact ne_of_gt (Finset.mem_filter.mp hb).2.2 heq

/-- Anti-diagonal reflection bijects `upperAboveAntiDiag n` onto `upperBelowAntiDiag n`. -/
theorem card_upperBelowAntiDiag (n : ℕ) :
    (upperBelowAntiDiag n).card = (upperAboveAntiDiag n).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ antiDiagSwap n p) ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr h.1, by simpa [antiDiagSwap] using h.2⟩
  · exact fun _ _ _ _ h ↦ (antiDiagSwap n).injective h
  · intro q hq
    have h := (Finset.mem_filter.mp hq).2
    refine ⟨antiDiagSwap n q, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr h.1, by simpa [antiDiagSwap] using h.2⟩,
      (antiDiagSwap n).apply_symm_apply q⟩

/-- Exact count $\lfloor n / 2 \rfloor$ of long anti-diagonal Borel root coordinates. -/
theorem card_upperOnAntiDiag (n : ℕ) : (upperOnAntiDiag n).card = n / 2 := by
  trans (Finset.univ : Finset (Fin (n / 2))).card
  · refine Finset.card_bij
      (fun (p : Fin n × Fin n) (hp : p ∈ upperOnAntiDiag n) ↦
        (⟨p.1.val, (lt_rev_self_iff p.1).mp
          ((Finset.mem_filter.mp hp).2.2 ▸ (Finset.mem_filter.mp hp).2.1)⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hf₁ : p₁.1 = p₂.1 := Fin.ext (congrArg (fun x : Fin (n / 2) ↦ x.val) heq)
      exact Prod.ext hf₁ ((Finset.mem_filter.mp hp₁).2.2.trans
        (hf₁ ▸ (Finset.mem_filter.mp hp₂).2.2.symm))
    · intro k _
      refine ⟨(embedHalf k, Fin.rev (embedHalf k)), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (lt_rev_self_iff (embedHalf k)).mpr k.isLt, rfl⟩, rfl⟩
  · exact Finset.card_fin (n / 2)

/-- Exact cardinality $n(n - 1)/2$ of `strictUpperPairs n`. -/
theorem card_strictUpperPairs (n : ℕ) : (strictUpperPairs n).card = n * (n - 1) / 2 := by
  have hfib : (strictUpperPairs n).card = ∑ j : Fin n, (Finset.Iio j).card := by
    rw [strictUpperPairs, Finset.card_eq_sum_ones]
    have huniv : (Finset.univ : Finset (Fin n × Fin n)) =
        Finset.univ ×ˢ (Finset.univ : Finset (Fin n)) := rfl
    rw [huniv, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    congr 1
    ext i
    simp
  rw [hfib]
  simp only [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) n, Finset.sum_range_id]

/-- Total $F$-dimension identity $2 \cdot |\mathrm{upperAboveAntiDiag}\,n| + \lfloor n/2 \rfloor =
n(n - 1)/2$ for the Borel unipotent radical of quasi-split $U(n)$. -/
theorem borelUnip_card_eq_choose_two (n : ℕ) :
    2 * (upperAboveAntiDiag n).card + n / 2 = n * (n - 1) / 2 := by
  have hunion := congr_arg Finset.card (strictUpperPairs_eq_union n)
  rw [Finset.card_union_of_disjoint (disjoint_aboveBelow_on n),
    Finset.card_union_of_disjoint (disjoint_above_below n),
    card_upperBelowAntiDiag, card_upperOnAntiDiag, card_strictUpperPairs] at hunion
  omega

/-- Exact cardinality $n(n - 1)/2$ of the $F$-basis index type `(upperAboveAntiDiag n × Fin 2) ⊕
(Fin (n / 2) × Fin 1)`. -/
theorem card_borelUnipBasisIdx (n : ℕ) :
    Fintype.card ((upperAboveAntiDiag n × Fin 2) ⊕ (Fin (n / 2) × Fin 1)) =
      n * (n - 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm _ 2, mul_one]
  exact borelUnip_card_eq_choose_two n

/-- Row-by-row root-multiplicity identity summing $4(r - 1 - k) + 2(n \bmod 2) + 1$ over
$0 \le k < r = \lfloor n / 2 \rfloor$ to $n(n - 1)/2$. -/
theorem borelUnip_row_dim_sum (n : ℕ) :
    (∑ k : Fin (n / 2), (4 * (n / 2 - 1 - (k : ℕ)) + 2 * (n % 2) + 1)) =
      n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 4 * (n / 2 - 1 - k) + 2 * (n % 2) + 1) (n / 2)]
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.mul_comm (n / 2) 2 ▸ Nat.div_add_mod' n 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  generalize n / 2 = r at hdiv ⊢
  generalize n % 2 = rem at hdiv hmod ⊢
  have hsum : ∀ m : ℕ, m ≤ r →
      (∑ k ∈ Finset.range m, (4 * (r - 1 - k) + 2 * rem + 1)) + m * (2 * m + 1) =
        m * (4 * r + 2 * rem) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hsub : r - 1 - m + (m + 1) = r := by omega
      have hstep : (4 * (r - 1 - m) + 2 * rem + 1) + (m + 1) * (2 * (m + 1) + 1) =
          m * (2 * m + 1) + (4 * (r - 1 - m + (m + 1)) + 2 * rem) := by ring
      calc
        ((∑ k ∈ Finset.range m, (4 * (r - 1 - k) + 2 * rem + 1)) +
            (4 * (r - 1 - m) + 2 * rem + 1)) + (m + 1) * (2 * (m + 1) + 1)
            = (∑ k ∈ Finset.range m, (4 * (r - 1 - k) + 2 * rem + 1)) +
                ((4 * (r - 1 - m) + 2 * rem + 1) + (m + 1) * (2 * (m + 1) + 1)) := by ring
        _ = ((∑ k ∈ Finset.range m, (4 * (r - 1 - k) + 2 * rem + 1)) + m * (2 * m + 1)) +
              (4 * r + 2 * rem) := by
          rw [hstep, hsub]
          ring
        _ = (m + 1) * (4 * r + 2 * rem) := by
          rw [ih (Nat.le_of_succ_le hm)]
          ring
  have htot := hsum r le_rfl
  have h2 : 2 * (∑ k ∈ Finset.range r, (4 * (r - 1 - k) + 2 * rem + 1)) = n * (n - 1) := by
    rcases hmod with rfl | rfl
    · cases r with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        simp
      | succ s =>
        have hn : n = 2 * (s + 1) := by omega
        have hsub1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
        have hs : (s + 1) * (4 * (s + 1) + 2 * 0) =
            (s + 1) * (2 * s + 1) + (s + 1) * (2 * (s + 1) + 1) := by ring
        have heq : (∑ k ∈ Finset.range (s + 1), (4 * (s + 1 - 1 - k) + 2 * 0 + 1)) =
            (s + 1) * (2 * s + 1) := Nat.add_right_cancel (htot.trans hs)
        rw [heq, hn, hsub1]
        ring
    · have hn : n = 2 * r + 1 := by omega
      have hs : r * (4 * r + 2 * 1) = r * (2 * r + 1) + r * (2 * r + 1) := by ring
      have heq : (∑ k ∈ Finset.range r, (4 * (r - 1 - k) + 2 * 1 + 1)) = r * (2 * r + 1) :=
        Nat.add_right_cancel (htot.trans hs)
      rw [heq, hn, Nat.add_sub_cancel]
      ring
  rw [← h2, Nat.mul_div_right _ (by positivity)]

/-! ### Part 2: Concrete $F$-Linear Borelian Parameterization and Split Cartan Root Scaling -/

/-- The trace-zero $F$-submodule $E^{\mathrm{Tr}=0} = \{x \in E \mid x + \sigma(x) = 0\}$
parametrizing each long anti-diagonal root space of $U(n)$. -/
def skewTraceZero (F : Type*) {E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (σ : E →ₐ[F] E) : Submodule F E where
  carrier := {x : E | x + σ x = 0}
  add_mem' {x y} hx hy := by
    change (x + y) + σ (x + y) = 0
    rw [map_add]
    calc
      x + y + (σ x + σ y) = (x + σ x) + (y + σ y) := by ring
      _ = 0 := by rw [hx, hy, add_zero]
  zero_mem' := by
    change (0 : E) + σ 0 = 0
    simp
  smul_mem' c x hx := by
    change c • x + σ (c • x) = 0
    rw [map_smul, ← smul_add, hx, smul_zero]

/-- Membership characterization for `skewTraceZero`. -/
@[simp]
lemma mem_skewTraceZero {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (σ : E →ₐ[F] E) (x : E) : x ∈ skewTraceZero F σ ↔ x + σ x = 0 := Iff.rfl

/-- The Borel unipotent radical Lie algebra $\mathfrak{n}(F)$ of quasi-split $U(n)$ as an
$F$-submodule of $\mathrm{Mat}_{n \times n}(E)$. -/
def unitaryBorelUnipSubmodule (F : Type*) (n : ℕ) {E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (σ : E →ₐ[F] E) : Submodule F (Matrix (Fin n) (Fin n) E) where
  carrier := {X | IsStrictUpperTriangular X ∧ IsAntiDiagSkewHermitian σ.toRingHom X}
  add_mem' {X Y} hX hY := by
    rcases hX with ⟨hX1, hX2⟩
    rcases hY with ⟨hY1, hY2⟩
    refine ⟨fun i j hij ↦ by simp [hX1 i j hij, hY1 i j hij], ?_⟩
    rw [isAntiDiagSkewHermitian_iff_entry] at hX2 hY2 ⊢
    intro i j
    have hx0 : X i j + σ (X (Fin.rev j) (Fin.rev i)) = 0 := hX2 i j
    have hy0 : Y i j + σ (Y (Fin.rev j) (Fin.rev i)) = 0 := hY2 i j
    change (X + Y) i j + σ ((X + Y) (Fin.rev j) (Fin.rev i)) = 0
    rw [Matrix.add_apply, Matrix.add_apply, map_add]
    calc
      X i j + Y i j + (σ (X (Fin.rev j) (Fin.rev i)) + σ (Y (Fin.rev j) (Fin.rev i)))
          = (X i j + σ (X (Fin.rev j) (Fin.rev i))) +
              (Y i j + σ (Y (Fin.rev j) (Fin.rev i))) := by ring
      _ = 0 := by rw [hx0, hy0, add_zero]
  zero_mem' := ⟨fun _ _ _ ↦ rfl, (isAntiDiagSkewHermitian_iff_entry _ _).mpr fun _ _ ↦ by simp⟩
  smul_mem' c X hX := by
    rcases hX with ⟨hX1, hX2⟩
    refine ⟨fun i j hij ↦ by simp [hX1 i j hij], ?_⟩
    rw [isAntiDiagSkewHermitian_iff_entry] at hX2 ⊢
    intro i j
    have h0 : X i j + σ (X (Fin.rev j) (Fin.rev i)) = 0 := hX2 i j
    change (c • X) i j + σ ((c • X) (Fin.rev j) (Fin.rev i)) = 0
    rw [Matrix.smul_apply, Matrix.smul_apply, map_smul, ← smul_add, h0, smul_zero]

/-- Membership characterization for `unitaryBorelUnipSubmodule`. -/
@[simp]
lemma mem_unitaryBorelUnipSubmodule {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (n : ℕ) (σ : E →ₐ[F] E) (X : Matrix (Fin n) (Fin n) E) :
    X ∈ unitaryBorelUnipSubmodule F n σ ↔
      IsStrictUpperTriangular X ∧ IsAntiDiagSkewHermitian σ.toRingHom X := Iff.rfl

/-- Lie commutator closure $[X, Y] = X Y - Y X \in \mathfrak{n}(F)$ on
`unitaryBorelUnipSubmodule`. -/
theorem unitaryBorelUnip_lie_mem {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (n : ℕ) (σ : E →ₐ[F] E) {X Y : Matrix (Fin n) (Fin n) E}
    (hX : X ∈ unitaryBorelUnipSubmodule F n σ)
    (hY : Y ∈ unitaryBorelUnipSubmodule F n σ) :
    X * Y - Y * X ∈ unitaryBorelUnipSubmodule F n σ := by
  rw [mem_unitaryBorelUnipSubmodule] at hX hY ⊢
  refine ⟨fun i j hij ↦ by simp [hX.1.mul hY.1 i j hij, hY.1.mul hX.1 i j hij], ?_⟩
  rw [IsAntiDiagSkewHermitian]
  have hXs : conjTrans σ.toRingHom X * antiDiagMat n E = -(antiDiagMat n E * X) :=
    eq_neg_of_add_eq_zero_left hX.2
  have hYs : conjTrans σ.toRingHom Y * antiDiagMat n E = -(antiDiagMat n E * Y) :=
    eq_neg_of_add_eq_zero_left hY.2
  have hsub : conjTrans σ.toRingHom (X * Y - Y * X) =
      conjTrans σ.toRingHom Y * conjTrans σ.toRingHom X -
        conjTrans σ.toRingHom X * conjTrans σ.toRingHom Y := by
    ext i j
    rw [conjTrans_apply, Matrix.sub_apply, map_sub, ← conjTrans_apply σ.toRingHom (X * Y),
      ← conjTrans_apply σ.toRingHom (Y * X), conjTrans_mul, conjTrans_mul, Matrix.sub_apply]
  have hprod : ∀ A B : Matrix (Fin n) (Fin n) E,
      conjTrans σ.toRingHom A * antiDiagMat n E = -(antiDiagMat n E * A) →
      conjTrans σ.toRingHom B * antiDiagMat n E = -(antiDiagMat n E * B) →
      conjTrans σ.toRingHom A * conjTrans σ.toRingHom B * antiDiagMat n E =
        antiDiagMat n E * (A * B) := by
    intro A B hA hB
    rw [mul_assoc, hB, mul_neg, ← mul_assoc, hA, neg_mul, neg_neg, mul_assoc]
  rw [hsub, sub_mul, hprod Y X hYs hXs, hprod X Y hXs hYs, Matrix.mul_sub]
  abel

/-- Reconstruction of a matrix in `unitaryBorelUnipSubmodule F n σ` from short-root values on
`upperAboveAntiDiag n` and anti-diagonal trace-zero values on `Fin (n / 2)`. -/
def mkBorelUnipMat {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (n : ℕ) (σ : E →ₐ[F] E)
    (u : upperAboveAntiDiag n → E) (v : Fin (n / 2) → skewTraceZero F σ) :
    Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j ↦
    if h1 : i < j ∧ j < Fin.rev i then
      u ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    else if h2 : i < j ∧ Fin.rev i < j then
      -σ (u ⟨(Fin.rev j, Fin.rev i), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr h2.1, by simpa [Fin.rev_rev] using h2.2⟩⟩)
    else if h3 : i < j ∧ j = Fin.rev i then
      (v ⟨i.val, (lt_rev_self_iff i).mp (h3.2 ▸ h3.1)⟩).1
    else
      0

/-- Explicit $F$-linear isomorphism identifying `unitaryBorelUnipSubmodule F n σ` with independent
short-root $E$-coordinates on `upperAboveAntiDiag n` and long anti-diagonal trace-zero coordinates
on `Fin (n / 2)`. -/
def unitaryBorelUnipParamEquiv (F : Type*) (n : ℕ) {E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (σ : E →ₐ[F] E) (hσ : Function.Involutive σ) :
    unitaryBorelUnipSubmodule F n σ ≃ₗ[F]
      ((upperAboveAntiDiag n → E) × (Fin (n / 2) → skewTraceZero F σ)) where
  toFun X :=
    (fun p ↦ X.1 p.1.1 p.1.2,
     fun k ↦ ⟨X.1 (embedHalf k) (Fin.rev (embedHalf k)), by
       have hs := (isAntiDiagSkewHermitian_iff_entry σ.toRingHom X.1).mp
         X.2.2 (embedHalf k) (Fin.rev (embedHalf k))
       simpa [Fin.rev_rev] using hs⟩)
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl
  invFun uv :=
    ⟨mkBorelUnipMat n σ uv.1 uv.2, by
      refine ⟨fun i j hij ↦ ?_, ?_⟩
      · have hni : ¬ i < j := not_lt_of_ge hij
        simp [mkBorelUnipMat, hni]
      · rw [isAntiDiagSkewHermitian_iff_entry]
        intro i j
        change mkBorelUnipMat n σ uv.1 uv.2 i j +
          σ (mkBorelUnipMat n σ uv.1 uv.2 (Fin.rev j) (Fin.rev i)) = 0
        by_cases hij : i < j
        · rcases lt_trichotomy j (Fin.rev i) with hlt | heq | hgt
          · have hri : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
            have hnlt : ¬ Fin.rev i < j := not_lt_of_ge (le_of_lt hlt)
            simp only [mkBorelUnipMat, of_apply, Fin.rev_rev, hij, hlt, hri, hnlt, and_self,
              and_false, ↓reduceDIte, map_neg, hσ _]
            exact add_neg_cancel _
          · subst heq
            have hn1 : ¬ i.rev < i.rev := lt_irrefl _
            have hmem := (uv.2 ⟨i.val, (lt_rev_self_iff i).mp hij⟩).2
            rw [mem_skewTraceZero] at hmem
            simpa only [mkBorelUnipMat, of_apply, Fin.rev_rev, hij, hn1, and_false, and_true,
              ↓reduceDIte] using hmem
          · have hn1 : ¬ j < Fin.rev i := not_lt_of_ge (le_of_lt hgt)
            have hri : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
            simp only [mkBorelUnipMat, of_apply, Fin.rev_rev, hij, hgt, hn1, hri, and_self,
              and_false, ↓reduceDIte]
            ring
        · have hn' : ¬ Fin.rev j < Fin.rev i :=
            not_lt_of_ge (Fin.rev_le_rev.mpr (le_of_not_gt hij))
          simp [mkBorelUnipMat, hij, hn']⟩
  left_inv X := by
    ext i j
    by_cases hij : i < j
    · rcases lt_trichotomy j (Fin.rev i) with hlt | heq | hgt
      · simp [mkBorelUnipMat, hij, hlt]
      · subst heq
        simp [mkBorelUnipMat, hij, embedHalf]
      · have hn1 : ¬ j < Fin.rev i := not_lt_of_ge (le_of_lt hgt)
        have hs :=
          (isAntiDiagSkewHermitian_iff_entry σ.toRingHom X.1).mp X.2.2 (Fin.rev j) (Fin.rev i)
        simp only [Fin.rev_rev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
        have hval : X.1 i j = -σ (X.1 (Fin.rev j) (Fin.rev i)) := by
          have hadd := congr_arg σ hs
          rw [map_add, map_zero, hσ _] at hadd
          exact eq_neg_of_add_eq_zero_right hadd
        simp [mkBorelUnipMat, hij, hgt, hn1, hval]
    · simp [mkBorelUnipMat, hij, X.2.1 i j (le_of_not_gt hij)]
  right_inv uv := by
    refine Prod.ext (funext fun p ↦ ?_) (funext fun k ↦ Subtype.ext ?_)
    · have hp := (Finset.mem_filter.mp p.2).2
      simp [mkBorelUnipMat, hp.1, hp.2]
    · have hik : embedHalf k < Fin.rev (embedHalf k) := (lt_rev_self_iff _).mpr k.isLt
      have hn1 : ¬ Fin.rev (embedHalf k) < Fin.rev (embedHalf k) := lt_irrefl _
      change mkBorelUnipMat n σ uv.1 uv.2 (embedHalf k) (Fin.rev (embedHalf k)) = (uv.2 k).1
      simp only [mkBorelUnipMat, of_apply, hik, hn1, and_false, and_true, ↓reduceDIte]
      rfl

/-- Diagonal entry of the split Cartan torus element
$\mathrm{diag}(a_0, \dots, a_{r-1}, [1], a_{r-1}^{-1}, \dots, a_0^{-1})$ of quasi-split
$U(n)(F)$. -/
def splitCartanEntry {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ) (i : Fin n) : Fˣ :=
  if h : (i : ℕ) < n / 2 then a ⟨i.val, h⟩
  else if h' : (Fin.rev i : ℕ) < n / 2 then (a ⟨(Fin.rev i).val, h'⟩)⁻¹
  else 1

/-- Diagonal matrix embedding $A(F) \hookrightarrow \mathrm{Mat}_{n \times n}(E)$ of the maximally
$F$-split Cartan torus of quasi-split $U(n)$. -/
def splitCartanDiag (n : ℕ) {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (a : Fin (n / 2) → Fˣ) : Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal fun i ↦ algebraMap F E (splitCartanEntry a i : F)

private lemma splitCartanEntry_of_lt {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    (i : Fin n) (hi : (i : ℕ) < n / 2) : splitCartanEntry a i = a ⟨i.val, hi⟩ := by
  unfold splitCartanEntry
  split_ifs
  rfl

private lemma splitCartanEntry_of_rev_lt {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    (j : Fin n) (hj : (Fin.rev j : ℕ) < n / 2) :
    splitCartanEntry a j = (a ⟨(Fin.rev j).val, hj⟩)⁻¹ := by
  have hnj : ¬ (j : ℕ) < n / 2 := by
    rw [Fin.val_rev] at hj
    omega
  unfold splitCartanEntry
  split_ifs
  rfl

private lemma splitCartanEntry_of_mid {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    (m : Fin n) (h1 : ¬ (m : ℕ) < n / 2) (h2 : ¬ (Fin.rev m : ℕ) < n / 2) :
    splitCartanEntry a m = 1 := by
  unfold splitCartanEntry
  split_ifs
  rfl

private lemma splitCartanEntry_inv {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    (i : Fin n) : splitCartanEntry a⁻¹ i = (splitCartanEntry a i)⁻¹ := by
  unfold splitCartanEntry
  split_ifs with h1 h2
  · rfl
  · simp
  · simp

/-- Multiplicativity of `splitCartanDiag` with respect to pointwise inverse. -/
@[simp]
lemma splitCartanDiag_mul_inv (n : ℕ) {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (a : Fin (n / 2) → Fˣ) :
    splitCartanDiag n (E := E) a * splitCartanDiag n (E := E) a⁻¹ = 1 := by
  rw [splitCartanDiag, splitCartanDiag, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin n) (α := E) with i
  rw [splitCartanEntry_inv, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

/-- Every split Cartan element `splitCartanDiag n a` preserves $J_n$. -/
theorem splitCartanDiag_unitary (n : ℕ) {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (σ : E →ₐ[F] E) (a : Fin (n / 2) → Fˣ) :
    conjTrans σ.toRingHom (splitCartanDiag n (E := E) a) * antiDiagMat n E *
        splitCartanDiag n (E := E) a = antiDiagMat n E := by
  have hself : conjTrans σ.toRingHom (splitCartanDiag n (E := E) a) =
      splitCartanDiag n (E := E) a := by
    ext i j
    by_cases hij : j = i
    · subst hij
      simp [splitCartanDiag]
    · simp [splitCartanDiag, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hrev : ∀ i : Fin n, splitCartanEntry a i * splitCartanEntry a (Fin.rev i) = 1 := by
    intro i
    by_cases hi : (i : ℕ) < n / 2
    · have hr : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using hi
      rw [splitCartanEntry_of_lt a i hi, splitCartanEntry_of_rev_lt a (Fin.rev i) hr]
      simp
    · by_cases hr : (Fin.rev i : ℕ) < n / 2
      · rw [splitCartanEntry_of_rev_lt a i hr, splitCartanEntry_of_lt a (Fin.rev i) hr]
        simp
      · have hrr : ¬ (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using hi
        rw [splitCartanEntry_of_mid a i hi hr, splitCartanEntry_of_mid a (Fin.rev i) hr hrr,
          mul_one]
  rw [hself]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [splitCartanDiag, diagonal_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [diagonal_apply_eq, antiDiagMat_apply]
      by_cases hj : j = Fin.rev i
      · subst hj
        simp only [↓reduceIte, mul_one]
        rw [← map_mul, ← Units.val_mul, hrev, Units.val_one, map_one]
      · simp [hj]
    · exact fun k _ hki ↦ by rw [diagonal_apply_ne _ (Ne.symm hki), zero_mul]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  · exact fun k _ hkj ↦ by rw [splitCartanDiag, diagonal_apply_ne _ hkj, mul_zero]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

private lemma ad_splitCartanDiag_entry (n : ℕ) {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (a : Fin (n / 2) → Fˣ) (X : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    (splitCartanDiag n (E := E) a * X * splitCartanDiag n (E := E) a⁻¹) i j =
      ((splitCartanEntry a i * (splitCartanEntry a j)⁻¹ : Fˣ) : F) • X i j := by
  simp only [splitCartanDiag, mul_diagonal, diagonal_mul, splitCartanEntry_inv,
    Algebra.smul_def, Units.val_mul, map_mul]
  ring

/-- Adjoint scaling by $a_i a_j^{-1}$ on short difference-root coordinates $(i, j)$ and partner
$(\mathrm{rev}(j), \mathrm{rev}(i))$ for $i < j < \lfloor n / 2 \rfloor$. -/
theorem ad_splitCartanDiag_short_diff (n : ℕ) {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (a : Fin (n / 2) → Fˣ) (X : Matrix (Fin n) (Fin n) E)
    (i j : Fin n) (hi : (i : ℕ) < n / 2) (hj : (j : ℕ) < n / 2) :
    let d := splitCartanDiag n (E := E) a
    let d_inv := splitCartanDiag n (E := E) a⁻¹
    let w : F := ((a ⟨i.val, hi⟩ * (a ⟨j.val, hj⟩)⁻¹ : Fˣ) : F)
    (d * X * d_inv) i j = w • X i j ∧
      (d * X * d_inv) (Fin.rev j) (Fin.rev i) = w • X (Fin.rev j) (Fin.rev i) := by
  dsimp only
  rw [ad_splitCartanDiag_entry, ad_splitCartanDiag_entry]
  have hri : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using hi
  have hrj : (Fin.rev (Fin.rev j) : ℕ) < n / 2 := by simpa using hj
  rw [splitCartanEntry_of_lt a i hi, splitCartanEntry_of_lt a j hj,
    splitCartanEntry_of_rev_lt a (Fin.rev j) hrj, splitCartanEntry_of_rev_lt a (Fin.rev i) hri]
  refine ⟨rfl, ?_⟩
  congr 1
  congr 1
  simp [Fin.rev_rev, mul_comm]

/-- Adjoint scaling by $a_i a_{\mathrm{rev}(j)}$ on short sum-root coordinates $(i, j)$ whenever
$i < \lfloor n / 2 \rfloor$ and $\mathrm{rev}(j) < \lfloor n / 2 \rfloor$. -/
theorem ad_splitCartanDiag_short_upper (n : ℕ) {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (a : Fin (n / 2) → Fˣ) (X : Matrix (Fin n) (Fin n) E)
    (i j : Fin n) (hi : (i : ℕ) < n / 2) (hj : (Fin.rev j : ℕ) < n / 2) :
    (splitCartanDiag n (E := E) a * X * splitCartanDiag n (E := E) a⁻¹) i j =
      ((a ⟨i.val, hi⟩ * a ⟨(Fin.rev j).val, hj⟩ : Fˣ) : F) • X i j := by
  rw [ad_splitCartanDiag_entry, splitCartanEntry_of_lt a i hi, splitCartanEntry_of_rev_lt a j hj,
    inv_inv]

/-- Adjoint scaling by $a_i$ on middle-column root coordinates $(i, r)$ and $(r, \mathrm{rev}(i))$
when $n = 2r + 1$ is odd and $i < r$. -/
theorem ad_splitCartanDiag_short_mid {r : ℕ} {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (a : Fin ((2 * r + 1) / 2) → Fˣ)
    (X : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) E)
    (i : Fin (2 * r + 1)) (hi : (i : ℕ) < (2 * r + 1) / 2) :
    let mid : Fin (2 * r + 1) := ⟨r, by omega⟩
    let d := splitCartanDiag (2 * r + 1) (E := E) a
    let d_inv := splitCartanDiag (2 * r + 1) (E := E) a⁻¹
    let w : F := (a ⟨i.val, hi⟩ : F)
    (d * X * d_inv) i mid = w • X i mid ∧
      (d * X * d_inv) mid (Fin.rev i) = w • X mid (Fin.rev i) := by
  dsimp only
  rw [ad_splitCartanDiag_entry, ad_splitCartanDiag_entry]
  let mid : Fin (2 * r + 1) := ⟨r, by omega⟩
  have hmid1 : ¬ (mid : ℕ) < (2 * r + 1) / 2 := by
    change ¬ r < (2 * r + 1) / 2
    omega
  have hmid2 : ¬ (Fin.rev mid : ℕ) < (2 * r + 1) / 2 := by
    rw [Fin.val_rev]
    change ¬ 2 * r + 1 - (r + 1) < (2 * r + 1) / 2
    omega
  have hri : (Fin.rev (Fin.rev i) : ℕ) < (2 * r + 1) / 2 := by simpa using hi
  rw [splitCartanEntry_of_lt a i hi, splitCartanEntry_of_mid a mid hmid1 hmid2,
    splitCartanEntry_of_rev_lt a (Fin.rev i) hri]
  refine ⟨by simp, ?_⟩
  congr 1
  congr 1
  simp [Fin.rev_rev]

/-- Adjoint scaling by $a_i^2$ on long anti-diagonal root coordinates $(i, \mathrm{rev}(i))$ for
$i < \lfloor n / 2 \rfloor$. -/
theorem ad_splitCartanDiag_long_antiDiag (n : ℕ) {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (a : Fin (n / 2) → Fˣ) (X : Matrix (Fin n) (Fin n) E)
    (i : Fin n) (hi : (i : ℕ) < n / 2) :
    (splitCartanDiag n (E := E) a * X * splitCartanDiag n (E := E) a⁻¹) i (Fin.rev i) =
      (((a ⟨i.val, hi⟩) ^ 2 : Fˣ) : F) • X i (Fin.rev i) := by
  have hrev : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using hi
  simpa [sq, Fin.rev_rev] using ad_splitCartanDiag_short_upper n a X i (Fin.rev i) hi hrev

/-! ### Part 3: Unified Inert-Prime Modulus $\delta_B$ and Half-Modulus $\delta_B^{1/2}$ -/

/-- Explicit restricted-root multiplicity valuation sum on a split Cartan cocharacter
$\lambda : \mathrm{Fin}\,\lfloor n / 2 \rfloor \to \mathbb{Z}$. -/
def borelRootWeightSum (n : ℕ) (lam : Fin (n / 2) → ℤ) : ℤ :=
  ∑ i : Fin (n / 2),
    ((∑ j ∈ Finset.Ioi i, (2 * (lam i - lam j) + 2 * (lam i + lam j))) +
      2 * ((n % 2 : ℕ) : ℤ) * lam i + 2 * lam i)

/-- Closed-form inert-prime Borel modulus exponent $\sum_{k=0}^{r-1} 2(n - 1 - 2k)\lambda_k$. -/
def inertModulusExp (n : ℕ) (lam : Fin (n / 2) → ℤ) : ℤ :=
  ∑ k : Fin (n / 2), 2 * ((n : ℤ) - 1 - 2 * (k : ℤ)) * lam k

/-- Exact integer half-modulus exponent $\sum_{k=0}^{r-1} (n - 1 - 2k)\lambda_k$ of quasi-split
$U(n)(F_v)$ at an inert prime $q_E = q^2$. -/
def inertHalfModulusExp (n : ℕ) (lam : Fin (n / 2) → ℤ) : ℤ :=
  ∑ k : Fin (n / 2), ((n : ℤ) - 1 - 2 * (k : ℤ)) * lam k

/-- Unified parity-independent identity equating `borelRootWeightSum` with `inertModulusExp`. -/
theorem borelRootWeightSum_eq_inertModulusExp (n : ℕ) (lam : Fin (n / 2) → ℤ) :
    borelRootWeightSum n lam = inertModulusExp n lam := by
  rw [borelRootWeightSum, inertModulusExp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpair : ∀ j ∈ Finset.Ioi i, 2 * (lam i - lam j) + 2 * (lam i + lam j) = 4 * lam i :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
  have hi : (i : ℕ) < n / 2 := i.isLt
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.mul_comm (n / 2) 2 ▸ Nat.div_add_mod' n 2
  have hcoef : ((n / 2 - 1 - (i : ℕ) : ℕ) : ℤ) * 4 + 2 * ((n % 2 : ℕ) : ℤ) + 2 =
      2 * ((n : ℤ) - 1 - 2 * (i : ℤ)) := by omega
  calc
    ((n / 2 - 1 - (i : ℕ) : ℕ) : ℤ) * (4 * lam i) + 2 * ((n % 2 : ℕ) : ℤ) * lam i + 2 * lam i
        = (((n / 2 - 1 - (i : ℕ) : ℕ) : ℤ) * 4 + 2 * ((n % 2 : ℕ) : ℤ) + 2) * lam i := by ring
    _ = 2 * ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i := by rw [hcoef]

/-- Exact integer halving $2 \cdot \mathrm{inertHalfModulusExp}(n, \lambda) =
\mathrm{inertModulusExp}(n, \lambda)$. -/
@[simp]
theorem two_mul_inertHalfModulusExp (n : ℕ) (lam : Fin (n / 2) → ℤ) :
    2 * inertHalfModulusExp n lam = inertModulusExp n lam := by
  rw [inertHalfModulusExp, inertModulusExp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Rank-$1$ evaluation of `inertHalfModulusExp` for $U(2)$. -/
@[simp]
lemma inertHalfModulusExp_two (lam : Fin 1 → ℤ) :
    inertHalfModulusExp 2 lam = lam 0 := by
  change ∑ k : Fin 1, ((2 : ℤ) - 1 - 2 * (k : ℤ)) * lam k = lam 0
  rw [Fin.sum_univ_one]
  simp

/-- Rank-$1$ evaluation of `inertHalfModulusExp` for $U(3)$. -/
@[simp]
lemma inertHalfModulusExp_three (lam : Fin 1 → ℤ) :
    inertHalfModulusExp 3 lam = 2 * lam 0 := by
  change ∑ k : Fin 1, ((3 : ℤ) - 1 - 2 * (k : ℤ)) * lam k = 2 * lam 0
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  ring

/-- Evaluation of `inertHalfModulusExp` on the first fundamental cocharacter $(1, 0, \dots, 0)$ for
$n \ge 2$. -/
lemma inertHalfModulusExp_single_zero (n : ℕ) (hn : 2 ≤ n) :
    inertHalfModulusExp n (fun k : Fin (n / 2) ↦ if (k : ℕ) = 0 then 1 else 0) =
      (n : ℤ) - 1 := by
  have hr : 0 < n / 2 := by omega
  rw [inertHalfModulusExp, Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    simp [hk0]
  · exact fun hc ↦ False.elim (hc (Finset.mem_univ _))

private lemma inertHalfModulusExp_add (n : ℕ) (lam₁ lam₂ : Fin (n / 2) → ℤ) :
    inertHalfModulusExp n (lam₁ + lam₂) =
      inertHalfModulusExp n lam₁ + inertHalfModulusExp n lam₂ := by
  simp only [inertHalfModulusExp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Unramified base-change embedding $\mathrm{BC} : X_*(A) \to X_*(T_{\mathrm{GL}_n})$. -/
def baseChangeCochar (n : ℕ) (lam : Fin (n / 2) → ℤ) (i : Fin n) : ℤ :=
  if h : (i : ℕ) < n / 2 then lam ⟨i.val, h⟩
  else if h' : (Fin.rev i : ℕ) < n / 2 then -lam ⟨(Fin.rev i).val, h'⟩
  else 0

/-- Anti-symmetry $\mathrm{BC}(\lambda)_{\mathrm{rev}(i)} = -\mathrm{BC}(\lambda)_i$. -/
@[simp]
lemma baseChangeCochar_rev (n : ℕ) (lam : Fin (n / 2) → ℤ) (i : Fin n) :
    baseChangeCochar n lam (Fin.rev i) = -baseChangeCochar n lam i := by
  unfold baseChangeCochar
  by_cases hi : (i : ℕ) < n / 2
  · have hnr : ¬ (Fin.rev i : ℕ) < n / 2 := by
      rw [Fin.val_rev]
      omega
    have hrr : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using hi
    split_ifs
    simp [Fin.rev_rev]
  · by_cases hr : (Fin.rev i : ℕ) < n / 2
    · split_ifs
      simp
    · have hrr : ¬ (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using hi
      split_ifs
      simp

/-- Positive-root pairing sum $\sum_{i < j} (\mu_i - \mu_j)$ of $\mathrm{GL}_n$. -/
def glPosRootSum (n : ℕ) (mu : Fin n → ℤ) : ℤ :=
  ∑ p ∈ strictUpperPairs n, (mu p.1 - mu p.2)

/-- Weyl-vector identity $\sum_{i < j} (\mu_i - \mu_j) = \sum_{m=0}^{n-1} (n - 1 - 2m)\mu_m$. -/
theorem glPosRootSum_eq_weightedSum (n : ℕ) (mu : Fin n → ℤ) :
    glPosRootSum n mu = ∑ m : Fin n, ((n : ℤ) - 1 - 2 * (m : ℤ)) * mu m := by
  rw [glPosRootSum, Finset.sum_sub_distrib]
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) =
      Finset.univ ×ˢ (Finset.univ : Finset (Fin n)) := rfl
  have hleft : (∑ p ∈ strictUpperPairs n, mu p.1) =
      ∑ m : Fin n, ((n - 1 - (m : ℕ) : ℕ) : ℤ) * mu m := by
    rw [strictUpperPairs, huniv, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only
    rw [← Finset.sum_filter]
    have hs : Finset.univ.filter (fun j : Fin n ↦ m < j) = Finset.Ioi m := by
      ext j
      simp
    rw [hs, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
  have hright : (∑ p ∈ strictUpperPairs n, mu p.2) = ∑ m : Fin n, ((m : ℕ) : ℤ) * mu m := by
    rw [strictUpperPairs, huniv, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only
    rw [← Finset.sum_filter]
    have hs : Finset.univ.filter (fun i : Fin n ↦ i < m) = Finset.Iio m := by
      ext i
      simp
    rw [hs, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : (m : ℕ) < n := m.isLt
  have hcast : ((n - 1 - (m : ℕ) : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) - 1 - 2 * (m : ℤ) := by omega
  rw [← sub_mul, hcast]

/-- Restriction of `glPosRootSum` along `baseChangeCochar` equals `inertModulusExp`. -/
theorem glPosRootSum_baseChangeCochar (n : ℕ) (lam : Fin (n / 2) → ℤ) :
    glPosRootSum n (baseChangeCochar n lam) = inertModulusExp n lam := by
  rw [glPosRootSum_eq_weightedSum]
  let f : Fin n → ℤ := fun m ↦ ((n : ℤ) - 1 - 2 * (m : ℤ)) * baseChangeCochar n lam m
  have hrev_eq : ∀ m : Fin n, f (Fin.rev m) = f m := by
    intro m
    dsimp only [f]
    rw [baseChangeCochar_rev, Fin.val_rev]
    have hm : (m : ℕ) < n := m.isLt
    have hc : ((n - ((m : ℕ) + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - (m : ℤ) := by omega
    rw [hc]
    ring
  have hsplit : (∑ m : Fin n, f m) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ (m : ℕ) < n / 2), f m) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m : ℕ) < n / 2), f m) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n ↦ (m : ℕ) < n / 2) f).symm
  have htop : (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ (m : ℕ) < n / 2), f m) =
      inertHalfModulusExp n lam := by
    symm
    refine Finset.sum_bij (fun (k : Fin (n / 2)) _ ↦ embedHalf k) ?_ ?_ ?_ ?_
    · exact fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
    · exact fun _ _ _ _ heq ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq)
    · exact fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩
    · exact fun k _ ↦ by simp [f, baseChangeCochar, embedHalf, k.isLt]
  have hbot_split :
      (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m : ℕ) < n / 2), f m) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ (Fin.rev m : ℕ) < n / 2), f m) +
          (∑ m ∈ Finset.univ.filter
            (fun m : Fin n ↦ ¬ (m : ℕ) < n / 2 ∧ ¬ (Fin.rev m : ℕ) < n / 2), f m) := by
    rw [← Finset.sum_union]
    · congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      refine ⟨fun hnm ↦ ?_, ?_⟩
      · by_cases hr : (Fin.rev m : ℕ) < n / 2
        · exact Or.inl hr
        · exact Or.inr ⟨hnm, hr⟩
      · rintro (hr | ⟨hnm, _⟩)
        · rw [Fin.val_rev] at hr
          omega
        · exact hnm
    · rw [Finset.disjoint_left]
      exact fun m h1 h2 ↦ (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hmid_zero :
      (∑ m ∈ Finset.univ.filter
        (fun m : Fin n ↦ ¬ (m : ℕ) < n / 2 ∧ ¬ (Fin.rev m : ℕ) < n / 2), f m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have h := (Finset.mem_filter.mp hm).2
      have h1 : ¬ (m : ℕ) < n / 2 := h.1
      have h2 : ¬ (Fin.rev m : ℕ) < n / 2 := h.2
      have hb : baseChangeCochar n lam m = 0 := by
        unfold baseChangeCochar
        split_ifs
        rfl
      simp [f, hb]
  have hbot : (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ (Fin.rev m : ℕ) < n / 2), f m) =
      inertHalfModulusExp n lam := by
    rw [← htop]
    refine Finset.sum_bij (fun m _ ↦ Fin.rev m) ?_ ?_ ?_ ?_
    · exact fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
    · exact fun _ _ _ _ h ↦ Fin.rev_injective h
    · exact fun m hm ↦ ⟨Fin.rev m, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩, Fin.rev_rev m⟩
    · exact fun m _ ↦ (hrev_eq m).symm
  change ∑ m : Fin n, f m = inertModulusExp n lam
  rw [hsplit, hbot_split, hmid_zero, add_zero, htop, hbot, ← two_mul, two_mul_inertHalfModulusExp]

/-- Multiplicative half-modulus character $\delta_B^{1/2} : X_*(A) \to R^\times$ sending
$\lambda \mapsto \prod_{k=0}^{r-1} q^{(n - 1 - 2k)\lambda_k}$. -/
def inertHalfModulusHom (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ) :
    Multiplicative (Fin (n / 2) → ℤ) →* Rˣ where
  toFun m := ∏ k : Fin (n / 2), q ^ (((n : ℤ) - 1 - 2 * (k : ℤ)) * Multiplicative.toAdd m k)
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [toAdd_mul, Pi.add_apply, mul_add, zpow_add]

/-- Product-to-sum collapse equating `inertHalfModulusHom` with
$q^{\mathrm{inertHalfModulusExp}}$. -/
@[simp]
theorem inertHalfModulusHom_ofAdd_eq_zpow (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ)
    (lam : Fin (n / 2) → ℤ) :
    inertHalfModulusHom n q (Multiplicative.ofAdd lam) = q ^ inertHalfModulusExp n lam := by
  have hprod : ∀ s : Finset (Fin (n / 2)),
      (∏ k ∈ s, q ^ (((n : ℤ) - 1 - 2 * (k : ℤ)) * lam k)) =
        q ^ (∑ k ∈ s, ((n : ℤ) - 1 - 2 * (k : ℤ)) * lam k) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s _ ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
  exact hprod Finset.univ

/-- Full inert-prime Borel modulus character $\delta_B : X_*(A) \to R^\times$. -/
def inertModulusHom (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ) :
    Multiplicative (Fin (n / 2) → ℤ) →* Rˣ where
  toFun m := q ^ inertModulusExp n (Multiplicative.toAdd m)
  map_one' := by simp [inertModulusExp]
  map_mul' x y := by
    rw [toAdd_mul, ← two_mul_inertHalfModulusExp, ← two_mul_inertHalfModulusExp,
      ← two_mul_inertHalfModulusExp, inertHalfModulusExp_add, mul_add, zpow_add]

/-- Inert-prime $\mathrm{GL}_n(E_v)$ half-modulus character $\delta_{B_{\mathrm{GL}_n(E_v)}}^{1/2} :
X_*(T_{\mathrm{GL}_n}) \to R^\times$ at $q_E^{1/2} = q$. -/
def glInertHalfModulusHom (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ) :
    Multiplicative (Fin n → ℤ) →* Rˣ where
  toFun mu := q ^ glPosRootSum n (Multiplicative.toAdd mu)
  map_one' := by simp [glPosRootSum]
  map_mul' x y := by
    have hadd : glPosRootSum n (Multiplicative.toAdd x + Multiplicative.toAdd y) =
        glPosRootSum n (Multiplicative.toAdd x) + glPosRootSum n (Multiplicative.toAdd y) := by
      simp only [glPosRootSum_eq_weightedSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [toAdd_mul, hadd, zpow_add]

/-- Base-change modulus squaring identity
$\delta_{B_{\mathrm{GL}_n(E_v)}}^{1/2}(\mathrm{BC}(\lambda)) = \delta_{B_{U(n)}}(\lambda) =
(\delta_{B_{U(n)}}^{1/2}(\lambda))^2$. -/
theorem inertHalfModulus_gl_baseChange_sq (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ)
    (lam : Fin (n / 2) → ℤ) :
    glInertHalfModulusHom n q (Multiplicative.ofAdd (baseChangeCochar n lam)) =
        inertModulusHom n q (Multiplicative.ofAdd lam) ∧
      inertModulusHom n q (Multiplicative.ofAdd lam) =
        (inertHalfModulusHom n q (Multiplicative.ofAdd lam)) ^ 2 := by
  refine ⟨?_, ?_⟩
  · change q ^ glPosRootSum n (baseChangeCochar n lam) = q ^ inertModulusExp n lam
    rw [glPosRootSum_baseChangeCochar]
  · rw [inertHalfModulusHom_ofAdd_eq_zpow]
    change q ^ inertModulusExp n lam = (q ^ inertHalfModulusExp n lam) ^ 2
    rw [← two_mul_inertHalfModulusExp, mul_comm 2, zpow_mul, zpow_two, sq]

/-- Concrete root-multiplicity and inert half-modulus evaluations over $\mathbb{Q}$ at $q = 3$ and
$q = 5$ for $U(2), U(3), U(4)$. -/
theorem witness_u2_u3_u4_rat_moduli :
    let q3 : ℚˣ := Units.mk0 3 (by norm_num)
    let q5 : ℚˣ := Units.mk0 5 (by norm_num)
    (strictUpperPairs 2).card = 1 ∧
      (strictUpperPairs 3).card = 3 ∧
      (strictUpperPairs 4).card = 6 ∧
      ((inertHalfModulusHom 2 q3 (Multiplicative.ofAdd ![2]) : ℚˣ) : ℚ) = 9 ∧
      ((inertHalfModulusHom 3 q5 (Multiplicative.ofAdd ![1]) : ℚˣ) : ℚ) = 25 ∧
      ((inertHalfModulusHom 4 q3 (Multiplicative.ofAdd ![2, 1]) : ℚˣ) : ℚ) = 2187 := by
  refine ⟨card_strictUpperPairs 2, card_strictUpperPairs 3, card_strictUpperPairs 4, ?_, ?_, ?_⟩
  · rw [inertHalfModulusHom_ofAdd_eq_zpow, inertHalfModulusExp_two]
    norm_num
  · rw [inertHalfModulusHom_ofAdd_eq_zpow, inertHalfModulusExp_three]
    norm_num
  · rw [inertHalfModulusHom_ofAdd_eq_zpow]
    have hexp : inertHalfModulusExp 4 ![2, 1] = 7 := by
      change ∑ k : Fin 2, ((4 : ℤ) - 1 - 2 * (k : ℤ)) * (![2, 1] k) = 7
      rw [Fin.sum_univ_two]
      norm_num
    rw [hexp]
    norm_num

/-- Concrete nonzero ground Borelian unipotent matrices over $\mathbb{Q}$ in ranks $n = 3$ and
$n = 4$ (`E_{0,1} - E_{1,2}` and `E_{0,1} - E_{2,3}`), witnessing both `IsStrictUpperTriangular`
and `IsAntiDiagSkewHermitian`. -/
theorem witness_strictUpper_skewHermitian_rat :
    let X₃ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![0, 0, -1], ![0, 0, 0]]
    let X₄ : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0]]
    X₃ ≠ 0 ∧ IsStrictUpperTriangular X₃ ∧ IsAntiDiagSkewHermitian (RingHom.id ℚ) X₃ ∧
      X₄ ≠ 0 ∧ IsStrictUpperTriangular X₄ ∧ IsAntiDiagSkewHermitian (RingHom.id ℚ) X₄ := by
  let X₃ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![0, 0, -1], ![0, 0, 0]]
  let X₄ : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0]]
  have hX3_ne : X₃ ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1
    change (1 : ℚ) = 0 at h01
    norm_num at h01
  have hX4_ne : X₄ ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1
    change (1 : ℚ) = 0 at h01
    norm_num at h01
  have hup3 : IsStrictUpperTriangular X₃ := fun i j hij ↦ by
    fin_cases i
    · fin_cases j
      · rfl
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · fin_cases j
      · rfl
      · rfl
      · exact absurd hij (by decide)
    · fin_cases j
      · rfl
      · rfl
      · rfl
  have hup4 : IsStrictUpperTriangular X₄ := fun i j hij ↦ by
    fin_cases i
    · fin_cases j
      · rfl
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · fin_cases j
      · rfl
      · rfl
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd hij (by decide)
    · fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
  have hsk3 : IsAntiDiagSkewHermitian (RingHom.id ℚ) X₃ := by
    rw [isAntiDiagSkewHermitian_iff_entry]
    intro i j
    fin_cases i
    · fin_cases j
      · dsimp [X₃, Fin.rev]
        norm_num
      · dsimp [X₃, Fin.rev]
        norm_num
      · dsimp [X₃, Fin.rev]
        norm_num
    · fin_cases j
      · dsimp [X₃, Fin.rev]
        norm_num
      · dsimp [X₃, Fin.rev]
        norm_num
      · dsimp [X₃, Fin.rev]
        norm_num
    · fin_cases j
      · dsimp [X₃, Fin.rev]
        norm_num
      · dsimp [X₃, Fin.rev]
        norm_num
      · dsimp [X₃, Fin.rev]
        norm_num
  have hsk4 : IsAntiDiagSkewHermitian (RingHom.id ℚ) X₄ := by
    rw [isAntiDiagSkewHermitian_iff_entry]
    intro i j
    fin_cases i
    · fin_cases j
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
    · fin_cases j
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
    · fin_cases j
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
    · fin_cases j
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
      · dsimp [X₄, Fin.rev]
        norm_num
  exact ⟨hX3_ne, hup3, hsk3, hX4_ne, hup4, hsk4⟩

end UnramifiedUnitarySatake.InertCartanModulus

end
