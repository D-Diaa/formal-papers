module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.MeasureTheory.Constructions.Basic
import PaperLib.MeasureTheory.Constructions.BinaryExpansion

/-!
# The Dyadic Group, Dyadic Cubes, Haar Measure, and Binary Evaluation

This module develops the one-dimensional dyadic group $G = \mathbb{Z}_2^{\mathbb{N}}$ (`ℕ → ZMod 2`)
and its $d$-dimensional product $G^d$ (`Fin d → DyadicGroup`), the hierarchy of dyadic intervals
and dyadic cubes, coordinatewise XOR group translations, normalized Haar probability measures on $G$
and $G^d$, and the fine-to-real binary evaluation pushforwards onto $[0, 1]$ and $[0, 1]^d$:

1. **Carriers, Basis, Digits, and Dyadic Cubes**: Boolean-group identities on `DyadicGroup` and
   `Fin d → DyadicGroup`, Baire property on `Fin d → DyadicGroup`, standard unit vectors
   `dyadicBasis`, binary digit extraction `dyadicDigit`, rank-$k$ 1D dyadic intervals
   `dyadicGroupInterval`, rank-$k$ $d$-dimensional dyadic cubes `dyadicGroupCube`, and the predicate
   `IsDyadicGroupCube` with clopenness, compactness, measurability, and nonemptiness.
2. **Partition, Subdivision, Nestedness, Uniqueness, Basis, and Translation**: point-containing
   indices `dyadicPrefixIndex` and `dyadicCubeIndex`, disjointness of distinct rank-$k$ cubes,
   exact $2^d$-subdivision from rank $k$ to $k + 1$, coarse-to-fine inclusion characterization and
   nestedness dichotomy, uniqueness of $(k, m)$ for $d \ge 1$, countable topological basis of dyadic
   cubes, and XOR index `dyadicXorIndex` governing translations `(g + ·)` of dyadic cubes.
3. **Normalized Haar Measure and Binary Pushforward**: infinite-product Haar measure
   `dyadicGroupHaar1D` on $G$ and finite-product Haar measure `dyadicGroupHaar d` on $G^d$, exact
   masses $2^{-k}$ and $2^{-kd}$ on dyadic intervals and cubes, `IsAddLeftInvariant`,
   `IsNegInvariant`, and `IsAddHaarMeasure` instances, continuous binary evaluation maps
   `dyadicToUnitInterval` and `dyadicToUnitCube`, closed-interval/cube image formulas, countability
   of non-unique (eventually constant) binary expansions, and pushforward identities to restricted
   Lebesgue measure on $[0, 1]$ and $[0, 1]^d$.

## Main declarations

- `PaperLib.MeasureTheory.DyadicGroup`, `PaperLib.MeasureTheory.dyadicBasis`,
  `PaperLib.MeasureTheory.dyadicDigit`: the dyadic group $\mathbb{Z}_2^{\mathbb{N}}$, standard
  coordinate basis vectors, and binary digits in `ZMod 2`.
- `PaperLib.MeasureTheory.dyadicGroupInterval`, `PaperLib.MeasureTheory.dyadicGroupCube`,
  `PaperLib.MeasureTheory.IsDyadicGroupCube`: 1D dyadic intervals and $d$-dimensional dyadic cubes
  on $G^d$.
- `PaperLib.MeasureTheory.dyadicPrefixIndex`, `PaperLib.MeasureTheory.dyadicCubeIndex`,
  `PaperLib.MeasureTheory.dyadicXorIndex`: prefix indices and XOR translation indices of dyadic
  cubes.
- `PaperLib.MeasureTheory.dyadicGroupHaar1D`, `PaperLib.MeasureTheory.dyadicGroupHaar`: normalized
  Haar probability measures on $G$ and $G^d$.
- `PaperLib.MeasureTheory.dyadicToUnitInterval`, `PaperLib.MeasureTheory.dyadicToUnitCube`,
  `PaperLib.MeasureTheory.map_dyadicToUnitCube_dyadicGroupHaar`: binary evaluation maps to $[0, 1]$
  and $[0, 1]^d$ and the pushforward identity with restricted Lebesgue measure.
## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory PiNat ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Carriers, Basis, Digits, and Dyadic Cubes -/

section CarriersAndCubes

/-- The one-dimensional dyadic group $G = \mathbb{Z}_2^{\mathbb{N}}$, realized as sequences in
`ZMod 2` with coordinatewise addition, product topology, and product Borel $\sigma$-algebra. -/
abbrev DyadicGroup : Type := ℕ → ZMod 2

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl ((ZMod.val_eq_zero x).mp h)
  · exact Or.inr (ZMod.val_injective 2 h)

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod_two_neg_eq_self (x : ZMod 2) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod_two_add_self x)

/-- Every element of `DyadicGroup` has order at most $2$: $g + g = 0$. -/
lemma dyadicGroup_add_self (g : DyadicGroup) : g + g = 0 :=
  funext fun k ↦ zmod_two_add_self (g k)

/-- Negation on `DyadicGroup` is the identity: $-g = g$. -/
lemma dyadicGroup_neg_eq_self (g : DyadicGroup) : -g = g :=
  funext fun k ↦ zmod_two_neg_eq_self (g k)

/-- Subtraction on `DyadicGroup` coincides with addition: $g - h = g + h$. -/
lemma dyadicGroup_sub_eq_add (g h : DyadicGroup) : g - h = g + h := by
  rw [sub_eq_add_neg, dyadicGroup_neg_eq_self]

/-- Every element of `Fin d → DyadicGroup` satisfies $g + g = 0$. -/
lemma dyadicGroup_pi_add_self {d : ℕ} (g : Fin d → DyadicGroup) : g + g = 0 :=
  funext fun l ↦ dyadicGroup_add_self (g l)

/-- Negation on `Fin d → DyadicGroup` is the identity: $-g = g$. -/
lemma dyadicGroup_pi_neg_eq_self {d : ℕ} (g : Fin d → DyadicGroup) : -g = g :=
  funext fun l ↦ dyadicGroup_neg_eq_self (g l)

/-- Subtraction on `Fin d → DyadicGroup` coincides with addition: $g - h = g + h$. -/
lemma dyadicGroup_pi_sub_eq_add {d : ℕ} (g h : Fin d → DyadicGroup) : g - h = g + h := by
  rw [sub_eq_add_neg, dyadicGroup_pi_neg_eq_self]

/-- The $d$-dimensional dyadic group `Fin d → DyadicGroup` is a Baire space, being compact and
Hausdorff. -/
theorem baireSpace_dyadicGroup_pi (d : ℕ) : BaireSpace (Fin d → DyadicGroup) := inferInstance

/-- The $k$-th standard coordinate unit vector $e_k \in G$, equal to $1$ at index $k$ and $0$
elsewhere. -/
def dyadicBasis (k : ℕ) : DyadicGroup := Pi.single k 1

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicBasis`. -/
lemma dyadicBasis_def (k : ℕ) : dyadicBasis k = Pi.single k 1 := by rfl

/-- Coordinatewise formula for `PaperLib.MeasureTheory.dyadicBasis`. -/
lemma dyadicBasis_apply (k j : ℕ) : dyadicBasis k j = if j = k then 1 else 0 := by
  rw [dyadicBasis_def, Pi.single_apply]

/-- Evaluation of `dyadicBasis k` at coordinate `k` is $1$. -/
@[simp, grind =]
lemma dyadicBasis_self (k : ℕ) : dyadicBasis k k = 1 := by simp [dyadicBasis_def]

/-- Evaluation of `dyadicBasis k` at coordinate $j \ne k$ is $0$. -/
@[simp, grind =]
lemma dyadicBasis_of_ne {k j : ℕ} (h : j ≠ k) : dyadicBasis k j = 0 := by
  simp [dyadicBasis_def, h]

/-- Twice any dyadic basis vector is $0$: $2 \cdot e_k = 0$. -/
@[grind =]
lemma two_nsmul_dyadicBasis (k : ℕ) : 2 • dyadicBasis k = 0 := by
  rw [two_nsmul, dyadicGroup_add_self]

/-- The $j$-th binary digit $\lfloor n / 2^j \rfloor \bmod 2$ of $n \in \mathbb{N}$ as an element
of `ZMod 2`. -/
def dyadicDigit (n j : ℕ) : ZMod 2 := ((n / 2 ^ j) % 2 : ℕ)

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicDigit`. -/
lemma dyadicDigit_def (n j : ℕ) : dyadicDigit n j = ((n / 2 ^ j) % 2 : ℕ) := by rfl

/-- Natural-number representative `(dyadicDigit n j).val` equals `(n / 2 ^ j) % 2`. -/
@[simp, grind =]
lemma val_dyadicDigit (n j : ℕ) : (dyadicDigit n j).val = (n / 2 ^ j) % 2 := by
  rw [dyadicDigit_def, ZMod.val_natCast, Nat.mod_mod]

/-- Every binary digit of $0$ is $0$. -/
@[grind =]
lemma dyadicDigit_zero_left (j : ℕ) : dyadicDigit 0 j = 0 := by simp [dyadicDigit_def]

/-- The $0$-th binary digit of $n$ is `(n % 2 : ℕ)` in `ZMod 2`. -/
@[simp, grind =]
lemma dyadicDigit_zero_right (n : ℕ) : dyadicDigit n 0 = (n % 2 : ℕ) := by simp [dyadicDigit_def]

/-- For $n < 2^j$, the $j$-th binary digit `dyadicDigit n j` vanishes. -/
@[simp, grind =]
lemma dyadicDigit_of_lt_two_pow {n j : ℕ} (h : n < 2 ^ j) : dyadicDigit n j = 0 := by
  rw [dyadicDigit_def, Nat.div_eq_of_lt h]; simp

/-- Binary digits of $2^r a + b$ when $b < 2^r$: digits below $r$ come from $b$, and digits from
$r$ onwards come from $a$ shifted by $r$. -/
@[simp, grind =]
lemma dyadicDigit_two_pow_mul_add {r a b : ℕ} (hb : b < 2 ^ r) (j : ℕ) :
    dyadicDigit (2 ^ r * a + b) j =
      if j < r then dyadicDigit b j else dyadicDigit a (j - r) := by
  apply ZMod.val_injective
  by_cases hj : j < r
  · simp only [hj, ↓reduceIte, val_dyadicDigit]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hj
    have hpow : 2 ^ r * a + b = b + 2 ^ j * (2 * (2 ^ c * a)) := by
      rw [hc, pow_add, pow_succ]; ring
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos two_pos)]
    omega
  · simp only [hj, ↓reduceIte, val_dyadicDigit]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [Nat.add_sub_cancel_left, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (Nat.pow_pos two_pos), Nat.div_eq_of_lt hb, add_zero]

/-- Express `dyadicDigit n j` via `Nat.testBit n j`. -/
lemma dyadicDigit_eq_ite_testBit (n j : ℕ) :
    dyadicDigit n j = if n.testBit j then 1 else 0 := by
  apply ZMod.val_injective
  have htb : n.testBit j = ((n / 2 ^ j) % 2 != 0) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;>
    simp [val_dyadicDigit, htb, h, ZMod.val_one]

/-- `Nat.testBit n j` decides whether `dyadicDigit n j = 1`. -/
lemma testBit_eq_decide_dyadicDigit (n j : ℕ) :
    n.testBit j = decide (dyadicDigit n j = 1) := by
  rw [dyadicDigit_eq_ite_testBit]; cases n.testBit j <;> simp

/-- Two natural numbers $a, b < 2^k$ with the same binary digits at all positions $j < k$ are
equal. -/
lemma eq_of_dyadicDigit_eq {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j < k, dyadicDigit a j = dyadicDigit b j) : a = b := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < k
  · rw [testBit_eq_decide_dyadicDigit, testBit_eq_decide_dyadicDigit, h j hj]
  · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

/-- The 1D dyadic interval $I(k, m) \subseteq G$ of rank $k$, consisting of sequences whose first
$k$ coordinates spell out the $k$-bit big-endian binary representation of $m$. -/
def dyadicGroupInterval (k m : ℕ) : Set DyadicGroup :=
  {g | ∀ t < k, g t = dyadicDigit m (k - 1 - t)}

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicGroupInterval`. -/
lemma dyadicGroupInterval_def (k m : ℕ) :
    dyadicGroupInterval k m = {g | ∀ t < k, g t = dyadicDigit m (k - 1 - t)} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.dyadicGroupInterval`. -/
@[simp, grind =]
lemma mem_dyadicGroupInterval {k m : ℕ} {g : DyadicGroup} :
    g ∈ dyadicGroupInterval k m ↔ ∀ t < k, g t = dyadicDigit m (k - 1 - t) := Iff.rfl

/-- At rank $0$, every 1D dyadic interval is the whole group $G$. -/
@[simp, grind =]
lemma dyadicGroupInterval_zero (m : ℕ) : dyadicGroupInterval 0 m = Set.univ := by ext g; simp

/-- Express `dyadicGroupInterval k m` as a `PiNat.wordCylinder` of length $k$. -/
lemma dyadicGroupInterval_eq_wordCylinder (k m : ℕ) :
    dyadicGroupInterval k m =
      wordCylinder (List.ofFn fun t : Fin k ↦ dyadicDigit m (k - 1 - t.1)) := by
  ext g
  simp only [mem_dyadicGroupInterval, mem_wordCylinder_iff, List.length_ofFn]
  exact ⟨fun h i hi ↦ by rw [List.getElem_ofFn, h i hi],
    fun h i hi ↦ by simpa [List.getElem_ofFn] using h i hi⟩

/-- Every 1D dyadic interval in `DyadicGroup` is clopen. -/
lemma isClopen_dyadicGroupInterval (k m : ℕ) : IsClopen (dyadicGroupInterval k m) := by
  have heq : dyadicGroupInterval k m =
      ⋂ t : Fin k, (fun g : DyadicGroup ↦ g t.1) ⁻¹' {dyadicDigit m (k - 1 - t.1)} := by
    ext g; simp [Fin.forall_iff]
  rw [heq]
  exact isClopen_iInter_of_finite fun t ↦ (isClopen_discrete _).preimage (continuous_apply t.1)

/-- Every 1D dyadic interval in `DyadicGroup` is open. -/
lemma isOpen_dyadicGroupInterval (k m : ℕ) : IsOpen (dyadicGroupInterval k m) :=
  (isClopen_dyadicGroupInterval k m).isOpen

/-- Every 1D dyadic interval in `DyadicGroup` is closed. -/
lemma isClosed_dyadicGroupInterval (k m : ℕ) : IsClosed (dyadicGroupInterval k m) :=
  (isClopen_dyadicGroupInterval k m).isClosed

/-- Every 1D dyadic interval in `DyadicGroup` is compact. -/
lemma isCompact_dyadicGroupInterval (k m : ℕ) : IsCompact (dyadicGroupInterval k m) :=
  (isClosed_dyadicGroupInterval k m).isCompact

/-- Every 1D dyadic interval in `DyadicGroup` is Borel measurable. -/
lemma measurableSet_dyadicGroupInterval (k m : ℕ) : MeasurableSet (dyadicGroupInterval k m) :=
  (isOpen_dyadicGroupInterval k m).measurableSet

/-- Every 1D dyadic interval in `DyadicGroup` is nonempty. -/
lemma dyadicGroupInterval_nonempty (k m : ℕ) : (dyadicGroupInterval k m).Nonempty :=
  ⟨fun t ↦ if t < k then dyadicDigit m (k - 1 - t) else 0, fun t ht ↦ by simp [ht]⟩

/-- The $d$-dimensional dyadic cube $\Delta(k, m) = \prod_{l < d} I(k, m_l) \subseteq G^d$ of
rank $k$ and multi-index $m : \mathrm{Fin}\,d \to \mathbb{N}$. -/
def dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) : Set (Fin d → DyadicGroup) :=
  {g | ∀ l : Fin d, g l ∈ dyadicGroupInterval k (m l)}

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicGroupCube`. -/
lemma dyadicGroupCube_def (d k : ℕ) (m : Fin d → ℕ) :
    dyadicGroupCube d k m = {g | ∀ l : Fin d, g l ∈ dyadicGroupInterval k (m l)} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.dyadicGroupCube`. -/
@[simp, grind =]
lemma mem_dyadicGroupCube {d k : ℕ} {m : Fin d → ℕ} {g : Fin d → DyadicGroup} :
    g ∈ dyadicGroupCube d k m ↔ ∀ l : Fin d, g l ∈ dyadicGroupInterval k (m l) := Iff.rfl

/-- Express `dyadicGroupCube d k m` as the Cartesian product `Set.univ.pi` of 1D dyadic
intervals. -/
lemma dyadicGroupCube_eq_pi (d k : ℕ) (m : Fin d → ℕ) :
    dyadicGroupCube d k m = Set.univ.pi fun l : Fin d ↦ dyadicGroupInterval k (m l) := by
  ext g; simp

/-- At rank $0$, every $d$-dimensional dyadic cube is the whole space $G^d$. -/
@[simp, grind =]
lemma dyadicGroupCube_zero (d : ℕ) (m : Fin d → ℕ) : dyadicGroupCube d 0 m = Set.univ := by
  ext g; simp

/-- Every $d$-dimensional dyadic cube in $G^d$ is clopen. -/
lemma isClopen_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) : IsClopen (dyadicGroupCube d k m) := by
  have heq : dyadicGroupCube d k m =
      ⋂ l : Fin d, (fun g : Fin d → DyadicGroup ↦ g l) ⁻¹' dyadicGroupInterval k (m l) := by
    ext g; simp
  rw [heq]
  exact isClopen_iInter_of_finite fun l ↦
    (isClopen_dyadicGroupInterval k (m l)).preimage (continuous_apply l)

/-- Every $d$-dimensional dyadic cube in $G^d$ is open. -/
lemma isOpen_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) : IsOpen (dyadicGroupCube d k m) :=
  (isClopen_dyadicGroupCube d k m).isOpen

/-- Every $d$-dimensional dyadic cube in $G^d$ is closed. -/
lemma isClosed_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) : IsClosed (dyadicGroupCube d k m) :=
  (isClopen_dyadicGroupCube d k m).isClosed

/-- Every $d$-dimensional dyadic cube in $G^d$ is compact. -/
lemma isCompact_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) : IsCompact (dyadicGroupCube d k m) :=
  (isClosed_dyadicGroupCube d k m).isCompact

/-- Every $d$-dimensional dyadic cube in $G^d$ is Borel measurable. -/
lemma measurableSet_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) :
    MeasurableSet (dyadicGroupCube d k m) := (isOpen_dyadicGroupCube d k m).measurableSet

/-- Every $d$-dimensional dyadic cube in $G^d$ is nonempty. -/
lemma dyadicGroupCube_nonempty (d k : ℕ) (m : Fin d → ℕ) : (dyadicGroupCube d k m).Nonempty :=
  ⟨fun l ↦ (dyadicGroupInterval_nonempty k (m l)).some,
    fun l ↦ (dyadicGroupInterval_nonempty k (m l)).some_mem⟩

/-- Predicate characterizing dyadic cubes $\Delta \subseteq G^d$ of some rank $k \in \mathbb{N}$
and canonical multi-index $m : \mathrm{Fin}\,d \to \mathbb{N}$ satisfying $m_l < 2^k$. -/
def IsDyadicGroupCube (d : ℕ) (Δ : Set (Fin d → DyadicGroup)) : Prop :=
  ∃ k : ℕ, ∃ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) ∧ Δ = dyadicGroupCube d k m

/-- Definitional formula for `PaperLib.MeasureTheory.IsDyadicGroupCube`. -/
lemma isDyadicGroupCube_def (d : ℕ) (Δ : Set (Fin d → DyadicGroup)) :
    IsDyadicGroupCube d Δ =
      (∃ k : ℕ, ∃ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) ∧ Δ = dyadicGroupCube d k m) := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.IsDyadicGroupCube`. -/
lemma isDyadicGroupCube_iff {d : ℕ} {Δ : Set (Fin d → DyadicGroup)} :
    IsDyadicGroupCube d Δ ↔
      ∃ k : ℕ, ∃ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) ∧ Δ = dyadicGroupCube d k m := Iff.rfl

/-- `dyadicGroupCube d k m` satisfies `IsDyadicGroupCube d` whenever $m_l < 2^k$ for all $l$. -/
lemma isDyadicGroupCube_dyadicGroupCube {d k : ℕ} {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    IsDyadicGroupCube d (dyadicGroupCube d k m) := ⟨k, m, hm, rfl⟩

/-- Every dyadic cube in $G^d$ is nonempty. -/
lemma IsDyadicGroupCube.nonempty {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : Δ.Nonempty := by
  rcases hΔ with ⟨k, m, -, rfl⟩; exact dyadicGroupCube_nonempty d k m

/-- The empty set is never a dyadic cube in $G^d$. -/
@[simp]
lemma not_isDyadicGroupCube_empty (d : ℕ) : ¬ IsDyadicGroupCube d ∅ :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Every dyadic cube in $G^d$ is clopen. -/
lemma IsDyadicGroupCube.isClopen {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : IsClopen Δ := by
  rcases hΔ with ⟨k, m, -, rfl⟩; exact isClopen_dyadicGroupCube d k m

/-- Every dyadic cube in $G^d$ is open. -/
lemma IsDyadicGroupCube.isOpen {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : IsOpen Δ := hΔ.isClopen.isOpen

/-- Every dyadic cube in $G^d$ is closed. -/
lemma IsDyadicGroupCube.isClosed {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : IsClosed Δ := hΔ.isClopen.isClosed

/-- Every dyadic cube in $G^d$ is compact. -/
lemma IsDyadicGroupCube.isCompact {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : IsCompact Δ := hΔ.isClosed.isCompact

/-- Every dyadic cube in $G^d$ is Borel measurable. -/
lemma IsDyadicGroupCube.measurableSet {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : MeasurableSet Δ := hΔ.isOpen.measurableSet

/-- The whole group $G^d$ is a dyadic cube (of rank $0$ and multi-index $0$). -/
@[simp]
lemma isDyadicGroupCube_univ (d : ℕ) : IsDyadicGroupCube d Set.univ :=
  ⟨0, 0, fun _ ↦ by simp, (dyadicGroupCube_zero d 0).symm⟩

end CarriersAndCubes

/-! ### Section 2: Partition, Nestedness, Uniqueness, Basis, and Translation -/

section PartitionAndTranslation

/-- The big-endian natural-number index $\sum_{t < k} g_t 2^{k - 1 - t} < 2^k$ of the unique
rank-$k$ dyadic interval containing $g \in G$. -/
def dyadicPrefixIndex (k : ℕ) (g : DyadicGroup) : ℕ :=
  ∑ t ∈ Finset.range k, (g t).val * 2 ^ (k - 1 - t)

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicPrefixIndex`. -/
lemma dyadicPrefixIndex_def (k : ℕ) (g : DyadicGroup) :
    dyadicPrefixIndex k g = ∑ t ∈ Finset.range k, (g t).val * 2 ^ (k - 1 - t) := by rfl

/-- At rank $0$, `dyadicPrefixIndex 0 g` vanishes. -/
@[simp, grind =]
lemma dyadicPrefixIndex_zero (g : DyadicGroup) : dyadicPrefixIndex 0 g = 0 := by
  simp [dyadicPrefixIndex_def]

/-- Step-one recursion for `dyadicPrefixIndex`: reading one additional coordinate doubles the
prefix index and adds `(g k).val`. -/
lemma dyadicPrefixIndex_succ (k : ℕ) (g : DyadicGroup) :
    dyadicPrefixIndex (k + 1) g = 2 * dyadicPrefixIndex k g + (g k).val := by
  rw [dyadicPrefixIndex_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    mul_one, dyadicPrefixIndex_def, Finset.mul_sum]
  refine congrArg (· + (g k).val) (Finset.sum_congr rfl fun t ht ↦ ?_)
  have hlt := Finset.mem_range.mp ht
  rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ]; ring

/-- `dyadicPrefixIndex k g` is strictly bounded by $2^k$. -/
lemma dyadicPrefixIndex_lt (k : ℕ) (g : DyadicGroup) : dyadicPrefixIndex k g < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hval : (g k).val < 2 := ZMod.val_lt (g k)
    rw [dyadicPrefixIndex_succ, pow_succ']; omega

/-- For $j < k$, the $j$-th binary digit of `dyadicPrefixIndex k g` recovers $g_{k - 1 - j}$. -/
@[simp, grind =]
lemma dyadicDigit_dyadicPrefixIndex {k j : ℕ} (hj : j < k) (g : DyadicGroup) :
    dyadicDigit (dyadicPrefixIndex k g) j = g (k - 1 - j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have hval : (g k).val < 2 ^ 1 := by simpa using ZMod.val_lt (g k)
    have hstep : dyadicPrefixIndex (k + 1) g = 2 ^ 1 * dyadicPrefixIndex k g + (g k).val := by
      simpa using dyadicPrefixIndex_succ k g
    rw [hstep, dyadicDigit_two_pow_mul_add hval]
    rcases j with _ | j
    · simp only [zero_lt_one, ↓reduceIte, dyadicDigit_zero_right, Nat.add_sub_cancel, Nat.sub_zero]
      rw [Nat.mod_eq_of_lt (ZMod.val_lt (g k)), ZMod.natCast_zmod_val]
    · have hj_not_lt : ¬ j + 1 < 1 := by omega
      have hjk : j < k := by omega
      simp only [hj_not_lt, ↓reduceIte, Nat.add_sub_cancel_right, ih hjk]
      exact congrArg g (by omega)

/-- Every $g \in G$ belongs to `dyadicGroupInterval k (dyadicPrefixIndex k g)`. -/
lemma self_mem_dyadicGroupInterval_dyadicPrefixIndex (k : ℕ) (g : DyadicGroup) :
    g ∈ dyadicGroupInterval k (dyadicPrefixIndex k g) := fun t ht ↦ by
  rw [dyadicDigit_dyadicPrefixIndex (by omega : k - 1 - t < k)]
  exact congrArg g (by omega)

/-- For $m < 2^k$, $g \in I(k, m)$ holds if and only if `dyadicPrefixIndex k g = m`. -/
lemma mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq {k m : ℕ} (hm : m < 2 ^ k)
    (g : DyadicGroup) :
    g ∈ dyadicGroupInterval k m ↔ dyadicPrefixIndex k g = m := by
  refine ⟨fun hg ↦ eq_of_dyadicDigit_eq (dyadicPrefixIndex_lt k g) hm fun j hj ↦ ?_,
    fun h ↦ h ▸ self_mem_dyadicGroupInterval_dyadicPrefixIndex k g⟩
  rw [dyadicDigit_dyadicPrefixIndex hj, hg (k - 1 - j) (by omega)]
  exact congrArg (dyadicDigit m) (by omega)

/-- Coarse-to-fine truncation of `dyadicPrefixIndex`: for $k \le k'$, dividing
`dyadicPrefixIndex k' g` by $2^{k' - k}$ recovers `dyadicPrefixIndex k g`. -/
lemma dyadicPrefixIndex_div_two_pow {k k' : ℕ} (hk : k ≤ k') (g : DyadicGroup) :
    dyadicPrefixIndex k' g / 2 ^ (k' - k) = dyadicPrefixIndex k g := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction s with
  | zero => simp
  | succ s ih =>
    have hval : (g (k + s)).val < 2 := ZMod.val_lt (g (k + s))
    rw [← add_assoc, dyadicPrefixIndex_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv2 : (2 * dyadicPrefixIndex (k + s) g + (g (k + s)).val) / 2 =
        dyadicPrefixIndex (k + s) g := by omega
    rw [hdiv2, ih (Nat.le_add_right k s)]

/-- Multi-index of the unique rank-$k$ dyadic cube in $G^d$ containing $g$. -/
def dyadicCubeIndex (d k : ℕ) (g : Fin d → DyadicGroup) (l : Fin d) : ℕ :=
  dyadicPrefixIndex k (g l)

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicCubeIndex`. -/
lemma dyadicCubeIndex_def (d k : ℕ) (g : Fin d → DyadicGroup) :
    dyadicCubeIndex d k g = fun l ↦ dyadicPrefixIndex k (g l) := by rfl

/-- Coordinatewise evaluation of `PaperLib.MeasureTheory.dyadicCubeIndex`. -/
@[simp, grind =]
lemma dyadicCubeIndex_apply (d k : ℕ) (g : Fin d → DyadicGroup) (l : Fin d) :
    dyadicCubeIndex d k g l = dyadicPrefixIndex k (g l) := by rfl

/-- Every coordinate of `dyadicCubeIndex d k g` is strictly less than $2^k$. -/
lemma dyadicCubeIndex_lt (d k : ℕ) (g : Fin d → DyadicGroup) (l : Fin d) :
    dyadicCubeIndex d k g l < 2 ^ k := dyadicPrefixIndex_lt k (g l)

/-- Every $g \in G^d$ lies in its canonical rank-$k$ cube
`dyadicGroupCube d k (dyadicCubeIndex d k g)`. -/
lemma self_mem_dyadicGroupCube_dyadicCubeIndex (d k : ℕ) (g : Fin d → DyadicGroup) :
    g ∈ dyadicGroupCube d k (dyadicCubeIndex d k g) :=
  fun l ↦ self_mem_dyadicGroupInterval_dyadicPrefixIndex k (g l)

/-- For canonical multi-indices $m_l < 2^k$, $g \in \Delta(k, m)$ holds if and only if
`dyadicCubeIndex d k g = m`. -/
lemma mem_dyadicGroupCube_iff_dyadicCubeIndex_eq {d k : ℕ} {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) (g : Fin d → DyadicGroup) :
    g ∈ dyadicGroupCube d k m ↔ dyadicCubeIndex d k g = m := by
  rw [mem_dyadicGroupCube, funext_iff]
  exact forall_congr' fun l ↦ mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq (hm l) (g l)

/-- Distinct canonical dyadic cubes of the same rank $k$ are disjoint. -/
theorem disjoint_dyadicGroupCube_of_ne {d k : ℕ} {m₁ m₂ : Fin d → ℕ}
    (hm₁ : ∀ l, m₁ l < 2 ^ k) (hm₂ : ∀ l, m₂ l < 2 ^ k) (hne : m₁ ≠ m₂) :
    Disjoint (dyadicGroupCube d k m₁) (dyadicGroupCube d k m₂) :=
  Set.disjoint_left.mpr fun g hg₁ hg₂ ↦
    hne (((mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm₁ g).mp hg₁).symm.trans
      ((mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm₂ g).mp hg₂))

/-- The $2^{kd}$ canonical dyadic cubes of rank $k$ cover $G^d$. -/
theorem iUnion_dyadicGroupCube_fin (d k : ℕ) :
    (⋃ m : Fin d → Fin (2 ^ k), dyadicGroupCube d k (fun l ↦ (m l).1)) = Set.univ := by
  ext g
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨fun l ↦ ⟨dyadicCubeIndex d k g l, dyadicCubeIndex_lt d k g l⟩,
    self_mem_dyadicGroupCube_dyadicCubeIndex d k g⟩

/-- **Exact $2^d$-Subdivision of Dyadic Cubes**: every canonical rank-$k$ dyadic cube decomposes as
the union of its $2^d$ child cubes of rank $k + 1$. -/
theorem dyadicGroupCube_eq_iUnion_succ {d k : ℕ} {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    dyadicGroupCube d k m =
      ⋃ σ : Fin d → Fin 2, dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) := by
  have hchild : ∀ σ : Fin d → Fin 2, ∀ l : Fin d, 2 * m l + (σ l).1 < 2 ^ (k + 1) := fun σ l ↦ by
    have hm_l := hm l; have hσ_l := (σ l).2; rw [pow_succ']; omega
  ext g
  simp only [mem_iUnion]
  rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm]
  constructor
  · intro hgm
    refine ⟨fun l ↦ ⟨(g l k).val, ZMod.val_lt (g l k)⟩, ?_⟩
    rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq (hchild _)]
    ext l
    rw [dyadicCubeIndex_apply, dyadicPrefixIndex_succ, ← dyadicCubeIndex_apply, hgm]
  · rintro ⟨σ, hgσ⟩
    rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq (hchild σ)] at hgσ
    ext l
    have hl := congr_fun hgσ l
    rw [dyadicCubeIndex_apply, dyadicPrefixIndex_succ] at hl
    have hval : (g l k).val < 2 := ZMod.val_lt (g l k)
    have hσ : (σ l).1 < 2 := (σ l).2
    rw [dyadicCubeIndex_apply]; omega

/-- The $2^d$ rank-$(k + 1)$ child cubes of $\Delta(k, m)$ are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicGroupCube_succ {d k : ℕ} {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) :
    Pairwise fun σ₁ σ₂ : Fin d → Fin 2 ↦
      Disjoint (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₁ l).1))
        (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₂ l).1)) := by
  have hchild : ∀ σ : Fin d → Fin 2, ∀ l : Fin d, 2 * m l + (σ l).1 < 2 ^ (k + 1) := fun σ l ↦ by
    have hm_l := hm l; have hσ_l := (σ l).2; rw [pow_succ']; omega
  intro σ₁ σ₂ hne
  refine disjoint_dyadicGroupCube_of_ne (hchild σ₁) (hchild σ₂) fun heq ↦ hne ?_
  ext l
  have hl := congr_fun heq l
  have h1 := (σ₁ l).2; have h2 := (σ₂ l).2; omega

/-- **Coarse-to-Fine Inclusion of Dyadic Cubes**: for $k \le k'$ and canonical multi-indices
$m_l < 2^k$, $m'_l < 2^{k'}$, we have $\Delta(k', m') \subseteq \Delta(k, m)$ if and only if
$\lfloor m'_l / 2^{k' - k} \rfloor = m_l$ for every coordinate $l$. -/
theorem dyadicGroupCube_subset_iff {d k k' : ℕ} {m m' : Fin d → ℕ}
    (hk : k ≤ k') (hm : ∀ l, m l < 2 ^ k) (hm' : ∀ l, m' l < 2 ^ k') :
    dyadicGroupCube d k' m' ⊆ dyadicGroupCube d k m ↔
      ∀ l, m' l / 2 ^ (k' - k) = m l := by
  constructor
  · intro hsub l
    obtain ⟨g, hg'⟩ := dyadicGroupCube_nonempty d k' m'
    have eq' := congr_fun ((mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm' g).mp hg') l
    have eq0 := congr_fun ((mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm g).mp (hsub hg')) l
    rw [← eq', ← eq0, dyadicCubeIndex_apply, dyadicCubeIndex_apply,
      dyadicPrefixIndex_div_two_pow hk]
  · intro hdiv g hg'
    rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm'] at hg'
    rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm]
    ext l
    rw [dyadicCubeIndex_apply, ← dyadicPrefixIndex_div_two_pow hk, ← dyadicCubeIndex_apply,
      hg', hdiv l]

/-- **Nestedness Dichotomy**: for $k \le k'$ and canonical multi-indices $m_l < 2^k$,
$m'_l < 2^{k'}$, the fine cube $\Delta(k', m')$ is either contained in or disjoint from the coarse
cube $\Delta(k, m)$. -/
theorem dyadicGroupCube_subset_or_disjoint_of_le {d k k' : ℕ} {m m' : Fin d → ℕ}
    (hk : k ≤ k') (hm : ∀ l, m l < 2 ^ k) (hm' : ∀ l, m' l < 2 ^ k') :
    dyadicGroupCube d k' m' ⊆ dyadicGroupCube d k m ∨
      Disjoint (dyadicGroupCube d k' m') (dyadicGroupCube d k m) := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨g, hg', hg⟩
  rw [dyadicGroupCube_subset_iff hk hm hm']
  intro l
  have eq' := congr_fun ((mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm' g).mp hg') l
  have eq0 := congr_fun ((mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm g).mp hg) l
  rw [← eq', ← eq0, dyadicCubeIndex_apply, dyadicCubeIndex_apply, dyadicPrefixIndex_div_two_pow hk]

/-- Double-rank subdivision inclusion: for $m_l < 2^r$ and $m'_l < 2^r$, the rank-$2r$ cube
$\Delta(2r, 2^r m + m')$ is contained in $\Delta(r, m)$. -/
theorem dyadicGroupCube_two_mul_subset {d r : ℕ} {m m' : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ r) (hm' : ∀ l, m' l < 2 ^ r) :
    dyadicGroupCube d (2 * r) (fun l ↦ 2 ^ r * m l + m' l) ⊆ dyadicGroupCube d r m := by
  have hbound : ∀ l, 2 ^ r * m l + m' l < 2 ^ (2 * r) := fun l ↦ by
    rw [show 2 ^ (2 * r) = 2 ^ r * 2 ^ r by rw [two_mul, pow_add]]
    nlinarith [hm l, hm' l]
  rw [dyadicGroupCube_subset_iff (by omega) hm hbound]
  intro l
  rw [show 2 * r - r = r by omega, Nat.mul_add_div (Nat.pow_pos two_pos),
    Nat.div_eq_of_lt (hm' l), add_zero]

/-- **Intersection Trichotomy for Dyadic Cubes**: for any two dyadic cubes $\Delta_1, \Delta_2$ in
$G^d$, either $\Delta_1 \cap \Delta_2 = \emptyset$, $\Delta_1 \cap \Delta_2 = \Delta_1$, or
$\Delta_1 \cap \Delta_2 = \Delta_2$. -/
theorem IsDyadicGroupCube.inter_trichotomy {d : ℕ} {Δ₁ Δ₂ : Set (Fin d → DyadicGroup)}
    (h₁ : IsDyadicGroupCube d Δ₁) (h₂ : IsDyadicGroupCube d Δ₂) :
    Δ₁ ∩ Δ₂ = ∅ ∨ Δ₁ ∩ Δ₂ = Δ₁ ∨ Δ₁ ∩ Δ₂ = Δ₂ := by
  rcases h₁ with ⟨k₁, m₁, hm₁, rfl⟩
  rcases h₂ with ⟨k₂, m₂, hm₂, rfl⟩
  rcases le_total k₁ k₂ with hk | hk
  · rcases dyadicGroupCube_subset_or_disjoint_of_le hk hm₁ hm₂ with hsub | hdisj
    · exact Or.inr (Or.inr (Set.inter_eq_right.mpr hsub))
    · exact Or.inl hdisj.symm.eq_bot
  · rcases dyadicGroupCube_subset_or_disjoint_of_le hk hm₂ hm₁ with hsub | hdisj
    · exact Or.inr (Or.inl (Set.inter_eq_left.mpr hsub))
    · exact Or.inl hdisj.eq_bot

/-- The intersection of any two dyadic cubes in $G^d$ is either empty or itself a dyadic cube. -/
theorem IsDyadicGroupCube.inter_eq_empty_or_isDyadicGroupCube {d : ℕ}
    {Δ₁ Δ₂ : Set (Fin d → DyadicGroup)}
    (h₁ : IsDyadicGroupCube d Δ₁) (h₂ : IsDyadicGroupCube d Δ₂) :
    Δ₁ ∩ Δ₂ = ∅ ∨ IsDyadicGroupCube d (Δ₁ ∩ Δ₂) := by
  rcases h₁.inter_trichotomy h₂ with hemp | heq₁ | heq₂
  · exact Or.inl hemp
  · exact Or.inr (heq₁.symm ▸ h₁)
  · exact Or.inr (heq₂.symm ▸ h₂)

private lemma not_dyadicGroupCube_eq_of_lt {d k₁ k₂ : ℕ} [NeZero d] {m₁ m₂ : Fin d → ℕ}
    (hk : k₁ < k₂) : dyadicGroupCube d k₁ m₁ ≠ dyadicGroupCube d k₂ m₂ := by
  intro heq
  let l₀ : Fin d := ⟨0, NeZero.pos d⟩
  obtain ⟨g₀, hg₀₂⟩ := dyadicGroupCube_nonempty d k₂ m₂
  have hg₀₁ : g₀ ∈ dyadicGroupCube d k₁ m₁ := heq ▸ hg₀₂
  let g₁ : Fin d → DyadicGroup :=
    Function.update g₀ l₀ (Function.update (g₀ l₀) k₁ (g₀ l₀ k₁ + 1))
  have hg₁₁ : g₁ ∈ dyadicGroupCube d k₁ m₁ := fun l t ht ↦ by
    by_cases hl : l = l₀
    · subst hl
      simp only [g₁, Function.update_self, Function.update_of_ne (ne_of_lt ht)]
      exact hg₀₁ l₀ t ht
    · simp only [g₁, Function.update_of_ne hl]
      exact hg₀₁ l t ht
  have h1 := hg₀₂ l₀ k₁ hk
  have h2 := (heq ▸ hg₁₁ : g₁ ∈ dyadicGroupCube d k₂ m₂) l₀ k₁ hk
  simp only [g₁, Function.update_self] at h2
  exact zero_ne_one (add_left_cancel (a := g₀ l₀ k₁) (by simpa using h1.trans h2.symm))

/-- **Uniqueness of Rank and Multi-Index**: for $d \ge 1$ (`[NeZero d]`) and canonical bounds
$m_{1, l} < 2^{k_1}$, $m_{2, l} < 2^{k_2}$, equality of dyadic cubes forces $k_1 = k_2$ and
$m_1 = m_2$. -/
theorem dyadicGroupCube_inj {d k₁ k₂ : ℕ} [NeZero d] {m₁ m₂ : Fin d → ℕ}
    (hm₁ : ∀ l, m₁ l < 2 ^ k₁) (hm₂ : ∀ l, m₂ l < 2 ^ k₂)
    (heq : dyadicGroupCube d k₁ m₁ = dyadicGroupCube d k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (not_dyadicGroupCube_eq_of_lt hlt heq).elim
    · rfl
    · exact (not_dyadicGroupCube_eq_of_lt hgt heq.symm).elim
  subst hk
  refine ⟨rfl, ?_⟩
  by_contra hne
  obtain ⟨g, hg⟩ := dyadicGroupCube_nonempty d k₁ m₁
  exact (disjoint_dyadicGroupCube_of_ne hm₁ hm₂ hne).le_bot ⟨hg, heq ▸ hg⟩

/-- **Local Neighborhood Basis of Dyadic Cubes**: for every open set $G \subseteq G^d$, point
$g \in G$, and rank threshold $K \in \mathbb{N}$, there exists $k \ge K$ such that the canonical
rank-$k$ cube around $g$ satisfies $\Delta(k, \mathrm{dyadicCubeIndex}\,d\,k\,g) \subseteq G$. -/
theorem exists_dyadicGroupCube_subset_of_isOpen {d : ℕ} {G : Set (Fin d → DyadicGroup)}
    (hG : IsOpen G) {g : Fin d → DyadicGroup} (hg : g ∈ G) (K : ℕ) :
    ∃ k ≥ K, dyadicGroupCube d k (dyadicCubeIndex d k g) ⊆ G := by
  have hnhds : G ∈ 𝓝 g := hG.mem_nhds hg
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, U, hU_nhds, hUG⟩ := hnhds
  have hcyl : ∀ l : Fin d, ∃ n : ℕ, wordCylinder (List.ofFn fun i : Fin n ↦ g l i) ⊆ U l :=
    fun l ↦ by
      obtain ⟨V, hVU, hV_open, hgV⟩ := mem_nhds_iff.mp (hU_nhds l)
      obtain ⟨n, hn⟩ := exists_prefix_wordCylinder_subset_of_isOpen hV_open hgV
      exact ⟨n, hn.trans hVU⟩
  choose n hn using hcyl
  let k : ℕ := max K (Finset.univ.sup n)
  refine ⟨k, le_max_left _ _, fun g' hg' ↦ hUG fun l _ ↦ hn l ?_⟩
  have hnl : n l ≤ k := le_trans (Finset.le_sup (Finset.mem_univ l)) (le_max_right _ _)
  rw [mem_wordCylinder_iff]
  intro i hi
  rw [List.length_ofFn] at hi
  have hik : i < k := lt_of_lt_of_le hi hnl
  rw [List.getElem_ofFn, hg' l i hik, self_mem_dyadicGroupCube_dyadicCubeIndex d k g l i hik]

/-- The family of canonical dyadic cubes forms a topological basis of $G^d$. -/
theorem isTopologicalBasis_isDyadicGroupCube (d : ℕ) :
    TopologicalSpace.IsTopologicalBasis {Δ : Set (Fin d → DyadicGroup) | IsDyadicGroupCube d Δ} :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hΔ ↦ hΔ.isOpen)
    (fun g G hg hG ↦ by
      obtain ⟨k, -, hk⟩ := exists_dyadicGroupCube_subset_of_isOpen hG hg 0
      exact ⟨dyadicGroupCube d k (dyadicCubeIndex d k g),
        isDyadicGroupCube_dyadicGroupCube (dyadicCubeIndex_lt d k g),
        self_mem_dyadicGroupCube_dyadicCubeIndex d k g, hk⟩)

/-- There are only countably many dyadic cubes in $G^d$. -/
theorem countable_setOf_isDyadicGroupCube (d : ℕ) :
    {Δ : Set (Fin d → DyadicGroup) | IsDyadicGroupCube d Δ}.Countable := by
  have heq : {Δ : Set (Fin d → DyadicGroup) | IsDyadicGroupCube d Δ} =
      Set.range fun p : Σ k : ℕ, Fin d → Fin (2 ^ k) ↦
        dyadicGroupCube d p.1 (fun l ↦ (p.2 l).1) := by
    ext Δ
    simp only [mem_ofPred_eq, isDyadicGroupCube_iff, mem_range, Sigma.exists]
    exact ⟨fun ⟨k, m, hm, hΔ⟩ ↦ ⟨k, fun l ↦ ⟨m l, hm l⟩, hΔ.symm⟩,
      fun ⟨k, m, hΔ⟩ ↦ ⟨k, fun l ↦ (m l).1, fun l ↦ (m l).2, hΔ.symm⟩⟩
  rw [heq]
  exact Set.countable_range _

/-- Every open set $G \subseteq G^d$ is the union `⋃₀ S` of a countable family `S` of dyadic
cubes. -/
theorem exists_countable_sUnion_isDyadicGroupCube_of_isOpen {d : ℕ}
    {G : Set (Fin d → DyadicGroup)} (hG : IsOpen G) :
    ∃ S : Set (Set (Fin d → DyadicGroup)),
      S.Countable ∧ (∀ Δ ∈ S, IsDyadicGroupCube d Δ) ∧ G = ⋃₀ S :=
  ⟨{Δ | IsDyadicGroupCube d Δ ∧ Δ ⊆ G},
    (countable_setOf_isDyadicGroupCube d).mono fun _ h ↦ h.1,
    fun _ h ↦ h.1,
    (isTopologicalBasis_isDyadicGroupCube d).open_eq_sUnion' hG⟩

/-- Every nonempty open set $G \subseteq G^d$ is a countable `ℕ`-indexed union of dyadic cubes. -/
theorem exists_nat_iUnion_isDyadicGroupCube_of_isOpen {d : ℕ}
    {G : Set (Fin d → DyadicGroup)} (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ Δ : ℕ → Set (Fin d → DyadicGroup),
      (∀ n, IsDyadicGroupCube d (Δ n)) ∧ G = ⋃ n : ℕ, Δ n := by
  obtain ⟨S, hS_cnt, hS_cube, hG_eq⟩ := exists_countable_sUnion_isDyadicGroupCube_of_isOpen hG
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sUnion_empty] at hG_eq
    exact hne.ne_empty hG_eq
  obtain ⟨f, rfl⟩ := hS_cnt.exists_eq_range hS_ne
  exact ⟨f, fun n ↦ hS_cube (f n) (mem_range_self n), by rw [hG_eq, sUnion_range]⟩

/-- The XOR-shifted prefix index
$\sum_{t < k} (g_t + \mathrm{dyadicDigit}\,m\,(k - 1 - t)) 2^{k - 1 - t} < 2^k$ describing the
rank-$k$ dyadic interval obtained by translating $I(k, m)$ by $g \in G$. -/
def dyadicXorIndex (k : ℕ) (g : DyadicGroup) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, (g t + dyadicDigit m (k - 1 - t)).val * 2 ^ (k - 1 - t)

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicXorIndex`. -/
lemma dyadicXorIndex_def (k : ℕ) (g : DyadicGroup) (m : ℕ) :
    dyadicXorIndex k g m =
      ∑ t ∈ Finset.range k, (g t + dyadicDigit m (k - 1 - t)).val * 2 ^ (k - 1 - t) := by rfl

/-- For any $x \in I(k, m)$, `dyadicXorIndex k g m` coincides with `dyadicPrefixIndex k (g + x)`.
-/
lemma dyadicXorIndex_eq_dyadicPrefixIndex_add {k m : ℕ} {x : DyadicGroup}
    (hx : x ∈ dyadicGroupInterval k m) (g : DyadicGroup) :
    dyadicXorIndex k g m = dyadicPrefixIndex k (g + x) := by
  rw [dyadicXorIndex_def, dyadicPrefixIndex_def]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [Pi.add_apply, hx t (Finset.mem_range.mp ht)]

/-- `dyadicXorIndex k g m` is strictly less than $2^k$. -/
lemma dyadicXorIndex_lt (k : ℕ) (g : DyadicGroup) (m : ℕ) :
    dyadicXorIndex k g m < 2 ^ k := by
  obtain ⟨x, hx⟩ := dyadicGroupInterval_nonempty k m
  rw [dyadicXorIndex_eq_dyadicPrefixIndex_add hx g]
  exact dyadicPrefixIndex_lt k (g + x)

/-- Preimage of a 1D dyadic interval under left translation `(g + ·)`. -/
theorem preimage_add_left_dyadicGroupInterval (k : ℕ) (g : DyadicGroup) (m : ℕ) :
    (g + ·) ⁻¹' dyadicGroupInterval k m = dyadicGroupInterval k (dyadicXorIndex k g m) := by
  obtain ⟨x, hx⟩ := dyadicGroupInterval_nonempty k m
  rw [dyadicXorIndex_eq_dyadicPrefixIndex_add hx g]
  ext y
  simp only [mem_preimage, mem_dyadicGroupInterval]
  refine ⟨fun hy t ht ↦ ?_, fun hy t ht ↦ ?_⟩
  · have h1 : g t + y t = x t := (hy t ht).trans (hx t ht).symm
    have hyx : y t = (g + x) t := by
      calc y t = g t + (g t + y t) := by rw [← add_assoc, zmod_two_add_self, zero_add]
        _ = (g + x) t := by rw [h1, Pi.add_apply]
    rw [hyx, self_mem_dyadicGroupInterval_dyadicPrefixIndex k (g + x) t ht]
  · have hyx : y t = (g + x) t :=
      (hy t ht).trans (self_mem_dyadicGroupInterval_dyadicPrefixIndex k (g + x) t ht).symm
    rw [Pi.add_apply, hyx, Pi.add_apply, ← add_assoc, zmod_two_add_self, zero_add, hx t ht]

/-- For $m < 2^k$, `dyadicXorIndex k g` is an involution: applying it twice returns $m$. -/
theorem dyadicXorIndex_involutive {k m : ℕ} (hm : m < 2 ^ k) (g : DyadicGroup) :
    dyadicXorIndex k g (dyadicXorIndex k g m) = m := by
  obtain ⟨x, hx⟩ := dyadicGroupInterval_nonempty k m
  have hgx : g + x ∈ dyadicGroupInterval k (dyadicXorIndex k g m) := by
    rw [← preimage_add_left_dyadicGroupInterval, mem_preimage, ← add_assoc, dyadicGroup_add_self,
      zero_add]
    exact hx
  rw [dyadicXorIndex_eq_dyadicPrefixIndex_add hgx g, ← add_assoc, dyadicGroup_add_self, zero_add]
  exact (mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq hm x).mp hx

/-- Preimage of a $d$-dimensional dyadic cube under left translation `(g + ·)`. -/
theorem preimage_add_left_dyadicGroupCube (d k : ℕ) (g : Fin d → DyadicGroup) (m : Fin d → ℕ) :
    (g + ·) ⁻¹' dyadicGroupCube d k m =
      dyadicGroupCube d k (fun l ↦ dyadicXorIndex k (g l) (m l)) := by
  ext y
  simp only [mem_preimage, mem_dyadicGroupCube]
  exact forall_congr' fun l ↦ by
    simpa only [mem_preimage, Pi.add_apply] using
      Set.ext_iff.mp (preimage_add_left_dyadicGroupInterval k (g l) (m l)) (y l)

/-- Image of a $d$-dimensional dyadic cube under left translation `(g + ·)`. -/
theorem image_add_left_dyadicGroupCube (d k : ℕ) (g : Fin d → DyadicGroup) (m : Fin d → ℕ) :
    (g + ·) '' dyadicGroupCube d k m =
      dyadicGroupCube d k (fun l ↦ dyadicXorIndex k (g l) (m l)) := by
  have himg : (g + ·) '' dyadicGroupCube d k m = (g + ·) ⁻¹' dyadicGroupCube d k m := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, ← add_assoc, dyadicGroup_pi_add_self, zero_add],
      fun hy ↦ ⟨g + y, hy, by rw [← add_assoc, dyadicGroup_pi_add_self, zero_add]⟩⟩
  rw [himg, preimage_add_left_dyadicGroupCube]

/-- Preimage of a dyadic cube under left translation `(g + ·)` is a dyadic cube. -/
theorem IsDyadicGroupCube.preimage_add_left {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) (g : Fin d → DyadicGroup) :
    IsDyadicGroupCube d ((g + ·) ⁻¹' Δ) := by
  rcases hΔ with ⟨k, m, -, rfl⟩
  rw [preimage_add_left_dyadicGroupCube]
  exact isDyadicGroupCube_dyadicGroupCube fun l ↦ dyadicXorIndex_lt k (g l) (m l)

/-- Image of a dyadic cube under left translation `(g + ·)` is a dyadic cube. -/
theorem IsDyadicGroupCube.image_add_left {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) (g : Fin d → DyadicGroup) :
    IsDyadicGroupCube d ((g + ·) '' Δ) := by
  rcases hΔ with ⟨k, m, -, rfl⟩
  rw [image_add_left_dyadicGroupCube]
  exact isDyadicGroupCube_dyadicGroupCube fun l ↦ dyadicXorIndex_lt k (g l) (m l)

/-- Translating the origin cube $\Delta(w, 0)$ by $g \in \Delta(w, m_0)$ (with $m_{0, l} < 2^w$)
yields $\Delta(w, m_0)$. -/
theorem image_add_left_dyadicGroupCube_zero {d w : ℕ} {m₀ : Fin d → ℕ}
    (hm₀ : ∀ l, m₀ l < 2 ^ w) {g : Fin d → DyadicGroup} (hg : g ∈ dyadicGroupCube d w m₀) :
    (g + ·) '' dyadicGroupCube d w 0 = dyadicGroupCube d w m₀ := by
  rw [image_add_left_dyadicGroupCube]
  have h0 : (0 : Fin d → DyadicGroup) ∈ dyadicGroupCube d w 0 := by simp
  have hidx : (fun l ↦ dyadicXorIndex w (g l) ((0 : Fin d → ℕ) l)) = m₀ := funext fun l ↦ by
    rw [dyadicXorIndex_eq_dyadicPrefixIndex_add (h0 l) (g l), Pi.zero_apply, add_zero]
    exact (mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq (hm₀ l) (g l)).mp (hg l)
  rw [hidx]

/-- If $g \in \Delta(w, m_0)$ ($m_{0, l} < 2^w$) and $\Delta \subseteq \Delta(w, 0)$, then
$(g + \cdot)(\Delta) \subseteq \Delta(w, m_0)$. -/
theorem image_add_left_subset_dyadicGroupCube_of_subset_zero {d w : ℕ} {m₀ : Fin d → ℕ}
    (hm₀ : ∀ l, m₀ l < 2 ^ w) {g : Fin d → DyadicGroup} (hg : g ∈ dyadicGroupCube d w m₀)
    {Δ : Set (Fin d → DyadicGroup)} (hΔ : Δ ⊆ dyadicGroupCube d w 0) :
    (g + ·) '' Δ ⊆ dyadicGroupCube d w m₀ :=
  (Set.image_mono hΔ).trans_eq (image_add_left_dyadicGroupCube_zero hm₀ hg)

end PartitionAndTranslation

/-! ### Section 3: Normalized Haar Measure and Binary Pushforward -/

section HaarAndBinaryMap

/-- Normalized Haar probability measure $\mu_1$ on `DyadicGroup`, defined as the countable product
of the uniform probability measure on `ZMod 2`. -/
noncomputable def dyadicGroupHaar1D : Measure DyadicGroup :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn Set.univ

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicGroupHaar1D`. -/
lemma dyadicGroupHaar1D_def :
    dyadicGroupHaar1D = Measure.infinitePi fun _ : ℕ ↦ uniformOn Set.univ := by rfl

/-- `dyadicGroupHaar1D` is a Borel probability measure on `DyadicGroup`. -/
instance instIsProbabilityMeasureDyadicGroupHaar1D : IsProbabilityMeasure dyadicGroupHaar1D := by
  rw [dyadicGroupHaar1D_def]; infer_instance

/-- Normalized Haar probability measure $\mu_d = \mu_1^{\otimes d}$ on `Fin d → DyadicGroup`. -/
noncomputable def dyadicGroupHaar (d : ℕ) : Measure (Fin d → DyadicGroup) :=
  Measure.pi fun _ : Fin d ↦ dyadicGroupHaar1D

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicGroupHaar`. -/
lemma dyadicGroupHaar_def (d : ℕ) :
    dyadicGroupHaar d = Measure.pi fun _ : Fin d ↦ dyadicGroupHaar1D := by rfl

/-- `dyadicGroupHaar d` is a Borel probability measure on `Fin d → DyadicGroup`. -/
instance instIsProbabilityMeasureDyadicGroupHaar (d : ℕ) :
    IsProbabilityMeasure (dyadicGroupHaar d) := by
  rw [dyadicGroupHaar_def]; infer_instance

private lemma uniformOn_univ_zmod_two_singleton (a : ZMod 2) :
    uniformOn (Set.univ : Set (ZMod 2)) {a} = 2⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, ZMod.card 2, Nat.cast_ofNat, one_div]

/-- `dyadicGroupHaar1D` assigns mass $2^{-|w|}$ to every `PiNat.wordCylinder w`. -/
@[simp, grind =]
theorem dyadicGroupHaar1D_wordCylinder (w : List (ZMod 2)) :
    dyadicGroupHaar1D (wordCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  rw [dyadicGroupHaar1D_def, infinitePi_wordCylinder]
  simp_rw [uniformOn_univ_zmod_two_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every rank-$k$ 1D dyadic interval has `dyadicGroupHaar1D`-mass $2^{-k}$. -/
@[simp, grind =]
theorem dyadicGroupHaar1D_dyadicGroupInterval (k m : ℕ) :
    dyadicGroupHaar1D (dyadicGroupInterval k m) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [dyadicGroupInterval_eq_wordCylinder, dyadicGroupHaar1D_wordCylinder, List.length_ofFn,
    ENNReal.inv_pow]

/-- Every rank-$k$ $d$-dimensional dyadic cube has `dyadicGroupHaar d`-mass $2^{-kd}$. -/
@[simp, grind =]
theorem dyadicGroupHaar_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) :
    dyadicGroupHaar d (dyadicGroupCube d k m) = ((2 : ℝ≥0∞) ^ (k * d))⁻¹ := by
  rw [dyadicGroupHaar_def, dyadicGroupCube_eq_pi, Measure.pi_pi]
  simp_rw [dyadicGroupHaar1D_dyadicGroupInterval, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.inv_pow, ← pow_mul]

/-- Real-valued Haar measure `(dyadicGroupHaar d).real` of any rank-$k$ dyadic cube is $2^{-kd}$. -/
@[simp, grind =]
theorem dyadicGroupHaar_real_dyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) :
    (dyadicGroupHaar d).real (dyadicGroupCube d k m) = ((2 : ℝ) ^ (k * d))⁻¹ := by
  rw [Measure.real, dyadicGroupHaar_dyadicGroupCube, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]

/-- `dyadicGroupHaar1D` is invariant under left addition on `DyadicGroup`. -/
instance instIsAddLeftInvariantDyadicGroupHaar1D : dyadicGroupHaar1D.IsAddLeftInvariant where
  map_add_left_eq_self g := by
    refine measure_ext_of_wordCylinder fun w ↦ ?_
    rw [Measure.map_apply (measurable_const_add g) (measurableSet_wordCylinder w)]
    have hpre : (g + ·) ⁻¹' wordCylinder w =
        wordCylinder (List.ofFn fun i : Fin w.length ↦ g i.1 + w[i.1]'i.2) := by
      ext y
      simp only [mem_preimage, mem_wordCylinder_iff, List.length_ofFn]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · rw [List.getElem_ofFn, ← h i hi, Pi.add_apply, ← add_assoc, zmod_two_add_self, zero_add]
      · have hi' := h i hi; rw [List.getElem_ofFn] at hi'
        rw [Pi.add_apply, hi', ← add_assoc, zmod_two_add_self, zero_add]
    rw [hpre, dyadicGroupHaar1D_wordCylinder, dyadicGroupHaar1D_wordCylinder, List.length_ofFn]

/-- `dyadicGroupHaar1D` is negation-invariant on `DyadicGroup`. -/
instance instIsNegInvariantDyadicGroupHaar1D : dyadicGroupHaar1D.IsNegInvariant where
  neg_eq_self := by
    rw [Measure.neg, show (Neg.neg : DyadicGroup → DyadicGroup) = id from
      funext dyadicGroup_neg_eq_self, Measure.map_id]

/-- `dyadicGroupHaar1D` is an additive Haar measure on the compact topological group `DyadicGroup`.
-/
instance instIsAddHaarMeasureDyadicGroupHaar1D : dyadicGroupHaar1D.IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_of_isCompact_nonempty_interior dyadicGroupHaar1D Set.univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)

/-- `dyadicGroupHaar d` is invariant under left addition on `Fin d → DyadicGroup`. -/
instance instIsAddLeftInvariantDyadicGroupHaar (d : ℕ) :
    (dyadicGroupHaar d).IsAddLeftInvariant := by
  rw [dyadicGroupHaar_def]; infer_instance

/-- `dyadicGroupHaar d` is negation-invariant on `Fin d → DyadicGroup`. -/
instance instIsNegInvariantDyadicGroupHaar (d : ℕ) : (dyadicGroupHaar d).IsNegInvariant where
  neg_eq_self := by
    rw [Measure.neg, show (Neg.neg : (Fin d → DyadicGroup) → (Fin d → DyadicGroup)) = id from
      funext dyadicGroup_pi_neg_eq_self, Measure.map_id]

/-- `dyadicGroupHaar d` is an additive Haar measure on the compact topological group
`Fin d → DyadicGroup`. -/
instance instIsAddHaarMeasureDyadicGroupHaar (d : ℕ) :
    (dyadicGroupHaar d).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (dyadicGroupHaar d) Set.univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)

/-- Fine-to-real binary evaluation map $\Phi_1 : G \to \mathbb{R}$ sending $g \in G$ to
$\sum_{k=0}^{\infty} g_k 2^{-(k+1)} \in [0, 1]$ via `Real.ofDigits (b := 2)`. -/
noncomputable def dyadicToUnitInterval (g : DyadicGroup) : ℝ :=
  Real.ofDigits (b := 2) fun k ↦ ⟨(g k).val, ZMod.val_lt (g k)⟩

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicToUnitInterval`. -/
lemma dyadicToUnitInterval_def (g : DyadicGroup) :
    dyadicToUnitInterval g = Real.ofDigits (b := 2) fun k ↦ ⟨(g k).val, ZMod.val_lt (g k)⟩ := by rfl

private def dyadicToCantor (g : DyadicGroup) : ℕ → Bool := fun k ↦ decide (g k = 1)

private lemma continuous_dyadicToCantor : Continuous dyadicToCantor :=
  continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun a : ZMod 2 ↦ decide (a = 1))).comp
      (continuous_apply k)

private lemma measurable_dyadicToCantor : Measurable dyadicToCantor :=
  continuous_dyadicToCantor.measurable

private lemma dyadicToUnitInterval_eq_binaryCantorToReal (g : DyadicGroup) :
    dyadicToUnitInterval g = binaryCantorToReal (dyadicToCantor g) := by
  rw [dyadicToUnitInterval_def, binaryCantorToReal_apply]
  congr 1; ext k
  rcases zmod_two_eq_zero_or_one (g k) with h | h <;> simp [dyadicToCantor, h, ZMod.val_one]

/-- The zero element of `DyadicGroup` maps to $0 \in \mathbb{R}$. -/
@[simp, grind =]
lemma dyadicToUnitInterval_zero : dyadicToUnitInterval 0 = 0 := by simp [dyadicToUnitInterval_def]

/-- The all-ones sequence in `DyadicGroup` maps to $1 \in \mathbb{R}$. -/
@[simp, grind =]
lemma dyadicToUnitInterval_const_one : dyadicToUnitInterval (fun _ ↦ 1) = 1 := by
  rw [dyadicToUnitInterval_eq_binaryCantorToReal,
    show dyadicToCantor (fun _ ↦ 1) = fun _ ↦ true from rfl, binaryCantorToReal_const_true]

/-- Every $g \in G$ maps into the unit interval $[0, 1]$. -/
lemma dyadicToUnitInterval_mem_Icc (g : DyadicGroup) :
    dyadicToUnitInterval g ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- Continuity of `dyadicToUnitInterval : DyadicGroup → ℝ`. -/
@[fun_prop]
theorem continuous_dyadicToUnitInterval : Continuous dyadicToUnitInterval := by
  rw [show dyadicToUnitInterval = binaryCantorToReal ∘ dyadicToCantor from
    funext dyadicToUnitInterval_eq_binaryCantorToReal]
  exact continuous_binaryCantorToReal.comp continuous_dyadicToCantor

/-- Borel measurability of `dyadicToUnitInterval : DyadicGroup → ℝ`. -/
@[fun_prop]
lemma measurable_dyadicToUnitInterval : Measurable dyadicToUnitInterval :=
  continuous_dyadicToUnitInterval.measurable

/-- Coordinatewise binary evaluation map $\Phi_d : G^d \to \mathbb{R}^d$ sending $g \in G^d$ to
$l \mapsto \Phi_1(g_l) \in [0, 1]^d$. -/
noncomputable def dyadicToUnitCube (d : ℕ) (g : Fin d → DyadicGroup) (l : Fin d) : ℝ :=
  dyadicToUnitInterval (g l)

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicToUnitCube`. -/
lemma dyadicToUnitCube_def (d : ℕ) (g : Fin d → DyadicGroup) :
    dyadicToUnitCube d g = fun l ↦ dyadicToUnitInterval (g l) := by rfl

/-- Coordinatewise evaluation of `PaperLib.MeasureTheory.dyadicToUnitCube`. -/
@[simp, grind =]
lemma dyadicToUnitCube_apply (d : ℕ) (g : Fin d → DyadicGroup) (l : Fin d) :
    dyadicToUnitCube d g l = dyadicToUnitInterval (g l) := by rfl

/-- Every $g \in G^d$ maps into the unit cube $[0, 1]^d$. -/
lemma dyadicToUnitCube_mem_pi_Icc (d : ℕ) (g : Fin d → DyadicGroup) :
    dyadicToUnitCube d g ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 :=
  fun l _ ↦ dyadicToUnitInterval_mem_Icc (g l)

/-- Continuity of `dyadicToUnitCube d : (Fin d → DyadicGroup) → (Fin d → ℝ)`. -/
@[fun_prop]
theorem continuous_dyadicToUnitCube (d : ℕ) : Continuous (dyadicToUnitCube d) :=
  continuous_pi fun l ↦ continuous_dyadicToUnitInterval.comp (continuous_apply l)

/-- Borel measurability of `dyadicToUnitCube d : (Fin d → DyadicGroup) → (Fin d → ℝ)`. -/
@[fun_prop]
lemma measurable_dyadicToUnitCube (d : ℕ) : Measurable (dyadicToUnitCube d) :=
  (continuous_dyadicToUnitCube d).measurable

private lemma sum_ofDigitsTerm_dyadic_eq (g : DyadicGroup) :
    ∀ k : ℕ,
      (∑ t ∈ Finset.range k,
        Real.ofDigitsTerm (b := 2) (fun n ↦ (⟨(g n).val, ZMod.val_lt (g n)⟩ : Fin 2)) t) =
        (dyadicPrefixIndex k g : ℝ) / (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_ofDigitsTerm_dyadic_eq g k, dyadicPrefixIndex_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    simp only [Real.ofDigitsTerm, Nat.cast_ofNat, pow_succ]
    have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpos]

private lemma dyadicToUnitInterval_split (k : ℕ) (g : DyadicGroup) :
    dyadicToUnitInterval g =
      (dyadicPrefixIndex k g : ℝ) / (2 : ℝ) ^ k +
        ((2 : ℝ) ^ k)⁻¹ * dyadicToUnitInterval (fun n ↦ g (n + k)) := by
  rw [dyadicToUnitInterval_def,
    Real.ofDigits_eq_sum_add_ofDigits (b := 2)
      (fun n ↦ (⟨(g n).val, ZMod.val_lt (g n)⟩ : Fin 2)) k,
    sum_ofDigitsTerm_dyadic_eq]
  simp [dyadicToUnitInterval_def]

private lemma exists_dyadicToUnitInterval_eq {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ h : DyadicGroup, dyadicToUnitInterval h = y := by
  refine ⟨fun n ↦ if realToCantor y n then 1 else 0, ?_⟩
  rw [dyadicToUnitInterval_eq_binaryCantorToReal]
  have hcan : dyadicToCantor (fun n ↦ if realToCantor y n then (1 : ZMod 2) else 0) =
      realToCantor y := funext fun n ↦ by
    rcases Bool.dichotomy (realToCantor y n) with hb | hb <;> simp [dyadicToCantor, hb]
  rw [hcan, binaryCantorToReal_realToCantor hy]

/-- For $m < 2^k$, `dyadicToUnitInterval` maps `dyadicGroupInterval k m` onto the closed dyadic
interval $[m / 2^k, (m + 1) / 2^k]$. -/
theorem image_dyadicToUnitInterval_dyadicGroupInterval {k m : ℕ} (hm : m < 2 ^ k) :
    dyadicToUnitInterval '' dyadicGroupInterval k m =
      Set.Icc ((m : ℝ) / 2 ^ k) (((m + 1 : ℕ) : ℝ) / 2 ^ k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  ext y; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hidx : dyadicPrefixIndex k g = m :=
      (mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq hm g).mp hg
    obtain ⟨hlo, hhi⟩ := dyadicToUnitInterval_mem_Icc (fun n ↦ g (n + k))
    rw [dyadicToUnitInterval_split k g, hidx, Nat.cast_add, Nat.cast_one, add_div]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * dyadicToUnitInterval (fun n ↦ g (n + k)) := by positivity
      linarith
    · have : ((2 : ℝ) ^ k)⁻¹ * dyadicToUnitInterval (fun n ↦ g (n + k)) ≤ 1 / (2 : ℝ) ^ k := by
        rw [one_div]; exact mul_le_of_le_one_right (by positivity) hhi
      linarith
  · rintro ⟨hlo, hhi⟩
    have ht_mem : (2 : ℝ) ^ k * y - (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Nat.cast_add, Nat.cast_one] at hhi
      exact ⟨by linarith [(div_le_iff₀ hpos).mp hlo], by linarith [(le_div_iff₀ hpos).mp hhi]⟩
    obtain ⟨h, hh⟩ := exists_dyadicToUnitInterval_eq ht_mem
    let g : DyadicGroup := fun n ↦ if n < k then dyadicDigit m (k - 1 - n) else h (n - k)
    have hg : g ∈ dyadicGroupInterval k m := fun t ht ↦ by simp [g, ht]
    have hidx : dyadicPrefixIndex k g = m :=
      (mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq hm g).mp hg
    have htail : (fun n ↦ g (n + k)) = h := funext fun n ↦ by
      simp [g, show ¬ n + k < k by omega]
    refine ⟨g, hg, ?_⟩
    rw [dyadicToUnitInterval_split k g, hidx, htail, hh]; field_simp [hpos.ne']; ring

/-- For $m_l < 2^k$, `dyadicToUnitCube d` maps `dyadicGroupCube d k m` onto the closed Euclidean
dyadic cube $\prod_{l < d} [m_l / 2^k, (m_l + 1) / 2^k]$. -/
theorem image_dyadicToUnitCube_dyadicGroupCube {d k : ℕ} {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) :
    dyadicToUnitCube d '' dyadicGroupCube d k m =
      Set.univ.pi fun l ↦ Set.Icc ((m l : ℝ) / 2 ^ k) (((m l + 1 : ℕ) : ℝ) / 2 ^ k) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩ l -
    dsimp only
    rw [dyadicToUnitCube_apply, ← image_dyadicToUnitInterval_dyadicGroupInterval (hm l)]
    exact ⟨g l, hg l, rfl⟩
  · intro hx
    have hmem : ∀ l : Fin d, ∃ gl ∈ dyadicGroupInterval k (m l), dyadicToUnitInterval gl = x l :=
      fun l ↦ by
        rw [← mem_image, image_dyadicToUnitInterval_dyadicGroupInterval (hm l)]
        exact hx l (mem_univ l)
    choose g hg hx_eq using hmem
    exact ⟨g, hg, funext hx_eq⟩

/-- The set of eventually constant sequences in `DyadicGroup` is countable. -/
theorem countable_eventuallyConst_dyadicGroup :
    {g : DyadicGroup | ∃ c : ZMod 2, ∃ K : ℕ, ∀ k ≥ K, g k = c}.Countable := by
  have hsub : {g : DyadicGroup | ∃ c : ZMod 2, ∃ K : ℕ, ∀ k ≥ K, g k = c} ⊆
      ⋃ p : ZMod 2 × List (ZMod 2),
        {g : DyadicGroup | g ∈ wordCylinder p.2 ∧ ∀ k ≥ p.2.length, g k = p.1} := by
    rintro g ⟨c, K, hg⟩
    rw [mem_iUnion]
    exact ⟨(c, List.ofFn fun i : Fin K ↦ g i),
      mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn], by simpa using hg⟩
  refine Countable.mono hsub (countable_iUnion fun p ↦ ?_)
  refine Set.Subsingleton.countable fun g₁ hg₁ g₂ hg₂ ↦ funext fun k ↦ ?_
  by_cases hk : k < p.2.length
  · exact (mem_wordCylinder_iff.mp hg₁.1 k hk).trans (mem_wordCylinder_iff.mp hg₂.1 k hk).symm
  · rw [hg₁.2 k (le_of_not_gt hk), hg₂.2 k (le_of_not_gt hk)]

private lemma eq_zero_of_dyadicToUnitInterval_eq_zero {h : DyadicGroup}
    (hh : dyadicToUnitInterval h = 0) (k : ℕ) : h k = 0 := by
  have hle := Real.sum_ofDigitsTerm_le_ofDigits (b := 2)
    (fun n ↦ (⟨(h n).val, ZMod.val_lt (h n)⟩ : Fin 2)) (k + 1)
  rw [← dyadicToUnitInterval_def, hh] at hle
  have hnn : ∀ i ∈ Finset.range (k + 1),
      0 ≤ Real.ofDigitsTerm (b := 2) (fun n ↦ (⟨(h n).val, ZMod.val_lt (h n)⟩ : Fin 2)) i :=
    fun _ _ ↦ Real.ofDigitsTerm_nonneg
  have hsum0 : ∑ i ∈ Finset.range (k + 1),
      Real.ofDigitsTerm (b := 2) (fun n ↦ (⟨(h n).val, ZMod.val_lt (h n)⟩ : Fin 2)) i = 0 :=
    le_antisymm hle (Finset.sum_nonneg hnn)
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  simp only [Real.ofDigitsTerm, Nat.cast_ofNat, mul_eq_zero] at hk0
  rcases hk0 with hval | hpow0
  · exact (ZMod.val_eq_zero (h k)).mp (Nat.cast_eq_zero.mp hval)
  · exact absurd hpow0 (by positivity)

private lemma eq_one_of_dyadicToUnitInterval_eq_one {h : DyadicGroup}
    (hh : dyadicToUnitInterval h = 1) (k : ℕ) : h k = 1 := by
  have hcomp : dyadicToUnitInterval h + dyadicToUnitInterval (fun n ↦ h n + 1) = 1 := by
    have h1 : ∀ n, ((h n).val : ℝ) + ((h n + 1).val : ℝ) = 1 := fun n ↦ by
      rcases zmod_two_eq_zero_or_one (h n) with hn | hn <;> rw [hn]
      · simp [ZMod.val_one]
      · rw [show (1 : ZMod 2) + 1 = 0 from rfl]; simp [ZMod.val_one]
    rw [dyadicToUnitInterval_def, dyadicToUnitInterval_def, Real.ofDigits, Real.ofDigits,
      ← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
    have htsum : (fun i ↦
        Real.ofDigitsTerm (b := 2) (fun n ↦ (⟨(h n).val, ZMod.val_lt (h n)⟩ : Fin 2)) i +
        Real.ofDigitsTerm (b := 2)
          (fun n ↦ (⟨(h n + 1).val, ZMod.val_lt (h n + 1)⟩ : Fin 2)) i) =
        fun i ↦ Real.ofDigitsTerm (b := 2) (fun _ ↦ (1 : Fin 2)) i := funext fun i ↦ by
      simp only [Real.ofDigitsTerm, Fin.val_one, Nat.cast_one]
      rw [← add_mul, h1 i]
    rw [htsum]
    simpa [Real.ofDigits] using Real.ofDigits_const_last_eq_one' (b := 2) one_lt_two
  have hzero : dyadicToUnitInterval (fun n ↦ h n + 1) = 0 := by linarith
  have hk := eq_zero_of_dyadicToUnitInterval_eq_zero hzero k
  rcases zmod_two_eq_zero_or_one (h k) with h0 | h1
  · rw [h0, zero_add] at hk; exact (one_ne_zero hk).elim
  · exact h1

/-- Any sequence $g \in G$ admitting a distinct sequence $g' \ne g$ with the same binary evaluation
$\Phi_1(g') = \Phi_1(g)$ is eventually constant. -/
theorem eventuallyConst_of_dyadicToUnitInterval_eq_of_ne {g g' : DyadicGroup}
    (hne : g' ≠ g) (heq : dyadicToUnitInterval g' = dyadicToUnitInterval g) :
    ∃ c : ZMod 2, ∃ K : ℕ, ∀ k ≥ K, g k = c := by
  classical
  have hex : ∃ n, g' n ≠ g n := Function.ne_iff.mp hne
  let n := Nat.find hex
  have hn_ne : g' n ≠ g n := Nat.find_spec hex
  have hpref : dyadicPrefixIndex n g' = dyadicPrefixIndex n g := by
    rw [dyadicPrefixIndex_def, dyadicPrefixIndex_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : ¬ g' t ≠ g t := Nat.find_min hex (Finset.mem_range.mp ht)
    push Not at htn; rw [htn]
  have hsplit_g := dyadicToUnitInterval_split (n + 1) g
  have hsplit_g' := dyadicToUnitInterval_split (n + 1) g'
  rw [dyadicPrefixIndex_succ, ← hpref] at hsplit_g
  rw [dyadicPrefixIndex_succ] at hsplit_g'
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have heq' : (2 : ℝ) ^ (n + 1) * dyadicToUnitInterval g =
      (2 : ℝ) ^ (n + 1) * dyadicToUnitInterval g' := by rw [heq]
  rcases zmod_two_eq_zero_or_one (g n) with hgn | hgn <;>
    rcases zmod_two_eq_zero_or_one (g' n) with hgn' | hgn'
  · exact (hn_ne (hgn'.trans hgn.symm)).elim
  · rw [hgn, ZMod.val_zero] at hsplit_g
    rw [hgn', ZMod.val_one] at hsplit_g'
    rw [hsplit_g, hsplit_g'] at heq'
    field_simp [hpos.ne'] at heq'; push_cast at heq'
    have hg_one : dyadicToUnitInterval (fun m ↦ g (m + (n + 1))) = 1 := by
      linarith [(dyadicToUnitInterval_mem_Icc (fun m ↦ g (m + (n + 1)))).2,
        (dyadicToUnitInterval_mem_Icc (fun m ↦ g' (m + (n + 1)))).1]
    refine ⟨1, n + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]; exact eq_one_of_dyadicToUnitInterval_eq_one hg_one m
  · rw [hgn, ZMod.val_one] at hsplit_g
    rw [hgn', ZMod.val_zero] at hsplit_g'
    rw [hsplit_g, hsplit_g'] at heq'
    field_simp [hpos.ne'] at heq'; push_cast at heq'
    have hg_zero : dyadicToUnitInterval (fun m ↦ g (m + (n + 1))) = 0 := by
      linarith [(dyadicToUnitInterval_mem_Icc (fun m ↦ g' (m + (n + 1)))).2,
        (dyadicToUnitInterval_mem_Icc (fun m ↦ g (m + (n + 1)))).1]
    refine ⟨0, n + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]; exact eq_zero_of_dyadicToUnitInterval_eq_zero hg_zero m
  · exact (hn_ne (hgn'.trans hgn.symm)).elim

/-- The locus in `DyadicGroup` where `dyadicToUnitInterval` fails to be uniquely invertible is
countable. -/
theorem countable_nonUnique_dyadicToUnitInterval :
    {g : DyadicGroup | ∃ g' : DyadicGroup,
      g' ≠ g ∧ dyadicToUnitInterval g' = dyadicToUnitInterval g}.Countable :=
  countable_eventuallyConst_dyadicGroup.mono fun _ ⟨_, hne, heq⟩ ↦
    eventuallyConst_of_dyadicToUnitInterval_eq_of_ne hne heq

private lemma map_dyadicToCantor_dyadicGroupHaar1D :
    dyadicGroupHaar1D.map dyadicToCantor = cantorUniformMeasure := by
  refine measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply measurable_dyadicToCantor (measurableSet_wordCylinder w),
    cantorUniformMeasure_wordCylinder]
  have hpre : dyadicToCantor ⁻¹' wordCylinder w =
      wordCylinder (w.map fun b : Bool ↦ if b then (1 : ZMod 2) else 0) := by
    ext g
    simp only [mem_preimage, mem_wordCylinder_iff, List.length_map]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' := h i hi; dsimp only [dyadicToCantor] at hi'
      rw [List.getElem_map]
      rcases zmod_two_eq_zero_or_one (g i) with ha | ha <;> cases hb : w[i] <;> simp_all
    · have hi' := h i hi; rw [List.getElem_map] at hi'
      dsimp only [dyadicToCantor]; rw [hi']
      cases w[i] <;> simp
  rw [hpre, dyadicGroupHaar1D_wordCylinder, List.length_map]

/-- Pushing `dyadicGroupHaar1D` forward along `dyadicToUnitInterval` yields restricted Lebesgue
measure on $[0, 1]$. -/
theorem map_dyadicToUnitInterval_dyadicGroupHaar1D :
    dyadicGroupHaar1D.map dyadicToUnitInterval = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have heq : dyadicToUnitInterval = binaryCantorToReal ∘ dyadicToCantor :=
    funext dyadicToUnitInterval_eq_binaryCantorToReal
  rw [heq, ← Measure.map_map measurable_binaryCantorToReal measurable_dyadicToCantor,
    map_dyadicToCantor_dyadicGroupHaar1D, map_binaryCantorToReal_cantorUniformMeasure]

/-- **Binary Pushforward of Normalized Haar Measure**: pushing `dyadicGroupHaar d` forward along
`dyadicToUnitCube d` yields restricted $d$-dimensional Lebesgue measure on the unit cube
$[0, 1]^d$. -/
theorem map_dyadicToUnitCube_dyadicGroupHaar (d : ℕ) :
    (dyadicGroupHaar d).map (dyadicToUnitCube d) =
      volume.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  have hsigma : ∀ _ : Fin d, SigmaFinite (dyadicGroupHaar1D.map dyadicToUnitInterval) := fun _ ↦ by
    rw [map_dyadicToUnitInterval_dyadicGroupHaar1D]; infer_instance
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin d ↦ dyadicGroupHaar1D)
    (f := fun _ : Fin d ↦ dyadicToUnitInterval)
    (fun _ ↦ measurable_dyadicToUnitInterval.aemeasurable)
  rw [dyadicGroupHaar_def]
  change (Measure.pi fun _ : Fin d ↦ dyadicGroupHaar1D).map
      (fun g l ↦ dyadicToUnitInterval (g l)) = _
  rw [hmap]
  simp_rw [map_dyadicToUnitInterval_dyadicGroupHaar1D]
  rw [← Measure.restrict_pi_pi]
  rfl

end HaarAndBinaryMap

end PaperLib.MeasureTheory
