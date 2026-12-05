module

public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Basic
public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Algebra.Order.OrderedGroup
public import Mathlib.Order.Cover

/-!
# Odd and Even Involutive $\mathbf{FL}_e$-Chains and Layer-Group Decomposition

This module develops the structure theory of odd and even involutive commutative residuated
chains ($\mathbf{FL}_e$-chains) and their decomposition into direct systems of linearly ordered
abelian groups over the positive idempotent skeleton, proved under standard Lean axioms.

## Main declarations

- `ResiduatedLattice.FLeAlgebra`, `ResiduatedLattice.FLeAlgebra.rneg`,
  `ResiduatedLattice.IsInvolutiveFLe`, `ResiduatedLattice.FLeAlgebra.toInvolutiveResiduatedLattice`:
  involutive $\mathbf{FL}_e$-algebras with residual negation $\neg x := x \to f$.
- `ResiduatedLattice.IsOddFLe`, `ResiduatedLattice.IsEvenFLe`,
  `ResiduatedLattice.IsOddOrEvenFLeChain`, `ResiduatedLattice.isEvenFLe_iff_covBy_one`:
  odd ($f = 1$) and even ($f \lessdot 1$) involutive $\mathbf{FL}_e$-chains and product-unit bounds.
- `ResiduatedLattice.FLeAlgebra.IsPosIdempotent`, `ResiduatedLattice.FLeAlgebra.Skeleton`,
  `ResiduatedLattice.FLeAlgebra.localUnit`, `ResiduatedLattice.FLeAlgebra.isKappaO`,
  `ResiduatedLattice.FLeAlgebra.isKappaJ`, `ResiduatedLattice.FLeAlgebra.isKappaI`,
  `ResiduatedLattice.FLeAlgebra.mul_eq_max_of_isPosIdempotent`: positive idempotent skeleton and
  exhaustive three-way partition $(\kappa_O, \kappa_J, \kappa_I)$.
- `ResiduatedLattice.FLeAlgebra.LayerFiber`, `ResiduatedLattice.FLeAlgebra.layerCl`,
  `ResiduatedLattice.FLeAlgebra.eq_rneg_or_eq_of_mul_rneg_eq`: layer fibers, relative closure
  nucleus $C_u(z) := (z \to u) \to u$, and the two-element lemma.
- `ResiduatedLattice.FLeAlgebra.inLayerH`, `ResiduatedLattice.FLeAlgebra.inDottedH`,
  `ResiduatedLattice.FLeAlgebra.inLayerGroup`, `ResiduatedLattice.FLeAlgebra.LayerGroup`,
  `ResiduatedLattice.FLeAlgebra.layerSubgroup`, `ResiduatedLattice.FLeAlgebra.rnegLayer`,
  `ResiduatedLattice.FLeAlgebra.layerTransition`: ordered abelian layer groups $G_u$, invertible
  subgroups $H_u$, lower covers, and direct-system transition homomorphisms.
- `ResiduatedLattice.OddSugiharaThree`, `ResiduatedLattice.IntEvenFLeChain`,
  `ResiduatedLattice.exists_nontrivial_odd_fle_chain`,
  `ResiduatedLattice.exists_nontrivial_even_fle_chain`: concrete nontrivial odd and even models.
-/

public section

namespace PaperLib

namespace ResiduatedLattice

/-! ### Section 1: Involutive $\mathbf{FL}_e$-Algebras and Residual Negation -/

/-- A commutative residuated lattice equipped with a distinguished falsum constant `falsum`. -/
class FLeAlgebra (L : Type*) extends CommResiduatedLattice L where
  /-- The distinguished falsum constant $f$ of an $\mathbf{FL}_e$-algebra. -/
  falsum : L

namespace FLeAlgebra
section BasicCalculus

variable {L : Type*} [FLeAlgebra L]

/-- Residual negation $\neg x := x \to f$ in an $\mathbf{FL}_e$-algebra. -/
@[expose] def rneg (x : L) : L := x ⇨ falsum

/-- Definitional unfolding of `FLeAlgebra.rneg`. -/
lemma rneg_def (x : L) : rneg x = x ⇨ falsum := rfl

/-- Residuation equivalence for `FLeAlgebra.rneg`: $y \le \neg x \iff x \cdot y \le f$. -/
lemma le_rneg_iff {x y : L} : y ≤ rneg x ↔ x * y ≤ falsum :=
  CommResiduatedLattice.mul_le_iff_le_himp.symm

/-- Symmetric residuation equivalence for `FLeAlgebra.rneg`: $x \le \neg y \iff y \le \neg x$. -/
lemma le_rneg_comm {x y : L} : x ≤ rneg y ↔ y ≤ rneg x := by rw [le_rneg_iff, le_rneg_iff, mul_comm]

/-- Modus ponens for residual negation: $x \cdot \neg x \le f$. -/
lemma mul_rneg_le (x : L) : x * rneg x ≤ falsum := CommResiduatedLattice.mul_himp_le x falsum

/-- Commuted modus ponens for residual negation: $\neg x \cdot x \le f$. -/
lemma rneg_mul_le (x : L) : rneg x * x ≤ falsum := CommResiduatedLattice.himp_mul_le x falsum

/-- Residual negation is antitone: $x \le y \implies \neg y \le \neg x$. -/
lemma rneg_antitone : Antitone (rneg : L → L) := fun _ y hxy ↦
  le_rneg_iff.mpr ((_root_.ResiduatedLattice.mul_mono hxy le_rfl).trans (mul_rneg_le y))

/-- Double residual negation inflation: $x \le \neg \neg x$. -/
lemma le_rneg_rneg (x : L) : x ≤ rneg (rneg x) := le_rneg_iff.mpr (rneg_mul_le x)

/-- Residual negation of `1` equals `falsum`: $\neg 1 = f$. -/
@[simp, grind =] lemma rneg_one : rneg (1 : L) = falsum := CommResiduatedLattice.one_himp falsum

/-- Characterization of $1 \le \neg x$ as $x \le f$. -/
@[simp, grind =] lemma one_le_rneg_iff {x : L} : 1 ≤ rneg x ↔ x ≤ falsum := by
  rw [le_rneg_iff, mul_one]

/-- De Morgan law for joins under `rneg`: $\neg(x \sqcup y) = \neg x \sqcap \neg y$. -/
@[simp, grind =] lemma rneg_sup (x y : L) : rneg (x ⊔ y) = rneg x ⊓ rneg y := by
  apply le_antisymm (le_inf (rneg_antitone le_sup_left) (rneg_antitone le_sup_right))
  rw [le_rneg_iff, _root_.ResiduatedLattice.sup_mul]
  exact sup_le (le_rneg_iff.mp inf_le_left) (le_rneg_iff.mp inf_le_right)

/-- Antitonicity of residual implication `⇨` in its first argument. -/
lemma himp_anti_left {a b : L} (hab : a ≤ b) (c : L) : b ⇨ c ≤ a ⇨ c :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp
    ((_root_.ResiduatedLattice.mul_mono hab le_rfl).trans
      (CommResiduatedLattice.mul_himp_le b c))

/-- Monotonicity of residual implication `⇨` in its second argument. -/
lemma himp_mono_right (a : L) {b c : L} (hbc : b ≤ c) : a ⇨ b ≤ a ⇨ c :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp ((CommResiduatedLattice.mul_himp_le a b).trans hbc)

/-- Currying identity for residual implication: $(x \cdot y) \to z = x \to (y \to z)$. -/
lemma himp_mul_eq_himp_himp (x y z : L) : (x * y) ⇨ z = x ⇨ (y ⇨ z) := by
  refine le_antisymm (CommResiduatedLattice.mul_le_iff_le_himp.mp
    (CommResiduatedLattice.mul_le_iff_le_himp.mp ?_))
    (CommResiduatedLattice.mul_le_iff_le_himp.mp ?_)
  · rw [← mul_assoc, mul_comm y x]; exact CommResiduatedLattice.mul_himp_le (x * y) z
  · rw [mul_comm x y, mul_assoc]
    exact (_root_.ResiduatedLattice.mul_mono le_rfl
      (CommResiduatedLattice.mul_himp_le _ _)).trans (CommResiduatedLattice.mul_himp_le y z)

/-- In any $\mathbf{FL}_e$-algebra, `falsum` is cyclic. -/
theorem isCyclic_falsum : ResiduatedLattice.IsCyclic (falsum : L) := fun _ ↦ rfl

/-- Noncomputable `LinearOrder` on any `FLeAlgebra` whose ambient order is total. -/
@[expose, instance_reducible]
noncomputable def toLinearOrder [Std.Total (α := L) (· ≤ ·)] : LinearOrder L := by
  classical exact
    { le_total := total_of (· ≤ ·), toDecidableLE := Classical.decRel _,
      min := (· ⊓ ·), max := (· ⊔ ·),
      min_def := fun a b ↦ by split_ifs with h <;> simp [h, (total_of (· ≤ ·) a b).resolve_left],
      max_def := fun a b ↦ by split_ifs with h <;> simp [h, (total_of (· ≤ ·) a b).resolve_left] }

end BasicCalculus
end FLeAlgebra

/-- An $\mathbf{FL}_e$-algebra is **involutive** if $\neg \neg x = x$ for all $x \in L$. -/
class IsInvolutiveFLe (L : Type*) [FLeAlgebra L] : Prop where
  /-- Double residual negation law $\neg \neg x = x$. -/
  rneg_rneg : ∀ x : L, FLeAlgebra.rneg (FLeAlgebra.rneg x) = x

namespace FLeAlgebra
section InvolutiveCalculus

variable {L : Type*} [FLeAlgebra L] [IsInvolutiveFLe L]

/-- Double residual negation cancellation: $\neg \neg x = x$. -/
@[simp, grind =] lemma rneg_rneg (x : L) : rneg (rneg x) = x := IsInvolutiveFLe.rneg_rneg x

/-- Residual negation of `falsum` equals `1`: $\neg f = 1$. -/
@[simp, grind =] lemma rneg_falsum : rneg (falsum : L) = 1 := by rw [← rneg_one, rneg_rneg]

/-- Injectivity of residual negation: $\neg x = \neg y \iff x = y$. -/
@[simp] lemma rneg_inj {x y : L} : rneg x = rneg y ↔ x = y :=
  ⟨fun h ↦ by rw [← rneg_rneg x, ← rneg_rneg y, h], congrArg rneg⟩

/-- Order-reversal equivalence for residual negation: $\neg x \le \neg y \iff y \le x$. -/
@[simp] lemma rneg_le_rneg_iff {x y : L} : rneg x ≤ rneg y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using rneg_antitone h, fun h ↦ rneg_antitone h⟩

/-- Strict order-reversal equivalence for residual negation: $\neg x < \neg y \iff y < x$. -/
@[simp] lemma rneg_lt_rneg_iff {x y : L} : rneg x < rneg y ↔ y < x :=
  lt_iff_lt_of_le_iff_le' rneg_le_rneg_iff rneg_le_rneg_iff

/-- Galois equivalence for residual negation: $\neg x \le y \iff \neg y \le x$. -/
lemma rneg_le_iff_le_rneg {x y : L} : rneg x ≤ y ↔ rneg y ≤ x := by
  rw [← rneg_le_rneg_iff, rneg_rneg]

/-- Dual Galois equivalence for residual negation: $x \le \neg y \iff y \le \neg x$. -/
lemma le_rneg_iff_rneg_le {x y : L} : x ≤ rneg y ↔ y ≤ rneg x := by
  rw [← rneg_le_rneg_iff, rneg_rneg]

/-- De Morgan law for meets under `rneg`: $\neg(x \sqcap y) = \neg x \sqcup \neg y$. -/
@[simp, grind =] lemma rneg_inf (x y : L) : rneg (x ⊓ y) = rneg x ⊔ rneg y :=
  rneg_inj.mp (by rw [rneg_sup, rneg_rneg, rneg_rneg, rneg_rneg])

/-- Expressing residual implication via multiplication and residual negation:
$x \to y = \neg(x \cdot \neg y)$. -/
lemma himp_eq_rneg_mul_rneg (x y : L) : x ⇨ y = rneg (x * rneg y) := by
  apply le_antisymm
  · rw [le_rneg_iff]
    calc (x * rneg y) * (x ⇨ y)
        = (x * (x ⇨ y)) * rneg y := mul_right_comm x (rneg y) (x ⇨ y)
      _ ≤ y * rneg y :=
        _root_.ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le x y) le_rfl
      _ ≤ falsum := mul_rneg_le y
  · apply CommResiduatedLattice.mul_le_iff_le_himp.mp
    calc x * rneg (x * rneg y)
        ≤ rneg (rneg y) := le_rneg_iff.mpr (by
          rw [← mul_assoc, mul_comm (rneg y) x, mul_comm (x * rneg y)]
          exact rneg_mul_le (x * rneg y))
      _ = y := rneg_rneg y

/-- Contraposition identity for residual implication: $\neg y \to \neg x = x \to y$. -/
@[simp, grind =] lemma rneg_himp_rneg (x y : L) : rneg y ⇨ rneg x = x ⇨ y := by
  rw [himp_eq_rneg_mul_rneg, himp_eq_rneg_mul_rneg, rneg_rneg, mul_comm]

/-- In any involutive $\mathbf{FL}_e$-algebra, `falsum` is dualizing. -/
theorem isDualizing_falsum : IsDualizing (falsum : L) := fun a ↦ ⟨rneg_rneg a, rneg_rneg a⟩

/-- Canonical `InvolutiveResiduatedLattice` structure induced by an involutive
$\mathbf{FL}_e$-algebra, with involution `FLeAlgebra.rneg`. -/
@[expose, instance_reducible]
def toInvolutiveResiduatedLattice : InvolutiveResiduatedLattice L where
  inv := rneg
  inv_antitone _ _ h := rneg_antitone h
  inv_inv := rneg_rneg
  mul_le_iff_le_inv_mul a b c := by
    change a * b ≤ c ↔ b ≤ rneg (rneg c * a)
    rw [mul_comm (rneg c) a, ← himp_eq_rneg_mul_rneg, CommResiduatedLattice.mul_le_iff_le_himp]
  mul_le_iff_le_mul_inv a b c := by
    change a * b ≤ c ↔ a ≤ rneg (b * rneg c)
    rw [← himp_eq_rneg_mul_rneg, mul_comm a b, CommResiduatedLattice.mul_le_iff_le_himp]

/-- The involution of `toInvolutiveResiduatedLattice` is `FLeAlgebra.rneg`. -/
@[simp, grind =] lemma inv_toInvolutiveResiduatedLattice (x : L) :
    @InvolutionLattice.inv L toInvolutiveResiduatedLattice.toInvolutionLattice x = rneg x := rfl

end InvolutiveCalculus
end FLeAlgebra

/-! ### Section 2: Odd and Even Involutive $\mathbf{FL}_e$-Chains and Product-Unit Laws -/

/-- An $\mathbf{FL}_e$-algebra is **odd** if $f = 1$. -/
@[expose] def IsOddFLe (L : Type*) [FLeAlgebra L] : Prop := FLeAlgebra.falsum = (1 : L)

/-- Definitional unfolding of `IsOddFLe`. -/
lemma isOddFLe_def (L : Type*) [FLeAlgebra L] : IsOddFLe L ↔ FLeAlgebra.falsum = (1 : L) := Iff.rfl

/-- Characterization of `IsOddFLe L`. -/
@[simp, grind =]
lemma isOddFLe_iff (L : Type*) [FLeAlgebra L] : IsOddFLe L ↔ FLeAlgebra.falsum = (1 : L) := Iff.rfl

/-- Characterization of `IsOddFLe L` via $\neg 1 = 1$. -/
lemma isOddFLe_iff_rneg_one (L : Type*) [FLeAlgebra L] :
    IsOddFLe L ↔ FLeAlgebra.rneg (1 : L) = 1 := by rw [isOddFLe_iff, FLeAlgebra.rneg_one]

/-- An $\mathbf{FL}_e$-algebra is **even** if $\forall x,\, x < 1 \iff x \le f$. -/
@[expose]
def IsEvenFLe (L : Type*) [FLeAlgebra L] : Prop := ∀ x : L, x < 1 ↔ x ≤ FLeAlgebra.falsum

/-- Definitional unfolding of `IsEvenFLe`. -/
lemma isEvenFLe_def (L : Type*) [FLeAlgebra L] :
    IsEvenFLe L ↔ ∀ x : L, x < 1 ↔ x ≤ FLeAlgebra.falsum := Iff.rfl

/-- Characterization of `IsEvenFLe L`. -/
@[grind =] lemma isEvenFLe_iff (L : Type*) [FLeAlgebra L] :
    IsEvenFLe L ↔ ∀ x : L, x < 1 ↔ x ≤ FLeAlgebra.falsum := Iff.rfl

/-- In an even $\mathbf{FL}_e$-algebra, `falsum` is strictly less than `1`. -/
lemma IsEvenFLe.falsum_lt_one {L : Type*} [FLeAlgebra L] (h : IsEvenFLe L) :
    (FLeAlgebra.falsum : L) < 1 := (h FLeAlgebra.falsum).mpr le_rfl

/-- On a totally ordered $\mathbf{FL}_e$-chain, `IsEvenFLe L` holds iff $f \lessdot 1$. -/
theorem isEvenFLe_iff_covBy_one (L : Type*) [FLeAlgebra L] [Std.Total (α := L) (· ≤ ·)] :
    IsEvenFLe L ↔ (FLeAlgebra.falsum : L) ⋖ (1 : L) := by
  refine ⟨fun heven ↦ ⟨heven.falsum_lt_one, fun c hfc hc1 ↦
    not_le_of_gt hfc ((heven c).mp hc1)⟩, fun hcov x ↦ ⟨fun hx1 ↦ ?_, fun hxf ↦
    lt_of_le_of_lt hxf hcov.1⟩⟩
  rcases total_of (· ≤ ·) x FLeAlgebra.falsum with hxf | hfx
  · exact hxf
  · rcases eq_or_lt_of_le hfx with rfl | hlt
    · exact le_rfl
    · exact absurd hx1 (hcov.2 hlt)

/-- No $\mathbf{FL}_e$-algebra can be simultaneously odd and even. -/
theorem IsOddFLe.not_isEvenFLe {L : Type*} [FLeAlgebra L] (h : IsOddFLe L) : ¬ IsEvenFLe L :=
  fun heven ↦ lt_irrefl (1 : L) (h ▸ heven.falsum_lt_one)

/-- No $\mathbf{FL}_e$-algebra can be simultaneously even and odd. -/
theorem IsEvenFLe.not_isOddFLe {L : Type*} [FLeAlgebra L] (h : IsEvenFLe L) : ¬ IsOddFLe L :=
  fun hodd ↦ hodd.not_isEvenFLe h

/-- An **odd or even involutive $\mathbf{FL}_e$-chain** is a totally ordered involutive
$\mathbf{FL}_e$-algebra that is either odd ($f = 1$) or even ($x < 1 \iff x \le f$). -/
class IsOddOrEvenFLeChain (L : Type*) [FLeAlgebra L] : Prop extends IsInvolutiveFLe L where
  /-- Total order on $L$: $a \le b \vee b \le a$ for all $a, b \in L$. -/
  le_total : ∀ a b : L, a ≤ b ∨ b ≤ a
  /-- Dichotomy between odd ($f = 1$) and even ($x < 1 \iff x \le f$) chains. -/
  odd_or_even : IsOddFLe L ∨ IsEvenFLe L

/-- Every `IsOddOrEvenFLeChain` has a total ambient order `Std.Total (· ≤ ·)`. -/
instance IsOddOrEvenFLeChain.toTotal (L : Type*) [FLeAlgebra L] [IsOddOrEvenFLeChain L] :
    Std.Total (α := L) (· ≤ ·) := ⟨IsOddOrEvenFLeChain.le_total⟩

namespace FLeAlgebra
section OddOrEvenChainLemmas

variable {L : Type*} [FLeAlgebra L] [IsOddOrEvenFLeChain L]

private lemma lt_of_not_ge' {a b : L} (h : ¬ b ≤ a) : a < b :=
  ((total_of (· ≤ ·) a b).resolve_right h).lt_of_not_ge h

/-- In any odd or even $\mathbf{FL}_e$-chain, $x < 1 \implies x \le f$. -/
lemma lt_one_imp_le_falsum {x : L} (hx : x < 1) : x ≤ falsum := by
  rcases IsOddOrEvenFLeChain.odd_or_even (L := L) with hodd | heven
  · have hf : (falsum : L) = 1 := hodd; exact hf ▸ hx.le
  · exact (heven x).mp hx

/-- In any odd or even $\mathbf{FL}_e$-chain, $f \le 1$. -/
lemma falsum_le_one : (falsum : L) ≤ 1 := by
  rcases IsOddOrEvenFLeChain.odd_or_even (L := L) with hodd | heven
  · have hf : (falsum : L) = 1 := hodd; exact hf.le
  · exact heven.falsum_lt_one.le

/-- Product-unit residuation bound: if $a \cdot b < 1$, then $b \le \neg a$. -/
theorem mul_lt_one_imp_le_rneg (a b : L) (hab : a * b < 1) : b ≤ rneg a :=
  le_rneg_iff.mpr (lt_one_imp_le_falsum hab)

/-- Contrapositive product-unit bound: if $\neg a < b$, then $1 \le a \cdot b$. -/
theorem rneg_lt_imp_one_le_mul (a b : L) (hab : rneg a < b) : 1 ≤ a * b := by
  by_contra hlt; exact not_le_of_gt hab (mul_lt_one_imp_le_rneg a b (lt_of_not_ge' hlt))

/-- Elements above `1` negate below `1`: if $1 \le u$, then $\neg u \le 1$. -/
theorem rneg_le_one_of_one_le (u : L) (hu : 1 ≤ u) : rneg u ≤ 1 := by
  have h1 := rneg_antitone hu; rw [rneg_one] at h1; exact h1.trans falsum_le_one

/-- Elements strictly below `1` negate above `1`: if $z < 1$, then $1 \le \neg z$. -/
theorem one_le_rneg_of_lt_one (z : L) (hz : z < 1) : 1 ≤ rneg z :=
  one_le_rneg_iff.mpr (lt_one_imp_le_falsum hz)

end OddOrEvenChainLemmas

/-! ### Section 3: Positive Idempotent Skeleton $\kappa$ and Three-Way Partition -/

section PositiveIdempotents

variable {L : Type*} [FLeAlgebra L]

/-- An element $u \in L$ is a **positive idempotent** if $1 \le u$ and $u \cdot u = u$. -/
@[expose] def IsPosIdempotent (u : L) : Prop := 1 ≤ u ∧ u * u = u

/-- Definitional unfolding of `FLeAlgebra.IsPosIdempotent`. -/
lemma isPosIdempotent_def (u : L) : IsPosIdempotent u ↔ 1 ≤ u ∧ u * u = u := Iff.rfl

/-- Characterization of `FLeAlgebra.IsPosIdempotent`. -/
@[simp, grind =] lemma isPosIdempotent_iff (u : L) :
    IsPosIdempotent u ↔ 1 ≤ u ∧ u * u = u := Iff.rfl

/-- The monoidal identity `1` is a positive idempotent. -/
lemma isPosIdempotent_one : IsPosIdempotent (1 : L) := ⟨le_rfl, one_mul 1⟩

/-- Every self-residual $x \to x$ is a positive idempotent. -/
theorem isPosIdempotent_himp_self (x : L) : IsPosIdempotent (x ⇨ x) := by
  refine ⟨CommResiduatedLattice.himp_self_ge_one x, le_antisymm ?_ ?_⟩
  · apply CommResiduatedLattice.mul_le_iff_le_himp.mp; rw [← mul_assoc]
    exact (_root_.ResiduatedLattice.mul_mono
      (CommResiduatedLattice.mul_himp_le x x) le_rfl).trans (CommResiduatedLattice.mul_himp_le x x)
  · simpa only [one_mul] using
      _root_.ResiduatedLattice.mul_mono (CommResiduatedLattice.himp_self_ge_one x) le_rfl

/-- Every positive idempotent satisfies $u \to u = u$. -/
theorem himp_self_eq_of_isPosIdempotent {u : L} (hu : IsPosIdempotent u) : u ⇨ u = u :=
  le_antisymm (by simpa only [one_mul] using
    (_root_.ResiduatedLattice.mul_mono hu.1 le_rfl).trans (CommResiduatedLattice.mul_himp_le u u))
    (CommResiduatedLattice.mul_le_iff_le_himp.mp hu.2.le)

/-- On a chain, the product of two positive idempotents is their join: $u \cdot v = u \sqcup v$. -/
theorem mul_eq_sup_of_isPosIdempotent [Std.Total (α := L) (· ≤ ·)] {u v : L}
    (hu : IsPosIdempotent u) (hv : IsPosIdempotent v) : u * v = u ⊔ v := by
  rcases total_of (· ≤ ·) u v with huv | hvu
  · rw [sup_eq_right.mpr huv]
    exact le_antisymm ((_root_.ResiduatedLattice.mul_mono huv le_rfl).trans_eq hv.2)
      (by simpa only [one_mul] using _root_.ResiduatedLattice.mul_mono hu.1 le_rfl)
  · rw [sup_eq_left.mpr hvu, mul_comm]
    exact le_antisymm ((_root_.ResiduatedLattice.mul_mono hvu le_rfl).trans_eq hu.2)
      (by simpa only [one_mul] using _root_.ResiduatedLattice.mul_mono hv.1 le_rfl)

/-- In a linearly ordered commutative monoid, positive idempotents multiply as $\max(u, v)$. -/
theorem mul_eq_max_of_isPosIdempotent {M : Type*} [LinearOrder M] [CommMonoid M] [MulRightMono M]
    {u v : M} (hu : 1 ≤ u ∧ u * u = u) (hv : 1 ≤ v ∧ v * v = v) : u * v = max u v := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]
    exact le_antisymm ((_root_.mul_le_mul_left huv v).trans_eq hv.2)
      (by simpa only [one_mul] using _root_.mul_le_mul_left hu.1 v)
  · rw [max_eq_left hvu, mul_comm]
    exact le_antisymm ((_root_.mul_le_mul_left hvu u).trans_eq hu.2)
      (by simpa only [one_mul] using _root_.mul_le_mul_left hv.1 u)

/-- In an odd or even chain, if $u < v$ are positive idempotents, then $\neg u \cdot v = v$. -/
theorem rneg_mul_of_isPosIdempotent_lt [IsOddOrEvenFLeChain L] {u v : L}
    (hu : IsPosIdempotent u) (hv : IsPosIdempotent v) (huv : u < v) : rneg u * v = v := by
  have hle :=
    (_root_.ResiduatedLattice.mul_mono (rneg_le_one_of_one_le u hu.1) le_rfl).trans_eq (one_mul v)
  have hone : 1 ≤ rneg u * v := by
    by_contra hlt
    have hvle := mul_lt_one_imp_le_rneg (rneg u) v (lt_of_not_ge' hlt)
    rw [rneg_rneg] at hvle; exact not_le_of_gt huv hvle
  exact le_antisymm hle (by
    calc v = v * 1 := (mul_one v).symm
      _ ≤ v * (rneg u * v) := _root_.ResiduatedLattice.mul_mono le_rfl hone
      _ = rneg u * (v * v) := mul_left_comm v (rneg u) v
      _ = rneg u * v := by rw [hv.2])

end PositiveIdempotents

/-- The positive idempotent skeleton $\kappa(L) = \{u \in L \mid 1 \le u \wedge u^2 = u\}$. -/
@[expose] def Skeleton (L : Type*) [FLeAlgebra L] : Type _ := { u : L // IsPosIdempotent u }

namespace Skeleton
variable {L : Type*} [FLeAlgebra L]

/-- Extensionality for elements of `FLeAlgebra.Skeleton L`. -/
@[ext] lemma ext {u v : Skeleton L} (h : u.1 = v.1) : u = v := Subtype.ext h

/-- Coercion from `FLeAlgebra.Skeleton L` to `L`. -/
instance instCoeOut : CoeOut (Skeleton L) L := ⟨Subtype.val⟩

/-- Every element of `Skeleton L` is a positive idempotent. -/
lemma isPosIdempotent (u : Skeleton L) : IsPosIdempotent u.1 := u.2

/-- Linear order on `Skeleton L` induced from a totally ordered `FLeAlgebra L`. -/
noncomputable instance instLinearOrder [Std.Total (α := L) (· ≤ ·)] : LinearOrder (Skeleton L) :=
  let _ := toLinearOrder (L := L); Subtype.instLinearOrder _

/-- Ambient order characterization on `Skeleton L`. -/
@[simp, norm_cast] lemma coe_le_coe [Std.Total (α := L) (· ≤ ·)] {u v : Skeleton L} :
    (u : L) ≤ v ↔ u ≤ v := Iff.rfl

/-- Ambient strict order characterization on `Skeleton L`. -/
@[simp, norm_cast] lemma coe_lt_coe [Std.Total (α := L) (· ≤ ·)] {u v : Skeleton L} :
    (u : L) < v ↔ u < v := Iff.rfl

/-- Bottom element of `Skeleton L`, given by `1`. -/
instance instOrderBot [Std.Total (α := L) (· ≤ ·)] : OrderBot (Skeleton L) :=
  { bot := ⟨1, isPosIdempotent_one⟩, bot_le := fun u ↦ u.2.1 }

/-- The underlying element of `⊥ : Skeleton L` is `1`. -/
@[simp, grind =] lemma bot_val [Std.Total (α := L) (· ≤ ·)] : (⊥ : Skeleton L).1 = (1 : L) := rfl

end Skeleton

section Partition
variable {L : Type*} [FLeAlgebra L]

/-- The local unit $u_x := x \to x \in \kappa(L)$ of an element $x \in L$. -/
@[expose] def localUnit (x : L) : Skeleton L := ⟨x ⇨ x, isPosIdempotent_himp_self x⟩

/-- Underlying element of `localUnit x` is `x ⇨ x`. -/
@[simp, grind =] lemma localUnit_val (x : L) : (localUnit x).1 = x ⇨ x := rfl

/-- The local unit of a positive idempotent $u$ is $u$ itself. -/
lemma localUnit_of_isPosIdempotent {u : L} (hu : IsPosIdempotent u) :
    localUnit u = ⟨u, hu⟩ := Skeleton.ext (himp_self_eq_of_isPosIdempotent hu)

/-- The local unit of `1` is `⊥ : Skeleton L`. -/
@[simp, grind =] lemma localUnit_one [Std.Total (α := L) (· ≤ ·)] : localUnit (1 : L) = ⊥ :=
  Skeleton.ext (CommResiduatedLattice.one_himp 1)

/-- The odd-identity stratum $\kappa_O$: $u \in \kappa_O \iff u = 1 \wedge \mathrm{IsOddFLe}\;L$. -/
@[expose] def isKappaO (u : Skeleton L) : Prop := u.1 = 1 ∧ IsOddFLe L

/-- The jump stratum $\kappa_J$: $u \in \kappa_J \iff \neg u \cdot \neg u \ne \neg u$. -/
@[expose] def isKappaJ (u : Skeleton L) : Prop := rneg u.1 * rneg u.1 ≠ rneg u.1

/-- The idempotent-negation stratum $\kappa_I$:
$u \in \kappa_I \iff \neg u \cdot \neg u = \neg u \wedge u \notin \kappa_O$. -/
@[expose] def isKappaI (u : Skeleton L) : Prop := rneg u.1 * rneg u.1 = rneg u.1 ∧ ¬ isKappaO u

/-- Definitional unfolding of `FLeAlgebra.isKappaO`. -/
lemma isKappaO_def (u : Skeleton L) : isKappaO u ↔ u.1 = 1 ∧ IsOddFLe L := Iff.rfl

/-- Definitional unfolding of `FLeAlgebra.isKappaJ`. -/
lemma isKappaJ_def (u : Skeleton L) : isKappaJ u ↔ rneg u.1 * rneg u.1 ≠ rneg u.1 := Iff.rfl

/-- Definitional unfolding of `FLeAlgebra.isKappaI`. -/
lemma isKappaI_def (u : Skeleton L) :
    isKappaI u ↔ rneg u.1 * rneg u.1 = rneg u.1 ∧ ¬ isKappaO u := Iff.rfl

/-- Elements in $\kappa_O$ are not in $\kappa_J$. -/
lemma isKappaO_not_isKappaJ {u : Skeleton L} (hu : isKappaO u) : ¬ isKappaJ u := by
  rw [isKappaJ_def, not_not, hu.1, rneg_one, show (falsum : L) = 1 from hu.2, one_mul]

/-- Elements in $\kappa_O$ are not in $\kappa_I$. -/
lemma isKappaO_not_isKappaI {u : Skeleton L} (hu : isKappaO u) : ¬ isKappaI u := fun hI ↦ hI.2 hu

/-- Elements in $\kappa_J$ are not in $\kappa_I$. -/
lemma isKappaJ_not_isKappaI {u : Skeleton L} (hu : isKappaJ u) : ¬ isKappaI u := fun hI ↦ hu hI.1

/-- Elements in $\kappa_J$ are not in $\kappa_O$. -/
lemma isKappaJ_not_isKappaO {u : Skeleton L} (hu : isKappaJ u) : ¬ isKappaO u :=
  fun hO ↦ isKappaO_not_isKappaJ hO hu

/-- Elements in $\kappa_I$ are not in $\kappa_O$. -/
lemma isKappaI_not_isKappaO {u : Skeleton L} (hu : isKappaI u) : ¬ isKappaO u := hu.2

/-- Elements in $\kappa_I$ are not in $\kappa_J$. -/
lemma isKappaI_not_isKappaJ {u : Skeleton L} (hu : isKappaI u) : ¬ isKappaJ u := fun hJ ↦ hJ hu.1

/-- Exhaustive trichotomy partitioning `Skeleton L` into $\kappa_O$, $\kappa_J$, and $\kappa_I$. -/
theorem kappaO_or_kappaJ_or_kappaI (u : Skeleton L) : isKappaO u ∨ isKappaJ u ∨ isKappaI u := by
  by_cases hO : isKappaO u; · exact Or.inl hO
  by_cases hJ : isKappaJ u; · exact Or.inr (Or.inl hJ)
  exact Or.inr (Or.inr ⟨not_ne_iff.mp hJ, hO⟩)

/-- For every $u \notin \kappa_O$ in an odd or even $\mathbf{FL}_e$-chain, $\neg u < u$. -/
theorem rneg_lt_of_not_kappaO [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) : rneg u.1 < u.1 := by
  rcases eq_or_lt_of_le u.2.1 with hu1 | hu1
  · have hnotOdd : ¬ IsOddFLe L := fun hodd ↦ hu ⟨hu1.symm, hodd⟩
    rcases IsOddOrEvenFLeChain.odd_or_even (L := L) with hodd | heven
    · exact absurd hodd hnotOdd
    · rw [← hu1, rneg_one]; exact heven.falsum_lt_one
  · exact lt_of_le_of_lt (rneg_le_one_of_one_le u.1 u.2.1) hu1

/-- For $u \in \kappa_J$, $\neg u \cdot \neg u < \neg u$. -/
theorem rneg_mul_rneg_lt_of_kappaJ [IsOddOrEvenFLeChain L] {u : Skeleton L} (hu : isKappaJ u) :
    rneg u.1 * rneg u.1 < rneg u.1 := lt_of_le_of_ne
  ((_root_.ResiduatedLattice.mul_mono le_rfl (rneg_le_one_of_one_le u.1 u.2.1)).trans_eq
    (mul_one _)) hu

/-- For $u \in \kappa_J$, $u < \neg u \to u$. -/
theorem lt_rneg_himp_of_kappaJ [IsOddOrEvenFLeChain L] {u : Skeleton L} (hu : isKappaJ u) :
    u.1 < rneg u.1 ⇨ u.1 := by
  rw [himp_eq_rneg_mul_rneg]; simpa using rneg_lt_rneg_iff.mpr (rneg_mul_rneg_lt_of_kappaJ hu)

/-- When $\neg u \cdot \neg u = \neg u$, we have $\neg u \to u = u$. -/
lemma rneg_himp_eq_self_of_rneg_mul_rneg [IsInvolutiveFLe L] {u : Skeleton L}
    (h : rneg u.1 * rneg u.1 = rneg u.1) : rneg u.1 ⇨ u.1 = u.1 := by
  rw [himp_eq_rneg_mul_rneg, h, rneg_rneg]

end Partition

/-! ### Section 4: Layer Fibers, Closure Operator, and Two-Element Lemma -/

/-- The layer fiber $\{x \in L \mid x \to x = u\}$ over a skeleton element $u \in \kappa(L)$. -/
@[expose]
def LayerFiber (L : Type*) [FLeAlgebra L] (u : Skeleton L) : Type _ := { x : L // x ⇨ x = u.1 }

namespace LayerFiber
variable {L : Type*} [FLeAlgebra L] {u : Skeleton L}

/-- Extensionality for elements of `FLeAlgebra.LayerFiber L u`. -/
@[ext] lemma ext {x y : LayerFiber L u} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Coercion from `FLeAlgebra.LayerFiber L u` to `L`. -/
instance instCoeOut : CoeOut (LayerFiber L u) L := ⟨Subtype.val⟩

/-- Linear order on `LayerFiber L u` induced from a totally ordered `FLeAlgebra L`. -/
noncomputable instance instLinearOrder [Std.Total (α := L) (· ≤ ·)] :
    LinearOrder (LayerFiber L u) :=
  let _ := toLinearOrder (L := L); Subtype.instLinearOrder _

/-- Ambient order characterization on `LayerFiber L u`. -/
@[simp, norm_cast] lemma coe_le_coe [Std.Total (α := L) (· ≤ ·)] {x y : LayerFiber L u} :
    (x : L) ≤ y ↔ x ≤ y := Iff.rfl

/-- Ambient strict order characterization on `LayerFiber L u`. -/
@[simp, norm_cast] lemma coe_lt_coe [Std.Total (α := L) (· ≤ ·)] {x y : LayerFiber L u} :
    (x : L) < y ↔ x < y := Iff.rfl

end LayerFiber

section LayerFibersAndClosure
variable {L : Type*} [FLeAlgebra L]

/-- Characterization of $x \to x = u$ as $x \cdot \neg x = \neg u$. -/
theorem mem_layerFiber_iff_mul_rneg [IsInvolutiveFLe L] {u : Skeleton L} {x : L} :
    x ⇨ x = u.1 ↔ x * rneg x = rneg u.1 := by
  rw [himp_eq_rneg_mul_rneg]; exact ⟨fun h ↦ by rw [← h, rneg_rneg], fun h ↦ by rw [h, rneg_rneg]⟩

/-- Elements in the layer fiber of $u$ are fixed under multiplication by $u$: $u \cdot x = x$. -/
theorem self_mul_of_mem_layerFiber {u : Skeleton L} {x : L} (hx : x ⇨ x = u.1) : u.1 * x = x :=
  le_antisymm (hx ▸ CommResiduatedLattice.himp_mul_le x x)
    (by simpa only [one_mul] using _root_.ResiduatedLattice.mul_mono u.2.1 le_rfl)

/-- Layer fibers are closed under multiplication: $(x \cdot y) \to (x \cdot y) = u$. -/
theorem mul_mem_layerFiber [IsOddOrEvenFLeChain L] {u : Skeleton L} {x y : L}
    (hx : x ⇨ x = u.1) (hy : y ⇨ y = u.1) : (x * y) ⇨ (x * y) = u.1 := by
  let w : L := (x * y) ⇨ (x * y)
  have hw := isPosIdempotent_himp_self (x * y)
  have hle : u.1 ≤ w := CommResiduatedLattice.mul_le_iff_le_himp.mp
    (by rw [mul_comm, ← mul_assoc, self_mul_of_mem_layerFiber hx])
  have hge : w ≤ u.1 := by
    by_contra huv
    have huv_lt := lt_of_not_ge' huv
    have hxyw : (x * y) * w = x * y := le_antisymm (CommResiduatedLattice.mul_himp_le (x * y) _)
      (by simpa only [mul_one] using _root_.ResiduatedLattice.mul_mono le_rfl hw.1)
    have hyr := mem_layerFiber_iff_mul_rneg.mp hy
    have hxw : x * w = x * rneg u.1 := by
      calc x * w = x * (rneg u.1 * w) := by rw [rneg_mul_of_isPosIdempotent_lt u.2 hw huv_lt]
        _ = (x * w) * (y * rneg y) := by rw [mul_comm (rneg u.1) w, ← mul_assoc, hyr]
        _ = ((x * y) * w) * rneg y := by
          rw [← mul_assoc, mul_assoc x w y, mul_comm w y, ← mul_assoc]
        _ = x * rneg u.1 := by rw [hxyw, mul_assoc, hyr]
    have hxle := hxw ▸
      (_root_.ResiduatedLattice.mul_mono le_rfl (rneg_le_one_of_one_le u.1 u.2.1)).trans_eq
        (mul_one x)
    exact not_le_of_gt huv_lt ((CommResiduatedLattice.mul_le_iff_le_himp.mp hxle).trans_eq hx)
  exact le_antisymm hge hle

/-- Layer fibers are closed under residual negation: $\neg x \to \neg x = u$. -/
theorem rneg_mem_layerFiber [IsInvolutiveFLe L] {u : Skeleton L} {x : L} (hx : x ⇨ x = u.1) :
    rneg x ⇨ rneg x = u.1 := by rw [rneg_himp_rneg, hx]

/-- Layer fibers are closed under residual implication: $(x \to y) \to (x \to y) = u$. -/
theorem himp_mem_layerFiber [IsOddOrEvenFLeChain L] {u : Skeleton L} {x y : L}
    (hx : x ⇨ x = u.1) (hy : y ⇨ y = u.1) : (x ⇨ y) ⇨ (x ⇨ y) = u.1 :=
  himp_eq_rneg_mul_rneg x y ▸ rneg_mem_layerFiber (mul_mem_layerFiber hx (rneg_mem_layerFiber hy))

/-- The layer closure operator $C_u(z) := (z \to u) \to u$ relative to $u \in \kappa(L)$. -/
@[expose] def layerCl (u : Skeleton L) (z : L) : L := (z ⇨ u.1) ⇨ u.1

/-- Definitional unfolding of `FLeAlgebra.layerCl`. -/
lemma layerCl_def (u : Skeleton L) (z : L) : layerCl u z = (z ⇨ u.1) ⇨ u.1 := rfl

/-- Inflationary law for `layerCl`: $z \le C_u(z)$. -/
theorem le_layerCl (u : Skeleton L) (z : L) : z ≤ layerCl u z :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp (CommResiduatedLattice.himp_mul_le z u.1)

/-- Idempotence of `layerCl`: $C_u(C_u(z)) = C_u(z)$. -/
@[simp, grind =] theorem layerCl_idem (u : Skeleton L) (z : L) :
    layerCl u (layerCl u z) = layerCl u z :=
  le_antisymm (himp_anti_left (le_layerCl u (z ⇨ u.1)) u.1) (le_layerCl u (layerCl u z))

/-- Monotonicity of `layerCl`: $x \le y \implies C_u(x) \le C_u(y)$. -/
theorem layerCl_mono (u : Skeleton L) : Monotone (layerCl u) :=
  fun _ _ hxy ↦ himp_anti_left (himp_anti_left hxy u.1) u.1

/-- Submultiplicativity of `layerCl`: $C_u(x) \cdot C_u(y) \le C_u(x \cdot y)$. -/
theorem layerCl_mul_le (u : Skeleton L) (x y : L) :
    layerCl u x * layerCl u y ≤ layerCl u (x * y) := by
  have hxy : y * ((x * y) ⇨ u.1) ≤ x ⇨ u.1 := CommResiduatedLattice.mul_le_iff_le_himp.mp
    (by rw [← mul_assoc]; exact CommResiduatedLattice.mul_himp_le (x * y) u.1)
  have h1 : ((x * y) ⇨ u.1) * ((x ⇨ u.1) ⇨ u.1) ≤ y ⇨ u.1 :=
    CommResiduatedLattice.mul_le_iff_le_himp.mp (by
      calc y * (((x * y) ⇨ u.1) * ((x ⇨ u.1) ⇨ u.1))
          = (y * ((x * y) ⇨ u.1)) * ((x ⇨ u.1) ⇨ u.1) := (mul_assoc _ _ _).symm
        _ ≤ (x ⇨ u.1) * ((x ⇨ u.1) ⇨ u.1) := _root_.ResiduatedLattice.mul_mono hxy le_rfl
        _ ≤ u.1 := CommResiduatedLattice.mul_himp_le (x ⇨ u.1) u.1)
  rw [layerCl_def, layerCl_def, layerCl_def]
  apply CommResiduatedLattice.mul_le_iff_le_himp.mp
  calc ((x * y) ⇨ u.1) * (((x ⇨ u.1) ⇨ u.1) * ((y ⇨ u.1) ⇨ u.1))
      = (((x * y) ⇨ u.1) * ((x ⇨ u.1) ⇨ u.1)) * ((y ⇨ u.1) ⇨ u.1) := (mul_assoc _ _ _).symm
    _ ≤ (y ⇨ u.1) * ((y ⇨ u.1) ⇨ u.1) := _root_.ResiduatedLattice.mul_mono h1 le_rfl
    _ ≤ u.1 := CommResiduatedLattice.mul_himp_le (y ⇨ u.1) u.1

/-- Multiplicative congruence of `layerCl`: $C_u(C_u(x) \cdot C_u(y)) = C_u(x \cdot y)$. -/
theorem layerCl_mul_layerCl (u : Skeleton L) (x y : L) :
    layerCl u (layerCl u x * layerCl u y) = layerCl u (x * y) :=
  le_antisymm ((layerCl_mono u (layerCl_mul_le u x y)).trans_eq (layerCl_idem u (x * y)))
    (layerCl_mono u (_root_.ResiduatedLattice.mul_mono (le_layerCl u x) (le_layerCl u y)))

/-- Left absorption of `layerCl` inside products: $C_u(C_u(x) \cdot y) = C_u(x \cdot y)$. -/
@[simp, grind =] lemma layerCl_mul_left (u : Skeleton L) (x y : L) :
    layerCl u (layerCl u x * y) = layerCl u (x * y) := by
  rw [← layerCl_mul_layerCl, layerCl_idem, layerCl_mul_layerCl]

/-- Right absorption of `layerCl` inside products: $C_u(x \cdot C_u(y)) = C_u(x \cdot y)$. -/
@[simp, grind =] lemma layerCl_mul_right (u : Skeleton L) (x y : L) :
    layerCl u (x * layerCl u y) = layerCl u (x * y) := by rw [mul_comm, layerCl_mul_left, mul_comm]

/-- Implication into $u$ absorbs `layerCl`: $C_u(z) \to u = z \to u$. -/
@[simp, grind =] lemma layerCl_himp_eq (u : Skeleton L) (z : L) : layerCl u z ⇨ u.1 = z ⇨ u.1 :=
  le_antisymm (himp_anti_left (le_layerCl u z) u.1) (le_layerCl u (z ⇨ u.1))

/-- Every skeleton element $u$ is fixed by `layerCl u`: $C_u(u) = u$. -/
@[simp, grind =] lemma layerCl_self (u : Skeleton L) : layerCl u u.1 = u.1 := by
  rw [layerCl_def, himp_self_eq_of_isPosIdempotent u.2, himp_self_eq_of_isPosIdempotent u.2]

/-- The closure $C_u(x)$ stays in the layer fiber of $u$ whenever $x \to x = u$. -/
theorem layerCl_himp_self_eq [IsOddOrEvenFLeChain L] {u : Skeleton L} {x : L}
    (hx : x ⇨ x = u.1) : layerCl u x ⇨ layerCl u x = u.1 :=
  have huu := himp_self_eq_of_isPosIdempotent u.2
  himp_mem_layerFiber (himp_mem_layerFiber hx huu) huu

/-- Closure of modus ponens: $C_u(x \cdot (x \to u)) = u$ for every $x$ with $x \to x = u$. -/
theorem layerCl_mul_himp_eq_self [IsOddOrEvenFLeChain L] {u : Skeleton L} {x : L}
    (hx : x ⇨ x = u.1) : layerCl u (x * (x ⇨ u.1)) = u.1 := by
  have huu := himp_self_eq_of_isPosIdempotent u.2
  rw [layerCl_def, mul_comm x (x ⇨ u.1), himp_mul_eq_himp_himp, himp_mem_layerFiber hx huu, huu]

/-- Compatibility of `layerCl u` with multiplication by $\neg u$:
$C_u(z) \cdot \neg u = z \cdot \neg u$. -/
theorem layerCl_mul_rneg_eq [IsInvolutiveFLe L] (u : Skeleton L) (z : L) :
    layerCl u z * rneg u.1 = z * rneg u.1 :=
  rneg_inj.mp (by rw [← himp_eq_rneg_mul_rneg, ← himp_eq_rneg_mul_rneg, layerCl_himp_eq])

/-- In $\{z \mid z \to z = u\}$, the interval $[\neg u, u]$ has no elements strictly between. -/
theorem eq_rneg_or_eq_of_mem_layerFiber_between [IsOddOrEvenFLeChain L]
    {u : Skeleton L} {z : L} (hz : z ⇨ z = u.1) (hlo : rneg u.1 ≤ z) (hhi : z ≤ u.1) :
    z = rneg u.1 ∨ z = u.1 := by
  have hpos : ∀ w : L, 1 ≤ w → w ≤ u.1 → w ⇨ w = u.1 → w = u.1 := fun w h1w hwu hww ↦
    hww ▸ (himp_self_eq_of_isPosIdempotent ⟨h1w, le_antisymm
      ((_root_.ResiduatedLattice.mul_mono hwu le_rfl).trans_eq (self_mul_of_mem_layerFiber hww))
      (by simpa only [one_mul] using _root_.ResiduatedLattice.mul_mono h1w le_rfl)⟩).symm
  rcases total_of (· ≤ ·) 1 z with h1z | hz1
  · exact Or.inr (hpos z h1z hhi hz)
  · by_cases hz_eq : z = 1
    · rw [hz_eq] at hz ⊢; exact Or.inr (hpos 1 le_rfl u.2.1 hz)
    · have hrzu : rneg z ≤ u.1 := by have h1 := rneg_antitone hlo; rwa [rneg_rneg] at h1
      exact Or.inl (by rw [← rneg_rneg z, hpos (rneg z)
        (one_le_rneg_of_lt_one z (lt_of_le_of_ne hz1 hz_eq)) hrzu (rneg_mem_layerFiber hz)])

/-- Crucial two-element lemma: for $u \notin \kappa_O$, $z \to z = u$ and $z \cdot \neg u = \neg u$
imply $z = \neg u$ or $z = u$. -/
theorem eq_rneg_or_eq_of_mul_rneg_eq [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) {z : L} (hz : z ⇨ z = u.1) (hmul : z * rneg u.1 = rneg u.1) :
    z = rneg u.1 ∨ z = u.1 :=
  eq_rneg_or_eq_of_mem_layerFiber_between hz
    (by
      by_contra hlt; exact not_le_of_gt (lt_of_not_ge' hlt)
        (hmul ▸ CommResiduatedLattice.mul_le_iff_le_himp.mpr (hz ▸ (rneg_lt_of_not_kappaO hu).le)))
    (by
      have himp : z ⇨ u.1 = u.1 := by rw [himp_eq_rneg_mul_rneg, hmul, rneg_rneg]
      have hmul_le : z * u.1 ≤ u.1 := CommResiduatedLattice.mul_le_iff_le_himp.mpr himp.ge
      rwa [mul_comm, self_mul_of_mem_layerFiber hz] at hmul_le)

end LayerFibersAndClosure

/-! ### Section 5: Subgroups $H_u$, Dotted Copies $\bullet H_u$, Layer Groups $G_u$, Transitions -/

section LayerGroupsAndTransitions
variable {L : Type*} [FLeAlgebra L]

/-- The subgroup predicate $H_u$: $x \in H_u \iff x \to x = u \wedge x \cdot \neg u < x$. -/
@[expose] def inLayerH (u : Skeleton L) (x : L) : Prop := x ⇨ x = u.1 ∧ x * rneg u.1 < x

/-- Definitional unfolding of `FLeAlgebra.inLayerH`. -/
lemma inLayerH_def (u : Skeleton L) (x : L) :
    inLayerH u x ↔ x ⇨ x = u.1 ∧ x * rneg u.1 < x := Iff.rfl

/-- Characterization of `FLeAlgebra.inLayerH`. -/
@[simp, grind =] lemma inLayerH_iff (u : Skeleton L) (x : L) :
    inLayerH u x ↔ x ⇨ x = u.1 ∧ x * rneg u.1 < x := Iff.rfl

private lemma mul_himp_eq_rneg_or_self [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) {x : L} (hx : x ⇨ x = u.1) :
    x * (x ⇨ u.1) = rneg u.1 ∨ x * (x ⇨ u.1) = u.1 := by
  have huu := himp_self_eq_of_isPosIdempotent u.2
  have hw_fib := mul_mem_layerFiber hx (himp_mem_layerFiber hx huu)
  have hw_mul : (x * (x ⇨ u.1)) * rneg u.1 = rneg u.1 := by
    rw [← layerCl_mul_rneg_eq u, layerCl_mul_himp_eq_self hx,
      self_mul_of_mem_layerFiber (rneg_mem_layerFiber huu)]
  exact eq_rneg_or_eq_of_mul_rneg_eq hu hw_fib hw_mul

private lemma mul_rneg_eq_self_of_mul_himp_eq_rneg [IsOddOrEvenFLeChain L] {u : Skeleton L}
    {x : L} (hx : x ⇨ x = u.1) (hw : x * (x ⇨ u.1) = rneg u.1) : x * rneg u.1 = x := by
  have himp_eq : x ⇨ (x * rneg u.1) = u.1 := by
    rw [himp_eq_rneg_mul_rneg, ← himp_eq_rneg_mul_rneg x u.1, hw, rneg_rneg]
  refine le_antisymm
    ((_root_.ResiduatedLattice.mul_mono le_rfl (rneg_le_one_of_one_le u.1 u.2.1)).trans_eq
      (mul_one x))
    ?_
  have h1 : x * u.1 ≤ x * rneg u.1 := CommResiduatedLattice.mul_le_iff_le_himp.mpr himp_eq.ge
  rw [mul_comm x u.1, self_mul_of_mem_layerFiber hx] at h1; exact h1

/-- For $u \notin \kappa_O$, $x \in H_u$ iff $x \to x = u$ and $x \cdot (x \to u) = u$. -/
theorem inLayerH_iff_mul_himp_eq_self [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) {x : L} : inLayerH u x ↔ x ⇨ x = u.1 ∧ x * (x ⇨ u.1) = u.1 := by
  refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hmul⟩ ↦ ⟨hx, ?_⟩⟩
  · rcases mul_himp_eq_rneg_or_self hu hx with hw | hw
    · exact absurd (mul_rneg_eq_self_of_mul_himp_eq_rneg hx hw).symm.le (not_le_of_gt hlt)
    · exact hw
  · refine lt_of_le_of_ne
      ((_root_.ResiduatedLattice.mul_mono le_rfl (rneg_le_one_of_one_le u.1 u.2.1)).trans_eq
        (mul_one x))
      fun heq ↦ ?_
    have himp_rneg : x ⇨ u.1 = rneg x := by rw [himp_eq_rneg_mul_rneg, heq]
    have hxx : x * rneg x = u.1 := by rwa [himp_rneg] at hmul
    rw [mem_layerFiber_iff_mul_rneg.mp hx] at hxx; exact (rneg_lt_of_not_kappaO hu).ne hxx

/-- For $u \in \kappa_I$, $x \in H_u$ iff $x \to x = u$ and $x \cdot (x \to u) = u$. -/
theorem inLayerH_iff_mul_himp_eq_self_of_isKappaI [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : isKappaI u) {x : L} : inLayerH u x ↔ x ⇨ x = u.1 ∧ x * (x ⇨ u.1) = u.1 :=
  inLayerH_iff_mul_himp_eq_self hu.2

/-- For $u \notin \kappa_O$, $x \in H_u$ iff $x \to x = u$ and
$\exists y,\, y \to y = u \wedge x \cdot y = u$. -/
theorem inLayerH_iff_exists_mul_eq_self [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) {x : L} :
    inLayerH u x ↔ x ⇨ x = u.1 ∧ ∃ y : L, y ⇨ y = u.1 ∧ x * y = u.1 := by
  rw [inLayerH_iff_mul_himp_eq_self hu]
  refine ⟨fun ⟨hx, hmul⟩ ↦ ⟨hx, x ⇨ u.1, himp_mem_layerFiber hx
    (himp_self_eq_of_isPosIdempotent u.2), hmul⟩, fun ⟨hx, y, _, hxy⟩ ↦ ⟨hx, ?_⟩⟩
  exact le_antisymm (CommResiduatedLattice.mul_himp_le x u.1)
    ((_root_.ResiduatedLattice.mul_mono le_rfl
      (CommResiduatedLattice.mul_le_iff_le_himp.mp hxy.le)).trans_eq' hxy)

/-- For $u \in \kappa_I$, $x \in H_u$ iff $x \to x = u$ and
$\exists y,\, y \to y = u \wedge x \cdot y = u$. -/
theorem inLayerH_iff_exists_mul_eq_self_of_isKappaI [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : isKappaI u) {x : L} :
    inLayerH u x ↔ x ⇨ x = u.1 ∧ ∃ y : L, y ⇨ y = u.1 ∧ x * y = u.1 :=
  inLayerH_iff_exists_mul_eq_self hu.2

/-- For $u \notin \kappa_O$, $H_u$ is closed under $x \mapsto x \to u$. -/
lemma himp_inLayerH_of_inLayerH [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) {x : L} (hx : inLayerH u x) : inLayerH u (x ⇨ u.1) := by
  have hmul : (x ⇨ u.1) * x = u.1 := by
    rw [mul_comm]; exact ((inLayerH_iff_mul_himp_eq_self hu).mp hx).2
  exact (inLayerH_iff_exists_mul_eq_self hu).mpr
    ⟨himp_mem_layerFiber hx.1 (himp_self_eq_of_isPosIdempotent u.2), x, hx.1, hmul⟩

/-- Dotted copy $\bullet H_u$: $z \in \bullet H_u \iff \exists x \in H_u,\, z = x \cdot \neg u$. -/
@[expose]
def inDottedH (u : Skeleton L) (z : L) : Prop := ∃ x : L, inLayerH u x ∧ z = x * rneg u.1

/-- Definitional unfolding of `FLeAlgebra.inDottedH`. -/
lemma inDottedH_def (u : Skeleton L) (z : L) :
    inDottedH u z ↔ ∃ x : L, inLayerH u x ∧ z = x * rneg u.1 := Iff.rfl

/-- Characterization of `FLeAlgebra.inDottedH`. -/
@[grind =] lemma inDottedH_iff (u : Skeleton L) (z : L) :
    inDottedH u z ↔ ∃ x : L, inLayerH u x ∧ z = x * rneg u.1 := Iff.rfl

/-- Negation of a dotted element recovers implication: $\neg(y \cdot \neg u) = y \to u$. -/
@[simp, grind =] theorem rneg_mul_rneg_eq_himp [IsInvolutiveFLe L] (y : L) (u : Skeleton L) :
    rneg (y * rneg u.1) = y ⇨ u.1 := (himp_eq_rneg_mul_rneg y u.1).symm

/-- For $u \notin \kappa_O$, if $z = x \cdot \neg u$ with $x \in H_u$, then
$\neg z = x \to u \in H_u$. -/
theorem rneg_inLayerH_of_inDottedH [IsOddOrEvenFLeChain L] {u : Skeleton L} (hu : ¬ isKappaO u)
    {x z : L} (hx : inLayerH u x) (hz : z = x * rneg u.1) :
    rneg z = x ⇨ u.1 ∧ inLayerH u (rneg z) :=
  have hr : rneg z = x ⇨ u.1 := by rw [hz, rneg_mul_rneg_eq_himp]
  ⟨hr, hr ▸ himp_inLayerH_of_inLayerH hu hx⟩

/-- For $u \notin \kappa_O$, every $x \in H_u$ is fixed by `layerCl u`: $C_u(x) = x$. -/
lemma layerCl_eq_self_of_inLayerH [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : ¬ isKappaO u) {x : L} (hx : inLayerH u x) : layerCl u x = x := by
  have hmul : x * (x ⇨ u.1) = u.1 := ((inLayerH_iff_mul_himp_eq_self hu).mp hx).2
  apply le_antisymm _ (le_layerCl u x)
  calc layerCl u x
      = layerCl u x * u.1 :=
        (self_mul_of_mem_layerFiber (layerCl_himp_self_eq hx.1)).symm.trans
          (mul_comm u.1 (layerCl u x))
    _ = layerCl u x * (x * (x ⇨ u.1)) := by rw [hmul]
    _ = (layerCl u x * (x ⇨ u.1)) * x := by rw [mul_comm x (x ⇨ u.1), ← mul_assoc]
    _ ≤ u.1 * x :=
        _root_.ResiduatedLattice.mul_mono (CommResiduatedLattice.himp_mul_le (x ⇨ u.1) u.1) le_rfl
    _ = x := self_mul_of_mem_layerFiber hx.1

/-- For $u \in \kappa_I$ and $x \in H_u$, $C_u(x \cdot \neg u) = x$. -/
lemma layerCl_mul_rneg_eq_of_inLayerH [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : isKappaI u) {x : L} (hx : inLayerH u x) : layerCl u (x * rneg u.1) = x := by
  rw [layerCl_def, show (x * rneg u.1) ⇨ u.1 = x ⇨ u.1 by
    rw [himp_eq_rneg_mul_rneg, mul_assoc, hu.1, ← himp_eq_rneg_mul_rneg]]
  exact layerCl_eq_self_of_inLayerH hu.2 hx

/-- For $u \in \kappa_I$ and $z$ in the fiber of $u$, $z \in \bullet H_u \iff C_u(z) \ne z$. -/
theorem inDottedH_iff_layerCl_ne [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : isKappaI u) {z : L} (hz : z ⇨ z = u.1) : inDottedH u z ↔ layerCl u z ≠ z := by
  refine ⟨fun ⟨x, hx, hzx⟩ ↦ by rw [hzx, layerCl_mul_rneg_eq_of_inLayerH hu hx]; exact hx.2.ne',
    fun hne ↦ ?_⟩
  have hlt := lt_of_le_of_ne (le_layerCl u z) hne.symm
  have hmul_le : z * rneg u.1 ≤ z :=
    (_root_.ResiduatedLattice.mul_mono le_rfl (rneg_le_one_of_one_le u.1 u.2.1)).trans_eq
      (mul_one z)
  have hmul_eq : z * rneg u.1 = z := by
    by_contra hmul_ne
    exact hne (layerCl_eq_self_of_inLayerH hu.2 ⟨hz, lt_of_le_of_ne hmul_le hmul_ne⟩)
  have hcl_eq : layerCl u z * rneg u.1 = z := (layerCl_mul_rneg_eq u z).trans hmul_eq
  exact ⟨layerCl u z, ⟨layerCl_himp_self_eq hz, hcl_eq.trans_lt hlt⟩, hcl_eq.symm⟩

/-- For $u \in \kappa_I$, $z \in \bullet H_u \iff z \to z = u \wedge \neg z \in H_u$. -/
theorem inDottedH_iff_rneg_inLayerH [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : isKappaI u) {z : L} : inDottedH u z ↔ z ⇨ z = u.1 ∧ inLayerH u (rneg z) := by
  refine ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨hzx ▸ mul_mem_layerFiber hx.1
      (rneg_mem_layerFiber (himp_self_eq_of_isPosIdempotent u.2)),
    (rneg_inLayerH_of_inDottedH hu.2 hx hzx).2⟩, fun ⟨hz, hrz⟩ ↦ ⟨rneg z ⇨ u.1,
    himp_inLayerH_of_inLayerH hu.2 hrz, rneg_inj.mp ?_⟩⟩
  rw [rneg_mul_rneg_eq_himp, ← layerCl_def, layerCl_eq_self_of_inLayerH hu.2 hrz]

/-- Expanded characterization of $z \in \bullet H_u$ for $u \in \kappa_I$. -/
theorem inDottedH_iff_rneg_fiber_and_lt [IsOddOrEvenFLeChain L] {u : Skeleton L} (hu : isKappaI u)
    {z : L} : inDottedH u z ↔ z ⇨ z = u.1 ∧ rneg z ⇨ rneg z = u.1 ∧ rneg z * rneg u.1 < rneg z := by
  rw [inDottedH_iff_rneg_inLayerH hu, inLayerH_iff]

/-- Layer group $G_u$:
$x \in G_u \iff x \to x = u \wedge (u \in \kappa_I \implies x \notin \bullet H_u)$. -/
@[expose]
def inLayerGroup (u : Skeleton L) (x : L) : Prop := x ⇨ x = u.1 ∧ (isKappaI u → ¬ inDottedH u x)

/-- Definitional unfolding of `FLeAlgebra.inLayerGroup`. -/
lemma inLayerGroup_def (u : Skeleton L) (x : L) :
    inLayerGroup u x ↔ x ⇨ x = u.1 ∧ (isKappaI u → ¬ inDottedH u x) := Iff.rfl

/-- Characterization of `FLeAlgebra.inLayerGroup`. -/
@[simp, grind =] lemma inLayerGroup_iff (u : Skeleton L) (x : L) :
    inLayerGroup u x ↔ x ⇨ x = u.1 ∧ (isKappaI u → ¬ inDottedH u x) := Iff.rfl

/-- For $u \in \kappa_I$, $x \in G_u$ holds iff $x \to x = u$ and $C_u(x) = x$. -/
theorem inLayerGroup_iff_of_isKappaI [IsOddOrEvenFLeChain L] {u : Skeleton L}
    (hu : isKappaI u) {x : L} : inLayerGroup u x ↔ x ⇨ x = u.1 ∧ layerCl u x = x :=
  (inLayerGroup_iff u x).trans
    ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, not_ne_iff.mp ((inDottedH_iff_layerCl_ne hu hx).not.mp (hnot hu))⟩,
     fun ⟨hx, hcl⟩ ↦ ⟨hx, fun _ hdot ↦ (inDottedH_iff_layerCl_ne hu hx).mp hdot hcl⟩⟩

/-- For $u \notin \kappa_I$, $x \in G_u$ holds iff $x \to x = u$. -/
theorem inLayerGroup_iff_of_not_isKappaI {u : Skeleton L} (hu : ¬ isKappaI u) {x : L} :
    inLayerGroup u x ↔ x ⇨ x = u.1 := by simp [hu]

/-- Every element of $H_u$ belongs to $G_u$. -/
theorem inLayerH.inLayerGroup [IsOddOrEvenFLeChain L] {u : Skeleton L} {x : L}
    (hx : inLayerH u x) : inLayerGroup u x := by
  by_cases hu : isKappaI u
  · exact (inLayerGroup_iff_of_isKappaI hu).mpr ⟨hx.1, layerCl_eq_self_of_inLayerH hu.2 hx⟩
  · exact (inLayerGroup_iff_of_not_isKappaI hu).mpr hx.1

/-- The skeleton element $u$ belongs to $G_u$. -/
lemma one_mem_layerGroup [IsOddOrEvenFLeChain L] (u : Skeleton L) : inLayerGroup u u.1 := by
  have huu := himp_self_eq_of_isPosIdempotent u.2
  by_cases hu : isKappaI u
  · exact (inLayerGroup_iff_of_isKappaI hu).mpr ⟨huu, layerCl_self u⟩
  · exact (inLayerGroup_iff_of_not_isKappaI hu).mpr huu

/-- $G_u$ is closed under $x \mapsto x \to u$. -/
lemma inv_mem_layerGroup [IsOddOrEvenFLeChain L] (u : Skeleton L) {x : L}
    (hx : inLayerGroup u x) : inLayerGroup u (x ⇨ u.1) := by
  have hfib := himp_mem_layerFiber hx.1 (himp_self_eq_of_isPosIdempotent u.2)
  by_cases hu : isKappaI u
  · exact (inLayerGroup_iff_of_isKappaI hu).mpr ⟨hfib, layerCl_himp_eq u x⟩
  · exact (inLayerGroup_iff_of_not_isKappaI hu).mpr hfib

/-- Layer multiplication on `L`: $C_u(x \cdot y)$ if $u \in \kappa_I$, and $x \cdot y$ otherwise. -/
@[expose] noncomputable def layerMul (u : Skeleton L) (x y : L) : L := by
  classical exact if isKappaI u then layerCl u (x * y) else x * y

/-- Evaluation of `layerMul` when $u \in \kappa_I$. -/
@[simp] lemma layerMul_of_isKappaI {u : Skeleton L} (hu : isKappaI u) (x y : L) :
    layerMul u x y = layerCl u (x * y) := by classical simp [layerMul, hu]

/-- Evaluation of `layerMul` when $u \notin \kappa_I$. -/
@[simp] lemma layerMul_of_not_isKappaI {u : Skeleton L} (hu : ¬ isKappaI u) (x y : L) :
    layerMul u x y = x * y := by classical simp [layerMul, hu]

/-- Commutativity of `layerMul`. -/
lemma layerMul_comm (u : Skeleton L) (x y : L) : layerMul u x y = layerMul u y x := by
  by_cases hu : isKappaI u <;> simp [hu, mul_comm]

/-- Monotonicity of `layerMul`. -/
lemma layerMul_le_layerMul (u : Skeleton L) {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    layerMul u x₁ y₁ ≤ layerMul u x₂ y₂ := by
  by_cases hu : isKappaI u
  · simp only [layerMul_of_isKappaI hu]
    exact layerCl_mono u (_root_.ResiduatedLattice.mul_mono hx hy)
  · simp only [layerMul_of_not_isKappaI hu]; exact _root_.ResiduatedLattice.mul_mono hx hy

/-- Closure of $G_u$ under `layerMul`. -/
lemma layerMul_mem_layerGroup [IsOddOrEvenFLeChain L] {u : Skeleton L} {x y : L}
    (hx : inLayerGroup u x) (hy : inLayerGroup u y) : inLayerGroup u (layerMul u x y) := by
  have hxy := mul_mem_layerFiber hx.1 hy.1
  by_cases hu : isKappaI u
  · simp only [layerMul_of_isKappaI hu]
    exact (inLayerGroup_iff_of_isKappaI hu).mpr ⟨layerCl_himp_self_eq hxy, layerCl_idem u _⟩
  · simp only [layerMul_of_not_isKappaI hu]; exact (inLayerGroup_iff_of_not_isKappaI hu).mpr hxy

/-- Associativity of `layerMul`. -/
lemma layerMul_assoc (u : Skeleton L) (x y z : L) :
    layerMul u (layerMul u x y) z = layerMul u x (layerMul u y z) := by
  by_cases hu : isKappaI u <;> simp [hu, mul_assoc]

/-- Left identity law for `layerMul` on $G_u$. -/
lemma one_layerMul [IsOddOrEvenFLeChain L] {u : Skeleton L} {x : L} (hx : inLayerGroup u x) :
    layerMul u u.1 x = x := by
  by_cases hu : isKappaI u
  · simp [hu, self_mul_of_mem_layerFiber hx.1, ((inLayerGroup_iff_of_isKappaI hu).mp hx).2]
  · simp [hu, self_mul_of_mem_layerFiber hx.1]

/-- Inverse law for `layerMul` on $G_u$: $\mathrm{layerMul}\;u\;(x \to u)\;x = u$. -/
lemma himp_layerMul_self [IsOddOrEvenFLeChain L] {u : Skeleton L} {x : L}
    (hx : inLayerGroup u x) : layerMul u (x ⇨ u.1) x = u.1 := by
  rw [layerMul_comm]
  by_cases hu : isKappaI u
  · simp only [layerMul_of_isKappaI hu]; exact layerCl_mul_himp_eq_self hx.1
  · simp only [layerMul_of_not_isKappaI hu]
    rcases kappaO_or_kappaJ_or_kappaI u with hO | hJ | hI
    · have hru_eq : rneg u.1 = u.1 := by rw [hO.1, rneg_one, show (falsum : L) = 1 from hO.2]
      have himp_fib := himp_mem_layerFiber hx.1 (himp_self_eq_of_isPosIdempotent u.2)
      have hw_fib := mul_mem_layerFiber hx.1 himp_fib
      have hw_himp : (x * (x ⇨ u.1)) ⇨ u.1 = u.1 := by
        rw [mul_comm x (x ⇨ u.1), himp_mul_eq_himp_himp, himp_fib]
      have hw_mul : (x * (x ⇨ u.1)) * u.1 = u.1 := rneg_inj.mp (by
        calc rneg ((x * (x ⇨ u.1)) * u.1)
            = rneg ((x * (x ⇨ u.1)) * rneg u.1) := by rw [hru_eq]
          _ = (x * (x ⇨ u.1)) ⇨ u.1 := (himp_eq_rneg_mul_rneg _ _).symm
          _ = rneg u.1 := hw_himp.trans hru_eq.symm)
      rwa [mul_comm, self_mul_of_mem_layerFiber hw_fib] at hw_mul
    · rcases mul_himp_eq_rneg_or_self (isKappaJ_not_isKappaO hJ) hx.1 with hw | hw
      · have h1 := mul_rneg_eq_self_of_mul_himp_eq_rneg hx.1 hw
        exact absurd (by
          calc rneg u.1 * rneg u.1 = (x * (x ⇨ u.1)) * rneg u.1 := by rw [hw]
            _ = x * (x ⇨ u.1) := by rw [mul_right_comm, h1]
            _ = rneg u.1 := hw) hJ
      · exact hw
    · exact absurd hI hu

end LayerGroupsAndTransitions

/-- The layer group $G_u = \{x \in L \mid \mathrm{inLayerGroup}\;u\;x\}$ over $u \in \kappa(L)$. -/
@[expose]
def LayerGroup (L : Type*) [FLeAlgebra L] (u : Skeleton L) : Type _ := { x : L // inLayerGroup u x }

namespace LayerGroup
variable {L : Type*} [FLeAlgebra L] {u : Skeleton L}

/-- Extensionality for elements of `FLeAlgebra.LayerGroup L u`. -/
@[ext] lemma ext {x y : LayerGroup L u} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Coercion from `FLeAlgebra.LayerGroup L u` to `L`. -/
instance instCoeOut : CoeOut (LayerGroup L u) L := ⟨Subtype.val⟩

/-- Linear order on `LayerGroup L u` induced from a totally ordered `FLeAlgebra L`. -/
noncomputable instance instLinearOrder [Std.Total (α := L) (· ≤ ·)] :
    LinearOrder (LayerGroup L u) :=
  let _ := toLinearOrder (L := L); Subtype.instLinearOrder _

/-- Ambient order characterization on `LayerGroup L u`. -/
@[simp, norm_cast] lemma coe_le_coe [Std.Total (α := L) (· ≤ ·)] {x y : LayerGroup L u} :
    (x : L) ≤ y ↔ x ≤ y := Iff.rfl

/-- Ambient strict order characterization on `LayerGroup L u`. -/
@[simp, norm_cast] lemma coe_lt_coe [Std.Total (α := L) (· ≤ ·)] {x y : LayerGroup L u} :
    (x : L) < y ↔ x < y := Iff.rfl

/-- Commutative group structure on `LayerGroup L u`. -/
noncomputable instance instCommGroup [IsOddOrEvenFLeChain L] : CommGroup (LayerGroup L u) where
  mul x y := ⟨layerMul u x.1 y.1, layerMul_mem_layerGroup x.2 y.2⟩
  mul_assoc x y z := ext (layerMul_assoc u x.1 y.1 z.1)
  one := ⟨u.1, one_mem_layerGroup u⟩
  one_mul x := ext (one_layerMul x.2)
  mul_one x := ext ((layerMul_comm u x.1 u.1).trans (one_layerMul x.2))
  inv x := ⟨x.1 ⇨ u.1, inv_mem_layerGroup u x.2⟩
  inv_mul_cancel x := ext (himp_layerMul_self x.2)
  mul_comm x y := ext (layerMul_comm u x.1 y.1)

/-- The identity element of `LayerGroup L u` is `u.1`. -/
lemma coe_one [IsOddOrEvenFLeChain L] : ((1 : LayerGroup L u) : L) = u.1 := rfl

/-- Underlying element of a product in `LayerGroup L u`. -/
lemma coe_mul [IsOddOrEvenFLeChain L] (x y : LayerGroup L u) :
    ((x * y : LayerGroup L u) : L) = layerMul u x.1 y.1 := rfl

/-- Underlying element of a product in `LayerGroup L u` when $u \in \kappa_I$. -/
@[simp] lemma coe_mul_of_isKappaI [IsOddOrEvenFLeChain L] (hu : isKappaI u)
    (x y : LayerGroup L u) : ((x * y : LayerGroup L u) : L) = layerCl u (x.1 * y.1) :=
  layerMul_of_isKappaI hu x.1 y.1

/-- Underlying element of a product in `LayerGroup L u` when $u \notin \kappa_I$. -/
@[simp] lemma coe_mul_of_not_isKappaI [IsOddOrEvenFLeChain L] (hu : ¬ isKappaI u)
    (x y : LayerGroup L u) : ((x * y : LayerGroup L u) : L) = x.1 * y.1 :=
  layerMul_of_not_isKappaI hu x.1 y.1

/-- Underlying element of the inverse in `LayerGroup L u`. -/
@[simp, grind =] lemma coe_inv [IsOddOrEvenFLeChain L] (x : LayerGroup L u) :
    ((x⁻¹ : LayerGroup L u) : L) = x.1 ⇨ u.1 := rfl

/-- `LayerGroup L u` is an ordered commutative group (`IsOrderedMonoid`). -/
instance instIsOrderedMonoid [IsOddOrEvenFLeChain L] : IsOrderedMonoid (LayerGroup L u) :=
  { mul_le_mul_left := fun _ _ hab _ ↦ layerMul_le_layerMul u (coe_le_coe.mpr hab) le_rfl }

end LayerGroup

section SubgroupAndCovers
variable {L : Type*} [FLeAlgebra L] [IsOddOrEvenFLeChain L]

/-- For $u \in \kappa_I$, $H_u = \{x \in G_u \mid \mathrm{inLayerH}\;u\;x\}$ is a subgroup of
`LayerGroup L u`. -/
@[expose] noncomputable def layerSubgroup (u : Skeleton L) (hu : isKappaI u) :
    Subgroup (LayerGroup L u) where
  carrier := { x : LayerGroup L u | inLayerH u x.1 }
  one_mem' := ⟨himp_self_eq_of_isPosIdempotent u.2, by
    rw [LayerGroup.coe_one, self_mul_of_mem_layerFiber
      (rneg_mem_layerFiber (himp_self_eq_of_isPosIdempotent u.2))]
    exact rneg_lt_of_not_kappaO hu.2⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨hx_fib, x', hx', hxx'⟩ := (inLayerH_iff_exists_mul_eq_self_of_isKappaI hu).mp hx
    obtain ⟨hy_fib, y', hy', hyy'⟩ := (inLayerH_iff_exists_mul_eq_self_of_isKappaI hu).mp hy
    have hxy_in : inLayerH u (x.1 * y.1) := (inLayerH_iff_exists_mul_eq_self_of_isKappaI hu).mpr
      ⟨mul_mem_layerFiber hx_fib hy_fib, y' * x', mul_mem_layerFiber hy' hx', by
        calc (x.1 * y.1) * (y' * x')
            = x.1 * ((y.1 * y') * x') := by rw [mul_assoc, mul_assoc y.1 y' x']
          _ = (x.1 * x') * u.1 := by rw [hyy', mul_comm u.1 x', ← mul_assoc]
          _ = u.1 := by rw [hxx', u.2.2]⟩
    change inLayerH u ((x * y : LayerGroup L u) : L)
    rwa [LayerGroup.coe_mul_of_isKappaI hu, layerCl_eq_self_of_inLayerH hu.2 hxy_in]
  inv_mem' {x} hx := himp_inLayerH_of_inLayerH hu.2 hx

/-- Membership characterization for `FLeAlgebra.layerSubgroup u hu`. -/
@[simp, grind =] lemma mem_layerSubgroup_iff {u : Skeleton L} (hu : isKappaI u)
    (x : LayerGroup L u) : x ∈ layerSubgroup u hu ↔ inLayerH u x.1 := Iff.rfl

/-- For $u \in \kappa_J$, $\neg u$ belongs to `LayerGroup L u`. -/
@[expose] def rnegLayer (u : Skeleton L) (hu : isKappaJ u) : LayerGroup L u :=
  ⟨rneg u.1, (inLayerGroup_iff_of_not_isKappaI (isKappaJ_not_isKappaI hu)).mpr
    (rneg_mem_layerFiber (himp_self_eq_of_isPosIdempotent u.2))⟩

/-- The underlying element of `rnegLayer u hu` is `rneg u.1`. -/
@[simp, grind =] lemma coe_rnegLayer {u : Skeleton L} (hu : isKappaJ u) :
    (rnegLayer u hu : L) = rneg u.1 := rfl

/-- For $u \in \kappa_J$, $\neg u$ is covered by `1` in `LayerGroup L u` ($\neg u \lessdot u$). -/
theorem rnegLayer_covBy_one {u : Skeleton L} (hu : isKappaJ u) :
    rnegLayer u hu ⋖ (1 : LayerGroup L u) := by
  refine ⟨rneg_lt_of_not_kappaO (isKappaJ_not_isKappaO hu), fun z hrz hz1 ↦ ?_⟩
  rcases eq_rneg_or_eq_of_mem_layerFiber_between z.2.1 hrz.le hz1.le with hEq | hEq
  · exact hrz.ne (LayerGroup.ext hEq.symm)
  · exact hz1.ne (LayerGroup.ext hEq)

/-- For $u \in \kappa_J$ and $x \in G_u$, $x \cdot \neg u \lessdot x$ in `LayerGroup L u`. -/
theorem mul_rnegLayer_covBy {u : Skeleton L} (hu : isKappaJ u) (x : LayerGroup L u) :
    x * rnegLayer u hu ⋖ x :=
  ⟨by simpa only [OrderIso.mulLeft_apply, mul_one] using
      (OrderIso.mulLeft x).strictMono (rnegLayer_covBy_one hu).1, fun _ h1 h2 ↦
    (rnegLayer_covBy_one hu).2
      (by simpa only [OrderIso.mulLeft_apply, inv_mul_cancel_left] using
        (OrderIso.mulLeft x⁻¹).strictMono h1)
      (by simpa only [OrderIso.mulLeft_apply, inv_mul_cancel] using
        (OrderIso.mulLeft x⁻¹).strictMono h2)⟩

/-- Underlying element of $x \cdot \neg u$ in `LayerGroup L u` for $u \in \kappa_J$. -/
@[simp] lemma coe_mul_rnegLayer {u : Skeleton L} (hu : isKappaJ u) (x : LayerGroup L u) :
    ((x * rnegLayer u hu : LayerGroup L u) : L) = x.1 * rneg u.1 := by
  rw [LayerGroup.coe_mul_of_not_isKappaI (isKappaJ_not_isKappaI hu), coe_rnegLayer]

/-- Lower-cover uniqueness in `LayerGroup L u` for $u \in \kappa_J$:
$y \lessdot x \implies y = x \cdot \neg u$. -/
theorem eq_mul_rnegLayer_of_covBy {u : Skeleton L} (hu : isKappaJ u) {y x : LayerGroup L u}
    (hyx : y ⋖ x) : y = x * rnegLayer u hu := by
  have hcov := mul_rnegLayer_covBy hu x
  rcases lt_trichotomy y (x * rnegLayer u hu) with hlt | rfl | hgt
  · exact absurd hcov.1 (hyx.2 hlt)
  · rfl
  · exact absurd hyx.1 (hcov.2 hgt)

/-- For $u \in \kappa_I$ and $x \in H_u$, $x \cdot \neg u \lessdot x$ inside `LayerFiber L u`. -/
theorem mul_rneg_covBy_of_inLayerH {u : Skeleton L} (hu : isKappaI u) {x : L}
    (hx : inLayerH u x) :
    (⟨x * rneg u.1, mul_mem_layerFiber hx.1
      (rneg_mem_layerFiber (himp_self_eq_of_isPosIdempotent u.2))⟩ : LayerFiber L u) ⋖
      ⟨x, hx.1⟩ := by
  refine ⟨hx.2, fun z h1 h2 ↦ ?_⟩
  have hcl : layerCl u z.1 = x := le_antisymm
    ((layerCl_mono u h2.le).trans_eq (layerCl_eq_self_of_inLayerH hu.2 hx))
    ((layerCl_mul_rneg_eq_of_inLayerH hu hx).symm.trans_le (layerCl_mono u h1.le))
  by_cases hne : layerCl u z.1 = z.1
  · exact h2.ne (LayerFiber.ext (hne.symm.trans hcl))
  · obtain ⟨y, hy, hyz⟩ := (inDottedH_iff_layerCl_ne hu z.2).mpr hne
    have hyeq : y = x := by rw [hyz, layerCl_mul_rneg_eq_of_inLayerH hu hy] at hcl; exact hcl
    rw [hyeq] at hyz; exact h1.ne (LayerFiber.ext hyz).symm

end SubgroupAndCovers

section Transitions
variable {L : Type*} [FLeAlgebra L] [IsOddOrEvenFLeChain L]

private lemma mul_mul_rneg_eq_of_lt {u v : Skeleton L} (huv : u < v) {x : L}
    (hx : x ⇨ x = u.1) : (v.1 * x) * (v.1 * rneg x) = v.1 := by
  rw [mul_assoc, mul_left_comm x v.1 (rneg x), ← mul_assoc, v.2.2,
    mem_layerFiber_iff_mul_rneg.mp hx, mul_comm v.1, rneg_mul_of_isPosIdempotent_lt u.2 v.2 huv]

/-- For $u < v$ in $\kappa(L)$ and $x \to x = u$, we have $(v \cdot x) \to (v \cdot x) = v$. -/
theorem mul_mem_layerFiber_of_lt {u v : Skeleton L} (huv : u < v) {x : L}
    (hx : x ⇨ x = u.1) : (v.1 * x) ⇨ (v.1 * x) = v.1 := by
  let w : L := (v.1 * x) ⇨ (v.1 * x)
  have hw := isPosIdempotent_himp_self (v.1 * x)
  have hle : v.1 ≤ w := CommResiduatedLattice.mul_le_iff_le_himp.mp
    (by rw [mul_comm, ← mul_assoc, v.2.2])
  have hprod := mul_mul_rneg_eq_of_lt huv hx
  have hvw_eq : (v.1 * x) * w = v.1 * x := le_antisymm (CommResiduatedLattice.mul_himp_le _ _)
    (by simpa only [mul_one] using _root_.ResiduatedLattice.mul_mono le_rfl hw.1)
  have hvw : v.1 * w = v.1 := by
    calc v.1 * w = ((v.1 * x) * (v.1 * rneg x)) * w := by rw [hprod]
      _ = ((v.1 * x) * w) * (v.1 * rneg x) := mul_right_comm (v.1 * x) (v.1 * rneg x) w
      _ = v.1 := by rw [hvw_eq, hprod]
  exact le_antisymm ((by simpa only [one_mul] using
    _root_.ResiduatedLattice.mul_mono v.2.1 le_rfl : w ≤ v.1 * w).trans_eq hvw) hle

/-- Property `(G2)` on fibers: for $u < v$ with $v \in \kappa_I$ and $x \to x = u$,
$v \cdot x \in H_v$. -/
theorem inLayerH_mul_of_lt {u v : Skeleton L} (huv : u < v) (hv : isKappaI v) {x : L}
    (hx : x ⇨ x = u.1) : inLayerH v (v.1 * x) :=
  (inLayerH_iff_exists_mul_eq_self_of_isKappaI hv).mpr
    ⟨mul_mem_layerFiber_of_lt huv hx, v.1 * rneg x,
      mul_mem_layerFiber_of_lt huv (rneg_mem_layerFiber hx), mul_mul_rneg_eq_of_lt huv hx⟩

/-- For $u \le v$ in $\kappa(L)$, multiplication by $v$ maps $G_u$ into $G_v$. -/
lemma mul_mem_layerGroup_of_le {u v : Skeleton L} (huv : u ≤ v) {x : L}
    (hx : inLayerGroup u x) : inLayerGroup v (v.1 * x) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rwa [self_mul_of_mem_layerFiber hx.1]
  · by_cases hv : isKappaI v
    · exact (inLayerH_mul_of_lt hlt hv hx.1).inLayerGroup
    · exact (inLayerGroup_iff_of_not_isKappaI hv).mpr (mul_mem_layerFiber_of_lt hlt hx.1)

/-- For $u < v$ in $\kappa(L)$, $v \cdot C_u(z) = v \cdot z$. -/
lemma mul_layerCl_of_lt {u v : Skeleton L} (huv : u < v) (z : L) :
    v.1 * layerCl u z = v.1 * z := by
  have hvr := (mul_comm v.1 (rneg u.1)).trans (rneg_mul_of_isPosIdempotent_lt u.2 v.2 huv)
  calc v.1 * layerCl u z = (v.1 * rneg u.1) * layerCl u z := by rw [hvr]
    _ = v.1 * (layerCl u z * rneg u.1) := by rw [mul_assoc, mul_comm (rneg u.1)]
    _ = (v.1 * rneg u.1) * z := by
      rw [layerCl_mul_rneg_eq u z, mul_comm z (rneg u.1), ← mul_assoc]
    _ = v.1 * z := by rw [hvr]

/-- Transition homomorphism $\varphi_{u,v} : G_u \to_o G_v$ for $u \le v$ in $\kappa(L)$,
sending $x \mapsto v \cdot x$. -/
@[expose] noncomputable def layerTransition (u v : Skeleton L) (huv : u ≤ v) :
    LayerGroup L u →*o LayerGroup L v where
  toFun x := ⟨v.1 * x.1, mul_mem_layerGroup_of_le huv x.2⟩
  map_one' := LayerGroup.ext (by
    change v.1 * u.1 = v.1
    rw [mul_eq_sup_of_isPosIdempotent v.2 u.2, sup_eq_left.mpr (Skeleton.coe_le_coe.mpr huv)])
  map_mul' x y := LayerGroup.ext (by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · change u.1 * layerMul u x.1 y.1 = layerMul u (u.1 * x.1) (u.1 * y.1)
      rw [self_mul_of_mem_layerFiber x.2.1, self_mul_of_mem_layerFiber y.2.1,
        self_mul_of_mem_layerFiber (layerMul_mem_layerGroup x.2 y.2).1]
    · change v.1 * layerMul u x.1 y.1 = layerMul v (v.1 * x.1) (v.1 * y.1)
      have hmul_eq : v.1 * layerMul u x.1 y.1 = v.1 * (x.1 * y.1) := by
        by_cases hu : isKappaI u
        · rw [layerMul_of_isKappaI hu, mul_layerCl_of_lt hlt]
        · rw [layerMul_of_not_isKappaI hu]
      have hprod : (v.1 * x.1) * (v.1 * y.1) = v.1 * (x.1 * y.1) := by
        rw [mul_assoc, mul_left_comm x.1 v.1 y.1, ← mul_assoc, v.2.2]
      rw [hmul_eq]
      by_cases hv : isKappaI v
      · have hin := inLayerH_mul_of_lt hlt hv (mul_mem_layerFiber x.2.1 y.2.1)
        rw [layerMul_of_isKappaI hv, hprod, layerCl_eq_self_of_inLayerH hv.2 hin]
      · rw [layerMul_of_not_isKappaI hv, hprod])
  monotone' _ _ hab := _root_.ResiduatedLattice.mul_mono le_rfl (LayerGroup.coe_le_coe.mpr hab)

/-- Evaluation of `layerTransition u v huv` on `x : LayerGroup L u`. -/
@[simp, grind =] lemma layerTransition_apply (u v : Skeleton L) (huv : u ≤ v)
    (x : LayerGroup L u) : (layerTransition u v huv x : L) = v.1 * x.1 := rfl

/-- Direct-system identity law `(D1)`: $\varphi_{u,u}(x) = x$. -/
theorem layerTransition_self_apply (u : Skeleton L) (x : LayerGroup L u) :
    layerTransition u u le_rfl x = x := LayerGroup.ext (self_mul_of_mem_layerFiber x.2.1)

/-- Direct-system identity law `(D1)` at homomorphism level: $\varphi_{u,u} = \mathrm{id}_{G_u}$. -/
@[simp] theorem layerTransition_self (u : Skeleton L) :
    layerTransition u u le_rfl = OrderMonoidHom.id _ :=
  DFunLike.ext _ _ (layerTransition_self_apply u)

/-- Direct-system cocycle law `(D2)`: $\varphi_{v,w}(\varphi_{u,v}(x)) = \varphi_{u,w}(x)$. -/
@[simp] theorem layerTransition_comp_apply {u v w : Skeleton L} (huv : u ≤ v) (hvw : v ≤ w)
    (x : LayerGroup L u) : layerTransition v w hvw (layerTransition u v huv x) =
      layerTransition u w (huv.trans hvw) x := LayerGroup.ext (by
  change w.1 * (v.1 * x.1) = w.1 * x.1
  rw [← mul_assoc, mul_eq_sup_of_isPosIdempotent w.2 v.2,
    sup_eq_left.mpr (Skeleton.coe_le_coe.mpr hvw)])

/-- Direct-system cocycle law `(D2)`: $\varphi_{v,w} \circ \varphi_{u,v} = \varphi_{u,w}$. -/
theorem layerTransition_comp {u v w : Skeleton L} (huv : u ≤ v) (hvw : v ≤ w) :
    (layerTransition v w hvw).comp (layerTransition u v huv) =
      layerTransition u w (huv.trans hvw) := DFunLike.ext _ _ (layerTransition_comp_apply huv hvw)

/-- Transition image property `(G2)`: for $u < v$ with $v \in \kappa_I$, $v \cdot x \in H_v$. -/
theorem layerTransition_mem_layerH {u v : Skeleton L} (huv : u < v) (hv : isKappaI v)
    (x : LayerGroup L u) : inLayerH v (v.1 * x.1) := inLayerH_mul_of_lt huv hv x.2.1

/-- Transition image `(G2)` in `LayerGroup L v`: for $u < v$, $\varphi_{u,v}(x) \in H_v$. -/
theorem layerTransition_mem_layerSubgroup {u v : Skeleton L} (huv : u < v) (hv : isKappaI v)
    (x : LayerGroup L u) :
    layerTransition u v huv.le x ∈ layerSubgroup v hv := layerTransition_mem_layerH huv hv x

/-- For $u < v$ in $\kappa(L)$, $v \cdot \neg u = v$. -/
theorem mul_rneg_eq_of_lt {u v : Skeleton L} (huv : u < v) :
    v.1 * rneg u.1 = v.1 :=
  (mul_comm v.1 (rneg u.1)).trans (rneg_mul_of_isPosIdempotent_lt u.2 v.2 huv)

/-- Jump absorption `(G3)` on `LayerGroup`: for $u < v$ ($u \in \kappa_J$),
$\varphi_{u,v}(\neg u) = 1_{G_v}$. -/
theorem layerTransition_rnegLayer {u v : Skeleton L} (huv : u < v) (hu : isKappaJ u) :
    layerTransition u v huv.le (rnegLayer u hu) = 1 :=
  LayerGroup.ext (mul_rneg_eq_of_lt huv)

end Transitions
end FLeAlgebra

/-! ### Section 6: Concrete Nontrivial Odd and Even Models -/

/-- The three-element odd Sugihara chain $\mathbf{S}_3 = \{-1 < 0 < 1\}$ with unit and falsum
at $0$ and involution $\neg x = -x$. -/
inductive OddSugiharaThree : Type
  /-- The negative element $-1$. -/ | neg
  /-- The monoidal identity and falsum element $0$. -/ | zero
  /-- The positive idempotent element $+1$. -/ | pos
  deriving DecidableEq

namespace OddSugiharaThree

/-- Integer representation of `OddSugiharaThree` ($-1, 0, 1$). -/
@[expose] def toInt : OddSugiharaThree → ℤ | .neg => -1 | .zero => 0 | .pos => 1

/-- Sugihara multiplication on `OddSugiharaThree`. -/
@[expose] def mulOp : OddSugiharaThree → OddSugiharaThree → OddSugiharaThree
  | .zero, y => y | x, .zero => x | .pos, .pos => .pos | .neg, _ => .neg | _, .neg => .neg

/-- Residual implication on `OddSugiharaThree`. -/
@[expose] def himpOp : OddSugiharaThree → OddSugiharaThree → OddSugiharaThree
  | .zero, y => y | .neg, _ => .pos | .pos, .pos => .pos | .pos, _ => .neg

/-- Lattice join on `OddSugiharaThree`. -/
@[expose] def supOp : OddSugiharaThree → OddSugiharaThree → OddSugiharaThree
  | .pos, _ => .pos | _, .pos => .pos | .zero, _ => .zero | _, .zero => .zero | .neg, .neg => .neg

/-- Lattice meet on `OddSugiharaThree`. -/
@[expose] def infOp : OddSugiharaThree → OddSugiharaThree → OddSugiharaThree
  | .neg, _ => .neg | _, .neg => .neg | .zero, _ => .zero | _, .zero => .zero | .pos, .pos => .pos

/-- `OddSugiharaThree` forms an $\mathbf{FL}_e$-algebra with `1 = zero` and `falsum = zero`. -/
instance instFLeAlgebra : FLeAlgebra OddSugiharaThree where
  le x y := x.toInt ≤ y.toInt; lt x y := x.toInt < y.toInt
  le_refl _ := Int.le_refl _; le_trans _ _ _ := Int.le_trans
  lt_iff_le_not_ge _ _ := _root_.lt_iff_le_not_ge
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> simp_all [toInt]
  sup := supOp; inf := infOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [supOp, toInt]
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [infOp, toInt]
  mul := mulOp; one := .zero; himp := himpOp; falsum := .zero
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Linear order on `OddSugiharaThree` with `neg < zero < pos`. -/
instance instLinearOrder : LinearOrder OddSugiharaThree where
  le_total x y := Int.le_total x.toInt y.toInt
  toDecidableLE x y := inferInstanceAs (Decidable (x.toInt ≤ y.toInt))
  toDecidableLT x y := inferInstanceAs (Decidable (x.toInt < y.toInt))
  toDecidableEq := inferInstance
  min := infOp; max := supOp
  min_def x y := by cases x <;> cases y <;> rfl
  max_def x y := by cases x <;> cases y <;> rfl

/-- Residual negation on `OddSugiharaThree` swaps `neg` and `pos` and fixes `zero`. -/
@[simp, grind =] lemma rneg_eq (x : OddSugiharaThree) :
    FLeAlgebra.rneg x = match x with | .neg => .pos | .zero => .zero | .pos => .neg := by
  cases x <;> rfl

/-- `OddSugiharaThree` is an involutive $\mathbf{FL}_e$-algebra. -/
instance instIsInvolutiveFLe : IsInvolutiveFLe OddSugiharaThree := ⟨fun x ↦ by cases x <;> rfl⟩

/-- `OddSugiharaThree` is odd ($f = 1$). -/
theorem isOddFLe : IsOddFLe OddSugiharaThree := rfl

/-- `OddSugiharaThree` is an odd or even involutive $\mathbf{FL}_e$-chain. -/
instance instIsOddOrEvenFLeChain : IsOddOrEvenFLeChain OddSugiharaThree :=
  ⟨fun x y ↦ Int.le_total x.toInt y.toInt, Or.inl isOddFLe⟩

/-- `OddSugiharaThree` is nontrivial, witnessed by `neg ≠ pos`. -/
instance instNontrivial : Nontrivial OddSugiharaThree := ⟨.neg, .pos, by decide⟩

/-- The positive element `pos` gives a skeleton element in $\kappa_I$ of `OddSugiharaThree`. -/
theorem isKappaI_pos :
    FLeAlgebra.isKappaI (⟨.pos, ⟨by decide, rfl⟩⟩ : FLeAlgebra.Skeleton OddSugiharaThree) :=
  ⟨rfl, fun hO ↦ (by decide : OddSugiharaThree.pos ≠ OddSugiharaThree.zero) hO.1⟩

end OddSugiharaThree

/-- The integer even involutive $\mathbf{FL}_e$-chain on $\mathbb{Z}$ with unit $0$, falsum $-1$,
addition as multiplication, $x \to y = y - x$, and $\neg x = -1 - x$. -/
structure IntEvenFLeChain : Type where
  /-- The underlying integer of an element of `IntEvenFLeChain`. -/
  val : ℤ

namespace IntEvenFLeChain

/-- Extensionality for elements of `IntEvenFLeChain`. -/
@[ext] lemma ext {x y : IntEvenFLeChain} (h : x.val = y.val) : x = y := by cases x; cases y; congr

/-- Decidable equality on `IntEvenFLeChain`. -/
instance instDecidableEq : DecidableEq IntEvenFLeChain :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨ext, congrArg val⟩

/-- `IntEvenFLeChain` forms an $\mathbf{FL}_e$-algebra with `1 = ⟨0⟩` and `falsum = ⟨-1⟩`. -/
instance instFLeAlgebra : FLeAlgebra IntEvenFLeChain where
  le x y := x.val ≤ y.val; lt x y := x.val < y.val
  le_refl x := Int.le_refl x.val; le_trans _ _ _ := Int.le_trans
  lt_iff_le_not_ge _ _ := _root_.lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ext (Int.le_antisymm h1 h2)
  sup x y := ⟨max x.val y.val⟩; inf x y := ⟨min x.val y.val⟩
  le_sup_left x y := le_max_left x.val y.val; le_sup_right x y := le_max_right x.val y.val
  inf_le_left x y := min_le_left x.val y.val; inf_le_right x y := min_le_right x.val y.val
  sup_le _ _ _ := max_le; le_inf _ _ _ := le_min
  mul x y := ⟨x.val + y.val⟩; one := ⟨0⟩; himp x y := ⟨y.val - x.val⟩; falsum := ⟨-1⟩
  mul_assoc x y z := ext (Int.add_assoc x.val y.val z.val)
  one_mul x := ext (Int.zero_add x.val); mul_one x := ext (Int.add_zero x.val)
  mul_comm x y := ext (Int.add_comm x.val y.val)
  mul_le_iff_le_himp {x y z} := by change x.val + y.val ≤ z.val ↔ y.val ≤ z.val - x.val; omega

/-- Linear order on `IntEvenFLeChain` inherited from $\mathbb{Z}$. -/
instance instLinearOrder : LinearOrder IntEvenFLeChain where
  le_total x y := Int.le_total x.val y.val
  toDecidableLE x y := inferInstanceAs (Decidable (x.val ≤ y.val))
  toDecidableLT x y := inferInstanceAs (Decidable (x.val < y.val))
  toDecidableEq := inferInstance
  min x y := ⟨min x.val y.val⟩; max x y := ⟨max x.val y.val⟩
  min_def x y := by
    change (⟨min x.val y.val⟩ : IntEvenFLeChain) = if x.val ≤ y.val then x else y
    split_ifs with h; · exact ext (min_eq_left h)
    exact ext (min_eq_right (le_of_not_ge h))
  max_def x y := by
    change (⟨max x.val y.val⟩ : IntEvenFLeChain) = if x.val ≤ y.val then y else x
    split_ifs with h; · exact ext (max_eq_right h)
    exact ext (max_eq_left (le_of_not_ge h))

/-- Order comparison on `IntEvenFLeChain` agrees with $\mathbb{Z}$. -/
@[simp, grind =] lemma val_le_iff (x y : IntEvenFLeChain) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Strict order comparison on `IntEvenFLeChain` agrees with $\mathbb{Z}$. -/
@[simp, grind =] lemma val_lt_iff (x y : IntEvenFLeChain) : x < y ↔ x.val < y.val := Iff.rfl

/-- Underlying integer of `1` in `IntEvenFLeChain`. -/
@[simp, grind =] lemma val_one : (1 : IntEvenFLeChain).val = 0 := rfl

/-- Underlying integer of `falsum` in `IntEvenFLeChain`. -/
@[simp, grind =] lemma val_falsum : (FLeAlgebra.falsum : IntEvenFLeChain).val = -1 := rfl

/-- Underlying integer of a product in `IntEvenFLeChain`. -/
@[simp, grind =] lemma val_mul (x y : IntEvenFLeChain) : (x * y).val = x.val + y.val := rfl

/-- Underlying integer of residual implication in `IntEvenFLeChain`. -/
@[simp, grind =] lemma val_himp (x y : IntEvenFLeChain) : (x ⇨ y).val = y.val - x.val := rfl

/-- Underlying integer of residual negation in `IntEvenFLeChain`. -/
@[simp, grind =] lemma val_rneg (x : IntEvenFLeChain) : (FLeAlgebra.rneg x).val = -1 - x.val := rfl

/-- `IntEvenFLeChain` is an involutive $\mathbf{FL}_e$-algebra. -/
instance instIsInvolutiveFLe : IsInvolutiveFLe IntEvenFLeChain := ⟨fun x ↦ ext (by simp)⟩

/-- `IntEvenFLeChain` is even ($x < 0 \iff x \le -1$). -/
theorem isEvenFLe : IsEvenFLe IntEvenFLeChain := fun x ↦ by simp [val_lt_iff, val_le_iff]; omega

/-- `IntEvenFLeChain` is an odd or even involutive $\mathbf{FL}_e$-chain. -/
instance instIsOddOrEvenFLeChain : IsOddOrEvenFLeChain IntEvenFLeChain :=
  ⟨fun x y ↦ Int.le_total x.val y.val, Or.inr isEvenFLe⟩

/-- `IntEvenFLeChain` is nontrivial, witnessed by `⟨0⟩ ≠ ⟨1⟩`. -/
instance instNontrivial : Nontrivial IntEvenFLeChain := ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- The bottom skeleton element of `IntEvenFLeChain` lies in $\kappa_J$. -/
theorem isKappaJ_bot : FLeAlgebra.isKappaJ (⊥ : FLeAlgebra.Skeleton IntEvenFLeChain) :=
  fun hEq ↦ by have hv := congrArg IntEvenFLeChain.val hEq; simp at hv

end IntEvenFLeChain

/-- Non-vacuity witness: there exists a nontrivial odd involutive $\mathbf{FL}_e$-chain. -/
theorem exists_nontrivial_odd_fle_chain : ∃ (L : Type) (_ : FLeAlgebra L),
    IsOddOrEvenFLeChain L ∧ IsOddFLe L ∧ Nontrivial L ∧ Nonempty (LinearOrder L) :=
  ⟨OddSugiharaThree, inferInstance, inferInstance,
    OddSugiharaThree.isOddFLe, inferInstance, ⟨inferInstance⟩⟩

/-- Non-vacuity witness: there exists a nontrivial even involutive $\mathbf{FL}_e$-chain. -/
theorem exists_nontrivial_even_fle_chain : ∃ (L : Type) (_ : FLeAlgebra L),
    IsOddOrEvenFLeChain L ∧ IsEvenFLe L ∧ Nontrivial L ∧ Nonempty (LinearOrder L) :=
  ⟨IntEvenFLeChain, inferInstance, inferInstance,
    IntEvenFLeChain.isEvenFLe, inferInstance, ⟨inferInstance⟩⟩

end ResiduatedLattice

end PaperLib

end
