module

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Transitivity and Ideals in BE Algebras

This module formalizes transitive BE algebras (`BEAlgebra.IsTransitive`), Ahn and So's theorem that
every self-distributive BE algebra is transitive, the fact that every BCK algebra is transitive,
and the theory of ideals (`BEAlgebra.IsIdeal`) in BE algebras together with the characterization of
ideals via top-element membership and right-implication modus ponens.

## Main declarations

- `BEAlgebra.IsTransitive`: transitivity property $y \to z \le (x \to y) \to (x \to z)$ in a BE
  algebra.
- `BEAlgebra.IsTransitive.imp_le_imp_imp`, `BEAlgebra.IsTransitive.imp_imp_le_imp_imp`: order and
  implication inequalities in transitive BE algebras.
- `BEAlgebra.IsSelfDistributive.isTransitive`: every self-distributive BE algebra is transitive.
- `BCKAlgebra.isTransitive`: every BCK algebra is transitive.
- `BEAlgebra.IsIdeal`, `BEAlgebra.isIdeal_iff`: ideals $I \subseteq X$ of a BE algebra and their
  equivalence with $1 \in I$ and closedness under $x \to (y \to z) \in I \land y \in I \implies
  x \to z \in I$.
- `BEAlgebra.IsIdeal.nonempty`, `BEAlgebra.IsIdeal.one_mem`, `BEAlgebra.IsIdeal.imp_mem`,
  `BEAlgebra.IsIdeal.mem_of_imp_imp_mem`, `BEAlgebra.IsIdeal.mem_of_imp_mem`,
  `BEAlgebra.IsIdeal.mem_of_le`, `BEAlgebra.IsIdeal.cup_mem_left`, `BEAlgebra.isIdeal_univ`,
  `BEAlgebra.isIdeal_iInter`: closure and lattice properties of ideals in BE algebras.
- `Bool.isTransitive`, `Bool.isIdeal_singleton_true`: concrete verification on `Bool`.
-/

public section

section TransitiveBE

namespace BEAlgebra

/-- A BE algebra $(X, \to, 1)$ is *transitive* if $y \to z \le (x \to y) \to (x \to z)$ for all
$x, y, z \in X$. -/
@[expose]
def IsTransitive (X : Type*) [BEAlgebra X] : Prop :=
  ∀ x y z : X, imp y z ≤ imp (imp x y) (imp x z)

/-- Definitional unfolding of `BEAlgebra.IsTransitive`. -/
theorem isTransitive_def (X : Type*) [BEAlgebra X] :
    IsTransitive X = ∀ x y z : X, imp y z ≤ imp (imp x y) (imp x z) :=
  rfl

/-- Characterization of `BEAlgebra.IsTransitive`. -/
theorem isTransitive_iff {X : Type*} [BEAlgebra X] :
    IsTransitive X ↔ ∀ x y z : X, imp y z ≤ imp (imp x y) (imp x z) :=
  Iff.rfl

/-- In a transitive BE algebra, $y \to z \le (x \to y) \to (x \to z)$. -/
theorem IsTransitive.imp_le_imp_imp {X : Type*} [BEAlgebra X] (h : IsTransitive X) (x y z : X) :
    imp y z ≤ imp (imp x y) (imp x z) :=
  h x y z

/-- In a transitive BE algebra, $((y \to z) \to z) \to ((x \to (y \to z)) \to (x \to z)) = 1$. -/
theorem IsTransitive.imp_imp_le_imp_imp {X : Type*} [BEAlgebra X] (h : IsTransitive X)
    (x y z : X) :
    imp (imp (imp y z) z) (imp (imp x (imp y z)) (imp x z)) = 1 :=
  (le_iff_imp_eq_one _ _).1 (h x (imp y z) z)

/-- Every self-distributive BE algebra is transitive. -/
theorem IsSelfDistributive.isTransitive {X : Type*} [BEAlgebra X] (h : IsSelfDistributive X) :
    IsTransitive X := by
  intro x y z
  rw [le_iff_imp_eq_one, ← h x y z, imp_left_comm, imp_self, imp_one]

end BEAlgebra

namespace BCKAlgebra

/-- Every BCK algebra is a transitive BE algebra. -/
theorem isTransitive (X : Type*) [BCKAlgebra X] : BEAlgebra.IsTransitive X := by
  intro x y z
  rw [BEAlgebra.le_iff_imp_eq_one, BEAlgebra.imp_left_comm]
  exact bckImp_trans x y z

end BCKAlgebra

end TransitiveBE

section BEIdeals

namespace BEAlgebra

/-- A subset $I$ of a BE algebra $X$ is an *ideal* of $X$ if $I$ is nonempty, $x \to s \in I$ for
all $x \in X$ and $s \in I$, and $(s \to (q \to x)) \to x \in I$ for all $x \in X$ and
$s, q \in I$. -/
@[expose]
def IsIdeal {X : Type*} [BEAlgebra X] (I : Set X) : Prop :=
  I.Nonempty ∧
    (∀ x : X, ∀ s ∈ I, imp x s ∈ I) ∧
    (∀ x : X, ∀ s ∈ I, ∀ q ∈ I, imp (imp s (imp q x)) x ∈ I)

/-- Definitional unfolding of `BEAlgebra.IsIdeal`. -/
theorem isIdeal_def {X : Type*} [BEAlgebra X] (I : Set X) :
    IsIdeal I = (I.Nonempty ∧
      (∀ x : X, ∀ s ∈ I, imp x s ∈ I) ∧
      (∀ x : X, ∀ s ∈ I, ∀ q ∈ I, imp (imp s (imp q x)) x ∈ I)) :=
  rfl

/-- Characterization of ideals in a BE algebra: a subset $I \subseteq X$ is an ideal if and only if
$1 \in I$ and whenever $y \in I$ and $x \to (y \to z) \in I$, we have $x \to z \in I$. -/
theorem isIdeal_iff {X : Type*} [BEAlgebra X] {I : Set X} :
    IsIdeal I ↔
      (1 : X) ∈ I ∧ ∀ x z : X, ∀ y ∈ I, imp x (imp y z) ∈ I → imp x z ∈ I := by
  constructor
  · rintro ⟨⟨s₀, hs₀⟩, hclosed₁, hclosed₂⟩
    refine ⟨?_, ?_⟩
    · have h1 : imp s₀ s₀ ∈ I := hclosed₁ s₀ s₀ hs₀
      rwa [imp_self] at h1
    · intro x z y hy hxyz
      have hyxz : imp y (imp x z) ∈ I := by
        rwa [imp_left_comm] at hxyz
      have hstep := hclosed₂ (imp x z) (imp y (imp x z)) hyxz y hy
      rwa [imp_self, one_imp] at hstep
  · rintro ⟨h1, hmp⟩
    refine ⟨⟨1, h1⟩, ?_, ?_⟩
    · intro x s hs
      have hmem : imp 1 (imp s (imp x s)) ∈ I := by
        rw [one_imp, imp_left_comm, imp_self, imp_one]
        exact h1
      have hres := hmp 1 (imp x s) s hs hmem
      rwa [one_imp] at hres
    · intro x s hs q hq
      have hmem₁ : imp 1 (imp s (imp (imp s (imp q x)) (imp q x))) ∈ I := by
        rw [one_imp, imp_left_comm s, imp_self]
        exact h1
      have hstep₁ : imp (imp s (imp q x)) (imp q x) ∈ I := by
        have hres := hmp 1 (imp (imp s (imp q x)) (imp q x)) s hs hmem₁
        rwa [one_imp] at hres
      have hmem₂ : imp 1 (imp q (imp (imp s (imp q x)) x)) ∈ I := by
        rw [one_imp, imp_left_comm q]
        exact hstep₁
      have hres₂ := hmp 1 (imp (imp s (imp q x)) x) q hq hmem₂
      rwa [one_imp] at hres₂

section IdealProperties

variable {X : Type*} [BEAlgebra X] {I : Set X}

/-- Every ideal of a BE algebra is nonempty. -/
theorem IsIdeal.nonempty (hI : IsIdeal I) : I.Nonempty :=
  hI.1

/-- Every ideal of a BE algebra contains `1`. -/
theorem IsIdeal.one_mem (hI : IsIdeal I) : (1 : X) ∈ I :=
  (isIdeal_iff.1 hI).1

/-- In an ideal $I$ of a BE algebra, $s \in I$ implies $x \to s \in I$. -/
theorem IsIdeal.imp_mem (hI : IsIdeal I) (x : X) {s : X} (hs : s ∈ I) : imp x s ∈ I :=
  hI.2.1 x s hs

/-- In an ideal $I$ of a BE algebra, $y \in I$ and $x \to (y \to z) \in I$ imply $x \to z \in I$. -/
theorem IsIdeal.mem_of_imp_imp_mem (hI : IsIdeal I) (x z : X) {y : X} (hy : y ∈ I)
    (h : imp x (imp y z) ∈ I) : imp x z ∈ I :=
  (isIdeal_iff.1 hI).2 x z y hy h

/-- Modus ponens for ideals of a BE algebra: $y \in I$ and $y \to z \in I$ imply $z \in I$. -/
theorem IsIdeal.mem_of_imp_mem (hI : IsIdeal I) {y z : X} (hy : y ∈ I) (hyz : imp y z ∈ I) :
    z ∈ I := by
  have h1 : imp 1 (imp y z) ∈ I := by
    rwa [one_imp]
  have h2 := hI.mem_of_imp_imp_mem 1 z hy h1
  rwa [one_imp] at h2

/-- Ideals of a BE algebra are upward closed under the BE relation $\le$: $x \in I$ and $x \le y$
imply $y \in I$. -/
theorem IsIdeal.mem_of_le (hI : IsIdeal I) {x y : X} (hx : x ∈ I) (hxy : x ≤ y) : y ∈ I :=
  hI.mem_of_imp_mem hx ((le_iff_imp_eq_one x y).1 hxy ▸ hI.one_mem)

/-- In an ideal $I$ of a BE algebra, $x \in I$ implies $x \sqcup_{\mathrm{BE}} y =
(x \to y) \to y \in I$. -/
theorem IsIdeal.cup_mem_left (hI : IsIdeal I) {x : X} (hx : x ∈ I) (y : X) : cup x y ∈ I :=
  hI.mem_of_le hx (le_cup x y)

end IdealProperties

/-- The whole carrier `Set.univ` is an ideal of any BE algebra. -/
theorem isIdeal_univ (X : Type*) [BEAlgebra X] : IsIdeal (Set.univ : Set X) :=
  isIdeal_iff.2 ⟨Set.mem_univ 1, fun _ _ _ _ _ ↦ Set.mem_univ _⟩

/-- Any nonempty intersection of ideals of a BE algebra is an ideal. -/
theorem isIdeal_iInter {ι : Sort*} {X : Type*} [BEAlgebra X] {I : ι → Set X}
    (hI : ∀ i, IsIdeal (I i)) (hne : (⋂ i, I i).Nonempty) : IsIdeal (⋂ i, I i) := by
  refine ⟨hne, ?_, ?_⟩
  · intro x s hs
    rw [Set.mem_iInter] at hs ⊢
    exact fun i ↦ (hI i).imp_mem x (hs i)
  · intro x s hs q hq
    rw [Set.mem_iInter] at hs hq ⊢
    exact fun i ↦ (hI i).2.2 x s (hs i) q (hq i)

end BEAlgebra

namespace Bool

/-- The canonical two-element BE algebra `Bool` is transitive. -/
theorem isTransitive : BEAlgebra.IsTransitive Bool := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

/-- The singleton `{true}` is an ideal of the canonical BE algebra `Bool`. -/
theorem isIdeal_singleton_true : BEAlgebra.IsIdeal ({true} : Set Bool) := by
  rw [BEAlgebra.isIdeal_iff]
  refine ⟨rfl, fun x z y hy h ↦ ?_⟩
  cases x <;> cases y <;> cases z <;>
    (simp only [Set.mem_singleton_iff] at hy h ⊢; revert hy h; decide)

end Bool

end BEIdeals

end
