module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic

/-!
# Dujella's $D(k)$-Quadruple Exclusion Conjecture and Sharpness Witnesses

This module formulates Dujella's $D(k)$-quadruple exclusion conjecture for positive-integer
Diophantine sets and establishes unconditional base cases, sharpness witnesses, and a
conditional triple-extension elimination criterion:

1. **The Dujella exclusion set** `PaperLib.Finset.dujellaQuadrupleExclusions`
   ($E := \{-4, -3, -1, 3, 5, 8, 12, 20\} \subset \mathbb{Z}$): membership characterization, exact
   cardinality $|E| = 8$, and disjointness from the congruence class $k \equiv 2 \pmod{4}$.
2. **Canonical conjecture predicates** `PaperLib.Finset.DujellaQuadrupleConjectureAt` and
   `PaperLib.Finset.DujellaQuadrupleConjecture`: formulated as `Prop` predicates under standard
   Lean axioms following Dujella (1993, *Generalization of a problem of Diophantus*, Acta Arith.
   65, 15–27), conjecturing that no $D(k)$-quadruple of positive integers exists for any $k \in E$
   (with the cases $k \in \{-1, -4\}$ unconditionally resolved by Bonciocat–Cipu–Mignotte, 2022,
   and $k \in \{-3, 3, 5, 8, 12, 20\}$ remaining open).
3. **Unconditional cases, sharpness witnesses, and conditional elimination**: unconditional truth of
   `PaperLib.Finset.DujellaQuadrupleConjectureAt k` when $k \notin E$ and in particular when
   $k \equiv 2 \pmod{4}$; explicit $D(k)$-triples for all $8$ shifts $k \in E$ showing
   $\max\{|S| : S \text{ is a } D(k)\text{-set}\} = 3$ under the conjecture; Fermat's
   $D(1)$-quadruple $\{1, 3, 8, 120\}$ witnessing $k \notin E$; and the conditional elimination
   lemma showing that no fixed $c \in \mathbb{N}$ can extend every $D(k)$-triple to a
   $D(k)$-quadruple under `PaperLib.Finset.DujellaQuadrupleConjectureAt k`.

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero custom
axioms).

## Main declarations

- `PaperLib.Finset.dujellaQuadrupleExclusions`,
  `PaperLib.Finset.dujellaQuadrupleExclusions_def`,
  `PaperLib.Finset.mem_dujellaQuadrupleExclusions_iff`,
  `PaperLib.Finset.card_dujellaQuadrupleExclusions`,
  `PaperLib.Finset.not_mem_dujellaQuadrupleExclusions_of_emod_four_eq_two`,
  `PaperLib.Finset.not_mem_dujellaQuadrupleExclusions_of_modEq_four`:
  the $8$-element exclusion set $E = \{-4, -3, -1, 3, 5, 8, 12, 20\}$ and modulo-$4$ disjointness.
- `PaperLib.Finset.DujellaQuadrupleConjectureAt`,
  `PaperLib.Finset.dujellaQuadrupleConjectureAt_def`,
  `PaperLib.Finset.dujellaQuadrupleConjectureAt_iff`,
  `PaperLib.Finset.DujellaQuadrupleConjectureAt.not_exists_quadruple`,
  `PaperLib.Finset.DujellaQuadrupleConjectureAt.card_le_three`,
  `PaperLib.Finset.DujellaQuadrupleConjectureAt.not_exists_tuple_of_le`:
  pointwise conjecture predicate and cardinality/$m$-tuple consequences.
- `PaperLib.Finset.DujellaQuadrupleConjecture`,
  `PaperLib.Finset.dujellaQuadrupleConjecture_def`,
  `PaperLib.Finset.dujellaQuadrupleConjecture_iff`,
  `PaperLib.Finset.dujellaQuadrupleConjecture_iff_forall_mem`,
  `PaperLib.Finset.DujellaQuadrupleConjecture.at`,
  `PaperLib.Finset.DujellaQuadrupleConjecture.not_exists_quadruple`,
  `PaperLib.Finset.DujellaQuadrupleConjecture.card_le_three`:
  global conjecture predicate and specialization API.
- `PaperLib.Finset.dujellaQuadrupleConjectureAt_of_not_mem`,
  `PaperLib.Finset.dujellaQuadrupleConjectureAt_of_emod_four_eq_two`,
  `PaperLib.Finset.dujellaQuadrupleConjectureAt_of_modEq_four`,
  `PaperLib.Finset.exists_isDiophantineTuple_three_of_mem_dujellaQuadrupleExclusions`,
  `PaperLib.Finset.DujellaQuadrupleConjectureAt.isGreatest_card_isDiophantineSet`,
  `PaperLib.Finset.exists_isDiophantineTuple_four_not_mem_dujellaQuadrupleExclusions`,
  `PaperLib.Finset.DujellaQuadrupleConjectureAt.not_exists_triple_insert_quadruple`:
  unconditional base cases, sharpness witnesses inside and outside $E$, and conditional
  non-extendability of $D(k)$-triples.
-/

public section

namespace PaperLib.Finset

/-! ### The Dujella exclusion set -/

/-- The finite set $\{-4, -3, -1, 3, 5, 8, 12, 20\} \subset \mathbb{Z}$ of shifts $k$
conjectured by Dujella (1993, *Generalization of a problem of Diophantus*, Acta Arith. 65,
15–27) to admit no positive-integer $D(k)$-quadruple (with $k \in \{-1, -4\}$ resolved
unconditionally by Bonciocat–Cipu–Mignotte, 2022). -/
@[expose]
def dujellaQuadrupleExclusions : Finset ℤ :=
  {-4, -3, -1, 3, 5, 8, 12, 20}

/-- Defining formula for `PaperLib.Finset.dujellaQuadrupleExclusions`. -/
theorem dujellaQuadrupleExclusions_def :
    dujellaQuadrupleExclusions = {-4, -3, -1, 3, 5, 8, 12, 20} :=
  rfl

/-- Membership characterization for `PaperLib.Finset.dujellaQuadrupleExclusions`. -/
@[grind =]
theorem mem_dujellaQuadrupleExclusions_iff {k : ℤ} :
    k ∈ dujellaQuadrupleExclusions ↔
      k = -4 ∨ k = -3 ∨ k = -1 ∨ k = 3 ∨ k = 5 ∨ k = 8 ∨ k = 12 ∨ k = 20 := by
  rw [dujellaQuadrupleExclusions_def]
  simp

/-- Exact cardinality of `PaperLib.Finset.dujellaQuadrupleExclusions`: it has $8$ elements. -/
@[simp]
theorem card_dujellaQuadrupleExclusions : dujellaQuadrupleExclusions.card = 8 := by
  rw [dujellaQuadrupleExclusions_def]
  decide

/-- No integer $k$ with $k \bmod 4 = 2$ belongs to
`PaperLib.Finset.dujellaQuadrupleExclusions`. -/
theorem not_mem_dujellaQuadrupleExclusions_of_emod_four_eq_two {k : ℤ} (hk : k % 4 = 2) :
    k ∉ dujellaQuadrupleExclusions := by
  rw [mem_dujellaQuadrupleExclusions_iff]
  omega

/-- Modulo-$4$ `Int.ModEq` form: if $k \equiv 2 \pmod{4}$, then
$k \notin \mathrm{dujellaQuadrupleExclusions}$. -/
theorem not_mem_dujellaQuadrupleExclusions_of_modEq_four {k : ℤ} (hk : k ≡ 2 [ZMOD 4]) :
    k ∉ dujellaQuadrupleExclusions :=
  not_mem_dujellaQuadrupleExclusions_of_emod_four_eq_two hk

/-! ### Dujella's $D(k)$-quadruple conjecture predicates -/

/-- Pointwise Dujella $D(k)$-quadruple conjecture at shift $k \in \mathbb{Z}$: if
$k \in \{-4, -3, -1, 3, 5, 8, 12, 20\}$, then no positive-integer $D(k)$-quadruple exists.
Stated as a canonical `Prop` predicate under standard Lean axioms (Dujella, 1993,
*Generalization of a problem of Diophantus*, Acta Arith. 65, 15–27; resolved unconditionally
for $k \in \{-1, -4\}$ by Bonciocat–Cipu–Mignotte, 2022). -/
@[expose]
def DujellaQuadrupleConjectureAt (k : ℤ) : Prop :=
  k ∈ dujellaQuadrupleExclusions → ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 4

/-- Defining formula for `PaperLib.Finset.DujellaQuadrupleConjectureAt`. -/
theorem dujellaQuadrupleConjectureAt_def (k : ℤ) :
    DujellaQuadrupleConjectureAt k =
      (k ∈ dujellaQuadrupleExclusions → ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 4) :=
  rfl

/-- Unfolding characterization of `PaperLib.Finset.DujellaQuadrupleConjectureAt`. -/
@[grind =]
theorem dujellaQuadrupleConjectureAt_iff {k : ℤ} :
    DujellaQuadrupleConjectureAt k ↔
      (k ∈ dujellaQuadrupleExclusions → ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 4) :=
  Iff.rfl

/-- Nonexistence of a $D(k)$-quadruple extracted from
`PaperLib.Finset.DujellaQuadrupleConjectureAt` at an excluded shift $k$. -/
theorem DujellaQuadrupleConjectureAt.not_exists_quadruple {k : ℤ}
    (h : DujellaQuadrupleConjectureAt k) (hk : k ∈ dujellaQuadrupleExclusions) :
    ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 4 :=
  h hk

/-- Under `PaperLib.Finset.DujellaQuadrupleConjectureAt k` at an excluded shift $k$, every
$D(k)$-set has cardinality at most $3$. -/
theorem DujellaQuadrupleConjectureAt.card_le_three {k : ℤ}
    (h : DujellaQuadrupleConjectureAt k) (hk : k ∈ dujellaQuadrupleExclusions)
    {S : Finset ℕ} (hS : IsDiophantineSet S k) : S.card ≤ 3 := by
  by_contra hgt
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.le_card_iff_exists_subset_card.mp (show 4 ≤ S.card by omega)
  have hT := hS.isDiophantineTuple_card hTS
  rw [hTcard] at hT
  exact h.not_exists_quadruple hk ⟨T, hT⟩

/-- Under `PaperLib.Finset.DujellaQuadrupleConjectureAt k` at an excluded shift $k$, no
$D(k)$-$m$-tuple exists for any $m \ge 4$. -/
theorem DujellaQuadrupleConjectureAt.not_exists_tuple_of_le {k : ℤ}
    (h : DujellaQuadrupleConjectureAt k) (hk : k ∈ dujellaQuadrupleExclusions)
    {m : ℕ} (hm : 4 ≤ m) :
    ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k m :=
  not_exists_isDiophantineTuple_of_le (h.not_exists_quadruple hk) hm

/-- **Dujella's $D(k)$-Quadruple Conjecture**: no positive-integer $D(k)$-quadruple exists for any
shift $k \in \{-4, -3, -1, 3, 5, 8, 12, 20\}$. Stated as a canonical `Prop` predicate under
standard Lean axioms (Dujella, 1993, *Generalization of a problem of Diophantus*, Acta Arith. 65,
15–27; resolved unconditionally for $k \in \{-1, -4\}$ by Bonciocat–Cipu–Mignotte, 2022, while
$k \in \{-3, 3, 5, 8, 12, 20\}$ remain open). -/
@[expose]
def DujellaQuadrupleConjecture : Prop :=
  ∀ k : ℤ, DujellaQuadrupleConjectureAt k

/-- Defining formula for `PaperLib.Finset.DujellaQuadrupleConjecture`. -/
theorem dujellaQuadrupleConjecture_def :
    DujellaQuadrupleConjecture = ∀ k : ℤ, DujellaQuadrupleConjectureAt k :=
  rfl

/-- Unfolding characterization of `PaperLib.Finset.DujellaQuadrupleConjecture`. -/
@[grind =]
theorem dujellaQuadrupleConjecture_iff :
    DujellaQuadrupleConjecture ↔ ∀ k : ℤ, DujellaQuadrupleConjectureAt k :=
  Iff.rfl

/-- Bounded-quantifier formulation of `PaperLib.Finset.DujellaQuadrupleConjecture` over
`PaperLib.Finset.dujellaQuadrupleExclusions`. -/
theorem dujellaQuadrupleConjecture_iff_forall_mem :
    DujellaQuadrupleConjecture ↔
      ∀ k ∈ dujellaQuadrupleExclusions, ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 4 :=
  Iff.rfl

/-- Pointwise specialization of `PaperLib.Finset.DujellaQuadrupleConjecture` at any shift
$k \in \mathbb{Z}$. -/
theorem DujellaQuadrupleConjecture.at (h : DujellaQuadrupleConjecture) (k : ℤ) :
    DujellaQuadrupleConjectureAt k :=
  h k

/-- Nonexistence of a $D(k)$-quadruple at an excluded shift $k$ deduced from
`PaperLib.Finset.DujellaQuadrupleConjecture`. -/
theorem DujellaQuadrupleConjecture.not_exists_quadruple (h : DujellaQuadrupleConjecture)
    {k : ℤ} (hk : k ∈ dujellaQuadrupleExclusions) :
    ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 4 :=
  (h.at k).not_exists_quadruple hk

/-- Under `PaperLib.Finset.DujellaQuadrupleConjecture`, every $D(k)$-set at an excluded shift $k$
has cardinality at most $3$. -/
theorem DujellaQuadrupleConjecture.card_le_three (h : DujellaQuadrupleConjecture)
    {k : ℤ} (hk : k ∈ dujellaQuadrupleExclusions) {S : Finset ℕ} (hS : IsDiophantineSet S k) :
    S.card ≤ 3 :=
  (h.at k).card_le_three hk hS

/-! ### Unconditional base cases, sharpness witnesses, and conditional elimination -/

/-- Unconditional verification of `PaperLib.Finset.DujellaQuadrupleConjectureAt k` whenever
$k \notin \mathrm{dujellaQuadrupleExclusions}$. -/
theorem dujellaQuadrupleConjectureAt_of_not_mem {k : ℤ}
    (hk : k ∉ dujellaQuadrupleExclusions) :
    DujellaQuadrupleConjectureAt k :=
  fun hmem ↦ False.elim (hk hmem)

/-- Unconditional verification of `PaperLib.Finset.DujellaQuadrupleConjectureAt k` whenever
$k \bmod 4 = 2$. -/
theorem dujellaQuadrupleConjectureAt_of_emod_four_eq_two {k : ℤ} (hk : k % 4 = 2) :
    DujellaQuadrupleConjectureAt k :=
  dujellaQuadrupleConjectureAt_of_not_mem
    (not_mem_dujellaQuadrupleExclusions_of_emod_four_eq_two hk)

/-- Modulo-$4$ `Int.ModEq` form of
`PaperLib.Finset.dujellaQuadrupleConjectureAt_of_emod_four_eq_two`. -/
theorem dujellaQuadrupleConjectureAt_of_modEq_four {k : ℤ} (hk : k ≡ 2 [ZMOD 4]) :
    DujellaQuadrupleConjectureAt k :=
  dujellaQuadrupleConjectureAt_of_emod_four_eq_two hk

/-- Every shift $k \in \{-4, -3, -1, 3, 5, 8, 12, 20\}$ in
`PaperLib.Finset.dujellaQuadrupleExclusions` admits an explicit positive-integer $D(k)$-triple:
$\{2, 4, 10\}$ ($k = -4$), $\{1, 4, 7\}$ ($k = -3$), $\{1, 2, 5\}$ ($k = -1$),
$\{1, 6, 13\}$ ($k = 3$), $\{1, 4, 11\}$ ($k = 5$), $\{1, 8, 17\}$ ($k = 8$),
$\{1, 4, 13\}$ ($k = 12$), and $\{1, 5, 16\}$ ($k = 20$). -/
theorem exists_isDiophantineTuple_three_of_mem_dujellaQuadrupleExclusions {k : ℤ}
    (hk : k ∈ dujellaQuadrupleExclusions) :
    ∃ S : Finset ℕ, IsDiophantineTuple S k 3 := by
  rw [mem_dujellaQuadrupleExclusions_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{2, 4, 10}, isDiophantineTuple_euler_triple (a := 2) (b := 4) (r := 2)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 4, 7}, isDiophantineTuple_euler_triple (a := 1) (b := 4) (r := 1)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 2, 5}, isDiophantineTuple_euler_triple (a := 1) (b := 2) (r := 1)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 6, 13}, isDiophantineTuple_euler_triple (a := 1) (b := 6) (r := 3)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 4, 11}, isDiophantineTuple_euler_triple (a := 1) (b := 4) (r := 3)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 8, 17}, isDiophantineTuple_euler_triple (a := 1) (b := 8) (r := 4)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 4, 13}, isDiophantineTuple_euler_triple (a := 1) (b := 4) (r := 4)
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨{1, 5, 16}, isDiophantineTuple_euler_triple (a := 1) (b := 5) (r := 5)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- Under `PaperLib.Finset.DujellaQuadrupleConjectureAt k` at an excluded shift $k$, the maximum
cardinality of a positive-integer $D(k)$-set is $3$. -/
theorem DujellaQuadrupleConjectureAt.isGreatest_card_isDiophantineSet {k : ℤ}
    (h : DujellaQuadrupleConjectureAt k) (hk : k ∈ dujellaQuadrupleExclusions) :
    IsGreatest (Finset.card '' {S : Finset ℕ | IsDiophantineSet S k}) 3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS⟩ := exists_isDiophantineTuple_three_of_mem_dujellaQuadrupleExclusions hk
    exact ⟨S, hS.isDiophantineSet, hS.card_eq⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact h.card_le_three hk hS

/-- Sharpness of restricting `PaperLib.Finset.DujellaQuadrupleConjecture` to
`PaperLib.Finset.dujellaQuadrupleExclusions`: outside the exclusion set, $D(k)$-quadruples exist,
as witnessed at $k = 1$ by Fermat's quadruple $\{1, 3, 8, 120\}$. -/
theorem exists_isDiophantineTuple_four_not_mem_dujellaQuadrupleExclusions :
    ∃ k : ℤ, k ∉ dujellaQuadrupleExclusions ∧ ∃ S : Finset ℕ, IsDiophantineTuple S k 4 :=
  ⟨1, by simp [mem_dujellaQuadrupleExclusions_iff], {1, 3, 8, 120}, isDiophantineTuple_fermat⟩

/-- Conditional non-extendability of $D(k)$-triples: under
`PaperLib.Finset.DujellaQuadrupleConjectureAt k` at an excluded shift $k$, no $D(k)$-triple $S$
can be extended by an element $c \notin S$ to a $D(k)$-quadruple `insert c S`. -/
theorem DujellaQuadrupleConjectureAt.not_exists_triple_insert_quadruple {k : ℤ}
    (h : DujellaQuadrupleConjectureAt k) (hk : k ∈ dujellaQuadrupleExclusions) :
    ¬ ∃ S : Finset ℕ, IsDiophantineTuple S k 3 ∧
      ∃ c : ℕ, c ∉ S ∧ IsDiophantineTuple (insert c S) k 4 := by
  rintro ⟨S, _, c, _, hQ⟩
  exact h.not_exists_quadruple hk ⟨insert c S, hQ⟩

end PaperLib.Finset
