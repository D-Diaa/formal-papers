/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Archimedean Divisibility Preorder and Generator Word Length

This module develops the archimedean divisibility preorder and archimedean equivalence components on
additive commutative monoids, together with extended and natural-valued word-length filtrations and
finite word-length balls relative to a generating subset of an additive monoid. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AddCommMonoid.ArchimedeanDvdLe`: archimedean divisibility preorder
  $a \le_{\mathrm{arch}} b$ on an additive commutative monoid $P$ ($a + c = n \cdot b$ for some
  $n > 0$ and $c \in P$).
* `PaperLib.AddCommMonoid.ArchimedeanEquiv`, `PaperLib.AddCommMonoid.archimedeanSetoid`: mutual
  archimedean divisibility equivalence $a \sim_{\mathrm{arch}} b$ and its setoid of archimedean
  components.
* `PaperLib.AddMonoid.enatWordLength`, `PaperLib.AddMonoid.wordLength`: extended word length
  $\ell_S^{\infty}(p) \in \mathbb{N}_{\infty}$ and natural-valued word length
  $\ell_S(p) \in \mathbb{N}$ of an element $p \in P$ relative to a subset $S \subseteq P$.

## Main results

* `PaperLib.AddCommMonoid.ArchimedeanDvdLe.refl`, `PaperLib.AddCommMonoid.ArchimedeanDvdLe.trans`,
  `PaperLib.AddCommMonoid.ArchimedeanDvdLe.zero_le`,
  `PaperLib.AddCommMonoid.ArchimedeanDvdLe.add`, `PaperLib.AddCommMonoid.ArchimedeanDvdLe.map`,
  `PaperLib.AddCommMonoid.archimedeanDvdLe_addEquiv_iff`: preorder, additive closure, and
  functoriality of archimedean divisibility.
* `PaperLib.AddCommMonoid.ArchimedeanEquiv.nsmul_pos`,
  `PaperLib.AddCommMonoid.ArchimedeanEquiv.add_left_self`,
  `PaperLib.AddCommMonoid.ArchimedeanEquiv.map`,
  `PaperLib.AddCommMonoid.archimedeanEquiv_addEquiv_iff`: invariance under positive multiples,
  additive closure of archimedean components, and functoriality.
* `PaperLib.AddMonoid.exists_list_sum_eq_and_length_eq_wordLength`,
  `PaperLib.AddMonoid.enatWordLength_eq_coe_wordLength`,
  `PaperLib.AddMonoid.enatWordLength_eq_top_iff`,
  `PaperLib.AddMonoid.wordLength_eq_zero_of_notMem_closure`,
  `PaperLib.AddMonoid.wordLength_eq_zero_iff`, `PaperLib.AddMonoid.wordLength_eq_one_of_mem`:
  minimal-length realization and boundary values of word length.
* `PaperLib.AddMonoid.enatWordLength_add_le`, `PaperLib.AddMonoid.wordLength_add_le`,
  `PaperLib.AddMonoid.wordLength_nsmul_le`, `PaperLib.AddMonoid.wordLength_sum_le`,
  `PaperLib.AddMonoid.finite_setOf_mem_closure_and_wordLength_le`,
  `PaperLib.AddMonoid.finite_setOf_wordLength_le`: subadditivity, scalar-multiple and finite-sum
  bounds, and finiteness of word-length balls for finite generating sets.

## References

* P. A. Grillet, *Commutative Semigroups*, Advances in Mathematics 2, Kluwer Academic Publishers,
  Dordrecht, 2001, doi:10.1007/978-1-4757-3389-1.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Vol. I, Mathematical
  Surveys 7, American Mathematical Society, Providence, RI, 1964.
* J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series 12, Clarendon Press, Oxford, 1995, doi:10.1093/oso/9780198511946.001.0001.

## Tags

archimedean divisibility, archimedean component, commutative monoid, word length, submonoid
-/

public section

namespace PaperLib

section ArchimedeanDivisibility

namespace AddCommMonoid

variable {P : Type*} [AddCommMonoid P]

/-- The archimedean divisibility preorder $a \le_{\mathrm{arch}} b$ on an additive commutative
monoid $P$, holding when $a + c = n \cdot b$ for some positive integer $n > 0$ and some
$c \in P$. -/
def ArchimedeanDvdLe (a b : P) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : P, a + c = n • b

/-- Definitional equation for `ArchimedeanDvdLe`. -/
lemma archimedeanDvdLe_def (a b : P) :
    ArchimedeanDvdLe a b = (∃ n : ℕ, 0 < n ∧ ∃ c : P, a + c = n • b) := by rfl

/-- Unfolding characterization of the archimedean divisibility preorder
$a \le_{\mathrm{arch}} b$. -/
@[grind =]
lemma archimedeanDvdLe_iff (a b : P) :
    ArchimedeanDvdLe a b ↔ ∃ n : ℕ, 0 < n ∧ ∃ c : P, a + c = n • b := Iff.rfl

/-- Reflexivity of the archimedean divisibility preorder $a \le_{\mathrm{arch}} a$. -/
@[refl]
theorem ArchimedeanDvdLe.refl (a : P) : ArchimedeanDvdLe a a :=
  ⟨1, Nat.zero_lt_one, 0, by rw [add_zero, one_nsmul]⟩

/-- Transitivity of the archimedean divisibility preorder: if $a \le_{\mathrm{arch}} b$ and
$b \le_{\mathrm{arch}} d$, then $a \le_{\mathrm{arch}} d$. -/
theorem ArchimedeanDvdLe.trans {a b d : P} (hab : ArchimedeanDvdLe a b)
    (hbd : ArchimedeanDvdLe b d) : ArchimedeanDvdLe a d := by
  rcases hab with ⟨m, hm, c₁, hc₁⟩
  rcases hbd with ⟨n, hn, c₂, hc₂⟩
  refine ⟨m * n, Nat.mul_pos hm hn, c₁ + m • c₂, ?_⟩
  calc a + (c₁ + m • c₂)
    _ = (a + c₁) + m • c₂ := (add_assoc a c₁ (m • c₂)).symm
    _ = m • (b + c₂) := by rw [hc₁, ← nsmul_add]
    _ = (m * n) • d := by rw [hc₂, mul_nsmul']

/-- Zero precedes every element in the archimedean divisibility preorder:
$0 \le_{\mathrm{arch}} b$. -/
theorem ArchimedeanDvdLe.zero_le (b : P) : ArchimedeanDvdLe 0 b :=
  ⟨1, Nat.zero_lt_one, b, by rw [zero_add, one_nsmul]⟩

/-- Additive closure of the lower cone of $b$: if $a_1 \le_{\mathrm{arch}} b$ and
$a_2 \le_{\mathrm{arch}} b$, then $a_1 + a_2 \le_{\mathrm{arch}} b$. -/
theorem ArchimedeanDvdLe.add {a₁ a₂ b : P} (h₁ : ArchimedeanDvdLe a₁ b)
    (h₂ : ArchimedeanDvdLe a₂ b) : ArchimedeanDvdLe (a₁ + a₂) b := by
  rcases h₁ with ⟨m, hm, c₁, hc₁⟩
  rcases h₂ with ⟨n, _, c₂, hc₂⟩
  refine ⟨m + n, Nat.add_pos_left hm n, c₁ + c₂, ?_⟩
  calc (a₁ + a₂) + (c₁ + c₂)
    _ = (a₁ + c₁) + (a₂ + c₂) := by rw [add_assoc, add_left_comm a₂ c₁ c₂, ← add_assoc]
    _ = (m + n) • b := by rw [hc₁, hc₂, ← add_nsmul]

/-- Any additive monoid homomorphism preserves the archimedean divisibility preorder. -/
lemma ArchimedeanDvdLe.map {Q : Type*} [AddCommMonoid Q] (f : P →+ Q) {a b : P}
    (hab : ArchimedeanDvdLe a b) : ArchimedeanDvdLe (f a) (f b) := by
  rcases hab with ⟨n, hn, c, hc⟩
  exact ⟨n, hn, f c, by rw [← map_add, hc, map_nsmul]⟩

/-- An additive equivalence preserves and reflects the archimedean divisibility preorder. -/
lemma archimedeanDvdLe_addEquiv_iff {Q : Type*} [AddCommMonoid Q] (e : P ≃+ Q) (a b : P) :
    ArchimedeanDvdLe (e a) (e b) ↔ ArchimedeanDvdLe a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.toAddMonoidHom, fun h ↦ h.map e.toAddMonoidHom⟩

/-- Archimedean equivalence $a \sim_{\mathrm{arch}} b$ on an additive commutative monoid $P$,
defined as mutual archimedean divisibility $a \le_{\mathrm{arch}} b \wedge b \le_{\mathrm{arch}} a$.
Its equivalence classes are the archimedean components of $P$. -/
def ArchimedeanEquiv (a b : P) : Prop :=
  ArchimedeanDvdLe a b ∧ ArchimedeanDvdLe b a

/-- Definitional equation for `ArchimedeanEquiv`. -/
lemma archimedeanEquiv_def (a b : P) :
    ArchimedeanEquiv a b = (ArchimedeanDvdLe a b ∧ ArchimedeanDvdLe b a) := by rfl

/-- Unfolding characterization of archimedean equivalence $a \sim_{\mathrm{arch}} b$. -/
@[grind =]
lemma archimedeanEquiv_iff (a b : P) :
    ArchimedeanEquiv a b ↔ ArchimedeanDvdLe a b ∧ ArchimedeanDvdLe b a := Iff.rfl

/-- Reflexivity of archimedean equivalence $a \sim_{\mathrm{arch}} a$. -/
@[refl]
lemma ArchimedeanEquiv.refl (a : P) : ArchimedeanEquiv a a :=
  ⟨ArchimedeanDvdLe.refl a, ArchimedeanDvdLe.refl a⟩

/-- Symmetry of archimedean equivalence: $a \sim_{\mathrm{arch}} b$ implies
$b \sim_{\mathrm{arch}} a$. -/
@[symm]
lemma ArchimedeanEquiv.symm {a b : P} (h : ArchimedeanEquiv a b) : ArchimedeanEquiv b a :=
  ⟨h.2, h.1⟩

/-- Transitivity of archimedean equivalence: if $a \sim_{\mathrm{arch}} b$ and
$b \sim_{\mathrm{arch}} c$, then $a \sim_{\mathrm{arch}} c$. -/
lemma ArchimedeanEquiv.trans {a b c : P} (hab : ArchimedeanEquiv a b)
    (hbc : ArchimedeanEquiv b c) : ArchimedeanEquiv a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Any additive monoid homomorphism preserves archimedean equivalence. -/
lemma ArchimedeanEquiv.map {Q : Type*} [AddCommMonoid Q] (f : P →+ Q) {a b : P}
    (hab : ArchimedeanEquiv a b) : ArchimedeanEquiv (f a) (f b) :=
  ⟨hab.1.map f, hab.2.map f⟩

/-- An additive equivalence preserves and reflects archimedean equivalence. -/
lemma archimedeanEquiv_addEquiv_iff {Q : Type*} [AddCommMonoid Q] (e : P ≃+ Q) (a b : P) :
    ArchimedeanEquiv (e a) (e b) ↔ ArchimedeanEquiv a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.toAddMonoidHom, fun h ↦ h.map e.toAddMonoidHom⟩

variable (P) in
/-- The setoid of archimedean equivalence on an additive commutative monoid $P$, whose equivalence
classes decompose $P$ into archimedean components. -/
def archimedeanSetoid : Setoid P where
  r := ArchimedeanEquiv
  iseqv := ⟨ArchimedeanEquiv.refl, ArchimedeanEquiv.symm, ArchimedeanEquiv.trans⟩

variable (P) in
/-- Definitional equation for `archimedeanSetoid`. -/
lemma archimedeanSetoid_def :
    archimedeanSetoid P =
      ⟨ArchimedeanEquiv, ⟨ArchimedeanEquiv.refl, ArchimedeanEquiv.symm, ArchimedeanEquiv.trans⟩⟩ :=
  by rfl

/-- The relation of `archimedeanSetoid P` is `ArchimedeanEquiv`. -/
@[simp, grind =]
lemma archimedeanSetoid_rel (a b : P) :
    (archimedeanSetoid P).r a b ↔ ArchimedeanEquiv a b := Iff.rfl

/-- Every positive multiple $n \cdot b$ ($n > 0$) lies in the same archimedean component as $b$. -/
theorem ArchimedeanEquiv.nsmul_pos (b : P) {n : ℕ} (hn : 0 < n) :
    ArchimedeanEquiv b (n • b) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  refine ⟨⟨1, Nat.zero_lt_one, m • b, ?_⟩, ⟨m + 1, hn, 0, by rw [add_zero]⟩⟩
  rw [one_nsmul, succ_nsmul', add_comm]

/-- Archimedean components are closed under addition: if $a \sim_{\mathrm{arch}} b$, then
$a + b \sim_{\mathrm{arch}} a$. -/
theorem ArchimedeanEquiv.add_left_self {a b : P} (hab : ArchimedeanEquiv a b) :
    ArchimedeanEquiv (a + b) a :=
  ⟨(ArchimedeanDvdLe.refl a).add hab.2, ⟨1, Nat.zero_lt_one, b, by rw [one_nsmul]⟩⟩

end AddCommMonoid

end ArchimedeanDivisibility

section ArchimedeanExamples

namespace AddCommMonoid

/-- In the additive monoid $\mathbb{N}$, $1 \le_{\mathrm{arch}} 2$ since $1 + 1 = 1 \cdot 2$. -/
theorem archimedeanDvdLe_one_two_nat : ArchimedeanDvdLe (1 : ℕ) 2 :=
  ⟨1, Nat.zero_lt_one, 1, rfl⟩

/-- In the additive monoid $\mathbb{N}$, $1 \not\le_{\mathrm{arch}} 0$ since no positive multiple of
$0$ is at least $1$. -/
theorem not_archimedeanDvdLe_one_zero_nat : ¬ ArchimedeanDvdLe (1 : ℕ) 0 := by
  rintro ⟨n, _, c, hc⟩
  simp only [nsmul_zero] at hc
  omega

/-- In the additive monoid $\mathbb{N}$, $1$ and $2$ lie in the same archimedean component:
$1 \sim_{\mathrm{arch}} 2$. -/
theorem archimedeanEquiv_one_two_nat : ArchimedeanEquiv (1 : ℕ) 2 :=
  ⟨archimedeanDvdLe_one_two_nat, ⟨2, Nat.zero_lt_two, 0, rfl⟩⟩

/-- In the additive monoid $\mathbb{N}$, $0$ and $1$ lie in distinct archimedean components:
$0 \not\sim_{\mathrm{arch}} 1$. -/
theorem not_archimedeanEquiv_zero_one_nat : ¬ ArchimedeanEquiv (0 : ℕ) 1 :=
  fun h ↦ not_archimedeanDvdLe_one_zero_nat h.2

end AddCommMonoid

end ArchimedeanExamples

section WordLength

namespace AddMonoid

variable {P : Type*} [AddMonoid P]

/-- The extended word length $\ell_S^{\infty}(p) \in \mathbb{N}_{\infty}$ of $p \in P$ in an
additive monoid $P$ with respect to a subset $S \subseteq P$, defined as the infimum in
$\mathbb{N}_{\infty}$ of the lengths of lists in $S$ whose sum is $p$ (taking the value $\top$ when
$p \notin \langle S \rangle$). -/
noncomputable def enatWordLength (S : Set P) (p : P) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {n : ℕ | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = n})

/-- Definitional equation for `enatWordLength`. -/
lemma enatWordLength_def (S : Set P) (p : P) :
    enatWordLength S p =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {n : ℕ | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = n}) := by rfl

/-- The natural-valued word length $\ell_S(p) \in \mathbb{N}$ of $p \in P$ in an additive monoid
$P$ with respect to a subset $S \subseteq P$, defined as the infimum in $\mathbb{N}$ of the lengths
of lists in $S$ whose sum is $p$ (taking the value $0$ when $p \notin \langle S \rangle$). -/
noncomputable def wordLength (S : Set P) (p : P) : ℕ :=
  sInf {n : ℕ | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = n}

/-- Definitional equation for `wordLength`. -/
lemma wordLength_def (S : Set P) (p : P) :
    wordLength S p =
      sInf {n : ℕ | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = n} := by rfl

private lemma mem_closure_iff_exists_list_sum_eq (S : Set P) (p : P) :
    p ∈ AddSubmonoid.closure S ↔ ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · induction hp using AddSubmonoid.closure_induction with
    | mem s hs => exact ⟨[s], by simp [hs]⟩
    | zero => exact ⟨[], by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨Lx, hLx, rfl⟩
      rcases ihy with ⟨Ly, hLy, rfl⟩
      refine ⟨Lx ++ Ly, fun s hs ↦ ?_, List.sum_append⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact hLx s hs
      · exact hLy s hs
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.sum_cons]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (hL s List.mem_cons_self))
        (ih fun t ht ↦ hL t (List.mem_cons_of_mem s ht))

/-- Any list of elements in $S$ summing to $p$ has length at least $\ell_S(p)$. -/
lemma wordLength_le_of_list_sum_eq {S : Set P} {p : P} {L : List P}
    (hL : ∀ s ∈ L, s ∈ S) (hsum : L.sum = p) : wordLength S p ≤ L.length :=
  Nat.sInf_le ⟨L, hL, hsum, rfl⟩

/-- Every $p$ in the submonoid generated by $S \subseteq P$ is realized as the sum of a list of
elements in $S$ of length $\ell_S(p)$. -/
theorem exists_list_sum_eq_and_length_eq_wordLength {S : Set P} {p : P}
    (hp : p ∈ AddSubmonoid.closure S) :
    ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = wordLength S p := by
  obtain ⟨L₀, hL₀, hsum₀⟩ := (mem_closure_iff_exists_list_sum_eq S p).mp hp
  exact Nat.sInf_mem (s := {n : ℕ | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = n})
    ⟨L₀.length, L₀, hL₀, hsum₀, rfl⟩

/-- For every $p$ in the submonoid generated by $S \subseteq P$, the extended word length
$\ell_S^{\infty}(p)$ equals $(\ell_S(p) : \mathbb{N}_{\infty})$. -/
theorem enatWordLength_eq_coe_wordLength {S : Set P} {p : P} (hp : p ∈ AddSubmonoid.closure S) :
    enatWordLength S p = (wordLength S p : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨L, hL, hsum, hlen⟩ := exists_list_sum_eq_and_length_eq_wordLength hp
    exact sInf_le ⟨wordLength S p, ⟨L, hL, hsum, hlen⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨n, ⟨L, hL, hsum, rfl⟩, rfl⟩
    exact ENat.natCast_le_natCast.mpr (wordLength_le_of_list_sum_eq hL hsum)

/-- The extended word length $\ell_S^{\infty}(p)$ equals $\top$ if and only if
$p \notin \langle S \rangle$. -/
theorem enatWordLength_eq_top_iff (S : Set P) (p : P) :
    enatWordLength S p = ⊤ ↔ p ∉ AddSubmonoid.closure S := by
  refine ⟨fun htop hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [enatWordLength_eq_coe_wordLength hp] at htop
    exact ENat.natCast_ne_top _ htop
  · rw [enatWordLength_def, sInf_eq_top]
    rintro _ ⟨n, ⟨L, hL, rfl, rfl⟩, rfl⟩
    exact (hp ((mem_closure_iff_exists_list_sum_eq S L.sum).mpr ⟨L, hL, rfl⟩)).elim

/-- Outside the submonoid generated by $S \subseteq P$, the natural-valued word length $\ell_S(p)$
takes the infimum value $0$ of the empty set in $\mathbb{N}$. -/
theorem wordLength_eq_zero_of_notMem_closure {S : Set P} {p : P}
    (hp : p ∉ AddSubmonoid.closure S) : wordLength S p = 0 := by
  rw [wordLength_def]
  have hempty : {n : ℕ | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨L, hL, hsum, _⟩ ↦
      hp ((mem_closure_iff_exists_list_sum_eq S p).mpr ⟨L, hL, hsum⟩)
  rw [hempty, Nat.sInf_empty]

/-- Converting the extended word length $\ell_S^{\infty}(p) \in \mathbb{N}_{\infty}$ to
$\mathbb{N}$ yields the natural-valued word length $\ell_S(p)$. -/
@[simp, grind =]
lemma toNat_enatWordLength (S : Set P) (p : P) :
    (enatWordLength S p).toNat = wordLength S p := by
  by_cases hp : p ∈ AddSubmonoid.closure S
  · rw [enatWordLength_eq_coe_wordLength hp, ENat.toNat_natCast]
  · rw [(enatWordLength_eq_top_iff S p).mpr hp, ENat.toNat_top,
      wordLength_eq_zero_of_notMem_closure hp]

/-- The extended word length of $0$ with respect to any subset $S \subseteq P$ is $0$. -/
@[simp, grind =]
lemma enatWordLength_zero (S : Set P) : enatWordLength S (0 : P) = 0 := by
  rw [enatWordLength_eq_coe_wordLength (AddSubmonoid.zero_mem _)]
  exact Nat.cast_eq_zero.mpr
    (Nat.eq_zero_of_le_zero (wordLength_le_of_list_sum_eq (L := []) (by simp) List.sum_nil))

/-- The word length of $0$ with respect to any subset $S \subseteq P$ is $0$. -/
@[simp, grind =]
theorem wordLength_zero (S : Set P) : wordLength S (0 : P) = 0 :=
  Nat.eq_zero_of_le_zero (wordLength_le_of_list_sum_eq (L := []) (by simp) List.sum_nil)

/-- For $p$ in the submonoid generated by $S \subseteq P$, $\ell_S(p) = 0$ if and only if
$p = 0$. -/
theorem wordLength_eq_zero_iff {S : Set P} {p : P} (hp : p ∈ AddSubmonoid.closure S) :
    wordLength S p = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hp0 ↦ hp0 ▸ wordLength_zero S⟩
  obtain ⟨L, _, rfl, hlen⟩ := exists_list_sum_eq_and_length_eq_wordLength hp
  rw [List.length_eq_zero_iff.mp (hlen.trans h0), List.sum_nil]

/-- Every generator $s \in S$ has word length $\ell_S(s) \le 1$. -/
theorem wordLength_le_one_of_mem {S : Set P} {s : P} (hs : s ∈ S) : wordLength S s ≤ 1 :=
  wordLength_le_of_list_sum_eq (L := [s]) (by simp [hs]) (by simp)

/-- Every nonzero generator $s \in S$ ($s \ne 0$) has word length $\ell_S(s) = 1$. -/
theorem wordLength_eq_one_of_mem {S : Set P} {s : P} (hs : s ∈ S) (hs0 : s ≠ 0) :
    wordLength S s = 1 := by
  have hle := wordLength_le_one_of_mem hs
  have hne : wordLength S s ≠ 0 := by
    rwa [ne_eq, wordLength_eq_zero_iff (AddSubmonoid.subset_closure hs)]
  omega

/-- Subadditivity of word length on the submonoid generated by $S \subseteq P$:
$\ell_S(p + q) \le \ell_S(p) + \ell_S(q)$. -/
theorem wordLength_add_le {S : Set P} {p q : P}
    (hp : p ∈ AddSubmonoid.closure S) (hq : q ∈ AddSubmonoid.closure S) :
    wordLength S (p + q) ≤ wordLength S p + wordLength S q := by
  obtain ⟨Lp, hLp, rfl, hlenp⟩ := exists_list_sum_eq_and_length_eq_wordLength hp
  obtain ⟨Lq, hLq, rfl, hlenq⟩ := exists_list_sum_eq_and_length_eq_wordLength hq
  rw [← hlenp, ← hlenq, ← List.length_append]
  refine wordLength_le_of_list_sum_eq (L := Lp ++ Lq) (fun s hs ↦ ?_) List.sum_append
  rcases List.mem_append.mp hs with hs | hs
  · exact hLp s hs
  · exact hLq s hs

/-- Unconditional subadditivity of extended word length in $\mathbb{N}_{\infty}$ with respect to any
subset $S \subseteq P$ of an additive monoid $P$:
$\ell_S^{\infty}(p + q) \le \ell_S^{\infty}(p) + \ell_S^{\infty}(q)$. -/
theorem enatWordLength_add_le (S : Set P) (p q : P) :
    enatWordLength S (p + q) ≤ enatWordLength S p + enatWordLength S q := by
  by_cases hp : p ∈ AddSubmonoid.closure S
  · by_cases hq : q ∈ AddSubmonoid.closure S
    · rw [enatWordLength_eq_coe_wordLength (AddSubmonoid.add_mem _ hp hq),
        enatWordLength_eq_coe_wordLength hp, enatWordLength_eq_coe_wordLength hq, ← Nat.cast_add]
      exact ENat.natCast_le_natCast.mpr (wordLength_add_le hp hq)
    · rw [(enatWordLength_eq_top_iff S q).mpr hq, add_top]
      exact le_top
  · rw [(enatWordLength_eq_top_iff S p).mpr hp, top_add]
    exact le_top

/-- When $S \subseteq P$ generates the whole additive monoid $P$, word length is subadditive on
all of $P$: $\ell_S(p + q) \le \ell_S(p) + \ell_S(q)$. -/
lemma wordLength_add_le_of_closure_eq_top {S : Set P}
    (hS : AddSubmonoid.closure S = ⊤) (p q : P) :
    wordLength S (p + q) ≤ wordLength S p + wordLength S q :=
  wordLength_add_le (by rw [hS]; trivial) (by rw [hS]; trivial)

/-- Submultiplicativity of word length under natural scalar multiples on the submonoid generated by
$S \subseteq P$: $\ell_S(k \cdot p) \le k \cdot \ell_S(p)$. -/
theorem wordLength_nsmul_le {S : Set P} {p : P} (hp : p ∈ AddSubmonoid.closure S) (k : ℕ) :
    wordLength S (k • p) ≤ k * wordLength S p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact le_trans (wordLength_add_le (AddSubmonoid.nsmul_mem _ hp k) hp)
      (Nat.add_le_add_right ih (wordLength S p))

private lemma finite_setOf_exists_list_sum_eq_length {S : Set P} (hS : S.Finite) (k : ℕ) :
    {p : P | ∃ L : List P, (∀ s ∈ L, s ∈ S) ∧ L.sum = p ∧ L.length = k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton (0 : P)).subset ?_
    rintro p ⟨L, _, rfl, hlen⟩
    rw [List.length_eq_zero_iff.mp hlen, List.sum_nil, Set.mem_singleton_iff]
  | succ k ih =>
    refine (hS.biUnion fun s _ ↦ ih.image (s + ·)).subset ?_
    rintro p ⟨L, hL, rfl, hlen⟩
    rcases L with _ | ⟨s, L'⟩
    · simp at hlen
    · rw [List.sum_cons, Set.mem_iUnion₂]
      exact ⟨s, hL s List.mem_cons_self, L'.sum,
        ⟨L', fun t ht ↦ hL t (List.mem_cons_of_mem s ht), rfl, by simpa using hlen⟩, rfl⟩

/-- For any finite subset $S \subseteq P$ and bound $m \in \mathbb{N}$, the set of elements in
$\langle S \rangle$ with word length at most $m$ is finite. -/
lemma finite_setOf_mem_closure_and_wordLength_le {S : Set P} (hS : S.Finite) (m : ℕ) :
    {p : P | p ∈ AddSubmonoid.closure S ∧ wordLength S p ≤ m}.Finite := by
  refine ((Finset.range (m + 1)).finite_toSet.biUnion fun k _ ↦
    finite_setOf_exists_list_sum_eq_length hS k).subset fun p ⟨hp, hle⟩ ↦ ?_
  rw [Set.mem_iUnion₂]
  exact ⟨wordLength S p, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)),
    exists_list_sum_eq_and_length_eq_wordLength hp⟩

/-- If $S \subseteq P$ is a finite generating set of an additive monoid $P$, then for every
$m \in \mathbb{N}$ the word-length ball $\{p \in P \mid \ell_S(p) \le m\}$ is finite. -/
theorem finite_setOf_wordLength_le {S : Set P} (hS : S.Finite)
    (hS_top : AddSubmonoid.closure S = ⊤) (m : ℕ) : {p : P | wordLength S p ≤ m}.Finite :=
  (finite_setOf_mem_closure_and_wordLength_le hS m).subset fun _ hp ↦ ⟨by rw [hS_top]; trivial, hp⟩

end AddMonoid

end WordLength

section CommWordLength

namespace AddMonoid

variable {P : Type*} [AddCommMonoid P]

/-- Finite-sum subadditivity of word length on the submonoid generated by $S \subseteq P$:
$\ell_S\bigl(\sum_{i \in I} f(i)\bigr) \le \sum_{i \in I} \ell_S(f(i))$. -/
theorem wordLength_sum_le {ι : Type*} {S : Set P} (I : Finset ι) (f : ι → P)
    (hf : ∀ i ∈ I, f i ∈ AddSubmonoid.closure S) :
    wordLength S (∑ i ∈ I, f i) ≤ ∑ i ∈ I, wordLength S (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem : f a ∈ AddSubmonoid.closure S := hf a (Finset.mem_insert_self a I)
    have hI_mem : ∀ i ∈ I, f i ∈ AddSubmonoid.closure S :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact le_trans (wordLength_add_le ha_mem (AddSubmonoid.sum_mem _ hI_mem))
      (Nat.add_le_add_left (ih hI_mem) _)

end AddMonoid

end CommWordLength

section WordLengthExamples

namespace AddMonoid

private lemma notMem_closure_singleton_two_one :
    (1 : ℕ) ∉ AddSubmonoid.closure ({2} : Set ℕ) := by
  intro h1
  have heven : ∀ n ∈ AddSubmonoid.closure ({2} : Set ℕ), 2 ∣ n := fun n hn ↦ by
    induction hn using AddSubmonoid.closure_induction with
    | mem s hs => rw [Set.mem_singleton_iff.mp hs]
    | zero => exact ⟨0, rfl⟩
    | add _ _ _ _ ihx ihy => exact Nat.dvd_add ihx ihy
  have h21 : 2 ∣ 1 := heven 1 h1
  omega

private lemma sum_eq_two_mul_length_of_forall_eq_two {L : List ℕ} (hL : ∀ s ∈ L, s = 2) :
    L.sum = 2 * L.length := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [List.sum_cons, List.length_cons, hL s List.mem_cons_self,
      ih fun t ht ↦ hL t (List.mem_cons_of_mem s ht)]
    omega

/-- In the additive monoid $\mathbb{N}$ with generator set $\{2\}$, the element $6 = 2 + 2 + 2$ has
natural-valued word length $3$. -/
theorem wordLength_singleton_two_six_nat : wordLength ({2} : Set ℕ) 6 = 3 := by
  have hp6 : (6 : ℕ) ∈ AddSubmonoid.closure ({2} : Set ℕ) :=
    (mem_closure_iff_exists_list_sum_eq ({2} : Set ℕ) 6).mpr ⟨[2, 2, 2], by simp, rfl⟩
  obtain ⟨L, hL, hsum, hlen⟩ := exists_list_sum_eq_and_length_eq_wordLength hp6
  have hsum2 :=
    sum_eq_two_mul_length_of_forall_eq_two (L := L) fun s hs ↦ Set.mem_singleton_iff.mp (hL s hs)
  omega

/-- In the additive monoid $\mathbb{N}$ with generator set $\{2\}$, the element $6 = 2 + 2 + 2$ has
extended word length $3$ in $\mathbb{N}_{\infty}$. -/
theorem enatWordLength_singleton_two_six_nat : enatWordLength ({2} : Set ℕ) 6 = 3 := by
  have hp6 : (6 : ℕ) ∈ AddSubmonoid.closure ({2} : Set ℕ) :=
    (mem_closure_iff_exists_list_sum_eq ({2} : Set ℕ) 6).mpr ⟨[2, 2, 2], by simp, rfl⟩
  rw [enatWordLength_eq_coe_wordLength hp6, wordLength_singleton_two_six_nat]
  rfl

/-- In the additive monoid $\mathbb{N}$ with generator set $\{2\}$, the odd integer $1$ lies
outside $\langle \{2\} \rangle$ and therefore has extended word length $\top$. -/
theorem enatWordLength_singleton_two_one_nat : enatWordLength ({2} : Set ℕ) 1 = ⊤ :=
  (enatWordLength_eq_top_iff ({2} : Set ℕ) 1).mpr notMem_closure_singleton_two_one

/-- In the additive monoid $\mathbb{N}$ with generator set $\{2\}$, the odd integer $1$ lies
outside $\langle \{2\} \rangle$ and therefore takes the default natural-valued word length $0$. -/
theorem wordLength_singleton_two_one_nat : wordLength ({2} : Set ℕ) 1 = 0 :=
  wordLength_eq_zero_of_notMem_closure notMem_closure_singleton_two_one

end AddMonoid

end WordLengthExamples

end PaperLib

end
