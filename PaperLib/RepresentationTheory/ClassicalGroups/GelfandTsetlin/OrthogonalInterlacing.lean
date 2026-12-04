module

public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic

import Mathlib.Algebra.Order.Group.Abs

/-!
# Orthogonal Gelfand–Tsetlin Interlacing for Odd and Even Orthogonal Chains

This module develops dominant highest-weight predicates and single-step Gelfand–Tsetlin interlacing
relations for the alternating chain of odd and even orthogonal Lie algebras
$\mathfrak{so}_{2r+3} \downarrow \mathfrak{so}_{2r+2} \downarrow \mathfrak{so}_{2r+1}$
($B_{r+1} \downarrow D_{r+1} \downarrow B_r$) in standard orthogonal coordinates on
$\mathrm{Fin}\,(r + 1) \to \mathbb{Z}$:

- Type $B_{r+1}$ dominance (`LieAlgebra.IsTypeBDominant`) and Type $D_{r+1}$ dominance
  (`LieAlgebra.IsTypeDDominant`), including antitonicity, coordinate nonnegativity in Type $B$,
  and the signed last-coordinate characterization $|g_{m+1}| \le g_m$ in Type $D_{m+2}$.
- Odd-to-even ($B_{r+1} \downarrow D_{r+1}$) interlacing (`LieAlgebra.InterlacesTypeBD`), its
  bridge to `TauCeti.Interlaces` on `Fin.init`, its finite support `Finset`
  (`LieAlgebra.typeBDInterlacingFinset`), and multiplicity-free branching indicator
  (`LieAlgebra.typeBDBranchingMultiplicity`).
- Even-to-odd ($D_{r+1} \downarrow B_r$) interlacing (`LieAlgebra.InterlacesTypeDB`), its bridge
  to `TauCeti.Interlaces`, signed last-coordinate characterization, finite support `Finset`
  (`LieAlgebra.typeDBInterlacingFinset`), and multiplicity-free branching indicator
  (`LieAlgebra.typeDBBranchingMultiplicity`).
- Dominance propagation, nonemptiness criteria, and invariance under the outer orthogonal
  chirality involution (`LieAlgebra.chiralityFlip`) negating the final coordinate.
- Exact integer product formulas for interlacing-set cardinalities and multiplicity sums on
  dominant weights, together with nontrivial separation witnesses on $\mathrm{Fin}\,3 \to
  \mathbb{Z}$ and $\mathrm{Fin}\,2 \to \mathbb{Z}$.

## Main declarations

- `LieAlgebra.IsTypeBDominant`, `LieAlgebra.IsTypeDDominant`: Type $B_{r+1}$ and Type $D_{r+1}$
  dominant orthogonal weight predicates.
- `LieAlgebra.InterlacesTypeBD`, `LieAlgebra.typeBDInterlacingFinset`,
  `LieAlgebra.typeBDBranchingMultiplicity`: odd-to-even ($B_{r+1} \downarrow D_{r+1}$) orthogonal
  interlacing relation, support `Finset`, and branching multiplicity.
- `LieAlgebra.InterlacesTypeDB`, `LieAlgebra.typeDBInterlacingFinset`,
  `LieAlgebra.typeDBBranchingMultiplicity`: even-to-odd ($D_{r+1} \downarrow B_r$) orthogonal
  interlacing relation, support `Finset`, and branching multiplicity.
- `LieAlgebra.chiralityFlip`, `LieAlgebra.isTypeDDominant_chiralityFlip_iff`,
  `LieAlgebra.interlacesTypeBD_chiralityFlip_iff`, `LieAlgebra.interlacesTypeDB_chiralityFlip_iff`:
  chirality involution on $\mathrm{Fin}\,(r + 1) \to \mathbb{Z}$ and its orthogonal symmetries.
- `LieAlgebra.natCast_card_typeBDInterlacingFinset`,
  `LieAlgebra.natCast_card_typeDBInterlacingFinset_succ`: product formulas for odd-to-even and
  even-to-odd interlacing cardinalities on dominant orthogonal weights.
-/

@[expose] public section

namespace LieAlgebra

section DominanceAndInterlacing

/-- Type $B_{r+1}$ orthogonal dominance on integer coordinates $f : \mathrm{Fin}\,(r + 1) \to
\mathbb{Z}$, requiring $f_0 \ge f_1 \ge \dots \ge f_r \ge 0$. -/
def IsTypeBDominant {r : ℕ} (f : Fin (r + 1) → ℤ) : Prop :=
  (∀ i : Fin r, f i.succ ≤ f i.castSucc) ∧ 0 ≤ f (Fin.last r)

/-- Definitional equality for `LieAlgebra.IsTypeBDominant`. -/
lemma isTypeBDominant_def {r : ℕ} (f : Fin (r + 1) → ℤ) :
    IsTypeBDominant f = ((∀ i : Fin r, f i.succ ≤ f i.castSucc) ∧ 0 ≤ f (Fin.last r)) :=
  rfl

/-- Unfolding equivalence for `LieAlgebra.IsTypeBDominant`. -/
@[simp, grind =]
lemma isTypeBDominant_iff {r : ℕ} {f : Fin (r + 1) → ℤ} :
    IsTypeBDominant f ↔ (∀ i : Fin r, f i.succ ≤ f i.castSucc) ∧ 0 ≤ f (Fin.last r) :=
  Iff.rfl

/-- Every Type $B_{r+1}$ dominant weight is weakly decreasing (`Antitone`). -/
theorem IsTypeBDominant.antitone {r : ℕ} {f : Fin (r + 1) → ℤ} (hf : IsTypeBDominant f) :
    Antitone f :=
  Fin.antitone_iff_succ_le.mpr hf.1

/-- The final coordinate $f_r$ of a Type $B_{r+1}$ dominant weight is nonnegative. -/
lemma IsTypeBDominant.last_nonneg {r : ℕ} {f : Fin (r + 1) → ℤ} (hf : IsTypeBDominant f) :
    0 ≤ f (Fin.last r) :=
  hf.2

/-- Every coordinate $f_i$ of a Type $B_{r+1}$ dominant weight is nonnegative. -/
theorem IsTypeBDominant.nonneg {r : ℕ} {f : Fin (r + 1) → ℤ} (hf : IsTypeBDominant f)
    (i : Fin (r + 1)) : 0 ≤ f i :=
  hf.last_nonneg.trans (hf.antitone (Fin.le_last i))

/-- Characterization of `LieAlgebra.IsTypeBDominant` as antitonicity together with nonnegativity
of the final coordinate. -/
theorem isTypeBDominant_iff_antitone_and_last_nonneg {r : ℕ} {f : Fin (r + 1) → ℤ} :
    IsTypeBDominant f ↔ Antitone f ∧ 0 ≤ f (Fin.last r) := by
  rw [isTypeBDominant_iff, Fin.antitone_iff_succ_le]

/-- Decidability of `LieAlgebra.IsTypeBDominant`. -/
instance instDecidablePredIsTypeBDominant {r : ℕ} : DecidablePred (@IsTypeBDominant r) :=
  fun _ ↦ decidable_of_iff _ isTypeBDominant_iff.symm

/-- Type $D_{r+1}$ orthogonal dominance on integer coordinates $g : \mathrm{Fin}\,(r + 1) \to
\mathbb{Z}$, requiring $g_0 \ge g_1 \ge \dots \ge g_r$ and $-g_i \le g_r$ for every
$i \in \mathrm{Fin}\,r$. -/
def IsTypeDDominant {r : ℕ} (g : Fin (r + 1) → ℤ) : Prop :=
  (∀ i : Fin r, g i.succ ≤ g i.castSucc) ∧ ∀ i : Fin r, -g i.castSucc ≤ g (Fin.last r)

/-- Definitional equality for `LieAlgebra.IsTypeDDominant`. -/
lemma isTypeDDominant_def {r : ℕ} (g : Fin (r + 1) → ℤ) :
    IsTypeDDominant g =
      ((∀ i : Fin r, g i.succ ≤ g i.castSucc) ∧ ∀ i : Fin r, -g i.castSucc ≤ g (Fin.last r)) :=
  rfl

/-- Unfolding equivalence for `LieAlgebra.IsTypeDDominant`. -/
@[simp, grind =]
lemma isTypeDDominant_iff {r : ℕ} {g : Fin (r + 1) → ℤ} :
    IsTypeDDominant g ↔
      (∀ i : Fin r, g i.succ ≤ g i.castSucc) ∧ ∀ i : Fin r, -g i.castSucc ≤ g (Fin.last r) :=
  Iff.rfl

/-- Every Type $D_{r+1}$ dominant weight is weakly decreasing (`Antitone`). -/
theorem IsTypeDDominant.antitone {r : ℕ} {g : Fin (r + 1) → ℤ} (hg : IsTypeDDominant g) :
    Antitone g :=
  Fin.antitone_iff_succ_le.mpr hg.1

/-- For $r = 0$, every $1$-tuple $g : \mathrm{Fin}\,1 \to \mathbb{Z}$ satisfies Type $D_1$
dominance unconditionally. -/
theorem isTypeDDominant_zero (g : Fin 1 → ℤ) : IsTypeDDominant g :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- For $r = m + 1 \ge 1$, Type $D_{m+2}$ dominance on $g : \mathrm{Fin}\,(m + 2) \to \mathbb{Z}$
is equivalent to weak decrease $g_0 \ge \dots \ge g_{m+1}$ together with $|g_{m+1}| \le g_m$. -/
theorem isTypeDDominant_succ_iff {m : ℕ} {g : Fin (m + 2) → ℤ} :
    IsTypeDDominant g ↔
      (∀ i : Fin (m + 1), g i.succ ≤ g i.castSucc) ∧
        |g (Fin.last (m + 1))| ≤ g (Fin.castSucc (Fin.last m)) := by
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
  rw [isTypeDDominant_iff, abs_le]
  refine ⟨fun ⟨hanti, hneg⟩ ↦ ⟨hanti, hneg (Fin.last m), hlast ▸ hanti (Fin.last m)⟩, ?_⟩
  rintro ⟨hanti, hneg_last, _⟩
  refine ⟨hanti, fun i ↦ ?_⟩
  have hanti_fn : Antitone g := Fin.antitone_iff_succ_le.mpr hanti
  have hle : g (Fin.castSucc (Fin.last m)) ≤ g i.castSucc :=
    hanti_fn (Fin.strictMono_castSucc.monotone (Fin.le_last i))
  omega

/-- Every Type $B_{r+1}$ dominant weight is also Type $D_{r+1}$ dominant. -/
theorem IsTypeBDominant.isTypeDDominant {r : ℕ} {f : Fin (r + 1) → ℤ} (hf : IsTypeBDominant f) :
    IsTypeDDominant f :=
  ⟨hf.1, fun i ↦ by
    have h1 := hf.nonneg i.castSucc
    have h2 := hf.last_nonneg
    omega⟩

/-- Decidability of `LieAlgebra.IsTypeDDominant`. -/
instance instDecidablePredIsTypeDDominant {r : ℕ} : DecidablePred (@IsTypeDDominant r) :=
  fun _ ↦ decidable_of_iff _ isTypeDDominant_iff.symm

/-- Odd-to-even orthogonal Gelfand–Tsetlin interlacing ($B_{r+1} \downarrow D_{r+1}$,
$\mathfrak{so}_{2r+3} \downarrow \mathfrak{so}_{2r+2}$): $g : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$
interlaces $f : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$ if $f_{i+1} \le g_i \le f_i$ for all
$i \in \mathrm{Fin}\,r$ and $-f_r \le g_r \le f_r$. -/
def InterlacesTypeBD {r : ℕ} (f g : Fin (r + 1) → ℤ) : Prop :=
  (∀ i : Fin r, f i.succ ≤ g i.castSucc ∧ g i.castSucc ≤ f i.castSucc) ∧
    (-f (Fin.last r) ≤ g (Fin.last r) ∧ g (Fin.last r) ≤ f (Fin.last r))

/-- Definitional equality for `LieAlgebra.InterlacesTypeBD`. -/
lemma interlacesTypeBD_def {r : ℕ} (f g : Fin (r + 1) → ℤ) :
    InterlacesTypeBD f g =
      ((∀ i : Fin r, f i.succ ≤ g i.castSucc ∧ g i.castSucc ≤ f i.castSucc) ∧
        (-f (Fin.last r) ≤ g (Fin.last r) ∧ g (Fin.last r) ≤ f (Fin.last r))) :=
  rfl

/-- Unfolding equivalence for `LieAlgebra.InterlacesTypeBD`. -/
@[simp, grind =]
lemma interlacesTypeBD_iff {r : ℕ} {f g : Fin (r + 1) → ℤ} :
    InterlacesTypeBD f g ↔
      (∀ i : Fin r, f i.succ ≤ g i.castSucc ∧ g i.castSucc ≤ f i.castSucc) ∧
        (-f (Fin.last r) ≤ g (Fin.last r) ∧ g (Fin.last r) ≤ f (Fin.last r)) :=
  Iff.rfl

/-- Odd-to-even orthogonal interlacing `InterlacesTypeBD f g` is equivalent to standard
Gelfand–Tsetlin interlacing `TauCeti.Interlaces f (Fin.init g)` on the first $r$ entries together
with $|g_r| \le f_r$. -/
theorem interlacesTypeBD_iff_interlaces_init {r : ℕ} {f g : Fin (r + 1) → ℤ} :
    InterlacesTypeBD f g ↔
      TauCeti.Interlaces f (Fin.init g) ∧ |g (Fin.last r)| ≤ f (Fin.last r) := by
  rw [interlacesTypeBD_iff, TauCeti.interlaces_iff, abs_le]
  exact and_congr (forall_congr' fun _ ↦ and_comm) Iff.rfl

/-- Decidability of `LieAlgebra.InterlacesTypeBD f`. -/
instance instDecidableRelInterlacesTypeBD {r : ℕ} (f : Fin (r + 1) → ℤ) :
    DecidablePred (InterlacesTypeBD f) :=
  fun _ ↦ decidable_of_iff _ interlacesTypeBD_iff.symm

/-- The finite set of all integer tuples $g : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$ satisfying
odd-to-even orthogonal interlacing `InterlacesTypeBD f g`. -/
def typeBDInterlacingFinset {r : ℕ} (f : Fin (r + 1) → ℤ) : Finset (Fin (r + 1) → ℤ) :=
  Fintype.piFinset
    (Fin.lastCases (Finset.Icc (-f (Fin.last r)) (f (Fin.last r)))
      fun i : Fin r ↦ Finset.Icc (f i.succ) (f i.castSucc))

/-- Definitional equality for `LieAlgebra.typeBDInterlacingFinset`. -/
lemma typeBDInterlacingFinset_def {r : ℕ} (f : Fin (r + 1) → ℤ) :
    typeBDInterlacingFinset f =
      Fintype.piFinset
        (Fin.lastCases (Finset.Icc (-f (Fin.last r)) (f (Fin.last r)))
          fun i : Fin r ↦ Finset.Icc (f i.succ) (f i.castSucc)) :=
  rfl

/-- Membership in `LieAlgebra.typeBDInterlacingFinset f` is equivalent to
`LieAlgebra.InterlacesTypeBD f g`. -/
@[simp, grind =]
theorem mem_typeBDInterlacingFinset_iff {r : ℕ} {f g : Fin (r + 1) → ℤ} :
    g ∈ typeBDInterlacingFinset f ↔ InterlacesTypeBD f g := by
  rw [typeBDInterlacingFinset_def, Fintype.mem_piFinset, Fin.forall_iff_castSucc,
    Fin.lastCases_last, Finset.mem_Icc, interlacesTypeBD_iff, and_comm]
  exact and_congr (forall_congr' fun i ↦ by rw [Fin.lastCases_castSucc, Finset.mem_Icc]) Iff.rfl

/-- Multiplicity-free odd-to-even orthogonal branching indicator in $\{0, 1\}$, equal to $1$ when
`InterlacesTypeBD f g` holds and $0$ otherwise. -/
def typeBDBranchingMultiplicity {r : ℕ} (f g : Fin (r + 1) → ℤ) : ℕ :=
  if InterlacesTypeBD f g then 1 else 0

/-- Definitional equality for `LieAlgebra.typeBDBranchingMultiplicity`. -/
lemma typeBDBranchingMultiplicity_def {r : ℕ} (f g : Fin (r + 1) → ℤ) :
    typeBDBranchingMultiplicity f g = if InterlacesTypeBD f g then 1 else 0 :=
  rfl

/-- `LieAlgebra.typeBDBranchingMultiplicity f g` equals $1$ if and only if `InterlacesTypeBD f g`
holds. -/
@[simp, grind =]
lemma typeBDBranchingMultiplicity_eq_one_iff {r : ℕ} {f g : Fin (r + 1) → ℤ} :
    typeBDBranchingMultiplicity f g = 1 ↔ InterlacesTypeBD f g := by
  rw [typeBDBranchingMultiplicity_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `LieAlgebra.typeBDBranchingMultiplicity f g` equals $0$ if and only if `InterlacesTypeBD f g`
fails. -/
@[simp, grind =]
lemma typeBDBranchingMultiplicity_eq_zero_iff {r : ℕ} {f g : Fin (r + 1) → ℤ} :
    typeBDBranchingMultiplicity f g = 0 ↔ ¬ InterlacesTypeBD f g := by
  rw [typeBDBranchingMultiplicity_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not_intro h)
  · exact iff_of_true rfl h

/-- Even-to-odd orthogonal Gelfand–Tsetlin interlacing ($D_{r+1} \downarrow B_r$,
$\mathfrak{so}_{2r+2} \downarrow \mathfrak{so}_{2r+1}$): $f : \mathrm{Fin}\,r \to \mathbb{Z}$
interlaces $g : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$ if $g_{i+1} \le f_i \le g_i$ and
$-g_r \le f_i$ for all $i \in \mathrm{Fin}\,r$. -/
def InterlacesTypeDB {r : ℕ} (g : Fin (r + 1) → ℤ) (f : Fin r → ℤ) : Prop :=
  (∀ i : Fin r, g i.succ ≤ f i ∧ f i ≤ g i.castSucc) ∧ ∀ i : Fin r, -g (Fin.last r) ≤ f i

/-- Definitional equality for `LieAlgebra.InterlacesTypeDB`. -/
lemma interlacesTypeDB_def {r : ℕ} (g : Fin (r + 1) → ℤ) (f : Fin r → ℤ) :
    InterlacesTypeDB g f =
      ((∀ i : Fin r, g i.succ ≤ f i ∧ f i ≤ g i.castSucc) ∧ ∀ i : Fin r, -g (Fin.last r) ≤ f i) :=
  rfl

/-- Unfolding equivalence for `LieAlgebra.InterlacesTypeDB`. -/
@[simp, grind =]
lemma interlacesTypeDB_iff {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ} :
    InterlacesTypeDB g f ↔
      (∀ i : Fin r, g i.succ ≤ f i ∧ f i ≤ g i.castSucc) ∧ ∀ i : Fin r, -g (Fin.last r) ≤ f i :=
  Iff.rfl

/-- Even-to-odd orthogonal interlacing `InterlacesTypeDB g f` is equivalent to standard
Gelfand–Tsetlin interlacing `TauCeti.Interlaces g f` together with $-g_r \le f_i$ for every
$i \in \mathrm{Fin}\,r$. -/
theorem interlacesTypeDB_iff_interlaces {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ} :
    InterlacesTypeDB g f ↔ TauCeti.Interlaces g f ∧ ∀ i : Fin r, -g (Fin.last r) ≤ f i := by
  rw [interlacesTypeDB_iff, TauCeti.interlaces_iff]
  exact and_congr (forall_congr' fun _ ↦ and_comm) Iff.rfl

/-- For $r = m + 1 \ge 1$, even-to-odd orthogonal interlacing `InterlacesTypeDB g f` is equivalent
to betweenness $g_{i+1} \le f_i \le g_i$ for $0 \le i < m$ together with $|g_{m+1}| \le f_m \le
g_m$. -/
theorem interlacesTypeDB_succ_iff {m : ℕ} {g : Fin (m + 2) → ℤ} {f : Fin (m + 1) → ℤ} :
    InterlacesTypeDB g f ↔
      (∀ i : Fin m, g i.succ.castSucc ≤ f i.castSucc ∧ f i.castSucc ≤ g i.castSucc.castSucc) ∧
        (|g (Fin.last (m + 1))| ≤ f (Fin.last m) ∧
          f (Fin.last m) ≤ g (Fin.castSucc (Fin.last m))) := by
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
  constructor
  · intro h
    obtain ⟨hi, hneg⟩ := interlacesTypeDB_iff.mp h
    refine ⟨fun i ↦ ?_, ?_, (hi (Fin.last m)).2⟩
    · have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
      exact hsc ▸ hi i.castSucc
    · exact abs_le'.mpr ⟨hlast ▸ (hi (Fin.last m)).1, hneg (Fin.last m)⟩
  · rintro ⟨hi, habs, htop⟩
    have hint : TauCeti.Interlaces g f := by
      rw [TauCeti.interlaces_iff]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact ⟨htop, hlast.symm ▸ (le_abs_self _).trans habs⟩
      · have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
        exact ⟨(hi i).2, hsc.symm ▸ (hi i).1⟩
    refine interlacesTypeDB_iff_interlaces.mpr ⟨hint, fun j ↦ ?_⟩
    exact ((neg_le_abs _).trans habs).trans (hint.antitone (Fin.le_last j))

/-- Decidability of `LieAlgebra.InterlacesTypeDB g`. -/
instance instDecidableRelInterlacesTypeDB {r : ℕ} (g : Fin (r + 1) → ℤ) :
    DecidablePred (InterlacesTypeDB g) :=
  fun _ ↦ decidable_of_iff _ interlacesTypeDB_iff.symm

/-- The finite set of all integer tuples $f : \mathrm{Fin}\,r \to \mathbb{Z}$ satisfying
even-to-odd orthogonal interlacing `InterlacesTypeDB g f`. -/
def typeDBInterlacingFinset {r : ℕ} (g : Fin (r + 1) → ℤ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun i : Fin r ↦ Finset.Icc (max (g i.succ) (-g (Fin.last r))) (g i.castSucc)

/-- Definitional equality for `LieAlgebra.typeDBInterlacingFinset`. -/
lemma typeDBInterlacingFinset_def {r : ℕ} (g : Fin (r + 1) → ℤ) :
    typeDBInterlacingFinset g =
      Fintype.piFinset fun i : Fin r ↦
        Finset.Icc (max (g i.succ) (-g (Fin.last r))) (g i.castSucc) :=
  rfl

/-- Membership in `LieAlgebra.typeDBInterlacingFinset g` is equivalent to
`LieAlgebra.InterlacesTypeDB g f`. -/
@[simp, grind =]
theorem mem_typeDBInterlacingFinset_iff {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ} :
    f ∈ typeDBInterlacingFinset g ↔ InterlacesTypeDB g f := by
  rw [typeDBInterlacingFinset_def, Fintype.mem_piFinset, interlacesTypeDB_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  · have hi := Finset.mem_Icc.mp (h i)
    exact ⟨(le_max_left _ _).trans hi.1, hi.2⟩
  · have hi := Finset.mem_Icc.mp (h i)
    exact (le_max_right _ _).trans hi.1
  · exact Finset.mem_Icc.mpr ⟨max_le (h1 i).1 (h2 i), (h1 i).2⟩

/-- Multiplicity-free even-to-odd orthogonal branching indicator in $\{0, 1\}$, equal to $1$ when
`InterlacesTypeDB g f` holds and $0$ otherwise. -/
def typeDBBranchingMultiplicity {r : ℕ} (g : Fin (r + 1) → ℤ) (f : Fin r → ℤ) : ℕ :=
  if InterlacesTypeDB g f then 1 else 0

/-- Definitional equality for `LieAlgebra.typeDBBranchingMultiplicity`. -/
lemma typeDBBranchingMultiplicity_def {r : ℕ} (g : Fin (r + 1) → ℤ) (f : Fin r → ℤ) :
    typeDBBranchingMultiplicity g f = if InterlacesTypeDB g f then 1 else 0 :=
  rfl

/-- `LieAlgebra.typeDBBranchingMultiplicity g f` equals $1$ if and only if `InterlacesTypeDB g f`
holds. -/
@[simp, grind =]
lemma typeDBBranchingMultiplicity_eq_one_iff {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ} :
    typeDBBranchingMultiplicity g f = 1 ↔ InterlacesTypeDB g f := by
  rw [typeDBBranchingMultiplicity_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `LieAlgebra.typeDBBranchingMultiplicity g f` equals $0$ if and only if `InterlacesTypeDB g f`
fails. -/
@[simp, grind =]
lemma typeDBBranchingMultiplicity_eq_zero_iff {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ} :
    typeDBBranchingMultiplicity g f = 0 ↔ ¬ InterlacesTypeDB g f := by
  rw [typeDBBranchingMultiplicity_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not_intro h)
  · exact iff_of_true rfl h

end DominanceAndInterlacing

section DominancePropagationAndChirality

/-- If `InterlacesTypeBD f g` holds for some $g$, then $f$ is Type $B_{r+1}$ dominant. -/
theorem InterlacesTypeBD.isTypeBDominant {r : ℕ} {f g : Fin (r + 1) → ℤ}
    (h : InterlacesTypeBD f g) : IsTypeBDominant f := by
  obtain ⟨hi, hlast₁, hlast₂⟩ := interlacesTypeBD_iff.mp h
  exact isTypeBDominant_iff.mpr ⟨fun i ↦ (hi i).1.trans (hi i).2, by omega⟩

/-- If `InterlacesTypeBD f g` holds for some $f$, then $g$ is Type $D_{r+1}$ dominant. -/
theorem InterlacesTypeBD.isTypeDDominant {r : ℕ} {f g : Fin (r + 1) → ℤ}
    (h : InterlacesTypeBD f g) : IsTypeDDominant g := by
  cases r with
  | zero => exact isTypeDDominant_zero g
  | succ m =>
    obtain ⟨hinit, habs⟩ := interlacesTypeBD_iff_interlaces_init.mp h
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
    have hbound : |g (Fin.last (m + 1))| ≤ g (Fin.castSucc (Fin.last m)) :=
      habs.trans (hlast ▸ hinit.succ_le (Fin.last m))
    refine isTypeDDominant_succ_iff.mpr ⟨fun i ↦ ?_, hbound⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hlast]
      exact (le_abs_self _).trans hbound
    · have hsc : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
      rw [hsc]
      exact hinit.antitone (Fin.castSucc_le_succ j)

/-- Every Type $B_{r+1}$ dominant weight $f$ interlaces itself under `InterlacesTypeBD`. -/
theorem interlacesTypeBD_self_of_isTypeBDominant {r : ℕ} {f : Fin (r + 1) → ℤ}
    (hf : IsTypeBDominant f) : InterlacesTypeBD f f := by
  obtain ⟨hanti, hlast⟩ := isTypeBDominant_iff.mp hf
  exact interlacesTypeBD_iff.mpr ⟨fun i ↦ ⟨hanti i, le_rfl⟩, by omega, le_rfl⟩

/-- `LieAlgebra.typeBDInterlacingFinset f` is nonempty if and only if $f$ is Type $B_{r+1}$
dominant. -/
theorem typeBDInterlacingFinset_nonempty_iff {r : ℕ} {f : Fin (r + 1) → ℤ} :
    (typeBDInterlacingFinset f).Nonempty ↔ IsTypeBDominant f :=
  ⟨fun ⟨_, hg⟩ ↦ (mem_typeBDInterlacingFinset_iff.mp hg).isTypeBDominant,
    fun hf ↦ ⟨f, mem_typeBDInterlacingFinset_iff.mpr (interlacesTypeBD_self_of_isTypeBDominant hf)⟩⟩

/-- `LieAlgebra.typeBDInterlacingFinset f` has cardinality $0$ if and only if $f$ is not Type
$B_{r+1}$ dominant. -/
theorem card_typeBDInterlacingFinset_eq_zero_iff {r : ℕ} {f : Fin (r + 1) → ℤ} :
    (typeBDInterlacingFinset f).card = 0 ↔ ¬ IsTypeBDominant f := by
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, typeBDInterlacingFinset_nonempty_iff]

/-- If `InterlacesTypeDB g f` holds for some $f$, then $g$ is Type $D_{r+1}$ dominant. -/
theorem InterlacesTypeDB.isTypeDDominant {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ}
    (h : InterlacesTypeDB g f) : IsTypeDDominant g := by
  obtain ⟨hi, hneg⟩ := interlacesTypeDB_iff.mp h
  refine isTypeDDominant_iff.mpr ⟨fun i ↦ (hi i).1.trans (hi i).2, fun i ↦ ?_⟩
  have hle := (hneg i).trans (hi i).2
  omega

/-- If `InterlacesTypeDB g f` holds with $f : \mathrm{Fin}\,(m + 1) \to \mathbb{Z}$, then $f$ is
Type $B_{m+1}$ dominant. -/
theorem InterlacesTypeDB.isTypeBDominant {m : ℕ} {g : Fin (m + 2) → ℤ} {f : Fin (m + 1) → ℤ}
    (h : InterlacesTypeDB g f) : IsTypeBDominant f := by
  have hint := (interlacesTypeDB_iff_interlaces.mp h).1
  have habs := (interlacesTypeDB_succ_iff.mp h).2.1
  exact isTypeBDominant_iff_antitone_and_last_nonneg.mpr ⟨hint.antitone, (abs_nonneg _).trans habs⟩

/-- For every Type $D_{r+1}$ dominant weight $g$, its initial $r$-tuple `Fin.init g` interlaces $g$
under `InterlacesTypeDB`. -/
theorem interlacesTypeDB_init_of_isTypeDDominant {r : ℕ} {g : Fin (r + 1) → ℤ}
    (hg : IsTypeDDominant g) : InterlacesTypeDB g (Fin.init g) := by
  obtain ⟨hanti, hneg⟩ := isTypeDDominant_iff.mp hg
  refine interlacesTypeDB_iff.mpr ⟨fun i ↦ ⟨hanti i, le_rfl⟩, fun i ↦ ?_⟩
  have hi := hneg i
  change -g (Fin.last r) ≤ g i.castSucc
  omega

/-- `LieAlgebra.typeDBInterlacingFinset g` is nonempty if and only if $g$ is Type $D_{r+1}$
dominant. -/
theorem typeDBInterlacingFinset_nonempty_iff {r : ℕ} {g : Fin (r + 1) → ℤ} :
    (typeDBInterlacingFinset g).Nonempty ↔ IsTypeDDominant g :=
  ⟨fun ⟨_, hf⟩ ↦ (mem_typeDBInterlacingFinset_iff.mp hf).isTypeDDominant, fun hg ↦
    ⟨Fin.init g, mem_typeDBInterlacingFinset_iff.mpr (interlacesTypeDB_init_of_isTypeDDominant hg)⟩⟩

/-- `LieAlgebra.typeDBInterlacingFinset g` has cardinality $0$ if and only if $g$ is not Type
$D_{r+1}$ dominant. -/
theorem card_typeDBInterlacingFinset_eq_zero_iff {r : ℕ} {g : Fin (r + 1) → ℤ} :
    (typeDBInterlacingFinset g).card = 0 ↔ ¬ IsTypeDDominant g := by
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, typeDBInterlacingFinset_nonempty_iff]

/-- Outer orthogonal chirality involution on $\mathrm{Fin}\,(r + 1) \to \mathbb{Z}$, fixing the
first $r$ coordinates and negating the final coordinate $g_r \mapsto -g_r$. -/
def chiralityFlip {r : ℕ} (g : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ :=
  Fin.lastCases (-g (Fin.last r)) fun i : Fin r ↦ g i.castSucc

/-- Definitional equality for `LieAlgebra.chiralityFlip`. -/
lemma chiralityFlip_def {r : ℕ} (g : Fin (r + 1) → ℤ) :
    chiralityFlip g = Fin.lastCases (-g (Fin.last r)) fun i : Fin r ↦ g i.castSucc :=
  rfl

/-- Evaluation of `LieAlgebra.chiralityFlip` at the final index `Fin.last r`. -/
@[simp, grind =]
lemma chiralityFlip_last {r : ℕ} (g : Fin (r + 1) → ℤ) :
    chiralityFlip g (Fin.last r) = -g (Fin.last r) :=
  (congrFun (chiralityFlip_def g) (Fin.last r)).trans (Fin.lastCases_last ..)

/-- Evaluation of `LieAlgebra.chiralityFlip` at any non-final index `i.castSucc`. -/
@[simp, grind =]
lemma chiralityFlip_castSucc {r : ℕ} (g : Fin (r + 1) → ℤ) (i : Fin r) :
    chiralityFlip g i.castSucc = g i.castSucc :=
  (congrFun (chiralityFlip_def g) i.castSucc).trans (Fin.lastCases_castSucc ..)

/-- `LieAlgebra.chiralityFlip` applied twice returns the original tuple. -/
@[simp, grind =]
theorem chiralityFlip_chiralityFlip {r : ℕ} (g : Fin (r + 1) → ℤ) :
    chiralityFlip (chiralityFlip g) = g := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [chiralityFlip_last, chiralityFlip_last, neg_neg]
  · rw [chiralityFlip_castSucc, chiralityFlip_castSucc]

/-- `LieAlgebra.chiralityFlip` is an involution on $\mathrm{Fin}\,(r + 1) \to \mathbb{Z}$. -/
theorem chiralityFlip_involutive {r : ℕ} : Function.Involutive (@chiralityFlip r) :=
  chiralityFlip_chiralityFlip

private lemma isTypeDDominant_chiralityFlip {r : ℕ} {g : Fin (r + 1) → ℤ}
    (hg : IsTypeDDominant g) : IsTypeDDominant (chiralityFlip g) := by
  obtain ⟨hanti, hneg⟩ := isTypeDDominant_iff.mp hg
  refine isTypeDDominant_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [chiralityFlip_castSucc]
    refine Fin.lastCases (motive := fun j ↦ j = i.succ → chiralityFlip g j ≤ g i.castSucc)
      ?_ (fun k hk ↦ ?_) i.succ rfl
    · intro _
      rw [chiralityFlip_last]
      have hi := hneg i
      omega
    · rw [chiralityFlip_castSucc, hk]
      exact hanti i
  · rw [chiralityFlip_castSucc, chiralityFlip_last]
    have hle : g (Fin.last r) ≤ g i.castSucc := hg.antitone (Fin.le_last i.castSucc)
    omega

/-- Type $D_{r+1}$ dominance is invariant under `LieAlgebra.chiralityFlip`. -/
@[grind =]
theorem isTypeDDominant_chiralityFlip_iff {r : ℕ} {g : Fin (r + 1) → ℤ} :
    IsTypeDDominant (chiralityFlip g) ↔ IsTypeDDominant g :=
  ⟨fun h ↦ chiralityFlip_chiralityFlip g ▸ isTypeDDominant_chiralityFlip h,
    isTypeDDominant_chiralityFlip⟩

/-- Odd-to-even orthogonal interlacing `InterlacesTypeBD f` is invariant under
`LieAlgebra.chiralityFlip` in the Type $D_{r+1}$ argument. -/
@[grind =]
theorem interlacesTypeBD_chiralityFlip_iff {r : ℕ} {f g : Fin (r + 1) → ℤ} :
    InterlacesTypeBD f (chiralityFlip g) ↔ InterlacesTypeBD f g := by
  rw [interlacesTypeBD_iff, interlacesTypeBD_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · rw [chiralityFlip_castSucc]
  · rw [chiralityFlip_last]
    omega

private lemma interlacesTypeDB_chiralityFlip {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ}
    (h : InterlacesTypeDB g f) : InterlacesTypeDB (chiralityFlip g) f := by
  obtain ⟨hi, hneg⟩ := interlacesTypeDB_iff.mp h
  refine interlacesTypeDB_iff.mpr ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · refine Fin.lastCases (motive := fun j ↦ j = i.succ → chiralityFlip g j ≤ f i)
      ?_ (fun k hk ↦ ?_) i.succ rfl
    · intro _
      rw [chiralityFlip_last]
      exact hneg i
    · rw [chiralityFlip_castSucc, hk]
      exact (hi i).1
  · rw [chiralityFlip_castSucc]
    exact (hi i).2
  · rw [chiralityFlip_last, neg_neg]
    exact (h.isTypeDDominant.antitone (Fin.le_last i.succ)).trans (hi i).1

/-- Even-to-odd orthogonal interlacing `InterlacesTypeDB` is invariant under
`LieAlgebra.chiralityFlip` in the Type $D_{r+1}$ argument. -/
@[grind =]
theorem interlacesTypeDB_chiralityFlip_iff {r : ℕ} {g : Fin (r + 1) → ℤ} {f : Fin r → ℤ} :
    InterlacesTypeDB (chiralityFlip g) f ↔ InterlacesTypeDB g f :=
  ⟨fun h ↦ chiralityFlip_chiralityFlip g ▸ interlacesTypeDB_chiralityFlip h,
    interlacesTypeDB_chiralityFlip⟩

end DominancePropagationAndChirality

section CardinalityFormulas

private lemma card_typeBDInterlacingFinset_eq_toNat {r : ℕ} (f : Fin (r + 1) → ℤ) :
    (typeBDInterlacingFinset f).card =
      (f (Fin.last r) + 1 - -f (Fin.last r)).toNat *
        ∏ i : Fin r, (f i.castSucc + 1 - f i.succ).toNat := by
  rw [typeBDInterlacingFinset_def, Fintype.card_piFinset, Fin.prod_univ_castSucc, mul_comm]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Int.card_Icc]

/-- Summing `LieAlgebra.typeBDBranchingMultiplicity f` over any finite superset $s$ of
`LieAlgebra.typeBDInterlacingFinset f` recovers `(typeBDInterlacingFinset f).card`. -/
theorem sum_typeBDBranchingMultiplicity_eq_card_of_subset {r : ℕ} {f : Fin (r + 1) → ℤ}
    {s : Finset (Fin (r + 1) → ℤ)} (hs : typeBDInterlacingFinset f ⊆ s) :
    ∑ g ∈ s, typeBDBranchingMultiplicity f g = (typeBDInterlacingFinset f).card := by
  rw [← Finset.sum_subset hs fun g _ hg ↦
      typeBDBranchingMultiplicity_eq_zero_iff.mpr (mt mem_typeBDInterlacingFinset_iff.mpr hg),
    Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun g hg ↦
    typeBDBranchingMultiplicity_eq_one_iff.mpr (mem_typeBDInterlacingFinset_iff.mp hg)

/-- For a Type $B_{r+1}$ dominant weight $f : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$, the integer
cardinality of `LieAlgebra.typeBDInterlacingFinset f` equals
$(2 f_r + 1) \prod_{i=0}^{r-1} (f_i - f_{i+1} + 1)$. -/
theorem natCast_card_typeBDInterlacingFinset {r : ℕ} {f : Fin (r + 1) → ℤ}
    (hf : IsTypeBDominant f) :
    ((typeBDInterlacingFinset f).card : ℤ) =
      (2 * f (Fin.last r) + 1) * ∏ i : Fin r, (f i.castSucc - f i.succ + 1) := by
  obtain ⟨hanti, hlast⟩ := isTypeBDominant_iff.mp hf
  rw [card_typeBDInterlacingFinset_eq_toNat, Nat.cast_mul, Nat.cast_prod]
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ f (Fin.last r) + 1 - -f (Fin.last r))]
  have hhead : f (Fin.last r) + 1 - -f (Fin.last r) = 2 * f (Fin.last r) + 1 := by omega
  rw [hhead]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := hanti i
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ f i.castSucc + 1 - f i.succ)]
  omega

/-- Summing `LieAlgebra.typeBDBranchingMultiplicity f` over `LieAlgebra.typeBDInterlacingFinset f`
recovers the cardinality of the interlacing set. -/
@[simp]
theorem sum_typeBDBranchingMultiplicity_typeBDInterlacingFinset {r : ℕ} (f : Fin (r + 1) → ℤ) :
    ∑ g ∈ typeBDInterlacingFinset f, typeBDBranchingMultiplicity f g =
      (typeBDInterlacingFinset f).card :=
  sum_typeBDBranchingMultiplicity_eq_card_of_subset Finset.Subset.rfl

/-- For a Type $B_{r+1}$ dominant weight $f : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$, the integer sum
of odd-to-even branching multiplicities over `LieAlgebra.typeBDInterlacingFinset f` equals
$(2 f_r + 1) \prod_{i=0}^{r-1} (f_i - f_{i+1} + 1)$. -/
theorem natCast_sum_typeBDBranchingMultiplicity_eq_prod {r : ℕ} {f : Fin (r + 1) → ℤ}
    (hf : IsTypeBDominant f) :
    (∑ g ∈ typeBDInterlacingFinset f, (typeBDBranchingMultiplicity f g : ℤ)) =
      (2 * f (Fin.last r) + 1) * ∏ i : Fin r, (f i.castSucc - f i.succ + 1) := by
  rw [← Nat.cast_sum, sum_typeBDBranchingMultiplicity_typeBDInterlacingFinset,
    natCast_card_typeBDInterlacingFinset hf]

/-- Summing `LieAlgebra.typeDBBranchingMultiplicity g` over any finite superset $s$ of
`LieAlgebra.typeDBInterlacingFinset g` recovers `(typeDBInterlacingFinset g).card`. -/
theorem sum_typeDBBranchingMultiplicity_eq_card_of_subset {r : ℕ} {g : Fin (r + 1) → ℤ}
    {s : Finset (Fin r → ℤ)} (hs : typeDBInterlacingFinset g ⊆ s) :
    ∑ f ∈ s, typeDBBranchingMultiplicity g f = (typeDBInterlacingFinset g).card := by
  rw [← Finset.sum_subset hs fun f _ hf ↦
      typeDBBranchingMultiplicity_eq_zero_iff.mpr (mt mem_typeDBInterlacingFinset_iff.mpr hf),
    Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun f hf ↦
    typeDBBranchingMultiplicity_eq_one_iff.mpr (mem_typeDBInterlacingFinset_iff.mp hf)

/-- For $r = 0$, `LieAlgebra.typeDBInterlacingFinset g` consists of the unique empty tuple in
$\mathrm{Fin}\,0 \to \mathbb{Z}$ and has cardinality $1$. -/
@[simp]
theorem card_typeDBInterlacingFinset_zero (g : Fin 1 → ℤ) :
    (typeDBInterlacingFinset g).card = 1 := by
  rw [typeDBInterlacingFinset_def, Fintype.card_piFinset, Fin.prod_univ_zero]

private lemma card_typeDBInterlacingFinset_succ_eq_toNat {m : ℕ} (g : Fin (m + 2) → ℤ) :
    (typeDBInterlacingFinset g).card =
      (g (Fin.castSucc (Fin.last m)) + 1 -
          max (g (Fin.last (m + 1))) (-g (Fin.last (m + 1)))).toNat *
        ∏ i : Fin m,
          (g i.castSucc.castSucc + 1 -
            max (g i.succ.castSucc) (-g (Fin.last (m + 1)))).toNat := by
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
  rw [typeDBInterlacingFinset_def, Fintype.card_piFinset, Fin.prod_univ_castSucc, mul_comm, hlast,
    Int.card_Icc]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
  rw [hsc, Int.card_Icc]

/-- For $r = m + 1 \ge 1$ and a Type $D_{m+2}$ dominant weight $g : \mathrm{Fin}\,(m + 2) \to
\mathbb{Z}$, the integer cardinality of `LieAlgebra.typeDBInterlacingFinset g` equals
$(g_m - |g_{m+1}| + 1) \prod_{i=0}^{m-1} (g_i - g_{i+1} + 1)$. -/
theorem natCast_card_typeDBInterlacingFinset_succ {m : ℕ} {g : Fin (m + 2) → ℤ}
    (hg : IsTypeDDominant g) :
    ((typeDBInterlacingFinset g).card : ℤ) =
      (g (Fin.castSucc (Fin.last m)) - |g (Fin.last (m + 1))| + 1) *
        ∏ i : Fin m, (g i.castSucc.castSucc - g i.succ.castSucc + 1) := by
  obtain ⟨hanti, habs⟩ := isTypeDDominant_succ_iff.mp hg
  rw [abs_le] at habs
  rw [card_typeDBInterlacingFinset_succ_eq_toNat, Nat.cast_mul, Nat.cast_prod, ← abs_eq_max_neg]
  have hhead_nn :
      0 ≤ g (Fin.castSucc (Fin.last m)) + 1 - |g (Fin.last (m + 1))| := by
    rw [abs_eq_max_neg]; omega
  rw [Int.toNat_of_nonneg hhead_nn]
  have hhead_eq :
      g (Fin.castSucc (Fin.last m)) + 1 - |g (Fin.last (m + 1))| =
        g (Fin.castSucc (Fin.last m)) - |g (Fin.last (m + 1))| + 1 := by omega
  rw [hhead_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hgm : g (Fin.castSucc (Fin.last m)) ≤ g i.succ.castSucc :=
    hg.antitone (Fin.strictMono_castSucc.monotone (Fin.le_last i.succ))
  have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
  have hstep : g i.succ.castSucc ≤ g i.castSucc.castSucc := hsc ▸ hanti i.castSucc
  have hprod_nn :
      0 ≤ g i.castSucc.castSucc + 1 -
        max (g i.succ.castSucc) (-g (Fin.last (m + 1))) := by omega
  rw [Int.toNat_of_nonneg hprod_nn]
  omega

/-- Summing `LieAlgebra.typeDBBranchingMultiplicity g` over `LieAlgebra.typeDBInterlacingFinset g`
recovers the cardinality of the interlacing set. -/
@[simp]
theorem sum_typeDBBranchingMultiplicity_typeDBInterlacingFinset {r : ℕ} (g : Fin (r + 1) → ℤ) :
    ∑ f ∈ typeDBInterlacingFinset g, typeDBBranchingMultiplicity g f =
      (typeDBInterlacingFinset g).card :=
  sum_typeDBBranchingMultiplicity_eq_card_of_subset Finset.Subset.rfl

/-- For $r = m + 1 \ge 1$ and a Type $D_{m+2}$ dominant weight $g : \mathrm{Fin}\,(m + 2) \to
\mathbb{Z}$, the integer sum of even-to-odd branching multiplicities over
`LieAlgebra.typeDBInterlacingFinset g` equals
$(g_m - |g_{m+1}| + 1) \prod_{i=0}^{m-1} (g_i - g_{i+1} + 1)$. -/
theorem natCast_sum_typeDBBranchingMultiplicity_succ_eq_prod {m : ℕ} {g : Fin (m + 2) → ℤ}
    (hg : IsTypeDDominant g) :
    (∑ f ∈ typeDBInterlacingFinset g, (typeDBBranchingMultiplicity g f : ℤ)) =
      (g (Fin.castSucc (Fin.last m)) - |g (Fin.last (m + 1))| + 1) *
        ∏ i : Fin m, (g i.castSucc.castSucc - g i.succ.castSucc + 1) := by
  rw [← Nat.cast_sum, sum_typeDBBranchingMultiplicity_typeDBInterlacingFinset,
    natCast_card_typeDBInterlacingFinset_succ hg]

end CardinalityFormulas

section SeparationWitnesses

/-- Non-vacuity witness for `LieAlgebra.IsTypeBDominant` on $\mathrm{Fin}\,3 \to \mathbb{Z}$:
$(3, 2, 1)$ is Type $B_3$ dominant. -/
theorem exists_isTypeBDominant : ∃ f : Fin 3 → ℤ, IsTypeBDominant f :=
  ⟨![3, 2, 1], by rw [isTypeBDominant_iff]; decide⟩

/-- Separation witness between Type $D_3$ and Type $B_3$ dominance: $(3, 2, -1)$ is Type $D_3$
dominant ($|-1| \le 2 \le 3$) but not Type $B_3$ dominant ($-1 < 0$). -/
theorem exists_isTypeDDominant_not_isTypeBDominant :
    ∃ g : Fin 3 → ℤ, IsTypeDDominant g ∧ ¬ IsTypeBDominant g :=
  ⟨![3, 2, -1], by rw [isTypeDDominant_iff, isTypeBDominant_iff]; decide⟩

/-- Separation witness between general linear dominance (`Antitone`) and Type $D_3$ dominance:
$(3, 1, -2)$ is weakly decreasing ($3 \ge 1 \ge -2$) but violates $|-2| \le 1$. -/
theorem exists_not_isTypeDDominant :
    ∃ g : Fin 3 → ℤ, Antitone g ∧ ¬ IsTypeDDominant g :=
  ⟨![3, 1, -2], Fin.antitone_iff_succ_le.mpr (by decide), by rw [isTypeDDominant_iff]; decide⟩

/-- Non-vacuity witness for odd-to-even orthogonal interlacing `LieAlgebra.InterlacesTypeBD` on
$\mathrm{Fin}\,3 \to \mathbb{Z}$: $(2, 1, -1)$ interlaces $(3, 2, 1)$. -/
theorem exists_interlacesTypeBD : ∃ f g : Fin 3 → ℤ, InterlacesTypeBD f g :=
  ⟨![3, 2, 1], ![2, 1, -1], by rw [interlacesTypeBD_iff]; decide⟩

/-- Non-tautology witness for `LieAlgebra.InterlacesTypeBD` among dominant weights: $(3, 2, 1)$ is
Type $B_3$ dominant and $(4, 2, -1)$ is Type $D_3$ dominant, yet $(4, 2, -1)$ does not interlace
$(3, 2, 1)$. -/
theorem exists_not_interlacesTypeBD :
    ∃ f g : Fin 3 → ℤ, IsTypeBDominant f ∧ IsTypeDDominant g ∧ ¬ InterlacesTypeBD f g :=
  ⟨![3, 2, 1], ![4, 2, -1], by
    rw [isTypeBDominant_iff, isTypeDDominant_iff, interlacesTypeBD_iff]
    decide⟩

/-- Non-vacuity witness for even-to-odd orthogonal interlacing `LieAlgebra.InterlacesTypeDB`:
$(2, 1)$ interlaces $(3, 2, -1)$. -/
theorem exists_interlacesTypeDB :
    ∃ (g : Fin 3 → ℤ) (f : Fin 2 → ℤ), InterlacesTypeDB g f :=
  ⟨![3, 2, -1], ![2, 1], by rw [interlacesTypeDB_iff]; decide⟩

/-- Non-tautology witness for `LieAlgebra.InterlacesTypeDB` among dominant weights: $(3, 2, -1)$ is
Type $D_3$ dominant and $(2, 0)$ is Type $B_2$ dominant (and interlaces $(3, 2, -1)$ in the general
linear sense), yet violates $|-1| \le 0$. -/
theorem exists_not_interlacesTypeDB :
    ∃ (g : Fin 3 → ℤ) (f : Fin 2 → ℤ),
      IsTypeDDominant g ∧ IsTypeBDominant f ∧ ¬ InterlacesTypeDB g f :=
  ⟨![3, 2, -1], ![2, 0], by
    rw [isTypeDDominant_iff, isTypeBDominant_iff, interlacesTypeDB_iff]
    decide⟩

end SeparationWitnesses

end LieAlgebra
