module

public import PaperLib.GroupTheory.Braid.ArtinMonoid.Basic
public import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Brieskorn–Saito Cancellativity, Divisibility Lattices, and Dihedral Complements

This module develops dihedral complements, Brieskorn and Saito's simultaneous inductive divisibility
relation $(A_l)$, two-sided cancellativity, conditional binary least common multiples, unconditional
binary greatest common divisors, upward-directedness and maximal simple left divisors, and the
rank-two generator LCM criterion in Artin–Tits positive braid monoids `TauCeti.ArtinMonoid`.

## Main declarations

- `TauCeti.ArtinMonoid.dihedralComplement`,
  `TauCeti.ArtinMonoid.gen_mul_dihedralComplement_eq_alternatingProd`,
  `TauCeti.ArtinMonoid.gen_mul_dihedralComplement_comm`,
  `TauCeti.ArtinMonoid.dihedralComplement_mem_simpleElements`: dihedral complements $\Delta(i, j)$,
  word lengths, membership in `SimpleElements`, and homogeneous braid factorizations.
- `TauCeti.ArtinMonoid.BrieskornSaitoProp`, `TauCeti.ArtinMonoid.brieskornSaitoProp`,
  `TauCeti.ArtinMonoid.brieskornSaito`: Brieskorn–Saito property $(A_l)$ and unconditional
  divisibility relation on standard generators.
- `TauCeti.ArtinMonoid.leftDvd_alternatingProd_gen_of_leftDvd`,
  `TauCeti.ArtinMonoid.rightDvd_alternatingProd_gen_of_rightDvd`,
  `TauCeti.ArtinMonoid.instIsLeftCancelMul`, `TauCeti.ArtinMonoid.instIsRightCancelMul`,
  `TauCeti.ArtinMonoid.instIsCancelMul`, `TauCeti.ArtinMonoid.instCancelMonoid`: alternating-product
  divisibility and two-sided cancellativity of `ArtinMonoid M`.
- `TauCeti.ArtinMonoid.hasRightLcm_iff_exists_common_right_multiple`,
  `TauCeti.ArtinMonoid.hasLeftLcm_iff_exists_common_left_multiple`,
  `TauCeti.ArtinMonoid.hasLeftGcd`, `TauCeti.ArtinMonoid.hasRightGcd`,
  `TauCeti.ArtinMonoid.existsUnique_isLeftGcd`, `TauCeti.ArtinMonoid.existsUnique_isRightGcd`:
  conditional binary LCMs and unconditional unique binary GCDs.
- `TauCeti.ArtinMonoid.exists_simpleElements_common_multiple_of_leftDvd`,
  `TauCeti.ArtinMonoid.exists_isMaxSimpleLeftDiv`: upward-directedness and maximal simple left
  divisors.
- `TauCeti.ArtinMonoid.hasRightLcm_gen_iff`, `TauCeti.ArtinMonoid.hasLeftLcm_gen_iff`,
  `TauCeti.ArtinMonoid.i2InfMatrix`, `TauCeti.ArtinMonoid.isRightLcm_gen_zero_one_A2`,
  `TauCeti.ArtinMonoid.not_hasRightLcm_gen_zero_one_i2Inf`: rank-two generator LCM criterion and
  witnesses in types $A_2$ and $I_2(\infty)$.
-/

@[expose] public section

namespace TauCeti.ArtinMonoid

section DihedralComplements

variable {B W : Type*} [Group W]

/-- The dihedral complement $\Delta(i, j) \in B^+(M)$ of length $M_{i,j} - 1$, defined as the
left-alternating product `Monoid.alternatingProd (gen M i) (gen M j) (M i j - 1)`. -/
def dihedralComplement (M : CoxeterMatrix B) (i j : B) : ArtinMonoid M :=
  Monoid.alternatingProd (gen M i) (gen M j) (M i j - 1)

/-- Definitional expansion of `dihedralComplement M i j` as an alternating product of length
`M i j - 1`. -/
theorem dihedralComplement_def (M : CoxeterMatrix B) (i j : B) :
    dihedralComplement M i j = Monoid.alternatingProd (gen M i) (gen M j) (M i j - 1) := rfl

/-- Symmetry of the Coxeter matrix gives
`dihedralComplement M j i = Monoid.alternatingProd (gen M j) (gen M i) (M i j - 1)`. -/
theorem dihedralComplement_symm_len (M : CoxeterMatrix B) (i j : B) :
    dihedralComplement M j i = Monoid.alternatingProd (gen M j) (gen M i) (M i j - 1) := by
  rw [dihedralComplement_def, M.symmetric j i]

/-- The diagonal dihedral complement `dihedralComplement M i i` equals `1`. -/
@[simp, grind =]
theorem dihedralComplement_self (M : CoxeterMatrix B) (i : B) :
    dihedralComplement M i i = 1 := by
  rw [dihedralComplement_def, M.diagonal, Nat.sub_self, Monoid.alternatingProd_zero]

/-- When `M i j = 0`, the dihedral complement `dihedralComplement M i j` equals `1`. -/
theorem dihedralComplement_of_eq_zero {M : CoxeterMatrix B} {i j : B} (h : M i j = 0) :
    dihedralComplement M i j = 1 := by
  rw [dihedralComplement_def, h, Monoid.alternatingProd_zero]

/-- Positive word length of the dihedral complement: `wordLen M (dihedralComplement M i j) =
M i j - 1`. -/
@[simp, grind =]
theorem wordLen_dihedralComplement (M : CoxeterMatrix B) (i j : B) :
    wordLen M (dihedralComplement M i j) = M i j - 1 := by
  rw [dihedralComplement_def, wordLen_alternatingProd_gen]

/-- Evaluating `ofWord M` on `Monoid.alternatingWord a b d` yields
`Monoid.alternatingProd (gen M a) (gen M b) d`. -/
theorem ofWord_monoid_alternatingWord (M : CoxeterMatrix B) (a b : B) (d : ℕ) :
    ofWord M (Monoid.alternatingWord a b d) =
      Monoid.alternatingProd (gen M a) (gen M b) d := by
  rw [← prod_map_gen, Monoid.map_alternatingWord, Monoid.prod_alternatingWord]

/-- Evaluating `ofWord M` on `CoxeterSystem.alternatingWord i j d` yields
`Monoid.alternatingProd (gen M i) (gen M j) d` when `d` is even and
`Monoid.alternatingProd (gen M j) (gen M i) d` when `d` is odd. -/
theorem ofWord_alternatingWord_eq_ite (M : CoxeterMatrix B) (i j : B) (d : ℕ) :
    ofWord M (CoxeterSystem.alternatingWord i j d) =
      if Even d then Monoid.alternatingProd (gen M i) (gen M j) d
      else Monoid.alternatingProd (gen M j) (gen M i) d := by
  rw [← prod_map_gen, prod_map_alternatingWord_eq_alternatingProd]

/-- Evaluating `ofWord M` on `CoxeterSystem.alternatingWord i j (M i j)` equals
`Monoid.alternatingProd (gen M i) (gen M j) (M i j)`. -/
theorem ofWord_alternatingWord_braid_eq (M : CoxeterMatrix B) (i j : B) :
    ofWord M (CoxeterSystem.alternatingWord i j (M i j)) =
      Monoid.alternatingProd (gen M i) (gen M j) (M i j) := by
  rw [ofWord_alternatingWord_eq_ite]
  split_ifs
  · rfl
  · exact (alternatingProd_gen_eq M i j).symm

/-- Reversing `Monoid.alternatingProd (gen M i) (gen M j) d` swaps `i` and `j` when `d` is even and
fixes the product when `d` is odd. -/
theorem reverseSymm_alternatingProd_gen (M : CoxeterMatrix B) (i j : B) (d : ℕ) :
    reverseSymm M (Monoid.alternatingProd (gen M i) (gen M j) d) =
      if Even d then Monoid.alternatingProd (gen M j) (gen M i) d
      else Monoid.alternatingProd (gen M i) (gen M j) d := by
  induction d generalizing i j with
  | zero => simp
  | succ d ih =>
    rw [Monoid.alternatingProd_succ, reverseSymm_mul, reverseSymm_gen, ih j i]
    by_cases hd : Even d
    · have hd' : ¬ Even (d + 1) := by simpa [Nat.even_add_one] using hd
      simp only [hd, hd', ↓reduceIte, ← Monoid.alternatingProd_succ,
        Monoid.alternatingProd_succ_right]
    · have hd' : Even (d + 1) := by simpa [Nat.even_add_one] using hd
      simp only [hd, hd', ↓reduceIte, Monoid.alternatingProd_succ_right]

/-- The homogeneous braid alternating product of length `M i j` is fixed by `reverseSymm M`. -/
@[simp, grind =]
theorem reverseSymm_alternatingProd_gen_braid (M : CoxeterMatrix B) (i j : B) :
    reverseSymm M (Monoid.alternatingProd (gen M i) (gen M j) (M i j)) =
      Monoid.alternatingProd (gen M i) (gen M j) (M i j) := by
  rw [reverseSymm_alternatingProd_gen]
  split_ifs
  · exact (alternatingProd_gen_eq M i j).symm
  · rfl

/-- Whenever `M i j ≠ 0`, multiplying `dihedralComplement M j i` on the left by `gen M i` produces
the homogeneous alternating product of length `M i j`. -/
theorem gen_mul_dihedralComplement_eq_alternatingProd {M : CoxeterMatrix B} {i j : B}
    (hm : M i j ≠ 0) :
    gen M i * dihedralComplement M j i =
      Monoid.alternatingProd (gen M i) (gen M j) (M i j) := by
  rw [dihedralComplement_symm_len, ← Monoid.alternatingProd_succ,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]

/-- Whenever `M i j ≠ 0`, `Monoid.alternatingProd (gen M i) (gen M j) (M i j)` also factors as
`gen M j * dihedralComplement M i j`. -/
theorem alternatingProd_eq_gen_mul_dihedralComplement_swap {M : CoxeterMatrix B} {i j : B}
    (hm : M i j ≠ 0) :
    Monoid.alternatingProd (gen M i) (gen M j) (M i j) =
      gen M j * dihedralComplement M i j := by
  rw [alternatingProd_gen_eq M i j, M.symmetric i j]
  exact (gen_mul_dihedralComplement_eq_alternatingProd (M.symmetric i j ▸ hm)).symm

/-- Homogeneous braid factorization in terms of dihedral complements: whenever `M i j ≠ 0`,
`gen M i * dihedralComplement M j i = gen M j * dihedralComplement M i j`. -/
theorem gen_mul_dihedralComplement_comm {M : CoxeterMatrix B} {i j : B} (hm : M i j ≠ 0) :
    gen M i * dihedralComplement M j i = gen M j * dihedralComplement M i j :=
  (gen_mul_dihedralComplement_eq_alternatingProd hm).trans
    (alternatingProd_eq_gen_mul_dihedralComplement_swap hm)

/-- Whenever `d ≤ M i j` or `M i j = 0`, the alternating product
`Monoid.alternatingProd (gen M i) (gen M j) d` belongs to `SimpleElements cs`. -/
theorem alternatingProd_gen_mem_simpleElements {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {i j : B} {d : ℕ} (hd : d ≤ M i j ∨ M i j = 0) :
    Monoid.alternatingProd (gen M i) (gen M j) d ∈ SimpleElements cs := by
  by_cases hn : Even d
  · have hword := ofWord_alternatingWord_eq_ite M i j d
    simp only [hn, ↓reduceIte] at hword
    rw [← hword, ofWord_mem_simpleElements_iff_isReduced]
    exact cs.isReduced_alternatingWord hd
  · have hword := ofWord_alternatingWord_eq_ite M j i d
    simp only [hn, ↓reduceIte] at hword
    rw [← hword, ofWord_mem_simpleElements_iff_isReduced]
    exact cs.isReduced_alternatingWord (by rwa [M.symmetric j i])

/-- Every dihedral complement `dihedralComplement M i j` belongs to `SimpleElements cs`. -/
theorem dihedralComplement_mem_simpleElements {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (i j : B) : dihedralComplement M i j ∈ SimpleElements cs := by
  rw [dihedralComplement_def]
  exact alternatingProd_gen_mem_simpleElements cs (Or.inl (Nat.sub_le _ _))

/-- If a simple element `z ∈ SimpleElements cs` is left-divisible by two distinct standard
generators `gen M i` and `gen M j` (`i ≠ j`), then `M i j ≠ 0`. -/
theorem ne_zero_of_mem_simpleElements_of_gen_leftDvd {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {z : ArtinMonoid M} (hz : z ∈ SimpleElements cs) {i j : B} (hij : i ≠ j)
    (hi : Monoid.LeftDvd (gen M i) z) (hj : Monoid.LeftDvd (gen M j) z) : M i j ≠ 0 := by
  let _ := hij
  obtain ⟨_, hpos, _, _, _⟩ := cs.exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair
    ((gen_leftDvd_iff_isLeftDescent hz i).mp hi) ((gen_leftDvd_iff_isLeftDescent hz j).mp hj)
  rw [cs.orderOf_simple_mul_simple] at hpos
  exact Nat.ne_of_gt hpos

/-- Tits' dihedral lemma in `SimpleElements cs`: if `z ∈ SimpleElements cs` is left-divisible by
`gen M i` and `gen M j` (`i ≠ j`), then `Monoid.alternatingProd (gen M i) (gen M j) (M i j)`
left-divides `z`. -/
theorem alternatingProd_gen_leftDvd_of_mem_simpleElements {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {z : ArtinMonoid M} (hz : z ∈ SimpleElements cs) {i j : B}
    (hij : i ≠ j) (hi : Monoid.LeftDvd (gen M i) z) (hj : Monoid.LeftDvd (gen M j) z) :
    Monoid.LeftDvd (Monoid.alternatingProd (gen M i) (gen M j) (M i j)) z := by
  let _ := hij
  obtain ⟨v, _, hw, _, hlen⟩ := cs.exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair
    ((gen_leftDvd_iff_isLeftDescent hz i).mp hi) ((gen_leftDvd_iff_isLeftDescent hz j).mp hj)
  rw [cs.orderOf_simple_mul_simple] at hw hlen
  have hred : cs.IsReduced (CoxeterSystem.alternatingWord i j (M i j)) :=
    cs.isReduced_alternatingWord (Or.inl le_rfl)
  have hadd : cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) * v) =
      cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j))) + cs.length v := by
    rw [← hw, hlen, hred.eq, CoxeterSystem.length_alternatingWord]
  refine ⟨simpleLift cs v, ?_⟩
  have hlift := simpleLift_mul_of_length_add hadd
  rwa [← hw, simpleLift_toCoxeterGroup_of_mem hz, simpleLift_wordProd_of_isReduced hred,
    ofWord_alternatingWord_braid_eq] at hlift

private lemma mem_pair_of_mem_alternatingWord {a b k : B} {d : ℕ}
    (hk : k ∈ Monoid.alternatingWord a b d) : k ∈ ({a, b} : Set B) := by
  induction d generalizing a b with
  | zero => simp at hk
  | succ d ih =>
    rcases List.mem_cons.mp hk with rfl | hk'
    · simp
    · simpa [Set.pair_comm] using ih hk'

/-- Parabolic right-ascent closure in `SimpleElements cs`: if `p * gen M a ∈ SimpleElements cs` and
`p * gen M b ∈ SimpleElements cs`, then
`p * Monoid.alternatingProd (gen M a) (gen M b) (M a b) ∈ SimpleElements cs`. -/
theorem mul_alternatingProd_gen_mem_simpleElements_of_mul_gen_mem {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {p : ArtinMonoid M} {a b : B}
    (hpa : p * gen M a ∈ SimpleElements cs) (hpb : p * gen M b ∈ SimpleElements cs) :
    p * Monoid.alternatingProd (gen M a) (gen M b) (M a b) ∈ SimpleElements cs := by
  have hp : p ∈ SimpleElements cs := mem_simpleElements_left_of_mul_mem hpa
  have hp_eq : simpleLift cs (toCoxeterGroup cs p) = p := simpleLift_toCoxeterGroup_of_mem hp
  have hna : ¬ cs.IsRightDescent (toCoxeterGroup cs p) a := by
    rwa [← simpleLift_mul_gen_mem_simpleElements_iff, hp_eq]
  have hnb : ¬ cs.IsRightDescent (toCoxeterGroup cs p) b := by
    rwa [← simpleLift_mul_gen_mem_simpleElements_iff, hp_eq]
  have hmin : cs.IsMinimalCosetRep ({a, b} : Set B) (toCoxeterGroup cs p) := by
    rw [cs.isMinimalCosetRep_iff]
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hib
    · exact hna
    · rwa [Set.mem_singleton_iff.mp hib]
  set r := Monoid.alternatingProd (gen M a) (gen M b) (M a b) with hr_def
  have hr_s : r ∈ SimpleElements cs := alternatingProd_gen_mem_simpleElements cs (Or.inl le_rfl)
  have hr_mem : toCoxeterGroup cs r ∈ cs.parabolic ({a, b} : Set B) := by
    rw [hr_def, ← ofWord_monoid_alternatingWord M a b, toCoxeterGroup_ofWord]
    exact cs.wordProd_mem_parabolic fun k hk ↦ mem_pair_of_mem_alternatingWord hk
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_mul, map_mul,
    cs.length_mul_of_isMinimalCosetRep hmin hr_mem,
    (mem_simpleElements_iff_wordLen_eq cs p).mp hp,
    (mem_simpleElements_iff_wordLen_eq cs r).mp hr_s]

end DihedralComplements

section BrieskornSaitoInduction

variable {B W : Type*} [Group W]

/-- Brieskorn–Saito's inductive divisibility property $(A_l)$ at length bound `l : ℕ`: for all
`i, j : B` and `u, v : ArtinMonoid M` with `wordLen M (gen M i * u) ≤ l` and
`gen M i * u = gen M j * v`, either `i = j ∧ u = v`, or `i ≠ j`, `M i j ≠ 0`, and there exists `w`
such that `u = dihedralComplement M j i * w` and `v = dihedralComplement M i j * w`. -/
def BrieskornSaitoProp (M : CoxeterMatrix B) (l : ℕ) : Prop :=
  ∀ (i j : B) (u v : ArtinMonoid M),
    wordLen M (gen M i * u) ≤ l → gen M i * u = gen M j * v →
      (i = j ∧ u = v) ∨
        (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : ArtinMonoid M,
          u = dihedralComplement M j i * w ∧ v = dihedralComplement M i j * w)

/-- Definitional expansion of Brieskorn–Saito's inductive property `BrieskornSaitoProp M l`. -/
@[simp, grind =]
theorem brieskornSaitoProp_iff (M : CoxeterMatrix B) (l : ℕ) :
    BrieskornSaitoProp M l ↔
      ∀ (i j : B) (u v : ArtinMonoid M),
        wordLen M (gen M i * u) ≤ l → gen M i * u = gen M j * v →
          (i = j ∧ u = v) ∨
            (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : ArtinMonoid M,
              u = dihedralComplement M j i * w ∧ v = dihedralComplement M i j * w) := Iff.rfl

/-- Every non-identity element `x ≠ 1` of `ArtinMonoid M` is left-divisible by at least one
standard generator `gen M a`. -/
theorem exists_gen_leftDvd_of_ne_one {M : CoxeterMatrix B} {x : ArtinMonoid M} (hx : x ≠ 1) :
    ∃ a : B, Monoid.LeftDvd (gen M a) x := by
  obtain ⟨ω, rfl⟩ := ofWord_surjective M x
  cases ω with
  | nil => exact False.elim (hx (ofWord_nil M))
  | cons a ω => exact ⟨a, ofWord M ω, ofWord_cons M a ω⟩

/-- Every non-identity element `x ≠ 1` of `ArtinMonoid M` is right-divisible by at least one
standard generator `gen M a`. -/
theorem exists_gen_rightDvd_of_ne_one {M : CoxeterMatrix B} {x : ArtinMonoid M} (hx : x ≠ 1) :
    ∃ a : B, Monoid.RightDvd x (gen M a) := by
  have hrev : reverseSymm M x ≠ 1 := fun h ↦
    hx (reverseSymm_injective M (h.trans (reverseSymm_one M).symm))
  obtain ⟨a, ha⟩ := exists_gen_leftDvd_of_ne_one hrev
  exact ⟨a, (leftDvd_reverseSymm_iff (x := gen M a) (y := x)).mp (by rwa [reverseSymm_gen])⟩

private theorem mul_left_cancel_of_brieskornSaitoProp {M : CoxeterMatrix B} {l : ℕ}
    (ih : ∀ l' < l, BrieskornSaitoProp M l')
    {x u v : ArtinMonoid M} (hlen : wordLen M (x * u) < l) (heq : x * u = x * v) : u = v := by
  obtain ⟨ω, rfl⟩ := ofWord_surjective M x
  induction ω generalizing u v with
  | nil => simpa using heq
  | cons i ω ihω =>
    rw [ofWord_cons, mul_assoc] at hlen
    rw [ofWord_cons, mul_assoc, mul_assoc] at heq
    rcases ih _ hlen i i (ofWord M ω * u) (ofWord M ω * v) le_rfl heq with ⟨_, huv⟩ | ⟨hne, _⟩
    · exact ihω (by rw [wordLen_mul, wordLen_gen] at hlen; omega) huv
    · exact False.elim (hne rfl)

private def HasCommonSimpleMultiple {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (y u₁ u₂ p : ArtinMonoid M) : Prop :=
  ∃ z' ∈ SimpleElements cs,
    Monoid.LeftDvd u₁ z' ∧ Monoid.LeftDvd u₂ z' ∧ Monoid.LeftDvd z' y ∧ p * z' ∈ SimpleElements cs

private theorem hasCommonSimpleMultiple_step {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {l : ℕ} (ih : ∀ l' < l, BrieskornSaitoProp M l') {n : ℕ}
    (ihn : ∀ m < n, ∀ {y u₁ u₂ p : ArtinMonoid M},
      wordLen M y = m → wordLen M y < l →
      u₁ ∈ SimpleElements cs → u₂ ∈ SimpleElements cs →
      Monoid.LeftDvd u₁ y → Monoid.LeftDvd u₂ y →
      p * u₁ ∈ SimpleElements cs → p * u₂ ∈ SimpleElements cs →
      HasCommonSimpleMultiple cs y u₁ u₂ p)
    {y u₁ u₂ p : ArtinMonoid M} (hy_n : wordLen M y = n) (hy_l : wordLen M y < l)
    (hu₁ : u₁ ∈ SimpleElements cs) (hu₂ : u₂ ∈ SimpleElements cs)
    (hd₁ : Monoid.LeftDvd u₁ y) (hd₂ : Monoid.LeftDvd u₂ y)
    (hpu₁ : p * u₁ ∈ SimpleElements cs) (hpu₂ : p * u₂ ∈ SimpleElements cs)
    {a : B} (ha₁ : Monoid.LeftDvd (gen M a) u₁) (ha₂ : Monoid.LeftDvd (gen M a) u₂) :
    HasCommonSimpleMultiple cs y u₁ u₂ p := by
  rcases ha₁ with ⟨u₁', rfl⟩; rcases ha₂ with ⟨u₂', rfl⟩
  rcases hd₁ with ⟨q₁, hq₁⟩; rcases hd₂ with ⟨q₂, hq₂⟩
  have hy_eq : y = gen M a * (u₁' * q₁) := by rw [hq₁, mul_assoc]
  have hq_eq : u₁' * q₁ = u₂' * q₂ :=
    mul_left_cancel_of_brieskornSaitoProp ih (x := gen M a) (by rwa [← hy_eq])
      (by rw [← mul_assoc, ← hq₁, hq₂, mul_assoc])
  have hy'_len : wordLen M (u₁' * q₁) < n := by
    have h1 := congrArg (wordLen M) hy_eq
    rw [wordLen_mul, wordLen_gen, hy_n] at h1; omega
  obtain ⟨z'', _, hd₁', hd₂', hdy', hpaz''⟩ :=
    ihn (wordLen M (u₁' * q₁)) hy'_len rfl (by omega)
      (mem_simpleElements_right_of_mul_mem hu₁) (mem_simpleElements_right_of_mul_mem hu₂)
      ⟨q₁, rfl⟩ ⟨q₂, hq_eq⟩ (by rwa [mul_assoc]) (by rwa [mul_assoc])
  rw [mul_assoc] at hpaz''
  exact ⟨gen M a * z'', mem_simpleElements_right_of_mul_mem hpaz'',
    hd₁'.mul_left (gen M a), hd₂'.mul_left (gen M a), hy_eq ▸ hdy'.mul_left (gen M a), hpaz''⟩

private theorem exists_simple_leftDvd_of_brieskornSaitoProp {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {l : ℕ} (ih : ∀ l' < l, BrieskornSaitoProp M l')
    {y u₁ u₂ p : ArtinMonoid M} (hy_l : wordLen M y < l)
    (hu₁ : u₁ ∈ SimpleElements cs) (hu₂ : u₂ ∈ SimpleElements cs)
    (hd₁ : Monoid.LeftDvd u₁ y) (hd₂ : Monoid.LeftDvd u₂ y)
    (hpu₁ : p * u₁ ∈ SimpleElements cs) (hpu₂ : p * u₂ ∈ SimpleElements cs) :
    HasCommonSimpleMultiple cs y u₁ u₂ p := by
  suffices hmain : ∀ n : ℕ, ∀ {y u₁ u₂ p : ArtinMonoid M},
      wordLen M y = n → wordLen M y < l →
      u₁ ∈ SimpleElements cs → u₂ ∈ SimpleElements cs →
      Monoid.LeftDvd u₁ y → Monoid.LeftDvd u₂ y →
      p * u₁ ∈ SimpleElements cs → p * u₂ ∈ SimpleElements cs →
      HasCommonSimpleMultiple cs y u₁ u₂ p from
    hmain (wordLen M y) rfl hy_l hu₁ hu₂ hd₁ hd₂ hpu₁ hpu₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro y u₁ u₂ p hy_n hy_l hu₁ hu₂ hd₁ hd₂ hpu₁ hpu₂
    by_cases hu₁1 : u₁ = 1
    · subst hu₁1; exact ⟨u₂, hu₂, Monoid.one_leftDvd u₂, Monoid.leftDvd_refl u₂, hd₂, hpu₂⟩
    · by_cases hu₂1 : u₂ = 1
      · subst hu₂1; exact ⟨u₁, hu₁, Monoid.leftDvd_refl u₁, Monoid.one_leftDvd u₁, hd₁, hpu₁⟩
      · obtain ⟨a, ha₁⟩ := exists_gen_leftDvd_of_ne_one hu₁1
        by_cases ha₂ : Monoid.LeftDvd (gen M a) u₂
        · exact hasCommonSimpleMultiple_step cs ih ihn hy_n hy_l hu₁ hu₂ hd₁ hd₂ hpu₁ hpu₂ ha₁ ha₂
        · obtain ⟨b, hb₂⟩ := exists_gen_leftDvd_of_ne_one hu₂1
          have hab : a ≠ b := fun h ↦ ha₂ (h ▸ hb₂)
          rcases Monoid.leftDvd_trans ha₁ hd₁ with ⟨qa, hqa⟩
          rcases Monoid.leftDvd_trans hb₂ hd₂ with ⟨qb, hqb⟩
          rcases ih (wordLen M y) hy_l a b qa qb (by rw [← hqa]) (hqa.symm.trans hqb) with
            ⟨heq, _⟩ | ⟨_, hm, w, hwa, _⟩
          · exact False.elim (hab heq)
          · set rab := Monoid.alternatingProd (gen M a) (gen M b) (M a b)
            have hra : rab = gen M a * dihedralComplement M b a :=
              (gen_mul_dihedralComplement_eq_alternatingProd hm).symm
            have hrb : rab = gen M b * dihedralComplement M a b :=
              alternatingProd_eq_gen_mul_dihedralComplement_swap hm
            have hry : Monoid.LeftDvd rab y := ⟨w, by rw [hqa, hwa, hra, mul_assoc]⟩
            have hrs : rab ∈ SimpleElements cs :=
              alternatingProd_gen_mem_simpleElements cs (Or.inl le_rfl)
            have hpas : p * gen M a ∈ SimpleElements cs := by
              rcases ha₁ with ⟨u₁', rfl⟩; rw [← mul_assoc] at hpu₁
              exact mem_simpleElements_left_of_mul_mem hpu₁
            have hpbs : p * gen M b ∈ SimpleElements cs := by
              rcases hb₂ with ⟨u₂', rfl⟩; rw [← mul_assoc] at hpu₂
              exact mem_simpleElements_left_of_mul_mem hpu₂
            have hprs : p * rab ∈ SimpleElements cs :=
              mul_alternatingProd_gen_mem_simpleElements_of_mul_gen_mem cs hpas hpbs
            obtain ⟨v₁, hv₁_s, hu₁_v₁, hr_v₁, hv₁_y, hpv₁⟩ :=
              hasCommonSimpleMultiple_step cs ih ihn hy_n hy_l hu₁ hrs hd₁ hry hpu₁ hprs
                ha₁ ⟨dihedralComplement M b a, hra⟩
            have hb_v₁ : Monoid.LeftDvd (gen M b) v₁ :=
              Monoid.leftDvd_trans ⟨dihedralComplement M a b, hrb⟩ hr_v₁
            obtain ⟨z', hz'_s, hv₁_z', hu₂_z', hz'_y, hpz'⟩ :=
              hasCommonSimpleMultiple_step cs ih ihn hy_n hy_l hv₁_s hu₂ hv₁_y hd₂ hpv₁ hpu₂
                hb_v₁ hb₂
            exact ⟨z', hz'_s, Monoid.leftDvd_trans hu₁_v₁ hv₁_z', hu₂_z', hz'_y, hpz'⟩

private lemma cancel_gen_mul_of_eq_mem_simpleElements {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {z x y : ArtinMonoid M} {i : B}
    (hz : z ∈ SimpleElements cs) (hx : z = gen M i * x) (hy : z = gen M i * y) : x = y :=
  mul_left_cancel_of_mem_simpleElements (gen M i)
    (mem_simpleElements_right_of_mul_mem (hx ▸ hz))
    (mem_simpleElements_right_of_mul_mem (hy ▸ hz))
    (hx.symm.trans hy)

private theorem brieskornSaito_dihedral_step {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {l : ℕ} (ih : ∀ l' < l, BrieskornSaitoProp M l')
    {i j k : B} {u y v w₁ w₂ : ArtinMonoid M}
    (hy_l : wordLen M y < l) (hm_ik : M i k ≠ 0) (hm_kj : M k j ≠ 0)
    (hu_eq : u = dihedralComplement M k i * w₁)
    (hy_eq₁ : y = dihedralComplement M i k * w₁)
    (hy_eq₂ : y = dihedralComplement M j k * w₂)
    (hv_eq : v = dihedralComplement M k j * w₂) :
    (i = j ∧ u = v) ∨
      (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : ArtinMonoid M,
        u = dihedralComplement M j i * w ∧ v = dihedralComplement M i j * w) := by
  by_cases hij : i = j
  · subst hij
    have hw_eq : w₁ = w₂ :=
      mul_left_cancel_of_brieskornSaitoProp ih (x := dihedralComplement M i k)
        (by rwa [← hy_eq₁]) (hy_eq₁.symm.trans hy_eq₂)
    exact Or.inl ⟨rfl, by rw [hu_eq, hv_eq, hw_eq]⟩
  · right
    set u₁ := dihedralComplement M i k
    set u₂ := dihedralComplement M j k
    have hku₁ : gen M k * u₁ = Monoid.alternatingProd (gen M k) (gen M i) (M k i) :=
      gen_mul_dihedralComplement_eq_alternatingProd (M.symmetric i k ▸ hm_ik)
    have hku₂ : gen M k * u₂ = Monoid.alternatingProd (gen M k) (gen M j) (M k j) :=
      gen_mul_dihedralComplement_eq_alternatingProd hm_kj
    have hku₁_s : gen M k * u₁ ∈ SimpleElements cs :=
      hku₁ ▸ alternatingProd_gen_mem_simpleElements cs (Or.inl le_rfl)
    have hku₂_s : gen M k * u₂ ∈ SimpleElements cs :=
      hku₂ ▸ alternatingProd_gen_mem_simpleElements cs (Or.inl le_rfl)
    obtain ⟨z', _, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨d, hd⟩, hkz'_s⟩ :=
      exists_simple_leftDvd_of_brieskornSaitoProp cs ih hy_l
        (dihedralComplement_mem_simpleElements cs i k)
        (dihedralComplement_mem_simpleElements cs j k)
        ⟨w₁, hy_eq₁⟩ ⟨w₂, hy_eq₂⟩ hku₁_s hku₂_s
    have hw₁_eq : w₁ = q₁ * d :=
      mul_left_cancel_of_brieskornSaitoProp ih (x := u₁) (by rwa [← hy_eq₁])
        (by rw [← hy_eq₁, hd, hq₁, mul_assoc])
    have hw₂_eq : w₂ = q₂ * d :=
      mul_left_cancel_of_brieskornSaitoProp ih (x := u₂) (by rwa [← hy_eq₂])
        (by rw [← hy_eq₂, hd, hq₂, mul_assoc])
    have hi_z : gen M k * z' = gen M i * (dihedralComplement M k i * q₁) := by
      rw [hq₁, ← mul_assoc, hku₁,
        alternatingProd_eq_gen_mul_dihedralComplement_swap (M.symmetric i k ▸ hm_ik), mul_assoc]
    have hj_z : gen M k * z' = gen M j * (dihedralComplement M k j * q₂) := by
      rw [hq₂, ← mul_assoc, hku₂,
        alternatingProd_eq_gen_mul_dihedralComplement_swap hm_kj, mul_assoc]
    have hm_ij : M i j ≠ 0 := ne_zero_of_mem_simpleElements_of_gen_leftDvd cs hkz'_s hij
      ⟨_, hi_z⟩ ⟨_, hj_z⟩
    obtain ⟨q, hq⟩ := alternatingProd_gen_leftDvd_of_mem_simpleElements cs hkz'_s hij
      ⟨_, hi_z⟩ ⟨_, hj_z⟩
    have hq₁_eq : dihedralComplement M k i * q₁ = dihedralComplement M j i * q :=
      cancel_gen_mul_of_eq_mem_simpleElements cs hkz'_s hi_z
        (by rw [hq, ← gen_mul_dihedralComplement_eq_alternatingProd hm_ij, mul_assoc])
    have hq₂_eq : dihedralComplement M k j * q₂ = dihedralComplement M i j * q :=
      cancel_gen_mul_of_eq_mem_simpleElements cs hkz'_s hj_z
        (by rw [hq, alternatingProd_eq_gen_mul_dihedralComplement_swap hm_ij, mul_assoc])
    exact ⟨hij, hm_ij, q * d,
      by rw [hu_eq, hw₁_eq, ← mul_assoc, hq₁_eq, mul_assoc],
      by rw [hv_eq, hw₂_eq, ← mul_assoc, hq₂_eq, mul_assoc]⟩

private theorem isBraidMove_cases_cons {M : CoxeterMatrix B} {k j : B} {η₀ v₀ : List B}
    (hs : CoxeterSystem.IsBraidMove M (k :: η₀) (j :: v₀)) :
    (k = j ∧ ofWord M η₀ = ofWord M v₀) ∨
      (k ≠ j ∧ M k j ≠ 0 ∧ ∃ w₂ : ArtinMonoid M,
        ofWord M η₀ = dihedralComplement M j k * w₂ ∧
        ofWord M v₀ = dihedralComplement M k j * w₂) := by
  generalize h₁ : (k :: η₀ : List B) = ω₁ at hs
  generalize h₂ : (j :: v₀ : List B) = ω₂ at hs
  cases hs with
  | mk pre suf a b =>
    cases pre with
    | cons c pre' =>
      simp only [List.cons_append, List.cons.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, ofWord_eq_iff.mpr
        (CoxeterSystem.BraidEquivalent.of_isBraidMove (.mk pre' suf a b))⟩
    | nil =>
      simp only [List.nil_append, CoxeterSystem.braidWord, M.symmetric b a] at h₁ h₂
      by_cases hab : a = b
      · subst hab
        simp only [M.diagonal, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord,
          Even.zero, ↓reduceIte, List.singleton_append, List.cons.injEq] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl⟩
      · by_cases hm : M a b = 0
        · simp only [hm, CoxeterSystem.alternatingWord, List.nil_append] at h₁ h₂
          rcases List.cons.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩
          exact Or.inl ⟨rfl, rfl⟩
        · have hm1 : M a b - 1 + 1 = M a b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
          have h_alt : ∀ c d : B, Monoid.alternatingWord c d (M a b) =
              c :: Monoid.alternatingWord d c (M a b - 1) := fun c d ↦ by rw [← hm1]; rfl
          rw [coxeter_alternatingWord_eq_monoid_alternatingWord] at h₁ h₂
          by_cases he : Even (M a b)
          · simp only [he, ↓reduceIte, h_alt, List.cons_append, List.cons.injEq] at h₁ h₂
            rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
            refine Or.inr ⟨hab, hm, ofWord M suf, ?_, ?_⟩
            · rw [ofWord_append, ofWord_monoid_alternatingWord, ← dihedralComplement_symm_len]
            · rw [ofWord_append, ofWord_monoid_alternatingWord, ← dihedralComplement_def]
          · simp only [he, ↓reduceIte, h_alt, List.cons_append, List.cons.injEq] at h₁ h₂
            rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
            have hm_kj : M k j ≠ 0 := by rwa [M.symmetric k j]
            refine Or.inr ⟨Ne.symm hab, hm_kj, ofWord M suf, ?_, ?_⟩
            · rw [ofWord_append, ofWord_monoid_alternatingWord, ← dihedralComplement_def]
            · rw [ofWord_append, ofWord_monoid_alternatingWord, M.symmetric j k,
                ← dihedralComplement_def]

private theorem brieskornSaitoProp_of_braidEquivalent {M : CoxeterMatrix B} {l : ℕ}
    (ih : ∀ l' < l, BrieskornSaitoProp M l')
    {ω₁ ω₂ : List B} (hbr : CoxeterSystem.BraidEquivalent M ω₁ ω₂) :
    ∀ {i j : B} {u₀ v₀ : List B}, ω₁ = i :: u₀ → ω₂ = j :: v₀ → (i :: u₀).length ≤ l →
      (i = j ∧ ofWord M u₀ = ofWord M v₀) ∨
        (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : ArtinMonoid M,
          ofWord M u₀ = dihedralComplement M j i * w ∧
          ofWord M v₀ = dihedralComplement M i j * w) := by
  have hrt : Relation.ReflTransGen (CoxeterSystem.IsBraidMove M) ω₁ ω₂ :=
    hbr.induction_on (fun hm ↦ .single hm) (fun _ ↦ .refl)
      (fun h ↦ by
        induction h with
        | refl => exact .refl
        | tail _ hs ih_s => exact ih_s.head hs.symm)
      (fun h₁ h₂ ↦ h₁.trans h₂)
  clear hbr
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro i j u₀ v₀ h₁ h₂ _
    rcases List.cons.inj (h₁.symm.trans h₂) with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  | @head a c hs _ ih_rt =>
    intro i j u₀ v₀ h₁ h₂ hlen₁
    cases c with
    | nil =>
      have hlen_eq := hs.length_eq
      rw [h₁] at hlen_eq; simp at hlen_eq
    | cons k η₀ =>
      have hlen₂ : (k :: η₀).length ≤ l := by rw [← hs.length_eq, h₁]; exact hlen₁
      have hstep₁₂ : CoxeterSystem.IsBraidMove M (i :: u₀) (k :: η₀) := h₁ ▸ hs
      have hstep₂₃ := ih_rt rfl h₂ hlen₂
      have hy_l : wordLen M (ofWord M η₀) < l := by
        rw [wordLen_ofWord]; simp only [List.length_cons] at hlen₂; omega
      rcases isBraidMove_cases_cons hstep₁₂ with ⟨rfl, huη⟩ | ⟨hik, hm_ik, w₁, hu_eq, hη_eq⟩
      · rcases hstep₂₃ with ⟨rfl, hηv⟩ | ⟨hkj, hm_kj, w, hηw, hvw⟩
        · exact Or.inl ⟨rfl, huη.trans hηv⟩
        · exact Or.inr ⟨hkj, hm_kj, w, huη.trans hηw, hvw⟩
      · rcases hstep₂₃ with ⟨rfl, hηv⟩ | ⟨hkj, hm_kj, w₂, hη_eq₂, hv_eq⟩
        · exact Or.inr ⟨hik, hm_ik, w₁, hu_eq, hηv.symm.trans hη_eq⟩
        · exact brieskornSaito_dihedral_step M.toCoxeterSystem ih hy_l hm_ik hm_kj
            hu_eq hη_eq hη_eq₂ hv_eq

/-- Brieskorn–Saito's inductive property `BrieskornSaitoProp M l` holds unconditionally for every
length bound `l : ℕ`. -/
theorem brieskornSaitoProp (M : CoxeterMatrix B) (l : ℕ) : BrieskornSaitoProp M l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro i j u v hlen heq
    obtain ⟨u₀, rfl⟩ := ofWord_surjective M u
    obtain ⟨v₀, rfl⟩ := ofWord_surjective M v
    have hb : CoxeterSystem.BraidEquivalent M (i :: u₀) (j :: v₀) := by
      rw [← ofWord_eq_iff, ofWord_cons, ofWord_cons]; exact heq
    have hlen_w : (i :: u₀).length ≤ l := by simpa only [← ofWord_cons, wordLen_ofWord] using hlen
    exact brieskornSaitoProp_of_braidEquivalent ih hb rfl rfl hlen_w

/-- Brieskorn–Saito divisibility relation: whenever `gen M i * u = gen M j * v` in `ArtinMonoid M`,
either `i = j` and `u = v`, or `i ≠ j`, `M i j ≠ 0`, and there exists `w : ArtinMonoid M` such that
`u = dihedralComplement M j i * w` and `v = dihedralComplement M i j * w`. -/
theorem brieskornSaito {M : CoxeterMatrix B} {i j : B} {u v : ArtinMonoid M}
    (h : gen M i * u = gen M j * v) :
    (i = j ∧ u = v) ∨
      (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : ArtinMonoid M,
        u = dihedralComplement M j i * w ∧ v = dihedralComplement M i j * w) :=
  brieskornSaitoProp M (wordLen M (gen M i * u)) i j u v le_rfl h

end BrieskornSaitoInduction

section CancellativityAndAlternatingDivisibility

variable {B : Type*}

/-- If distinct standard generators `gen M i` and `gen M j` (`i ≠ j`) both left-divide `x` in
`ArtinMonoid M`, then `M i j ≠ 0`. -/
theorem ne_zero_of_gen_leftDvd {M : CoxeterMatrix B} {i j : B} {x : ArtinMonoid M}
    (hij : i ≠ j) (hi : Monoid.LeftDvd (gen M i) x) (hj : Monoid.LeftDvd (gen M j) x) :
    M i j ≠ 0 := by
  rcases hi with ⟨u, rfl⟩; rcases hj with ⟨v, hv⟩
  rcases brieskornSaito hv with ⟨heq, _⟩ | ⟨_, hm, _⟩
  · exact False.elim (hij heq)
  · exact hm

/-- If distinct standard generators `gen M i` and `gen M j` (`i ≠ j`) both left-divide `x` in
`ArtinMonoid M`, then `Monoid.alternatingProd (gen M i) (gen M j) (M i j)` left-divides `x`. -/
theorem leftDvd_alternatingProd_gen_of_leftDvd {M : CoxeterMatrix B} {i j : B} {x : ArtinMonoid M}
    (hij : i ≠ j) (hi : Monoid.LeftDvd (gen M i) x) (hj : Monoid.LeftDvd (gen M j) x) :
    Monoid.LeftDvd (Monoid.alternatingProd (gen M i) (gen M j) (M i j)) x := by
  rcases hi with ⟨u, rfl⟩; rcases hj with ⟨v, hv⟩
  rcases brieskornSaito hv with ⟨heq, _⟩ | ⟨_, hm, w, rfl, _⟩
  · exact False.elim (hij heq)
  · exact ⟨w, by rw [← mul_assoc, gen_mul_dihedralComplement_eq_alternatingProd hm]⟩

/-- If distinct standard generators `gen M i` and `gen M j` (`i ≠ j`) both right-divide `x` in
`ArtinMonoid M`, then `M i j ≠ 0`. -/
theorem ne_zero_of_gen_rightDvd {M : CoxeterMatrix B} {i j : B} {x : ArtinMonoid M}
    (hij : i ≠ j) (hi : Monoid.RightDvd x (gen M i)) (hj : Monoid.RightDvd x (gen M j)) :
    M i j ≠ 0 :=
  ne_zero_of_gen_leftDvd hij
    (by rwa [← reverseSymm_gen M i, leftDvd_reverseSymm_iff])
    (by rwa [← reverseSymm_gen M j, leftDvd_reverseSymm_iff])

/-- If distinct standard generators `gen M i` and `gen M j` (`i ≠ j`) both right-divide `x` in
`ArtinMonoid M`, then `Monoid.alternatingProd (gen M i) (gen M j) (M i j)` right-divides `x`. -/
theorem rightDvd_alternatingProd_gen_of_rightDvd {M : CoxeterMatrix B} {i j : B} {x : ArtinMonoid M}
    (hij : i ≠ j) (hi : Monoid.RightDvd x (gen M i)) (hj : Monoid.RightDvd x (gen M j)) :
    Monoid.RightDvd x (Monoid.alternatingProd (gen M i) (gen M j) (M i j)) := by
  rw [← leftDvd_reverseSymm_iff, reverseSymm_alternatingProd_gen_braid]
  exact leftDvd_alternatingProd_gen_of_leftDvd hij
    (by rwa [← reverseSymm_gen M i, leftDvd_reverseSymm_iff])
    (by rwa [← reverseSymm_gen M j, leftDvd_reverseSymm_iff])

/-- Left cancellativity of the Artin–Tits positive braid monoid `ArtinMonoid M`. -/
instance instIsLeftCancelMul (M : CoxeterMatrix B) : IsLeftCancelMul (ArtinMonoid M) where
  mul_left_cancel x u _ heq :=
    mul_left_cancel_of_brieskornSaitoProp (l := wordLen M (x * u) + 1)
      (fun l' _ ↦ brieskornSaitoProp M l') (Nat.lt_succ_self _) heq

/-- Right cancellativity of the Artin–Tits positive braid monoid `ArtinMonoid M`, deduced from left
cancellativity via word reversal `reverseSymm M`. -/
instance instIsRightCancelMul (M : CoxeterMatrix B) : IsRightCancelMul (ArtinMonoid M) where
  mul_right_cancel x u v heq := by
    apply reverseSymm_injective M
    apply mul_left_cancel (a := reverseSymm M x)
    rw [← reverseSymm_mul u x, ← reverseSymm_mul v x]
    exact congrArg (reverseSymm M) heq

/-- Two-sided cancellativity of the Artin–Tits positive braid monoid `ArtinMonoid M`. -/
instance instIsCancelMul (M : CoxeterMatrix B) : IsCancelMul (ArtinMonoid M) where

/-- Cancel-monoid structure on the Artin–Tits positive braid monoid `ArtinMonoid M`. -/
instance instCancelMonoid (M : CoxeterMatrix B) : CancelMonoid (ArtinMonoid M) :=
  { instMonoid M, instIsCancelMul M with }

end CancellativityAndAlternatingDivisibility

section ConditionalLcmAndBinaryGcd

variable {B W : Type*} [Group W]

/-- Left multiplication by `a` preserves right least common multiples in `ArtinMonoid M`. -/
theorem isRightLcm_mul_left_same {M : CoxeterMatrix B} (a u v m : ArtinMonoid M)
    (h : Monoid.IsRightLcm u v m) : Monoid.IsRightLcm (a * u) (a * v) (a * m) := by
  refine ⟨h.1.mul_left a, h.2.1.mul_left a, fun z hauz havz ↦ ?_⟩
  rcases Monoid.leftDvd_trans (Monoid.leftDvd_mul_right a u) hauz with ⟨z', rfl⟩
  exact (h.2.2 z' ((Monoid.leftDvd_mul_left_iff a u z').mp hauz)
    ((Monoid.leftDvd_mul_left_iff a v z').mp havz)).mul_left a

private theorem hasRightLcm_step_of_leftDvd {M : CoxeterMatrix B} {n : ℕ}
    (ihn : ∀ k < n, ∀ {z x y : ArtinMonoid M},
      wordLen M z = k → Monoid.LeftDvd x z → Monoid.LeftDvd y z → Monoid.HasRightLcm x y)
    {z x y : ArtinMonoid M} (hz : wordLen M z = n)
    (hxz : Monoid.LeftDvd x z) (hyz : Monoid.LeftDvd y z)
    {i : B} (hix : Monoid.LeftDvd (gen M i) x) (hiy : Monoid.LeftDvd (gen M i) y) :
    Monoid.HasRightLcm x y := by
  rcases hix with ⟨x', rfl⟩; rcases hiy with ⟨y', rfl⟩
  rcases Monoid.leftDvd_trans (Monoid.leftDvd_mul_right (gen M i) x') hxz with ⟨z', rfl⟩
  have hlen : wordLen M z' < n := by rw [← hz, wordLen_mul, wordLen_gen]; omega
  obtain ⟨m', hm'⟩ := ihn (wordLen M z') hlen rfl
    ((Monoid.leftDvd_mul_left_iff (gen M i) x' z').mp hxz)
    ((Monoid.leftDvd_mul_left_iff (gen M i) y' z').mp hyz)
  exact ⟨gen M i * m', isRightLcm_mul_left_same (gen M i) x' y' m' hm'⟩

/-- Any two elements `x, y : ArtinMonoid M` admitting a common right multiple `z` possess a right
least common multiple in `ArtinMonoid M`. -/
theorem hasRightLcm_of_leftDvd {M : CoxeterMatrix B} {x y z : ArtinMonoid M}
    (hxz : Monoid.LeftDvd x z) (hyz : Monoid.LeftDvd y z) : Monoid.HasRightLcm x y := by
  suffices hmain : ∀ n : ℕ, ∀ {z x y : ArtinMonoid M},
      wordLen M z = n → Monoid.LeftDvd x z → Monoid.LeftDvd y z → Monoid.HasRightLcm x y from
    hmain (wordLen M z) rfl hxz hyz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro z x y hz hxz hyz
    by_cases hx1 : x = 1
    · subst hx1; exact ⟨y, Monoid.one_leftDvd y, Monoid.leftDvd_refl y, fun _ _ hy ↦ hy⟩
    · by_cases hy1 : y = 1
      · subst hy1; exact ⟨x, Monoid.leftDvd_refl x, Monoid.one_leftDvd x, fun _ hx _ ↦ hx⟩
      · obtain ⟨i, hix⟩ := exists_gen_leftDvd_of_ne_one hx1
        by_cases hiy : Monoid.LeftDvd (gen M i) y
        · exact hasRightLcm_step_of_leftDvd ihn hz hxz hyz hix hiy
        · obtain ⟨j, hjy⟩ := exists_gen_leftDvd_of_ne_one hy1
          have hij : i ≠ j := fun h ↦ hiy (h ▸ hjy)
          have hiz : Monoid.LeftDvd (gen M i) z := Monoid.leftDvd_trans hix hxz
          have hjz : Monoid.LeftDvd (gen M j) z := Monoid.leftDvd_trans hjy hyz
          have hm_ij : M i j ≠ 0 := ne_zero_of_gen_leftDvd hij hiz hjz
          set rij := Monoid.alternatingProd (gen M i) (gen M j) (M i j)
          have hrz : Monoid.LeftDvd rij z := leftDvd_alternatingProd_gen_of_leftDvd hij hiz hjz
          have hri : Monoid.LeftDvd (gen M i) rij :=
            ⟨dihedralComplement M j i, (gen_mul_dihedralComplement_eq_alternatingProd hm_ij).symm⟩
          have hrj : Monoid.LeftDvd (gen M j) rij :=
            ⟨dihedralComplement M i j, alternatingProd_eq_gen_mul_dihedralComplement_swap hm_ij⟩
          obtain ⟨v₁, hv₁⟩ := hasRightLcm_step_of_leftDvd ihn hz hxz hrz hix hri
          obtain ⟨m, hm⟩ := hasRightLcm_step_of_leftDvd ihn hz
            (hv₁.2.2 z hxz hrz) hyz (Monoid.leftDvd_trans hrj hv₁.2.1) hjy
          refine ⟨m, Monoid.leftDvd_trans hv₁.1 hm.1, hm.2.1, fun z₀ hxz₀ hyz₀ ↦ ?_⟩
          exact hm.2.2 z₀ (hv₁.2.2 z₀ hxz₀ (leftDvd_alternatingProd_gen_of_leftDvd hij
            (Monoid.leftDvd_trans hix hxz₀) (Monoid.leftDvd_trans hjy hyz₀))) hyz₀

/-- Conditional right LCM theorem: `x, y : ArtinMonoid M` admit a right least common multiple if and
only if they possess a common right multiple. -/
theorem hasRightLcm_iff_exists_common_right_multiple {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    Monoid.HasRightLcm x y ↔ ∃ z : ArtinMonoid M, Monoid.LeftDvd x z ∧ Monoid.LeftDvd y z :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.1, hm.2.1⟩, fun ⟨_, hxz, hyz⟩ ↦ hasRightLcm_of_leftDvd hxz hyz⟩

/-- Word reversal exchanges `Monoid.IsLeftLcm` and `Monoid.IsRightLcm` on `ArtinMonoid M`. -/
@[grind =]
theorem isLeftLcm_reverseSymm_iff {M : CoxeterMatrix B} {x y m : ArtinMonoid M} :
    Monoid.IsLeftLcm (reverseSymm M x) (reverseSymm M y) (reverseSymm M m) ↔
      Monoid.IsRightLcm x y m := by
  simp only [Monoid.isLeftLcm_iff, Monoid.isRightLcm_iff, rightDvd_reverseSymm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z hx hy ↦ ?_, fun h z hx hy ↦ ?_⟩
  · exact rightDvd_reverseSymm_iff.mp (h (reverseSymm M z)
      (rightDvd_reverseSymm_iff.mpr hx) (rightDvd_reverseSymm_iff.mpr hy))
  · rw [← reverseSymm_reverseSymm z, rightDvd_reverseSymm_iff] at hx hy ⊢
    exact h (reverseSymm M z) hx hy

/-- Any two elements `x, y : ArtinMonoid M` admitting a common left multiple `z` possess a left
least common multiple in `ArtinMonoid M`. -/
theorem hasLeftLcm_of_rightDvd {M : CoxeterMatrix B} {x y z : ArtinMonoid M}
    (hzx : Monoid.RightDvd z x) (hzy : Monoid.RightDvd z y) : Monoid.HasLeftLcm x y := by
  obtain ⟨m, hm⟩ := hasRightLcm_of_leftDvd
    (leftDvd_reverseSymm_iff.mpr hzx) (leftDvd_reverseSymm_iff.mpr hzy)
  refine ⟨reverseSymm M m, ?_⟩
  rwa [← reverseSymm_reverseSymm x, ← reverseSymm_reverseSymm y, isLeftLcm_reverseSymm_iff]

/-- Conditional left LCM theorem: `x, y : ArtinMonoid M` admit a left least common multiple if and
only if they possess a common left multiple. -/
theorem hasLeftLcm_iff_exists_common_left_multiple {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    Monoid.HasLeftLcm x y ↔ ∃ z : ArtinMonoid M, Monoid.RightDvd z x ∧ Monoid.RightDvd z y :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.1, hm.2.1⟩, fun ⟨_, hzx, hzy⟩ ↦ hasLeftLcm_of_rightDvd hzx hzy⟩

/-- Unconditional binary left GCDs: every pair `x, y : ArtinMonoid M` admits a left greatest common
divisor in `ArtinMonoid M`. -/
theorem hasLeftGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) : Monoid.HasLeftGcd x y := by
  suffices hmain : ∀ n : ℕ, ∀ {x y : ArtinMonoid M},
      wordLen M x = n → Monoid.HasLeftGcd x y from hmain (wordLen M x) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro x y hx
    by_cases hcom : ∃ i : B, Monoid.LeftDvd (gen M i) x ∧ Monoid.LeftDvd (gen M i) y
    · rcases hcom with ⟨i, ⟨x', rfl⟩, ⟨y', rfl⟩⟩
      have hlen : wordLen M x' < n := by rw [← hx, wordLen_mul, wordLen_gen]; omega
      obtain ⟨d', hd'⟩ := ihn (wordLen M x') hlen rfl (y := y')
      refine ⟨gen M i * d', hd'.1.mul_left (gen M i), hd'.2.1.mul_left (gen M i),
        fun z hzx hzy ↦ ?_⟩
      obtain ⟨m, hm⟩ := hasRightLcm_of_leftDvd (Monoid.leftDvd_mul_right (gen M i) x') hzx
      have hmx := hm.2.2 _ (Monoid.leftDvd_mul_right (gen M i) x') hzx
      have hmy := hm.2.2 _ (Monoid.leftDvd_mul_right (gen M i) y') hzy
      rcases hm.1 with ⟨m', rfl⟩
      exact Monoid.leftDvd_trans hm.2.1 ((hd'.2.2 m'
        ((Monoid.leftDvd_mul_left_iff (gen M i) m' x').mp hmx)
        ((Monoid.leftDvd_mul_left_iff (gen M i) m' y').mp hmy)).mul_left (gen M i))
    · refine ⟨1, Monoid.one_leftDvd x, Monoid.one_leftDvd y, fun z hzx hzy ↦ ?_⟩
      by_cases hz1 : z = 1
      · subst hz1; exact Monoid.leftDvd_refl 1
      · obtain ⟨i, hiz⟩ := exists_gen_leftDvd_of_ne_one hz1
        exact False.elim (hcom ⟨i, Monoid.leftDvd_trans hiz hzx, Monoid.leftDvd_trans hiz hzy⟩)

/-- Word reversal exchanges `Monoid.IsRightGcd` and `Monoid.IsLeftGcd` on `ArtinMonoid M`. -/
@[grind =]
theorem isRightGcd_reverseSymm_iff {M : CoxeterMatrix B} {x y d : ArtinMonoid M} :
    Monoid.IsRightGcd (reverseSymm M x) (reverseSymm M y) (reverseSymm M d) ↔
      Monoid.IsLeftGcd x y d := by
  simp only [Monoid.isRightGcd_iff, Monoid.isLeftGcd_iff, rightDvd_reverseSymm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z hx hy ↦ ?_, fun h z hx hy ↦ ?_⟩
  · exact rightDvd_reverseSymm_iff.mp (h (reverseSymm M z)
      (rightDvd_reverseSymm_iff.mpr hx) (rightDvd_reverseSymm_iff.mpr hy))
  · rw [← reverseSymm_reverseSymm z, rightDvd_reverseSymm_iff] at hx hy ⊢
    exact h (reverseSymm M z) hx hy

/-- Unconditional binary right GCDs: every pair `x, y : ArtinMonoid M` admits a right greatest
common divisor in `ArtinMonoid M`. -/
theorem hasRightGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) : Monoid.HasRightGcd x y := by
  obtain ⟨d, hd⟩ := hasLeftGcd (reverseSymm M x) (reverseSymm M y)
  refine ⟨reverseSymm M d, ?_⟩
  rwa [← reverseSymm_reverseSymm x, ← reverseSymm_reverseSymm y, isRightGcd_reverseSymm_iff]

/-- `Monoid.leftGcd x y` is a left greatest common divisor of `x` and `y` in `ArtinMonoid M`. -/
theorem isLeftGcd_leftGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    Monoid.IsLeftGcd x y (Monoid.leftGcd x y) :=
  (hasLeftGcd x y).isLeftGcd_leftGcd

/-- `Monoid.rightGcd x y` is a right greatest common divisor of `x` and `y` in `ArtinMonoid M`. -/
theorem isRightGcd_rightGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    Monoid.IsRightGcd x y (Monoid.rightGcd x y) :=
  (hasRightGcd x y).isRightGcd_rightGcd

/-- Every pair `x, y : ArtinMonoid M` admits a unique left greatest common divisor. -/
theorem existsUnique_isLeftGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    ∃! d : ArtinMonoid M, Monoid.IsLeftGcd x y d :=
  ⟨Monoid.leftGcd x y, isLeftGcd_leftGcd x y,
    fun _ hd ↦ (hd.leftGcd_eq (hasNoNontrivialUnit M)).symm⟩

/-- Every pair `x, y : ArtinMonoid M` admits a unique right greatest common divisor. -/
theorem existsUnique_isRightGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    ∃! d : ArtinMonoid M, Monoid.IsRightGcd x y d :=
  ⟨Monoid.rightGcd x y, isRightGcd_rightGcd x y,
    fun _ hd ↦ (hd.rightGcd_eq (hasNoNontrivialUnit M)).symm⟩

/-- Word reversal exchanges `Monoid.leftGcd` and `Monoid.rightGcd` on `ArtinMonoid M`. -/
@[simp, grind =]
theorem reverseSymm_leftGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    reverseSymm M (Monoid.leftGcd x y) = Monoid.rightGcd (reverseSymm M x) (reverseSymm M y) :=
  ((isRightGcd_reverseSymm_iff.mpr (isLeftGcd_leftGcd x y)).rightGcd_eq
    (hasNoNontrivialUnit M)).symm

/-- Word reversal exchanges `Monoid.rightGcd` and `Monoid.leftGcd` on `ArtinMonoid M`. -/
@[simp, grind =]
theorem reverseSymm_rightGcd {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    reverseSymm M (Monoid.rightGcd x y) = Monoid.leftGcd (reverseSymm M x) (reverseSymm M y) := by
  apply reverseSymm_injective M
  rw [reverseSymm_reverseSymm, reverseSymm_leftGcd, reverseSymm_reverseSymm,
    reverseSymm_reverseSymm]

/-- Upward-directedness of simple left divisors: any two simple left divisors
`u₁, u₂ ∈ SimpleElements cs` of `y : ArtinMonoid M` admit a common right multiple
`z' ∈ SimpleElements cs` that still left-divides `y`. -/
theorem exists_simpleElements_common_multiple_of_leftDvd {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {y u₁ u₂ : ArtinMonoid M}
    (hu₁ : u₁ ∈ SimpleElements cs) (hu₂ : u₂ ∈ SimpleElements cs)
    (hd₁ : Monoid.LeftDvd u₁ y) (hd₂ : Monoid.LeftDvd u₂ y) :
    ∃ z' ∈ SimpleElements cs,
      Monoid.LeftDvd u₁ z' ∧ Monoid.LeftDvd u₂ z' ∧ Monoid.LeftDvd z' y := by
  obtain ⟨z', hz'_s, hd₁', hd₂', hzy, _⟩ :=
    exists_simple_leftDvd_of_brieskornSaitoProp cs (l := wordLen M y + 1)
      (fun l' _ ↦ brieskornSaitoProp M l') (Nat.lt_succ_self _) hu₁ hu₂ hd₁ hd₂
      (by simpa using hu₁ : (1 : ArtinMonoid M) * u₁ ∈ SimpleElements cs)
      (by simpa using hu₂ : (1 : ArtinMonoid M) * u₂ ∈ SimpleElements cs)
  exact ⟨z', hz'_s, hd₁', hd₂', hzy⟩

/-- Existence of Michel's maximal simple left divisor: every `y : ArtinMonoid M` possesses a simple
left divisor `u ∈ SimpleElements cs` that is left-divisible by every simple left divisor of `y`. -/
theorem exists_isMaxSimpleLeftDiv {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (y : ArtinMonoid M) :
    ∃ u ∈ SimpleElements cs,
      Monoid.LeftDvd u y ∧ ∀ v ∈ SimpleElements cs, Monoid.LeftDvd v y → Monoid.LeftDvd v u := by
  suffices hstep : ∀ k : ℕ, ∀ {u : ArtinMonoid M},
      u ∈ SimpleElements cs → Monoid.LeftDvd u y → wordLen M y - wordLen M u = k →
      ∃ m ∈ SimpleElements cs,
        Monoid.LeftDvd m y ∧ ∀ v ∈ SimpleElements cs, Monoid.LeftDvd v y → Monoid.LeftDvd v m from
    hstep (wordLen M y - wordLen M (1 : ArtinMonoid M))
      (one_mem_simpleElements cs) (Monoid.one_leftDvd y) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro u hu huy hk
    by_cases hall : ∀ v ∈ SimpleElements cs, Monoid.LeftDvd v y → Monoid.LeftDvd v u
    · exact ⟨u, hu, huy, hall⟩
    · push Not at hall
      rcases hall with ⟨v, hv, hvy, hnvu⟩
      obtain ⟨z', hz', ⟨q, hq⟩, hvz', ⟨r, hr⟩⟩ :=
        exists_simpleElements_common_multiple_of_leftDvd cs hu hv huy hvy
      have hq_ne : q ≠ 1 := fun hq1 ↦ hnvu (by rw [hq1, mul_one] at hq; exact hq ▸ hvz')
      have hq_pos : 0 < wordLen M q := Nat.pos_of_ne_zero (mt wordLen_eq_zero_iff.mp hq_ne)
      have hlen_lt : wordLen M y - wordLen M z' < k := by
        have h1 := congrArg (wordLen M) hq; have h2 := congrArg (wordLen M) hr
        rw [wordLen_mul] at h1 h2; omega
      exact ihk _ hlen_lt hz' ⟨r, hr⟩ rfl

end ConditionalLcmAndBinaryGcd

section RankTwoGeneratorLcmAndWitnesses

variable {B : Type*}

/-- Whenever `M i j ≠ 0`, `Monoid.alternatingProd (gen M i) (gen M j) (M i j)` is the right least
common multiple of `gen M i` and `gen M j` in `ArtinMonoid M`. -/
theorem isRightLcm_gen_alternatingProd {M : CoxeterMatrix B} {i j : B} (hm : M i j ≠ 0) :
    Monoid.IsRightLcm (gen M i) (gen M j)
      (Monoid.alternatingProd (gen M i) (gen M j) (M i j)) := by
  by_cases hij : i = j
  · subst hij; rw [M.diagonal, Monoid.alternatingProd_one]; exact Monoid.isRightLcm_self (gen M i)
  · exact ⟨⟨dihedralComplement M j i, (gen_mul_dihedralComplement_eq_alternatingProd hm).symm⟩,
      ⟨dihedralComplement M i j, alternatingProd_eq_gen_mul_dihedralComplement_swap hm⟩,
      fun _ hiz hjz ↦ leftDvd_alternatingProd_gen_of_leftDvd hij hiz hjz⟩

/-- Whenever `M i j ≠ 0`, `Monoid.alternatingProd (gen M i) (gen M j) (M i j)` is the left least
common multiple of `gen M i` and `gen M j` in `ArtinMonoid M`. -/
theorem isLeftLcm_gen_alternatingProd {M : CoxeterMatrix B} {i j : B} (hm : M i j ≠ 0) :
    Monoid.IsLeftLcm (gen M i) (gen M j)
      (Monoid.alternatingProd (gen M i) (gen M j) (M i j)) := by
  have h := (isLeftLcm_reverseSymm_iff (M := M) (x := gen M i) (y := gen M j)
    (m := Monoid.alternatingProd (gen M i) (gen M j) (M i j))).mpr
    (isRightLcm_gen_alternatingProd hm)
  rwa [reverseSymm_gen, reverseSymm_gen, reverseSymm_alternatingProd_gen_braid] at h

/-- Rank-two standard generator right LCM criterion: `gen M i` and `gen M j` admit a right least
common multiple in `ArtinMonoid M` if and only if `M i j ≠ 0`. -/
@[simp, grind =]
theorem hasRightLcm_gen_iff (M : CoxeterMatrix B) (i j : B) :
    Monoid.HasRightLcm (gen M i) (gen M j) ↔ M i j ≠ 0 := by
  refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun hm ↦ ⟨_, isRightLcm_gen_alternatingProd hm⟩⟩
  by_cases hij : i = j
  · subst hij; simp
  · exact ne_zero_of_gen_leftDvd hij hm.1 hm.2.1

/-- Rank-two standard generator left LCM criterion: `gen M i` and `gen M j` admit a left least
common multiple in `ArtinMonoid M` if and only if `M i j ≠ 0`. -/
@[simp, grind =]
theorem hasLeftLcm_gen_iff (M : CoxeterMatrix B) (i j : B) :
    Monoid.HasLeftLcm (gen M i) (gen M j) ↔ M i j ≠ 0 := by
  refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun hm ↦ ⟨_, isLeftLcm_gen_alternatingProd hm⟩⟩
  by_cases hij : i = j
  · subst hij; simp
  · exact ne_zero_of_gen_rightDvd hij hm.1 hm.2.1

/-- The dihedral Coxeter matrix of type $I_2(\infty)$ on `Fin 2`, with `1` on the diagonal and `0`
(representing $\infty$) off the diagonal. -/
def i2InfMatrix : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm]
  diagonal i := by simp
  off_diagonal i j hij := by simp [hij]

/-- Entries of the $I_2(\infty)$ Coxeter matrix `i2InfMatrix`: `1` on the diagonal and `0` off
the diagonal. -/
@[simp, grind =]
theorem i2InfMatrix_apply (i j : Fin 2) : i2InfMatrix i j = if i = j then 1 else 0 := rfl

/-- Positive rank-two witness in `ArtinMonoid (CoxeterMatrix.A 2)`: `gen (CoxeterMatrix.A 2) 0` and
`gen (CoxeterMatrix.A 2) 1` have right least common multiple $\sigma_0^+ \sigma_1^+ \sigma_0^+$. -/
theorem isRightLcm_gen_zero_one_A2 :
    Monoid.IsRightLcm (gen (CoxeterMatrix.A 2) 0) (gen (CoxeterMatrix.A 2) 1)
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0) := by
  have hm : CoxeterMatrix.A 2 0 1 = 3 := by decide
  have hlcm := isRightLcm_gen_alternatingProd (M := CoxeterMatrix.A 2) (i := 0) (j := 1) (by omega)
  rwa [hm, Monoid.alternatingProd_three] at hlcm

/-- Positive rank-two witness in `ArtinMonoid (CoxeterMatrix.A 2)`: `gen (CoxeterMatrix.A 2) 0` and
`gen (CoxeterMatrix.A 2) 1` have left least common multiple $\sigma_0^+ \sigma_1^+ \sigma_0^+$. -/
theorem isLeftLcm_gen_zero_one_A2 :
    Monoid.IsLeftLcm (gen (CoxeterMatrix.A 2) 0) (gen (CoxeterMatrix.A 2) 1)
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0) := by
  have hm : CoxeterMatrix.A 2 0 1 = 3 := by decide
  have hlcm := isLeftLcm_gen_alternatingProd (M := CoxeterMatrix.A 2) (i := 0) (j := 1) (by omega)
  rwa [hm, Monoid.alternatingProd_three] at hlcm

/-- Negative rank-two witness in `ArtinMonoid i2InfMatrix`: the distinct standard generators
`gen i2InfMatrix 0` and `gen i2InfMatrix 1` admit no right least common multiple. -/
theorem not_hasRightLcm_gen_zero_one_i2Inf :
    ¬ Monoid.HasRightLcm (gen i2InfMatrix 0) (gen i2InfMatrix 1) := by
  rw [hasRightLcm_gen_iff, i2InfMatrix_apply]
  decide

/-- Negative rank-two witness in `ArtinMonoid i2InfMatrix`: the distinct standard generators
`gen i2InfMatrix 0` and `gen i2InfMatrix 1` admit no left least common multiple. -/
theorem not_hasLeftLcm_gen_zero_one_i2Inf :
    ¬ Monoid.HasLeftLcm (gen i2InfMatrix 0) (gen i2InfMatrix 1) := by
  rw [hasLeftLcm_gen_iff, i2InfMatrix_apply]
  decide

end RankTwoGeneratorLcmAndWitnesses

end TauCeti.ArtinMonoid
