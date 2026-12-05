module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DyerLashof
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.Defs
public import Mathlib.Algebra.Module.ZMod

/-!
# Allowable Multi-Indices, Kudo–Araki–May Coefficients, and Graded Dyer–Lashof Algebras

Allowable multi-indices, homological excess invariants, mod-$2$ Kudo–Araki–May Adem binomial
coefficients, and graded algebraic interfaces for unstable Dyer–Lashof algebras and Kudo–Araki
modules over $\mathbb{Z}/2\mathbb{Z}$, extending `SteenrodAlgebra.Defs` and
`CharacteristicClass.DyerLashof`.

## Main declarations

- `IsAllowableStep`, `IsAllowableMultiIndex`, `allowableExcess`, `natAllowableExcess`,
  `HasAllowableExcessGe`, `HasAllowableExcessGt`, `dyadicShiftWord`, `kudoArakiCoeff`,
  `doublingPrefix`, `dyerLashofWord`, `DyerLashofGrading`, `IsUnstableDyerLashofAlgebra`,
  `KudoArakiOps`, `IsKudoArakiModule`, `IsKudoArakiAlgebra` (in `namespace AlgebraicTopology`).
-/

@[expose] public section

namespace AlgebraicTopology
section AllowableMultiIndices

/-- An ordered pair $(a, b) \in \mathbb{N}^2$ is a $p$-allowable step if $a \le p b$. -/
def IsAllowableStep (p a b : ℕ) : Prop := a ≤ p * b

/-- Definitional equation for `AlgebraicTopology.IsAllowableStep`. -/
lemma isAllowableStep_def (p a b : ℕ) : IsAllowableStep p a b = (a ≤ p * b) := rfl

/-- An ordered pair $(a, b)$ is a $p$-allowable step iff $a \le p b$. -/
@[simp, grind =] lemma isAllowableStep_iff (p a b : ℕ) : IsAllowableStep p a b ↔ a ≤ p * b :=
  Iff.rfl

/-- `AlgebraicTopology.IsAllowableStep` is decidable for all $p, a, b \in \mathbb{N}$. -/
instance instDecidableIsAllowableStep (p a b : ℕ) : Decidable (IsAllowableStep p a b) :=
  inferInstanceAs (Decidable (a ≤ p * b))

/-- For $p \ge 1$, `IsAdmissibleStep p b a` ($p a \le b$) implies `IsAllowableStep p a b`. -/
theorem isAllowableStep_of_isAdmissibleStep {p a b : ℕ} (hp : 1 ≤ p)
    (h : IsAdmissibleStep p b a) : IsAllowableStep p a b := by
  rw [isAdmissibleStep_iff] at h; rw [isAllowableStep_iff]
  exact (Nat.one_mul a).symm.le.trans ((Nat.mul_le_mul_right a hp).trans
    (h.trans ((Nat.one_mul b).symm.le.trans (Nat.mul_le_mul_right b hp))))

/-- At $p = 1$, `IsAllowableStep 1 a b` ($a \le b$) coincides with `IsAdmissibleStep 1 b a`. -/
theorem isAllowableStep_one_iff_isAdmissibleStep (a b : ℕ) :
    IsAllowableStep 1 a b ↔ IsAdmissibleStep 1 b a := by simp

/-- Non-vacuity witness: $(p, 1)$ is a $p$-allowable step. -/
theorem exists_isAllowableStep (p : ℕ) : ∃ a b : ℕ, IsAllowableStep p a b :=
  ⟨p, 1, by rw [isAllowableStep_iff]; omega⟩

/-- Non-tautology witness: $(p + 1, 1)$ is not a $p$-allowable step. -/
theorem exists_not_isAllowableStep (p : ℕ) : ∃ a b : ℕ, ¬ IsAllowableStep p a b :=
  ⟨p + 1, 1, by rw [isAllowableStep_iff]; omega⟩

/-- A sequence $I \in \mathrm{List}(\mathbb{N})$ is $p$-allowable if adjacent pairs satisfy
`IsAllowableStep p`. -/
def IsAllowableMultiIndex (p : ℕ) (I : List ℕ) : Prop := I.IsChain (IsAllowableStep p)

/-- Definitional equation for `AlgebraicTopology.IsAllowableMultiIndex`. -/
lemma isAllowableMultiIndex_def (p : ℕ) (I : List ℕ) :
    IsAllowableMultiIndex p I = I.IsChain (IsAllowableStep p) := rfl

/-- A multi-index $I$ is $p$-allowable iff it forms a chain under `IsAllowableStep p`. -/
@[simp, grind =] lemma isAllowableMultiIndex_iff (p : ℕ) (I : List ℕ) :
    IsAllowableMultiIndex p I ↔ I.IsChain (IsAllowableStep p) := Iff.rfl

/-- `AlgebraicTopology.IsAllowableMultiIndex` is decidable for all $p$ and $I$. -/
instance instDecidableIsAllowableMultiIndex (p : ℕ) (I : List ℕ) :
    Decidable (IsAllowableMultiIndex p I) :=
  inferInstanceAs (Decidable (I.IsChain (IsAllowableStep p)))

/-- The empty multi-index `[]` is $p$-allowable. -/
@[simp high] theorem isAllowableMultiIndex_nil (p : ℕ) : IsAllowableMultiIndex p [] := .nil

/-- Every singleton multi-index `[a]` is $p$-allowable. -/
@[simp high] theorem isAllowableMultiIndex_singleton (p a : ℕ) :
    IsAllowableMultiIndex p [a] := .singleton a

/-- `a :: b :: I` is $p$-allowable iff $(a, b)$ is $p$-allowable and `b :: I` is $p$-allowable. -/
@[grind =] theorem isAllowableMultiIndex_cons_cons_iff (p a b : ℕ) (I : List ℕ) :
    IsAllowableMultiIndex p (a :: b :: I) ↔
      IsAllowableStep p a b ∧ IsAllowableMultiIndex p (b :: I) := List.isChain_cons_cons

/-- The tail of any $p$-allowable multi-index is $p$-allowable. -/
theorem IsAllowableMultiIndex.tail {p : ℕ} {I : List ℕ} (h : IsAllowableMultiIndex p I) :
    IsAllowableMultiIndex p I.tail := List.IsChain.tail h

/-- Any suffix of a $p$-allowable multi-index is $p$-allowable. -/
theorem IsAllowableMultiIndex.suffix {p : ℕ} {I₁ I₂ : List ℕ}
    (h : IsAllowableMultiIndex p I₂) (hsuf : I₁ <:+ I₂) :
    IsAllowableMultiIndex p I₁ := List.IsChain.suffix h hsuf

/-- Non-vacuity witness: `[p, 1]` is a $p$-allowable multi-index. -/
theorem exists_isAllowableMultiIndex (p : ℕ) : ∃ I : List ℕ, IsAllowableMultiIndex p I :=
  ⟨[p, 1], (isAllowableMultiIndex_cons_cons_iff p p 1 []).mpr
    ⟨by rw [isAllowableStep_iff]; omega, isAllowableMultiIndex_singleton p 1⟩⟩

/-- Non-tautology witness: `[p + 1, 1]` is not $p$-allowable. -/
theorem exists_not_isAllowableMultiIndex (p : ℕ) :
    ∃ I : List ℕ, ¬ IsAllowableMultiIndex p I :=
  ⟨[p + 1, 1], by rw [isAllowableMultiIndex_cons_cons_iff, isAllowableStep_iff]; omega⟩

/-- Homological integer excess $e(I) \in \mathbb{Z}$: $e(i_1 :: I') = i_1 - \deg(I')$. -/
def allowableExcess : List ℕ → ℤ
  | [] => 0 | i₁ :: I' => (i₁ : ℤ) - (multiIndexDegree I' : ℤ)

/-- The homological integer excess of the empty multi-index `[]` is $0$. -/
@[simp, grind =] lemma allowableExcess_nil : allowableExcess [] = 0 := rfl

/-- Evaluation of `allowableExcess` on a nonempty multi-index `i₁ :: I'`. -/
@[simp, grind =] lemma allowableExcess_cons (i₁ : ℕ) (I' : List ℕ) :
    allowableExcess (i₁ :: I') = (i₁ : ℤ) - (multiIndexDegree I' : ℤ) := rfl

/-- On a singleton `[i₁]`, the homological integer excess equals $i_1$. -/
theorem allowableExcess_singleton (i₁ : ℕ) : allowableExcess [i₁] = (i₁ : ℤ) := by simp

/-- Step recursion $e(r :: s :: J) = (r - 2 s) + e(s :: J)$ for homological integer excess. -/
theorem allowableExcess_cons_cons (r s : ℕ) (J : List ℕ) :
    allowableExcess (r :: s :: J) = ((r : ℤ) - 2 * (s : ℤ)) + allowableExcess (s :: J) := by
  simp only [allowableExcess_cons, multiIndexDegree_cons, Nat.cast_add]; ring

/-- Truncated natural excess $e^{\mathbb{N}}(I) \in \mathbb{N}$: $e^{\mathbb{N}}(i_1 :: I') =
i_1 - \deg(I')$. -/
def natAllowableExcess : List ℕ → ℕ | [] => 0 | i₁ :: I' => i₁ - multiIndexDegree I'

/-- The truncated natural excess of the empty multi-index `[]` is $0$. -/
@[simp, grind =] lemma natAllowableExcess_nil : natAllowableExcess [] = 0 := rfl

/-- Evaluation of `natAllowableExcess` on a nonempty multi-index `i₁ :: I'`. -/
@[simp, grind =] lemma natAllowableExcess_cons (i₁ : ℕ) (I' : List ℕ) :
    natAllowableExcess (i₁ :: I') = i₁ - multiIndexDegree I' := rfl

/-- Nonempty-guarded excess threshold: $I = []$ or $\deg(I') + d \le i_1$. -/
def HasAllowableExcessGe (d : ℕ) : List ℕ → Prop
  | [] => True | i₁ :: I' => multiIndexDegree I' + d ≤ i₁

/-- The empty multi-index `[]` satisfies `HasAllowableExcessGe d` for every $d \in \mathbb{N}$. -/
@[simp, grind =] lemma hasAllowableExcessGe_nil (d : ℕ) : HasAllowableExcessGe d [] ↔ True :=
  Iff.rfl

/-- `i₁ :: I'` satisfies `HasAllowableExcessGe d` iff $\deg(I') + d \le i_1$. -/
@[simp, grind =] lemma hasAllowableExcessGe_cons (d i₁ : ℕ) (I' : List ℕ) :
    HasAllowableExcessGe d (i₁ :: I') ↔ multiIndexDegree I' + d ≤ i₁ := Iff.rfl

/-- `AlgebraicTopology.HasAllowableExcessGe` is decidable for all $d$ and $I$. -/
instance instDecidableHasAllowableExcessGe (d : ℕ) :
    (I : List ℕ) → Decidable (HasAllowableExcessGe d I)
  | [] => isTrue trivial
  | i₁ :: I' => inferInstanceAs (Decidable (multiIndexDegree I' + d ≤ i₁))

/-- `HasAllowableExcessGe d (i₁ :: I')` iff $(d : \mathbb{Z}) \le e(i_1 :: I')$. -/
theorem hasAllowableExcessGe_cons_iff_allowableExcess (d i₁ : ℕ) (I' : List ℕ) :
    HasAllowableExcessGe d (i₁ :: I') ↔ (d : ℤ) ≤ allowableExcess (i₁ :: I') := by
  rw [hasAllowableExcessGe_cons, allowableExcess_cons]; omega

/-- Strict nonempty-guarded excess threshold: $I = []$ or $\deg(I') + d < i_1$. -/
def HasAllowableExcessGt (d : ℕ) : List ℕ → Prop
  | [] => True | i₁ :: I' => multiIndexDegree I' + d < i₁

/-- The empty multi-index `[]` satisfies `HasAllowableExcessGt d` for every $d \in \mathbb{N}$. -/
@[simp, grind =] lemma hasAllowableExcessGt_nil (d : ℕ) : HasAllowableExcessGt d [] ↔ True :=
  Iff.rfl

/-- `i₁ :: I'` satisfies `HasAllowableExcessGt d` iff $\deg(I') + d < i_1$. -/
@[simp, grind =] lemma hasAllowableExcessGt_cons (d i₁ : ℕ) (I' : List ℕ) :
    HasAllowableExcessGt d (i₁ :: I') ↔ multiIndexDegree I' + d < i₁ := Iff.rfl

/-- `AlgebraicTopology.HasAllowableExcessGt` is decidable for all $d$ and $I$. -/
instance instDecidableHasAllowableExcessGt (d : ℕ) :
    (I : List ℕ) → Decidable (HasAllowableExcessGt d I)
  | [] => isTrue trivial
  | i₁ :: I' => inferInstanceAs (Decidable (multiIndexDegree I' + d < i₁))

/-- `HasAllowableExcessGt d (i₁ :: I')` iff $(d : \mathbb{Z}) < e(i_1 :: I')$. -/
theorem hasAllowableExcessGt_cons_iff_allowableExcess (d i₁ : ℕ) (I' : List ℕ) :
    HasAllowableExcessGt d (i₁ :: I') ↔ (d : ℤ) < allowableExcess (i₁ :: I') := by
  rw [hasAllowableExcessGt_cons, allowableExcess_cons]; omega

/-- Antitone monotonicity of `HasAllowableExcessGe` in $d$. -/
theorem HasAllowableExcessGe.mono {d₁ d₂ : ℕ} {I : List ℕ} (hd : d₁ ≤ d₂)
    (h : HasAllowableExcessGe d₂ I) : HasAllowableExcessGe d₁ I := by
  cases I <;> [trivial; (rw [hasAllowableExcessGe_cons] at h ⊢; omega)]

/-- Antitone monotonicity of `HasAllowableExcessGt` in $d$. -/
theorem HasAllowableExcessGt.mono {d₁ d₂ : ℕ} {I : List ℕ} (hd : d₁ ≤ d₂)
    (h : HasAllowableExcessGt d₂ I) : HasAllowableExcessGt d₁ I := by
  cases I <;> [trivial; (rw [hasAllowableExcessGt_cons] at h ⊢; omega)]

/-- Strict allowable excess above $d$ implies allowable excess at least $d$. -/
theorem HasAllowableExcessGt.hasAllowableExcessGe {d : ℕ} {I : List ℕ}
    (h : HasAllowableExcessGt d I) : HasAllowableExcessGe d I := by
  cases I <;> [trivial; exact Nat.le_of_lt h]

/-- Under `HasAllowableExcessGe d I`, `(natAllowableExcess I : ℤ) = allowableExcess I`. -/
theorem coe_natAllowableExcess_of_hasAllowableExcessGe {d : ℕ} {I : List ℕ}
    (h : HasAllowableExcessGe d I) : (natAllowableExcess I : ℤ) = allowableExcess I := by
  cases I with
  | nil => rfl
  | cons _ _ =>
    rw [hasAllowableExcessGe_cons] at h
    rw [natAllowableExcess_cons, allowableExcess_cons, Int.ofNat_sub (by omega)]

/-- Non-vacuity witness for `HasAllowableExcessGe` on a nonempty multi-index. -/
theorem exists_hasAllowableExcessGe (d : ℕ) :
    ∃ I : List ℕ, I ≠ [] ∧ HasAllowableExcessGe d I :=
  ⟨[d], List.cons_ne_nil d [], by simp⟩

/-- Non-tautology witness: `[0, 1]` fails `HasAllowableExcessGe d`. -/
theorem exists_not_hasAllowableExcessGe (d : ℕ) : ∃ I : List ℕ, ¬ HasAllowableExcessGe d I :=
  ⟨[0, 1], by simp⟩

/-- Non-vacuity witness for `HasAllowableExcessGt` on a nonempty multi-index. -/
theorem exists_hasAllowableExcessGt (d : ℕ) :
    ∃ I : List ℕ, I ≠ [] ∧ HasAllowableExcessGt d I :=
  ⟨[d + 1], List.cons_ne_nil (d + 1) [], by simp⟩

/-- Non-tautology witness: `[d]` fails `HasAllowableExcessGt d`. -/
theorem exists_not_hasAllowableExcessGt (d : ℕ) : ∃ I : List ℕ, ¬ HasAllowableExcessGt d I :=
  ⟨[d], by simp⟩

/-- Whenever $(r, s)$ is $2$-allowable ($r \le 2 s$), $e(r :: s :: J) \le e(s :: J)$. -/
theorem allowableExcess_cons_cons_le_of_isAllowableStep {r s : ℕ} {J : List ℕ}
    (h : IsAllowableStep 2 r s) : allowableExcess (r :: s :: J) ≤ allowableExcess (s :: J) := by
  rw [allowableExcess_cons_cons]; rw [isAllowableStep_iff] at h; omega

/-- Telescoping suffix monotonicity: if `i₁ :: I'` is $2$-allowable, every nonempty suffix
`s :: J` satisfies $e(i_1 :: I') \le e(s :: J)$. -/
theorem IsAllowableMultiIndex.allowableExcess_le_of_suffix {i₁ s : ℕ} {I' J : List ℕ}
    (h : IsAllowableMultiIndex 2 (i₁ :: I')) (hsuf : (s :: J) <:+ (i₁ :: I')) :
    allowableExcess (i₁ :: I') ≤ allowableExcess (s :: J) := by
  obtain ⟨L, hL⟩ := hsuf; induction L generalizing i₁ I' with
  | nil => rw [List.nil_append] at hL; rw [hL]
  | cons a L' ih =>
    rw [List.cons_append] at hL; injection hL with ha hI'; subst ha
    rcases L' with _ | ⟨b, _⟩
    · rw [List.nil_append] at hI'; subst hI'
      exact allowableExcess_cons_cons_le_of_isAllowableStep
        ((isAllowableMultiIndex_cons_cons_iff 2 a s J).mp h).1
    · rw [List.cons_append] at hI'; subst hI'
      obtain ⟨hstep, htail⟩ := (isAllowableMultiIndex_cons_cons_iff 2 a b _).mp h
      exact (allowableExcess_cons_cons_le_of_isAllowableStep hstep).trans
        (ih htail (List.cons_append ..))

/-- If `i₁ :: I'` is $2$-allowable with `HasAllowableExcessGe d`, so does `I'`. -/
theorem IsAllowableMultiIndex.tail_hasAllowableExcessGe {d i₁ : ℕ} {I' : List ℕ}
    (h : IsAllowableMultiIndex 2 (i₁ :: I')) (hex : HasAllowableExcessGe d (i₁ :: I')) :
    HasAllowableExcessGe d I' := by
  rcases I' with _ | ⟨s, J⟩ <;> [trivial; skip]
  rw [hasAllowableExcessGe_cons_iff_allowableExcess] at hex ⊢
  exact hex.trans (h.allowableExcess_le_of_suffix (List.suffix_cons i₁ (s :: J)))

/-- If `i₁ :: I'` is $2$-allowable with `HasAllowableExcessGt d`, so does `I'`. -/
theorem IsAllowableMultiIndex.tail_hasAllowableExcessGt {d i₁ : ℕ} {I' : List ℕ}
    (h : IsAllowableMultiIndex 2 (i₁ :: I')) (hex : HasAllowableExcessGt d (i₁ :: I')) :
    HasAllowableExcessGt d I' := by
  rcases I' with _ | ⟨s, J⟩ <;> [trivial; skip]
  rw [hasAllowableExcessGt_cons_iff_allowableExcess] at hex ⊢
  exact lt_of_lt_of_le hex (h.allowableExcess_le_of_suffix (List.suffix_cons i₁ (s :: J)))

/-- Reversal characterization: $I$ is $p$-allowable iff $I^{\mathrm{rev}}$ forms a chain under
`flip (IsAllowableStep p)`. -/
theorem isAllowableMultiIndex_iff_reverse_isChain_flip (p : ℕ) (I : List ℕ) :
    IsAllowableMultiIndex p I ↔ I.reverse.IsChain (flip (IsAllowableStep p)) := by
  rw [isAllowableMultiIndex_iff, List.isChain_reverse]; rfl

/-- For $p \ge 1$, `I.reverse.IsChain (IsAdmissibleStep p)` implies `IsAllowableMultiIndex p I`. -/
theorem isAllowableMultiIndex_of_reverse_isChain {p : ℕ} (hp : 1 ≤ p) {I : List ℕ}
    (h : I.reverse.IsChain (IsAdmissibleStep p)) : IsAllowableMultiIndex p I :=
  (isAllowableMultiIndex_iff_reverse_isChain_flip p I).mpr
    (h.imp fun _ _ hab ↦ isAllowableStep_of_isAdmissibleStep hp hab)

/-- For $p \ge 1$, `IsAdmissibleMultiIndex p I.reverse` implies `IsAllowableMultiIndex p I`. -/
theorem isAllowableMultiIndex_of_reverse_isAdmissibleMultiIndex {p : ℕ} (hp : 1 ≤ p)
    {I : List ℕ} (h : IsAdmissibleMultiIndex p I.reverse) : IsAllowableMultiIndex p I :=
  isAllowableMultiIndex_of_reverse_isChain hp h.2.1

/-- At $p = 1$, $I$ is $1$-allowable iff $I^{\mathrm{rev}}$ is a `IsAdmissibleStep 1` chain. -/
theorem isAllowableMultiIndex_one_iff_reverse_isChain (I : List ℕ) :
    IsAllowableMultiIndex 1 I ↔ I.reverse.IsChain (IsAdmissibleStep 1) :=
  (isAllowableMultiIndex_iff_reverse_isChain_flip 1 I).trans
    (List.IsChain.iff fun a b ↦ isAllowableStep_one_iff_isAdmissibleStep b a)

/-- Strictness of reversal for $p \ge 2$: `[p, 1]` is $p$-allowable, while `[p, 1].reverse`
fails `IsChain (IsAdmissibleStep p)`. -/
theorem isAllowableMultiIndex_pair_not_reverse_isChain {p : ℕ} (hp : 2 ≤ p) :
    IsAllowableMultiIndex p [p, 1] ∧ ¬ ([p, 1].reverse).IsChain (IsAdmissibleStep p) := by
  refine ⟨(isAllowableMultiIndex_cons_cons_iff p p 1 []).mpr
    ⟨by rw [isAllowableStep_iff]; omega, isAllowableMultiIndex_singleton p 1⟩, ?_⟩
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.isChain_cons_cons, isAdmissibleStep_iff]
  rintro ⟨hstep, _⟩; have := Nat.mul_le_mul hp hp; omega

/-- At $p = 2$, `[2, 1]` is $2$-allowable, while `[2, 1].reverse` is not $2$-admissible. -/
theorem isAllowableMultiIndex_two_two_one_not_reverse_admissible :
    IsAllowableMultiIndex 2 [2, 1] ∧ ¬ IsAdmissibleMultiIndex 2 [2, 1].reverse := by decide

/-- Priddy–Madsen dyadic shift word $\mathrm{sh}_M([i_1, \dots, i_k]) =
[2^{k-1} M - i_1, \dots, M - i_k]$. -/
def dyadicShiftWord (M : ℕ) : List ℕ → List ℕ
  | [] => [] | i :: I' => (2 ^ I'.length * M - i) :: dyadicShiftWord M I'

/-- The dyadic shift of the empty multi-index `[]` is `[]`. -/
@[simp, grind =] lemma dyadicShiftWord_nil (M : ℕ) : dyadicShiftWord M [] = [] := rfl

/-- Cons recursion for the Priddy–Madsen dyadic shift word `dyadicShiftWord`. -/
@[simp, grind =] lemma dyadicShiftWord_cons (M i : ℕ) (I' : List ℕ) :
    dyadicShiftWord M (i :: I') = (2 ^ I'.length * M - i) :: dyadicShiftWord M I' := rfl

/-- `AlgebraicTopology.dyadicShiftWord` preserves list length. -/
@[simp, grind =] theorem length_dyadicShiftWord (M : ℕ) (I : List ℕ) :
    (dyadicShiftWord M I).length = I.length := by induction I <;> [rfl; simp [*]]

/-- Entrywise upper bound $i_m \le 2^{k-m} M$ guarding `dyadicShiftWord M I`. -/
def HasDyadicShiftBound (M : ℕ) : List ℕ → Prop
  | [] => True | i :: I' => i ≤ 2 ^ I'.length * M ∧ HasDyadicShiftBound M I'

/-- The empty multi-index `[]` satisfies `HasDyadicShiftBound M` for every $M \in \mathbb{N}$. -/
@[simp, grind =] lemma hasDyadicShiftBound_nil (M : ℕ) : HasDyadicShiftBound M [] ↔ True :=
  Iff.rfl

/-- Cons characterization of `HasDyadicShiftBound M (i :: I')`. -/
@[simp, grind =] lemma hasDyadicShiftBound_cons (M i : ℕ) (I' : List ℕ) :
    HasDyadicShiftBound M (i :: I') ↔
      i ≤ 2 ^ I'.length * M ∧ HasDyadicShiftBound M I' := Iff.rfl

/-- `AlgebraicTopology.HasDyadicShiftBound` is decidable for all $M$ and $I$. -/
instance instDecidableHasDyadicShiftBound (M : ℕ) :
    (I : List ℕ) → Decidable (HasDyadicShiftBound M I)
  | [] => isTrue trivial
  | i :: I' =>
    have := instDecidableHasDyadicShiftBound M I'
    inferInstanceAs (Decidable (i ≤ 2 ^ I'.length * M ∧ HasDyadicShiftBound M I'))

/-- Strict entrywise upper bound $i_m < 2^{k-m} M$ ensuring positivity of `dyadicShiftWord M I`. -/
def HasStrictDyadicShiftBound (M : ℕ) : List ℕ → Prop
  | [] => True | i :: I' => i < 2 ^ I'.length * M ∧ HasStrictDyadicShiftBound M I'

/-- The empty multi-index `[]` satisfies `HasStrictDyadicShiftBound M` for every
$M \in \mathbb{N}$. -/
@[simp, grind =] lemma hasStrictDyadicShiftBound_nil (M : ℕ) :
    HasStrictDyadicShiftBound M [] ↔ True := Iff.rfl

/-- Cons characterization of `HasStrictDyadicShiftBound M (i :: I')`. -/
@[simp, grind =] lemma hasStrictDyadicShiftBound_cons (M i : ℕ) (I' : List ℕ) :
    HasStrictDyadicShiftBound M (i :: I') ↔
      i < 2 ^ I'.length * M ∧ HasStrictDyadicShiftBound M I' := Iff.rfl

/-- `AlgebraicTopology.HasStrictDyadicShiftBound` is decidable for all $M$ and $I$. -/
instance instDecidableHasStrictDyadicShiftBound (M : ℕ) :
    (I : List ℕ) → Decidable (HasStrictDyadicShiftBound M I)
  | [] => isTrue trivial
  | i :: I' =>
    have := instDecidableHasStrictDyadicShiftBound M I'
    inferInstanceAs (Decidable (i < 2 ^ I'.length * M ∧ HasStrictDyadicShiftBound M I'))

/-- `HasStrictDyadicShiftBound M I` implies `HasDyadicShiftBound M I`. -/
theorem HasStrictDyadicShiftBound.hasDyadicShiftBound {M : ℕ} {I : List ℕ}
    (h : HasStrictDyadicShiftBound M I) : HasDyadicShiftBound M I := by
  induction I with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.le_of_lt h.1, ih h.2⟩

/-- Whenever $\deg(I) \le M$, `HasDyadicShiftBound M I` holds. -/
theorem hasDyadicShiftBound_of_multiIndexDegree_le {M : ℕ} {I : List ℕ}
    (hdeg : multiIndexDegree I ≤ M) : HasDyadicShiftBound M I := by
  induction I with
  | nil => trivial
  | cons _ I' ih =>
    rw [multiIndexDegree_cons] at hdeg
    have := Nat.mul_le_mul_right M (Nat.one_le_two_pow (n := I'.length))
    exact ⟨by omega, ih (by omega)⟩

/-- Whenever $\deg(I) < M$, `HasStrictDyadicShiftBound M I` holds. -/
theorem hasStrictDyadicShiftBound_of_multiIndexDegree_lt {M : ℕ} {I : List ℕ}
    (hdeg : multiIndexDegree I < M) : HasStrictDyadicShiftBound M I := by
  induction I with
  | nil => trivial
  | cons _ I' ih =>
    rw [multiIndexDegree_cons] at hdeg
    have := Nat.mul_le_mul_right M (Nat.one_le_two_pow (n := I'.length))
    exact ⟨by omega, ih (by omega)⟩

/-- Under `HasDyadicShiftBound M I`, `dyadicShiftWord M` is an involution. -/
theorem dyadicShiftWord_dyadicShiftWord {M : ℕ} {I : List ℕ} (h : HasDyadicShiftBound M I) :
    dyadicShiftWord M (dyadicShiftWord M I) = I := by
  induction I with
  | nil => rfl
  | cons _ _ ih =>
    obtain ⟨hi, hI'⟩ := h
    rw [dyadicShiftWord_cons, dyadicShiftWord_cons, length_dyadicShiftWord, ih hI']
    congr 1; omega

private lemma pos_of_mem_dyadicShiftWord {M : ℕ} {I : List ℕ}
    (h : HasStrictDyadicShiftBound M I) : ∀ x ∈ dyadicShiftWord M I, 0 < x := by
  induction I with
  | nil => intro _ hx; cases hx
  | cons _ _ ih =>
    obtain ⟨hi, hI'⟩ := h; intro x hx; rw [dyadicShiftWord_cons, List.mem_cons] at hx
    rcases hx with rfl | hx <;> [omega; exact ih hI' x hx]

/-- Under `HasDyadicShiftBound M I`, $I$ is $2$-allowable iff $\mathrm{sh}_M(I)$ forms a chain
under `IsAdmissibleStep 2`. -/
theorem isAllowableMultiIndex_two_iff_dyadicShiftWord_isChain {M : ℕ} {I : List ℕ}
    (h : HasDyadicShiftBound M I) :
    IsAllowableMultiIndex 2 I ↔ (dyadicShiftWord M I).IsChain (IsAdmissibleStep 2) := by
  induction I with
  | nil => simp
  | cons a I' ih =>
    rcases I' with _ | ⟨b, J⟩
    · simp
    · obtain ⟨ha, hb, hJ⟩ := h; rw [List.length_cons] at ha
      rw [isAllowableMultiIndex_cons_cons_iff, dyadicShiftWord_cons, dyadicShiftWord_cons,
        List.isChain_cons_cons, ← dyadicShiftWord_cons, ← ih ⟨hb, hJ⟩,
        isAllowableStep_iff, isAdmissibleStep_iff, List.length_cons]
      have hpow : 2 ^ (J.length + 1) * M = 2 * (2 ^ J.length * M) := by ring
      rw [hpow] at ha ⊢
      exact ⟨fun ⟨hab, htail⟩ ↦ ⟨by omega, htail⟩,
        fun ⟨hab, htail⟩ ↦ ⟨by omega, htail⟩⟩

/-- Under `HasStrictDyadicShiftBound M I`, $I$ is $2$-allowable iff $\mathrm{sh}_M(I)$ is
Cartan–Serre $2$-admissible. -/
theorem isAllowableMultiIndex_two_iff_dyadicShiftWord_isAdmissibleMultiIndex
    {M : ℕ} {I : List ℕ} (h : HasStrictDyadicShiftBound M I) :
    IsAllowableMultiIndex 2 I ↔ IsAdmissibleMultiIndex 2 (dyadicShiftWord M I) := by
  rw [isAllowableMultiIndex_two_iff_dyadicShiftWord_isChain h.hasDyadicShiftBound,
    isAdmissibleMultiIndex_iff]
  exact ⟨fun hc ↦ ⟨pos_of_mem_dyadicShiftWord h, hc, fun i _ ↦ isAdmissibleMod_two i⟩,
    fun h' ↦ h'.2.1⟩
end AllowableMultiIndices
section KudoArakiCoefficients
/-- Mod-$2$ Kudo–Araki–May Adem binomial coefficient $c_{\mathrm{KA}}(r, s, j) \in
\mathbb{Z}/2\mathbb{Z}$, equal to $\binom{j - s - 1}{2 j - r} \bmod 2$ when $r \le 2 j$ and
$s + 1 \le j$, and $0$ otherwise. -/
def kudoArakiCoeff (r s j : ℕ) : ZMod 2 :=
  if r ≤ 2 * j ∧ s + 1 ≤ j then ((j - s - 1).choose (2 * j - r) : ZMod 2) else 0

/-- Definitional formula for the mod-$2$ Kudo–Araki–May Adem coefficient `kudoArakiCoeff`. -/
lemma kudoArakiCoeff_def (r s j : ℕ) : kudoArakiCoeff r s j =
    if r ≤ 2 * j ∧ s + 1 ≤ j then ((j - s - 1).choose (2 * j - r) : ZMod 2) else 0 := rfl

/-- When $r \le 2 j$ and $s + 1 \le j$, `kudoArakiCoeff r s j` equals the mod-$2$ binomial. -/
theorem kudoArakiCoeff_of_le {r s j : ℕ} (hr : r ≤ 2 * j) (hs : s + 1 ≤ j) :
    kudoArakiCoeff r s j = ((j - s - 1).choose (2 * j - r) : ZMod 2) := ite_eq_left ⟨hr, hs⟩

/-- When $2 j < r$, `kudoArakiCoeff r s j` vanishes. -/
theorem kudoArakiCoeff_eq_zero_of_lt {r j : ℕ} (s : ℕ) (hr : 2 * j < r) :
    kudoArakiCoeff r s j = 0 := ite_eq_right fun h ↦ by omega

/-- When $j \le s$, `kudoArakiCoeff r s j` vanishes. -/
theorem kudoArakiCoeff_eq_zero_of_le (r : ℕ) {s j : ℕ} (hs : j ≤ s) :
    kudoArakiCoeff r s j = 0 := ite_eq_right fun h ↦ by omega

/-- Parity characterization of `kudoArakiCoeff r s j = 1`. -/
theorem kudoArakiCoeff_eq_one_iff (r s j : ℕ) :
    kudoArakiCoeff r s j = 1 ↔
      r ≤ 2 * j ∧ s + 1 ≤ j ∧ (j - s - 1).choose (2 * j - r) % 2 = 1 := by
  rw [kudoArakiCoeff_def]; split_ifs with h
  · rw [← ZMod.natCast_mod _ 2]
    rcases Nat.mod_two_eq_zero_or_one ((j - s - 1).choose (2 * j - r)) with hm | hm
    · rw [hm, Nat.cast_zero]
      exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun ⟨_, _, h1⟩ ↦ by omega⟩
    · rw [hm, Nat.cast_one]; exact ⟨fun _ ↦ ⟨h.1, h.2, rfl⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun ⟨hr, hs, _⟩ ↦ (h ⟨hr, hs⟩).elim⟩

/-- Parity characterization of `kudoArakiCoeff r s j = 0`. -/
theorem kudoArakiCoeff_eq_zero_iff (r s j : ℕ) :
    kudoArakiCoeff r s j = 0 ↔
      ¬ (r ≤ 2 * j ∧ s + 1 ≤ j) ∨ (j - s - 1).choose (2 * j - r) % 2 = 0 := by
  rw [kudoArakiCoeff_def]; split_ifs with h
  · rw [← ZMod.natCast_mod _ 2]
    rcases Nat.mod_two_eq_zero_or_one ((j - s - 1).choose (2 * j - r)) with hm | hm
    · rw [hm, Nat.cast_zero]; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
    · rw [hm, Nat.cast_one]
      exact ⟨fun h1 ↦ absurd h1 one_ne_zero,
        fun h0 ↦ h0.elim (fun hn ↦ (hn h).elim) (by omega)⟩
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩

/-- Nonvanishing of `kudoArakiCoeff r s j` forces $r \le 2 j$. -/
theorem le_two_mul_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    r ≤ 2 * j := by by_contra hlt; exact h (kudoArakiCoeff_eq_zero_of_lt s (by omega))

/-- Nonvanishing of `kudoArakiCoeff r s j` forces $s + 1 \le j$. -/
theorem succ_le_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    s + 1 ≤ j := by by_contra hle; exact h (kudoArakiCoeff_eq_zero_of_le r (by omega))

/-- Nonvanishing of `kudoArakiCoeff r s j` forces $j \le r - s - 1$. -/
theorem le_sub_sub_one_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    j ≤ r - s - 1 := by
  have hr := le_two_mul_of_kudoArakiCoeff_ne_zero h
  have hs := succ_le_of_kudoArakiCoeff_ne_zero h
  rw [kudoArakiCoeff_of_le hr hs] at h
  have : 2 * j - r ≤ j - s - 1 := by
    by_contra hlt; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at h; exact h rfl
  omega

/-- Nonvanishing of `kudoArakiCoeff r s j` forces $2 s + 2 \le r$. -/
theorem two_mul_add_two_le_of_kudoArakiCoeff_ne_zero {r s j : ℕ}
    (h : kudoArakiCoeff r s j ≠ 0) : 2 * s + 2 ≤ r := by
  have := succ_le_of_kudoArakiCoeff_ne_zero h
  have := le_sub_sub_one_of_kudoArakiCoeff_ne_zero h; omega

/-- Nonvanishing of `kudoArakiCoeff r s j` forces $j < r + s$. -/
theorem lt_add_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    j < r + s := by
  have := le_sub_sub_one_of_kudoArakiCoeff_ne_zero h
  have := two_mul_add_two_le_of_kudoArakiCoeff_ne_zero h; omega

/-- Degree preservation `(r + s - j) + j = r + s` whenever `kudoArakiCoeff r s j ≠ 0`. -/
theorem add_sub_add_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    (r + s - j) + j = r + s := by have := lt_add_of_kudoArakiCoeff_ne_zero h; omega

/-- Strict leading reduction `r + s - j < r` whenever `kudoArakiCoeff r s j ≠ 0`. -/
theorem add_sub_lt_left_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    r + s - j < r := by
  have := succ_le_of_kudoArakiCoeff_ne_zero h
  have := two_mul_add_two_le_of_kudoArakiCoeff_ne_zero h; omega

/-- Strict allowability `r + s - j < 2 * j` whenever `kudoArakiCoeff r s j ≠ 0`. -/
theorem add_sub_lt_two_mul_of_kudoArakiCoeff_ne_zero {r s j : ℕ}
    (h : kudoArakiCoeff r s j ≠ 0) : r + s - j < 2 * j :=
  lt_of_lt_of_le (add_sub_lt_left_of_kudoArakiCoeff_ne_zero h)
    (le_two_mul_of_kudoArakiCoeff_ne_zero h)

/-- $2$-allowability `IsAllowableStep 2 (r + s - j) j` whenever `kudoArakiCoeff r s j ≠ 0`. -/
theorem isAllowableStep_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    IsAllowableStep 2 (r + s - j) j := Nat.le_of_lt (add_sub_lt_two_mul_of_kudoArakiCoeff_ne_zero h)

/-- Excess bound on `[r + s - j, j]` whenever `kudoArakiCoeff r s j ≠ 0`. -/
theorem rewritten_sub_le_of_kudoArakiCoeff_ne_zero {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    ((r + s - j : ℕ) : ℤ) - (j : ℤ) ≤ (r : ℤ) - (s : ℤ) - 2 := by
  have := succ_le_of_kudoArakiCoeff_ne_zero h
  have := lt_add_of_kudoArakiCoeff_ne_zero h; omega

/-- Whenever $2 s < r$ and $r \le 2 j$, the lower bound $s + 1 \le j$ holds automatically. -/
theorem succ_le_of_two_mul_lt_of_le_two_mul {r s j : ℕ} (hrs : 2 * s < r) (hrj : r ≤ 2 * j) :
    s + 1 ≤ j := by omega

/-- Dyadic shift range equivalence: for $r + s < M$ and $j \le r + s$,
$M - j \le (2 M - r) / 2 \iff r \le 2 j$. -/
theorem sub_le_div_two_iff_le_two_mul {r s j M : ℕ} (hM : r + s < M) (hj : j ≤ r + s) :
    M - j ≤ (2 * M - r) / 2 ↔ r ≤ 2 * j := by omega

/-- Dyadic shift coefficient bridge: for $2 s < r$, $r + s < M$, $j \le r + s$, and $r \le 2 j$,
$c_{\mathrm{KA}}(r, s, j) = c_{\mathrm{Adem}}(2 M - r, M - s, M - j)$. -/
theorem kudoArakiCoeff_eq_ademCoeff_shift {r s j M : ℕ} (hrs : 2 * s < r) (hM : r + s < M)
    (hj : j ≤ r + s) (hrj : r ≤ 2 * j) :
    kudoArakiCoeff r s j = ademCoeff (2 * M - r) (M - s) (M - j) := by
  rw [kudoArakiCoeff_of_le hrj (succ_le_of_two_mul_lt_of_le_two_mul hrs hrj), ademCoeff_def]
  congr 2 <;> omega

/-- Universal vanishing along $r = 2 s + 1$: $c_{\mathrm{KA}}(2 s + 1, s, j) = 0$. -/
@[simp, grind =] theorem kudoArakiCoeff_two_mul_add_one (s j : ℕ) :
    kudoArakiCoeff (2 * s + 1) s j = 0 := by
  by_contra hne; have := two_mul_add_two_le_of_kudoArakiCoeff_ne_zero hne; omega

/-- Low-degree Kudo–Araki evaluation $c_{\mathrm{KA}}(4, 1, 2) = 1$. -/
@[simp, grind =] theorem kudoArakiCoeff_four_one_two : kudoArakiCoeff 4 1 2 = 1 := by decide

/-- Outside $j = 2$, $c_{\mathrm{KA}}(4, 1, j) = 0$. -/
theorem kudoArakiCoeff_four_one_eq_zero_of_ne {j : ℕ} (hj : j ≠ 2) :
    kudoArakiCoeff 4 1 j = 0 := by
  by_contra hne; have := succ_le_of_kudoArakiCoeff_ne_zero hne
  have := le_sub_sub_one_of_kudoArakiCoeff_ne_zero hne; omega

/-- Low-degree Kudo–Araki evaluation $c_{\mathrm{KA}}(5, 1, 3) = 1$. -/
@[simp, grind =] theorem kudoArakiCoeff_five_one_three : kudoArakiCoeff 5 1 3 = 1 := by decide

/-- Outside $j = 3$, $c_{\mathrm{KA}}(5, 1, j) = 0$. -/
theorem kudoArakiCoeff_five_one_eq_zero_of_ne {j : ℕ} (hj : j ≠ 3) :
    kudoArakiCoeff 5 1 j = 0 := by
  by_contra hne; have := le_two_mul_of_kudoArakiCoeff_ne_zero hne
  have := le_sub_sub_one_of_kudoArakiCoeff_ne_zero hne; omega
end KudoArakiCoefficients
section DoublingPrefix
/-- Length-$m$ doubling prefix $D_m(d) = [2^{m-1} d, \dots, 2 d, d]$ on $d \in \mathbb{N}$. -/
def doublingPrefix (d : ℕ) : ℕ → List ℕ
  | 0 => [] | m + 1 => (2 ^ m * d) :: doublingPrefix d m

/-- The length-$0$ doubling prefix `doublingPrefix d 0` is `[]`. -/
@[simp, grind =] lemma doublingPrefix_zero (d : ℕ) : doublingPrefix d 0 = [] := rfl

/-- Successor recursion for the doubling prefix `doublingPrefix d (m + 1)`. -/
@[simp, grind =] lemma doublingPrefix_succ (d m : ℕ) :
    doublingPrefix d (m + 1) = (2 ^ m * d) :: doublingPrefix d m := rfl

/-- `doublingPrefix d m` has length $m$. -/
@[simp, grind =] theorem length_doublingPrefix (d m : ℕ) : (doublingPrefix d m).length = m := by
  induction m <;> [rfl; simp [*]]

/-- The total degree of `doublingPrefix d m` equals $(2^m - 1) d$. -/
@[simp, grind =] theorem multiIndexDegree_doublingPrefix (d m : ℕ) :
    multiIndexDegree (doublingPrefix d m) = (2 ^ m - 1) * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [doublingPrefix_succ, multiIndexDegree_cons, ih]
    have := Nat.le_mul_of_pos_left d (Nat.two_pow_pos m)
    have := Nat.le_mul_of_pos_left d (Nat.two_pow_pos (m + 1))
    have hpow : 2 ^ (m + 1) * d = 2 ^ m * d + 2 ^ m * d := by ring
    rw [Nat.sub_one_mul, Nat.sub_one_mul, hpow]; omega

/-- Every doubling prefix `doublingPrefix d m` is $2$-allowable. -/
theorem isAllowableMultiIndex_doublingPrefix (d m : ℕ) :
    IsAllowableMultiIndex 2 (doublingPrefix d m) := by
  induction m with
  | zero => exact isAllowableMultiIndex_nil 2
  | succ m ih =>
    rcases m with _ | k
    · exact isAllowableMultiIndex_singleton 2 (2 ^ 0 * d)
    · rw [doublingPrefix_succ, doublingPrefix_succ, isAllowableMultiIndex_cons_cons_iff]
      refine ⟨?_, ih⟩; rw [isAllowableStep_iff]
      have hpow : 2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by ring
      omega
end DoublingPrefix
section IteratedWordAction
/-- Iterated additive Dyer–Lashof word operation $Q^I \colon A \to+ A$. -/
def dyerLashofWord {A : Type*} [CommSemiring A] [DyerLashofOps A] : List ℕ → (A →+ A)
  | [] => AddMonoidHom.id A | r :: I' => (DyerLashofOps.dyerLashof r).comp (dyerLashofWord I')

/-- Definitional recursion for the iterated additive Dyer–Lashof word `dyerLashofWord`. -/
lemma dyerLashofWord_def {A : Type*} [CommSemiring A] [DyerLashofOps A] (I : List ℕ) :
    dyerLashofWord (A := A) I = match I with
      | [] => AddMonoidHom.id A
      | r :: I' => (DyerLashofOps.dyerLashof r).comp (dyerLashofWord I') := by cases I <;> rfl

/-- The empty word acts as the identity on any `DyerLashofOps` algebra. -/
@[simp, grind =] theorem dyerLashofWord_nil_apply {A : Type*} [CommSemiring A] [DyerLashofOps A]
    (x : A) : dyerLashofWord [] x = x := rfl

/-- Cons recursion for evaluating `dyerLashofWord` on an element `x`. -/
@[simp, grind =] theorem dyerLashofWord_cons_apply {A : Type*} [CommSemiring A] [DyerLashofOps A]
    (r : ℕ) (I' : List ℕ) (x : A) :
    dyerLashofWord (r :: I') x = DyerLashofOps.dyerLashof r (dyerLashofWord I' x) := rfl

/-- Word concatenation corresponds to composition of iterated Dyer–Lashof operations. -/
@[simp, grind =] theorem dyerLashofWord_append_apply {A : Type*} [CommSemiring A] [DyerLashofOps A]
    (I J : List ℕ) (x : A) :
    dyerLashofWord (I ++ J) x = dyerLashofWord I (dyerLashofWord J x) := by
  induction I <;> [rfl; simp [*]]

/-- Over a commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $A$, $Q^s$ as a linear endomorphism. -/
def DyerLashofOps.dyerLashofLinear {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (s : ℕ) : A →ₗ[ZMod 2] A :=
  (DyerLashofOps.dyerLashof s).toZModLinearMap 2

/-- Evaluation of the $\mathbb{Z}/2\mathbb{Z}$-linear endomorphism
`DyerLashofOps.dyerLashofLinear s` agrees with `DyerLashofOps.dyerLashof s`. -/
@[simp, grind =] lemma DyerLashofOps.dyerLashofLinear_apply {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] (s : ℕ) (x : A) :
    DyerLashofOps.dyerLashofLinear s x = DyerLashofOps.dyerLashof s x := rfl

/-- Over a commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $A$, $Q^I$ as a linear endomorphism. -/
def dyerLashofWordLinear {A : Type*} [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A]
    (I : List ℕ) : A →ₗ[ZMod 2] A := (dyerLashofWord I).toZModLinearMap 2

/-- Evaluation of the $\mathbb{Z}/2\mathbb{Z}$-linear endomorphism `dyerLashofWordLinear I`
agrees with `dyerLashofWord I`. -/
@[simp, grind =] lemma dyerLashofWordLinear_apply {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (I : List ℕ) (x : A) : dyerLashofWordLinear I x = dyerLashofWord I x := rfl
end IteratedWordAction
section GradedDyerLashofAndKudoAraki
/-- $\mathbb{N}$-indexed family of homogeneous $\mathbb{Z}/2\mathbb{Z}$-submodules on $A$. -/
class DyerLashofGrading (A : Type*) [CommRing A] [Algebra (ZMod 2) A] where
  /-- The homogeneous submodule $A_d \le A$ in degree $d \in \mathbb{N}$. -/
  dlHomogeneous : ℕ → Submodule (ZMod 2) A
export DyerLashofGrading (dlHomogeneous)
/-- Mixin characterizing an unstable graded Dyer–Lashof algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
class IsUnstableDyerLashofAlgebra (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] [DyerLashofGrading A] : Prop where
  /-- Multiplicative unit lies in degree $0$: $1 \in A_0$. -/
  one_mem_dlHomogeneous_zero : (1 : A) ∈ dlHomogeneous (A := A) 0
  /-- Homogeneous multiplication adds degrees: $A_d \cdot A_e \subseteq A_{d+e}$. -/
  mul_mem_dlHomogeneous : ∀ {d e : ℕ} {x y : A},
    x ∈ dlHomogeneous d → y ∈ dlHomogeneous e → x * y ∈ dlHomogeneous (d + e)
  /-- $Q^s$ shifts homogeneous degree by $s$: $Q^s(A_d) \subseteq A_{d+s}$. -/
  dyerLashof_mem_dlHomogeneous : ∀ (s : ℕ) {d : ℕ} {x : A},
    x ∈ dlHomogeneous d → DyerLashofOps.dyerLashof s x ∈ dlHomogeneous (d + s)
  /-- Instability vanishing below the class degree: $s < d \implies Q^s(x) = 0$ on $A_d$. -/
  dyerLashof_eq_zero_of_lt : ∀ {s d : ℕ} {x : A},
    s < d → x ∈ dlHomogeneous d → DyerLashofOps.dyerLashof s x = 0
  /-- Instability squaring in the top unstable degree: $x \in A_d \implies Q^d(x) = x^2$. -/
  dyerLashof_self_eq_sq : ∀ {d : ℕ} {x : A},
    x ∈ dlHomogeneous d → DyerLashofOps.dyerLashof d x = x ^ 2

/-- Unbundled characterization of `AlgebraicTopology.IsUnstableDyerLashofAlgebra`. -/
@[grind =] theorem isUnstableDyerLashofAlgebra_iff (A : Type*) [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A] :
    IsUnstableDyerLashofAlgebra A ↔
      (1 : A) ∈ dlHomogeneous (A := A) 0 ∧
      (∀ {d e : ℕ} {x y : A},
        x ∈ dlHomogeneous d → y ∈ dlHomogeneous e → x * y ∈ dlHomogeneous (d + e)) ∧
      (∀ (s : ℕ) {d : ℕ} {x : A},
        x ∈ dlHomogeneous d → DyerLashofOps.dyerLashof s x ∈ dlHomogeneous (d + s)) ∧
      (∀ {s d : ℕ} {x : A},
        s < d → x ∈ dlHomogeneous d → DyerLashofOps.dyerLashof s x = 0) ∧
      (∀ {d : ℕ} {x : A},
        x ∈ dlHomogeneous d → DyerLashofOps.dyerLashof d x = x ^ 2) :=
  ⟨fun h ↦ ⟨h.one_mem_dlHomogeneous_zero, h.mul_mem_dlHomogeneous,
    h.dyerLashof_mem_dlHomogeneous, h.dyerLashof_eq_zero_of_lt, h.dyerLashof_self_eq_sq⟩,
   fun ⟨h1, hmul, hmem, hlt, hsq⟩ ↦ ⟨h1, hmul, hmem, hlt, hsq⟩⟩

/-- In an unstable graded Dyer–Lashof algebra, $Q^I$ maps $A_d$ into $A_{d + \deg(I)}$. -/
theorem dyerLashofWord_mem_dlHomogeneous {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A]
    (I : List ℕ) {d : ℕ} {x : A} (hx : x ∈ dlHomogeneous d) :
    dyerLashofWord I x ∈ dlHomogeneous (d + multiIndexDegree I) := by
  induction I with
  | nil => simpa using hx
  | cons r I' ih =>
    rw [dyerLashofWord_cons_apply, multiIndexDegree_cons]
    exact (by omega : (d + multiIndexDegree I') + r = d + (r + multiIndexDegree I')) ▸
      IsUnstableDyerLashofAlgebra.dyerLashof_mem_dlHomogeneous r ih

/-- Excess vanishing: if $x \in A_d$ and $I$ fails `HasAllowableExcessGe d`, then $Q^I(x) = 0$. -/
theorem dyerLashofWord_eq_zero_of_not_hasAllowableExcessGe {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A]
    {I : List ℕ} {d : ℕ} {x : A} (hx : x ∈ dlHomogeneous d)
    (hI : ¬ HasAllowableExcessGe d I) : dyerLashofWord I x = 0 := by
  rcases I with _ | ⟨r, I'⟩
  · exact (hI trivial).elim
  · rw [hasAllowableExcessGe_cons, not_le] at hI; rw [dyerLashofWord_cons_apply]
    exact IsUnstableDyerLashofAlgebra.dyerLashof_eq_zero_of_lt (by omega)
      (dyerLashofWord_mem_dlHomogeneous I' hx)

/-- Iterated squaring along the doubling prefix: for $x \in A_d$, $Q^{D_m(d)}(x) = x^{2^m}$. -/
theorem dyerLashofWord_doublingPrefix_eq_pow {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A]
    {d : ℕ} {x : A} (hx : x ∈ dlHomogeneous d) (m : ℕ) :
    dyerLashofWord (doublingPrefix d m) x = x ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : dyerLashofWord (doublingPrefix d m) x ∈ dlHomogeneous (2 ^ m * d) := by
      have hm := dyerLashofWord_mem_dlHomogeneous (doublingPrefix d m) hx
      rw [multiIndexDegree_doublingPrefix] at hm
      have := Nat.le_mul_of_pos_left d (Nat.two_pow_pos m)
      exact (by rw [Nat.sub_one_mul]; omega : d + (2 ^ m - 1) * d = 2 ^ m * d) ▸ hm
    rw [doublingPrefix_succ, dyerLashofWord_cons_apply,
      IsUnstableDyerLashofAlgebra.dyerLashof_self_eq_sq hmem, ih, ← pow_mul, ← pow_succ]

/-- $\mathbb{Z}/2\mathbb{Z}$-linear homological power operations $Q^s \colon M \to M$. -/
class KudoArakiOps (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] where
  /-- The $s$-th $\mathbb{Z}/2\mathbb{Z}$-linear Kudo–Araki operation $Q^s \colon M \to M$. -/
  kudoArakiQ : ℕ → (M →ₗ[ZMod 2] M)
export KudoArakiOps (kudoArakiQ)
/-- Mixin characterizing a Kudo–Araki module over $\mathbb{Z}/2\mathbb{Z}$. -/
class IsKudoArakiModule (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] [KudoArakiOps M] :
    Prop where
  /-- Kudo–Araki–May Adem relation for non-allowable adjacent pairs $r > 2 s$. -/
  kudoAraki_adem : ∀ {r s : ℕ}, 2 * s < r → ∀ x : M, kudoArakiQ r (kudoArakiQ s x) =
    ∑ j ∈ Finset.range (r + s + 1),
      kudoArakiCoeff r s j • kudoArakiQ (r + s - j) (kudoArakiQ j x)

/-- Unbundled characterization of `AlgebraicTopology.IsKudoArakiModule`. -/
@[grind =] theorem isKudoArakiModule_iff (M : Type*) [AddCommGroup M] [Module (ZMod 2) M]
    [KudoArakiOps M] : IsKudoArakiModule M ↔ ∀ {r s : ℕ}, 2 * s < r → ∀ x : M,
      kudoArakiQ r (kudoArakiQ s x) =
        ∑ j ∈ Finset.range (r + s + 1),
          kudoArakiCoeff r s j • kudoArakiQ (r + s - j) (kudoArakiQ j x) :=
  ⟨fun h ↦ h.kudoAraki_adem, fun h ↦ ⟨h⟩⟩

/-- Mixin characterizing a Kudo–Araki Dyer–Lashof algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
class IsKudoArakiAlgebra (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A] :
    Prop where
  /-- Kudo–Araki–May Adem relation on `DyerLashofOps.dyerLashof` for $r > 2 s$. -/
  dyerLashof_adem : ∀ {r s : ℕ}, 2 * s < r → ∀ x : A,
    DyerLashofOps.dyerLashof r (DyerLashofOps.dyerLashof s x) =
      ∑ j ∈ Finset.range (r + s + 1),
        kudoArakiCoeff r s j •
          DyerLashofOps.dyerLashof (r + s - j) (DyerLashofOps.dyerLashof j x)

/-- Unbundled characterization of `AlgebraicTopology.IsKudoArakiAlgebra`. -/
@[grind =] theorem isKudoArakiAlgebra_iff (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] : IsKudoArakiAlgebra A ↔ ∀ {r s : ℕ}, 2 * s < r → ∀ x : A,
      DyerLashofOps.dyerLashof r (DyerLashofOps.dyerLashof s x) =
        ∑ j ∈ Finset.range (r + s + 1),
          kudoArakiCoeff r s j •
            DyerLashofOps.dyerLashof (r + s - j) (DyerLashofOps.dyerLashof j x) :=
  ⟨fun h ↦ h.dyerLashof_adem, fun h ↦ ⟨h⟩⟩

/-- `KudoArakiOps` induced on a commutative $\mathbb{Z}/2\mathbb{Z}$-algebra by `DyerLashofOps`. -/
@[instance_reducible]
def DyerLashofOps.toKudoArakiOps (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A] :
    KudoArakiOps A where kudoArakiQ := DyerLashofOps.dyerLashofLinear

attribute [local instance] DyerLashofOps.toKudoArakiOps in
/-- Under `DyerLashofOps.toKudoArakiOps`, `kudoArakiQ s` evaluates to
`DyerLashofOps.dyerLashof s`. -/
@[simp, grind =] lemma DyerLashofOps.toKudoArakiOps_kudoArakiQ {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] (s : ℕ) (x : A) :
    kudoArakiQ (M := A) s x = DyerLashofOps.dyerLashof s x := rfl

attribute [local instance] DyerLashofOps.toKudoArakiOps in
/-- `IsKudoArakiAlgebra A` is equivalent to `IsKudoArakiModule A` under `toKudoArakiOps`. -/
theorem isKudoArakiAlgebra_iff_isKudoArakiModule (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] : IsKudoArakiAlgebra A ↔ IsKudoArakiModule A :=
  ⟨fun h ↦ ⟨h.dyerLashof_adem⟩, fun h ↦ ⟨h.kudoAraki_adem⟩⟩

attribute [local instance] DyerLashofOps.toKudoArakiOps in
/-- Every Kudo–Araki Dyer–Lashof algebra is a Kudo–Araki module via `toKudoArakiOps`. -/
theorem IsKudoArakiAlgebra.isKudoArakiModule {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (h : IsKudoArakiAlgebra A) : IsKudoArakiModule A :=
  (isKudoArakiAlgebra_iff_isKudoArakiModule A).mp h
section LowDegreeKudoAraki
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [KudoArakiOps M] [IsKudoArakiModule M]
/-- In any Kudo–Araki module, $Q^{2 s + 1}(Q^s(x)) = 0$. -/
@[simp, grind =] theorem kudoArakiQ_two_mul_add_one_apply (s : ℕ) (x : M) :
    kudoArakiQ (2 * s + 1) (kudoArakiQ s x) = 0 := by
  rw [IsKudoArakiModule.kudoAraki_adem (by omega : 2 * s < 2 * s + 1) x]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Low-degree Kudo–Araki vanishing $Q^1(Q^0(x)) = 0$. -/
theorem kudoArakiQ_one_zero_apply (x : M) : kudoArakiQ 1 (kudoArakiQ 0 x) = 0 :=
  kudoArakiQ_two_mul_add_one_apply 0 x

/-- Low-degree Kudo–Araki vanishing $Q^3(Q^1(x)) = 0$. -/
theorem kudoArakiQ_three_one_apply (x : M) : kudoArakiQ 3 (kudoArakiQ 1 x) = 0 :=
  kudoArakiQ_two_mul_add_one_apply 1 x

/-- Low-degree Kudo–Araki vanishing $Q^5(Q^2(x)) = 0$. -/
theorem kudoArakiQ_five_two_apply (x : M) : kudoArakiQ 5 (kudoArakiQ 2 x) = 0 :=
  kudoArakiQ_two_mul_add_one_apply 2 x

/-- Low-degree Kudo–Araki relation $Q^4(Q^1(x)) = Q^3(Q^2(x))$. -/
theorem kudoArakiQ_four_one_apply (x : M) :
    kudoArakiQ 4 (kudoArakiQ 1 x) = kudoArakiQ 3 (kudoArakiQ 2 x) := by
  rw [IsKudoArakiModule.kudoAraki_adem (by decide : 2 * 1 < 4) x, Finset.sum_eq_single 2]
  · simp
  · intro _ _ hj; rw [kudoArakiCoeff_four_one_eq_zero_of_ne hj, zero_smul]
  · intro hmem; exact (hmem (by decide)).elim

/-- Low-degree Kudo–Araki relation $Q^5(Q^1(x)) = Q^3(Q^3(x))$. -/
theorem kudoArakiQ_five_one_apply (x : M) :
    kudoArakiQ 5 (kudoArakiQ 1 x) = kudoArakiQ 3 (kudoArakiQ 3 x) := by
  rw [IsKudoArakiModule.kudoAraki_adem (by decide : 2 * 1 < 5) x, Finset.sum_eq_single 3]
  · simp
  · intro _ _ hj; rw [kudoArakiCoeff_five_one_eq_zero_of_ne hj, zero_smul]
  · intro hmem; exact (hmem (by decide)).elim
end LowDegreeKudoAraki
/-- Identity `KudoArakiOps` structure $Q^s = \mathrm{id}_M$, serving as a non-tautology witness. -/
@[instance_reducible]
def idKudoArakiOps (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] : KudoArakiOps M where
  kudoArakiQ _ := LinearMap.id

attribute [local instance] idKudoArakiOps in
/-- Under `idKudoArakiOps`, every operation `kudoArakiQ s` acts as the identity. -/
@[simp, grind =] lemma idKudoArakiOps_kudoArakiQ {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (s : ℕ) (x : M) : kudoArakiQ (M := M) s x = x := rfl

attribute [local instance] idKudoArakiOps in
/-- Non-tautology witness: on any nontrivial $\mathbb{Z}/2\mathbb{Z}$-module $M$,
$Q^s = \mathrm{id}_M$ fails `IsKudoArakiModule`. -/
theorem not_isKudoArakiModule_id (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] [Nontrivial M] :
    ¬ IsKudoArakiModule M := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have h0 := kudoArakiQ_one_zero_apply v
  simp only [idKudoArakiOps_kudoArakiQ] at h0; exact hv h0

/-- Frobenius squaring `DyerLashofOps` model on $A$: $Q^0(x) = x^2$ and $Q^{s+1}(x) = 0$. -/
@[instance_reducible]
def frobeniusDyerLashofOps (A : Type*) [CommRing A] [Algebra (ZMod 2) A] : DyerLashofOps A where
  dyerLashof
    | 0 =>
      { toFun := fun x ↦ x ^ 2, map_zero' := zero_pow (by decide)
        map_add' := fun x y ↦ by
          have h2 : (2 : A) = 0 := by
            rw [← map_ofNat (algebraMap (ZMod 2) A) 2]; exact map_zero _
          calc (x + y) ^ 2 = x ^ 2 + (2 : A) * (x * y) + y ^ 2 := by ring
            _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero] }
    | _ + 1 => 0
  dyerLashof_zero_one := one_pow 2
  dyerLashof_pos_one {s} hs := by obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl
  dyerLashof_mul s _ _ := by
    cases s with
    | zero => simp [mul_pow]
    | succ _ =>
      change (0 : A) = _; symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases r with _ | _ <;> [simp; exact zero_mul _]

/-- Degree-$0$ concentrated `DyerLashofGrading` on $A$: $A_0 = \top$ and $A_{d+1} = \bot$. -/
@[instance_reducible]
def degreeZeroDyerLashofGrading (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    DyerLashofGrading A where dlHomogeneous | 0 => ⊤ | _ + 1 => ⊥

attribute [local instance] frobeniusDyerLashofOps degreeZeroDyerLashofGrading in
/-- On any commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $A$ concentrated in degree $0$, Frobenius
squaring $Q^0(x) = x^2$, $Q^{s+1}(x) = 0$ forms an unstable graded Dyer–Lashof algebra. -/
theorem isUnstableDyerLashofAlgebra_frobenius (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    IsUnstableDyerLashofAlgebra A where
  one_mem_dlHomogeneous_zero := Submodule.mem_top
  mul_mem_dlHomogeneous {d e x y} hx hy := by
    rcases d with _ | _
    · rcases e with _ | _
      · exact Submodule.mem_top
      · change y ∈ (⊥ : Submodule (ZMod 2) A) at hy; simp only [Submodule.mem_bot] at hy
        rw [hy, mul_zero]; exact zero_mem _
    · change x ∈ (⊥ : Submodule (ZMod 2) A) at hx; simp only [Submodule.mem_bot] at hx
      rw [hx, zero_mul]; exact zero_mem _
  dyerLashof_mem_dlHomogeneous s {d x} hx := by
    rcases d with _ | _
    · rcases s with _ | _ <;> [exact Submodule.mem_top; exact zero_mem _]
    · change x ∈ (⊥ : Submodule (ZMod 2) A) at hx; simp only [Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _
  dyerLashof_eq_zero_of_lt {_ d x} hlt hx := by
    rcases d with _ | _
    · omega
    · change x ∈ (⊥ : Submodule (ZMod 2) A) at hx; simp only [Submodule.mem_bot] at hx
      rw [hx, map_zero]
  dyerLashof_self_eq_sq {d x} hx := by
    rcases d with _ | _
    · rfl
    · change x ∈ (⊥ : Submodule (ZMod 2) A) at hx; simp only [Submodule.mem_bot] at hx
      rw [hx, map_zero, zero_pow (by decide)]

attribute [local instance] frobeniusDyerLashofOps in
/-- On any commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $A$, Frobenius squaring $Q^0(x) = x^2$,
$Q^{s+1}(x) = 0$ forms a Kudo–Araki Dyer–Lashof algebra. -/
theorem isKudoArakiAlgebra_frobenius (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    IsKudoArakiAlgebra A where
  dyerLashof_adem {r s} hrs _ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    change (0 : A) = _; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h0 : kudoArakiCoeff (k + 1) s j = 0
    · rw [h0, zero_smul]
    · obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le'
        (by have := succ_le_of_kudoArakiCoeff_ne_zero h0; omega : 1 ≤ j)
      change _ • DyerLashofOps.dyerLashof _ 0 = 0; rw [map_zero, smul_zero]

/-- Trivial `DyerLashofOps` with $Q^0 = \mathrm{id}_A$ and $Q^{s+1} = 0$, serving as a
non-tautology witness for `IsUnstableDyerLashofAlgebra`. -/
@[instance_reducible]
def idZeroDyerLashofOps (A : Type*) [CommSemiring A] : DyerLashofOps A where
  dyerLashof | 0 => AddMonoidHom.id A | _ + 1 => 0
  dyerLashof_zero_one := rfl
  dyerLashof_pos_one {s} hs := by obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl
  dyerLashof_mul s _ _ := by
    cases s with
    | zero => simp
    | succ _ =>
      change (0 : A) = _; symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases r with _ | _ <;> [simp; exact zero_mul _]

attribute [local instance] idZeroDyerLashofOps in
/-- Non-tautology witness: on any commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $A$ with a nonzero
degree-$1$ element, `idZeroDyerLashofOps` violates `IsUnstableDyerLashofAlgebra`. -/
theorem not_isUnstableDyerLashofAlgebra_idZero (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofGrading A] (hpos : ∃ x ∈ dlHomogeneous (A := A) 1, x ≠ 0) :
    ¬ IsUnstableDyerLashofAlgebra A := by
  intro h; obtain ⟨x, hx, hne⟩ := hpos
  exact hne (h.dyerLashof_eq_zero_of_lt (by decide : 0 < 1) hx)
end GradedDyerLashofAndKudoAraki
namespace SteenrodHomology
open scoped SteenrodHomology
/-- Scoped topological `DyerLashofGrading` instance on
$\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$ given by
`MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) steenrodWeight`. -/
noncomputable scoped instance instDyerLashofGrading : DyerLashofGrading SteenrodHomology where
  dlHomogeneous := MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) steenrodWeight

/-- Membership in the degree-$d$ homogeneous submodule of `SteenrodHomology` coincides with
weighted homogeneity of degree $d$ under `steenrodWeight`. -/
@[simp, grind =] lemma mem_dlHomogeneous_iff (d : ℕ) (f : SteenrodHomology) :
    f ∈ dlHomogeneous d ↔ f.IsWeightedHomogeneous steenrodWeight d :=
  MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) steenrodWeight d f

private lemma isDyerLashofSeries_one :
    IsDyerLashofSeries 0 (1 : SteenrodHomology)
      (DyerLashofOps.totalSeries (1 : SteenrodHomology)) := by
  rw [map_one, isDyerLashofSeries_iff]; refine ⟨fun s ↦ ?_, fun s hs ↦ by omega, by simp⟩
  rcases s with _ | _ <;> [simp [MvPolynomial.isWeightedHomogeneous_one];
    simp [PowerSeries.coeff_one, MvPolynomial.isWeightedHomogeneous_zero]]

private lemma isDyerLashofSeries_X_pow (k : ℕ) : ∀ b : ℕ,
    IsDyerLashofSeries (b * steenrodWeight k) (MvPolynomial.X k ^ b)
      (DyerLashofOps.totalSeries (MvPolynomial.X k ^ b : SteenrodHomology))
  | 0 => by simpa using isDyerLashofSeries_one
  | b + 1 => by
    have hdeg : (b + 1) * steenrodWeight k = b * steenrodWeight k + steenrodWeight k := by ring
    have hX : IsDyerLashofSeries (steenrodWeight k) (MvPolynomial.X k)
        (DyerLashofOps.totalSeries (MvPolynomial.X k : SteenrodHomology)) := by
      have hts : DyerLashofOps.totalSeries (MvPolynomial.X k : SteenrodHomology) =
          steenrodGenSeries (k + 1) := by
        ext s; rw [DyerLashofOps.coeff_totalSeries, dyerLashof_eq_mvPolyDyerLashof,
          mvPolyDyerLashof_X, steenrodGenQ_def]
      rw [hts, ← xi_succ, steenrodWeight_def]
      exact isDyerLashofSeries_steenrodGenSeries (i := k + 1) (by omega)
    rw [hdeg, pow_succ, map_mul]; exact (isDyerLashofSeries_X_pow k b).mul hX

private lemma isDyerLashofSeries_monomial (m : ℕ →₀ ℕ) (r : ZMod 2) :
    IsDyerLashofSeries (Finsupp.weight steenrodWeight m) (MvPolynomial.monomial m r)
      (DyerLashofOps.totalSeries (MvPolynomial.monomial m r)) := by
  induction m using Finsupp.induction with
  | zero =>
    have hC : MvPolynomial.monomial (0 : ℕ →₀ ℕ) r = MvPolynomial.C r := rfl
    rw [map_zero, hC]; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl
    · rw [map_zero, map_zero]; exact IsDyerLashofSeries.zero 0
    · rw [map_one]; exact isDyerLashofSeries_one
  | single_add k b s _ _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single k b + s) r =
        MvPolynomial.X k ^ b * MvPolynomial.monomial s r := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [map_add, Finsupp.weight_single, smul_eq_mul, hmon, map_mul]
    exact (isDyerLashofSeries_X_pow k b).mul ih

private lemma isDyerLashofSeries_totalSeries {d : ℕ} {f : SteenrodHomology}
    (hf : f.IsWeightedHomogeneous steenrodWeight d) :
    IsDyerLashofSeries d f (DyerLashofOps.totalSeries f) :=
  MvPolynomial.IsWeightedHomogeneous.induction_on
    (motive := fun p _ ↦ IsDyerLashofSeries d p (DyerLashofOps.totalSeries p))
    (by rw [map_zero]; exact IsDyerLashofSeries.zero d)
    (fun _ _ _ _ ihp ihq ↦ by rw [map_add]; exact ihp.add ihq)
    (fun m r hm ↦ by rw [← hm]; exact isDyerLashofSeries_monomial m r) hf

/-- Scoped `IsUnstableDyerLashofAlgebra` instance on the dual Steenrod homology algebra
$\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$ equipped with Steinberger's Dyer–Lashof
operations and topological weight grading. -/
scoped instance instIsUnstableDyerLashofAlgebra :
    IsUnstableDyerLashofAlgebra SteenrodHomology where
  one_mem_dlHomogeneous_zero := MvPolynomial.isWeightedHomogeneous_one (ZMod 2) steenrodWeight
  mul_mem_dlHomogeneous hx hy := hx.mul hy
  dyerLashof_mem_dlHomogeneous s {_ _} hx := by
    rw [mem_dlHomogeneous_iff, ← DyerLashofOps.coeff_totalSeries]
    exact (isDyerLashofSeries_totalSeries hx).homog s
  dyerLashof_eq_zero_of_lt hlt hx := by
    rw [← DyerLashofOps.coeff_totalSeries]
    exact (isDyerLashofSeries_totalSeries hx).eq_zero_of_lt hlt
  dyerLashof_self_eq_sq hx := by
    rw [← DyerLashofOps.coeff_totalSeries]
    exact (isDyerLashofSeries_totalSeries hx).coeff_self
end SteenrodHomology
end AlgebraicTopology
