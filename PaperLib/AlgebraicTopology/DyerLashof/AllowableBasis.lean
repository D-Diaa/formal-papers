module

public import PaperLib.AlgebraicTopology.DyerLashof.Defs
public import Mathlib.Algebra.RingQuot

/-!
# May's Dyer–Lashof Algebra, Rewriting Termination, and Strictly Allowable Basis

Following May, this module constructs the untruncated Kudo–Araki quotient algebra
$\mathcal{R}_{\mathrm{KA}}$ (`AlgebraicTopology.KudoArakiQuot`) and May's Dyer–Lashof algebra
$\mathcal{R}$ (`AlgebraicTopology.DyerLashofAlgebra`) over $\mathbb{Z}/2\mathbb{Z}$, proves
rewriting termination and allowable spanning via the word-moment functional, identifies the
negative-excess subspace as a two-sided ideal with $\mathcal{R}_{\mathrm{KA}} / V_{< 0} \cong
\mathcal{R}$, establishes universal lifts to endomorphism algebras of Kudo–Araki modules and
unstable graded Kudo–Araki Dyer–Lashof algebras, and proves the doubling-prefix bijection.

## Main declarations

- `wordMoment`, `wordMoment_eq_sum_fin`, `freeDLGen`, `freeDLWord`, `KudoArakiRel`,
  `DyerLashofRel`, `KudoArakiQuot`, `DyerLashofAlgebra`, `kudoArakiToMayAlgHom`,
  `AllowableBasisIndex`, `instNontrivialAllowableBasisIndex`, `StrictlyAllowableGen`,
  `instNontrivialStrictlyAllowableGen`, `rewriteAllowableFinsupp`, `negExcessSubmodule`,
  `negExcessIdeal`, `kudoArakiQuotNegExcessAlgEquiv`, `kudoArakiQuotLiftEnd`, `dlHomogeneousSup`,
  `mayLiftHomogeneousEnd`, `peelDoubling`, `doublingEquiv` (in `namespace AlgebraicTopology`).
-/

@[expose] public section

namespace AlgebraicTopology
section WordMoment
/-- Recursive word-moment functional $\mu(I) = \sum_{m=1}^k (k - m) i_m$ on `List ℕ`. -/
def wordMoment : List ℕ → ℕ | [] => 0 | a :: L => a * L.length + wordMoment L

/-- Definitional equation for `wordMoment`. -/
lemma wordMoment_def (I : List ℕ) :
    wordMoment I = match I with | [] => 0 | a :: L => a * L.length + wordMoment L := by
  cases I <;> rfl

/-- The empty multi-index has word moment $0$. -/
@[simp, grind =] lemma wordMoment_nil : wordMoment [] = 0 := rfl

/-- Recursive cons formula for `wordMoment`. -/
@[simp, grind =] lemma wordMoment_cons (a : ℕ) (L : List ℕ) :
    wordMoment (a :: L) = a * L.length + wordMoment L := rfl

/-- Every singleton multi-index `[a]` has word moment $0$. -/
@[grind =] theorem wordMoment_singleton (a : ℕ) : wordMoment [a] = 0 := by simp

/-- Closed-form sum formula $\mu(I) = \sum_{m=1}^k (k - m) i_m$ for `wordMoment`. -/
theorem wordMoment_eq_sum_fin :
    ∀ I : List ℕ, wordMoment I = ∑ m : Fin I.length, (I.length - 1 - m.1) * I[m]
  | [] => by simp
  | a :: L => by
    let f : Fin (L.length + 1) → ℕ := fun m ↦ ((a :: L).length - 1 - m.1) * (a :: L)[m]
    change wordMoment (a :: L) = ∑ m : Fin (L.length + 1), f m
    rw [wordMoment_cons, Fin.sum_univ_succ, wordMoment_eq_sum_fin L]
    simp only [f, Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.length_cons,
      Nat.add_sub_cancel, tsub_zero, List.getElem_cons_zero, List.getElem_cons_succ, mul_comm a]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1; omega

/-- Rewriting `[r, s]` to `[r + s - j, j]` inside `A ++ ... ++ B` preserves word length. -/
theorem length_append_rewritten (A B : List ℕ) (r s j : ℕ) :
    (A ++ [r + s - j, j] ++ B).length = (A ++ [r, s] ++ B).length := by simp

/-- Rewriting `[r, s]` to `[r + s - j, j]` preserves `multiIndexDegree` when
`kudoArakiCoeff r s j ≠ 0`. -/
theorem multiIndexDegree_append_rewritten (A B : List ℕ) {r s j : ℕ}
    (h : kudoArakiCoeff r s j ≠ 0) :
    multiIndexDegree (A ++ [r + s - j, j] ++ B) = multiIndexDegree (A ++ [r, s] ++ B) := by
  simp only [multiIndexDegree_append, multiIndexDegree_cons, multiIndexDegree_nil, add_zero]
  have := add_sub_add_of_kudoArakiCoeff_ne_zero h; omega

/-- Strict word-moment drop under a Kudo–Araki step whenever `kudoArakiCoeff r s j ≠ 0`. -/
theorem wordMoment_append_rewritten_lt (A B : List ℕ) {r s j : ℕ} (h : kudoArakiCoeff r s j ≠ 0) :
    wordMoment (A ++ [r + s - j, j] ++ B) < wordMoment (A ++ [r, s] ++ B) := by
  induction A with
  | nil =>
    simp only [List.nil_append, List.cons_append, wordMoment_cons, List.length_cons]
    have hsum := add_sub_add_of_kudoArakiCoeff_ne_zero h
    have hlt := add_sub_lt_left_of_kudoArakiCoeff_ne_zero h
    have h1 : (r + s - j) * (B.length + 1) + (j * B.length + wordMoment B) =
        (r + s) * B.length + (r + s - j) + wordMoment B := by
      calc (r + s - j) * (B.length + 1) + (j * B.length + wordMoment B)
          = ((r + s - j) + j) * B.length + (r + s - j) + wordMoment B := by ring
        _ = (r + s) * B.length + (r + s - j) + wordMoment B := by rw [hsum]
    have h2 : r * (B.length + 1) + (s * B.length + wordMoment B) =
        (r + s) * B.length + r + wordMoment B := by ring
    rw [h1, h2]; omega
  | cons a A' ih =>
    simp only [List.cons_append, wordMoment_cons]
    have hlen : (A' ++ [r + s - j, j] ++ B).length = (A' ++ [r, s] ++ B).length := by simp
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hlen ih ⊢
    rw [hlen]; omega

/-- Negative-excess preservation under a Kudo–Araki step when `kudoArakiCoeff r s j ≠ 0`. -/
theorem not_hasAllowableExcessGe_append_rewritten {A B : List ℕ} {r s j : ℕ}
    (h : kudoArakiCoeff r s j ≠ 0) (hex : ¬ HasAllowableExcessGe 0 (A ++ [r, s] ++ B)) :
    ¬ HasAllowableExcessGe 0 (A ++ [r + s - j, j] ++ B) := by
  rcases A with _ | ⟨a₁, A'⟩
  · simp only [List.nil_append, List.cons_append, hasAllowableExcessGe_cons, add_zero,
      multiIndexDegree_cons, not_le] at hex ⊢
    have := succ_le_of_kudoArakiCoeff_ne_zero h
    have := add_sub_lt_left_of_kudoArakiCoeff_ne_zero h; omega
  · have hdeg := multiIndexDegree_append_rewritten A' B h
    simp only [List.cons_append, List.append_assoc, List.nil_append,
      hasAllowableExcessGe_cons] at hex hdeg ⊢
    rwa [hdeg]
end WordMoment
section FreeAndQuotientAlgebras
/-- The $s$-th generator $q_s$ in the free associative $\mathbb{Z}/2\mathbb{Z}$-algebra on `ℕ`. -/
def freeDLGen (s : ℕ) : FreeAlgebra (ZMod 2) ℕ := FreeAlgebra.ι (ZMod 2) s

/-- Definitional equation for `freeDLGen`. -/
lemma freeDLGen_def (s : ℕ) : freeDLGen s = FreeAlgebra.ι (ZMod 2) s := rfl

/-- Monomial word $q_I = q_{i_1} \cdots q_{i_k}$ in `FreeAlgebra (ZMod 2) ℕ`. -/
def freeDLWord : List ℕ → FreeAlgebra (ZMod 2) ℕ
  | [] => 1 | r :: I' => freeDLGen r * freeDLWord I'

/-- Definitional equation for `freeDLWord`. -/
lemma freeDLWord_def (I : List ℕ) :
    freeDLWord I = match I with | [] => 1 | r :: I' => freeDLGen r * freeDLWord I' := by
  cases I <;> rfl

/-- The empty multi-index maps to $1$ under `freeDLWord`. -/
@[simp, grind =] lemma freeDLWord_nil : freeDLWord [] = 1 := rfl

/-- Cons recursion for `freeDLWord`. -/
@[simp, grind =] lemma freeDLWord_cons (r : ℕ) (I' : List ℕ) :
    freeDLWord (r :: I') = freeDLGen r * freeDLWord I' := rfl

/-- A singleton multi-index `[r]` maps to `freeDLGen r` under `freeDLWord`. -/
@[simp high, grind =] lemma freeDLWord_singleton (r : ℕ) : freeDLWord [r] = freeDLGen r :=
  mul_one _

/-- Concatenation of multi-indices corresponds to multiplication of `freeDLWord` monomials. -/
@[simp, grind =] theorem freeDLWord_append (I J : List ℕ) :
    freeDLWord (I ++ J) = freeDLWord I * freeDLWord J := by
  induction I <;> [simp; simp [*, mul_assoc]]

/-- Defining relation of the untruncated Kudo–Araki algebra $\mathcal{R}_{\mathrm{KA}}$. -/
inductive KudoArakiRel : FreeAlgebra (ZMod 2) ℕ → FreeAlgebra (ZMod 2) ℕ → Prop
  /-- Quadratic Kudo–Araki–May Adem relation for non-allowable pairs $r > 2 s$. -/
  | adem {r s : ℕ} (h : 2 * s < r) : KudoArakiRel (freeDLGen r * freeDLGen s)
      (∑ j ∈ Finset.range (r + s + 1), kudoArakiCoeff r s j • (freeDLGen (r + s - j) * freeDLGen j))

/-- Defining relation of May's Dyer–Lashof algebra $\mathcal{R}$, combining Adem and excess
vanishing relations. -/
inductive DyerLashofRel : FreeAlgebra (ZMod 2) ℕ → FreeAlgebra (ZMod 2) ℕ → Prop
  /-- Quadratic Kudo–Araki–May Adem relation for non-allowable pairs $r > 2 s$. -/
  | adem {r s : ℕ} (h : 2 * s < r) : DyerLashofRel (freeDLGen r * freeDLGen s)
      (∑ j ∈ Finset.range (r + s + 1), kudoArakiCoeff r s j • (freeDLGen (r + s - j) * freeDLGen j))
  /-- Negative-excess vanishing $q_I = 0$ whenever $I$ fails `HasAllowableExcessGe 0`. -/
  | negExcess {I : List ℕ} (h : ¬ HasAllowableExcessGe 0 I) : DyerLashofRel (freeDLWord I) 0

/-- The untruncated Kudo–Araki algebra $\mathcal{R}_{\mathrm{KA}}$ over $\mathbb{Z}/2\mathbb{Z}$. -/
abbrev KudoArakiQuot : Type := RingQuot KudoArakiRel

/-- Canonical quotient algebra map `FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] KudoArakiQuot`. -/
def kudoArakiQuotHom : FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] KudoArakiQuot :=
  RingQuot.mkAlgHom (ZMod 2) KudoArakiRel

/-- Definitional equation for `kudoArakiQuotHom`. -/
lemma kudoArakiQuotHom_def : kudoArakiQuotHom = RingQuot.mkAlgHom (ZMod 2) KudoArakiRel := rfl

/-- `AlgebraicTopology.kudoArakiQuotHom` is surjective. -/
theorem kudoArakiQuotHom_surjective : Function.Surjective kudoArakiQuotHom :=
  RingQuot.mkAlgHom_surjective (ZMod 2) KudoArakiRel

/-- The $s$-th generator $q_s \in \mathcal{R}_{\mathrm{KA}}$. -/
def kudoArakiQuotGen (s : ℕ) : KudoArakiQuot := kudoArakiQuotHom (freeDLGen s)

/-- Definitional equation for `kudoArakiQuotGen`. -/
lemma kudoArakiQuotGen_def (s : ℕ) : kudoArakiQuotGen s = kudoArakiQuotHom (freeDLGen s) := rfl

/-- `kudoArakiQuotHom` maps the free generator `freeDLGen s` to `kudoArakiQuotGen s`. -/
@[simp, grind =] lemma kudoArakiQuotHom_freeDLGen (s : ℕ) :
    kudoArakiQuotHom (freeDLGen s) = kudoArakiQuotGen s := rfl

/-- Monomial word $q_I \in \mathcal{R}_{\mathrm{KA}}$ associated to a multi-index $I$. -/
def kudoArakiQuotWord (I : List ℕ) : KudoArakiQuot := kudoArakiQuotHom (freeDLWord I)

/-- Definitional equation for `kudoArakiQuotWord`. -/
lemma kudoArakiQuotWord_def (I : List ℕ) :
    kudoArakiQuotWord I = kudoArakiQuotHom (freeDLWord I) := rfl

/-- `kudoArakiQuotHom` maps the free monomial `freeDLWord I` to `kudoArakiQuotWord I`. -/
@[simp, grind =] lemma kudoArakiQuotHom_freeDLWord (I : List ℕ) :
    kudoArakiQuotHom (freeDLWord I) = kudoArakiQuotWord I := rfl

/-- The empty multi-index maps to $1$ in `KudoArakiQuot`. -/
@[simp, grind =] lemma kudoArakiQuotWord_nil : kudoArakiQuotWord [] = 1 := map_one kudoArakiQuotHom

/-- Cons recursion for `kudoArakiQuotWord`. -/
@[simp, grind =] lemma kudoArakiQuotWord_cons (r : ℕ) (I' : List ℕ) :
    kudoArakiQuotWord (r :: I') = kudoArakiQuotGen r * kudoArakiQuotWord I' := by
  rw [kudoArakiQuotWord_def, freeDLWord_cons, map_mul, kudoArakiQuotHom_freeDLGen,
    kudoArakiQuotHom_freeDLWord]

/-- A singleton multi-index `[r]` maps to `kudoArakiQuotGen r` in `KudoArakiQuot`. -/
@[simp high, grind =] lemma kudoArakiQuotWord_singleton (r : ℕ) :
    kudoArakiQuotWord [r] = kudoArakiQuotGen r := by
  rw [kudoArakiQuotWord_def, freeDLWord_singleton, kudoArakiQuotHom_freeDLGen]

/-- Word concatenation corresponds to multiplication in `KudoArakiQuot`. -/
@[simp, grind =] theorem kudoArakiQuotWord_append (I J : List ℕ) :
    kudoArakiQuotWord (I ++ J) = kudoArakiQuotWord I * kudoArakiQuotWord J := by
  rw [kudoArakiQuotWord_def, freeDLWord_append, map_mul, kudoArakiQuotHom_freeDLWord,
    kudoArakiQuotHom_freeDLWord]

/-- Quadratic Kudo–Araki–May Adem relation in `KudoArakiQuot` for $r > 2 s$. -/
theorem kudoArakiQuotGen_mul_of_lt {r s : ℕ} (h : 2 * s < r) :
    kudoArakiQuotGen r * kudoArakiQuotGen s = ∑ j ∈ Finset.range (r + s + 1),
      kudoArakiCoeff r s j • (kudoArakiQuotGen (r + s - j) * kudoArakiQuotGen j) := by
  have hrel := RingQuot.mkAlgHom_rel (ZMod 2) (KudoArakiRel.adem h)
  rw [← kudoArakiQuotHom_def, map_mul, map_sum] at hrel
  simpa only [map_smul, map_mul, kudoArakiQuotHom_freeDLGen] using hrel

/-- Universal Adem vanishing $q_{2 s + 1} q_s = 0$ in `KudoArakiQuot`. -/
@[simp, grind =] theorem kudoArakiQuotGen_two_mul_add_one_mul (s : ℕ) :
    kudoArakiQuotGen (2 * s + 1) * kudoArakiQuotGen s = 0 := by
  rw [kudoArakiQuotGen_mul_of_lt (by omega : 2 * s < 2 * s + 1)]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- May's Dyer–Lashof algebra $\mathcal{R}$ over $\mathbb{Z}/2\mathbb{Z}$. -/
abbrev DyerLashofAlgebra : Type := RingQuot DyerLashofRel

/-- Canonical quotient algebra map `FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] DyerLashofAlgebra`. -/
def mayQuotHom : FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] DyerLashofAlgebra :=
  RingQuot.mkAlgHom (ZMod 2) DyerLashofRel

/-- Definitional equation for `mayQuotHom`. -/
lemma mayQuotHom_def : mayQuotHom = RingQuot.mkAlgHom (ZMod 2) DyerLashofRel := rfl

/-- `AlgebraicTopology.mayQuotHom` is surjective. -/
theorem mayQuotHom_surjective : Function.Surjective mayQuotHom :=
  RingQuot.mkAlgHom_surjective (ZMod 2) DyerLashofRel

/-- The $s$-th Dyer–Lashof operation $Q^s \in \mathcal{R}$ inside May's Dyer–Lashof algebra. -/
def mayQ (s : ℕ) : DyerLashofAlgebra := mayQuotHom (freeDLGen s)

/-- Definitional equation for `mayQ`. -/
lemma mayQ_def (s : ℕ) : mayQ s = mayQuotHom (freeDLGen s) := rfl

/-- `mayQuotHom` maps the free generator `freeDLGen s` to `mayQ s`. -/
@[simp, grind =] lemma mayQuotHom_freeDLGen (s : ℕ) : mayQuotHom (freeDLGen s) = mayQ s := rfl

/-- Iterated Dyer–Lashof monomial $Q^I \in \mathcal{R}$ inside May's Dyer–Lashof algebra. -/
def mayWord (I : List ℕ) : DyerLashofAlgebra := mayQuotHom (freeDLWord I)

/-- Definitional equation for `mayWord`. -/
lemma mayWord_def (I : List ℕ) : mayWord I = mayQuotHom (freeDLWord I) := rfl

/-- `mayQuotHom` maps the free monomial `freeDLWord I` to `mayWord I`. -/
@[simp, grind =] lemma mayQuotHom_freeDLWord (I : List ℕ) :
    mayQuotHom (freeDLWord I) = mayWord I := rfl

/-- The empty multi-index maps to $1$ in `DyerLashofAlgebra`. -/
@[simp, grind =] lemma mayWord_nil : mayWord [] = 1 := map_one mayQuotHom

/-- Cons recursion for `mayWord`. -/
@[simp, grind =] lemma mayWord_cons (r : ℕ) (I' : List ℕ) :
    mayWord (r :: I') = mayQ r * mayWord I' := by
  rw [mayWord_def, freeDLWord_cons, map_mul, mayQuotHom_freeDLGen, mayQuotHom_freeDLWord]

/-- A singleton multi-index `[r]` maps to `mayQ r` in `DyerLashofAlgebra`. -/
@[simp high, grind =] lemma mayWord_singleton (r : ℕ) : mayWord [r] = mayQ r := by
  rw [mayWord_def, freeDLWord_singleton, mayQuotHom_freeDLGen]

/-- Word concatenation corresponds to multiplication in `DyerLashofAlgebra`. -/
@[simp, grind =] theorem mayWord_append (I J : List ℕ) :
    mayWord (I ++ J) = mayWord I * mayWord J := by
  rw [mayWord_def, freeDLWord_append, map_mul, mayQuotHom_freeDLWord, mayQuotHom_freeDLWord]

/-- Quadratic Kudo–Araki–May Adem relation in `DyerLashofAlgebra` for $r > 2 s$. -/
theorem mayQ_mul_mayQ_of_lt {r s : ℕ} (h : 2 * s < r) :
    mayQ r * mayQ s = ∑ j ∈ Finset.range (r + s + 1),
      kudoArakiCoeff r s j • (mayQ (r + s - j) * mayQ j) := by
  have hrel := RingQuot.mkAlgHom_rel (ZMod 2) (DyerLashofRel.adem h)
  rw [← mayQuotHom_def, map_mul, map_sum] at hrel
  simpa only [map_smul, map_mul, mayQuotHom_freeDLGen] using hrel

/-- Universal Adem vanishing $Q^{2 s + 1} Q^s = 0$ in `DyerLashofAlgebra`. -/
@[simp, grind =] theorem mayQ_two_mul_add_one_mul_mayQ (s : ℕ) :
    mayQ (2 * s + 1) * mayQ s = 0 := by
  rw [mayQ_mul_mayQ_of_lt (by omega : 2 * s < 2 * s + 1)]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Excess vanishing in `DyerLashofAlgebra`: $Q^I = 0$ when $I$ fails `HasAllowableExcessGe 0`. -/
theorem mayWord_eq_zero_of_not_hasAllowableExcessGe {I : List ℕ}
    (h : ¬ HasAllowableExcessGe 0 I) : mayWord I = 0 := by
  have hrel := RingQuot.mkAlgHom_rel (ZMod 2) (DyerLashofRel.negExcess h)
  rw [← mayQuotHom_def, map_zero, mayQuotHom_freeDLWord] at hrel; exact hrel

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-algebra quotient map $\mathcal{R}_{\mathrm{KA}} \to
\mathcal{R}$ descending `mayQuotHom`. -/
def kudoArakiToMayAlgHom : KudoArakiQuot →ₐ[ZMod 2] DyerLashofAlgebra :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨mayQuotHom, fun | _, _, .adem h => RingQuot.mkAlgHom_rel (ZMod 2) (.adem h)⟩

/-- Definitional equation for `kudoArakiToMayAlgHom`. -/
lemma kudoArakiToMayAlgHom_def :
    kudoArakiToMayAlgHom = RingQuot.liftAlgHom (ZMod 2)
      ⟨mayQuotHom, fun | _, _, .adem h => RingQuot.mkAlgHom_rel (ZMod 2) (.adem h)⟩ := rfl

/-- `kudoArakiToMayAlgHom` intertwines `kudoArakiQuotHom` with `mayQuotHom`. -/
@[simp, grind =] lemma kudoArakiToMayAlgHom_mk (x : FreeAlgebra (ZMod 2) ℕ) :
    kudoArakiToMayAlgHom (kudoArakiQuotHom x) = mayQuotHom x := by
  rw [kudoArakiToMayAlgHom_def, kudoArakiQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `kudoArakiToMayAlgHom` sends `kudoArakiQuotGen s` to `mayQ s`. -/
@[simp, grind =] lemma kudoArakiToMayAlgHom_gen (s : ℕ) :
    kudoArakiToMayAlgHom (kudoArakiQuotGen s) = mayQ s := kudoArakiToMayAlgHom_mk (freeDLGen s)

/-- `kudoArakiToMayAlgHom` sends `kudoArakiQuotWord I` to `mayWord I`. -/
@[simp, grind =] lemma kudoArakiToMayAlgHom_word (I : List ℕ) :
    kudoArakiToMayAlgHom (kudoArakiQuotWord I) = mayWord I :=
  kudoArakiToMayAlgHom_mk (freeDLWord I)

/-- `AlgebraicTopology.kudoArakiToMayAlgHom` is surjective. -/
theorem kudoArakiToMayAlgHom_surjective : Function.Surjective kudoArakiToMayAlgHom := fun y ↦ by
  obtain ⟨x, rfl⟩ := mayQuotHom_surjective y
  exact ⟨kudoArakiQuotHom x, kudoArakiToMayAlgHom_mk x⟩

/-- Allowable basis indices $\mathcal{B}_{\mathcal{R}}$: $2$-allowable multi-indices having
allowable excess at least $0$. -/
abbrev AllowableBasisIndex : Type :=
  {I : List ℕ // IsAllowableMultiIndex 2 I ∧ HasAllowableExcessGe 0 I}

/-- `AllowableBasisIndex` is nontrivial, witnessed by `[]` and `[0]`. -/
instance instNontrivialAllowableBasisIndex : Nontrivial AllowableBasisIndex :=
  ⟨⟨[], isAllowableMultiIndex_nil 2, trivial⟩,
    ⟨[0], isAllowableMultiIndex_singleton 2 0, by simp⟩, by simp⟩

/-- Strictly allowable basepoint generators $\mathcal{G}_0$: $2$-allowable multi-indices having
strict allowable excess above $0$. -/
abbrev StrictlyAllowableGen : Type :=
  {J : List ℕ // IsAllowableMultiIndex 2 J ∧ HasAllowableExcessGt 0 J}

/-- `StrictlyAllowableGen` is nontrivial, witnessed by `[]` and `[1]`. -/
instance instNontrivialStrictlyAllowableGen : Nontrivial StrictlyAllowableGen :=
  ⟨⟨[], isAllowableMultiIndex_nil 2, trivial⟩,
    ⟨[1], isAllowableMultiIndex_singleton 2 1, by simp⟩, by simp⟩
end FreeAndQuotientAlgebras
section RewritingAndExcessIdeal
/-- Extracts the leftmost non-allowable adjacent pair `(A, r, s, B)` with `I = A ++ [r, s] ++ B`
and `2 * s < r`, or returns `none` when `I` is $2$-allowable. -/
def firstNonAllowableSplit : List ℕ → Option (List ℕ × ℕ × ℕ × List ℕ)
  | [] => none | [_] => none
  | r :: s :: B =>
    if 2 * s < r then some ([], r, s, B)
    else match firstNonAllowableSplit (s :: B) with
      | none => none | some (A, r', s', B') => some (r :: A, r', s', B')

/-- Definitional equation for `firstNonAllowableSplit`. -/
lemma firstNonAllowableSplit_def (I : List ℕ) :
    firstNonAllowableSplit I = match I with
      | [] => none | [_] => none
      | r :: s :: B =>
        if 2 * s < r then some ([], r, s, B)
        else match firstNonAllowableSplit (s :: B) with
          | none => none | some (A, r', s', B') => some (r :: A, r', s', B') := by
  rcases I with _ | ⟨r, _ | ⟨s, B⟩⟩ <;> rfl

/-- The empty multi-index has no non-allowable adjacent pair. -/
@[simp, grind =] lemma firstNonAllowableSplit_nil : firstNonAllowableSplit [] = none := rfl

/-- A singleton multi-index has no non-allowable adjacent pair. -/
@[simp, grind =] lemma firstNonAllowableSplit_singleton (r : ℕ) :
    firstNonAllowableSplit [r] = none := rfl

/-- `firstNonAllowableSplit I = none` iff `I` is $2$-allowable. -/
theorem firstNonAllowableSplit_eq_none_iff (I : List ℕ) :
    firstNonAllowableSplit I = none ↔ IsAllowableMultiIndex 2 I := by
  induction I with
  | nil => simp
  | cons r I' ih =>
    rcases I' with _ | ⟨s, B⟩
    · simp
    · rw [isAllowableMultiIndex_cons_cons_iff, isAllowableStep_iff]
      dsimp only [firstNonAllowableSplit]; split_ifs with hlt
      · exact ⟨nofun, fun ⟨hle, _⟩ ↦ by omega⟩
      · cases hrec : firstNonAllowableSplit (s :: B) with
        | none => exact ⟨fun _ ↦ ⟨by omega, ih.mp hrec⟩, fun _ ↦ rfl⟩
        | some _ =>
          refine ⟨nofun, fun ⟨_, hall⟩ ↦ ?_⟩
          have hnone := ih.mpr hall; rw [hrec] at hnone; cases hnone

/-- Whenever `firstNonAllowableSplit I = some (A, r, s, B)`, `I = A ++ [r, s] ++ B` and
`2 * s < r`. -/
theorem firstNonAllowableSplit_eq_some {I A B : List ℕ} {r s : ℕ}
    (h : firstNonAllowableSplit I = some (A, r, s, B)) :
    I = A ++ [r, s] ++ B ∧ 2 * s < r := by
  induction I generalizing A with
  | nil => cases h
  | cons a I' ih =>
    rcases I' with _ | ⟨b, C⟩
    · cases h
    · dsimp only [firstNonAllowableSplit] at h; split_ifs at h with hlt
      · injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, hlt⟩
      · cases hrec : firstNonAllowableSplit (b :: C) with
        | none => rw [hrec] at h; cases h
        | some val =>
          obtain ⟨A', r', s', B'⟩ := val; rw [hrec] at h
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨hI', hlt'⟩ := ih hrec; exact ⟨by simp [hI'], hlt'⟩

/-- Leftmost Kudo–Araki rewriting functional sending $I$ to its normal-form expansion in
`List ℕ →₀ ZMod 2` by well-founded recursion on `wordMoment I`. -/
noncomputable def rewriteAllowableFinsupp (I : List ℕ) : List ℕ →₀ ZMod 2 :=
  match hsplit : firstNonAllowableSplit I with
  | none => Finsupp.single I 1
  | some (A, r, s, B) =>
    ∑ j ∈ ((Finset.range (r + s + 1)).filter fun j ↦ kudoArakiCoeff r s j ≠ 0).attach,
      have hdec : wordMoment (A ++ [r + s - j.1, j.1] ++ B) < wordMoment I := by
        rw [(firstNonAllowableSplit_eq_some hsplit).1]
        exact wordMoment_append_rewritten_lt A B (Finset.mem_filter.mp j.2).2
      kudoArakiCoeff r s j.1 • rewriteAllowableFinsupp (A ++ [r + s - j.1, j.1] ++ B)
termination_by wordMoment I
decreasing_by exact hdec

private lemma rewriteAllowableFinsupp_of_eq_none {I : List ℕ}
    (h : firstNonAllowableSplit I = none) :
    rewriteAllowableFinsupp I = Finsupp.single I 1 := by
  rw [rewriteAllowableFinsupp]; split <;> [rfl; (rename_i _ _ _ _ hs; rw [h] at hs; cases hs)]

/-- Unfolding equation for `rewriteAllowableFinsupp I` at a leftmost non-allowable split. -/
theorem rewriteAllowableFinsupp_of_eq_some {I A B : List ℕ} {r s : ℕ}
    (h : firstNonAllowableSplit I = some (A, r, s, B)) :
    rewriteAllowableFinsupp I =
      ∑ j ∈ (Finset.range (r + s + 1)).filter (fun j ↦ kudoArakiCoeff r s j ≠ 0),
        kudoArakiCoeff r s j • rewriteAllowableFinsupp (A ++ [r + s - j, j] ++ B) := by
  rw [rewriteAllowableFinsupp]; split
  · rename_i hnone; rw [h] at hnone; cases hnone
  · rename_i A' r' s' B' hsome
    rw [h] at hsome; injection hsome with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    exact Finset.sum_attach
      ((Finset.range (r + s + 1)).filter fun j ↦ kudoArakiCoeff r s j ≠ 0)
      (fun j ↦ kudoArakiCoeff r s j • rewriteAllowableFinsupp (A ++ [r + s - j, j] ++ B))

/-- On any $2$-allowable multi-index $I$, `rewriteAllowableFinsupp I = Finsupp.single I 1`. -/
theorem rewriteAllowableFinsupp_of_isAllowableMultiIndex {I : List ℕ}
    (hI : IsAllowableMultiIndex 2 I) : rewriteAllowableFinsupp I = Finsupp.single I 1 :=
  rewriteAllowableFinsupp_of_eq_none ((firstNonAllowableSplit_eq_none_iff I).mpr hI)

/-- Every $W \in (\text{rewriteAllowableFinsupp } I).\text{support}$ is $2$-allowable, preserves
length and `multiIndexDegree`, and preserves failure of `HasAllowableExcessGe 0`. -/
theorem mem_support_rewriteAllowableFinsupp_invariants {I W : List ℕ}
    (hW : W ∈ (rewriteAllowableFinsupp I).support) :
    IsAllowableMultiIndex 2 W ∧ W.length = I.length ∧ multiIndexDegree W = multiIndexDegree I ∧
      (¬ HasAllowableExcessGe 0 I → ¬ HasAllowableExcessGe 0 W) := by
  induction hn : wordMoment I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    subst hn; cases hsplit : firstNonAllowableSplit I with
    | none =>
      rw [rewriteAllowableFinsupp_of_eq_none hsplit] at hW
      have hsub := Finsupp.support_single_subset hW
      rw [Finset.mem_singleton] at hsub; subst hsub
      exact ⟨(firstNonAllowableSplit_eq_none_iff W).mp hsplit, rfl, rfl, id⟩
    | some val =>
      obtain ⟨A, r, s, B⟩ := val; obtain ⟨hI_eq, _⟩ := firstNonAllowableSplit_eq_some hsplit
      rw [rewriteAllowableFinsupp_of_eq_some hsplit] at hW
      obtain ⟨j, hj_mem, hjW⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hW)
      have hj_ne : kudoArakiCoeff r s j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
      have hmom : wordMoment (A ++ [r + s - j, j] ++ B) < wordMoment I :=
        hI_eq ▸ wordMoment_append_rewritten_lt A B hj_ne
      obtain ⟨hall, hlen, hdeg, hex⟩ := ih _ hmom (Finsupp.support_smul hjW) rfl
      exact ⟨hall, hlen.trans (hI_eq ▸ length_append_rewritten A B r s j),
        hdeg.trans (hI_eq ▸ multiIndexDegree_append_rewritten A B hj_ne),
        fun hnot ↦ hex (not_hasAllowableExcessGe_append_rewritten hj_ne (hI_eq ▸ hnot))⟩

/-- Every word in `(rewriteAllowableFinsupp I).support` is $2$-allowable. -/
theorem isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp {I W : List ℕ}
    (hW : W ∈ (rewriteAllowableFinsupp I).support) : IsAllowableMultiIndex 2 W :=
  (mem_support_rewriteAllowableFinsupp_invariants hW).1

/-- Every word in `(rewriteAllowableFinsupp I).support` has length `I.length`. -/
theorem length_of_mem_support_rewriteAllowableFinsupp {I W : List ℕ}
    (hW : W ∈ (rewriteAllowableFinsupp I).support) : W.length = I.length :=
  (mem_support_rewriteAllowableFinsupp_invariants hW).2.1

/-- Every word in `(rewriteAllowableFinsupp I).support` has degree `multiIndexDegree I`. -/
theorem multiIndexDegree_of_mem_support_rewriteAllowableFinsupp {I W : List ℕ}
    (hW : W ∈ (rewriteAllowableFinsupp I).support) : multiIndexDegree W = multiIndexDegree I :=
  (mem_support_rewriteAllowableFinsupp_invariants hW).2.2.1

/-- Failure of `HasAllowableExcessGe 0` propagates to `(rewriteAllowableFinsupp I).support`. -/
theorem not_hasAllowableExcessGe_of_mem_support_rewriteAllowableFinsupp {I W : List ℕ}
    (hW : W ∈ (rewriteAllowableFinsupp I).support) (hI : ¬ HasAllowableExcessGe 0 I) :
    ¬ HasAllowableExcessGe 0 W :=
  (mem_support_rewriteAllowableFinsupp_invariants hW).2.2.2 hI

/-- In `KudoArakiQuot`, `kudoArakiQuotWord I` equals its allowable expansion along
`rewriteAllowableFinsupp I`. -/
theorem kudoArakiQuotWord_eq_sum_rewriteAllowableFinsupp (I : List ℕ) :
    kudoArakiQuotWord I = (rewriteAllowableFinsupp I).sum fun W c ↦ c • kudoArakiQuotWord W := by
  induction hn : wordMoment I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    subst hn; cases hsplit : firstNonAllowableSplit I with
    | none => rw [rewriteAllowableFinsupp_of_eq_none hsplit]; simp
    | some val =>
      obtain ⟨A, r, s, B⟩ := val; obtain ⟨hI_eq, hlt⟩ := firstNonAllowableSplit_eq_some hsplit
      rw [rewriteAllowableFinsupp_of_eq_some hsplit,
        ← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
      have hstep : kudoArakiQuotWord I = ∑ j ∈ Finset.range (r + s + 1),
          kudoArakiCoeff r s j • kudoArakiQuotWord (A ++ [r + s - j, j] ++ B) := by
        rw [hI_eq, kudoArakiQuotWord_append, kudoArakiQuotWord_append, kudoArakiQuotWord_cons,
          kudoArakiQuotWord_singleton, kudoArakiQuotGen_mul_of_lt hlt, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, ← kudoArakiQuotWord_singleton j,
          ← kudoArakiQuotWord_cons, ← kudoArakiQuotWord_append, ← kudoArakiQuotWord_append]
      have hfilt : ∑ j ∈ Finset.range (r + s + 1),
            kudoArakiCoeff r s j • kudoArakiQuotWord (A ++ [r + s - j, j] ++ B) =
          ∑ j ∈ (Finset.range (r + s + 1)).filter (fun j ↦ kudoArakiCoeff r s j ≠ 0),
            kudoArakiCoeff r s j • kudoArakiQuotWord (A ++ [r + s - j, j] ++ B) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : kudoArakiCoeff r s j = 0 <;> simp [hj0]
      rw [hstep, hfilt]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : kudoArakiCoeff r s j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hmom : wordMoment (A ++ [r + s - j, j] ++ B) < wordMoment I :=
        hI_eq ▸ wordMoment_append_rewritten_lt A B hj_ne
      rw [Finsupp.sum_smul_index' (by simp), ih _ hmom _ rfl, Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_assoc _ _ _).symm

/-- In `DyerLashofAlgebra`, `mayWord I` equals its expansion along `rewriteAllowableFinsupp I`. -/
theorem mayWord_eq_sum_rewriteAllowableFinsupp (I : List ℕ) :
    mayWord I = (rewriteAllowableFinsupp I).sum fun W c ↦ c • mayWord W := by
  rw [← kudoArakiToMayAlgHom_word, kudoArakiQuotWord_eq_sum_rewriteAllowableFinsupp,
    Finsupp.sum, map_sum]; simp only [map_smul, kudoArakiToMayAlgHom_word]; rfl

/-- In `DyerLashofAlgebra`, `mayWord I` equals the sum over `(rewriteAllowableFinsupp I).support`
filtered by `HasAllowableExcessGe 0`. -/
theorem mayWord_eq_sum_filter_rewriteAllowableFinsupp (I : List ℕ) :
    mayWord I = ∑ W ∈ (rewriteAllowableFinsupp I).support.filter (HasAllowableExcessGe 0),
      rewriteAllowableFinsupp I W • mayWord W := by
  rw [mayWord_eq_sum_rewriteAllowableFinsupp, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  split_ifs with hex <;> [rfl; rw [mayWord_eq_zero_of_not_hasAllowableExcessGe hex, smul_zero]]

private lemma freeDLWord_span_eq_top :
    Submodule.span (ZMod 2) (Set.range kudoArakiQuotWord) = ⊤ := by
  rw [eq_top_iff]; rintro y -; obtain ⟨x, rfl⟩ := kudoArakiQuotHom_surjective y
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨[], kudoArakiQuotWord_nil⟩)
  | grade1 s => exact Submodule.subset_span ⟨[s], kudoArakiQuotWord_singleton s⟩
  | mul a b iha ihb =>
    rw [map_mul]
    refine Submodule.span_induction (p := fun u _ ↦
      u * kudoArakiQuotHom b ∈ Submodule.span (ZMod 2) (Set.range kudoArakiQuotWord))
      ?_ (by simp) (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) iha
    rintro _ ⟨I, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦
      kudoArakiQuotWord I * v ∈ Submodule.span (ZMod 2) (Set.range kudoArakiQuotWord))
      ?_ (by simp) (fun v₁ v₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun c v _ hv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv) ihb
    rintro _ ⟨J, rfl⟩; rw [← kudoArakiQuotWord_append]; exact Submodule.subset_span ⟨I ++ J, rfl⟩
  | add a b iha ihb => rw [map_add]; exact add_mem iha ihb

/-- The $2$-allowable monomial words span `KudoArakiQuot` over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem span_allowable_kudoArakiQuot_eq_top :
    Submodule.span (ZMod 2)
      {x : KudoArakiQuot | ∃ W : List ℕ, IsAllowableMultiIndex 2 W ∧ kudoArakiQuotWord W = x} =
      ⊤ := by
  rw [eq_top_iff, ← freeDLWord_span_eq_top, Submodule.span_le]; rintro _ ⟨I, rfl⟩
  rw [kudoArakiQuotWord_eq_sum_rewriteAllowableFinsupp, Finsupp.sum]
  exact sum_mem fun W hW ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨W, isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp hW, rfl⟩)

/-- The allowable basis monomials `{mayWord I.1 | I : AllowableBasisIndex}` span
`DyerLashofAlgebra` over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem span_allowableBasisIndex_mayWord_eq_top :
    Submodule.span (ZMod 2) (Set.range fun I : AllowableBasisIndex ↦ mayWord I.1) = ⊤ := by
  rw [eq_top_iff]; rintro y -; obtain ⟨x, rfl⟩ := kudoArakiToMayAlgHom_surjective y
  have hx : x ∈ Submodule.span (ZMod 2) (Set.range kudoArakiQuotWord) :=
    freeDLWord_span_eq_top.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun u _ ↦ kudoArakiToMayAlgHom u ∈
      Submodule.span (ZMod 2) (Set.range fun I : AllowableBasisIndex ↦ mayWord I.1))
    ?_ (by simp) (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨I, rfl⟩
  rw [kudoArakiToMayAlgHom_word, mayWord_eq_sum_filter_rewriteAllowableFinsupp]
  refine sum_mem fun W hW ↦ ?_; obtain ⟨hW_supp, hex⟩ := Finset.mem_filter.mp hW
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨W, isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp hW_supp, hex⟩, rfl⟩)

/-- The $\mathbb{Z}/2\mathbb{Z}$-submodule $V_{< 0} \le \mathcal{R}_{\mathrm{KA}}$ spanned by
$2$-allowable words failing `HasAllowableExcessGe 0`. -/
def negExcessSubmodule : Submodule (ZMod 2) KudoArakiQuot :=
  Submodule.span (ZMod 2) {x : KudoArakiQuot |
    ∃ W : List ℕ, IsAllowableMultiIndex 2 W ∧ ¬ HasAllowableExcessGe 0 W ∧ kudoArakiQuotWord W = x}

/-- Definitional equation for `negExcessSubmodule`. -/
lemma negExcessSubmodule_def :
    negExcessSubmodule = Submodule.span (ZMod 2) {x : KudoArakiQuot |
      ∃ W : List ℕ, IsAllowableMultiIndex 2 W ∧ ¬ HasAllowableExcessGe 0 W ∧
        kudoArakiQuotWord W = x} := rfl

/-- Every word `kudoArakiQuotWord I` failing `HasAllowableExcessGe 0` lies in
`negExcessSubmodule`. -/
theorem kudoArakiQuotWord_mem_negExcessSubmodule_of_not_hasAllowableExcessGe {I : List ℕ}
    (hI : ¬ HasAllowableExcessGe 0 I) : kudoArakiQuotWord I ∈ negExcessSubmodule := by
  rw [kudoArakiQuotWord_eq_sum_rewriteAllowableFinsupp, Finsupp.sum]
  exact sum_mem fun W hW ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨W, isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp hW,
      not_hasAllowableExcessGe_of_mem_support_rewriteAllowableFinsupp hW hI, rfl⟩)

/-- `negExcessSubmodule` is closed under right multiplication by `kudoArakiQuotGen t`. -/
theorem mul_kudoArakiQuotGen_mem_negExcessSubmodule (t : ℕ) {x : KudoArakiQuot}
    (hx : x ∈ negExcessSubmodule) : x * kudoArakiQuotGen t ∈ negExcessSubmodule := by
  refine Submodule.span_induction (p := fun u _ ↦ u * kudoArakiQuotGen t ∈ negExcessSubmodule)
    ?_ (by simp) (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
    (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨W, _, hex, rfl⟩
  rw [← kudoArakiQuotWord_singleton, ← kudoArakiQuotWord_append]
  refine kudoArakiQuotWord_mem_negExcessSubmodule_of_not_hasAllowableExcessGe ?_
  rcases W with _ | ⟨r, I'⟩
  · exact (hex trivial).elim
  · simp only [List.cons_append, hasAllowableExcessGe_cons, multiIndexDegree_append,
      multiIndexDegree_cons, multiIndexDegree_nil, add_zero, not_le] at hex ⊢; omega

/-- `negExcessSubmodule` is closed under left multiplication by `kudoArakiQuotGen t`. -/
theorem kudoArakiQuotGen_mul_mem_negExcessSubmodule (t : ℕ) {x : KudoArakiQuot}
    (hx : x ∈ negExcessSubmodule) : kudoArakiQuotGen t * x ∈ negExcessSubmodule := by
  refine Submodule.span_induction (p := fun u _ ↦ kudoArakiQuotGen t * u ∈ negExcessSubmodule)
    ?_ (by simp) (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
    (fun c u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨W, _, hex, rfl⟩; rcases W with _ | ⟨r, I'⟩
  · exact (hex trivial).elim
  · rw [hasAllowableExcessGe_cons, add_zero, not_le] at hex
    by_cases hle : t ≤ 2 * r
    · rw [← kudoArakiQuotWord_cons]
      refine kudoArakiQuotWord_mem_negExcessSubmodule_of_not_hasAllowableExcessGe ?_
      rw [hasAllowableExcessGe_cons, multiIndexDegree_cons, add_zero, not_le]; omega
    · rw [kudoArakiQuotWord_cons, ← mul_assoc, kudoArakiQuotGen_mul_of_lt (by omega : 2 * r < t),
        Finset.sum_mul]
      refine sum_mem fun j _ ↦ ?_; by_cases hj : kudoArakiCoeff t r j = 0
      · rw [hj, zero_smul, zero_mul]; exact zero_mem _
      · rw [smul_mul_assoc, mul_assoc, ← kudoArakiQuotWord_cons,
          kudoArakiQuotWord_eq_sum_rewriteAllowableFinsupp (j :: I'), Finsupp.sum, Finset.mul_sum]
        refine Submodule.smul_mem _ _ (sum_mem fun U hU ↦ ?_)
        rw [mul_smul_comm, ← kudoArakiQuotWord_cons]
        refine Submodule.smul_mem _ _
          (kudoArakiQuotWord_mem_negExcessSubmodule_of_not_hasAllowableExcessGe ?_)
        have hdeg := multiIndexDegree_of_mem_support_rewriteAllowableFinsupp hU
        have htj := le_two_mul_of_kudoArakiCoeff_ne_zero hj
        have hlt := lt_add_of_kudoArakiCoeff_ne_zero hj
        rw [multiIndexDegree_cons] at hdeg
        rw [hasAllowableExcessGe_cons, add_zero, hdeg, not_le]; omega

/-- `negExcessSubmodule` is closed under left multiplication in `KudoArakiQuot`. -/
theorem mul_mem_negExcessSubmodule_left (a : KudoArakiQuot) {x : KudoArakiQuot}
    (hx : x ∈ negExcessSubmodule) : a * x ∈ negExcessSubmodule := by
  obtain ⟨f, rfl⟩ := kudoArakiQuotHom_surjective a
  induction f using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ c hx
  | grade1 t => exact kudoArakiQuotGen_mul_mem_negExcessSubmodule t hx
  | mul f₁ f₂ ih₁ ih₂ => rw [map_mul, mul_assoc]; exact ih₁ (ih₂ hx)
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, add_mul]; exact add_mem (ih₁ hx) (ih₂ hx)

/-- `negExcessSubmodule` is closed under right multiplication in `KudoArakiQuot`. -/
theorem mul_mem_negExcessSubmodule_right {x : KudoArakiQuot} (b : KudoArakiQuot)
    (hx : x ∈ negExcessSubmodule) : x * b ∈ negExcessSubmodule := by
  obtain ⟨f, rfl⟩ := kudoArakiQuotHom_surjective b
  induction f using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ c hx
  | grade1 t => exact mul_kudoArakiQuotGen_mem_negExcessSubmodule t hx
  | mul f₁ f₂ ih₁ ih₂ => rw [map_mul, ← mul_assoc]; exact ih₂ (ih₁ hx)
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, mul_add]; exact add_mem (ih₁ hx) (ih₂ hx)

/-- The two-sided negative-excess ideal $V_{< 0}$ of `KudoArakiQuot`. -/
def negExcessIdeal : Ideal KudoArakiQuot where
  carrier := negExcessSubmodule
  add_mem' ha hb := negExcessSubmodule.add_mem ha hb
  zero_mem' := negExcessSubmodule.zero_mem
  smul_mem' a _ hx := mul_mem_negExcessSubmodule_left a hx

/-- Restricting scalars of `negExcessIdeal` to `ZMod 2` recovers `negExcessSubmodule`. -/
@[simp, grind =] theorem coe_negExcessIdeal :
    negExcessIdeal.restrictScalars (ZMod 2) = negExcessSubmodule := rfl

/-- Membership in `negExcessIdeal` coincides with membership in `negExcessSubmodule`. -/
@[simp, grind =] lemma mem_negExcessIdeal_iff (x : KudoArakiQuot) :
    x ∈ negExcessIdeal ↔ x ∈ negExcessSubmodule := Iff.rfl

/-- `AlgebraicTopology.negExcessIdeal` is a two-sided ideal of `KudoArakiQuot`. -/
instance instIsTwoSidedNegExcessIdeal : negExcessIdeal.IsTwoSided where
  mul_mem_of_left b hx := mul_mem_negExcessSubmodule_right b hx

/-- `kudoArakiToMayAlgHom` vanishes on `negExcessIdeal`. -/
theorem kudoArakiToMayAlgHom_eq_zero_of_mem_negExcessIdeal {x : KudoArakiQuot}
    (hx : x ∈ negExcessIdeal) : kudoArakiToMayAlgHom x = 0 := by
  refine Submodule.span_induction (p := fun u _ ↦ kudoArakiToMayAlgHom u = 0)
    ?_ (map_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun c _ _ hu ↦ by rw [map_smul, hu, smul_zero]) hx
  rintro _ ⟨W, _, hex, rfl⟩
  rw [kudoArakiToMayAlgHom_word]; exact mayWord_eq_zero_of_not_hasAllowableExcessGe hex

/-- The composite quotient projection into `KudoArakiQuot ⧸ negExcessIdeal` respects
`DyerLashofRel`. -/
theorem mayToQuotNegExcess_rel {x y : FreeAlgebra (ZMod 2) ℕ} (hrel : DyerLashofRel x y) :
    ((Ideal.Quotient.mkₐ (ZMod 2) negExcessIdeal).comp kudoArakiQuotHom) x =
      ((Ideal.Quotient.mkₐ (ZMod 2) negExcessIdeal).comp kudoArakiQuotHom) y := by
  cases hrel with
  | adem h =>
    exact congrArg (Ideal.Quotient.mkₐ (ZMod 2) negExcessIdeal)
      (RingQuot.mkAlgHom_rel (ZMod 2) (.adem h))
  | negExcess h =>
    simpa [Ideal.Quotient.eq_zero_iff_mem] using
      kudoArakiQuotWord_mem_negExcessSubmodule_of_not_hasAllowableExcessGe h

/-- Inverse $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
$\mathcal{R} \to \mathcal{R}_{\mathrm{KA}} / V_{< 0}$ descending the quotient projection. -/
def mayToQuotNegExcessAlgHom : DyerLashofAlgebra →ₐ[ZMod 2] KudoArakiQuot ⧸ negExcessIdeal :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨(Ideal.Quotient.mkₐ (ZMod 2) negExcessIdeal).comp kudoArakiQuotHom,
      fun _ _ h ↦ mayToQuotNegExcess_rel h⟩

/-- Definitional equation for `mayToQuotNegExcessAlgHom`. -/
lemma mayToQuotNegExcessAlgHom_def :
    mayToQuotNegExcessAlgHom = RingQuot.liftAlgHom (ZMod 2)
      ⟨(Ideal.Quotient.mkₐ (ZMod 2) negExcessIdeal).comp kudoArakiQuotHom,
        fun _ _ h ↦ mayToQuotNegExcess_rel h⟩ := rfl

/-- Evaluation of `mayToQuotNegExcessAlgHom` on a quotient element `mayQuotHom x`. -/
@[simp, grind =] lemma mayToQuotNegExcessAlgHom_mk (x : FreeAlgebra (ZMod 2) ℕ) :
    mayToQuotNegExcessAlgHom (mayQuotHom x) =
      Ideal.Quotient.mk negExcessIdeal (kudoArakiQuotHom x) := by
  rw [mayToQuotNegExcessAlgHom_def, mayQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply]; rfl

/-- Forward $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
$\mathcal{R}_{\mathrm{KA}} / V_{< 0} \to \mathcal{R}$ descending `kudoArakiToMayAlgHom`. -/
def quotNegExcessToMayAlgHom : (KudoArakiQuot ⧸ negExcessIdeal) →ₐ[ZMod 2] DyerLashofAlgebra :=
  Ideal.Quotient.liftₐ negExcessIdeal kudoArakiToMayAlgHom fun _ hx ↦
    kudoArakiToMayAlgHom_eq_zero_of_mem_negExcessIdeal hx

/-- Definitional equation for `quotNegExcessToMayAlgHom`. -/
lemma quotNegExcessToMayAlgHom_def :
    quotNegExcessToMayAlgHom = Ideal.Quotient.liftₐ negExcessIdeal kudoArakiToMayAlgHom
      fun _ hx ↦ kudoArakiToMayAlgHom_eq_zero_of_mem_negExcessIdeal hx := rfl

/-- Evaluation of `quotNegExcessToMayAlgHom` on an ideal coset. -/
@[simp, grind =] lemma quotNegExcessToMayAlgHom_mk (x : KudoArakiQuot) :
    quotNegExcessToMayAlgHom (Ideal.Quotient.mk negExcessIdeal x) = kudoArakiToMayAlgHom x := rfl

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-algebra isomorphism
$\mathcal{R}_{\mathrm{KA}} / V_{< 0} \simeq_{\mathbb{Z}/2\mathbb{Z}} \mathcal{R}$. -/
def kudoArakiQuotNegExcessAlgEquiv :
    (KudoArakiQuot ⧸ negExcessIdeal) ≃ₐ[ZMod 2] DyerLashofAlgebra :=
  AlgEquiv.ofAlgHom quotNegExcessToMayAlgHom mayToQuotNegExcessAlgHom
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ by
      change quotNegExcessToMayAlgHom (mayToQuotNegExcessAlgHom (mayQuotHom (freeDLGen s))) =
        mayQuotHom (freeDLGen s)
      rw [mayToQuotNegExcessAlgHom_mk, quotNegExcessToMayAlgHom_mk, kudoArakiToMayAlgHom_mk])
    (Ideal.Quotient.algHom_ext _ <| RingQuot.ringQuot_ext' _ _ _ <|
      FreeAlgebra.hom_ext <| funext fun s ↦ by
        change mayToQuotNegExcessAlgHom (quotNegExcessToMayAlgHom
          (Ideal.Quotient.mk negExcessIdeal (kudoArakiQuotHom (freeDLGen s)))) =
          Ideal.Quotient.mk negExcessIdeal (kudoArakiQuotHom (freeDLGen s))
        rw [quotNegExcessToMayAlgHom_mk, kudoArakiToMayAlgHom_mk, mayToQuotNegExcessAlgHom_mk])

/-- Forward algebra homomorphism underlying `kudoArakiQuotNegExcessAlgEquiv`. -/
lemma kudoArakiQuotNegExcessAlgEquiv_toAlgHom :
    kudoArakiQuotNegExcessAlgEquiv.toAlgHom = quotNegExcessToMayAlgHom := rfl

/-- Inverse algebra homomorphism underlying `kudoArakiQuotNegExcessAlgEquiv`. -/
lemma kudoArakiQuotNegExcessAlgEquiv_symm_toAlgHom :
    kudoArakiQuotNegExcessAlgEquiv.symm.toAlgHom = mayToQuotNegExcessAlgHom := rfl

/-- Action of `kudoArakiQuotNegExcessAlgEquiv` on a quotient coset. -/
@[simp, grind =] theorem kudoArakiQuotNegExcessAlgEquiv_mk (x : KudoArakiQuot) :
    kudoArakiQuotNegExcessAlgEquiv (Ideal.Quotient.mk negExcessIdeal x) =
      kudoArakiToMayAlgHom x := rfl

/-- Action of `kudoArakiQuotNegExcessAlgEquiv.symm` on a May word `mayWord I`. -/
@[simp, grind =] theorem kudoArakiQuotNegExcessAlgEquiv_symm_mayWord (I : List ℕ) :
    kudoArakiQuotNegExcessAlgEquiv.symm (mayWord I) =
      Ideal.Quotient.mk negExcessIdeal (kudoArakiQuotWord I) :=
  kudoArakiQuotNegExcessAlgEquiv.injective (by simp)

/-- Action of `kudoArakiQuotNegExcessAlgEquiv.symm` on a May generator `mayQ s`. -/
@[simp, grind =] theorem kudoArakiQuotNegExcessAlgEquiv_symm_mayQ (s : ℕ) :
    kudoArakiQuotNegExcessAlgEquiv.symm (mayQ s) =
      Ideal.Quotient.mk negExcessIdeal (kudoArakiQuotGen s) :=
  kudoArakiQuotNegExcessAlgEquiv.injective (by simp)
end RewritingAndExcessIdeal
section KudoArakiModuleLift
section
variable (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] [KudoArakiOps M] [IsKudoArakiModule M]
/-- `FreeAlgebra.lift` of `kudoArakiQ` respects `KudoArakiRel`. -/
theorem kudoArakiQuotLiftEnd_rel {x y : FreeAlgebra (ZMod 2) ℕ} (hrel : KudoArakiRel x y) :
    FreeAlgebra.lift (ZMod 2) (kudoArakiQ (M := M)) x =
      FreeAlgebra.lift (ZMod 2) (kudoArakiQ (M := M)) y := by
  cases hrel with
  | adem h =>
    simp only [freeDLGen_def, map_mul, FreeAlgebra.lift_ι_apply, map_sum, map_smul]; ext m
    simpa [mul_apply_eq_comp, Finset.sum_apply, LinearMap.smul_apply] using
      IsKudoArakiModule.kudoAraki_adem h m

/-- Universal $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
$\mathcal{R}_{\mathrm{KA}} \to \mathrm{End}_{\mathbb{Z}/2\mathbb{Z}}(M)$ sending $q_s \mapsto Q^s$
for any Kudo–Araki module $M$. -/
def kudoArakiQuotLiftEnd : KudoArakiQuot →ₐ[ZMod 2] Module.End (ZMod 2) M :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) (kudoArakiQ (M := M)), fun _ _ h ↦ kudoArakiQuotLiftEnd_rel M h⟩

/-- Definitional equation for `kudoArakiQuotLiftEnd`. -/
lemma kudoArakiQuotLiftEnd_def :
    kudoArakiQuotLiftEnd M = RingQuot.liftAlgHom (ZMod 2)
      ⟨FreeAlgebra.lift (ZMod 2) (kudoArakiQ (M := M)),
        fun _ _ h ↦ kudoArakiQuotLiftEnd_rel M h⟩ := rfl
end
section
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [KudoArakiOps M] [IsKudoArakiModule M]
/-- Evaluation of `kudoArakiQuotLiftEnd M` on a quotient element `kudoArakiQuotHom x`. -/
@[simp, grind =] lemma kudoArakiQuotLiftEnd_mk (x : FreeAlgebra (ZMod 2) ℕ) :
    kudoArakiQuotLiftEnd M (kudoArakiQuotHom x) =
      FreeAlgebra.lift (ZMod 2) (kudoArakiQ (M := M)) x := by
  rw [kudoArakiQuotLiftEnd_def, kudoArakiQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `kudoArakiQuotLiftEnd M` sends the generator `kudoArakiQuotGen s` to `kudoArakiQ s`. -/
@[simp, grind =] theorem kudoArakiQuotLiftEnd_gen (s : ℕ) :
    kudoArakiQuotLiftEnd M (kudoArakiQuotGen s) = kudoArakiQ s := by
  rw [kudoArakiQuotGen_def, kudoArakiQuotLiftEnd_mk, freeDLGen_def, FreeAlgebra.lift_ι_apply]

/-- Action of `kudoArakiQuotLiftEnd M (kudoArakiQuotWord I)` on an element `m : M` via right fold
of `kudoArakiQ`. -/
@[simp, grind =] theorem kudoArakiQuotLiftEnd_word_apply :
    ∀ (I : List ℕ) (m : M),
      kudoArakiQuotLiftEnd M (kudoArakiQuotWord I) m = I.foldr (fun s acc ↦ kudoArakiQ s acc) m
  | [], m => by simp
  | r :: I', m => by
    rw [kudoArakiQuotWord_cons, map_mul, mul_apply_eq_comp, kudoArakiQuotLiftEnd_gen,
      kudoArakiQuotLiftEnd_word_apply I' m, List.foldr_cons]

/-- Uniqueness of `kudoArakiQuotLiftEnd` among $\mathbb{Z}/2\mathbb{Z}$-algebra maps sending
`kudoArakiQuotGen s` to `kudoArakiQ s`. -/
theorem eq_kudoArakiQuotLiftEnd (φ : KudoArakiQuot →ₐ[ZMod 2] Module.End (ZMod 2) M)
    (hφ : ∀ s : ℕ, φ (kudoArakiQuotGen s) = kudoArakiQ s) : φ = kudoArakiQuotLiftEnd M :=
  RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ by
    change φ (kudoArakiQuotHom (freeDLGen s)) =
      kudoArakiQuotLiftEnd M (kudoArakiQuotHom (freeDLGen s))
    rw [kudoArakiQuotHom_freeDLGen, hφ s, kudoArakiQuotLiftEnd_gen]
end
/-- `KudoArakiQuot` is nontrivial ($1 \ne 0$), witnessed via `frobeniusDyerLashofOps (ZMod 2)`. -/
instance instNontrivialKudoArakiQuot : Nontrivial KudoArakiQuot := by
  let ops : DyerLashofOps (ZMod 2) := frobeniusDyerLashofOps (ZMod 2)
  let kaOps : KudoArakiOps (ZMod 2) := DyerLashofOps.toKudoArakiOps (ZMod 2)
  have hka : IsKudoArakiModule (ZMod 2) := (isKudoArakiAlgebra_frobenius (ZMod 2)).isKudoArakiModule
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 := congrArg (fun f : Module.End (ZMod 2) (ZMod 2) ↦ f 1)
    (congrArg (kudoArakiQuotLiftEnd (ZMod 2)) h10)
  simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply] at h1
  exact one_ne_zero h1
end KudoArakiModuleLift
section UnstableHomogeneousLift
section
variable (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DyerLashofGrading A]
/-- Homogeneous span submodule $M_+ = \bigsqcup_{d \ge 0} A_d \le A$ of a graded Dyer–Lashof
algebra $A$. -/
def dlHomogeneousSup : Submodule (ZMod 2) A := ⨆ d : ℕ, dlHomogeneous (A := A) d

/-- Definitional equation for `dlHomogeneousSup`. -/
lemma dlHomogeneousSup_def : dlHomogeneousSup A = ⨆ d : ℕ, dlHomogeneous (A := A) d := rfl
end
/-- Every homogeneous piece `dlHomogeneous d` is contained in `dlHomogeneousSup A`. -/
theorem le_dlHomogeneousSup {A : Type*} [CommRing A] [Algebra (ZMod 2) A] [DyerLashofGrading A]
    (d : ℕ) : dlHomogeneous (A := A) d ≤ dlHomogeneousSup A :=
  le_iSup (dlHomogeneous (A := A)) d
section
variable {A : Type*} [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A]
  [IsUnstableDyerLashofAlgebra A]
/-- `dyerLashofLinear s` maps `dlHomogeneousSup A` into itself. -/
theorem dyerLashofLinear_mem_dlHomogeneousSup (s : ℕ) :
    ∀ x ∈ dlHomogeneousSup A, DyerLashofOps.dyerLashofLinear s x ∈ dlHomogeneousSup A :=
  fun _ hx ↦ (iSup_le fun d _ hy ↦ Submodule.mem_iSup_of_mem (d + s)
    (IsUnstableDyerLashofAlgebra.dyerLashof_mem_dlHomogeneous s hy) :
      dlHomogeneousSup A ≤ (dlHomogeneousSup A).comap (DyerLashofOps.dyerLashofLinear s)) hx

/-- Restriction of $Q^s$ to a linear endomorphism of `dlHomogeneousSup A`. -/
def dyerLashofHomogeneousEnd (s : ℕ) : Module.End (ZMod 2) (dlHomogeneousSup A) :=
  (DyerLashofOps.dyerLashofLinear s).restrict (dyerLashofLinear_mem_dlHomogeneousSup s)

/-- Definitional equation for `dyerLashofHomogeneousEnd`. -/
lemma dyerLashofHomogeneousEnd_def (s : ℕ) :
    dyerLashofHomogeneousEnd (A := A) s =
      (DyerLashofOps.dyerLashofLinear s).restrict (dyerLashofLinear_mem_dlHomogeneousSup s) := rfl

/-- Coerced evaluation of `dyerLashofHomogeneousEnd s` agrees with `DyerLashofOps.dyerLashof s`. -/
@[simp, grind =] lemma coe_dyerLashofHomogeneousEnd_apply (s : ℕ) (x : dlHomogeneousSup A) :
    (dyerLashofHomogeneousEnd s x : A) = DyerLashofOps.dyerLashof s x.1 := rfl

private lemma coe_freeAlgebraLift_dyerLashofHomogeneousEnd_word :
    ∀ (I : List ℕ) (x : dlHomogeneousSup A),
      ((FreeAlgebra.lift (ZMod 2) (dyerLashofHomogeneousEnd (A := A)) (freeDLWord I)) x : A) =
        dyerLashofWord I x.1
  | [], x => by simp
  | r :: I', x => by
    rw [freeDLWord_cons, map_mul, mul_apply_eq_comp, freeDLGen_def, FreeAlgebra.lift_ι_apply,
      coe_dyerLashofHomogeneousEnd_apply,
      coe_freeAlgebraLift_dyerLashofHomogeneousEnd_word I' x, dyerLashofWord_cons_apply]
end
section
variable (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A]
  [IsUnstableDyerLashofAlgebra A] [IsKudoArakiAlgebra A]
/-- `FreeAlgebra.lift` of `dyerLashofHomogeneousEnd` respects `DyerLashofRel`. -/
theorem mayLiftHomogeneousEnd_rel {u v : FreeAlgebra (ZMod 2) ℕ} (hrel : DyerLashofRel u v) :
    FreeAlgebra.lift (ZMod 2) (dyerLashofHomogeneousEnd (A := A)) u =
      FreeAlgebra.lift (ZMod 2) (dyerLashofHomogeneousEnd (A := A)) v := by
  cases hrel with
  | adem h =>
    simp only [freeDLGen_def, map_mul, FreeAlgebra.lift_ι_apply, map_sum, map_smul]; ext x
    simpa [mul_apply_eq_comp, Finset.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      SetLike.val_smul] using IsKudoArakiAlgebra.dyerLashof_adem h x.1
  | @negExcess I h =>
    rw [map_zero]; ext x
    rw [LinearMap.zero_apply, Submodule.coe_zero,
      coe_freeAlgebraLift_dyerLashofHomogeneousEnd_word]
    refine LinearMap.mem_ker.mp ((iSup_le fun d y hy ↦ LinearMap.mem_ker.mpr ?_ :
      dlHomogeneousSup A ≤ LinearMap.ker (dyerLashofWordLinear (A := A) I)) x.2)
    rw [dyerLashofWordLinear_apply]
    exact dyerLashofWord_eq_zero_of_not_hasAllowableExcessGe hy fun hd ↦ h (hd.mono (Nat.zero_le d))

/-- Universal $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
$\mathcal{R} \to \mathrm{End}_{\mathbb{Z}/2\mathbb{Z}}(M_+)$ onto `dlHomogeneousSup A`. -/
def mayLiftHomogeneousEnd : DyerLashofAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (dlHomogeneousSup A) :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) (dyerLashofHomogeneousEnd (A := A)),
      fun _ _ h ↦ mayLiftHomogeneousEnd_rel A h⟩

/-- Definitional equation for `mayLiftHomogeneousEnd`. -/
lemma mayLiftHomogeneousEnd_def :
    mayLiftHomogeneousEnd A = RingQuot.liftAlgHom (ZMod 2)
      ⟨FreeAlgebra.lift (ZMod 2) (dyerLashofHomogeneousEnd (A := A)),
        fun _ _ h ↦ mayLiftHomogeneousEnd_rel A h⟩ := rfl
end
section
variable {A : Type*} [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A]
  [IsUnstableDyerLashofAlgebra A] [IsKudoArakiAlgebra A]
/-- Evaluation of `mayLiftHomogeneousEnd A` on a quotient element `mayQuotHom x`. -/
@[simp, grind =] lemma mayLiftHomogeneousEnd_mk (x : FreeAlgebra (ZMod 2) ℕ) :
    mayLiftHomogeneousEnd A (mayQuotHom x) =
      FreeAlgebra.lift (ZMod 2) (dyerLashofHomogeneousEnd (A := A)) x := by
  rw [mayLiftHomogeneousEnd_def, mayQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `mayLiftHomogeneousEnd A` sends `mayQ s` to `dyerLashofHomogeneousEnd s`. -/
@[simp, grind =] theorem mayLiftHomogeneousEnd_mayQ (s : ℕ) :
    mayLiftHomogeneousEnd A (mayQ s) = dyerLashofHomogeneousEnd s := by
  rw [mayQ_def, mayLiftHomogeneousEnd_mk, freeDLGen_def, FreeAlgebra.lift_ι_apply]

/-- Coerced evaluation of `mayLiftHomogeneousEnd A (mayQ s)` on `dlHomogeneousSup A`. -/
@[grind =] theorem coe_mayLiftHomogeneousEnd_mayQ_apply (s : ℕ) (x : dlHomogeneousSup A) :
    (mayLiftHomogeneousEnd A (mayQ s) x : A) = DyerLashofOps.dyerLashof s x.1 := by
  rw [mayLiftHomogeneousEnd_mayQ, coe_dyerLashofHomogeneousEnd_apply]

/-- Coerced evaluation of `mayLiftHomogeneousEnd A (mayWord I)` on `dlHomogeneousSup A`. -/
@[simp, grind =] theorem coe_mayLiftHomogeneousEnd_mayWord_apply
    (I : List ℕ) (x : dlHomogeneousSup A) :
    (mayLiftHomogeneousEnd A (mayWord I) x : A) = dyerLashofWord I x.1 := by
  rw [mayWord_def, mayLiftHomogeneousEnd_mk, coe_freeAlgebraLift_dyerLashofHomogeneousEnd_word]

/-- Uniqueness of `mayLiftHomogeneousEnd` among $\mathbb{Z}/2\mathbb{Z}$-algebra maps sending
`mayQ s` to `dyerLashofHomogeneousEnd s`. -/
theorem eq_mayLiftHomogeneousEnd
    (ψ : DyerLashofAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (dlHomogeneousSup A))
    (hψ : ∀ s : ℕ, ψ (mayQ s) = dyerLashofHomogeneousEnd s) : ψ = mayLiftHomogeneousEnd A :=
  RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ by
    change ψ (mayQuotHom (freeDLGen s)) = mayLiftHomogeneousEnd A (mayQuotHom (freeDLGen s))
    rw [mayQuotHom_freeDLGen, hψ s, mayLiftHomogeneousEnd_mayQ]
end
/-- `DyerLashofAlgebra` is nontrivial ($1 \ne 0$), witnessed via degree-$0$ Frobenius squaring. -/
instance instNontrivialDyerLashofAlgebra : Nontrivial DyerLashofAlgebra := by
  let ops : DyerLashofOps (ZMod 2) := frobeniusDyerLashofOps (ZMod 2)
  let grad : DyerLashofGrading (ZMod 2) := degreeZeroDyerLashofGrading (ZMod 2)
  have hunst := isUnstableDyerLashofAlgebra_frobenius (ZMod 2)
  have hka := isKudoArakiAlgebra_frobenius (ZMod 2)
  have h1mem : (1 : ZMod 2) ∈ dlHomogeneousSup (ZMod 2) :=
    le_dlHomogeneousSup 0 IsUnstableDyerLashofAlgebra.one_mem_dlHomogeneous_zero
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 := congrArg
    (fun f : Module.End (ZMod 2) (dlHomogeneousSup (ZMod 2)) ↦ (f ⟨1, h1mem⟩ : ZMod 2))
    (congrArg (mayLiftHomogeneousEnd (ZMod 2)) h10)
  simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply, Submodule.coe_zero] at h1
  exact one_ne_zero h1
end UnstableHomogeneousLift
section DoublingBijection
/-- Explicit inverse peeling map for `doublingEquiv`, stripping leading doubling steps `r :: I'`
satisfying `r = multiIndexDegree I'`. -/
def peelDoubling : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | r :: I' => if r = multiIndexDegree I' then ((peelDoubling I').1 + 1, (peelDoubling I').2)
      else (0, r :: I')

/-- Definitional equation for `peelDoubling`. -/
lemma peelDoubling_def (I : List ℕ) :
    peelDoubling I = match I with
      | [] => (0, [])
      | r :: I' => if r = multiIndexDegree I' then ((peelDoubling I').1 + 1, (peelDoubling I').2)
          else (0, r :: I') := by cases I <;> rfl

/-- `peelDoubling` sends the empty multi-index to `(0, [])`. -/
@[simp, grind =] lemma peelDoubling_nil : peelDoubling [] = (0, []) := rfl

/-- Cons recursion for `peelDoubling`. -/
@[simp, grind =] lemma peelDoubling_cons (r : ℕ) (I' : List ℕ) :
    peelDoubling (r :: I') = if r = multiIndexDegree I' then
      ((peelDoubling I').1 + 1, (peelDoubling I').2) else (0, r :: I') := rfl

/-- Appending a $2$-allowable strictly-excessive $J$ to `doublingPrefix (deg J) m` is
$2$-allowable. -/
theorem isAllowableMultiIndex_doublingPrefix_append {J : List ℕ}
    (hJ : IsAllowableMultiIndex 2 J) (hex : HasAllowableExcessGt 0 J) :
    ∀ m : ℕ, IsAllowableMultiIndex 2 (doublingPrefix (multiIndexDegree J) m ++ J)
  | 0 => hJ
  | 1 => by
    rw [doublingPrefix_succ, doublingPrefix_zero, List.singleton_append]
    rcases J with _ | ⟨s, J'⟩
    · exact isAllowableMultiIndex_singleton 2 0
    · rw [isAllowableMultiIndex_cons_cons_iff, isAllowableStep_iff]
      rw [hasAllowableExcessGt_cons] at hex
      exact ⟨by rw [multiIndexDegree_cons]; omega, hJ⟩
  | m + 2 => by
    rw [doublingPrefix_succ, doublingPrefix_succ, List.cons_append, List.cons_append,
      isAllowableMultiIndex_cons_cons_iff, isAllowableStep_iff]
    refine ⟨?_, ?_⟩
    · have hpow : 2 ^ (m + 1) * multiIndexDegree J = 2 * (2 ^ m * multiIndexDegree J) := by ring
      omega
    · rw [← List.cons_append, ← doublingPrefix_succ]
      exact isAllowableMultiIndex_doublingPrefix_append hJ hex (m + 1)

private lemma multiIndexDegree_doublingPrefix_append (J : List ℕ) (m : ℕ) :
    multiIndexDegree (doublingPrefix (multiIndexDegree J) m ++ J) =
      2 ^ m * multiIndexDegree J := by
  rw [multiIndexDegree_append, multiIndexDegree_doublingPrefix]
  have := Nat.le_mul_of_pos_left (multiIndexDegree J) (Nat.two_pow_pos m)
  rw [Nat.sub_one_mul]; omega

/-- Appending $J$ satisfying `HasAllowableExcessGt 0 J` to `doublingPrefix (deg J) m` satisfies
`HasAllowableExcessGe 0`. -/
theorem hasAllowableExcessGe_doublingPrefix_append {J : List ℕ}
    (hex : HasAllowableExcessGt 0 J) (m : ℕ) :
    HasAllowableExcessGe 0 (doublingPrefix (multiIndexDegree J) m ++ J) := by
  rcases m with _ | m
  · exact hex.hasAllowableExcessGe
  · rw [doublingPrefix_succ, List.cons_append, hasAllowableExcessGe_cons,
      multiIndexDegree_doublingPrefix_append]; omega

private lemma peelDoubling_doublingPrefix_append {J : List ℕ} (hex : HasAllowableExcessGt 0 J) :
    ∀ m : ℕ, peelDoubling (doublingPrefix (multiIndexDegree J) m ++ J) = (m, J)
  | 0 => by
    rw [doublingPrefix_zero, List.nil_append]; rcases J with _ | ⟨s, J'⟩
    · rfl
    · rw [hasAllowableExcessGt_cons] at hex
      rw [peelDoubling_cons, ite_eq_right_iff.mpr fun h ↦ by omega]
  | m + 1 => by
    rw [doublingPrefix_succ, List.cons_append, peelDoubling_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (multiIndexDegree_doublingPrefix_append J m).symm h,
      peelDoubling_doublingPrefix_append hex m]

/-- `peelDoubling I` recovers a strictly allowable generator and its doubling prefix for every
allowable multi-index $I$ of nonnegative excess. -/
theorem peelDoubling_spec {I : List ℕ}
    (hall : IsAllowableMultiIndex 2 I) (hex : HasAllowableExcessGe 0 I) :
    IsAllowableMultiIndex 2 (peelDoubling I).2 ∧ HasAllowableExcessGt 0 (peelDoubling I).2 ∧
      doublingPrefix (multiIndexDegree (peelDoubling I).2) (peelDoubling I).1 ++
        (peelDoubling I).2 = I := by
  induction I with
  | nil => exact ⟨isAllowableMultiIndex_nil 2, trivial, rfl⟩
  | cons r I' ih =>
    rw [peelDoubling_cons]; split_ifs with heq
    · obtain ⟨hall', hex', hrec⟩ := ih hall.tail (hall.tail_hasAllowableExcessGe hex)
      refine ⟨hall', hex', ?_⟩; dsimp only; rw [doublingPrefix_succ, List.cons_append]; congr 1
      have hdeg := congrArg multiIndexDegree hrec
      rw [multiIndexDegree_doublingPrefix_append] at hdeg; omega
    · rw [hasAllowableExcessGe_cons] at hex
      exact ⟨hall, by rw [hasAllowableExcessGt_cons]; omega, rfl⟩

/-- Doubling-prefix bijection $\Phi \colon \mathbb{N} \times \mathcal{G}_0 \simeq
\mathcal{B}_{\mathcal{R}}$ sending $(m, J) \mapsto D_m(\deg J) \mathbin{+\!\!+} J$ with explicit
peeling inverse `peelDoubling`. -/
def doublingEquiv : ℕ × StrictlyAllowableGen ≃ AllowableBasisIndex where
  toFun p := ⟨doublingPrefix (multiIndexDegree p.2.1) p.1 ++ p.2.1,
    isAllowableMultiIndex_doublingPrefix_append p.2.2.1 p.2.2.2 p.1,
    hasAllowableExcessGe_doublingPrefix_append p.2.2.2 p.1⟩
  invFun I := ⟨(peelDoubling I.1).1, ⟨(peelDoubling I.1).2,
    (peelDoubling_spec I.2.1 I.2.2).1, (peelDoubling_spec I.2.1 I.2.2).2.1⟩⟩
  left_inv := fun ⟨m, ⟨J, _, hex⟩⟩ ↦ by
    have hp := peelDoubling_doublingPrefix_append hex m; ext <;> simp [hp]
  right_inv := fun ⟨_, hall, hex⟩ ↦ Subtype.ext (peelDoubling_spec hall hex).2.2

/-- Explicit evaluation formula for `doublingEquiv`. -/
lemma doublingEquiv_apply (p : ℕ × StrictlyAllowableGen) :
    doublingEquiv p = ⟨doublingPrefix (multiIndexDegree p.2.1) p.1 ++ p.2.1,
      isAllowableMultiIndex_doublingPrefix_append p.2.2.1 p.2.2.2 p.1,
      hasAllowableExcessGe_doublingPrefix_append p.2.2.2 p.1⟩ := rfl

/-- Explicit evaluation formula for `doublingEquiv.symm`. -/
lemma doublingEquiv_symm_apply (I : AllowableBasisIndex) :
    doublingEquiv.symm I = ⟨(peelDoubling I.1).1, ⟨(peelDoubling I.1).2,
      (peelDoubling_spec I.2.1 I.2.2).1, (peelDoubling_spec I.2.1 I.2.2).2.1⟩⟩ := rfl

/-- Underlying list of `doublingEquiv (m, J)`. -/
@[simp, grind =] theorem doublingEquiv_apply_coe (m : ℕ) (J : StrictlyAllowableGen) :
    (doublingEquiv (m, J)).1 = doublingPrefix (multiIndexDegree J.1) m ++ J.1 := rfl

/-- First component (doubling-prefix length) of `doublingEquiv.symm I`. -/
@[simp, grind =] theorem doublingEquiv_symm_fst (I : AllowableBasisIndex) :
    (doublingEquiv.symm I).1 = (peelDoubling I.1).1 := rfl

/-- Underlying strictly allowable generator list of `(doublingEquiv.symm I).2`. -/
@[simp, grind =] theorem doublingEquiv_symm_snd_coe (I : AllowableBasisIndex) :
    (doublingEquiv.symm I).2.1 = (peelDoubling I.1).2 := rfl

/-- Total degree under `doublingEquiv`: $\deg(\Phi(m, J)) = 2^m \deg(J)$. -/
@[grind =] theorem multiIndexDegree_doublingEquiv (m : ℕ) (J : StrictlyAllowableGen) :
    multiIndexDegree (doublingEquiv (m, J)).1 = 2 ^ m * multiIndexDegree J.1 :=
  multiIndexDegree_doublingPrefix_append J.1 m

/-- Word length under `doublingEquiv`: $|\Phi(m, J)| = m + |J|$. -/
@[grind =] theorem length_doublingEquiv (m : ℕ) (J : StrictlyAllowableGen) :
    (doublingEquiv (m, J)).1.length = m + J.1.length := by
  rw [doublingEquiv_apply_coe, List.length_append, length_doublingPrefix]
end DoublingBijection
end AlgebraicTopology
