module

public import PaperLib.Logic.ProofTheory.Rewriting
public import PaperLib.Logic.ProofTheory.TermComplexity.Basic

/-!
# Finite Term Rewriting Systems, Derivation Height, and Derivation Complexity

This module develops finite first-order term rewriting systems over arity-graded signatures
(`FirstOrderTerm`, `GroundTerm`), single-step ground reduction, variable-preserving depth bounds,
finiteness of one-step reducts, exact derivation height, and derivation complexity:

1. **Finite term rewriting systems and ground reduction (`RewriteRule`, `IsVarPreservingTRS`,
   `maxRhsDepth`, `RewriteStep`, `IsReductionSeq`)**:
   open rewrite rules `l → r`, variable preservation (`r.vars ⊆ l.vars`), maximal right-hand-side
   depth, root and single-argument context ground rewrite steps, variable-preserving depth bounds
   (`depth_le_of_rewriteStep`), and `k`-step ground reduction sequences.
2. **Finite one-step reducts, exact derivation height, and derivation complexity (`reductsFinset`,
   `termDerivHeight`, `derivationComplexity`)**:
   finiteness and exact membership characterization of one-step reducts (`mem_reductsFinset_iff`),
   exact derivation height `termDerivHeight` over
   `Relation.wellFoundedPart (fun s u ↦ RewriteStep R u s)` with strict step decrease, upper-bound,
   and attainment theorems (`termDerivHeight_lt_of_rewriteStep`,
   `length_le_termDerivHeight_of_isReductionSeq`, `exists_isReductionSeq_termDerivHeight`), and the
   monotone size-indexed derivation complexity function `derivationComplexity` over terminating
   systems (`Relation.IsTerminating`).

## Main declarations

- `RewriteRule`, `IsVarPreservingTRS`, `maxRhsDepth`, `RewriteStep`, `IsReductionSeq`:
  finite first-order term rewriting systems, variable preservation, single-step ground reduction,
  and reduction sequences.
- `depth_le_of_rewriteStep`, `reductsFinset`, `mem_reductsFinset_iff`:
  variable-preserving depth bound and finite one-step reduct characterization.
- `termDerivHeight`, `termDerivHeight_eq`, `termDerivHeight_lt_of_rewriteStep`,
  `length_le_termDerivHeight_of_isReductionSeq`, `exists_isReductionSeq_termDerivHeight`:
  exact derivation height of accessible ground terms and attainment by a reduction sequence.
- `derivationComplexity`, `derivationComplexity_zero`, `derivationComplexity_mono`,
  `termDerivHeight_le_derivationComplexity`, `length_le_derivationComplexity_of_isReductionSeq`:
  size-indexed derivation complexity of a terminating finite TRS.
-/

@[expose] public section

section TermRewriting

/-- A first-order rewrite rule `l → r` bundles raw open left-hand and right-hand terms over
`(F, ar, V)`; variable preservation (`r.vars ⊆ l.vars`) is asserted separately by
`IsVarPreservingTRS`. -/
@[ext]
structure RewriteRule (F : Type*) (ar : F → ℕ) (V : Type*) where
  /-- Left-hand side open term `l`. -/
  lhs : FirstOrderTerm F ar V
  /-- Right-hand side open term `r`. -/
  rhs : FirstOrderTerm F ar V
  deriving DecidableEq

namespace RewriteRule

variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Left-hand side projection of `RewriteRule.mk l r`. -/
@[simp]
theorem mk_lhs (l r : FirstOrderTerm F ar V) : (RewriteRule.mk l r).lhs = l := rfl

/-- Right-hand side projection of `RewriteRule.mk l r`. -/
@[simp]
theorem mk_rhs (l r : FirstOrderTerm F ar V) : (RewriteRule.mk l r).rhs = r := rfl

end RewriteRule

variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Variable-preservation predicate for a finite term rewriting system `R`: every rule
`(l → r) ∈ R` satisfies `r.vars ⊆ l.vars`. -/
def IsVarPreservingTRS (R : Finset (RewriteRule F ar V)) : Prop :=
  ∀ rule ∈ R, rule.rhs.vars ⊆ rule.lhs.vars

/-- Definitional expansion of `IsVarPreservingTRS`. -/
theorem isVarPreservingTRS_def (R : Finset (RewriteRule F ar V)) :
    IsVarPreservingTRS R = ∀ rule ∈ R, rule.rhs.vars ⊆ rule.lhs.vars := rfl

/-- Characterization of `IsVarPreservingTRS` via rulewise variable inclusion. -/
@[simp, grind =]
theorem isVarPreservingTRS_iff {R : Finset (RewriteRule F ar V)} :
    IsVarPreservingTRS R ↔ ∀ rule ∈ R, rule.rhs.vars ⊆ rule.lhs.vars := Iff.rfl

/-- Maximal right-hand-side depth `sup_{(l → r) ∈ R} r.depth` of a finite TRS `R`. -/
def maxRhsDepth (R : Finset (RewriteRule F ar V)) : ℕ :=
  R.sup fun rule ↦ rule.rhs.depth

/-- Definitional expansion of `maxRhsDepth`. -/
theorem maxRhsDepth_def (R : Finset (RewriteRule F ar V)) :
    maxRhsDepth R = R.sup fun rule ↦ rule.rhs.depth := rfl

/-- The empty term rewriting system has `maxRhsDepth ∅ = 0`. -/
@[simp, grind =]
theorem maxRhsDepth_empty : maxRhsDepth (∅ : Finset (RewriteRule F ar V)) = 0 :=
  Finset.sup_empty

/-- Every rule in `R` has right-hand-side depth at most `maxRhsDepth R`. -/
theorem depth_rhs_le_maxRhsDepth {R : Finset (RewriteRule F ar V)} {rule : RewriteRule F ar V}
    (h : rule ∈ R) : rule.rhs.depth ≤ maxRhsDepth R :=
  Finset.le_sup (f := fun rl : RewriteRule F ar V ↦ rl.rhs.depth) h

/-- Single-step ground rewrite relation `RewriteStep R t s` (`t →_R s`) induced by a finite TRS
`R`: closure of root rule instances `l.subst σ →_R r.subst σ` (`(l → r) ∈ R`) under
single-argument contexts. -/
inductive RewriteStep (R : Finset (RewriteRule F ar V)) :
    GroundTerm F ar → GroundTerm F ar → Prop where
  /-- Root rewrite step `l.subst σ →_R r.subst σ` for a rule `(l → r) ∈ R` and ground
  valuation `σ : V → GroundTerm F ar`. -/
  | root {rule : RewriteRule F ar V} (hrule : rule ∈ R) (σ : V → GroundTerm F ar) :
      RewriteStep R (rule.lhs.subst σ) (rule.rhs.subst σ)
  /-- Single-argument context step `GroundTerm.func f a →_R GroundTerm.func f b` when
  `RewriteStep R (a i) (b i)` and `a j = b j` for all `j ≠ i`. -/
  | context (f : F) {a b : Fin (ar f) → GroundTerm F ar} (i : Fin (ar f))
      (hstep : RewriteStep R (a i) (b i)) (heq : ∀ j : Fin (ar f), j ≠ i → a j = b j) :
      RewriteStep R (GroundTerm.func f a) (GroundTerm.func f b)

/-- Monotonicity of `RewriteStep` with respect to rule-set inclusion. -/
theorem rewriteStep_mono {R₁ R₂ : Finset (RewriteRule F ar V)} (h : R₁ ⊆ R₂)
    {t s : GroundTerm F ar} (hst : RewriteStep R₁ t s) : RewriteStep R₂ t s := by
  induction hst with
  | root hrule σ => exact .root (h hrule) σ
  | context f i _ heq ih => exact .context f i ih heq

/-- Under variable preservation, any single ground rewrite step `RewriteStep R t s` increases depth
by at most `maxRhsDepth R`. -/
theorem depth_le_of_rewriteStep {R : Finset (RewriteRule F ar V)} (hvp : IsVarPreservingTRS R)
    {t s : GroundTerm F ar} (hst : RewriteStep R t s) :
    s.depth ≤ t.depth + maxRhsDepth R := by
  induction hst with
  | @root rule hrule σ =>
    have hsub := FirstOrder.Language.Term.depth_subst_le (σ := σ) (t := rule.rhs)
      (D := (rule.lhs.subst σ).depth) fun x hx ↦
        FirstOrder.Language.Term.depth_apply_le_depth_subst (σ := σ) (hvp rule hrule hx)
    have hrhs := depth_rhs_le_maxRhsDepth hrule
    omega
  | @context f a b i _ heq ih =>
    simp only [FirstOrder.Language.Term.depth_func]
    refine Finset.sup_le fun j _ ↦ ?_
    have hle := Finset.le_sup (f := fun k : Fin (ar f) ↦ (a k).depth + 1) (Finset.mem_univ j)
    by_cases hji : j = i
    · subst hji; omega
    · rw [← heq j hji]; omega

/-- A `k`-step ground reduction sequence starting at `t`: a tuple
`seq : Fin (k + 1) → GroundTerm F ar` with `seq 0 = t` and
`RewriteStep R (seq m.castSucc) (seq m.succ)` for all `m : Fin k`. -/
def IsReductionSeq (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar) (k : ℕ)
    (seq : Fin (k + 1) → GroundTerm F ar) : Prop :=
  seq 0 = t ∧ ∀ m : Fin k, RewriteStep R (seq m.castSucc) (seq m.succ)

/-- Definitional expansion of `IsReductionSeq`. -/
theorem isReductionSeq_def (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar) (k : ℕ)
    (seq : Fin (k + 1) → GroundTerm F ar) :
    IsReductionSeq R t k seq =
      (seq 0 = t ∧ ∀ m : Fin k, RewriteStep R (seq m.castSucc) (seq m.succ)) := rfl

/-- Characterization of `IsReductionSeq` via initial term and consecutive rewrite steps. -/
@[simp, grind =]
theorem isReductionSeq_iff {R : Finset (RewriteRule F ar V)} {t : GroundTerm F ar} {k : ℕ}
    {seq : Fin (k + 1) → GroundTerm F ar} :
    IsReductionSeq R t k seq ↔
      seq 0 = t ∧ ∀ m : Fin k, RewriteStep R (seq m.castSucc) (seq m.succ) := Iff.rfl

/-- Constant tuple realizing a `0`-step reduction sequence from `t`. -/
theorem isReductionSeq_zero (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar) :
    IsReductionSeq R t 0 (fun _ ↦ t) :=
  ⟨rfl, fun m ↦ absurd m.2 (Nat.not_lt_zero _)⟩

/-- Prepending a single step `RewriteStep R t s` to a `k`-step reduction sequence from `s` yields a
`(k + 1)`-step reduction sequence from `t`. -/
theorem isReductionSeq_cons {R : Finset (RewriteRule F ar V)} {t s : GroundTerm F ar} {k : ℕ}
    {seq : Fin (k + 1) → GroundTerm F ar} (hts : RewriteStep R t s)
    (hseq : IsReductionSeq R s k seq) :
    IsReductionSeq R t (k + 1) (Fin.cons t seq) := by
  refine ⟨rfl, fun m ↦ ?_⟩
  refine Fin.cases ?_ (fun m' ↦ ?_) m
  · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hseq.1] using hts
  · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hseq.2 m'

end TermRewriting

section DerivationHeightAndComplexity

variable {F : Type*} {ar : F → ℕ} {V : Type*} [Fintype F]

/-- Finite set of one-step ground reducts
`{s ∈ groundTermsBoundedDepth (t.depth + maxRhsDepth R) | RewriteStep R t s}` of `t`, which
equals `{s | RewriteStep R t s}` whenever `R` is variable-preserving. -/
noncomputable def reductsFinset (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar) :
    Finset (GroundTerm F ar) :=
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : DecidablePred (fun s ↦ RewriteStep R t s) := Classical.decPred _
  (groundTermsBoundedDepth (F := F) (ar := ar) (t.depth + maxRhsDepth R)).filter
    fun s ↦ RewriteStep R t s

/-- Definitional expansion of `reductsFinset`. -/
theorem reductsFinset_def (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar) :
    reductsFinset R t =
      @Finset.filter _ (fun s ↦ RewriteStep R t s) (Classical.decPred _)
        (@groundTermsBoundedDepth F ar _ (Classical.typeDecidableEq F)
          (t.depth + maxRhsDepth R)) := rfl

/-- Raw membership characterization of `reductsFinset` prior to discharging the depth bound. -/
@[simp, grind =]
theorem mem_reductsFinset_iff_raw {R : Finset (RewriteRule F ar V)} {t s : GroundTerm F ar} :
    s ∈ reductsFinset R t ↔ s.depth ≤ t.depth + maxRhsDepth R ∧ RewriteStep R t s := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : DecidablePred (fun u ↦ RewriteStep R t u) := Classical.decPred _
  simp only [reductsFinset, Finset.mem_filter, mem_groundTermsBoundedDepth_iff]

/-- Every element of `reductsFinset R t` is a one-step reduct of `t`. -/
theorem rewriteStep_of_mem_reductsFinset {R : Finset (RewriteRule F ar V)}
    {t s : GroundTerm F ar} (hs : s ∈ reductsFinset R t) : RewriteStep R t s :=
  (mem_reductsFinset_iff_raw.mp hs).2

/-- Exact membership characterization of `reductsFinset` for any variable-preserving finite TRS. -/
@[grind =]
theorem mem_reductsFinset_iff {R : Finset (RewriteRule F ar V)} (hvp : IsVarPreservingTRS R)
    {t s : GroundTerm F ar} :
    s ∈ reductsFinset R t ↔ RewriteStep R t s := by
  simp only [mem_reductsFinset_iff_raw, and_iff_right_iff_imp]
  exact depth_le_of_rewriteStep hvp

/-- Exact derivation height `dh_R(t)` of an accessible ground term
`t ∈ Relation.wellFoundedPart (fun s u ↦ RewriteStep R u s)`: the supremum of `dh_R(s) + 1` over
all `s ∈ reductsFinset R t` (equal to `0` when `reductsFinset R t = ∅`). -/
noncomputable def termDerivHeight (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar)
    (ht : t ∈ Relation.wellFoundedPart (fun s u ↦ RewriteStep R u s)) : ℕ :=
  @Acc.rec _ (fun s u ↦ RewriteStep R u s) (fun _ _ ↦ ℕ)
    (fun u _ ih ↦ (reductsFinset R u).attach.sup fun s ↦
      ih s.1 (rewriteStep_of_mem_reductsFinset s.2) + 1)
    t (Relation.mem_wellFoundedPart_iff.mp ht)

/-- Definitional expansion of `termDerivHeight` via accessibility recursion. -/
theorem termDerivHeight_def (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar)
    (ht : t ∈ Relation.wellFoundedPart (fun s u ↦ RewriteStep R u s)) :
    termDerivHeight R t ht =
      @Acc.rec _ (fun s u ↦ RewriteStep R u s) (fun _ _ ↦ ℕ)
        (fun u _ ih ↦ (reductsFinset R u).attach.sup fun s ↦
          ih s.1 (rewriteStep_of_mem_reductsFinset s.2) + 1)
        t (Relation.mem_wellFoundedPart_iff.mp ht) := rfl

/-- Fixed-point unfolding equation for `termDerivHeight`. -/
theorem termDerivHeight_eq (R : Finset (RewriteRule F ar V)) (t : GroundTerm F ar)
    (ht : t ∈ Relation.wellFoundedPart (fun s u ↦ RewriteStep R u s)) :
    termDerivHeight R t ht =
      (reductsFinset R t).attach.sup fun s ↦
        termDerivHeight R s.1
          (Relation.mem_wellFoundedPart_of_rel ht (rewriteStep_of_mem_reductsFinset s.2)) + 1 := by
  have hacc : Acc (fun s u ↦ RewriteStep R u s) t := Relation.mem_wellFoundedPart_iff.mp ht
  have heq : termDerivHeight R t ht =
      @Acc.rec _ (fun s u ↦ RewriteStep R u s) (fun _ _ ↦ ℕ)
        (fun u _ ih ↦ (reductsFinset R u).attach.sup fun s ↦
          ih s.1 (rewriteStep_of_mem_reductsFinset s.2) + 1) t hacc := rfl
  rw [heq]
  cases hacc with
  | intro _ _ => rfl

/-- Under variable preservation, every single rewrite step `RewriteStep R t s` from an accessible
term `t` strictly decreases `termDerivHeight`. -/
theorem termDerivHeight_lt_of_rewriteStep {R : Finset (RewriteRule F ar V)}
    (hvp : IsVarPreservingTRS R) {t s : GroundTerm F ar}
    (ht : t ∈ Relation.wellFoundedPart (fun x y ↦ RewriteStep R y x))
    (hts : RewriteStep R t s) :
    termDerivHeight R s (Relation.mem_wellFoundedPart_of_rel ht hts) <
      termDerivHeight R t ht := by
  have hmem : s ∈ reductsFinset R t := (mem_reductsFinset_iff hvp).mpr hts
  have hle := Finset.le_sup
    (f := fun x : {x // x ∈ reductsFinset R t} ↦
      termDerivHeight R x.1
        (Relation.mem_wellFoundedPart_of_rel ht (rewriteStep_of_mem_reductsFinset x.2)) + 1)
    (Finset.mem_attach (reductsFinset R t) ⟨s, hmem⟩)
  have heq := termDerivHeight_eq R t ht
  have hirr : termDerivHeight R (⟨s, hmem⟩ : {x // x ∈ reductsFinset R t}).1
      (Relation.mem_wellFoundedPart_of_rel ht (rewriteStep_of_mem_reductsFinset hmem)) =
      termDerivHeight R s (Relation.mem_wellFoundedPart_of_rel ht hts) := rfl
  omega

/-- Every reduction sequence starting at an accessible term `t` under a variable-preserving TRS has
length at most `termDerivHeight R t ht`. -/
theorem length_le_termDerivHeight_of_isReductionSeq {R : Finset (RewriteRule F ar V)}
    (hvp : IsVarPreservingTRS R) {t : GroundTerm F ar}
    (ht : t ∈ Relation.wellFoundedPart (fun x y ↦ RewriteStep R y x)) {k : ℕ}
    {seq : Fin (k + 1) → GroundTerm F ar} (hseq : IsReductionSeq R t k seq) :
    k ≤ termDerivHeight R t ht := by
  induction k generalizing t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h01 : RewriteStep R t (seq 1) := by
      simpa only [Fin.castSucc_zero, hseq.1, Fin.succ_zero_eq_one] using hseq.2 0
    have htail : IsReductionSeq R (seq 1) k (fun m ↦ seq m.succ) :=
      ⟨rfl, fun m ↦ by simpa only [Fin.succ_castSucc] using hseq.2 m.succ⟩
    have hle := ih (Relation.mem_wellFoundedPart_of_rel ht h01) htail
    have hlt := termDerivHeight_lt_of_rewriteStep hvp ht h01
    omega

/-- Attainment of `termDerivHeight`: for every accessible ground term `t`, there exists a ground
reduction sequence starting at `t` of exact length `termDerivHeight R t ht`. -/
theorem exists_isReductionSeq_termDerivHeight (R : Finset (RewriteRule F ar V))
    (t : GroundTerm F ar) (ht : t ∈ Relation.wellFoundedPart (fun x y ↦ RewriteStep R y x)) :
    ∃ seq : Fin (termDerivHeight R t ht + 1) → GroundTerm F ar,
      IsReductionSeq R t (termDerivHeight R t ht) seq := by
  have hacc : Acc (fun x y ↦ RewriteStep R y x) t := Relation.mem_wellFoundedPart_iff.mp ht
  induction hacc with
  | intro u hu ih =>
    let hum : u ∈ Relation.wellFoundedPart (fun x y ↦ RewriteStep R y x) :=
      Relation.mem_wellFoundedPart_iff.mpr (Acc.intro u hu)
    by_cases hne : (reductsFinset R u).Nonempty
    · have hatt : (reductsFinset R u).attach.Nonempty := Finset.attach_nonempty_iff.mpr hne
      obtain ⟨s, _, hmax⟩ := Finset.exists_mem_eq_sup (reductsFinset R u).attach hatt
        fun x ↦ termDerivHeight R x.1
          (Relation.mem_wellFoundedPart_of_rel hum (rewriteStep_of_mem_reductsFinset x.2)) + 1
      have hstep : RewriteStep R u s.1 := rewriteStep_of_mem_reductsFinset s.2
      have hdh : termDerivHeight R u hum =
          termDerivHeight R s.1 (Relation.mem_wellFoundedPart_iff.mpr (hu s.1 hstep)) + 1 :=
        (termDerivHeight_eq R u hum).trans hmax
      obtain ⟨seq', hseq'⟩ := ih s.1 hstep (Relation.mem_wellFoundedPart_iff.mpr (hu s.1 hstep))
      have hgoal : ∀ k : ℕ, k = termDerivHeight R s.1
            (Relation.mem_wellFoundedPart_iff.mpr (hu s.1 hstep)) + 1 →
          ∃ seq : Fin (k + 1) → GroundTerm F ar, IsReductionSeq R u k seq := by
        rintro _ rfl
        exact ⟨Fin.cons u seq', isReductionSeq_cons hstep hseq'⟩
      exact hgoal (termDerivHeight R u ht) hdh
    · have hdh : termDerivHeight R u hum = 0 := by
        rw [termDerivHeight_eq]
        exact le_antisymm (Finset.sup_le fun x _ ↦ absurd ⟨x.1, x.2⟩ hne) (Nat.zero_le _)
      have hgoal : ∀ k : ℕ, k = 0 →
          ∃ seq : Fin (k + 1) → GroundTerm F ar, IsReductionSeq R u k seq := by
        rintro _ rfl
        exact ⟨fun _ ↦ u, isReductionSeq_zero R u⟩
      exact hgoal (termDerivHeight R u ht) hdh

/-- The derivation complexity function `dh_R : ℕ → ℕ` of a terminating TRS `R`
(`hwf : Relation.IsTerminating (RewriteStep R)`): the supremum of `termDerivHeight R t` over all
ground terms `t` of size at most `n`. -/
noncomputable def derivationComplexity (R : Finset (RewriteRule F ar V))
    (hwf : Relation.IsTerminating (RewriteStep R)) (n : ℕ) : ℕ :=
  let _ : DecidableEq F := Classical.typeDecidableEq F
  (groundTermsBoundedSize (F := F) (ar := ar) n).sup fun t ↦
    termDerivHeight R t
      (Relation.mem_wellFoundedPart_iff.mpr ((Relation.isTerminating_iff.mp hwf).apply t))

/-- Definitional expansion of `derivationComplexity`. -/
theorem derivationComplexity_def (R : Finset (RewriteRule F ar V))
    (hwf : Relation.IsTerminating (RewriteStep R)) (n : ℕ) :
    derivationComplexity R hwf n =
      @Finset.sup _ _ _ _ (@groundTermsBoundedSize F ar _ (Classical.typeDecidableEq F) n)
        fun t ↦ termDerivHeight R t
          (Relation.mem_wellFoundedPart_iff.mpr ((Relation.isTerminating_iff.mp hwf).apply t)) :=
  rfl

/-- At size bound `0`, `derivationComplexity R hwf 0 = 0` because every ground term has positive
size. -/
@[simp, grind =]
theorem derivationComplexity_zero (R : Finset (RewriteRule F ar V))
    (hwf : Relation.IsTerminating (RewriteStep R)) :
    derivationComplexity R hwf 0 = 0 := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  have hempty : groundTermsBoundedSize (F := F) (ar := ar) 0 = ∅ := by
    ext t
    simp only [mem_groundTermsBoundedSize_iff, Finset.notMem_empty, iff_false]
    have hpos := t.size_pos
    omega
  simp only [derivationComplexity, hempty, Finset.sup_empty]
  rfl

/-- Monotonicity of the derivation complexity function `derivationComplexity R hwf`. -/
theorem derivationComplexity_mono (R : Finset (RewriteRule F ar V))
    (hwf : Relation.IsTerminating (RewriteStep R)) :
    Monotone (derivationComplexity R hwf) := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  exact fun _ _ hmn ↦ Finset.sup_mono (groundTermsBoundedSize_mono hmn)

/-- Every ground term `t` with `t.size ≤ n` has derivation height bounded by
`derivationComplexity R hwf n`. -/
theorem termDerivHeight_le_derivationComplexity {R : Finset (RewriteRule F ar V)}
    (hwf : Relation.IsTerminating (RewriteStep R)) {t : GroundTerm F ar} {n : ℕ}
    (ht : t.size ≤ n) :
    termDerivHeight R t
      (Relation.mem_wellFoundedPart_iff.mpr ((Relation.isTerminating_iff.mp hwf).apply t)) ≤
      derivationComplexity R hwf n := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  exact Finset.le_sup
    (f := fun u : GroundTerm F ar ↦
      termDerivHeight R u
        (Relation.mem_wellFoundedPart_iff.mpr ((Relation.isTerminating_iff.mp hwf).apply u)))
    (mem_groundTermsBoundedSize_iff.mpr ht)

/-- Under variable preservation and termination, every reduction sequence starting at a ground term
`t` with `t.size ≤ n` has length at most `derivationComplexity R hwf n`. -/
theorem length_le_derivationComplexity_of_isReductionSeq {R : Finset (RewriteRule F ar V)}
    (hvp : IsVarPreservingTRS R) (hwf : Relation.IsTerminating (RewriteStep R))
    {t : GroundTerm F ar} {n k : ℕ} (ht : t.size ≤ n)
    {seq : Fin (k + 1) → GroundTerm F ar} (hseq : IsReductionSeq R t k seq) :
    k ≤ derivationComplexity R hwf n :=
  (length_le_termDerivHeight_of_isReductionSeq hvp
    (Relation.mem_wellFoundedPart_iff.mpr ((Relation.isTerminating_iff.mp hwf).apply t))
    hseq).trans
    (termDerivHeight_le_derivationComplexity hwf ht)

end DerivationHeightAndComplexity

section NonVacuityWitnesses

private def boolAr : Bool → ℕ
  | false => 0
  | true => 1

private def boolConst : GroundTerm Bool boolAr :=
  GroundTerm.func false finZeroElim

private def boolSucc (t : GroundTerm Bool boolAr) : GroundTerm Bool boolAr :=
  GroundTerm.func true fun _ ↦ t

private lemma boolConst_ne_boolSucc (t : GroundTerm Bool boolAr) :
    boolConst ≠ boolSucc t := by
  intro h
  have hdepth : boolConst.depth = (boolSucc t).depth :=
    congrArg FirstOrder.Language.Term.depth h
  have h0 : boolConst.depth = 0 := rfl
  have h1 : t.depth < (boolSucc t).depth :=
    FirstOrder.Language.Term.depth_lt_func (L := FirstOrder.Language.ofArity Bool boolAr)
      ⟨true, rfl⟩ (fun _ ↦ t) ⟨0, Nat.zero_lt_one⟩
  omega

private instance instNontrivialGroundTermBoolAr : Nontrivial (GroundTerm Bool boolAr) :=
  ⟨⟨boolConst, boolSucc boolConst, boolConst_ne_boolSucc boolConst⟩⟩

private def boolRule : RewriteRule Bool boolAr ℕ :=
  ⟨FirstOrderTerm.func true fun _ ↦ .var 0, .var 0⟩

/-- Positive non-vacuity witness on a `[Nontrivial]` signature: a nonempty variable-preserving
finite TRS exists. -/
theorem exists_nontrivial_isVarPreservingTRS :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (R : Finset (RewriteRule F ar ℕ)),
      R.Nonempty ∧ IsVarPreservingTRS R := by
  refine ⟨Bool, inferInstance, boolAr, {boolRule}, Finset.singleton_nonempty _, ?_⟩
  intro rule hrule x hx
  rw [Finset.mem_singleton] at hrule
  subst hrule
  simp only [boolRule, RewriteRule.mk_lhs, RewriteRule.mk_rhs,
    FirstOrder.Language.Term.vars_var, FirstOrder.Language.Term.vars_func,
    Set.mem_singleton_iff, Set.mem_iUnion] at hx ⊢
  exact ⟨⟨0, Nat.zero_lt_one⟩, hx⟩

/-- Negative non-tautology witness on a `[Nontrivial]` signature: a finite TRS failing
`IsVarPreservingTRS` exists. -/
theorem exists_not_isVarPreservingTRS :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (R : Finset (RewriteRule F ar ℕ)),
      ¬ IsVarPreservingTRS R := by
  refine ⟨Bool, inferInstance, boolAr, {⟨boolConst.relabel Empty.elim, .var 0⟩}, ?_⟩
  intro hvp
  have hmem : (0 : ℕ) ∈ (boolConst.relabel Empty.elim : FirstOrderTerm Bool boolAr ℕ).vars :=
    hvp _ (Finset.mem_singleton_self _) (Set.mem_singleton _)
  rw [FirstOrder.Language.Term.vars_relabel_empty] at hmem
  exact Set.notMem_empty 0 hmem

private lemma boolRule_rewriteStep :
    RewriteStep ({boolRule} : Finset (RewriteRule Bool boolAr ℕ))
      (boolSucc boolConst) boolConst := by
  have hlhs : (boolRule.lhs.subst fun _ ↦ boolConst) = boolSucc boolConst := rfl
  have hrhs : (boolRule.rhs.subst fun _ ↦ boolConst) = boolConst := rfl
  rw [← hlhs, ← hrhs]
  exact RewriteStep.root (Finset.mem_singleton_self boolRule) (fun _ ↦ boolConst)

/-- Positive non-vacuity witness on `[Nontrivial]` carriers: distinct ground terms related by
`RewriteStep`. -/
theorem exists_nontrivial_rewriteStep :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (R : Finset (RewriteRule F ar ℕ)) (t s : GroundTerm F ar),
      t ≠ s ∧ RewriteStep R t s :=
  ⟨Bool, inferInstance, boolAr, inferInstance, {boolRule}, boolSucc boolConst, boolConst,
    (boolConst_ne_boolSucc boolConst).symm, boolRule_rewriteStep⟩

/-- Negative non-tautology witness on `[Nontrivial]` carriers: ground terms not related by
`RewriteStep`. -/
theorem exists_not_rewriteStep :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (R : Finset (RewriteRule F ar ℕ)) (t s : GroundTerm F ar), ¬ RewriteStep R t s := by
  refine ⟨Bool, inferInstance, boolAr, inferInstance, ∅, boolConst, boolConst, ?_⟩
  have hempty : ∀ u v : GroundTerm Bool boolAr,
      ¬ RewriteStep (∅ : Finset (RewriteRule Bool boolAr ℕ)) u v := by
    intro u v h
    induction h with
    | root hrule _ => exact Finset.notMem_empty _ hrule
    | context _ _ _ _ ih => exact ih
  exact hempty boolConst boolConst

/-- Positive non-vacuity witness on `[Nontrivial]` carriers: a nontrivial `1`-step reduction
sequence satisfying `IsReductionSeq`. -/
theorem exists_nontrivial_isReductionSeq :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (R : Finset (RewriteRule F ar ℕ)) (t : GroundTerm F ar) (seq : Fin 2 → GroundTerm F ar),
      seq 0 ≠ seq 1 ∧ IsReductionSeq R t 1 seq :=
  ⟨Bool, inferInstance, boolAr, inferInstance, {boolRule}, boolSucc boolConst,
    Fin.cons (boolSucc boolConst) (fun _ ↦ boolConst),
    (boolConst_ne_boolSucc boolConst).symm,
    isReductionSeq_cons boolRule_rewriteStep (isReductionSeq_zero _ _)⟩

/-- Negative non-tautology witness on `[Nontrivial]` carriers: a sequence failing
`IsReductionSeq`. -/
theorem exists_not_isReductionSeq :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (R : Finset (RewriteRule F ar ℕ)) (t : GroundTerm F ar) (seq : Fin 2 → GroundTerm F ar),
      ¬ IsReductionSeq R t 1 seq :=
  ⟨Bool, inferInstance, boolAr, inferInstance, {boolRule}, boolConst,
    fun _ ↦ boolSucc boolConst,
    fun ⟨h0, _⟩ ↦ boolConst_ne_boolSucc boolConst h0.symm⟩

end NonVacuityWitnesses

end
