module

public import PaperLib.Logic.ProofTheory.LexicographicPathOrder.Basic

import PaperLib.Logic.ProofTheory.LexicographicPathOrder.Buchholz
import Mathlib.Data.List.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Order.Compare
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Knuth–Bendix Ordering, Dershowitz LPO, and Ground Term-Rewrite Comparators

Total decidable `Ordering`-valued term-rewrite comparators and polymorphic reduction orders on
`FirstOrderTerm F ar V` and `GroundTerm F ar` under standard Lean axioms.

## Main definitions

* `PaperLib.TermRewriting.KnuthBendixCompare.IsAdmissibleWeight`: admissibility of `(w0, w)` with
  respect to symbol arities and precedence.
* `PaperLib.TermRewriting.KnuthBendixCompare.termWeight`, `varMultiset`, `varCount`,
  `IsUnaryZeroPow`: structural term weight, variable multisets, and unary zero-weight powers.
* `PaperLib.TermRewriting.KnuthBendixCompare.KboLT`, `ReducesUnderKbo`: polymorphic Knuth–Bendix
  ordering and finite-TRS orientation predicate.
* `PaperLib.TermRewriting.KnuthBendixCompare.lexOrdFin`, `knuthBendixTermCompare`,
  `lpoTermCompare`: kernel-computable three-way ground comparators for KBO and LPO.

## Main results

* `PaperLib.TermRewriting.KnuthBendixCompare.kboLT_isStrictOrder`, `KboLT.of_isSubterm`,
  `KboLT.func_congr_arg`, `KboLT.subst_lt`, `wellFounded_kboLT`: reduction-order and
  well-foundedness theorems for polymorphic KBO without finiteness assumptions on `F`.
* `PaperLib.TermRewriting.KnuthBendixCompare.isTerminating_rewriteStep_of_reducesUnderKbo`:
  strong normalization for finite TRSs oriented by an admissible well-founded KBO.
* `PaperLib.TermRewriting.KnuthBendixCompare.knuthBendixOrder_totalOnGround_rewriteOrder`,
  `lpoOrder_totalOnGround_rewriteOrder`: total ground reduction-order soundness for KBO and LPO.
* `PaperLib.TermRewriting.KnuthBendixCompare.lpoTermCompare_eq_lt_of_reducesUnderLpo_step`,
  `tupleLex_iff_listLex`, `distributivity_lpo_not_kbo`: Buchholz bridge, tuple/list
  lexicographic equivalence, and LPO–KBO distributivity separation.

## References

* Donald E. Knuth and Peter B. Bendix, *Simple word problems in universal algebras*, in
  *Computational Problems in Abstract Algebra*, Pergamon Press, 1970, pp. 263–297.
* Nachum Dershowitz, *Orderings for term-rewriting systems*, Theoretical Computer Science 17(3),
  1982, pp. 279–301, DOI: 10.1016/0304-3975(82)90026-3.
* Franz Baader and Tobias Nipkow, *Term Rewriting and All That*, Cambridge University Press,
  1998, DOI: 10.1017/cbo9781139172752.
-/

public section

namespace PaperLib.TermRewriting.KnuthBendixCompare

private lemma ofArity_size_lt_func {F : Type*} {ar : F → ℕ} {V : Type*} (f : F)
    (a : Fin (ar f) → FirstOrderTerm F ar V) (i : Fin (ar f)) :
    (a i).size < (FirstOrderTerm.func f a).size :=
  FirstOrder.Language.Term.size_lt_func (FirstOrder.Language.ofArityFunc f) a i
private lemma ofArity_func_inj {F : Type*} {ar : F → ℕ} {V : Type*} {g f : F}
    {b : Fin (ar g) → FirstOrderTerm F ar V} {a : Fin (ar f) → FirstOrderTerm F ar V}
    (h : FirstOrderTerm.func g b = FirstOrderTerm.func f a) : ∃ _ : g = f, HEq b a := by
  change FirstOrder.Language.Term.func (FirstOrder.Language.ofArityFunc g) b =
    FirstOrder.Language.Term.func (FirstOrder.Language.ofArityFunc f) a at h
  simp only [FirstOrder.Language.Term.func.injEq] at h; rcases h with ⟨har, hfg, hba⟩
  have hv : ∀ {m n : ℕ} {x : {x : F // ar x = m}} {y : {y : F // ar y = n}},
      m = n → HEq x y → x.1 = y.1 := by rintro m _ x y rfl hxy; exact congrArg _ (eq_of_heq hxy)
  exact ⟨hv har hfg, hba⟩
private lemma term_ind {F : Type*} {ar : F → ℕ} {V : Type*} {P : FirstOrderTerm F ar V → Prop}
    (hv : ∀ x, P (.var x)) (hf : ∀ f (a : Fin (ar f) → FirstOrderTerm F ar V),
      (∀ i, P (a i)) → P (FirstOrderTerm.func f a)) (t : FirstOrderTerm F ar V) : P t := by
  induction t with | var x => exact hv x | func f a ih => rcases f with ⟨f, rfl⟩; exact hf f a ih
private lemma term_func_cases {F : Type*} {ar : F → ℕ} {V : Type*}
    {P : FirstOrderTerm F ar V → Prop} (hv : ∀ x, P (.var x))
    (hf : ∀ f (a : Fin (ar f) → FirstOrderTerm F ar V), P (FirstOrderTerm.func f a))
    (t : FirstOrderTerm F ar V) : P t := term_ind hv (fun f a _ ↦ hf f a) t
private lemma term_size_ind {F : Type*} {ar : F → ℕ} {V : Type*} (P : FirstOrderTerm F ar V → Prop)
    (h : ∀ t, (∀ s : FirstOrderTerm F ar V, s.size < t.size → P s) → P t)
    (t : FirstOrderTerm F ar V) : P t :=
  (InvImage.wf FirstOrder.Language.Term.size wellFounded_lt).induction t h
private lemma term_pair_size_ind {F : Type*} {ar : F → ℕ} {V : Type*}
    (P : FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop)
    (h : ∀ s t, (∀ s' t', s'.size + t'.size < s.size + t.size → P s' t') → P s t)
    (s t : FirstOrderTerm F ar V) : P s t :=
  (InvImage.wf (fun p : FirstOrderTerm F ar V × FirstOrderTerm F ar V ↦ p.1.size + p.2.size)
    wellFounded_lt).induction (C := fun p ↦ P p.1 p.2) (s, t) fun ⟨u, v⟩ ih ↦ h u v (ih ⟨·, ·⟩ ·)
private lemma term_triple_size_ind {F : Type*} {ar : F → ℕ} {V : Type*}
    (P : FirstOrderTerm F ar V → FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop)
    (h : ∀ u s t, (∀ u' s' t',
      u'.size + s'.size + t'.size < u.size + s.size + t.size → P u' s' t') → P u s t)
    (u s t : FirstOrderTerm F ar V) : P u s t :=
  (InvImage.wf (fun p : FirstOrderTerm F ar V × FirstOrderTerm F ar V × FirstOrderTerm F ar V ↦
    p.1.size + p.2.1.size + p.2.2.size) wellFounded_lt).induction
    (C := fun p ↦ P p.1 p.2.1 p.2.2) (u, s, t) fun ⟨x, y, z⟩ ih ↦ h x y z (ih ⟨·, ·, ·⟩ ·)
private lemma ground_pair_ind {F : Type*} {ar : F → ℕ}
    (P : GroundTerm F ar → GroundTerm F ar → Prop)
    (h : ∀ g (b : Fin (ar g) → GroundTerm F ar) f (a : Fin (ar f) → GroundTerm F ar),
      (∀ s' t', s'.size + t'.size <
        (GroundTerm.func g b).size + (GroundTerm.func f a).size → P s' t') →
      P (GroundTerm.func g b) (GroundTerm.func f a)) (s t : GroundTerm F ar) : P s t :=
  term_pair_size_ind P (fun u v ih ↦ by cases u using term_func_cases with
    | hv x => exact Empty.elim x
    | hf g b => cases v using term_func_cases with
      | hv x => exact Empty.elim x | hf f a => exact h g b f a ih) s t
private lemma sum_fin_one {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n = 1) (f : Fin n → M) :
    ∑ i : Fin n, f i = f (Fin.cast h.symm ⟨0, Nat.zero_lt_one⟩) := by subst h; simp
private lemma fin_eq_one {n : ℕ} (h : n = 1) (i : Fin n) :
    i = Fin.cast h.symm ⟨0, Nat.zero_lt_one⟩ := by subst h; exact Fin.eq_zero i
private lemma func_eq_const_of_ar_one {F : Type*} {ar : F → ℕ} {V : Type*} {f : F} (hf : ar f = 1)
    (a : Fin (ar f) → FirstOrderTerm F ar V) : FirstOrderTerm.func f a =
      FirstOrderTerm.func f (fun _ ↦ a (Fin.cast hf.symm ⟨0, Nat.zero_lt_one⟩)) :=
  congrArg (FirstOrderTerm.func f) (funext fun j ↦ congrArg a (fin_eq_one hf j))
private lemma finset_sum_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ) (a : ℕ) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical induction s using Finset.induction with
  | empty => simp | insert x s hx ih => simp only [Finset.sum_insert hx, Nat.add_mul, ih]
private lemma multiset_bind_sum {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → Multiset β) : (∑ i ∈ s, f i).bind g = ∑ i ∈ s, (f i).bind g := by
  classical induction s using Finset.induction with
  | empty => simp | insert a s ha ih => simp only [Finset.sum_insert ha, Multiset.add_bind, ih]
private lemma multiset_sum_finset_map {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → Multiset α) (g : α → β) : ((∑ i ∈ s, f i).map g).sum = ∑ i ∈ s, ((f i).map g).sum := by
  classical induction s using Finset.induction with
  | empty => simp | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
private lemma multiset_card_mul_le_sum_map {α : Type*} (D : Multiset α) (g : α → ℕ) (w0 : ℕ)
    (hg : ∀ x, w0 ≤ g x) : D.card * w0 ≤ (D.map g).sum := by
  induction D using Multiset.induction with
  | empty => simp | cons x D ih =>
    simp only [Multiset.card_cons, Nat.succ_mul, Multiset.map_cons, Multiset.sum_cons]
    have := hg x; omega

section WeightedSignatures
variable {F : Type*} {ar : F → ℕ} {V : Type*}
/-- Admissibility of `(w0, w)` with respect to arities `ar` and precedence `prec`. -/
@[expose] def IsAdmissibleWeight (ar : F → ℕ) (w0 : ℕ) (w : F → ℕ) (prec : F → F → Prop) : Prop :=
  0 < w0 ∧ (∀ c : F, ar c = 0 → w0 ≤ w c) ∧ (∀ f g : F, ar f = 1 → w f = 0 → g ≠ f → prec g f)
/-- Definitional unfolding of `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_def (ar : F → ℕ) (w0 : ℕ) (w : F → ℕ) (prec : F → F → Prop) :
    IsAdmissibleWeight ar w0 w prec = (0 < w0 ∧ (∀ c : F, ar c = 0 → w0 ≤ w c) ∧
      (∀ f g : F, ar f = 1 → w f = 0 → g ≠ f → prec g f)) := rfl
/-- Characterization of `IsAdmissibleWeight`. -/
@[grind =] theorem isAdmissibleWeight_iff {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop} :
    IsAdmissibleWeight ar w0 w prec ↔ 0 < w0 ∧ (∀ c : F, ar c = 0 → w0 ≤ w c) ∧
      (∀ f g : F, ar f = 1 → w f = 0 → g ≠ f → prec g f) := Iff.rfl
/-- Uniqueness of unary zero-weight symbols under admissible weights and asymmetric `prec`. -/
theorem IsAdmissibleWeight.eq_of_unary_zero {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (hasymm : ∀ ⦃a b : F⦄, prec a b → ¬ prec b a)
    {f g : F} (hf : ar f = 1) (hwf : w f = 0) (hg : ar g = 1) (hwg : w g = 0) : f = g := by
  by_contra hne; exact hasymm (hadm.2.2 f g hf hwf (Ne.symm hne)) (hadm.2.2 g f hg hwg hne)
/-- Structural weight of a first-order term under variable weight `w0` and symbol weight `w`. -/
@[expose] def termWeight (w0 : ℕ) (w : F → ℕ) : FirstOrderTerm F ar V → ℕ
  | .var _ => w0 | FirstOrder.Language.Term.func f ts => w f.1 + ∑ i, termWeight w0 w (ts i)
/-- Term weight of a variable is `w0`. -/
@[simp, grind =] theorem termWeight_var (w0 : ℕ) (w : F → ℕ) (x : V) :
    termWeight (F := F) (ar := ar) w0 w (.var x) = w0 := rfl
/-- Term weight of a function application. -/
@[simp, grind =] theorem termWeight_func (w0 : ℕ) (w : F → ℕ) (f : F)
    (ts : Fin (ar f) → FirstOrderTerm F ar V) :
    termWeight w0 w (FirstOrderTerm.func f ts) = w f + ∑ i, termWeight w0 w (ts i) := rfl
/-- Under `IsAdmissibleWeight`, every term has weight at least `w0`. -/
theorem w0_le_termWeight {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (t : FirstOrderTerm F ar V) :
    w0 ≤ termWeight w0 w t := by
  induction t using term_ind with
  | hv _ => exact le_rfl
  | hf f ts ih =>
    rw [termWeight_func]; by_cases har : ar f = 0
    · have := hadm.2.1 f har; omega
    · let h0 : Fin (ar f) := ⟨0, Nat.pos_of_ne_zero har⟩
      have := Finset.single_le_sum (f := fun i ↦ termWeight w0 w (ts i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h0); have := ih h0; omega
/-- Unless `ar f = 1 ∧ w f = 0`, every immediate argument has strictly smaller weight. -/
theorem termWeight_arg_lt {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (f : F) (ts : Fin (ar f) → FirstOrderTerm F ar V)
    (i : Fin (ar f)) (hne : ¬ (ar f = 1 ∧ w f = 0)) :
    termWeight w0 w (ts i) < termWeight w0 w (FirstOrderTerm.func f ts) := by
  rw [termWeight_func]; by_cases h1 : ar f = 1
  · have : w f ≠ 0 := fun h0 ↦ hne ⟨h1, h0⟩
    have := Finset.single_le_sum (f := fun j ↦ termWeight w0 w (ts j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  · obtain ⟨j, hij⟩ : ∃ j : Fin (ar f), j ≠ i :=
      if hi0 : i.val = 0 then ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by simp [hi0])⟩
      else ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by simp; omega)⟩
    have := Finset.add_sum_erase Finset.univ (fun k ↦ termWeight w0 w (ts k)) (Finset.mem_univ i)
    have := Finset.single_le_sum (f := fun k ↦ termWeight w0 w (ts k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    have := w0_le_termWeight hadm (ts j); have := hadm.1; omega
/-- Variable-occurrence multiset of a first-order term. -/
@[expose] def varMultiset : FirstOrderTerm F ar V → Multiset V
  | .var x => {x} | FirstOrder.Language.Term.func _ ts => ∑ i, varMultiset (ts i)
/-- Variable-occurrence multiset of a variable. -/
@[simp, grind =] theorem varMultiset_var (x : V) :
    varMultiset (F := F) (ar := ar) (.var x) = {x} := rfl
/-- Variable-occurrence multiset of a function application. -/
@[simp, grind =] theorem varMultiset_func (f : F) (ts : Fin (ar f) → FirstOrderTerm F ar V) :
    varMultiset (FirstOrderTerm.func f ts) = ∑ i, varMultiset (ts i) := rfl
/-- Variable-occurrence multiset of a closed ground term is `0`. -/
@[simp, grind =] theorem varMultiset_ground (t : GroundTerm F ar) :
    varMultiset t = 0 := Subsingleton.elim _ 0
/-- Membership in `varMultiset t` coincides with `t.vars`. -/
theorem mem_varMultiset_iff (t : FirstOrderTerm F ar V) (x : V) :
    x ∈ varMultiset t ↔ x ∈ t.vars := by
  induction t using term_ind with
  | hv y => simp [varMultiset_var, FirstOrder.Language.Term.vars_var]
  | hf f ts ih =>
    simp only [varMultiset_func, Multiset.mem_sum, Finset.mem_univ, true_and,
      FirstOrder.Language.Term.vars_func, Set.mem_iUnion]; exact exists_congr ih
/-- Variable-occurrence multiset under substitution equals multiset bind. -/
theorem varMultiset_subst {W : Type*} (t : FirstOrderTerm F ar V)
    (σ : V → FirstOrderTerm F ar W) :
    varMultiset (t.subst σ) = (varMultiset t).bind (fun x ↦ varMultiset (σ x)) := by
  induction t using term_ind with
  | hv x => simp [FirstOrder.Language.Term.subst, varMultiset_var]
  | hf f ts ih => simp [FirstOrder.Language.Term.subst, varMultiset_func, ih, multiset_bind_sum]
/-- Subtraction-free weight identity for substitution. -/
theorem termWeight_subst_add {W : Type*} (w0 : ℕ) (w : F → ℕ) (t : FirstOrderTerm F ar V)
    (σ : V → FirstOrderTerm F ar W) :
    termWeight w0 w (t.subst σ) + (varMultiset t).card * w0 =
      termWeight w0 w t + ((varMultiset t).map (fun x ↦ termWeight w0 w (σ x))).sum := by
  induction t using term_ind with
  | hv x => simp [FirstOrder.Language.Term.subst, varMultiset_var, termWeight_var]; omega
  | hf f ts ih =>
    change termWeight w0 w (FirstOrderTerm.func f fun i ↦ (ts i).subst σ) + _ = _
    simp only [termWeight_func, varMultiset_func, Multiset.card_sum, finset_sum_mul,
      multiset_sum_finset_map]
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (ar f))) = Finset.univ)
      fun i _ ↦ ih i
    simp only [Finset.sum_add_distrib] at hsum; omega
/-- Number of occurrences of variable `x` in `t`. -/
@[expose] def varCount [DecidableEq V] (x : V) (t : FirstOrderTerm F ar V) : ℕ :=
  (varMultiset t).count x
/-- Variable count of `x` in `.var y`. -/
@[simp, grind =] theorem varCount_var [DecidableEq V] (x y : V) :
    varCount (F := F) (ar := ar) x (.var y) = if x = y then 1 else 0 := by
  simp [varCount, varMultiset_var, Multiset.count_singleton]
/-- Variable count of `x` in a function application. -/
@[simp, grind =] theorem varCount_func [DecidableEq V] (x : V) (f : F)
    (ts : Fin (ar f) → FirstOrderTerm F ar V) :
    varCount x (FirstOrderTerm.func f ts) = ∑ i, varCount x (ts i) := by
  simp [varCount, varMultiset_func, Multiset.count_sum']
/-- Variable count vanishes outside `t.varFinset`. -/
@[simp, grind =] theorem varCount_eq_zero_of_not_mem [DecidableEq V] {x : V}
    {t : FirstOrderTerm F ar V} (hx : x ∉ t.varFinset) : varCount x t = 0 := by
  by_contra hne
  exact (mt FirstOrder.Language.Term.mem_vars_iff_mem_varFinset.mp hx)
    ((mem_varMultiset_iff t x).mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
/-- Finitary characterization of `varMultiset` inclusion over `s.varFinset`. -/
theorem varMultiset_le_iff_forall_varFinset [DecidableEq V] {s t : FirstOrderTerm F ar V} :
    varMultiset s ≤ varMultiset t ↔ ∀ x ∈ s.varFinset, varCount x s ≤ varCount x t := by
  simp only [Multiset.le_iff_count, varCount]; refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  by_cases hx : x ∈ s.varFinset
  · exact h x hx
  · have := varCount_eq_zero_of_not_mem hx; simp only [varCount] at this; rw [this]; omega
/-- Exact substitution weight formula over `t.varFinset`. -/
theorem termWeight_subst {W : Type*} [DecidableEq V] {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (t : FirstOrderTerm F ar V)
    (σ : V → FirstOrderTerm F ar W) : termWeight w0 w (t.subst σ) =
      termWeight w0 w t + ∑ x ∈ t.varFinset, varCount x t * (termWeight w0 w (σ x) - w0) := by
  induction t using term_ind with
  | hv x =>
    have := w0_le_termWeight hadm (σ x)
    simp only [FirstOrder.Language.Term.subst, termWeight_var, FirstOrder.Language.Term.varFinset,
      Finset.sum_singleton, varCount_var, ↓reduceIte, one_mul]; omega
  | hf f ts ih =>
    change termWeight w0 w (FirstOrderTerm.func f fun i ↦ (ts i).subst σ) = _
    simp only [termWeight_func, ih]
    have hswap : ∑ x ∈ (FirstOrderTerm.func f ts).varFinset,
          (∑ i : Fin (ar f), varCount x (ts i)) * (termWeight w0 w (σ x) - w0) =
        ∑ i : Fin (ar f), ∑ x ∈ (FirstOrderTerm.func f ts).varFinset,
          varCount x (ts i) * (termWeight w0 w (σ x) - w0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ finset_sum_mul ..
    have hsub : ∀ i : Fin (ar f), ∑ x ∈ (FirstOrderTerm.func f ts).varFinset,
          varCount x (ts i) * (termWeight w0 w (σ x) - w0) =
        ∑ x ∈ (ts i).varFinset, varCount x (ts i) * (termWeight w0 w (σ x) - w0) := fun i ↦
      (Finset.sum_subset (fun x hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
        fun x _ hx ↦ by rw [varCount_eq_zero_of_not_mem hx, zero_mul]).symm
    simp only [varCount_func, hswap, hsub, Finset.sum_add_distrib]; omega
/-- Structural predicate characterizing `t = f^n (.var x)` (`n ≥ 1`, `ar f = 1`, `w f = 0`). -/
@[expose] def IsUnaryZeroPow (w : F → ℕ) (f : F) (x : V) : FirstOrderTerm F ar V → Prop
  | .var _ => False
  | FirstOrder.Language.Term.func g a =>
    ∃ (hg : g.1 = f) (har : ar f = 1), w f = 0 ∧
      let arg := a (Fin.cast (((congrArg ar hg).trans har).symm.trans g.2) ⟨0, Nat.zero_lt_one⟩)
      arg = .var x ∨ IsUnaryZeroPow w f x arg
/-- Decidability of `IsUnaryZeroPow`. -/
instance instDecidableIsUnaryZeroPow [DecidableEq F] [DecidableEq V] (w : F → ℕ) (f : F)
    (x : V) : DecidablePred (IsUnaryZeroPow (ar := ar) w f x)
  | .var _ => isFalse fun h ↦ h
  | FirstOrder.Language.Term.func g a =>
    if hg : g.1 = f then if har : ar f = 1 then if hw : w f = 0 then
      let arg := a (Fin.cast (((congrArg ar hg).trans har).symm.trans g.2) ⟨0, Nat.zero_lt_one⟩)
      let _ : Decidable (IsUnaryZeroPow w f x arg) := instDecidableIsUnaryZeroPow w f x arg
      decidable_of_iff (arg = .var x ∨ IsUnaryZeroPow w f x arg)
        ⟨fun h ↦ ⟨hg, har, hw, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, _, h, _⟩ ↦ hw h else isFalse fun ⟨_, h, _⟩ ↦ har h
    else isFalse fun ⟨h, _⟩ ↦ hg h
/-- Every term satisfying `IsUnaryZeroPow w f x t` has variable multiset `{x}`. -/
theorem varMultiset_eq_of_isUnaryZeroPow {w : F → ℕ} {f : F} {x : V} {t : FirstOrderTerm F ar V}
    (h : IsUnaryZeroPow w f x t) : varMultiset t = {x} := by
  induction t using term_ind with
  | hv _ => exact False.elim h
  | hf g a ih =>
    rcases h with ⟨rfl, har, _, heq | hrec⟩ <;> simp only [varMultiset_func, sum_fin_one har]
    · rw [heq]; rfl
    · exact ih _ hrec
/-- Every term satisfying `IsUnaryZeroPow w f x t` has weight `w0`. -/
theorem termWeight_eq_of_isUnaryZeroPow {w0 : ℕ} {w : F → ℕ} {f : F} {x : V}
    {t : FirstOrderTerm F ar V} (h : IsUnaryZeroPow w f x t) : termWeight w0 w t = w0 := by
  induction t using term_ind with
  | hv _ => exact False.elim h
  | hf g a ih =>
    rcases h with ⟨rfl, har, hw, heq | hrec⟩ <;>
      simp only [termWeight_func, sum_fin_one har, hw, zero_add]
    · rw [heq]; rfl
    · exact ih _ hrec
/-- Any term of minimal weight `w0` containing `x` is either `.var x` or `f^n (.var x)`. -/
theorem isUnaryZeroPow_of_termWeight_eq_w0 {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (hasymm : ∀ ⦃a b : F⦄, prec a b → ¬ prec b a)
    {x : V} {t : FirstOrderTerm F ar V} (hx : x ∈ varMultiset t)
    (hw : termWeight w0 w t = w0) : t = .var x ∨ ∃ f : F, IsUnaryZeroPow w f x t := by
  induction t using term_ind with
  | hv y =>
    simp only [varMultiset_var, Multiset.mem_singleton] at hx; exact Or.inl (by subst hx; rfl)
  | hf g a ih =>
    have har1 : ar g = 1 := by
      by_contra hne; rcases Nat.lt_trichotomy (ar g) 1 with h0 | h1 | h2
      · rw [varMultiset_func, Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)] at hx
        exact Multiset.notMem_zero x hx
      · exact hne h1
      · have : ar g * w0 ≤ ∑ i : Fin (ar g), termWeight w0 w (a i) := by
          simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ w0_le_termWeight hadm (a i)
        have := Nat.mul_le_mul_right w0 h2; rw [termWeight_func] at hw; have := hadm.1; omega
    rw [termWeight_func, sum_fin_one har1] at hw; rw [varMultiset_func, sum_fin_one har1] at hx
    have := w0_le_termWeight hadm (a (Fin.cast har1.symm ⟨0, Nat.zero_lt_one⟩))
    have hwg : w g = 0 := by omega
    rcases ih _ hx (by omega) with haeq | ⟨f, hf⟩
    · exact Or.inr ⟨g, rfl, har1, hwg, Or.inl haeq⟩
    · have hfg : f = g := by
        cases hterm : a (Fin.cast har1.symm ⟨0, Nat.zero_lt_one⟩) using term_func_cases with
        | hv _ => rw [hterm] at hf; exact False.elim hf
        | hf f' b' =>
          rw [hterm] at hf; rcases hf with ⟨rfl, har', hwf', _⟩
          exact hadm.eq_of_unary_zero hasymm har' hwf' har1 hwg
      subst hfg; exact Or.inr ⟨f, rfl, har1, hwg, Or.inr hf⟩
end WeightedSignatures

section KnuthBendixOrdering
variable {F : Type*} {ar : F → ℕ} {V : Type*}

/-- Polymorphic Knuth–Bendix ordering `KboLT w0 w prec s t` (`s <_{kbo} t`). -/
def KboLT (w0 : ℕ) (w : F → ℕ) (prec : F → F → Prop) :
    FirstOrderTerm F ar V → FirstOrderTerm F ar V → Prop
  | s, t =>
    varMultiset s ≤ varMultiset t ∧ (termWeight w0 w s < termWeight w0 w t ∨
      (termWeight w0 w s = termWeight w0 w t ∧ match s, t with
        | _, .var _ => False
        | .var x, FirstOrder.Language.Term.func f _ => IsUnaryZeroPow w f.1 x t
        | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
          prec g.1 f.1 ∨ (∃ hfg : f.1 = g.1,
            let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
            ∃ i, (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
              KboLT w0 w prec (b (Fin.cast hl i)) (a i))))
termination_by s t => s.size + t.size
decreasing_by
  exact Nat.add_lt_add (FirstOrder.Language.Term.size_lt_func g b (Fin.cast hl i))
    (FirstOrder.Language.Term.size_lt_func f a i)
/-- Definitional expansion of `KboLT`. -/
theorem kboLT_def (w0 : ℕ) (w : F → ℕ) (prec : F → F → Prop) (s t : FirstOrderTerm F ar V) :
    KboLT w0 w prec s t = (varMultiset s ≤ varMultiset t ∧
      (termWeight w0 w s < termWeight w0 w t ∨ (termWeight w0 w s = termWeight w0 w t ∧
        match s, t with
        | _, .var _ => False
        | .var x, FirstOrder.Language.Term.func f _ => IsUnaryZeroPow w f.1 x t
        | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
          prec g.1 f.1 ∨ (∃ hfg : f.1 = g.1,
            let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
            ∃ i, (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
              KboLT w0 w prec (b (Fin.cast hl i)) (a i))))) := by
  cases s <;> cases t <;> conv_lhs => rw [KboLT]
private def decVarLe [DecidableEq V] (s t : FirstOrderTerm F ar V) :
    Decidable (varMultiset s ≤ varMultiset t) :=
  decidable_of_iff _ varMultiset_le_iff_forall_varFinset.symm
/-- Kernel-reducible decidability of `KboLT`. -/
@[instance_reducible]
def KboLT.instDecidableRel [DecidableEq F] [DecidableEq V] (w0 : ℕ) (w : F → ℕ)
    (prec : F → F → Prop) [DecidableRel prec] :
    DecidableRel (KboLT (ar := ar) (V := V) w0 w prec)
  | s, .var y =>
    let _ := decVarLe s (.var y)
    decidable_of_iff (varMultiset s ≤ varMultiset (.var y) ∧
        termWeight w0 w s < termWeight w0 w (.var y))
      ⟨fun ⟨hv, hlt⟩ ↦ (kboLT_def w0 w prec s (.var y)).symm ▸ ⟨hv, Or.inl hlt⟩, fun h ↦ by
        rw [kboLT_def] at h
        exact ⟨h.1, h.2.elim id fun ⟨_, hm⟩ ↦ by cases s <;> exact False.elim hm⟩⟩
  | .var x, FirstOrder.Language.Term.func f a =>
    let t := FirstOrder.Language.Term.func f a
    let _ := decVarLe (.var x) t; let _ := instDecidableIsUnaryZeroPow w f.1 x t
    decidable_of_iff _ (Eq.to_iff (kboLT_def w0 w prec (.var x) t)).symm
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    let s := FirstOrder.Language.Term.func g b; let t := FirstOrder.Language.Term.func f a
    let _ := decVarLe s t
    let _ : Decidable (∃ hfg : f.1 = g.1, let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
        ∃ i, (∀ k, k < i → b (Fin.cast hl k) = a k) ∧
          KboLT w0 w prec (b (Fin.cast hl i)) (a i)) :=
      if hfg : f.1 = g.1 then
        let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
        let _ := fun i ↦ KboLT.instDecidableRel w0 w prec (b (Fin.cast hl i)) (a i)
        decidable_of_iff _ ⟨fun h ↦ ⟨hfg, h⟩, fun ⟨_, h⟩ ↦ h⟩
      else isFalse fun ⟨h, _⟩ ↦ hfg h
    decidable_of_iff _ (Eq.to_iff (kboLT_def w0 w prec s t)).symm
termination_by s t => s.size + t.size
decreasing_by
  exact Nat.add_lt_add (FirstOrder.Language.Term.size_lt_func g b (Fin.cast hl i))
    (FirstOrder.Language.Term.size_lt_func f a i)
attribute [instance] KboLT.instDecidableRel

section KboProps
variable {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
/-- Variable-occurrence dominance under `KboLT`. -/
theorem KboLT.varMultiset_le {s t : FirstOrderTerm F ar V} (h : KboLT w0 w prec s t) :
    varMultiset s ≤ varMultiset t := by rw [kboLT_def] at h; exact h.1
/-- Variable inclusion under `KboLT`. -/
theorem KboLT.vars_subset {s t : FirstOrderTerm F ar V} (h : KboLT w0 w prec s t) :
    s.vars ⊆ t.vars := fun x hx ↦ (mem_varMultiset_iff t x).mp
  (Multiset.mem_of_le h.varMultiset_le ((mem_varMultiset_iff s x).mpr hx))
/-- Weight monotonicity under `KboLT`. -/
theorem KboLT.termWeight_le {s t : FirstOrderTerm F ar V} (h : KboLT w0 w prec s t) :
    termWeight w0 w s ≤ termWeight w0 w t := by
  rw [kboLT_def] at h; rcases h.2 with hlt | ⟨heq, _⟩ <;> omega
/-- Under `IsAdmissibleWeight`, no term precedes a variable under `KboLT`. -/
@[grind =] theorem kboLT_var_iff (hadm : IsAdmissibleWeight ar w0 w prec)
    {s : FirstOrderTerm F ar V} {x : V} : KboLT w0 w prec s (.var x) ↔ False := by
  rw [kboLT_def]; simp only [iff_false, not_and]; intro _
  have := w0_le_termWeight hadm s; rintro (hlt | ⟨_, hm⟩)
  · rw [termWeight_var] at hlt; omega
  · cases s <;> exact hm
private lemma kboLT_func_func_iff {g f : F} {b : Fin (ar g) → FirstOrderTerm F ar V}
    {a : Fin (ar f) → FirstOrderTerm F ar V} :
    KboLT w0 w prec (FirstOrderTerm.func g b) (FirstOrderTerm.func f a) ↔
      varMultiset (FirstOrderTerm.func g b) ≤ varMultiset (FirstOrderTerm.func f a) ∧
      (termWeight w0 w (FirstOrderTerm.func g b) < termWeight w0 w (FirstOrderTerm.func f a) ∨
        (termWeight w0 w (FirstOrderTerm.func g b) = termWeight w0 w (FirstOrderTerm.func f a) ∧
          (prec g f ∨ (∃ hfg : f = g, Relation.TupleLex (KboLT w0 w prec)
            (fun i ↦ b (Fin.cast (congrArg ar hfg) i)) a)))) := by
  rw [kboLT_def]; simp only [Relation.tupleLex_iff]
/-- Full characterization of `KboLT w0 w prec s (FirstOrderTerm.func f a)`. -/
@[grind =] theorem kboLT_func_iff {s : FirstOrderTerm F ar V} {f : F}
    {a : Fin (ar f) → FirstOrderTerm F ar V} :
    KboLT w0 w prec s (FirstOrderTerm.func f a) ↔
      varMultiset s ≤ varMultiset (FirstOrderTerm.func f a) ∧
      (termWeight w0 w s < termWeight w0 w (FirstOrderTerm.func f a) ∨
        (termWeight w0 w s = termWeight w0 w (FirstOrderTerm.func f a) ∧
          ((∃ x : V, s = .var x ∧ IsUnaryZeroPow w f x (FirstOrderTerm.func f a)) ∨
            (∃ (g : F) (b : Fin (ar g) → FirstOrderTerm F ar V),
              s = FirstOrderTerm.func g b ∧ prec g f) ∨
            (∃ b : Fin (ar f) → FirstOrderTerm F ar V,
              s = FirstOrderTerm.func f b ∧ Relation.TupleLex (KboLT w0 w prec) b a)))) := by
  cases s using term_func_cases with
  | hv x =>
    rw [kboLT_def]
    refine ⟨fun ⟨hv, hw⟩ ↦ ⟨hv, hw.imp id fun ⟨he, hm⟩ ↦ ⟨he, Or.inl ⟨x, rfl, hm⟩⟩⟩, fun
      | ⟨hv, .inl hlt⟩ => ⟨hv, .inl hlt⟩
      | ⟨hv, .inr ⟨he, .inl ⟨_, hy, hp⟩⟩⟩ => by cases hy; exact ⟨hv, .inr ⟨he, hp⟩⟩
      | ⟨_, .inr ⟨_, .inr (.inl ⟨_, _, heq, _⟩)⟩⟩
      | ⟨_, .inr ⟨_, .inr (.inr ⟨_, heq, _⟩)⟩⟩ => by cases heq⟩
  | hf g b =>
    rw [kboLT_func_func_iff]
    refine ⟨fun
      | ⟨hv, .inl hlt⟩ => ⟨hv, .inl hlt⟩
      | ⟨hv, .inr ⟨he, .inl hp⟩⟩ => ⟨hv, .inr ⟨he, .inr (.inl ⟨g, b, rfl, hp⟩)⟩⟩
      | ⟨hv, .inr ⟨he, .inr ⟨hfg, hlex⟩⟩⟩ => by
          subst hfg; exact ⟨hv, .inr ⟨he, .inr (.inr ⟨b, rfl, by simpa using hlex⟩)⟩⟩, fun
      | ⟨hv, .inl hlt⟩ => ⟨hv, .inl hlt⟩
      | ⟨_, .inr ⟨_, .inl ⟨_, heq, _⟩⟩⟩ => by cases heq
      | ⟨hv, .inr ⟨he, .inr (.inl ⟨_, _, heq, hp⟩)⟩⟩ => by
          obtain ⟨rfl, _⟩ := ofArity_func_inj heq; exact ⟨hv, .inr ⟨he, .inl hp⟩⟩
      | ⟨hv, .inr ⟨he, .inr (.inr ⟨_, heq, hlex⟩)⟩⟩ => by
          obtain ⟨rfl, hba⟩ := ofArity_func_inj heq; obtain rfl := eq_of_heq hba
          exact ⟨hv, .inr ⟨he, .inr ⟨rfl, by simpa using hlex⟩⟩⟩⟩
/-- Immediate subterm property for `KboLT`. -/
theorem KboLT.arg_lt (hadm : IsAdmissibleWeight ar w0 w prec) (f : F)
    (a : Fin (ar f) → FirstOrderTerm F ar V) (i : Fin (ar f)) :
    KboLT w0 w prec (a i) (FirstOrderTerm.func f a) :=
  (term_size_ind (fun u ↦ ∀ (g : F) (b : Fin (ar g) → FirstOrderTerm F ar V) (j : Fin (ar g)),
      b j = u → KboLT w0 w prec u (FirstOrderTerm.func g b)) fun u ih g b j hbj ↦ by
    rw [kboLT_func_iff]
    have hvar : varMultiset u ≤ varMultiset (FirstOrderTerm.func g b) := by
      rw [← hbj, varMultiset_func]
      exact Multiset.le_iff_exists_add.mpr ⟨∑ k ∈ Finset.univ.erase j, varMultiset (b k),
        (Finset.add_sum_erase Finset.univ (fun k ↦ varMultiset (b k)) (Finset.mem_univ j)).symm⟩
    refine ⟨hvar, ?_⟩; by_cases h10 : ar g = 1 ∧ w g = 0
    · rcases h10 with ⟨har1, hwg⟩
      have hweq : termWeight w0 w u = termWeight w0 w (FirstOrderTerm.func g b) := by
        rw [← hbj, termWeight_func, hwg, zero_add, sum_fin_one har1, fin_eq_one har1 j]
      refine Or.inr ⟨hweq, ?_⟩; cases hu : u using term_func_cases with
      | hv x =>
        exact Or.inl ⟨x, rfl, rfl, har1, hwg, Or.inl (by rw [← fin_eq_one har1 j, hbj, hu])⟩
      | hf k c =>
        by_cases hkg : k = g
        · subst hkg; refine Or.inr (Or.inr ⟨c, rfl, Relation.tupleLex_iff.mpr ⟨j, fun m hm ↦
            absurd ((fin_eq_one har1 m).trans (fin_eq_one har1 j).symm) (Fin.ne_of_lt hm), ?_⟩⟩)
          have hb' := ih (c j) (hu ▸ ofArity_size_lt_func k c j) k c j rfl
          change KboLT w0 w prec (c j) (b j); rwa [hbj, hu]
        · exact Or.inr (Or.inl ⟨k, c, rfl, hadm.2.2 g k har1 hwg hkg⟩)
    · exact Or.inl (hbj ▸ termWeight_arg_lt hadm g b j h10)) (a i) f a i rfl
/-- Transitivity of `KboLT`. -/
theorem KboLT.trans (hadm : IsAdmissibleWeight ar w0 w prec) (hirr : ∀ f : F, ¬ prec f f)
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    {u s t : FirstOrderTerm F ar V} (hus : KboLT w0 w prec u s) (hst : KboLT w0 w prec s t) :
    KboLT w0 w prec u t := by
  have hasymm : ∀ ⦃a b : F⦄, prec a b → ¬ prec b a := fun _ _ hab hba ↦ hirr _ (htrans hab hba)
  refine term_triple_size_ind (fun u s t ↦ KboLT w0 w prec u s → KboLT w0 w prec s t →
    KboLT w0 w prec u t) (fun u s t ih hus hst ↦ ?_) u s t hus hst
  cases t using term_func_cases with
  | hv _ => exact False.elim ((kboLT_var_iff hadm).mp hst)
  | hf f a =>
    have := hus.termWeight_le; have := hst.termWeight_le
    by_cases hwlt : termWeight w0 w u < termWeight w0 w (FirstOrderTerm.func f a)
    · rw [kboLT_def]; exact ⟨hus.varMultiset_le.trans hst.varMultiset_le, Or.inl hwlt⟩
    · have hwus : termWeight w0 w u = termWeight w0 w s := by omega
      have hwst : termWeight w0 w s = termWeight w0 w (FirstOrderTerm.func f a) := by omega
      cases s using term_func_cases with
      | hv _ => exact False.elim ((kboLT_var_iff hadm).mp hus)
      | hf g b =>
        rcases (kboLT_func_func_iff.mp hst).2 with hstlt | ⟨_, hst_eq⟩; · omega
        cases u using term_func_cases with
        | hv x =>
          rcases (kboLT_func_iff.mp hus).2 with
            huslt | ⟨_, ⟨_, hy, hux⟩ | ⟨_, _, heq, _⟩ | ⟨_, heq, _⟩⟩
          · omega
          · cases hy
            have hxmem : x ∈ varMultiset (FirstOrderTerm.func f a) := Multiset.mem_of_le
              hst.varMultiset_le ((varMultiset_eq_of_isUnaryZeroPow hux) ▸
                Multiset.mem_singleton_self x)
            rcases isUnaryZeroPow_of_termWeight_eq_w0 hadm hasymm hxmem
              (hwst.symm.trans (termWeight_eq_of_isUnaryZeroPow hux)) with
              heqv | ⟨_, rfl, har, hw, hor⟩
            · cases heqv
            · rw [kboLT_func_iff]
              exact ⟨hus.varMultiset_le.trans hst.varMultiset_le,
                Or.inr ⟨hwus.trans hwst, Or.inl ⟨x, rfl, rfl, har, hw, hor⟩⟩⟩
          · cases heq
          · cases heq
        | hf k c =>
          rw [kboLT_func_func_iff]
          refine ⟨hus.varMultiset_le.trans hst.varMultiset_le, Or.inr ⟨hwus.trans hwst, ?_⟩⟩
          rcases (kboLT_func_func_iff.mp hus).2 with huslt | ⟨_, hkg | ⟨rfl, hlex_cb⟩⟩
          · omega
          · rcases hst_eq with hgf | ⟨rfl, _⟩
            · exact Or.inl (htrans hkg hgf)
            · exact Or.inl hkg
          · rcases hst_eq with hgf | ⟨rfl, hlex_ba⟩
            · exact Or.inl hgf
            · refine Or.inr ⟨rfl, Relation.tupleLex_iff.mpr ?_⟩
              rcases Relation.tupleLex_iff.mp hlex_cb with ⟨i₁, hpre₁, hlt₁⟩
              rcases Relation.tupleLex_iff.mp hlex_ba with ⟨i₂, hpre₂, hlt₂⟩
              rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
              · exact ⟨i₁, fun m hm ↦ (hpre₁ m hm).trans (hpre₂ m (hm.trans h12)),
                  hpre₂ i₁ h12 ▸ hlt₁⟩
              · exact ⟨i₁, fun m hm ↦ (hpre₁ m hm).trans (hpre₂ m hm),
                  ih (c i₁) (b i₁) (a i₁) (Nat.add_lt_add (Nat.add_lt_add
                    (ofArity_size_lt_func _ c i₁) (ofArity_size_lt_func _ b i₁))
                    (ofArity_size_lt_func _ a i₁)) hlt₁ hlt₂⟩
              · exact ⟨i₂, fun m hm ↦ (hpre₁ m (hm.trans h21)).trans (hpre₂ m hm),
                  (hpre₁ i₂ h21).symm ▸ hlt₂⟩
/-- Strict subterm step for `KboLT`. -/
theorem KboLT.sub_of_lt_arg (hadm : IsAdmissibleWeight ar w0 w prec) (hirr : ∀ f : F, ¬ prec f f)
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    {s : FirstOrderTerm F ar V} {f : F} {a : Fin (ar f) → FirstOrderTerm F ar V}
    (i : Fin (ar f)) (h : KboLT w0 w prec s (a i)) :
    KboLT w0 w prec s (FirstOrderTerm.func f a) :=
  KboLT.trans hadm hirr htrans h (KboLT.arg_lt hadm f a i)
/-- Proper subterm property for `KboLT`. -/
theorem KboLT.of_isSubterm (hadm : IsAdmissibleWeight ar w0 w prec) (hirr : ∀ f : F, ¬ prec f f)
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    {s t : FirstOrderTerm F ar V} (hsub : s.IsSubterm t) (hne : s ≠ t) :
    KboLT w0 w prec s t := by
  induction t using term_ind with
  | hv _ => rw [FirstOrder.Language.Term.isSubterm_var_iff] at hsub; exact absurd hsub hne
  | hf f a ih =>
    rw [FirstOrder.Language.Term.isSubterm_func_iff] at hsub; rcases hsub with rfl | ⟨i, hi⟩
    · exact absurd rfl hne
    · by_cases hsai : s = a i
      · subst hsai; exact KboLT.arg_lt hadm f a i
      · exact KboLT.sub_of_lt_arg hadm hirr htrans i (ih i hi hsai)
/-- Irreflexivity of `KboLT`. -/
theorem KboLT.irrefl (hadm : IsAdmissibleWeight ar w0 w prec) (hirr : ∀ f : F, ¬ prec f f)
    (t : FirstOrderTerm F ar V) : ¬ KboLT w0 w prec t t := by
  refine term_size_ind (fun u ↦ ¬ KboLT w0 w prec u u) (fun u ih huu ↦ ?_) t
  cases u using term_func_cases with
  | hv _ => exact (kboLT_var_iff hadm).mp huu
  | hf f a =>
    rcases (kboLT_func_func_iff.mp huu).2 with hlt | ⟨_, hp | ⟨_, hlex⟩⟩
    · exact Nat.lt_irrefl _ hlt
    · exact hirr f hp
    · rcases Relation.tupleLex_iff.mp hlex with ⟨i, _, hlt⟩
      exact ih (a i) (ofArity_size_lt_func f a i) hlt
/-- `IsStrictOrder` for `KboLT` under `IsAdmissibleWeight` and `[IsStrictOrder F prec]`. -/
theorem kboLT_isStrictOrder (hadm : IsAdmissibleWeight ar w0 w prec) [IsStrictOrder F prec] :
    IsStrictOrder (FirstOrderTerm F ar V) (KboLT w0 w prec) :=
  { irrefl := KboLT.irrefl hadm _root_.irrefl
    trans := fun _ _ _ ↦ KboLT.trans hadm _root_.irrefl fun _ _ _ ↦ IsTrans.trans _ _ _ }
/-- Single-argument context monotonicity of `KboLT`. -/
theorem KboLT.func_congr_arg (f : F) {b a : Fin (ar f) → FirstOrderTerm F ar V} (i : Fin (ar f))
    (hlt : KboLT w0 w prec (b i) (a i)) (heq : ∀ j : Fin (ar f), j ≠ i → b j = a j) :
    KboLT w0 w prec (FirstOrderTerm.func f b) (FirstOrderTerm.func f a) := by
  rw [kboLT_func_func_iff]
  have hvar : varMultiset (FirstOrderTerm.func f b) ≤ varMultiset (FirstOrderTerm.func f a) := by
    simp only [varMultiset_func]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ varMultiset (b j)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ varMultiset (a j)) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj ↦ congrArg varMultiset (heq j (Finset.ne_of_mem_erase hj))]
    exact add_le_add hlt.varMultiset_le le_rfl
  have := Finset.sum_congr (rfl : Finset.univ.erase i = Finset.univ.erase i)
    fun j hj ↦ congrArg (termWeight w0 w) (heq j (Finset.ne_of_mem_erase hj))
  have := Finset.add_sum_erase Finset.univ (fun j ↦ termWeight w0 w (b j)) (Finset.mem_univ i)
  have := Finset.add_sum_erase Finset.univ (fun j ↦ termWeight w0 w (a j)) (Finset.mem_univ i)
  refine ⟨hvar, ?_⟩; by_cases hwt : termWeight w0 w (b i) < termWeight w0 w (a i)
  · left; simp only [termWeight_func]; omega
  · have := le_antisymm hlt.termWeight_le (not_lt.mp hwt)
    exact Or.inr ⟨by simp only [termWeight_func]; omega,
      Or.inr ⟨rfl, Relation.tupleLex_single_coord i hlt heq⟩⟩
private def unaryIter (f : F) (hf : ar f = 1) :
    ℕ → FirstOrderTerm F ar V → FirstOrderTerm F ar V
  | 0, u => u | n + 1, u => FirstOrderTerm.func f fun _ ↦ unaryIter f hf n u
private lemma exists_unaryIter_of_isUnaryZeroPow {W : Type*} {f : F} {x : V}
    {t : FirstOrderTerm F ar V} (ht : IsUnaryZeroPow w f x t) (σ : V → FirstOrderTerm F ar W) :
    ∃ (n : ℕ) (hf : ar f = 1), 1 ≤ n ∧ w f = 0 ∧ t.subst σ = unaryIter f hf n (σ x) := by
  induction t using term_ind with
  | hv _ => exact False.elim ht
  | hf g a ih =>
    rcases ht with ⟨rfl, har1, hwg, heq | hrec⟩
    · refine ⟨1, har1, le_rfl, hwg, congrArg (FirstOrderTerm.func g) (funext fun j ↦ ?_)⟩
      rw [fin_eq_one har1 j, heq]; rfl
    · obtain ⟨n, _, hn, _, hsub⟩ := ih _ hrec
      refine ⟨n + 1, har1, by omega, hwg, congrArg (FirstOrderTerm.func g) (funext fun j ↦ ?_)⟩
      rw [fin_eq_one har1 j, hsub]
private lemma kboLT_unaryIter (hadm : IsAdmissibleWeight ar w0 w prec) {f : F} (hf : ar f = 1)
    (hw : w f = 0) (n : ℕ) (hn : 1 ≤ n) (u : FirstOrderTerm F ar V) :
    KboLT w0 w prec u (unaryIter f hf n u) := by
  have hvar : ∀ k (v : FirstOrderTerm F ar V), varMultiset (unaryIter f hf k v) = varMultiset v :=
    fun k v ↦ by induction k with
      | zero => rfl | succ k ih => simp only [unaryIter, varMultiset_func, sum_fin_one hf]; exact ih
  have hwt : ∀ k (v : FirstOrderTerm F ar V), termWeight w0 w (unaryIter f hf k v) =
    termWeight w0 w v := fun k v ↦ by induction k with
      | zero => rfl
      | succ k ih => simp only [unaryIter, termWeight_func, hw, zero_add, sum_fin_one hf]; exact ih
  have hswap : ∀ k (v : FirstOrderTerm F ar V), unaryIter f hf k (FirstOrderTerm.func f fun _ ↦ v) =
      FirstOrderTerm.func f fun _ ↦ unaryIter f hf k v := fun k v ↦ by
    induction k with | zero => rfl | succ k ih => simp only [unaryIter, ih]
  refine term_size_ind (fun u ↦ KboLT w0 w prec u (unaryIter f hf n u)) (fun u ih ↦ ?_) u
  cases u using term_func_cases with
  | hv y =>
    rcases n with _ | m; · omega
    have hpow : ∀ k, 1 ≤ k → IsUnaryZeroPow w f y (unaryIter f hf k (.var y)) := fun k hk ↦ by
      induction k with | zero => omega | succ k ihk =>
        rcases k with _ | k <;> [exact ⟨rfl, hf, hw, Or.inl rfl⟩;
          exact ⟨rfl, hf, hw, Or.inr (ihk (Nat.succ_pos k))⟩]
    rw [unaryIter, kboLT_func_iff]
    exact ⟨by rw [← unaryIter, hvar], Or.inr ⟨by rw [← unaryIter, hwt],
      Or.inl ⟨y, rfl, hpow (m + 1) hn⟩⟩⟩
  | hf g c =>
    rcases n with _ | m; · omega
    have hweq : termWeight w0 w (FirstOrderTerm.func g c) =
        termWeight w0 w (unaryIter f hf (m + 1) (FirstOrderTerm.func g c)) := (hwt _ _).symm
    have hveq : varMultiset (FirstOrderTerm.func g c) ≤
        varMultiset (unaryIter f hf (m + 1) (FirstOrderTerm.func g c)) := by rw [hvar]
    by_cases hgf : g = f
    · subst hgf
      have hun : unaryIter g hf (m + 1) (FirstOrderTerm.func g c) = FirstOrderTerm.func g fun _ ↦
          unaryIter g hf (m + 1) (c (Fin.cast hf.symm ⟨0, Nat.zero_lt_one⟩)) := by
        rw [func_eq_const_of_ar_one hf c]; exact hswap (m + 1) _
      rw [hun, kboLT_func_func_iff]
      exact ⟨hun ▸ hveq, Or.inr ⟨hun ▸ hweq, Or.inr ⟨rfl, Relation.tupleLex_iff.mpr
        ⟨Fin.cast hf.symm ⟨0, Nat.zero_lt_one⟩,
          fun k hk ↦ absurd (fin_eq_one hf k) (Fin.ne_of_lt hk),
          ih _ (ofArity_size_lt_func g c _)⟩⟩⟩⟩
    · rw [unaryIter, kboLT_func_func_iff]
      exact ⟨hveq, Or.inr ⟨hweq, Or.inl (hadm.2.2 f g hf hw hgf)⟩⟩
/-- Substitution stability of `KboLT`. -/
theorem KboLT.subst_lt {W : Type*} (hadm : IsAdmissibleWeight ar w0 w prec)
    {s t : FirstOrderTerm F ar V} (h : KboLT w0 w prec s t) (σ : V → FirstOrderTerm F ar W) :
    KboLT w0 w prec (s.subst σ) (t.subst σ) := by
  refine term_pair_size_ind
    (fun u v ↦ KboLT w0 w prec u v → KboLT w0 w prec (u.subst σ) (v.subst σ))
    (fun u v ih huv ↦ ?_) s t h
  obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp huv.varMultiset_le
  have hvar : varMultiset (u.subst σ) ≤ varMultiset (v.subst σ) := by
    rw [varMultiset_subst, varMultiset_subst, hD, Multiset.add_bind]
    exact Multiset.le_iff_exists_add.mpr ⟨D.bind fun x ↦ varMultiset (σ x), rfl⟩
  have := termWeight_subst_add w0 w u σ; have hbalv := termWeight_subst_add w0 w v σ
  rw [hD, Multiset.card_add, Nat.add_mul, Multiset.map_add, Multiset.sum_add] at hbalv
  have := multiset_card_mul_le_sum_map D (fun x ↦ termWeight w0 w (σ x)) w0
    fun x ↦ w0_le_termWeight hadm (σ x)
  have := huv.termWeight_le
  by_cases hwsub : termWeight w0 w (u.subst σ) < termWeight w0 w (v.subst σ)
  · rw [kboLT_def]; exact ⟨hvar, Or.inl hwsub⟩
  · have hw_sub : termWeight w0 w (u.subst σ) = termWeight w0 w (v.subst σ) := by omega
    cases v using term_func_cases with
    | hv _ => exact False.elim ((kboLT_var_iff hadm).mp huv)
    | hf f a =>
      rcases (kboLT_func_iff.mp huv).2 with hlt | ⟨_, hcases⟩
      · omega
      · rcases hcases with ⟨x, rfl, hux⟩ | ⟨g, b, rfl, hgf⟩ | ⟨b, rfl, hlex⟩
        · obtain ⟨n, hf, hn, hw, hsub⟩ := exists_unaryIter_of_isUnaryZeroPow hux σ
          change KboLT w0 w prec (σ x) ((FirstOrderTerm.func f a).subst σ)
          rw [hsub]; exact kboLT_unaryIter hadm hf hw n hn (σ x)
        · rw [FirstOrder.Language.Term.subst, FirstOrder.Language.Term.subst, kboLT_func_func_iff]
          exact ⟨hvar, Or.inr ⟨hw_sub, Or.inl hgf⟩⟩
        · rw [FirstOrder.Language.Term.subst, FirstOrder.Language.Term.subst, kboLT_func_func_iff]
          refine ⟨hvar, Or.inr ⟨hw_sub, Or.inr ⟨rfl, ?_⟩⟩⟩
          rcases Relation.tupleLex_iff.mp hlex with ⟨i, hpre, hlt⟩
          exact Relation.tupleLex_iff.mpr
            ⟨i, fun k hk ↦ congrArg (fun q : FirstOrderTerm F ar V ↦ q.subst σ) (hpre k hk),
              ih (b i) (a i) (Nat.add_lt_add (ofArity_size_lt_func f b i)
                (ofArity_size_lt_func f a i)) hlt⟩
private lemma acc_kboLT_step {W : ℕ}
    (ihW : ∀ m < W, ∀ t : FirstOrderTerm F ar V, termWeight w0 w t = m → Acc (KboLT w0 w prec) t)
    (hvar : ∀ x : V, Acc (KboLT (ar := ar) w0 w prec) (.var x))
    {f : F} (ih_prec : ∀ g, prec g f → ∀ b : Fin (ar g) → FirstOrderTerm F ar V,
      termWeight w0 w (FirstOrderTerm.func g b) = W →
        Acc (KboLT w0 w prec) (FirstOrderTerm.func g b))
    {a : Fin (ar f) → FirstOrderTerm F ar V} (hwa : termWeight w0 w (FirstOrderTerm.func f a) = W)
    (ih_lex : ∀ b : Fin (ar f) → FirstOrderTerm F ar V,
      termWeight w0 w (FirstOrderTerm.func f b) = W →
      Relation.TupleLex (KboLT w0 w prec) b a → Acc (KboLT w0 w prec) (FirstOrderTerm.func f b)) :
    Acc (KboLT w0 w prec) (FirstOrderTerm.func f a) :=
  Acc.intro _ fun s hs ↦ by
    by_cases hws : termWeight w0 w s < W
    · exact ihW _ hws s rfl
    · cases s using term_func_cases with
      | hv x => exact hvar x
      | hf g b =>
        have hseq : termWeight w0 w (FirstOrderTerm.func g b) = W := by
          have := hs.termWeight_le; omega
        rcases (kboLT_func_func_iff.mp hs).2 with hlt | ⟨_, hprec | ⟨rfl, hlex⟩⟩
        · omega
        · exact ih_prec g hprec b hseq
        · exact ih_lex b hseq hlex
private lemma termWeight_unary_zero_arg {f : F} (hf : ar f = 1) (hw : w f = 0)
    (a : Fin (ar f) → FirstOrderTerm F ar V) :
    termWeight w0 w (a (Fin.cast hf.symm ⟨0, Nat.zero_lt_one⟩)) =
      termWeight w0 w (FirstOrderTerm.func f a) := by
  rw [termWeight_func, hw, zero_add, sum_fin_one hf]
/-- Full Kruskal-style well-foundedness of `KboLT` without finiteness assumptions on `F`. -/
theorem wellFounded_kboLT (hadm : IsAdmissibleWeight ar w0 w prec) (hwf : WellFounded prec) :
    WellFounded (KboLT (ar := ar) (V := V) w0 w prec) := by
  have hweight : ∀ W : ℕ, ∀ t : FirstOrderTerm F ar V,
      termWeight w0 w t = W → Acc (KboLT w0 w prec) t := fun W ↦ by
    induction W using Nat.strong_induction_on with | ind W ihW =>
    have hvar : ∀ x : V, Acc (KboLT (ar := ar) w0 w prec) (.var x) :=
      fun x ↦ Acc.intro _ fun _ h ↦ False.elim ((kboLT_var_iff hadm).mp h)
    have hfunc : ∀ f : F, ∀ a : Fin (ar f) → FirstOrderTerm F ar V,
        termWeight w0 w (FirstOrderTerm.func f a) = W →
          Acc (KboLT w0 w prec) (FirstOrderTerm.func f a) := by
      intro f; induction hwf.apply f with | intro f _ ih_prec =>
      intro a hwa; by_cases h10 : ar f = 1 ∧ w f = 0
      · rcases h10 with ⟨har1, hwg⟩
        have hstep : ∀ u : FirstOrderTerm F ar V, termWeight w0 w u = W →
            Acc (KboLT w0 w prec) u →
              Acc (KboLT w0 w prec) (FirstOrderTerm.func f fun _ ↦ u) := by
          intro u hwu hu_acc; induction hu_acc with | intro u _ ihu =>
          refine acc_kboLT_step ihW hvar ih_prec ?_ fun b hbw hlex ↦ ?_
          · rw [← termWeight_unary_zero_arg har1 hwg]; exact hwu
          · rcases Relation.tupleLex_iff.mp hlex with ⟨i, _, hlt_i⟩
            rw [fin_eq_one har1 i] at hlt_i; rw [func_eq_const_of_ar_one har1 b]
            exact ihu _ hlt_i ((termWeight_unary_zero_arg har1 hwg b).trans hbw)
        have hu_size : ∀ u : FirstOrderTerm F ar V, termWeight w0 w u = W →
            Acc (KboLT w0 w prec) u := term_size_ind _ fun u ihu hwu ↦ by
          cases u using term_func_cases with
          | hv x => exact hvar x
          | hf g b =>
            by_cases hgf : g = f
            · subst hgf; rw [func_eq_const_of_ar_one har1 b]
              exact hstep _ ((termWeight_unary_zero_arg har1 hwg b).trans hwu)
                (ihu _ (ofArity_size_lt_func g b _)
                  ((termWeight_unary_zero_arg har1 hwg b).trans hwu))
            · exact ih_prec g (hadm.2.2 f g har1 hwg hgf) b hwu
        have ha0w := (termWeight_unary_zero_arg har1 hwg a).trans hwa
        rw [func_eq_const_of_ar_one har1 a]; exact hstep _ ha0w (hu_size _ ha0w)
      · have hlt_args : ∀ (c : Fin (ar f) → FirstOrderTerm F ar V),
            termWeight w0 w (FirstOrderTerm.func f c) = W →
              ∀ i : Fin (ar f), c i ∈ Relation.wellFoundedPart (KboLT w0 w prec) :=
          fun c hwc i ↦ Relation.mem_wellFoundedPart_iff.mpr
            (ihW _ (hwc ▸ termWeight_arg_lt hadm f c i h10) (c i) rfl)
        exact Relation.tupleLex_induction_on_wellFoundedPart (r := KboLT w0 w prec)
          (P := fun d ↦ termWeight w0 w (FirstOrderTerm.func f d) = W →
            Acc (KboLT w0 w prec) (FirstOrderTerm.func f d))
          (fun d _ ih_lex hwd ↦ acc_kboLT_step ihW hvar ih_prec hwd
            fun b hbw hlex ↦ ih_lex b (hlt_args b hbw) hlex hbw) a (hlt_args a hwa) hwa
    intro t ht
    cases t using term_func_cases with | hv x => exact hvar x | hf f a => exact hfunc f a ht
  exact WellFounded.intro fun t ↦ hweight (termWeight w0 w t) t rfl
end KboProps

/-- Orientation predicate for a finite TRS `R` under `KboLT w0 w prec`. -/
@[expose] def ReducesUnderKbo (w0 : ℕ) (w : F → ℕ) (prec : F → F → Prop)
    (R : Finset (RewriteRule F ar V)) : Prop := ∀ rule ∈ R, KboLT w0 w prec rule.rhs rule.lhs
/-- Definitional unfolding of `ReducesUnderKbo`. -/
theorem reducesUnderKbo_def (w0 : ℕ) (w : F → ℕ) (prec : F → F → Prop)
    (R : Finset (RewriteRule F ar V)) :
    ReducesUnderKbo w0 w prec R = ∀ rule ∈ R, KboLT w0 w prec rule.rhs rule.lhs := rfl
/-- Exact characterization of `ReducesUnderKbo`. -/
@[grind =] theorem reducesUnderKbo_iff {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    {R : Finset (RewriteRule F ar V)} :
    ReducesUnderKbo w0 w prec R ↔ ∀ rule ∈ R, KboLT w0 w prec rule.rhs rule.lhs := Iff.rfl
/-- Every KBO-oriented TRS is variable-preserving. -/
theorem ReducesUnderKbo.isVarPreservingTRS {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderKbo w0 w prec R) :
    IsVarPreservingTRS R :=
  isVarPreservingTRS_iff.mpr fun rule hrule ↦ (reducesUnderKbo_iff.mp hR rule hrule).vars_subset
/-- Every ground rewrite step under a `KboLT`-oriented TRS strictly decreases. -/
theorem kboLT_of_rewriteStep {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) {R : Finset (RewriteRule F ar V)}
    (hR : ReducesUnderKbo w0 w prec R) {t s : GroundTerm F ar} (hst : RewriteStep R t s) :
    KboLT w0 w prec s t := by
  induction hst with
  | root hrule σ => exact (reducesUnderKbo_iff.mp hR _ hrule).subst_lt hadm σ
  | context f i _ heq ih => exact KboLT.func_congr_arg f i ih fun j hj ↦ (heq j hj).symm
/-- Multi-step ground rewrite chains strictly decrease under `KboLT`. -/
theorem kboLT_of_transGen_rewriteStep {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (hirr : ∀ f : F, ¬ prec f f)
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderKbo w0 w prec R)
    {t s : GroundTerm F ar} (hst : Relation.TransGen (RewriteStep R) t s) :
    KboLT w0 w prec s t := by
  induction hst with
  | single h => exact kboLT_of_rewriteStep hadm hR h
  | tail _ h ih => exact KboLT.trans hadm hirr htrans (kboLT_of_rewriteStep hadm hR h) ih
/-- Converse well-foundedness of `RewriteStep R` under an admissible well-founded KBO. -/
theorem wellFounded_rewriteStep_of_reducesUnderKbo {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (hwf : WellFounded prec)
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderKbo w0 w prec R) :
    WellFounded (fun s t ↦ RewriteStep R t s) :=
  WellFounded.intro fun t ↦ Relation.mem_wellFoundedPart_iff.mp
    (Relation.wellFoundedPart_anti (fun _ _ hsu ↦ kboLT_of_rewriteStep hadm hR hsu)
      (Relation.mem_wellFoundedPart_iff.mpr ((wellFounded_kboLT hadm hwf).apply t)))
/-- Strong normalization (`Relation.IsTerminating (RewriteStep R)`) for any finite TRS oriented
under an admissible well-founded KBO. -/
theorem isTerminating_rewriteStep_of_reducesUnderKbo {w0 : ℕ} {w : F → ℕ} {prec : F → F → Prop}
    (hadm : IsAdmissibleWeight ar w0 w prec) (hwf : WellFounded prec)
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderKbo w0 w prec R) :
    Relation.IsTerminating (RewriteStep R) :=
  Relation.isTerminating_iff.mpr (wellFounded_rewriteStep_of_reducesUnderKbo hadm hwf hR)
end KnuthBendixOrdering

section GroundComparators
/-- Lexicographic aggregation of a `Fin n → Ordering` comparison tuple. -/
@[expose] def lexOrdFin : ∀ {n : ℕ}, (Fin n → Ordering) → Ordering
  | 0, _ => .eq
  | _ + 1, c => match c 0 with | .lt => .lt | .gt => .gt | .eq => lexOrdFin (fun i ↦ c i.succ)
private lemma lexOrdFin_eq_swap {n : ℕ} {c d : Fin n → Ordering} (h : ∀ i, (c i).swap = d i) :
    (lexOrdFin c).swap = lexOrdFin d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lexOrdFin, lexOrdFin]; have h0 := h 0; cases hc : c 0 <;> cases hd : d 0 <;>
      simp_all [ih fun i ↦ h i.succ]
private lemma lexOrdFin_eq_eq_iff {n : ℕ} {c : Fin n → Ordering} :
    lexOrdFin c = .eq ↔ ∀ i : Fin n, c i = .eq := by
  induction n with
  | zero => exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  | succ n ih => rw [lexOrdFin]; cases hc : c 0 <;> simp [Fin.forall_fin_succ, ih, hc]
private lemma lexOrdFin_eq_dir_iff (d : Ordering) (hd : d ≠ .eq) :
    ∀ {n : ℕ} {c : Fin n → Ordering},
      lexOrdFin c = d ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → c j = .eq) ∧ c i = d
  | 0, _ => ⟨fun h ↦ absurd h.symm hd, fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | _ + 1, c => by
    rw [lexOrdFin]; cases hc : c 0 with
    | eq =>
      simp only [lexOrdFin_eq_dir_iff d hd, Fin.exists_fin_succ, hc]
      refine ⟨fun ⟨i, hp, hl⟩ ↦ Or.inr ⟨i, fun j hj ↦ ?_, hl⟩, ?_⟩
      · cases j using Fin.cases with
        | zero => exact hc | succ k => exact hp k (Fin.succ_lt_succ_iff.mp hj)
      · rintro (⟨_, h0⟩ | ⟨i, hp, hl⟩)
        · exact absurd h0.symm hd
        · exact ⟨i, fun k hk ↦ hp k.succ (Fin.succ_lt_succ_iff.mpr hk), hl⟩
    | lt | gt => cases d with
      | eq => exact absurd rfl hd
      | _ => first
        | exact ⟨fun _ ↦ ⟨0, fun _ hj ↦ absurd hj (Fin.not_lt_zero _), hc⟩, fun _ ↦ rfl⟩
        | exact ⟨fun h ↦ (by cases h), fun ⟨i, hp, hi⟩ ↦ by cases i using Fin.cases with
            | zero => rw [hc] at hi; cases hi
            | succ k => have := hp 0 (Fin.succ_pos k); rw [hc] at this; cases this⟩
private lemma cmp_self_eq_eq {α : Type*} (cmp : α → α → Ordering) [Std.OrientedCmp cmp] (a : α) :
    cmp a a = .eq := by
  have h : cmp a a = (cmp a a).swap := Std.OrientedCmp.eq_swap
  cases hc : cmp a a <;> rw [hc] at h <;> cases h
private lemma cmp_lt_trans {α : Type*} (cmp : α → α → Ordering) [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] {a b c : α} (hab : cmp a b = .lt) (hbc : cmp b c = .lt) :
    cmp a c = .lt := by
  have hle : (cmp a c).isLE := Std.TransCmp.isLE_trans (by rw [hab]; rfl) (by rw [hbc]; rfl)
  cases hac : cmp a c
  · rfl
  · obtain rfl := Std.LawfulEqCmp.eq_of_compare hac
    have hsw : cmp b a = (cmp a b).swap := Std.OrientedCmp.eq_swap
    rw [hab] at hsw; simp only [Ordering.swap] at hsw; rw [hbc] at hsw; cases hsw
  · rw [hac] at hle; cases hle
private lemma strict_trichotomy_of_cmp {α : Type*} {r : α → α → Prop} (hirr : ∀ a, ¬ r a a)
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) {cmp : α → α → Ordering} {s t : α}
    (h1 : cmp s t = .lt → r s t) (h2 : cmp s t = .eq → s = t) (h3 : cmp s t = .gt → r t s) :
    (cmp s t = .lt ↔ r s t) ∧ (cmp s t = .eq ↔ s = t) ∧ (cmp s t = .gt ↔ r t s) :=
  ⟨⟨h1, fun h ↦ by cases hcmp : cmp s t <;>
     first | rfl | exact absurd h (by rw [h2 hcmp]; exact hirr t)
           | exact absurd (htrans h (h3 hcmp)) (hirr s)⟩,
   ⟨h2, fun h ↦ by subst h; cases hcmp : cmp s s <;>
     first | rfl | exact absurd (h1 hcmp) (hirr s) | exact absurd (h3 hcmp) (hirr s)⟩,
   ⟨h3, fun h ↦ by cases hcmp : cmp s t <;>
     first | rfl | exact absurd (htrans (h1 hcmp) h) (hirr s)
           | exact absurd h (by rw [h2 hcmp]; exact hirr t)⟩⟩
private lemma transOrd_of_spec {α : Type*} (cmp : α → α → Ordering) (r : α → α → Prop)
    (htr : ∀ ⦃x y z : α⦄, r x y → r y z → r x z) (hswap : ∀ x y, cmp x y = (cmp y x).swap)
    (hlt : ∀ x y, cmp x y = .lt ↔ r x y) (heq : ∀ x y, cmp x y = .eq ↔ x = y)
    (hgt : ∀ x y, cmp x y = .gt ↔ r y x) : @Std.TransOrd α ⟨cmp⟩ := by
  let _ : Ord α := ⟨cmp⟩
  refine { eq_swap := fun {a b} ↦ hswap a b, isLE_trans := fun {a b c} hab hbc ↦ ?_ }
  rw [← Ordering.ne_gt_iff_isLE] at hab hbc ⊢; intro hca
  change cmp a c = .gt at hca; rw [hgt] at hca
  exact hbc ((hgt b c).mpr <| by cases ha : cmp a b with
    | gt => exact absurd ha hab | eq => obtain rfl := (heq a b).mp ha; exact hca
    | lt => exact htr hca ((hlt a b).mp ha))
private lemma strictTotalOrder_of_cmp {α : Type*} (cmp : α → α → Ordering) (r : α → α → Prop)
    (hirr : ∀ a, ¬ r a a) (htr : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (hlt : ∀ a b, cmp a b = .lt ↔ r a b) (heq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hgt : ∀ a b, cmp a b = .gt ↔ r b a) : IsStrictTotalOrder α r :=
  { trichotomous := fun a b h1 h2 ↦ by cases h : cmp a b with
      | lt => exact absurd ((hlt a b).mp h) h1 | eq => exact (heq a b).mp h
      | gt => exact absurd ((hgt a b).mp h) h2
    irrefl := hirr, trans := fun _ _ _ h1 h2 ↦ htr h1 h2 }
private lemma compares_of_spec {α : Type*} (cmp : α → α → Ordering) (r : α → α → Prop)
    (hlt : ∀ a b, cmp a b = .lt ↔ r a b) (heq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hgt : ∀ a b, cmp a b = .gt ↔ r b a) (s t : α) :
    let _ : LT α := ⟨r⟩; (cmp s t).Compares s t := by
  cases h : cmp s t with
  | lt => exact (hlt s t).mp h | eq => exact (heq s t).mp h | gt => exact (hgt s t).mp h
/-- Kernel-computable three-way `Ordering`-valued Knuth–Bendix comparator on `GroundTerm F ar`. -/
@[expose] def knuthBendixTermCompare {F : Type*} {ar : F → ℕ} [DecidableEq F]
    (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering) : GroundTerm F ar → GroundTerm F ar → Ordering
  | .var x, _ => Empty.elim x | _, .var x => Empty.elim x
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    match compare (termWeight w0 w (FirstOrder.Language.Term.func g b))
        (termWeight w0 w (FirstOrder.Language.Term.func f a)) with
    | .lt => .lt | .gt => .gt
    | .eq => match cmpF g.1 f.1 with
      | .lt => .lt | .gt => .gt
      | .eq => if hfg : f.1 = g.1 then
          let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
          lexOrdFin fun j ↦ knuthBendixTermCompare w0 w cmpF (b (Fin.cast hl j)) (a j)
        else .eq
termination_by s t => s.size + t.size
decreasing_by
  exact Nat.add_lt_add (FirstOrder.Language.Term.size_lt_func g b (Fin.cast hl j))
    (FirstOrder.Language.Term.size_lt_func f a j)
/-- Kernel-computable three-way `Ordering`-valued ground LPO comparator on `GroundTerm F ar`. -/
@[expose] def lpoTermCompare {F : Type*} {ar : F → ℕ} [DecidableEq F]
    (cmpF : F → F → Ordering) : GroundTerm F ar → GroundTerm F ar → Ordering
  | .var x, _ => Empty.elim x | _, .var x => Empty.elim x
  | FirstOrder.Language.Term.func g b, FirstOrder.Language.Term.func f a =>
    if ∃ i, lpoTermCompare cmpF (FirstOrder.Language.Term.func g b) (a i) ≠ .gt then .lt
    else if ∃ j, lpoTermCompare cmpF (b j) (FirstOrder.Language.Term.func f a) ≠ .lt then .gt
    else match cmpF g.1 f.1 with
      | .lt => .lt | .gt => .gt
      | .eq => if hfg : f.1 = g.1 then
          let hl := f.2.symm.trans ((congrArg ar hfg).trans g.2)
          lexOrdFin fun j ↦ lpoTermCompare cmpF (b (Fin.cast hl j)) (a j)
        else .eq
termination_by s t => s.size + t.size
decreasing_by
  all_goals first
    | exact Nat.add_lt_add_left (FirstOrder.Language.Term.size_lt_func _ _ _) _
    | exact Nat.add_lt_add_right (FirstOrder.Language.Term.size_lt_func _ _ _) _
    | exact Nat.add_lt_add (FirstOrder.Language.Term.size_lt_func _ _ _)
        (FirstOrder.Language.Term.size_lt_func _ _ _)
variable {F : Type*} {ar : F → ℕ} [DecidableEq F]
/-- Unfolding equation for `knuthBendixTermCompare` on function applications. -/
theorem knuthBendixTermCompare_func (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    (f g : F) (b : Fin (ar g) → GroundTerm F ar) (a : Fin (ar f) → GroundTerm F ar) :
    knuthBendixTermCompare w0 w cmpF (GroundTerm.func g b) (GroundTerm.func f a) =
      match compare (termWeight w0 w (GroundTerm.func g b))
          (termWeight w0 w (GroundTerm.func f a)) with
      | .lt => .lt | .gt => .gt
      | .eq => match cmpF g f with
        | .lt => .lt | .gt => .gt
        | .eq => if hfg : f = g then
            lexOrdFin fun j ↦
              knuthBendixTermCompare w0 w cmpF (b (Fin.cast (congrArg ar hfg) j)) (a j)
          else .eq := by conv_lhs => rw [knuthBendixTermCompare]
/-- Symmetry / orientation law (`Std.OrientedCmp`) for `knuthBendixTermCompare`. -/
theorem knuthBendixTermCompare_eq_swap (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] (s t : GroundTerm F ar) :
    knuthBendixTermCompare w0 w cmpF s t = (knuthBendixTermCompare w0 w cmpF t s).swap := by
  refine ground_pair_ind (fun u v ↦
      knuthBendixTermCompare w0 w cmpF u v = (knuthBendixTermCompare w0 w cmpF v u).swap)
    (fun g b f a ih ↦ ?_) s t
  rw [knuthBendixTermCompare_func, knuthBendixTermCompare_func,
    Std.OrientedCmp.eq_swap (cmp := compare) (a := termWeight w0 w (GroundTerm.func g b))]
  cases compare (termWeight w0 w (GroundTerm.func f a))
      (termWeight w0 w (GroundTerm.func g b)) <;> first | rfl | dsimp only
  rw [Std.OrientedCmp.eq_swap (cmp := cmpF) (a := g)]
  cases cmpF f g <;> first | rfl | dsimp only
  by_cases h : f = g
  · subst h; simp only [↓reduceDIte, Fin.cast_eq_self]; symm
    exact lexOrdFin_eq_swap fun j ↦ (ih (b j) (a j)
      (Nat.add_lt_add (ofArity_size_lt_func f b j) (ofArity_size_lt_func f a j))).symm
  · simp only [h, Ne.symm h, ↓reduceDIte]; rfl
/-- Equality characterization (`Std.LawfulEqCmp`) for `knuthBendixTermCompare`. -/
theorem knuthBendixTermCompare_eq_eq_iff (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    knuthBendixTermCompare w0 w cmpF s t = .eq ↔ s = t := by
  refine ground_pair_ind (fun u v ↦ knuthBendixTermCompare w0 w cmpF u v = .eq ↔ u = v)
    (fun g b f a ih ↦ ?_) s t
  rw [knuthBendixTermCompare_func]
  cases hc : compare (termWeight w0 w (GroundTerm.func g b))
      (termWeight w0 w (GroundTerm.func f a))
  · exact ⟨fun h ↦ (by cases h), fun h ↦ by rw [h, Nat.compare_eq_eq.mpr rfl] at hc; cases hc⟩
  · dsimp only; cases hcf : cmpF g f with
    | eq =>
      obtain rfl := Std.LawfulEqCmp.eq_of_compare hcf
      conv_lhs => simp only [↓reduceDIte]
      rw [lexOrdFin_eq_eq_iff]
      have ihj (j) := ih (b j) (a j)
        (Nat.add_lt_add (ofArity_size_lt_func g b j) (ofArity_size_lt_func g a j))
      exact ⟨fun h ↦ congrArg (GroundTerm.func g) (funext fun j ↦ (ihj j).mp (h j)),
        fun h j ↦ (ihj j).mpr (congrFun (eq_of_heq (ofArity_func_inj h).2) j)⟩
    | _ => exact ⟨fun h ↦ (by cases h), fun h ↦ by
        obtain ⟨rfl, _⟩ := ofArity_func_inj h; rw [cmp_self_eq_eq cmpF g] at hcf; cases hcf⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ by rw [h, Nat.compare_eq_eq.mpr rfl] at hc; cases hc⟩
/-- Exact equivalence between `knuthBendixTermCompare w0 w cmpF s t = .lt` and `KboLT`. -/
theorem knuthBendixTermCompare_eq_lt_iff (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    knuthBendixTermCompare w0 w cmpF s t = .lt ↔ KboLT w0 w (fun g f ↦ cmpF g f = .lt) s t := by
  refine ground_pair_ind (fun u v ↦ knuthBendixTermCompare w0 w cmpF u v = .lt ↔
    KboLT w0 w (fun g f ↦ cmpF g f = .lt) u v) (fun g b f a ih ↦ ?_) s t
  rw [knuthBendixTermCompare_func, kboLT_func_func_iff]
  simp only [varMultiset_ground, le_refl, true_and]
  cases hc : compare (termWeight w0 w (GroundTerm.func g b))
      (termWeight w0 w (GroundTerm.func f a))
  · exact ⟨fun _ ↦ Or.inl (Nat.compare_eq_lt.mp hc), fun _ ↦ rfl⟩
  · simp only [Nat.compare_eq_eq.mp hc, lt_irrefl, false_or, true_and]
    cases hcf : cmpF g f
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
    · obtain rfl := Std.LawfulEqCmp.eq_of_compare hcf
      conv_lhs => simp only [↓reduceDIte]
      rw [lexOrdFin_eq_dir_iff .lt (by decide)]
      have ihj (j) := ih (b j) (a j)
        (Nat.add_lt_add (ofArity_size_lt_func g b j) (ofArity_size_lt_func g a j))
      refine ⟨fun ⟨j, hm, hl⟩ ↦ Or.inr ⟨rfl, Relation.tupleLex_iff.mpr ⟨j, fun k hk ↦
          (knuthBendixTermCompare_eq_eq_iff w0 w cmpF _ _).mp (hm k hk), (ihj j).mp hl⟩⟩, ?_⟩
      rintro (hp | ⟨_, hl⟩)
      · cases hp
      · rcases Relation.tupleLex_iff.mp hl with ⟨j, hm, hlj⟩
        exact ⟨j, fun k hk ↦ (knuthBendixTermCompare_eq_eq_iff w0 w cmpF _ _).mpr (hm k hk),
          (ihj j).mpr hlj⟩
    · simp only [reduceCtorEq, false_iff]; rintro (hp | ⟨he, _⟩)
      · cases hp
      · cases he; rw [cmp_self_eq_eq cmpF g] at hcf; cases hcf
  · have hgt : termWeight w0 w (FirstOrderTerm.func f a) <
        termWeight w0 w (FirstOrderTerm.func g b) := Nat.compare_eq_gt.mp hc
    exact ⟨fun h ↦ (by cases h), fun h ↦ by rcases h with hlt | ⟨he, _⟩ <;> omega⟩
/-- Exact equivalence between `knuthBendixTermCompare w0 w cmpF s t = .gt` and reverse `KboLT`. -/
theorem knuthBendixTermCompare_eq_gt_iff (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    knuthBendixTermCompare w0 w cmpF s t = .gt ↔ KboLT w0 w (fun g f ↦ cmpF g f = .lt) t s := by
  rw [knuthBendixTermCompare_eq_swap w0 w cmpF s t,
    ← knuthBendixTermCompare_eq_lt_iff w0 w cmpF t s]
  cases knuthBendixTermCompare w0 w cmpF t s <;> simp [Ordering.swap]
/-- `Std.OrientedOrd` instance packaged for `knuthBendixTermCompare`. -/
theorem knuthBendixTermCompare_orientedOrd (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] :
    @Std.OrientedOrd (GroundTerm F ar) ⟨knuthBendixTermCompare w0 w cmpF⟩ :=
  ⟨fun {a b} ↦ knuthBendixTermCompare_eq_swap w0 w cmpF a b⟩
/-- `Std.LawfulEqOrd` instance packaged for `knuthBendixTermCompare`. -/
theorem knuthBendixTermCompare_lawfulEqOrd (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] [Std.LawfulEqCmp cmpF] :
    @Std.LawfulEqOrd (GroundTerm F ar) ⟨knuthBendixTermCompare w0 w cmpF⟩ :=
  let _ : Ord (GroundTerm F ar) := ⟨knuthBendixTermCompare w0 w cmpF⟩
  let _ : Std.OrientedOrd (GroundTerm F ar) := knuthBendixTermCompare_orientedOrd w0 w cmpF
  ⟨fun h ↦ (knuthBendixTermCompare_eq_eq_iff w0 w cmpF _ _).mp h⟩
/-- `Std.TransOrd` instance packaged for `knuthBendixTermCompare`. -/
theorem knuthBendixTermCompare_transOrd (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.TransCmp cmpF] [Std.LawfulEqCmp cmpF]
    (hadm : IsAdmissibleWeight ar w0 w (fun g f ↦ cmpF g f = .lt)) :
    @Std.TransOrd (GroundTerm F ar) ⟨knuthBendixTermCompare w0 w cmpF⟩ :=
  have hirr : ∀ f : F, ¬ cmpF f f = .lt := fun f h ↦ by rw [cmp_self_eq_eq cmpF f] at h; cases h
  transOrd_of_spec (knuthBendixTermCompare w0 w cmpF) (KboLT w0 w (fun g f ↦ cmpF g f = .lt))
    (fun _ _ _ ↦ KboLT.trans hadm hirr fun _ _ _ ↦ cmp_lt_trans cmpF)
    (knuthBendixTermCompare_eq_swap w0 w cmpF) (knuthBendixTermCompare_eq_lt_iff w0 w cmpF)
    (knuthBendixTermCompare_eq_eq_iff w0 w cmpF) (knuthBendixTermCompare_eq_gt_iff w0 w cmpF)
/-- `Ordering.Compares` law for `knuthBendixTermCompare` relative to `KboLT`. -/
theorem knuthBendixOrder_compares (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.OrientedCmp cmpF] [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    let _ : LT (GroundTerm F ar) := ⟨KboLT w0 w (fun g f ↦ cmpF g f = .lt)⟩
    (knuthBendixTermCompare w0 w cmpF s t).Compares s t :=
  compares_of_spec _ _ (knuthBendixTermCompare_eq_lt_iff w0 w cmpF)
    (knuthBendixTermCompare_eq_eq_iff w0 w cmpF) (knuthBendixTermCompare_eq_gt_iff w0 w cmpF) s t
/-- Master ground KBO total reduction-order theorem on `GroundTerm F ar`. -/
theorem knuthBendixOrder_totalOnGround_rewriteOrder (w0 : ℕ) (w : F → ℕ) (cmpF : F → F → Ordering)
    [Std.TransCmp cmpF] [Std.LawfulEqCmp cmpF]
    (hadm : IsAdmissibleWeight ar w0 w (fun g f ↦ cmpF g f = .lt))
    (hwf : WellFounded (fun g f ↦ cmpF g f = .lt)) :
    let prec := fun g f ↦ cmpF g f = .lt
    let _ : LT (GroundTerm F ar) := ⟨KboLT w0 w prec⟩
    IsStrictTotalOrder (GroundTerm F ar) (KboLT w0 w prec) ∧
    (∀ s t : GroundTerm F ar, (knuthBendixTermCompare w0 w cmpF s t).Compares s t) ∧
    (@Std.OrientedOrd (GroundTerm F ar) ⟨knuthBendixTermCompare w0 w cmpF⟩ ∧
      @Std.TransOrd (GroundTerm F ar) ⟨knuthBendixTermCompare w0 w cmpF⟩ ∧
      @Std.LawfulEqOrd (GroundTerm F ar) ⟨knuthBendixTermCompare w0 w cmpF⟩) ∧
    (∀ f (a : Fin (ar f) → GroundTerm F ar) i, KboLT w0 w prec (a i) (GroundTerm.func f a)) ∧
    (∀ f {b a : Fin (ar f) → GroundTerm F ar} i, KboLT w0 w prec (b i) (a i) →
      (∀ j, j ≠ i → b j = a j) → KboLT w0 w prec (GroundTerm.func f b) (GroundTerm.func f a)) ∧
    WellFounded (KboLT (ar := ar) (V := Empty) w0 w prec) ∧
    (∀ (V : Type*) (R : Finset (RewriteRule F ar V)),
      ReducesUnderKbo w0 w prec R → Relation.IsTerminating (RewriteStep R)) :=
  have hirr : ∀ f : F, ¬ cmpF f f = .lt := fun f h ↦ by rw [cmp_self_eq_eq cmpF f] at h; cases h
  ⟨strictTotalOrder_of_cmp (knuthBendixTermCompare w0 w cmpF) _ (KboLT.irrefl hadm hirr)
      (fun _ _ _ ↦ KboLT.trans hadm hirr fun _ _ _ ↦ cmp_lt_trans cmpF)
      (knuthBendixTermCompare_eq_lt_iff w0 w cmpF) (knuthBendixTermCompare_eq_eq_iff w0 w cmpF)
      (knuthBendixTermCompare_eq_gt_iff w0 w cmpF),
   knuthBendixOrder_compares w0 w cmpF,
   ⟨knuthBendixTermCompare_orientedOrd w0 w cmpF, knuthBendixTermCompare_transOrd w0 w cmpF hadm,
    knuthBendixTermCompare_lawfulEqOrd w0 w cmpF⟩,
   KboLT.arg_lt hadm, fun f {_ _} i hlt heq ↦ KboLT.func_congr_arg f i hlt heq,
   wellFounded_kboLT hadm hwf,
   fun _ _ hR ↦ isTerminating_rewriteStep_of_reducesUnderKbo hadm hwf hR⟩
/-- Unfolding equation for `lpoTermCompare` on function applications. -/
theorem lpoTermCompare_func (cmpF : F → F → Ordering) (g f : F)
    (b : Fin (ar g) → GroundTerm F ar) (a : Fin (ar f) → GroundTerm F ar) :
    lpoTermCompare cmpF (GroundTerm.func g b) (GroundTerm.func f a) =
      if ∃ i, lpoTermCompare cmpF (GroundTerm.func g b) (a i) ≠ .gt then .lt
      else if ∃ j, lpoTermCompare cmpF (b j) (GroundTerm.func f a) ≠ .lt then .gt
      else match cmpF g f with
        | .lt => .lt | .gt => .gt
        | .eq => if hfg : f = g then
            lexOrdFin fun j ↦ lpoTermCompare cmpF (b (Fin.cast (congrArg ar hfg) j)) (a j)
          else .eq := by conv_lhs => rw [lpoTermCompare]
private lemma lpoTermCompare_spec (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    (lpoTermCompare cmpF s t = .lt ↔ LpoLT (fun g f ↦ cmpF g f = .lt) s t) ∧
    (lpoTermCompare cmpF s t = .eq ↔ s = t) ∧
    (lpoTermCompare cmpF s t = .gt ↔ LpoLT (fun g f ↦ cmpF g f = .lt) t s) := by
  let prec : F → F → Prop := fun g f ↦ cmpF g f = .lt
  have hirr : ∀ f : F, ¬ prec f f := fun f h ↦ by
    dsimp [prec] at h; rw [cmp_self_eq_eq cmpF f] at h; cases h
  have htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z := fun _ _ _ ↦ cmp_lt_trans cmpF
  refine ground_pair_ind (fun u v ↦ (lpoTermCompare cmpF u v = .lt ↔ LpoLT prec u v) ∧
      (lpoTermCompare cmpF u v = .eq ↔ u = v) ∧
      (lpoTermCompare cmpF u v = .gt ↔ LpoLT prec v u)) (fun g b f a ih ↦ ?_) s t
  let S := GroundTerm.func g b; let T := GroundTerm.func f a
  have ih_sa (i : Fin (ar f)) := ih S (a i) (Nat.add_lt_add_left (ofArity_size_lt_func f a i) _)
  have ih_bt (j : Fin (ar g)) := ih (b j) T (Nat.add_lt_add_right (ofArity_size_lt_func g b j) _)
  have ih_ba (hfg : f = g) (j : Fin (ar f)) := ih (b (Fin.cast (congrArg ar hfg) j)) (a j)
    (Nat.add_lt_add (ofArity_size_lt_func g b _) (ofArity_size_lt_func f a j))
  have htri := @strict_trichotomy_of_cmp _ (LpoLT prec) (LpoLT.irrefl hirr htrans)
    (fun _ _ _ ↦ LpoLT.trans htrans) (lpoTermCompare cmpF) S T
  by_cases h1 : ∃ i, lpoTermCompare cmpF (GroundTerm.func g b) (a i) ≠ .gt
  · have hv : lpoTermCompare cmpF S T = .lt := by rw [lpoTermCompare_func]; simp [h1]
    refine htri (fun _ ↦ ?_) (fun h ↦ by rw [hv] at h; cases h) (fun h ↦ by rw [hv] at h; cases h)
    obtain ⟨i, hi⟩ := h1; refine lpoLT_func_iff.mpr (Or.inl ⟨i, ?_⟩)
    cases hcmp : lpoTermCompare cmpF S (a i) with
    | lt => exact Or.inr ((ih_sa i).1.mp hcmp) | eq => exact Or.inl ((ih_sa i).2.1.mp hcmp)
    | gt => exact absurd hcmp hi
  · by_cases h2 : ∃ j, lpoTermCompare cmpF (b j) (GroundTerm.func f a) ≠ .lt
    · have hv : lpoTermCompare cmpF S T = .gt := by rw [lpoTermCompare_func]; simp [h1, h2]
      refine htri (fun h ↦ by rw [hv] at h; cases h) (fun h ↦ by rw [hv] at h; cases h) (fun _ ↦ ?_)
      obtain ⟨j, hj⟩ := h2; refine lpoLT_func_iff.mpr (Or.inl ⟨j, ?_⟩)
      cases hcmp : lpoTermCompare cmpF (b j) T with
      | lt => exact absurd hcmp hj | eq => exact Or.inl ((ih_bt j).2.1.mp hcmp).symm
      | gt => exact Or.inr ((ih_bt j).2.2.mp hcmp)
    · have ha_lt (j) : LpoLT prec (b j) T := (ih_bt j).1.mp (by_contra fun hn ↦ h2 ⟨j, hn⟩)
      have hb_lt (i) : LpoLT prec (a i) S := (ih_sa i).2.2.mp (by_contra fun hn ↦ h1 ⟨i, hn⟩)
      cases hcf : cmpF g f with
      | lt =>
        have hv : lpoTermCompare cmpF S T = .lt := by rw [lpoTermCompare_func]; simp [h1, h2, hcf]
        exact htri (fun _ ↦ lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨g, b, rfl, hcf, ha_lt⟩)))
          (fun h ↦ by rw [hv] at h; cases h) (fun h ↦ by rw [hv] at h; cases h)
      | gt =>
        have hv : lpoTermCompare cmpF S T = .gt := by rw [lpoTermCompare_func]; simp [h1, h2, hcf]
        have hfg : cmpF f g = .lt := by
          have hsw : cmpF f g = (cmpF g f).swap := Std.OrientedCmp.eq_swap
          rw [hcf] at hsw; exact hsw
        exact htri (fun h ↦ by rw [hv] at h; cases h) (fun h ↦ by rw [hv] at h; cases h)
          (fun _ ↦ lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨f, a, rfl, hfg, hb_lt⟩)))
      | eq =>
        obtain rfl := Std.LawfulEqCmp.eq_of_compare hcf
        have hv : lpoTermCompare cmpF S T = lexOrdFin fun j ↦ lpoTermCompare cmpF (b j) (a j) := by
          rw [lpoTermCompare_func]; simp [h1, h2, hcf]
        refine htri (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
        · rw [hv, lexOrdFin_eq_dir_iff .lt (by decide)] at h; rcases h with ⟨i, hpre, hi⟩
          exact lpoLT_func_iff.mpr (Or.inr (Or.inl ⟨b, rfl, Relation.tupleLex_iff.mpr
            ⟨i, fun k hk ↦ (ih_ba rfl k).2.1.mp (hpre k hk), (ih_ba rfl i).1.mp hi⟩, ha_lt⟩))
        · rw [hv, lexOrdFin_eq_eq_iff] at h
          exact congrArg (GroundTerm.func g) (funext fun i ↦ (ih_ba rfl i).2.1.mp (h i))
        · rw [hv, lexOrdFin_eq_dir_iff .gt (by decide)] at h; rcases h with ⟨i, hpre, hi⟩
          exact lpoLT_func_iff.mpr (Or.inr (Or.inl ⟨a, rfl, Relation.tupleLex_iff.mpr
            ⟨i, fun k hk ↦ ((ih_ba rfl k).2.1.mp (hpre k hk)).symm, (ih_ba rfl i).2.2.mp hi⟩,
            hb_lt⟩))
/-- Exact `.lt` characterization for `lpoTermCompare` relative to `LpoLT`. -/
theorem lpoTermCompare_eq_lt_iff (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    lpoTermCompare cmpF s t = .lt ↔ LpoLT (fun g f ↦ cmpF g f = .lt) s t :=
  (lpoTermCompare_spec cmpF s t).1
/-- Exact equality characterization (`Std.LawfulEqCmp`) for `lpoTermCompare`. -/
theorem lpoTermCompare_eq_eq_iff (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    lpoTermCompare cmpF s t = .eq ↔ s = t := (lpoTermCompare_spec cmpF s t).2.1
/-- Exact `.gt` characterization for `lpoTermCompare` relative to reverse `LpoLT`. -/
theorem lpoTermCompare_eq_gt_iff (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    lpoTermCompare cmpF s t = .gt ↔ LpoLT (fun g f ↦ cmpF g f = .lt) t s :=
  (lpoTermCompare_spec cmpF s t).2.2
/-- Symmetry (`Std.OrientedCmp`) for `lpoTermCompare`. -/
theorem lpoTermCompare_eq_swap (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    lpoTermCompare cmpF s t = (lpoTermCompare cmpF t s).swap := by
  have h1 := lpoTermCompare_spec cmpF s t; have h2 := lpoTermCompare_spec cmpF t s
  cases h : lpoTermCompare cmpF s t with
  | lt => rw [h2.2.2.mpr (h1.1.mp h)]; rfl
  | eq => rw [h2.2.1.mpr (h1.2.1.mp h).symm]; rfl
  | gt => rw [h2.1.mpr (h1.2.2.mp h)]; rfl
/-- `Std.OrientedOrd` instance packaged for `lpoTermCompare`. -/
theorem lpoTermCompare_orientedOrd (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] : @Std.OrientedOrd (GroundTerm F ar) ⟨lpoTermCompare cmpF⟩ :=
  ⟨fun {a b} ↦ lpoTermCompare_eq_swap cmpF a b⟩
/-- `Std.LawfulEqOrd` instance packaged for `lpoTermCompare`. -/
theorem lpoTermCompare_lawfulEqOrd (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] : @Std.LawfulEqOrd (GroundTerm F ar) ⟨lpoTermCompare cmpF⟩ :=
  let _ : Ord (GroundTerm F ar) := ⟨lpoTermCompare cmpF⟩
  let _ : Std.OrientedOrd (GroundTerm F ar) := lpoTermCompare_orientedOrd cmpF
  ⟨fun h ↦ (lpoTermCompare_eq_eq_iff cmpF _ _).mp h⟩
/-- `Std.TransOrd` instance packaged for `lpoTermCompare`. -/
theorem lpoTermCompare_transOrd (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] : @Std.TransOrd (GroundTerm F ar) ⟨lpoTermCompare cmpF⟩ :=
  transOrd_of_spec (lpoTermCompare cmpF) (LpoLT (fun g f ↦ cmpF g f = .lt))
    (fun _ _ _ ↦ LpoLT.trans (prec := fun g f ↦ cmpF g f = .lt) fun _ _ _ ↦ cmp_lt_trans cmpF)
    (lpoTermCompare_eq_swap cmpF) (lpoTermCompare_eq_lt_iff cmpF)
    (lpoTermCompare_eq_eq_iff cmpF) (lpoTermCompare_eq_gt_iff cmpF)
/-- `Ordering.Compares` law for `lpoTermCompare` relative to `LpoLT`. -/
theorem lpoTermCompare_compares (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (s t : GroundTerm F ar) :
    let _ : LT (GroundTerm F ar) := ⟨LpoLT (fun g f ↦ cmpF g f = .lt)⟩
    (lpoTermCompare cmpF s t).Compares s t :=
  compares_of_spec _ _ (lpoTermCompare_eq_lt_iff cmpF)
    (lpoTermCompare_eq_eq_iff cmpF) (lpoTermCompare_eq_gt_iff cmpF) s t
/-- Master ground LPO total reduction-order theorem on `GroundTerm F ar`. -/
theorem lpoOrder_totalOnGround_rewriteOrder (cmpF : F → F → Ordering) [Std.TransCmp cmpF]
    [Std.LawfulEqCmp cmpF] (hwf : WellFounded (fun g f ↦ cmpF g f = .lt)) :
    let prec := fun g f ↦ cmpF g f = .lt
    let _ : LT (GroundTerm F ar) := ⟨LpoLT prec⟩
    IsStrictTotalOrder (GroundTerm F ar) (LpoLT prec) ∧
    (∀ s t : GroundTerm F ar, (lpoTermCompare cmpF s t).Compares s t) ∧
    (@Std.OrientedOrd (GroundTerm F ar) ⟨lpoTermCompare cmpF⟩ ∧
      @Std.TransOrd (GroundTerm F ar) ⟨lpoTermCompare cmpF⟩ ∧
      @Std.LawfulEqOrd (GroundTerm F ar) ⟨lpoTermCompare cmpF⟩) ∧
    (∀ f (a : Fin (ar f) → GroundTerm F ar) i, LpoLT prec (a i) (GroundTerm.func f a)) ∧
    (∀ f {b a : Fin (ar f) → GroundTerm F ar} i, LpoLT prec (b i) (a i) →
      (∀ j, j ≠ i → b j = a j) → LpoLT prec (GroundTerm.func f b) (GroundTerm.func f a)) ∧
    WellFounded (LpoLT (ar := ar) (V := Empty) prec) ∧
    (∀ (V : Type*) (R : Finset (RewriteRule F ar V)),
      ReducesUnderLpo prec R → Relation.IsTerminating (RewriteStep R)) :=
  have hirr : ∀ f : F, ¬ cmpF f f = .lt := fun f h ↦ by rw [cmp_self_eq_eq cmpF f] at h; cases h
  have htr : ∀ ⦃x y z : F⦄, cmpF x y = .lt → cmpF y z = .lt → cmpF x z = .lt :=
    fun _ _ _ ↦ cmp_lt_trans cmpF
  ⟨strictTotalOrder_of_cmp (lpoTermCompare cmpF) _ (LpoLT.irrefl hirr htr)
      (fun _ _ _ ↦ LpoLT.trans htr) (lpoTermCompare_eq_lt_iff cmpF)
      (lpoTermCompare_eq_eq_iff cmpF) (lpoTermCompare_eq_gt_iff cmpF),
   lpoTermCompare_compares cmpF,
   ⟨lpoTermCompare_orientedOrd cmpF, lpoTermCompare_transOrd cmpF, lpoTermCompare_lawfulEqOrd cmpF⟩,
   LpoLT.arg_lt, fun f {_ _} i hlt heq ↦ LpoLT.func_congr_arg htr f i hlt heq,
   wellFounded_lpoLT hwf, fun _ _ hR ↦ isTerminating_rewriteStep_of_reducesUnderLpo htr hwf hR⟩
/-- Buchholz bridge: ground rewrite steps under an `LpoLT`-oriented TRS evaluate to `.lt` under
`lpoTermCompare` via `LpoApprox`. -/
theorem lpoTermCompare_eq_lt_of_reducesUnderLpo_step {V : Type*} (cmpF : F → F → Ordering)
    [Std.TransCmp cmpF] [Std.LawfulEqCmp cmpF] {R : Finset (RewriteRule F ar V)}
    (hR : ReducesUnderLpo (fun g f ↦ cmpF g f = .lt) R) {t s : GroundTerm F ar}
    (hst : RewriteStep R t s) : lpoTermCompare cmpF s t = .lt :=
  (lpoTermCompare_eq_lt_iff cmpF s t).mpr (_root_.lpoApprox_of_rewriteStep hR hst).lpoLT
end GroundComparators

section LpoBridges
/-- Proper subterm property for `LpoLT`. -/
theorem lpoLT_of_isSubterm {F : Type*} {ar : F → ℕ} {V : Type*} (prec : F → F → Prop)
    {s t : FirstOrderTerm F ar V} (hsub : s.IsSubterm t) (hne : s ≠ t) : LpoLT prec s t := by
  induction t using term_ind with
  | hv _ => rw [FirstOrder.Language.Term.isSubterm_var_iff] at hsub; exact absurd hsub hne
  | hf f a ih =>
    rw [FirstOrder.Language.Term.isSubterm_func_iff] at hsub; rcases hsub with rfl | ⟨i, hi⟩
    · exact absurd rfl hne
    · by_cases hsai : s = a i
      · exact hsai ▸ LpoLT.arg_lt f a i
      · exact LpoLT.sub_of_lt_arg i (ih i hi hsai)
/-- Multi-step ground rewrite chains strictly decrease under `LpoLT`. -/
theorem lpoLT_of_transGen_rewriteStep {F : Type*} {ar : F → ℕ} {V : Type*} {prec : F → F → Prop}
    (htrans : ∀ ⦃x y z : F⦄, prec x y → prec y z → prec x z)
    {R : Finset (RewriteRule F ar V)} (hR : ReducesUnderLpo prec R)
    {t s : GroundTerm F ar} (hst : Relation.TransGen (RewriteStep R) t s) : LpoLT prec s t := by
  induction hst with
  | single h => exact lpoLT_of_rewriteStep htrans hR h
  | tail _ h ih => exact LpoLT.trans htrans (lpoLT_of_rewriteStep htrans hR h) ih
private lemma listLex_cons_iff {α : Type*} {r : α → α → Prop} {x y : α} {xs ys : List α} :
    List.Lex r (x :: xs) (y :: ys) ↔ r x y ∨ x = y ∧ List.Lex r xs ys :=
  ⟨fun | .rel h => Or.inl h | .cons h => Or.inr ⟨rfl, h⟩,
   fun | .inl h => .rel h | .inr ⟨rfl, h⟩ => .cons h⟩
/-- Equivalence between `Relation.TupleLex r` on `Fin n` tuples and `List.Lex r` on `List.ofFn`. -/
theorem tupleLex_iff_listLex {α : Type*} (r : α → α → Prop) :
    ∀ {n : ℕ} (b a : Fin n → α),
      Relation.TupleLex r b a ↔ List.Lex r (List.ofFn b) (List.ofFn a)
  | 0, _, _ => by
    simp only [Relation.tupleLex_iff, List.ofFn_zero]
    exact ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, fun h ↦ by cases h⟩
  | _ + 1, b, a => by
    rw [List.ofFn_succ, List.ofFn_succ, Relation.tupleLex_iff, listLex_cons_iff,
      Fin.exists_fin_succ]
    simp only [Fin.forall_fin_succ, Fin.not_lt_zero, false_implies, true_and,
      Fin.succ_pos, true_implies, Fin.succ_lt_succ_iff, ← tupleLex_iff_listLex]
    exact ⟨fun | .inl ⟨_, h0⟩ => .inl h0 | .inr ⟨i, ⟨hb0, hp⟩, hi⟩ => .inr ⟨hb0, i, hp, hi⟩,
           fun | .inl h0 => .inl ⟨fun _ ↦ trivial, h0⟩
               | .inr ⟨hb0, i, hp, hi⟩ => .inr ⟨i, ⟨hb0, hp⟩, hi⟩⟩
end LpoBridges

section WitnessesAndSeparations
private theorem kbo_unaryZero_witness :
    let ar : Fin 3 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨_ + 2, _⟩ => 1
    let w : Fin 3 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨_ + 2, _⟩ => 0
    let c : GroundTerm (Fin 3) ar := GroundTerm.func 0 Fin.elim0
    let gfc := GroundTerm.func 1 fun _ ↦ GroundTerm.func 2 fun _ ↦ c
    let fgc := GroundTerm.func 2 fun _ ↦ GroundTerm.func 1 fun _ ↦ c
    let R : Finset (RewriteRule (Fin 3) ar Empty) := {⟨fgc, gfc⟩}
    IsAdmissibleWeight ar 1 w (fun x y : Fin 3 ↦ compare x y = .lt) ∧
    knuthBendixTermCompare 1 w compare gfc fgc = .lt ∧
    KboLT 1 w (fun x y : Fin 3 ↦ compare x y = .lt) gfc fgc ∧
    Relation.IsTerminating (RewriteStep R) := by
  intro ar w c gfc fgc R
  have hadm : IsAdmissibleWeight ar 1 w (fun x y : Fin 3 ↦ compare x y = .lt) :=
    ⟨Nat.zero_lt_one, fun u hu ↦ by fin_cases u <;> simp_all [ar, w],
     fun f g hf hw hne ↦ by fin_cases f <;> fin_cases g <;>
       first | exact absurd hf (by decide) | exact absurd hw (by decide)
             | exact absurd rfl hne | decide⟩
  have hkbo : KboLT 1 w (fun x y : Fin 3 ↦ compare x y = .lt) gfc fgc := by
    rw [kboLT_func_iff]; refine ⟨by simp, Or.inr ⟨?_, Or.inr (Or.inl ⟨1, _, rfl, by decide⟩)⟩⟩
    have hc : termWeight 1 w c = 1 := by simp [c, w, ar]
    have h1 : termWeight 1 w (GroundTerm.func 2 fun _ ↦ c) = 1 := by simp [termWeight_func, hc, w]
    have h2 : termWeight 1 w (GroundTerm.func 1 fun _ ↦ c) = 2 := by simp [termWeight_func, hc, w]
    simp only [gfc, termWeight_func, sum_fin_one (rfl : ar 1 = 1),
      sum_fin_one (rfl : ar 2 = 1), h1, h2]; decide
  have hwfF : WellFounded (fun x y : Fin 3 ↦ compare x y = .lt) :=
    Subrelation.wf (fun {x y} h ↦ show x.val < y.val from by revert x y h; decide)
      (InvImage.wf Fin.val wellFounded_lt)
  exact ⟨hadm, (knuthBendixTermCompare_eq_lt_iff 1 w compare gfc fgc).mpr hkbo, hkbo,
    isTerminating_rewriteStep_of_reducesUnderKbo hadm hwfF
      fun r hr ↦ by rw [Finset.mem_singleton] at hr; subst hr; exact hkbo⟩
private theorem not_isAdmissibleWeight_witness :
    let ar : Fin 2 → ℕ := ![0, 1]
    (¬ IsAdmissibleWeight ar 1 ![0, 1] (fun x y : Fin 2 ↦ compare x y = .lt)) ∧
    (¬ IsAdmissibleWeight ar 1 ![1, 0] (fun _ _ : Fin 2 ↦ False)) :=
  ⟨fun h ↦ by have := h.2.1 0 rfl; simp at this, fun h ↦ h.2.2 1 0 rfl rfl (by decide)⟩
/-- Distributivity separation: `x * (y + z) >_{lpo} (x * y) + (x * z)` holds under `add < mul`,
while `KboLT w0 w prec ((x * y) + (x * z)) (x * (y + z))` fails for ALL `(w0, w, prec)`. -/
theorem distributivity_lpo_not_kbo :
    let ar : Fin 2 → ℕ := fun _ ↦ 2
    let x : FirstOrderTerm (Fin 2) ar (Fin 3) := .var 0
    let y : FirstOrderTerm (Fin 2) ar (Fin 3) := .var 1
    let z : FirstOrderTerm (Fin 2) ar (Fin 3) := .var 2
    let add (u v : FirstOrderTerm (Fin 2) ar (Fin 3)) :=
      FirstOrderTerm.func (0 : Fin 2) (fun i : Fin 2 ↦ if i = 0 then u else v)
    let mul (u v : FirstOrderTerm (Fin 2) ar (Fin 3)) :=
      FirstOrderTerm.func (1 : Fin 2) (fun i : Fin 2 ↦ if i = 0 then u else v)
    let lhs := mul x (add y z); let rhs := add (mul x y) (mul x z)
    LpoLT (· < · : Fin 2 → Fin 2 → Prop) rhs lhs ∧
    (∀ (w0 : ℕ) (w : Fin 2 → ℕ) (prec : Fin 2 → Fin 2 → Prop), ¬ KboLT w0 w prec rhs lhs) := by
  intro ar x y z add mul lhs rhs
  have hx : LpoLT (· < · : Fin 2 → Fin 2 → Prop) x lhs :=
    LpoLT.arg_lt (1 : Fin 2) (fun i : Fin 2 ↦ if i = 0 then x else add y z) 0
  have hy_a : LpoLT (· < · : Fin 2 → Fin 2 → Prop) y (add y z) :=
    LpoLT.arg_lt (0 : Fin 2) (fun i : Fin 2 ↦ if i = 0 then y else z) 0
  have hz_a : LpoLT (· < · : Fin 2 → Fin 2 → Prop) z (add y z) :=
    LpoLT.arg_lt (0 : Fin 2) (fun i : Fin 2 ↦ if i = 0 then y else z) 1
  have hy : LpoLT (· < · : Fin 2 → Fin 2 → Prop) y lhs := LpoLT.sub_of_lt_arg (f := 1) 1 hy_a
  have hz : LpoLT (· < · : Fin 2 → Fin 2 → Prop) z lhs := LpoLT.sub_of_lt_arg (f := 1) 1 hz_a
  have hm1 : LpoLT (· < · : Fin 2 → Fin 2 → Prop) (mul x y) lhs := lpoLT_func_iff.mpr (Or.inr
    (Or.inl ⟨_, rfl, Relation.tupleLex_iff.mpr ⟨1, fun k hk ↦ by fin_cases k <;> simp_all, hy_a⟩,
      fun j ↦ by fin_cases j <;> assumption⟩))
  have hm2 : LpoLT (· < · : Fin 2 → Fin 2 → Prop) (mul x z) lhs := lpoLT_func_iff.mpr (Or.inr
    (Or.inl ⟨_, rfl, Relation.tupleLex_iff.mpr ⟨1, fun k hk ↦ by fin_cases k <;> simp_all, hz_a⟩,
      fun j ↦ by fin_cases j <;> assumption⟩))
  refine ⟨lpoLT_func_iff.mpr (Or.inr (Or.inr ⟨0, _, rfl, by decide,
      fun j ↦ by fin_cases j <;> assumption⟩)), fun w0 w prec hkbo ↦ ?_⟩
  have hle := Multiset.le_iff_count.mp hkbo.varMultiset_le 0
  have hc1 : varCount (0 : Fin 3) rhs = 2 := by
    simp only [rhs, add, mul, x, y, z, varCount_func]; decide
  have hc2 : varCount (0 : Fin 3) lhs = 1 := by
    simp only [lhs, add, mul, x, y, z, varCount_func]; decide
  simp only [varCount] at hc1 hc2; omega
private theorem kbo_lt_and_lpo_gt_witness :
    let ar : Fin 3 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨_ + 2, _⟩ => 1
    let w : Fin 3 → ℕ := ![1, 2, 1]
    let c : GroundTerm (Fin 3) ar := GroundTerm.func (0 : Fin 3) Fin.elim0
    let s := GroundTerm.func (2 : Fin 3) fun _ ↦ c; let t := GroundTerm.func (1 : Fin 3) fun _ ↦ c
    knuthBendixTermCompare 1 w compare s t = .lt ∧
    KboLT 1 w (fun x y : Fin 3 ↦ compare x y = .lt) s t ∧
    lpoTermCompare compare t s = .lt ∧ LpoLT (fun x y : Fin 3 ↦ compare x y = .lt) t s := by
  intro ar w c s t
  have hkbo : KboLT 1 w (fun x y : Fin 3 ↦ compare x y = .lt) s t := by
    rw [kboLT_func_iff]; refine ⟨by simp, Or.inl ?_⟩
    have hc : termWeight 1 w c = 1 := by simp [c, w, ar]
    have hs : termWeight 1 w s = 2 := by simp [s, termWeight_func, hc, w]
    have ht : termWeight 1 w (FirstOrderTerm.func (1 : Fin 3) fun _ ↦ c) = 4 := by
      simp [termWeight_func, hc, w, ar]
    omega
  have hlpo : LpoLT (fun x y : Fin 3 ↦ compare x y = .lt) t s := by
    rw [lpoLT_func_iff]; refine Or.inr (Or.inr ⟨1, _, rfl, by decide, fun j ↦ ?_⟩)
    fin_cases j <;> exact LpoLT.arg_lt (2 : Fin 3) (fun _ ↦ c) 0
  exact ⟨(knuthBendixTermCompare_eq_lt_iff 1 w compare s t).mpr hkbo, hkbo,
    (lpoTermCompare_eq_lt_iff compare t s).mpr hlpo, hlpo⟩
end WitnessesAndSeparations

end PaperLib.TermRewriting.KnuthBendixCompare
