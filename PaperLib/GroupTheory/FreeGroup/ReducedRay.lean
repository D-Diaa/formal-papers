module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Topology.Algebra.ConstMulAction

import Mathlib.Topology.Instances.Discrete

/-!
# Signed Letter Inversion, Reduced Rays, and the Double Boundary of a Free Group

Foundational boundary symbolic-dynamics infrastructure for free groups:

1. **Signed letter inversion and reduced rays**: `FreeGroup.invLetter`, `FreeGroup.ReducedRay`
   with its compact Hausdorff product topology, longest common prefix `FreeGroup.lcpRay`, and the
   continuous left action `MulAction (FreeGroup A) (FreeGroup.ReducedRay A)` via `Quot.lift`.
2. **Double boundary and bi-infinite reduced words**: `FreeGroup.DoubleBoundary A`,
   `FreeGroup.DoubleBoundary.flip`, continuous coding `FreeGroup.biWord`, and ray-pair extraction
   `FreeGroup.rayPairOfBiWord`.

## Main declarations

* `FreeGroup.invLetter`, `FreeGroup.invRev_eq_reverse_map_invLetter`: signed letter inversion on
  `A × Bool`.
* `FreeGroup.ReducedRay`, `FreeGroup.ReducedRay.prefixWord`, `FreeGroup.ReducedRay.drop`,
  `FreeGroup.lcpRay`: infinite reduced rays, finite prefix words, suffix drops, and longest common
  prefix lengths.
* `FreeGroup.instTopologicalSpaceReducedRay`, `FreeGroup.instT2SpaceReducedRay`,
  `FreeGroup.instCompactSpaceReducedRay`, `FreeGroup.instMulActionFreeGroupReducedRay`,
  `FreeGroup.prefixWord_smul_prefix_toWord_mul`: compact Hausdorff topology and continuous left
  action of `FreeGroup A` on `ReducedRay A`.
* `FreeGroup.DoubleBoundary`, `FreeGroup.DoubleBoundary.flip`, `FreeGroup.biWord`,
  `FreeGroup.rayPairOfBiWord`, `FreeGroup.DoubleBoundary.exists_shift_biWord_eq_biWord_smul`:
  pairs of distinct reduced rays and their centered bi-infinite reduced word coding.
-/

@[expose] public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace FreeGroup

/-! ### 1. Signed Letter Inversion and Reduced Rays -/

section InvLetter

variable {A : Type*}

/-- Invert the orientation of a signed free-group letter `(a, b) : A × Bool`. -/
def invLetter (p : A × Bool) : A × Bool := (p.1, !p.2)

lemma invLetter_def (p : A × Bool) : invLetter p = (p.1, !p.2) := rfl

@[simp, grind =] lemma invLetter_invLetter (p : A × Bool) : invLetter (invLetter p) = p := by
  rcases p with ⟨_, _ | _⟩ <;> rfl

@[simp] lemma invLetter_ne_self (p : A × Bool) : invLetter p ≠ p := by
  rcases p with ⟨_, _ | _⟩ <;> simp [invLetter]

@[simp] lemma self_ne_invLetter (p : A × Bool) : p ≠ invLetter p := (invLetter_ne_self p).symm

theorem invRev_eq_reverse_map_invLetter (w : List (A × Bool)) :
    invRev w = (w.map invLetter).reverse := rfl

theorem isReduced_cons_cons_iff_ne_invLetter {a b : A × Bool} {L : List (A × Bool)} :
    IsReduced (a :: b :: L) ↔ b ≠ invLetter a ∧ IsReduced (b :: L) := by
  rw [isReduced_cons_cons]; refine and_congr_left fun _ ↦ ?_
  rcases a with ⟨_, _ | _⟩ <;> rcases b with ⟨_, _ | _⟩ <;> simp [invLetter, eq_comm]

theorem isReduced_ofFn_iff {n : ℕ} (f : Fin n → A × Bool) :
    IsReduced (List.ofFn f) ↔
      ∀ (i : ℕ) (hi : i + 1 < n), f ⟨i + 1, hi⟩ ≠ invLetter (f ⟨i, by omega⟩) := by
  rw [IsReduced, List.isChain_iff_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]
  refine forall₂_congr fun i hi ↦ ?_
  rcases f ⟨i, by omega⟩ with ⟨_, _ | _⟩ <;> rcases f ⟨i + 1, hi⟩ with ⟨_, _ | _⟩ <;>
    simp [invLetter, eq_comm]

end InvLetter

section ReducedRayDef

/-- An infinite reduced ray over `A`: a sequence `ℕ → A × Bool` with no adjacent cancelling
letters. -/
@[ext]
structure ReducedRay (A : Type*) where
  /-- The underlying infinite sequence of signed letters. -/
  seq : ℕ → A × Bool
  /-- No letter is immediately followed by its formal inverse. -/
  reduced : ∀ n : ℕ, seq (n + 1) ≠ invLetter (seq n)

namespace ReducedRay

variable {A : Type*}

/-- The length-`n` prefix of a reduced ray as a signed word. -/
def prefixWord (r : ReducedRay A) (n : ℕ) : List (A × Bool) := List.ofFn fun k : Fin n ↦ r.seq k

lemma prefixWord_def (r : ReducedRay A) (n : ℕ) :
    r.prefixWord n = List.ofFn fun k : Fin n ↦ r.seq k := rfl

@[simp, grind =] lemma length_prefixWord (r : ReducedRay A) (n : ℕ) :
    (r.prefixWord n).length = n := by simp [prefixWord]

@[simp, grind =] lemma prefixWord_zero (r : ReducedRay A) : r.prefixWord 0 = [] := rfl

@[simp, grind =] lemma getElem_prefixWord (r : ReducedRay A) (n i : ℕ)
    (hi : i < (r.prefixWord n).length) : (r.prefixWord n)[i] = r.seq i := by simp [prefixWord]

theorem isReduced_prefixWord (r : ReducedRay A) (n : ℕ) : IsReduced (r.prefixWord n) :=
  (isReduced_ofFn_iff _).mpr fun i _ ↦ r.reduced i

@[grind =] lemma toWord_mk_prefixWord [DecidableEq A] (r : ReducedRay A) (n : ℕ) :
    (FreeGroup.mk (r.prefixWord n)).toWord = r.prefixWord n := by
  rw [toWord_mk, (r.isReduced_prefixWord n).reduce_eq]

theorem take_prefixWord (r : ReducedRay A) (m n : ℕ) :
    (r.prefixWord n).take m = r.prefixWord (min m n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [List.getElem_take, getElem_prefixWord]

theorem prefixWord_prefix_of_le (r : ReducedRay A) {m n : ℕ} (h : m ≤ n) :
    r.prefixWord m <+: r.prefixWord n := by
  rw [← Nat.min_eq_left h, ← r.take_prefixWord m n]; exact List.take_prefix m (r.prefixWord n)

/-- Shifting a reduced ray left by `k` steps. -/
def drop (k : ℕ) (r : ReducedRay A) : ReducedRay A where
  seq n := r.seq (k + n)
  reduced n := by rw [show k + (n + 1) = (k + n) + 1 by omega]; exact r.reduced (k + n)

@[simp, grind =] lemma drop_seq (k : ℕ) (r : ReducedRay A) (n : ℕ) :
    (r.drop k).seq n = r.seq (k + n) := rfl

theorem exists_ne_of_ne {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) : ∃ n : ℕ, r₁.seq n ≠ r₂.seq n := by
  by_contra hcon; push Not at hcon; exact h (ReducedRay.ext (funext hcon))

end ReducedRay

end ReducedRayDef

/-- The longest common prefix length of two distinct reduced rays. -/
noncomputable def lcpRay {A : Type*} (r₁ r₂ : ReducedRay A) (_ : r₁ ≠ r₂) : ℕ :=
  sInf {n : ℕ | r₁.seq n ≠ r₂.seq n}

lemma lcpRay_def {A : Type*} (r₁ r₂ : ReducedRay A) (h : r₁ ≠ r₂) :
    lcpRay r₁ r₂ h = sInf {n : ℕ | r₁.seq n ≠ r₂.seq n} := rfl

section LcpRay

variable {A : Type*}

theorem seq_lcpRay_ne {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) :
    r₁.seq (lcpRay r₁ r₂ h) ≠ r₂.seq (lcpRay r₁ r₂ h) :=
  Nat.sInf_mem (s := {n : ℕ | r₁.seq n ≠ r₂.seq n}) (ReducedRay.exists_ne_of_ne h)

theorem seq_eq_of_lt_lcpRay {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) {k : ℕ}
    (hk : k < lcpRay r₁ r₂ h) : r₁.seq k = r₂.seq k := by
  by_contra hne; exact Nat.notMem_of_lt_sInf hk hne

theorem le_lcpRay_iff {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) {n : ℕ} :
    n ≤ lcpRay r₁ r₂ h ↔ ∀ k < n, r₁.seq k = r₂.seq k := by
  refine ⟨fun hn k hk ↦ seq_eq_of_lt_lcpRay h (hk.trans_le hn), fun hall ↦ ?_⟩
  by_contra hlt; push Not at hlt; exact seq_lcpRay_ne h (hall _ hlt)

theorem lcpRay_le_iff {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) {n : ℕ} :
    lcpRay r₁ r₂ h ≤ n ↔ ∃ k ≤ n, r₁.seq k ≠ r₂.seq k :=
  ⟨fun hn ↦ ⟨lcpRay r₁ r₂ h, hn, seq_lcpRay_ne h⟩, fun ⟨_, hkn, hne⟩ ↦ (Nat.sInf_le hne).trans hkn⟩

theorem lcpRay_comm {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) :
    lcpRay r₁ r₂ h = lcpRay r₂ r₁ h.symm :=
  le_antisymm ((le_lcpRay_iff h.symm).mpr fun _ hk ↦ (seq_eq_of_lt_lcpRay h hk).symm)
    ((le_lcpRay_iff h).mpr fun _ hk ↦ (seq_eq_of_lt_lcpRay h.symm hk).symm)

theorem prefixWord_eq_of_le_lcpRay {r₁ r₂ : ReducedRay A} (h : r₁ ≠ r₂) {n : ℕ}
    (hn : n ≤ lcpRay r₁ r₂ h) : r₁.prefixWord n = r₂.prefixWord n :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [ReducedRay.getElem_prefixWord]
    exact seq_eq_of_lt_lcpRay h (by simp only [ReducedRay.length_prefixWord] at hi; omega)

end LcpRay

section ReducedRayTopology

variable {A : Type*}

instance instTopologicalSpaceReducedRay [TopologicalSpace A] : TopologicalSpace (ReducedRay A) :=
  TopologicalSpace.induced ReducedRay.seq inferInstance

lemma isInducing_reducedRay_seq [TopologicalSpace A] :
    Topology.IsInducing (ReducedRay.seq : ReducedRay A → (ℕ → A × Bool)) := ⟨rfl⟩

lemma isEmbedding_reducedRay_seq [TopologicalSpace A] :
    Topology.IsEmbedding (ReducedRay.seq : ReducedRay A → (ℕ → A × Bool)) :=
  ⟨isInducing_reducedRay_seq, fun _ _ h ↦ ReducedRay.ext h⟩

@[fun_prop] theorem continuous_reducedRay_seq [TopologicalSpace A] :
    Continuous (ReducedRay.seq : ReducedRay A → (ℕ → A × Bool)) :=
  isInducing_reducedRay_seq.continuous

@[fun_prop] theorem continuous_reducedRay_seq_apply [TopologicalSpace A] (n : ℕ) :
    Continuous (fun r : ReducedRay A ↦ r.seq n) :=
  (continuous_apply n).comp continuous_reducedRay_seq

instance instT2SpaceReducedRay [TopologicalSpace A] [T2Space A] : T2Space (ReducedRay A) :=
  isEmbedding_reducedRay_seq.t2Space

theorem isClosed_range_reducedRay_seq [TopologicalSpace A] [DiscreteTopology A] :
    IsClosed (Set.range (ReducedRay.seq : ReducedRay A → (ℕ → A × Bool))) := by
  have hEq : Set.range (ReducedRay.seq : ReducedRay A → (ℕ → A × Bool)) =
      ⋂ n : ℕ, {f : ℕ → A × Bool | f (n + 1) ≠ invLetter (f n)} := by
    ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨r, hr⟩ n ↦ hr ▸ r.reduced n, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [hEq]
  refine isClosed_iInter fun n ↦ ?_
  have hcl : IsClosed ((fun f : ℕ → A × Bool ↦ (f (n + 1), f n)) ⁻¹'
      {p : (A × Bool) × (A × Bool) | p.1 ≠ invLetter p.2}) :=
    (isClosed_discrete _).preimage ((continuous_apply (n + 1)).prodMk (continuous_apply n))
  exact hcl

instance instCompactSpaceReducedRay [TopologicalSpace A] [DiscreteTopology A] [Finite A] :
    CompactSpace (ReducedRay A) :=
  Topology.IsClosedEmbedding.compactSpace
    ⟨isEmbedding_reducedRay_seq, isClosed_range_reducedRay_seq⟩

theorem isOpen_reducedRay_prefix [TopologicalSpace A] [DiscreteTopology A] (r₀ : ReducedRay A)
    (n : ℕ) : IsOpen {r : ReducedRay A | ∀ k < n, r.seq k = r₀.seq k} := by
  rw [show {r : ReducedRay A | ∀ k < n, r.seq k = r₀.seq k} =
      ⋂ k ∈ Finset.range n, (fun r : ReducedRay A ↦ r.seq k) ⁻¹' {r₀.seq k} by
    ext r; simp [Finset.mem_range]]
  exact isOpen_biInter_finset fun k _ ↦
    (isOpen_discrete {r₀.seq k}).preimage (continuous_reducedRay_seq_apply k)

end ReducedRayTopology

section ReducedRayAction

variable {A : Type*}

/-- Left action of a single signed letter `a : A × Bool` on a reduced ray `r`. -/
noncomputable def mulLetterRay (a : A × Bool) (r : ReducedRay A) : ReducedRay A := by
  classical
  refine ⟨if r.seq 0 = invLetter a then fun n ↦ r.seq (n + 1)
    else fun n ↦ match n with | 0 => a | n + 1 => r.seq n, ?_⟩
  split_ifs with h
  · exact fun n ↦ r.reduced (n + 1)
  · rintro (_ | n); exacts [fun heq ↦ h heq, r.reduced n]

theorem mulLetterRay_seq_of_eq {a : A × Bool} {r : ReducedRay A} (h : r.seq 0 = invLetter a) :
    (mulLetterRay a r).seq = fun n ↦ r.seq (n + 1) := by
  classical
  change (if r.seq 0 = invLetter a then fun n ↦ r.seq (n + 1)
    else fun n ↦ match n with | 0 => a | n + 1 => r.seq n) = _; simp [h]

theorem mulLetterRay_seq_of_ne {a : A × Bool} {r : ReducedRay A} (h : r.seq 0 ≠ invLetter a) :
    (mulLetterRay a r).seq = fun n ↦ match n with | 0 => a | n + 1 => r.seq n := by
  classical
  change (if r.seq 0 = invLetter a then fun n ↦ r.seq (n + 1)
    else fun n ↦ match n with | 0 => a | n + 1 => r.seq n) = _; simp [h]

theorem mulLetterRay_invLetter_cancel (a : A × Bool) (r : ReducedRay A) :
    mulLetterRay a (mulLetterRay (invLetter a) r) = r := by
  apply ReducedRay.ext; funext n
  by_cases h : r.seq 0 = a
  · have h1 : r.seq 0 = invLetter (invLetter a) := by simpa using h
    have hseq : (mulLetterRay (invLetter a) r).seq 0 ≠ invLetter a := by
      rw [mulLetterRay_seq_of_eq h1]; simpa [h] using r.reduced 0
    rw [mulLetterRay_seq_of_ne hseq]
    cases n with | zero => exact h.symm | succ n => rw [mulLetterRay_seq_of_eq h1]
  · have h1 : r.seq 0 ≠ invLetter (invLetter a) := by simpa using h
    have hseq : (mulLetterRay (invLetter a) r).seq 0 = invLetter a := by
      rw [mulLetterRay_seq_of_ne h1]
    rw [mulLetterRay_seq_of_eq hseq, mulLetterRay_seq_of_ne h1]

/-- Left action of a signed word `w : List (A × Bool)` on a reduced ray `r`. -/
noncomputable def mulWordRay (w : List (A × Bool)) (r : ReducedRay A) : ReducedRay A :=
  w.foldr mulLetterRay r

lemma mulWordRay_def (w : List (A × Bool)) (r : ReducedRay A) :
    mulWordRay w r = w.foldr mulLetterRay r := rfl

@[simp, grind =] lemma mulWordRay_nil (r : ReducedRay A) : mulWordRay [] r = r := rfl

@[simp, grind =] lemma mulWordRay_cons (a : A × Bool) (w : List (A × Bool)) (r : ReducedRay A) :
    mulWordRay (a :: w) r = mulLetterRay a (mulWordRay w r) := rfl

@[simp, grind =] lemma mulWordRay_append (w₁ w₂ : List (A × Bool)) (r : ReducedRay A) :
    mulWordRay (w₁ ++ w₂) r = mulWordRay w₁ (mulWordRay w₂ r) := List.foldr_append

theorem mulWordRay_eq_of_redStep {L₁ L₂ : List (A × Bool)} (h : Red.Step L₁ L₂)
    (r : ReducedRay A) : mulWordRay L₁ r = mulWordRay L₂ r := by
  obtain @⟨u, v, x, b⟩ := h
  rw [mulWordRay_append, mulWordRay_cons, mulWordRay_cons, mulWordRay_append]
  have hinv : (x, !b) = invLetter (x, b) := rfl
  rw [hinv, mulLetterRay_invLetter_cancel]

noncomputable instance instSMulFreeGroupReducedRay : SMul (FreeGroup A) (ReducedRay A) where
  smul g r := Quot.lift (fun L ↦ mulWordRay L r) (fun _ _ h ↦ mulWordRay_eq_of_redStep h r) g

@[simp, grind =] theorem mk_smul_reducedRay (w : List (A × Bool)) (r : ReducedRay A) :
    mk w • r = mulWordRay w r := rfl

noncomputable instance instMulActionFreeGroupReducedRay :
    MulAction (FreeGroup A) (ReducedRay A) where
  one_smul _ := rfl
  mul_smul g₁ g₂ r := by
    induction g₁ using Quot.inductionOn with | _ L₁ =>
    induction g₂ using Quot.inductionOn with | _ L₂ =>
    change mk (L₁ ++ L₂) • r = mk L₁ • (mk L₂ • r); simp

theorem continuous_mulLetterRay [TopologicalSpace A] [DiscreteTopology A] (a : A × Bool) :
    Continuous (mulLetterRay a : ReducedRay A → ReducedRay A) := by
  rw [isInducing_reducedRay_seq.continuous_iff]
  change Continuous (fun (r : ReducedRay A) (n : ℕ) ↦ (mulLetterRay a r).seq n)
  rw [continuous_pi_iff]; intro n; refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
  by_cases h0 : r₀.seq 0 = invLetter a
  · refine (continuous_reducedRay_seq_apply (n + 1)).continuousAt.congr ?_
    filter_upwards [((isOpen_discrete {invLetter a}).preimage
      (continuous_reducedRay_seq_apply 0)).mem_nhds h0] with r hr
    exact congrFun (mulLetterRay_seq_of_eq hr).symm n
  · have hopen := ((isOpen_discrete {p : A × Bool | p ≠ invLetter a}).preimage
      (continuous_reducedRay_seq_apply 0)).mem_nhds h0
    cases n with
    | zero =>
      refine (continuousAt_const (y := a)).congr ?_
      filter_upwards [hopen] with r hr; exact congrFun (mulLetterRay_seq_of_ne hr).symm 0
    | succ n =>
      refine (continuous_reducedRay_seq_apply n).continuousAt.congr ?_
      filter_upwards [hopen] with r hr; exact congrFun (mulLetterRay_seq_of_ne hr).symm (n + 1)

theorem continuous_mulWordRay [TopologicalSpace A] [DiscreteTopology A] (w : List (A × Bool)) :
    Continuous (mulWordRay w : ReducedRay A → ReducedRay A) := by
  induction w with
  | nil => exact continuous_id
  | cons a _ ih => exact (continuous_mulLetterRay a).comp ih

instance instContinuousConstSMulFreeGroupReducedRay [TopologicalSpace A] [DiscreteTopology A] :
    ContinuousConstSMul (FreeGroup A) (ReducedRay A) where
  continuous_const_smul g := by
    induction g using Quot.inductionOn with | _ w =>
    simpa [mk_smul_reducedRay] using continuous_mulWordRay w

theorem mk_smul_of_noncancelling {w : List (A × Bool)} {r : ReducedRay A} (hw : IsReduced w)
    (hjoin : ∀ a ∈ w.getLast?, r.seq 0 ≠ invLetter a) :
    (∀ (k : ℕ) (hk : k < w.length), (mk w • r).seq k = w[k]'hk) ∧
      (∀ k : ℕ, (mk w • r).seq (w.length + k) = r.seq k) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hw' : IsReduced w := hw.infix (List.suffix_cons a w).isInfix
    cases w with
    | nil =>
      have ha : r.seq 0 ≠ invLetter a := hjoin a (by simp)
      refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
      · obtain rfl : k = 0 := by simpa using hk
        simp [mulLetterRay_seq_of_ne ha]
      · simp [mulLetterRay_seq_of_ne ha, add_comm]
    | cons b w' =>
      obtain ⟨ih₁, ih₂⟩ := ih hw' (by simpa [List.getLast?_cons_of_ne_nil] using hjoin)
      have hhead : (mk (b :: w') • r).seq 0 ≠ invLetter a := by
        rw [ih₁ 0 (by simp)]; exact (isReduced_cons_cons_iff_ne_invLetter.mp hw).1
      have hmul : mk (a :: b :: w') • r = mulLetterRay a (mk (b :: w') • r) := rfl
      refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
      · cases k with
        | zero => rw [hmul, mulLetterRay_seq_of_ne hhead]; rfl
        | succ k => rw [hmul, mulLetterRay_seq_of_ne hhead]; exact ih₁ k (by simpa using hk)
      · rw [List.length_cons, show (b :: w').length + 1 + k = (b :: w').length + k + 1 by omega,
          hmul, mulLetterRay_seq_of_ne hhead]
        exact ih₂ k

private lemma prefixWord_mulLetterRay_toWord_mul [DecidableEq A] (a : A × Bool) (r : ReducedRay A)
    {x : FreeGroup A} {n : ℕ} (hx : r.prefixWord n <+: x.toWord) :
    (mulLetterRay a r).prefixWord (n - 1) <+: (mk [a] * x).toWord := by
  cases n with
  | zero => simp
  | succ n =>
    have h0 : x.toWord.head? = some (r.seq 0) := by
      obtain ⟨t, ht⟩ := hx; rw [← ht]; simp [ReducedRay.prefixWord]
    have hmul : (mk [a] * x).toWord =
        if x.toWord.head? = some (a.1, !a.2) then x.toWord.tail else a :: x.toWord := by
      rcases a with ⟨a₁, a₂⟩; exact toWord_mk_mul_eq a₁ a₂ x
    have hinv_eq : (a.1, !a.2) = invLetter a := rfl
    rw [hmul, h0, hinv_eq]; obtain ⟨t, ht⟩ := hx
    by_cases h : r.seq 0 = invLetter a
    · simp only [h, ↓reduceIte, Nat.add_sub_cancel]
      have hsplit : r.prefixWord (n + 1) = r.seq 0 :: (r.drop 1).prefixWord n :=
        List.ext_getElem (by simp) fun k _ _ ↦ by
          cases k with | zero => simp | succ k => simp [ReducedRay.prefixWord, add_comm]
      have htail : x.toWord.tail = (r.drop 1).prefixWord n ++ t := by
        have ht' : x.toWord = r.seq 0 :: ((r.drop 1).prefixWord n ++ t) := by
          rw [← ht, hsplit, List.cons_append]
        rw [ht', List.tail_cons]
      have hseq : (mulLetterRay a r).prefixWord n = (r.drop 1).prefixWord n :=
        List.ext_getElem (by simp) fun k _ _ ↦ by simp [mulLetterRay_seq_of_eq h, add_comm]
      rw [htail, hseq]; exact List.prefix_append _ _
    · have hne : ¬ (r.seq 0 = invLetter a) := h
      simp only [Option.some.injEq, hne, ↓reduceIte, Nat.add_sub_cancel]
      have hsplit : r.prefixWord (n + 1) = r.prefixWord n ++ [r.seq n] :=
        List.ext_getElem (by simp) fun k hk₁ _ ↦ by
          simp only [ReducedRay.length_prefixWord] at hk₁
          simp only [ReducedRay.getElem_prefixWord, List.getElem_append,
            ReducedRay.length_prefixWord]
          split_ifs with hkn
          · simp
          · obtain rfl : k = n := by omega
            simp
      have hcons : a :: x.toWord = (a :: r.prefixWord n) ++ r.seq n :: t := by
        rw [← ht, hsplit]; simp [List.append_assoc]
      have hseq : (mulLetterRay a r).prefixWord n = (a :: r.prefixWord n).take n :=
        List.ext_getElem (by simp) fun k _ _ ↦ by
          rw [List.getElem_take, ReducedRay.getElem_prefixWord, mulLetterRay_seq_of_ne h]
          cases k <;> simp [ReducedRay.prefixWord]
      rw [hcons, hseq]
      exact (List.take_prefix n _).trans (List.prefix_append (a :: r.prefixWord n) (r.seq n :: t))

theorem prefixWord_smul_prefix_toWord_mul [DecidableEq A] (g : FreeGroup A) (r : ReducedRay A)
    (m : ℕ) : (g • r).prefixWord (m - g.toWord.length) <+: (g * mk (r.prefixWord m)).toWord := by
  suffices ∀ (L : List (A × Bool)) (r' : ReducedRay A) (x : FreeGroup A) (n : ℕ),
      r'.prefixWord n <+: x.toWord →
      (mk L • r').prefixWord (n - L.length) <+: (mk L * x).toWord by
    simpa [mk_toWord] using this g.toWord r (mk (r.prefixWord m)) m (by rw [r.toWord_mk_prefixWord])
  intro L; induction L with
  | nil => intro r' x n h; simpa [← one_eq_mk] using h
  | cons a L ih =>
    intro r' x n h
    have hcons : mk (a :: L) = mk [a] * mk L := by rw [mul_mk, List.singleton_append]
    rw [hcons, mul_smul, mul_assoc, List.length_cons, ← Nat.sub_sub]
    exact prefixWord_mulLetterRay_toWord_mul a (mk L • r') (ih r' x n h)

end ReducedRayAction

/-! ### 2. Double Boundary and Bi-Infinite Reduced Words -/

section DoubleBoundary

variable {A : Type*}

/-- Pairs of distinct reduced rays `(r₋, r₊) ∈ ReducedRay A × ReducedRay A`. -/
abbrev DoubleBoundary (A : Type*) := {p : ReducedRay A × ReducedRay A // p.1 ≠ p.2}

namespace DoubleBoundary

/-- Swap the two reduced rays of a `DoubleBoundary` pair. -/
def flip (p : DoubleBoundary A) : DoubleBoundary A := ⟨(p.1.2, p.1.1), p.2.symm⟩

lemma flip_def (p : DoubleBoundary A) : flip p = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl

@[simp, grind =] lemma flip_flip (p : DoubleBoundary A) : flip (flip p) = p := rfl

@[fun_prop] theorem continuous_flip [TopologicalSpace A] : Continuous (flip (A := A)) :=
  (continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val) |>.subtype_mk _

noncomputable instance instSMulFreeGroupDoubleBoundary : SMul (FreeGroup A) (DoubleBoundary A) where
  smul g p := ⟨(g • p.1.1, g • p.1.2), fun h ↦ by
    have h1 := congrArg (fun x : ReducedRay A ↦ g⁻¹ • x) h
    simp only [inv_smul_smul] at h1
    exact p.2 h1⟩

noncomputable instance instMulActionFreeGroupDoubleBoundary :
    MulAction (FreeGroup A) (DoubleBoundary A) where
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul g₁ g₂ _ := Subtype.ext (Prod.ext (mul_smul g₁ g₂ _) (mul_smul g₁ g₂ _))

instance instContinuousConstSMulFreeGroupDoubleBoundary [TopologicalSpace A] [DiscreteTopology A] :
    ContinuousConstSMul (FreeGroup A) (DoubleBoundary A) where
  continuous_const_smul g :=
    (((continuous_const_smul g).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

end DoubleBoundary

/-- The bi-infinite reduced word `ℤ → A × Bool` coding the oriented geodesic from `p.1.1` to
`p.1.2`, centered at their turn vertex (`lcpRay`). -/
noncomputable def biWord {A : Type*} (p : DoubleBoundary A) : ℤ → A × Bool :=
  fun i ↦ if 0 ≤ i
    then p.1.2.seq (lcpRay p.1.1 p.1.2 p.2 + i.toNat)
    else invLetter (p.1.1.seq (lcpRay p.1.1 p.1.2 p.2 + (-1 - i).toNat))

@[simp, grind =] theorem biWord_of_nonneg {A : Type*} (p : DoubleBoundary A) {i : ℤ}
    (hi : 0 ≤ i) : biWord p i = p.1.2.seq (lcpRay p.1.1 p.1.2 p.2 + i.toNat) := by
  simp [biWord, hi]

@[simp, grind =] theorem biWord_of_neg {A : Type*} (p : DoubleBoundary A) {i : ℤ} (hi : i < 0) :
    biWord p i = invLetter (p.1.1.seq (lcpRay p.1.1 p.1.2 p.2 + (-1 - i).toNat)) := by
  dsimp [biWord]; split_ifs <;> [omega; rfl]

theorem biWord_reduced {A : Type*} (p : DoubleBoundary A) (i : ℤ) :
    biWord p (i + 1) ≠ invLetter (biWord p i) := by
  set d := lcpRay p.1.1 p.1.2 p.2
  by_cases hi : 0 ≤ i
  · rw [biWord_of_nonneg p (by omega), biWord_of_nonneg p hi,
      show d + (i + 1).toNat = d + i.toNat + 1 by omega]
    exact p.1.2.reduced (d + i.toNat)
  · by_cases hi1 : 0 ≤ i + 1
    · obtain rfl : i = -1 := by omega
      rw [biWord_of_nonneg p (by omega), biWord_of_neg p (by omega)]
      simp only [neg_add_cancel, Int.toNat_zero, add_zero, sub_neg_eq_add, invLetter_invLetter]
      exact (seq_lcpRay_ne p.2).symm
    · rw [biWord_of_neg p (by omega), biWord_of_neg p (by omega), invLetter_invLetter,
        show d + (-1 - i).toNat = d + (-1 - (i + 1)).toNat + 1 by omega]
      exact (p.1.1.reduced (d + (-1 - (i + 1)).toNat)).symm

theorem biWord_flip {A : Type*} (p : DoubleBoundary A) :
    biWord (DoubleBoundary.flip p) = fun i ↦ invLetter (biWord p (-1 - i)) := by
  funext i; by_cases hi : 0 ≤ i
  · rw [biWord_of_nonneg _ hi, biWord_of_neg _ (by omega), invLetter_invLetter,
      DoubleBoundary.flip_def]
    simp only [lcpRay_comm p.2]; congr 2; omega
  · rw [biWord_of_neg _ (by omega), biWord_of_nonneg _ (by omega), DoubleBoundary.flip_def]
    simp only [lcpRay_comm p.2]

@[fun_prop] theorem continuous_biWord [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (biWord (A := A)) := by
  rw [continuous_pi_iff]; intro i; refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  set d₀ := lcpRay p₀.1.1 p₀.1.2 p₀.2; set N := d₀ + max i.toNat (-1 - i).toNat + 1
  have hU_open : IsOpen {p : DoubleBoundary A |
      (∀ k < N, p.1.1.seq k = p₀.1.1.seq k) ∧ (∀ k < N, p.1.2.seq k = p₀.1.2.seq k)} :=
    ((isOpen_reducedRay_prefix p₀.1.1 N).preimage
      (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_reducedRay_prefix p₀.1.2 N).preimage
        (continuous_snd.comp continuous_subtype_val))
  refine (continuousAt_const (y := biWord p₀ i)).congr ?_
  filter_upwards [hU_open.mem_nhds ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩] with p hp
  have hd : lcpRay p.1.1 p.1.2 p.2 = d₀ := le_antisymm
    ((lcpRay_le_iff _).mpr ⟨d₀, le_rfl, by
      rw [hp.1 d₀ (by omega), hp.2 d₀ (by omega)]; exact seq_lcpRay_ne p₀.2⟩)
    ((le_lcpRay_iff _).mpr fun k hk ↦ by
      rw [hp.1 k (by omega), hp.2 k (by omega)]; exact seq_eq_of_lt_lcpRay p₀.2 hk)
  by_cases hi : 0 ≤ i
  · rw [biWord_of_nonneg p hi, biWord_of_nonneg p₀ hi, hd]; exact (hp.2 _ (by omega)).symm
  · rw [biWord_of_neg p (by omega), biWord_of_neg p₀ (by omega), hd]
    exact congrArg invLetter (hp.1 _ (by omega)).symm

/-- Extract the pair of distinct reduced rays from a reduced bi-infinite sequence. -/
def rayPairOfBiWord {A : Type*} (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i)) : DoubleBoundary A where
  val :=
    (⟨fun n ↦ invLetter (x (-1 - (n : ℤ))), fun n ↦ by
      have h := hx (-2 - (n : ℤ))
      rw [show (-2 - (n : ℤ)) + 1 = -1 - (n : ℤ) by omega] at h
      intro heq; rw [invLetter_invLetter] at heq; apply h; rw [← heq]; congr 2; omega⟩,
     ⟨fun n ↦ x (n : ℤ), fun n ↦ by rw [Nat.cast_add, Nat.cast_one]; exact hx (n : ℤ)⟩)
  property := fun heq ↦ by
    have h0 := congrFun (congrArg ReducedRay.seq heq) 0
    exact hx (-1) (by simpa using h0.symm)

@[simp, grind =] lemma rayPairOfBiWord_fst_seq {A : Type*} (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i)) (n : ℕ) :
    (rayPairOfBiWord x hx).1.1.seq n = invLetter (x (-1 - (n : ℤ))) := rfl

@[simp, grind =] lemma rayPairOfBiWord_snd_seq {A : Type*} (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i)) (n : ℕ) :
    (rayPairOfBiWord x hx).1.2.seq n = x (n : ℤ) := rfl

@[simp] theorem lcpRay_rayPairOfBiWord {A : Type*} (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i)) :
    lcpRay (rayPairOfBiWord x hx).1.1 (rayPairOfBiWord x hx).1.2 (rayPairOfBiWord x hx).2 = 0 := by
  rw [← Nat.le_zero, lcpRay_le_iff]; exact ⟨0, le_rfl, fun h0 ↦ hx (-1) (by simpa using h0.symm)⟩

@[simp] theorem biWord_rayPairOfBiWord {A : Type*} (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i)) : biWord (rayPairOfBiWord x hx) = x := by
  funext i; by_cases hi : 0 ≤ i
  · rw [biWord_of_nonneg _ hi, lcpRay_rayPairOfBiWord, zero_add, rayPairOfBiWord_snd_seq,
      Int.toNat_of_nonneg hi]
  · rw [biWord_of_neg _ (by omega), lcpRay_rayPairOfBiWord, zero_add, rayPairOfBiWord_fst_seq,
      invLetter_invLetter]
    congr 1; omega

theorem rayPairOfBiWord_flip {A : Type*} (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i))
    (hx_flip : ∀ i : ℤ, invLetter (x (-1 - (i + 1))) ≠ invLetter (invLetter (x (-1 - i)))) :
    rayPairOfBiWord (fun i ↦ invLetter (x (-1 - i))) hx_flip =
      DoubleBoundary.flip (rayPairOfBiWord x hx) := by
  apply Subtype.ext; apply Prod.ext <;> apply ReducedRay.ext <;> funext n <;>
    simp [DoubleBoundary.flip]

theorem smul_rayPairOfBiWord_biWord {A : Type*} (p : DoubleBoundary A) :
    mk (p.1.1.prefixWord (lcpRay p.1.1 p.1.2 p.2)) •
        rayPairOfBiWord (biWord p) (biWord_reduced p) = p := by
  set d := lcpRay p.1.1 p.1.2 p.2
  set q := rayPairOfBiWord (biWord p) (biWord_reduced p)
  have hw_eq : p.1.1.prefixWord d = p.1.2.prefixWord d := prefixWord_eq_of_le_lcpRay p.2 le_rfl
  have hjoin₁ : ∀ a ∈ (p.1.1.prefixWord d).getLast?, q.1.1.seq 0 ≠ invLetter a := fun a ha ↦ by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (Option.mem_def.mp ha)
    have hlen : d = ys.length + 1 := by
      have h := congrArg List.length hys
      simp only [ReducedRay.length_prefixWord, List.length_append, List.length_singleton] at h
      exact h
    have ha_eq : p.1.1.seq ys.length = a := by
      have hget := congrArg (fun L : List (A × Bool) ↦ L[ys.length]?) hys
      simp only [ReducedRay.prefixWord, List.getElem?_ofFn, hlen, lt_add_iff_pos_right,
        zero_lt_one, ↓reduceDIte, List.getElem?_append_right, le_refl, Nat.sub_self,
        List.getElem?_singleton, ite_true, Option.some.injEq] at hget
      exact hget
    have hq0 : q.1.1.seq 0 = p.1.1.seq (ys.length + 1) := by
      simp only [q, rayPairOfBiWord_fst_seq, Nat.cast_zero, sub_zero]
      rw [biWord_of_neg p (by omega), invLetter_invLetter]; simp [d, hlen]
    rw [hq0, ← ha_eq]; exact p.1.1.reduced ys.length
  have hjoin₂ : ∀ a ∈ (p.1.1.prefixWord d).getLast?, q.1.2.seq 0 ≠ invLetter a := fun a ha ↦ by
    rw [hw_eq] at ha
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (Option.mem_def.mp ha)
    have hlen : d = ys.length + 1 := by
      have h := congrArg List.length hys
      simp only [ReducedRay.length_prefixWord, List.length_append, List.length_singleton] at h
      exact h
    have ha_eq : p.1.2.seq ys.length = a := by
      have hget := congrArg (fun L : List (A × Bool) ↦ L[ys.length]?) hys
      simp only [ReducedRay.prefixWord, List.getElem?_ofFn, hlen, lt_add_iff_pos_right,
        zero_lt_one, ↓reduceDIte, List.getElem?_append_right, le_refl, Nat.sub_self,
        List.getElem?_singleton, ite_true, Option.some.injEq] at hget
      exact hget
    have hq0 : q.1.2.seq 0 = p.1.2.seq (ys.length + 1) := by
      simp only [q, rayPairOfBiWord_snd_seq, Nat.cast_zero]
      rw [biWord_of_nonneg p le_rfl]; simp [d, hlen]
    rw [hq0, ← ha_eq]; exact p.1.2.reduced ys.length
  obtain ⟨h1a, h1b⟩ := mk_smul_of_noncancelling (p.1.1.isReduced_prefixWord d) hjoin₁
  obtain ⟨h2a, h2b⟩ := mk_smul_of_noncancelling (p.1.1.isReduced_prefixWord d) hjoin₂
  apply Subtype.ext; apply Prod.ext <;> apply ReducedRay.ext <;> funext n
  · by_cases hn : n < d
    · have h1 := h1a n (by simp [hn])
      change (mk (p.1.1.prefixWord d) • q.1.1).seq n = p.1.1.seq n
      rw [h1]; simp
    · have hlen : (p.1.1.prefixWord d).length + (n - d) = n := by simp; omega
      change (mk (p.1.1.prefixWord d) • q.1.1).seq n = p.1.1.seq n
      rw [← hlen, h1b (n - d)]
      simp only [q, rayPairOfBiWord_fst_seq]; rw [biWord_of_neg p (by omega), invLetter_invLetter]
      congr 1; omega
  · by_cases hn : n < d
    · have h2 := h2a n (by simp [hn])
      change (mk (p.1.1.prefixWord d) • q.1.2).seq n = p.1.2.seq n
      rw [h2, ReducedRay.getElem_prefixWord]; exact seq_eq_of_lt_lcpRay p.2 hn
    · have hlen : (p.1.1.prefixWord d).length + (n - d) = n := by simp; omega
      change (mk (p.1.1.prefixWord d) • q.1.2).seq n = p.1.2.seq n
      rw [← hlen, h2b (n - d)]
      simp only [q, rayPairOfBiWord_snd_seq]; rw [biWord_of_nonneg p (by omega)]; congr 1; omega

theorem DoubleBoundary.rayPairOfBiWord_biWord_eq_smul {A : Type*} (p : DoubleBoundary A) :
    rayPairOfBiWord (biWord p) (biWord_reduced p) =
      (mk (p.1.1.prefixWord (lcpRay p.1.1 p.1.2 p.2)))⁻¹ • p := by
  rw [eq_inv_smul_iff]; exact smul_rayPairOfBiWord_biWord p

private lemma biWord_mulLetterRay {A : Type*} (a : A × Bool) (p : DoubleBoundary A) :
    ∃ k : ℤ, biWord (mk [a] • p) = fun i ↦ biWord p (k + i) := by
  set d := lcpRay p.1.1 p.1.2 p.2
  by_cases heq0 : p.1.1.seq 0 = p.1.2.seq 0
  · have hd_pos : 0 < d := by
      by_contra h0
      exact seq_lcpRay_ne p.2 (by simpa [d, show d = 0 by omega] using heq0)
    by_cases ha : p.1.1.seq 0 = invLetter a
    · have hs1 := mulLetterRay_seq_of_eq ha; have hs2 := mulLetterRay_seq_of_eq (heq0 ▸ ha)
      have hlcp : lcpRay (mk [a] • p).1.1 (mk [a] • p).1.2 (mk [a] • p).2 = d - 1 := le_antisymm
        ((lcpRay_le_iff _).mpr ⟨d - 1, le_rfl, by
          change (mulLetterRay a p.1.1).seq (d - 1) ≠ (mulLetterRay a p.1.2).seq (d - 1)
          rw [hs1, hs2]; dsimp only
          rw [show d - 1 + 1 = d by omega]; exact seq_lcpRay_ne p.2⟩)
        ((le_lcpRay_iff _).mpr fun k hk ↦ by
          change (mulLetterRay a p.1.1).seq k = (mulLetterRay a p.1.2).seq k
          rw [hs1, hs2]; exact seq_eq_of_lt_lcpRay p.2 (by omega))
      refine ⟨0, funext fun i ↦ ?_⟩; rw [zero_add]; by_cases hi : 0 ≤ i
      · rw [biWord_of_nonneg _ hi, hlcp, biWord_of_nonneg p hi]
        change (mulLetterRay a p.1.2).seq (d - 1 + i.toNat) = _; rw [hs2]; dsimp only
        congr 1; omega
      · rw [biWord_of_neg _ (by omega), hlcp, biWord_of_neg p (by omega)]
        change invLetter ((mulLetterRay a p.1.1).seq (d - 1 + (-1 - i).toNat)) = _
        rw [hs1]; dsimp only; congr 2; omega
    · have hs1 := mulLetterRay_seq_of_ne ha; have hs2 := mulLetterRay_seq_of_ne (heq0 ▸ ha)
      have hlcp : lcpRay (mk [a] • p).1.1 (mk [a] • p).1.2 (mk [a] • p).2 = d + 1 := le_antisymm
        ((lcpRay_le_iff _).mpr ⟨d + 1, le_rfl, by
          change (mulLetterRay a p.1.1).seq (d + 1) ≠ (mulLetterRay a p.1.2).seq (d + 1)
          rw [hs1, hs2]; exact seq_lcpRay_ne p.2⟩)
        ((le_lcpRay_iff _).mpr fun k hk ↦ by
          change (mulLetterRay a p.1.1).seq k = (mulLetterRay a p.1.2).seq k
          cases k <;> rw [hs1, hs2]; exact seq_eq_of_lt_lcpRay p.2 (by omega))
      refine ⟨0, funext fun i ↦ ?_⟩; rw [zero_add]; by_cases hi : 0 ≤ i
      · rw [biWord_of_nonneg _ hi, hlcp, biWord_of_nonneg p hi]
        change (mulLetterRay a p.1.2).seq (d + 1 + i.toNat) = _
        rw [hs2, show d + 1 + i.toNat = (d + i.toNat) + 1 by omega]
      · rw [biWord_of_neg _ (by omega), hlcp, biWord_of_neg p (by omega)]
        change invLetter ((mulLetterRay a p.1.1).seq (d + 1 + (-1 - i).toNat)) = _
        rw [hs1, show d + 1 + (-1 - i).toNat = (d + (-1 - i).toNat) + 1 by omega]
  · have hd0 : d = 0 := by rw [← Nat.le_zero, lcpRay_le_iff]; exact ⟨0, le_rfl, heq0⟩
    by_cases ha2 : p.1.2.seq 0 = invLetter a
    · have ha1 : p.1.1.seq 0 ≠ invLetter a := fun h ↦ heq0 (h.trans ha2.symm)
      have hs1 := mulLetterRay_seq_of_ne ha1; have hs2 := mulLetterRay_seq_of_eq ha2
      have hlcp : lcpRay (mk [a] • p).1.1 (mk [a] • p).1.2 (mk [a] • p).2 = 0 := by
        rw [← Nat.le_zero, lcpRay_le_iff]; refine ⟨0, le_rfl, fun h ↦ ?_⟩
        change (mulLetterRay a p.1.1).seq 0 = (mulLetterRay a p.1.2).seq 0 at h
        rw [hs1, hs2] at h; exact p.1.2.reduced 0 (by simp [← h, ha2])
      refine ⟨1, funext fun i ↦ ?_⟩; by_cases hi : 0 ≤ i
      · rw [biWord_of_nonneg _ hi, hlcp, zero_add]
        change (mulLetterRay a p.1.2).seq i.toNat = biWord p (1 + i)
        rw [hs2, biWord_of_nonneg p (by omega)]
        change p.1.2.seq (i.toNat + 1) = p.1.2.seq (d + (1 + i).toNat); rw [hd0]; congr 1; omega
      · rw [biWord_of_neg _ (by omega), hlcp, zero_add]
        change invLetter ((mulLetterRay a p.1.1).seq (-1 - i).toNat) = biWord p (1 + i)
        rw [hs1]; cases hn : (-1 - i).toNat with
        | zero =>
          obtain rfl : i = -1 := by omega
          rw [biWord_of_nonneg p (by omega)]; change invLetter a = p.1.2.seq (d + 0)
          rw [hd0, ha2]
        | succ k =>
          rw [biWord_of_neg p (by omega)]
          change invLetter (p.1.1.seq k) = invLetter (p.1.1.seq (d + (-1 - (1 + i)).toNat))
          rw [hd0]; congr 2; omega
    · by_cases ha1 : p.1.1.seq 0 = invLetter a
      · have hs1 := mulLetterRay_seq_of_eq ha1; have hs2 := mulLetterRay_seq_of_ne ha2
        have hlcp : lcpRay (mk [a] • p).1.1 (mk [a] • p).1.2 (mk [a] • p).2 = 0 := by
          rw [← Nat.le_zero, lcpRay_le_iff]; refine ⟨0, le_rfl, fun h ↦ ?_⟩
          change (mulLetterRay a p.1.1).seq 0 = (mulLetterRay a p.1.2).seq 0 at h
          rw [hs1, hs2] at h; exact p.1.1.reduced 0 (by simp [h, ha1])
        refine ⟨-1, funext fun i ↦ ?_⟩; by_cases hi : 0 ≤ i
        · rw [biWord_of_nonneg _ hi, hlcp, zero_add]
          change (mulLetterRay a p.1.2).seq i.toNat = biWord p (-1 + i)
          rw [hs2]; cases hn : i.toNat with
          | zero =>
            obtain rfl : i = 0 := by omega
            rw [biWord_of_neg p (by omega)]; change a = invLetter (p.1.1.seq (d + 0))
            rw [hd0, ha1]; simp
          | succ k =>
            rw [biWord_of_nonneg p (by omega)]; change p.1.2.seq k = p.1.2.seq (d + (-1 + i).toNat)
            rw [hd0]; congr 1; omega
        · rw [biWord_of_neg _ (by omega), hlcp, zero_add]
          change invLetter ((mulLetterRay a p.1.1).seq (-1 - i).toNat) = biWord p (-1 + i)
          rw [hs1, biWord_of_neg p (by omega)]
          change invLetter (p.1.1.seq ((-1 - i).toNat + 1)) =
            invLetter (p.1.1.seq (d + (-1 - (-1 + i)).toNat))
          rw [hd0]; congr 2; omega
      · have hs1 := mulLetterRay_seq_of_ne ha1; have hs2 := mulLetterRay_seq_of_ne ha2
        have hlcp : lcpRay (mk [a] • p).1.1 (mk [a] • p).1.2 (mk [a] • p).2 = 1 := le_antisymm
          ((lcpRay_le_iff _).mpr ⟨1, le_rfl, by
            change (mulLetterRay a p.1.1).seq 1 ≠ (mulLetterRay a p.1.2).seq 1
            rw [hs1, hs2]; exact heq0⟩)
          ((le_lcpRay_iff _).mpr fun k hk ↦ by
            obtain rfl : k = 0 := by omega
            change (mulLetterRay a p.1.1).seq 0 = (mulLetterRay a p.1.2).seq 0; rw [hs1, hs2])
        refine ⟨0, funext fun i ↦ ?_⟩; rw [zero_add]; by_cases hi : 0 ≤ i
        · rw [biWord_of_nonneg _ hi, hlcp, biWord_of_nonneg p hi]
          change (mulLetterRay a p.1.2).seq (1 + i.toNat) = p.1.2.seq (d + i.toNat)
          rw [hs2, hd0, zero_add, show 1 + i.toNat = i.toNat + 1 by omega]
        · rw [biWord_of_neg _ (by omega), hlcp, biWord_of_neg p (by omega)]
          change invLetter ((mulLetterRay a p.1.1).seq (1 + (-1 - i).toNat)) =
            invLetter (p.1.1.seq (d + (-1 - i).toNat))
          rw [hs1, hd0, zero_add, show 1 + (-1 - i).toNat = (-1 - i).toNat + 1 by omega]

theorem DoubleBoundary.exists_shift_biWord_eq_biWord_smul {A : Type*} (g : FreeGroup A)
    (p : DoubleBoundary A) :
    ∃ k : ℤ, biWord (g • p) = fun i ↦ biWord p (k + i) := by
  induction g using Quot.inductionOn with | _ L =>
  induction L with
  | nil => exact ⟨0, by simp [← one_eq_mk]⟩
  | cons a L ih =>
    have hcons : mk (a :: L) = mk [a] * mk L := by rw [mul_mk, List.singleton_append]
    obtain ⟨k₁, hk₁⟩ := biWord_mulLetterRay a (mk L • p); obtain ⟨k₂, hk₂⟩ := ih
    refine ⟨k₂ + k₁, funext fun i ↦ ?_⟩
    change biWord (mk (a :: L) • p) i = biWord p (k₂ + k₁ + i)
    rw [hcons, mul_smul, congrFun hk₁ i]
    have h2 := congrFun hk₂ (k₁ + i)
    change biWord (mk L • p) (k₁ + i) = _ at h2
    rw [h2]; congr 1; omega

end DoubleBoundary

end FreeGroup
