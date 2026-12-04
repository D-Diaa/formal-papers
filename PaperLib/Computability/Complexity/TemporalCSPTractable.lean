module

public import PaperLib.Computability.Complexity.RatOrderCSP
public import PaperLib.Logic.Temporal.NormalForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Tractability of `min`-Preserved Temporal CSPs and Mask Utilities

This module proves unconditionally under standard Lean axioms that any finite-signature temporal
structure `(L, ℚ)` preserved by `opMin` has its constraint satisfaction problem in
`Cslib.Complexity.P`, establishes invariance of `StructureCSP` under order-reversal of `(L, ℚ)`,
and provides reusable fixed-length Boolean mask fixed-point and peeling utilities shared by
polynomial-time temporal CSP algorithms.

## Main definitions

* `PaperLib.CSP.dualRatStruct`: order-reversal of a relational structure on `ℚ`.
* `PaperLib.CSP.maskIn`, `PaperLib.CSP.maskSet`: Boolean-mask membership over a variable list.

## Main results

* `PaperLib.CSP.structureCSP_dualRatStruct_eq`: order-reversal preserves `StructureCSP L ℚ`.
* `PaperLib.CSP.mask_fixed_of_decreasing`, `PaperLib.CSP.mask_fixed_of_increasing`,
  `PaperLib.CSP.exists_peel_rank`: fixed-point and peeling rank lemmas for Boolean masks.
* `PaperLib.CSP.structureCSP_mem_P_of_opMin`: `StructureCSP L ℚ ∈ P` when `opMin` is a
  polymorphism.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapter 12.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section DualTransport

/-- The order-reversal of a structure on `ℚ`, obtained by negating all coordinates. -/
@[instance_reducible]
def dualRatStruct (L : Language.{0, 0}) [L.Structure ℚ] : L.Structure ℚ where
  funMap fn xs := -Structure.funMap fn (fun i => -xs i)
  RelMap r xs := Structure.RelMap r (fun i => -xs i)

theorem dualRatStruct_isTemporal (L : Language.{0, 0}) [L.IsRelational]
    [st : L.Structure ℚ] [htemp : IsTemporalStructure L] :
    @IsTemporalStructure L _ (dualRatStruct L) := by
  let _ : L.Structure ℚ := dualRatStruct L
  refine ⟨fun {k} r => ?_⟩
  have h1 := (isTemporalRelation_iff_orderInvariant
    {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}).mp (htemp.definable_rel r)
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab ha
  change @Structure.RelMap L ℚ st k r (fun i => -b i)
  refine h1 (fun i j => ?_) ha
  simp only [neg_le_neg_iff]; exact hab j i

theorem dualRatStruct_isStructurePolymorphism_iff {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    @IsStructurePolymorphism L ℚ (dualRatStruct L) m f ↔
      @IsStructurePolymorphism L ℚ st m (dualOp f) := by
  rw [@isStructurePolymorphism_iff_forall_rel L _ ℚ (dualRatStruct L),
    @isStructurePolymorphism_iff_forall_rel L _ ℚ st]
  constructor <;> intro h k r
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'; exact h'.mp (h r)
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'; exact h'.mpr (h r)

/-- Order-reversal of a relational structure on `ℚ` leaves `StructureCSP L ℚ` literally equal. -/
theorem structureCSP_dualRatStruct_eq (L : Language.{0, 0}) [st : L.Structure ℚ] :
    @StructureCSP L ℚ (dualRatStruct L) = @StructureCSP L ℚ st := by
  ext F
  simp only [mem_structureCSP_iff]
  constructor <;> rintro ⟨hWF, σ, hσ⟩ <;> refine ⟨hWF, fun v => -σ v, fun c hc => ?_⟩
  · have hs := hσ c hc
    cases hr : c.rel with
    | falsum =>
      exact False.elim ((@constraintHolds_of_rel_falsum L ℚ (dualRatStruct L) _ _ hr).mp hs)
    | eq =>
      obtain ⟨hl, he⟩ := (@constraintHolds_of_rel_eq L ℚ (dualRatStruct L) _ _ hr).mp hs
      rw [@constraintHolds_of_rel_eq L ℚ st _ _ hr]
      exact ⟨hl, by simp [he]⟩
    | rel k r =>
      obtain ⟨hl, hrel⟩ := (@constraintHolds_of_rel_rel L ℚ (dualRatStruct L) _ _ _ _ hr).mp hs
      rw [@constraintHolds_of_rel_rel L ℚ st _ _ _ _ hr]
      exact ⟨hl, hrel⟩
  · have hs := hσ c hc
    cases hr : c.rel with
    | falsum => exact False.elim ((@constraintHolds_of_rel_falsum L ℚ st _ _ hr).mp hs)
    | eq =>
      obtain ⟨hl, he⟩ := (@constraintHolds_of_rel_eq L ℚ st _ _ hr).mp hs
      rw [@constraintHolds_of_rel_eq L ℚ (dualRatStruct L) _ _ hr]
      exact ⟨hl, by simp [he]⟩
    | rel k r =>
      obtain ⟨hl, hrel⟩ := (@constraintHolds_of_rel_rel L ℚ st _ _ _ _ hr).mp hs
      rw [@constraintHolds_of_rel_rel L ℚ (dualRatStruct L) _ _ _ _ hr]
      refine ⟨hl, ?_⟩
      change @Structure.RelMap L ℚ st k r (fun i : Fin k => -(-σ (c.scope[i.1]'(hl ▸ i.2))))
      simpa using hrel

end DualTransport

section MaskHelpers

/-- Look up variable `v` in a Boolean mask `M` indexed by `vs.idxOf v`. -/
@[expose] def maskIn (vs : List ℕ) (M : List Bool) (v : ℕ) : Bool :=
  M.getD (vs.idxOf v) false

@[simp] theorem maskIn_map {vs : List ℕ} (P : ℕ → Bool) {v : ℕ} (hv : v ∈ vs) :
    maskIn vs (vs.map P) v = P v := by
  have hlt : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.mpr hv
  have hlen : vs.idxOf v < (vs.map P).length := by simpa using hlt
  simp only [maskIn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_idxOf hlt]

@[simp] theorem maskIn_map_of_not_mem {vs : List ℕ} (P : ℕ → Bool) {v : ℕ} (hv : v ∉ vs) :
    maskIn vs (vs.map P) v = false := by
  have hge : (vs.map P).length ≤ vs.idxOf v := by
    rw [List.length_map]
    exact Nat.le_of_not_lt (mt List.idxOf_lt_length_iff.mp hv)
  simp only [maskIn, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

theorem maskIn_eq_getElem {vs : List ℕ} {M : List Bool} {v : ℕ}
    (h : vs.idxOf v < M.length) : maskIn vs M v = M[vs.idxOf v] := by
  simp only [maskIn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem map_eq_of_maskIn_eq {vs : List ℕ} {P Q : ℕ → Bool}
    (h : ∀ v ∈ vs, P v = Q v) : vs.map P = vs.map Q :=
  List.map_congr_left h

/-- The finite set of variables in `vs` whose bit in `M` is `true`. -/
@[expose] def maskSet (vs : List ℕ) (M : List Bool) : Finset ℕ :=
  vs.toFinset.filter fun v => maskIn vs M v = true

theorem mem_maskSet_iff {vs : List ℕ} {M : List Bool} {v : ℕ} :
    v ∈ maskSet vs M ↔ v ∈ vs ∧ maskIn vs M v = true := by
  simp [maskSet]

theorem maskSet_card_le (vs : List ℕ) (M : List Bool) :
    (maskSet vs M).card ≤ vs.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le vs)

theorem any_id_eq_true_iff_maskSet_nonempty {vs : List ℕ} {P : ℕ → Bool} :
    (vs.map P).any id = true ↔ (maskSet vs (vs.map P)).Nonempty := by
  simp only [List.any_eq_true, List.mem_map, id_eq, Finset.Nonempty, mem_maskSet_iff]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hp⟩
    exact ⟨v, hv, by rwa [maskIn_map P hv]⟩
  · rintro ⟨v, hv, hm⟩
    rw [maskIn_map P hv] at hm
    exact ⟨true, ⟨v, hv, hm⟩, rfl⟩

/-- Any monotone decreasing map on aligned Boolean masks reaches a fixed point in `vs.length`
iterations. -/
theorem mask_fixed_of_decreasing {vs : List ℕ} (step : List Bool → List Bool)
    (init : List Bool)
    (hinit : ∃ P, init = vs.map P)
    (hmap : ∀ M, ∃ P, step M = vs.map P)
    (hdec : ∀ M, (∃ P, M = vs.map P) → maskSet vs (step M) ⊆ maskSet vs M) :
    step (step^[vs.length] init) = step^[vs.length] init := by
  have hall_map : ∀ j, ∃ P, step^[j] init = vs.map P := fun j => by
    cases j with
    | zero => exact hinit
    | succ j => rw [Function.iterate_succ_apply']; exact hmap _
  by_contra hne
  have hstep_ne : ∀ j ≤ vs.length, step^[j + 1] init ≠ step^[j] init := by
    intro j hj heq
    apply hne
    have hfix : ∀ k, step^[j + k] init = step^[j] init := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
          show step (step^[j] init) = step^[j + 1] init from
            (Function.iterate_succ_apply' step j init).symm]
        exact heq
    have hm := hfix (vs.length - j)
    have hm1 := hfix (vs.length - j + 1)
    rw [Nat.add_sub_of_le hj] at hm
    rw [show j + (vs.length - j + 1) = vs.length + 1 by omega, Function.iterate_succ_apply'] at hm1
    exact hm1.trans hm.symm
  have hcard : ∀ j ≤ vs.length + 1,
      (maskSet vs (step^[j] init)).card + j ≤ (maskSet vs init).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ vs.length := by omega
      have hsub : maskSet vs (step^[j + 1] init) ⊆ maskSet vs (step^[j] init) := by
        rw [Function.iterate_succ_apply']
        exact hdec _ (hall_map j)
      have hne_set : maskSet vs (step^[j + 1] init) ≠ maskSet vs (step^[j] init) := by
        intro heq
        apply hstep_ne j hj'
        obtain ⟨P1, hP1⟩ := hall_map (j + 1)
        obtain ⟨P2, hP2⟩ := hall_map j
        rw [hP1, hP2]
        refine map_eq_of_maskIn_eq fun v hv => ?_
        have hiff : v ∈ maskSet vs (step^[j + 1] init) ↔ v ∈ maskSet vs (step^[j] init) := by
          rw [heq]
        simp only [mem_maskSet_iff, hv, true_and, hP1, hP2, maskIn_map P1 hv,
          maskIn_map P2 hv] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩)
      have ihj := ih (by omega)
      omega
  have hbot := hcard (vs.length + 1) le_rfl
  have htop := maskSet_card_le vs init
  omega

/-- Any monotone increasing map on aligned Boolean masks reaches a fixed point in `vs.length`
iterations. -/
theorem mask_fixed_of_increasing {vs : List ℕ} (step : List Bool → List Bool)
    (init : List Bool)
    (hinit : ∃ P, init = vs.map P)
    (hmap : ∀ M, ∃ P, step M = vs.map P)
    (hinc : ∀ M, (∃ P, M = vs.map P) → maskSet vs M ⊆ maskSet vs (step M)) :
    step (step^[vs.length] init) = step^[vs.length] init := by
  have hall_map : ∀ j, ∃ P, step^[j] init = vs.map P := fun j => by
    cases j with
    | zero => exact hinit
    | succ j => rw [Function.iterate_succ_apply']; exact hmap _
  by_contra hne
  have hstep_ne : ∀ j ≤ vs.length, step^[j + 1] init ≠ step^[j] init := by
    intro j hj heq
    apply hne
    have hfix : ∀ k, step^[j + k] init = step^[j] init := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
          show step (step^[j] init) = step^[j + 1] init from
            (Function.iterate_succ_apply' step j init).symm]
        exact heq
    have hm := hfix (vs.length - j)
    have hm1 := hfix (vs.length - j + 1)
    rw [Nat.add_sub_of_le hj] at hm
    rw [show j + (vs.length - j + 1) = vs.length + 1 by omega, Function.iterate_succ_apply'] at hm1
    exact hm1.trans hm.symm
  have hcard : ∀ j ≤ vs.length + 1,
      (maskSet vs init).card + j ≤ (maskSet vs (step^[j] init)).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ vs.length := by omega
      have hsub : maskSet vs (step^[j] init) ⊆ maskSet vs (step^[j + 1] init) := by
        rw [Function.iterate_succ_apply']
        exact hinc _ (hall_map j)
      have hne_set : maskSet vs (step^[j] init) ≠ maskSet vs (step^[j + 1] init) := by
        intro heq
        apply hstep_ne j hj'
        obtain ⟨P1, hP1⟩ := hall_map (j + 1)
        obtain ⟨P2, hP2⟩ := hall_map j
        rw [hP1, hP2]
        refine map_eq_of_maskIn_eq fun v hv => ?_
        have hiff : v ∈ maskSet vs (step^[j] init) ↔ v ∈ maskSet vs (step^[j + 1] init) := by
          rw [heq]
        simp only [mem_maskSet_iff, hv, true_and, hP1, hP2, maskIn_map P1 hv,
          maskIn_map P2 hv] at hiff
        exact (Bool.eq_iff_iff.mpr hiff).symm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩)
      have ihj := ih (by omega)
      omega
  have hbot := hcard (vs.length + 1) le_rfl
  have htop := maskSet_card_le vs (step^[vs.length + 1] init)
  omega

private theorem computableInPolyTime_allConst {γ : Type} {ι : Type*} {encIn : γ ↪ List Bool}
    (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.bool_and' hl).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_maskIn {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {M : γ → List Bool} {v : γ → ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => maskIn (vs x) (M x) (v x)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput hM (ComputableInPolyTime.idxOfWithInput hvs hv) false

private theorem computableInPolyTime_bitsMapOfList {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {f : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).map (f x)) encIn encBits :=
  (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.mapWithInput hlist hf)

private theorem computableInPolyTime_bitsAnyId {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List Bool} (hM : ComputableInPolyTime M encIn encBits) :
    ComputableInPolyTime (fun x => (M x).any id) encIn encBool := by
  have hL : ComputableInPolyTime M encIn (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hM
  exact ComputableInPolyTime.anyWithInput hL (ComputableInPolyTime.snd encIn encBool)

/-- Given a peeling sequence `A_0 ⊇ A_1 ⊇ ... ⊇ A_m = ∅`, assign each variable `v ∈ vs` the
unique round `t < m` at which `v` leaves `A_t`. -/
theorem exists_peel_rank {vs : List ℕ} (A : ℕ → List Bool)
    (h0 : ∀ v ∈ vs, maskIn vs (A 0) v = true)
    (hdec : ∀ t v, v ∈ vs → maskIn vs (A (t + 1)) v = true → maskIn vs (A t) v = true)
    (hm : ∀ v ∈ vs, maskIn vs (A vs.length) v = false) :
    ∃ rk : ℕ → ℕ,
      (∀ v ∈ vs, rk v < vs.length ∧ maskIn vs (A (rk v)) v = true ∧
        maskIn vs (A (rk v + 1)) v = false) ∧
      (∀ t v, v ∈ vs → (rk v < t ↔ maskIn vs (A t) v = false)) := by
  classical
  have hmono : ∀ {s t v}, v ∈ vs → s ≤ t →
      maskIn vs (A t) v = true → maskIn vs (A s) v = true := by
    intro s t v hv hst
    induction hst with
    | refl => exact id
    | step _ ih => intro h; exact ih (hdec _ v hv h)
  have hex : ∀ v ∈ vs, ∃ t < vs.length,
      maskIn vs (A t) v = true ∧ maskIn vs (A (t + 1)) v = false := by
    intro v hv
    have hP : ∃ n, maskIn vs (A n) v = false := ⟨vs.length, hm v hv⟩
    let k := Nat.find hP
    have hk_false : maskIn vs (A k) v = false := Nat.find_spec hP
    have hk_le : k ≤ vs.length := Nat.find_min' hP (hm v hv)
    have hk_pos : 0 < k := by
      by_contra h0k
      have heq : k = 0 := by omega
      rw [heq] at hk_false
      exact Bool.false_ne_true (hk_false.symm.trans (h0 v hv))
    refine ⟨k - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hk_pos]⟩
    have hnot : maskIn vs (A (k - 1)) v ≠ false := Nat.find_min hP (by omega)
    exact Bool.eq_true_of_not_eq_false hnot
  let rk (v : ℕ) : ℕ := if hv : v ∈ vs then (hex v hv).choose else 0
  refine ⟨rk, fun v hv => by simp only [rk, hv, ↓reduceDIte]; exact (hex v hv).choose_spec,
    fun t v hv => ?_⟩
  have hrk : rk v < vs.length ∧ maskIn vs (A (rk v)) v = true ∧
      maskIn vs (A (rk v + 1)) v = false := by
    simp only [rk, hv, ↓reduceDIte]; exact (hex v hv).choose_spec
  constructor
  · intro hlt
    by_contra hne
    have ht : maskIn vs (A t) v = true := Bool.eq_true_of_not_eq_false hne
    have h1 := hmono hv (Nat.succ_le_of_lt hlt) ht
    exact Bool.false_ne_true (hrk.2.2.symm.trans h1)
  · intro hfalse
    by_contra hge
    have hle : t ≤ rk v := not_lt.mp hge
    have ht := hmono hv hle hrk.2.1
    exact Bool.false_ne_true (hfalse.symm.trans ht)

end MaskHelpers

section OpMinTractable

/-- **Polynomial-time tractability for `opMin`-preserved temporal CSPs.**
If `(L, ℚ)` is a finite-signature temporal structure preserved by `opMin`, then
`StructureCSP L ℚ ∈ P (encCSP enc encNat)`. -/
theorem structureCSP_mem_P_of_opMin (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (hmin : IsStructurePolymorphism L opMin) :
    StructureCSP L ℚ ∈ P (encCSP enc encNat) := by
  classical
  have hcl_ex : ∀ (k : ℕ) (r : L.Relations (k + 1)),
      ∃ cs : List (MinClause (k + 1)),
        {x : Fin (k + 1) → ℚ | Structure.RelMap r x} = {x | ∀ c ∈ cs, c.Eval x} := fun k r =>
    (isPolymorphism_opMin_iff_minClauses _).mp
      ⟨htemp.definable_rel r, (isStructurePolymorphism_iff_forall_rel.mp hmin) r⟩
  choose minClausesOf hminClausesOf using hcl_ex
  let checkStatic (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq => true
    | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
    | .rel (_ + 1) _ => true
  let allows (vs : List ℕ) (active S : List Bool) (v : ℕ)
      (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq =>
      let a := c.scope.getD 0 0
      let b := c.scope.getD 1 0
      (!(a == v) || (!maskIn vs active b || maskIn vs S b)) &&
      (!(b == v) || (!maskIn vs active a || maskIn vs S a))
    | .rel 0 _ => true
    | .rel (k + 1) r =>
      (minClausesOf k r).all fun cl =>
        !(c.scope.getD cl.head.1 0 == v) ||
        (cl.geVars.any fun y =>
          !maskIn vs active (c.scope.getD y.1 0) || maskIn vs S (c.scope.getD y.1 0)) ||
        (cl.gtVars.any fun z => !maskIn vs active (c.scope.getD z.1 0))
  let refineStep (p : CSP (AtomSym L) ℕ × List Bool) (S : List Bool) : List Bool :=
    p.1.vars.map fun v => maskIn p.1.vars S v && p.1.all (allows p.1.vars p.2 S v)
  let freeSet (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
    (refineStep (F, active))^[F.vars.length] active
  let peelStep (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
    let S := freeSet F active
    F.vars.map fun v => maskIn F.vars active v && !maskIn F.vars S v
  let initActive (F : CSP (AtomSym L) ℕ) : List Bool := F.vars.map fun _ => true
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    CSP.validArity atomArity F && F.all checkStatic &&
      !((peelStep F)^[F.vars.length] (initActive F)).any id
  -- Polynomial-time computability of `dec`.
  have hdec_poly : ComputableInPolyTime dec (encCSP enc encNat) encBool := by
    let encF := encCSP enc encNat
    let encC := encConstraint enc encNat
    have hvars := computableInPolyTime_cspVars enc
    have hlen : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.vars.length) encF encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hvars
    have hcheckStatic : ComputableInPolyTime
        (fun F : CSP (AtomSym L) ℕ => F.all checkStatic) encF encBool := by
      refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
      have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encF encC)
      refine (ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym L) (_ : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ) =>
          match s with
          | .falsum => false
          | .eq => true
          | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
          | .rel (_ + 1) _ => true)
        (fun s => by
          cases s with
          | falsum => exact ComputableInPolyTime.const false
          | eq => exact ComputableInPolyTime.const true
          | rel k r =>
            cases k with
            | zero => exact ComputableInPolyTime.const _
            | succ k => exact ComputableInPolyTime.const true)).of_enc_eq fun _ => rfl
    let encFA := encPair encF encBits
    let encFAS := encPair encFA encBits
    let encFASV := encPair encFAS encNat
    have hrefine_poly : ComputableInPolyTime
        (fun q : (CSP (AtomSym L) ℕ × List Bool) × List Bool => refineStep q.1 q.2)
        encFAS encBits := by
      have hF_fas := (ComputableInPolyTime.fst encF encBits).comp
        (ComputableInPolyTime.fst encFA encBits)
      have hA_fas := (ComputableInPolyTime.snd encF encBits).comp
        (ComputableInPolyTime.fst encFA encBits)
      have hS_fas := ComputableInPolyTime.snd encFA encBits
      refine computableInPolyTime_bitsMapOfList (hvars.comp hF_fas) ?_
      have hF_v := hF_fas.comp (ComputableInPolyTime.fst encFAS encNat)
      have hA_v := hA_fas.comp (ComputableInPolyTime.fst encFAS encNat)
      have hS_v := hS_fas.comp (ComputableInPolyTime.fst encFAS encNat)
      have hv_v := ComputableInPolyTime.snd encFAS encNat
      have hvs_v := hvars.comp hF_v
      have hinS := computableInPolyTime_maskIn hvs_v hS_v hv_v
      have hallC : ComputableInPolyTime
          (fun p : ((CSP (AtomSym L) ℕ × List Bool) × List Bool) × ℕ =>
            p.1.1.1.all (allows p.1.1.1.vars p.1.1.2 p.1.2 p.2)) encFASV encBool := by
        refine ComputableInPolyTime.allWithInput hF_v ?_
        have hbase := ComputableInPolyTime.fst encFASV encC
        have hvs_c := hvs_v.comp hbase
        have hA_c := hA_v.comp hbase
        have hS_c := hS_v.comp hbase
        have hv_c := hv_v.comp hbase
        have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encFASV encC)
        have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encFASV encC)
        have hget (i : ℕ) := ComputableInPolyTime.listGetDWithInput hsc
          (ComputableInPolyTime.const i) 0
        have hinA (i : ℕ) := computableInPolyTime_maskIn hvs_c hA_c (hget i)
        have hinSc (i : ℕ) := computableInPolyTime_maskIn hvs_c hS_c (hget i)
        refine (ComputableInPolyTime.finite_cases (output := encBool) htag
          (branch := fun (s : AtomSym L)
            (q : (((CSP (AtomSym L) ℕ × List Bool) × List Bool) × ℕ) ×
              Constraint (AtomSym L) ℕ) =>
            match s with
            | .falsum => false
            | .eq =>
              let a := q.2.scope.getD 0 0
              let b := q.2.scope.getD 1 0
              (!(a == q.1.2) || (!maskIn q.1.1.1.1.vars q.1.1.1.2 b ||
                  maskIn q.1.1.1.1.vars q.1.1.2 b)) &&
              (!(b == q.1.2) || (!maskIn q.1.1.1.1.vars q.1.1.1.2 a ||
                  maskIn q.1.1.1.1.vars q.1.1.2 a))
            | .rel 0 _ => true
            | .rel (k + 1) r =>
              (minClausesOf k r).all fun cl =>
                !(q.2.scope.getD cl.head.1 0 == q.1.2) ||
                (cl.geVars.any fun y =>
                  !maskIn q.1.1.1.1.vars q.1.1.1.2 (q.2.scope.getD y.1 0) ||
                    maskIn q.1.1.1.1.vars q.1.1.2 (q.2.scope.getD y.1 0)) ||
                (cl.gtVars.any fun z =>
                  !maskIn q.1.1.1.1.vars q.1.1.1.2 (q.2.scope.getD z.1 0)))
          (fun s => by
            cases s with
            | falsum => exact ComputableInPolyTime.const false
            | eq =>
              have h1 := (ComputableInPolyTime.bool_not.comp
                (ComputableInPolyTime.beq (hget 0) hv_c)).bool_or'
                ((ComputableInPolyTime.bool_not.comp (hinA 1)).bool_or' (hinSc 1))
              have h2 := (ComputableInPolyTime.bool_not.comp
                (ComputableInPolyTime.beq (hget 1) hv_c)).bool_or'
                ((ComputableInPolyTime.bool_not.comp (hinA 0)).bool_or' (hinSc 0))
              exact h1.bool_and' h2
            | rel k r =>
              cases k with
              | zero => exact ComputableInPolyTime.const true
              | succ k =>
                refine computableInPolyTime_allConst (minClausesOf k r) fun cl _ => ?_
                have hhd := ComputableInPolyTime.bool_not.comp
                  (ComputableInPolyTime.beq (hget cl.head.1) hv_c)
                have hge := ComputableInPolyTime.anyConst cl.geVars fun y _ =>
                  (ComputableInPolyTime.bool_not.comp (hinA y.1)).bool_or' (hinSc y.1)
                have hgt := ComputableInPolyTime.anyConst cl.gtVars fun z _ =>
                  ComputableInPolyTime.bool_not.comp (hinA z.1)
                exact (hhd.bool_or' hge).bool_or' hgt)).of_enc_eq fun _ => rfl
      exact hinS.bool_and' hallC
    have hfree_poly : ComputableInPolyTime
        (fun p : CSP (AtomSym L) ℕ × List Bool => freeSet p.1 p.2) encFA encBits := by
      have hcnt := hlen.comp (ComputableInPolyTime.fst encF encBits)
      have hinit := ComputableInPolyTime.snd encF encBits
      have hgrowth_poly : PolyBounded (fun p : CSP (AtomSym L) ℕ × List Bool => (encFA p).length)
          (fun p => p.1.vars.length) :=
        .mono .self fun p =>
          (length_cspVars_le_length_encCSP enc p.1).trans (by
            simp only [encFA, encF, length_encPair]; omega)
      exact ComputableInPolyTime.iterateWithInput_of_bounded_growth hcnt hinit hrefine_poly
        ⟨hgrowth_poly, fun p S => by
          change (refineStep p S).length ≤ S.length + p.1.vars.length
          simp only [refineStep, List.length_map]; omega⟩
    have hpeel_poly : ComputableInPolyTime
        (fun p : CSP (AtomSym L) ℕ × List Bool => peelStep p.1 p.2) encFA encBits := by
      have hF_fa := ComputableInPolyTime.fst encF encBits
      have hA_fa := ComputableInPolyTime.snd encF encBits
      refine computableInPolyTime_bitsMapOfList (hvars.comp hF_fa) ?_
      have hbase := ComputableInPolyTime.fst encFA encNat
      have hv := ComputableInPolyTime.snd encFA encNat
      have hvs := hvars.comp (hF_fa.comp hbase)
      have hinA := computableInPolyTime_maskIn hvs (hA_fa.comp hbase) hv
      have hinS := computableInPolyTime_maskIn hvs (hfree_poly.comp hbase) hv
      exact hinA.bool_and' (ComputableInPolyTime.bool_not.comp hinS)
    have hinit_poly : ComputableInPolyTime initActive encF encBits :=
      computableInPolyTime_bitsMapOfList hvars
        (ComputableInPolyTime.const (encIn := encPair encF encNat) true)
    have hfinal_poly : ComputableInPolyTime
        (fun F : CSP (AtomSym L) ℕ => (peelStep F)^[F.vars.length] (initActive F)) encF encBits :=
      ComputableInPolyTime.iterateWithInput_of_bounded_growth hlen hinit_poly hpeel_poly
        ⟨.mono .self (length_cspVars_le_length_encCSP enc), fun F A => by
          change (peelStep F A).length ≤ A.length + F.vars.length
          simp only [peelStep, List.length_map]; omega⟩
    exact ((CSP.computableInPolyTime_validArity enc atomArity).bool_and' hcheckStatic).bool_and'
      (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitsAnyId hfinal_poly))
  -- Correctness of `dec`.
  refine ⟨dec, hdec_poly, fun F => Iff.symm ?_⟩
  simp only [dec, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    CSP.validArity_eq_true_iff]
  let A (t : ℕ) : List Bool := (peelStep F)^[t] (initActive F)
  have hA_map : ∀ t, ∃ P, A t = F.vars.map P := fun t => by
    cases t with
    | zero => exact ⟨fun _ => true, rfl⟩
    | succ t =>
      rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _]
      exact ⟨_, rfl⟩
  have hS_fixed : ∀ t, refineStep (F, A t) (freeSet F (A t)) = freeSet F (A t) := fun t => by
    refine mask_fixed_of_decreasing (refineStep (F, A t)) (A t) (hA_map t) (fun _ => ⟨_, rfl⟩) ?_
    intro M ⟨PM, hM⟩ v hv
    rw [mem_maskSet_iff] at hv ⊢
    rcases hv with ⟨hvF, hstep⟩
    rw [maskIn_map _ hvF, Bool.and_eq_true] at hstep
    exact ⟨hvF, hstep.1⟩
  have hS_sub : ∀ t v, v ∈ F.vars → maskIn F.vars (freeSet F (A t)) v = true →
      maskIn F.vars (A t) v = true := by
    intro t v hv
    suffices ∀ j, maskIn F.vars ((refineStep (F, A t))^[j] (A t)) v = true →
        maskIn F.vars (A t) v = true from this F.vars.length
    intro j
    induction j with
    | zero => exact id
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rw [maskIn_map _ hv, Bool.and_eq_true] at h
      exact ih h.1
  constructor
  · rintro ⟨⟨hWF, hstat⟩, hdone⟩
    refine ⟨hWF, ?_⟩
    have hm_false : ∀ v ∈ F.vars, maskIn F.vars (A F.vars.length) v = false := by
      intro v hv
      obtain ⟨P, hP⟩ := hA_map F.vars.length
      by_contra hne
      have htrue : maskIn F.vars (A F.vars.length) v = true := Bool.eq_true_of_not_eq_false hne
      have hany : (A F.vars.length).any id = true := by
        rw [hP, any_id_eq_true_iff_maskSet_nonempty]
        exact ⟨v, mem_maskSet_iff.mpr ⟨hv, hP ▸ htrue⟩⟩
      exact Bool.false_ne_true (hdone.symm.trans hany)
    obtain ⟨rk, hrk_spec, hrk_lt⟩ := exists_peel_rank A
      (fun v hv => maskIn_map (fun _ => true) hv)
      (fun t v hv h => by
        rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _,
          maskIn_map _ hv, Bool.and_eq_true] at h
        exact h.1)
      hm_false
    refine ⟨fun v => (rk v : ℚ), fun c hc => ?_⟩
    have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
      List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
    have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hmem_S : ∀ v ∈ F.vars, maskIn F.vars (freeSet F (A (rk v))) v = true := by
      intro v hv
      obtain ⟨_, hAt, hAt1⟩ := hrk_spec v hv
      rw [show A (rk v + 1) = peelStep F (A (rk v)) from Function.iterate_succ_apply' _ _ _,
        maskIn_map _ hv, hAt, Bool.true_and, Bool.not_eq_false'] at hAt1
      exact hAt1
    have hallows : ∀ v ∈ F.vars, allows F.vars (A (rk v)) (freeSet F (A (rk v))) v c = true := by
      intro v hv
      have hS := hmem_S v hv
      rw [← hS_fixed (rk v), maskIn_map _ hv, Bool.and_eq_true, List.all_eq_true] at hS
      exact hS.2 c hc
    have hle_of_allow : ∀ {u w : ℕ}, u ∈ F.vars → w ∈ F.vars →
        (!maskIn F.vars (A (rk u)) w || maskIn F.vars (freeSet F (A (rk u))) w) = true →
        (rk w : ℚ) ≤ (rk u : ℚ) := by
      intro u w _ hw h
      rw [Nat.cast_le]
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with hnotA | hS
      · exact Nat.le_of_lt ((hrk_lt (rk u) w hw).mpr hnotA)
      · have hAw := hS_sub (rk u) w hw hS
        have hnotlt : ¬(rk w < rk u) := fun hlt =>
          Bool.false_ne_true (((hrk_lt (rk u) w hw).mp hlt).symm.trans hAw)
        have hAw1 : maskIn F.vars (A (rk u + 1)) w = false := by
          rw [show A (rk u + 1) = peelStep F (A (rk u)) from Function.iterate_succ_apply' _ _ _,
            maskIn_map _ hw, hS, Bool.not_true, Bool.and_false]
        have hlt1 : rk w < rk u + 1 := (hrk_lt (rk u + 1) w hw).mpr hAw1
        omega
    cases hr : c.rel with
    | falsum =>
      have hst := hstat c hc
      simp [checkStatic, hr] at hst
    | eq =>
      have hlen : c.scope.length = 2 := by simpa [hr] using hWF c hc
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hv0 := hsc_mem 0 h0
      have hv1 := hsc_mem 1 h1
      rw [constraintHolds_of_rel_eq hr]
      refine ⟨hlen, le_antisymm ?_ ?_⟩
      · have ha1 := hallows _ hv1
        simp only [allows, hr, hgetD 0 h0, hgetD 1 h1, beq_self_eq_true, Bool.not_true,
          Bool.false_or, Bool.and_eq_true] at ha1
        exact hle_of_allow hv1 hv0 ha1.2
      · have ha0 := hallows _ hv0
        simp only [allows, hr, hgetD 0 h0, hgetD 1 h1, beq_self_eq_true, Bool.not_true,
          Bool.false_or, Bool.and_eq_true] at ha0
        exact hle_of_allow hv0 hv1 ha0.1
    | rel k r =>
      have hlen : c.scope.length = k := by simpa [hr] using hWF c hc
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen, ?_⟩
      cases k with
      | zero =>
        have hst := hstat c hc
        simp only [checkStatic, hr, decide_eq_true_eq] at hst
        have heq : (fun i : Fin 0 => (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ)) = Fin.elim0 := by
          ext i; exact Fin.elim0 i
        exact heq ▸ hst
      | succ k =>
        change (fun i : Fin (k + 1) => (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ)) ∈
          {x | Structure.RelMap r x}
        rw [hminClausesOf k r]
        intro cl hcl
        let x := c.scope[cl.head.1]'(hlen.symm ▸ cl.head.2)
        have hvx : x ∈ F.vars := hsc_mem cl.head.1 (hlen.symm ▸ cl.head.2)
        have hax := hallows x hvx
        simp only [allows, hr, List.all_eq_true] at hax
        have hcl_ok := hax cl hcl
        rw [hgetD cl.head.1 (hlen.symm ▸ cl.head.2)] at hcl_ok
        simp only [x, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          List.any_eq_true] at hcl_ok
        rcases hcl_ok with ⟨y, hy, hyok⟩ | ⟨z, hz, hzok⟩
        · rw [hgetD y.1 (hlen.symm ▸ y.2)] at hyok
          exact Or.inl ⟨y, hy,
            hle_of_allow hvx (hsc_mem y.1 (hlen.symm ▸ y.2)) ((Bool.or_eq_true _ _).mpr hyok)⟩
        · rw [hgetD z.1 (hlen.symm ▸ z.2), Bool.not_eq_true'] at hzok
          refine Or.inr ⟨z, hz, ?_⟩
          rw [Nat.cast_lt]
          exact (hrk_lt (rk x) _ (hsc_mem z.1 (hlen.symm ▸ z.2))).mpr hzok
  · rintro ⟨hWF, σ, hσ⟩
    refine ⟨⟨hWF, fun c hc => ?_⟩, ?_⟩
    · have hsat := hσ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
      | eq => simp [checkStatic, hr]
      | rel k r =>
        cases k with
        | zero =>
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          have heq : (fun i : Fin 0 => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) = Fin.elim0 := by
            ext i; exact Fin.elim0 i
          simp only [checkStatic, hr, decide_eq_true_eq]
          exact heq ▸ hrel
        | succ k => simp [checkStatic, hr]
    · -- Completeness: on every active set `A t`, `argmin_{A t}(σ) ⊆ freeSet F (A t)`.
      have hargmin_sub : ∀ (t : ℕ) (v₀ : ℕ), v₀ ∈ maskSet F.vars (A t) →
          (∀ w ∈ maskSet F.vars (A t), σ v₀ ≤ σ w) →
          ∀ j, ∀ x ∈ maskSet F.vars (A t), σ x = σ v₀ →
            maskIn F.vars ((refineStep (F, A t))^[j] (A t)) x = true := by
        intro t v₀ hv₀ hmin_v₀ j
        induction j with
        | zero =>
          intro x hx _; exact (mem_maskSet_iff.mp hx).2
        | succ j ih =>
          intro x hx hσx
          rw [Function.iterate_succ_apply', maskIn_map _ (mem_maskSet_iff.mp hx).1,
            Bool.and_eq_true, List.all_eq_true]
          refine ⟨ih x hx hσx, fun c hc => ?_⟩
          have hsat := hσ c hc
          have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi :=
            fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
            List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
          have hle_good : ∀ y ∈ F.vars, σ y ≤ σ x →
              (!maskIn F.vars (A t) y ||
                maskIn F.vars ((refineStep (F, A t))^[j] (A t)) y) = true := by
            intro y hy hle
            by_cases hAy : maskIn F.vars (A t) y = true
            · have hy_set : y ∈ maskSet F.vars (A t) := mem_maskSet_iff.mpr ⟨hy, hAy⟩
              have hge : σ v₀ ≤ σ y := hmin_v₀ y hy_set
              have heq : σ y = σ v₀ := le_antisymm (hle.trans hσx.le) hge
              simp [ih y hy_set heq]
            · simp [Bool.eq_false_iff.mpr hAy]
          have hlt_good : ∀ z ∈ F.vars, σ z < σ x → (!maskIn F.vars (A t) z) = true := by
            intro z hz hlt
            by_cases hAz : maskIn F.vars (A t) z = true
            · have hge : σ v₀ ≤ σ z := hmin_v₀ z (mem_maskSet_iff.mpr ⟨hz, hAz⟩)
              linarith
            · simp [Bool.eq_false_iff.mpr hAz]
          cases hr : c.rel with
          | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
          | eq =>
            obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
            have h0 : 0 < c.scope.length := by omega
            have h1 : 1 < c.scope.length := by omega
            simp only [allows, hr, hgetD 0 h0, hgetD 1 h1, Bool.and_eq_true]
            constructor
            · by_cases hax : c.scope[0]'h0 = x
              · simp only [hax, beq_self_eq_true, Bool.not_true, Bool.false_or]
                exact hle_good _ (hsc_mem 1 h1) (by rw [← heq, hax])
              · simp [hax]
            · by_cases hbx : c.scope[1]'h1 = x
              · simp only [hbx, beq_self_eq_true, Bool.not_true, Bool.false_or]
                exact hle_good _ (hsc_mem 0 h0) (by rw [heq, hbx])
              · simp [hbx]
          | rel k r =>
            cases k with
            | zero => simp [allows, hr]
            | succ k =>
              obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
              have hrel' : (fun i : Fin (k + 1) => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈
                  {a | ∀ cl ∈ minClausesOf k r, cl.Eval a} := by
                rw [← hminClausesOf k r]; exact hrel
              simp only [allows, hr, List.all_eq_true]
              intro cl hcl
              rw [hgetD cl.head.1 (hlen.symm ▸ cl.head.2)]
              by_cases hhd : c.scope[cl.head.1]'(hlen.symm ▸ cl.head.2) = x
              · simp only [hhd, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
                  List.any_eq_true]
                rcases hrel' cl hcl with ⟨y, hy, hle⟩ | ⟨z, hz, hlt⟩
                · left; refine ⟨y, hy, ?_⟩
                  rw [hgetD y.1 (hlen.symm ▸ y.2)]
                  exact (Bool.or_eq_true _ _).mp (hle_good _ (hsc_mem y.1 (hlen.symm ▸ y.2))
                    (hhd ▸ hle))
                · right; refine ⟨z, hz, ?_⟩
                  rw [hgetD z.1 (hlen.symm ▸ z.2)]
                  exact hlt_good _ (hsc_mem z.1 (hlen.symm ▸ z.2)) (hhd ▸ hlt)
              · simp [hhd]
      have hcard_dec : ∀ t, (maskSet F.vars (A t)).card + t ≤ F.vars.length ∨
          maskSet F.vars (A t) = ∅ := by
        intro t
        induction t with
        | zero => left; simpa using maskSet_card_le F.vars (A 0)
        | succ t ih =>
          have hsub : maskSet F.vars (A (t + 1)) ⊆ maskSet F.vars (A t) := fun v hv => by
            rw [mem_maskSet_iff] at hv ⊢
            rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _,
              maskIn_map _ hv.1, Bool.and_eq_true] at hv
            exact ⟨hv.1, hv.2.1⟩
          rcases ih with hle | hemp
          · by_cases hne : (maskSet F.vars (A t)).Nonempty
            · obtain ⟨v₀, hv₀, hmin_v₀⟩ := Finset.exists_min_image (maskSet F.vars (A t)) σ hne
              have hv₀_S : maskIn F.vars (freeSet F (A t)) v₀ = true :=
                hargmin_sub t v₀ hv₀ hmin_v₀ F.vars.length v₀ hv₀ rfl
              have hv₀_not : v₀ ∉ maskSet F.vars (A (t + 1)) := by
                intro hmem
                have h2 := (mem_maskSet_iff.mp hmem).2
                rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _,
                  maskIn_map _ (mem_maskSet_iff.mp hv₀).1, hv₀_S, Bool.not_true,
                  Bool.and_false] at h2
                exact Bool.false_ne_true h2
              have hlt : (maskSet F.vars (A (t + 1))).card < (maskSet F.vars (A t)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hsub, fun heq => hv₀_not (heq ▸ hv₀)⟩)
              left; omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              right; exact Finset.subset_empty.mp (hne ▸ hsub)
          · right; exact Finset.subset_empty.mp (hemp ▸ hsub)
      have hemp_m : maskSet F.vars (A F.vars.length) = ∅ := by
        rcases hcard_dec F.vars.length with hle | hemp
        · exact Finset.card_eq_zero.mp (by omega)
        · exact hemp
      obtain ⟨P, hP⟩ := hA_map F.vars.length
      rw [Bool.eq_false_iff]
      intro hany
      change (A F.vars.length).any id = true at hany
      rw [hP, any_id_eq_true_iff_maskSet_nonempty, ← hP, hemp_m] at hany
      exact Finset.not_nonempty_empty hany

end OpMinTractable

end PaperLib.CSP
