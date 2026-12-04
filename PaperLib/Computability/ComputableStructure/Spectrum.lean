module

public import PaperLib.Computability.ComputableStructure.Basic
public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Computability.TuringDegree.PostHierarchy

import PaperLib.Computability.Halting.Completeness
import Mathlib.Computability.Halting
import TauCeti.Computability.RecursiveIn

/-!
# Degree Spectra, Iterated Jump Spectra, and Index Sets

This module develops degree spectra, iterated jump spectra, and index sets of computable
presentations for countable first-order structures over computable languages
`ComputableLanguage L`, building on `PaperLib.Computability.ComputableStructure.Basic` and
`PaperLib.Computability.TuringDegree`:

- **Iterated jump on total Turing degrees**: `TuringDegree.IsTotal.iterateJump`, monotonicity,
  unfolding, and congruence laws.
- **Degree spectra and iterated jump spectra**: `degreeSpectrum L M` (degrees of atomic diagrams
  over computable subsets of `ℕ`, coinciding with `univDegreeSpectrum L M` on domain `ℕ` whenever
  `M` is infinite), `IsComputablyPresentable L M` (`⊥ ∈ degreeSpectrum L M`),
  `nthJumpDegreeSpectrum`, and `jumpDegreeSpectrum`; isomorphism invariance and exact benchmark
  spectra (`Language.empty` has spectrum `{⊥}`, while `(ℕ, ≤)` realizes every total degree).
- **Index sets of computable presentations**: `structureCodes L` and `indexSet L M` via
  `Denumerable.ofNat Nat.Partrec.Code`, isomorphism invariance, nonemptiness iff computably
  presentable, and pairwise disjointness for non-isomorphic structures.

## Main declarations

- `TuringDegree.IsTotal.iterateJump`: `n`-th Turing jump on total Turing degrees.
- `FirstOrder.Language.degreeSpectrum`, `FirstOrder.Language.IsComputablyPresentable`,
  `FirstOrder.Language.univDegreeSpectrum`,
  `FirstOrder.Language.degreeSpectrum_eq_univDegreeSpectrum_of_infinite`,
  `FirstOrder.Language.nthJumpDegreeSpectrum`, `FirstOrder.Language.jumpDegreeSpectrum`,
  `FirstOrder.Language.degreeSpectrum_empty_eq_singleton_bot`,
  `FirstOrder.Language.degreeSpectrum_order_nat`.
- `FirstOrder.Language.structureCodes`, `FirstOrder.Language.indexSet`,
  `FirstOrder.Language.mem_indexSet_iff_exists_computableCopy`,
  `FirstOrder.Language.indexSet_nonempty_iff`,
  `FirstOrder.Language.disjoint_indexSet_of_not_nonempty_equiv`.
-/

@[expose] public section

open scoped Computability

namespace TuringDegree

/-! ### Iterated Jump on Total Turing Degrees -/

/-- The `n`-th Turing jump on a total Turing degree `d` (`hd : d.IsTotal`), mapping `ofSet Z`
to `ofSet (Set.jump^[n] Z)`. -/
noncomputable def IsTotal.iterateJump {d : TuringDegree} (hd : d.IsTotal) (n : ℕ) :
    TuringDegree :=
  ofSet (Set.jump^[n] (isTotal_iff.mp hd).choose)

theorem IsTotal.iterateJump_def {d : TuringDegree} (hd : d.IsTotal) (n : ℕ) :
    hd.iterateJump n = ofSet (Set.jump^[n] (isTotal_iff.mp hd).choose) := rfl

theorem IsTotal.iterateJump_eq_ofSet {d : TuringDegree} (hd : d.IsTotal) {Z : Set ℕ}
    (hZ : ofSet Z = d) (n : ℕ) : hd.iterateJump n = ofSet (Set.jump^[n] Z) := by
  have heq : ofSet (isTotal_iff.mp hd).choose = ofSet Z :=
    (isTotal_iff.mp hd).choose_spec.trans hZ.symm
  exact ofSet_eq_ofSet_iff.mpr
    (Set.turingEquivalent_iterate_jump_iterate_jump (ofSet_eq_ofSet_iff.mp heq) n)

@[simp, grind =]
theorem isTotal_ofSet_iterateJump (Z : Set ℕ) (n : ℕ) :
    (isTotal_ofSet Z).iterateJump n = ofSet (Set.jump^[n] Z) :=
  (isTotal_ofSet Z).iterateJump_eq_ofSet rfl n

@[simp, grind =]
theorem IsTotal.iterateJump_zero {d : TuringDegree} (hd : d.IsTotal) : hd.iterateJump 0 = d := by
  simp [IsTotal.iterateJump_def, (isTotal_iff.mp hd).choose_spec]

theorem IsTotal.isTotal_iterateJump {d : TuringDegree} (hd : d.IsTotal) (n : ℕ) :
    (hd.iterateJump n).IsTotal := isTotal_ofSet _

@[simp, grind =]
theorem IsTotal.iterateJump_one {d : TuringDegree} (hd : d.IsTotal) :
    hd.iterateJump 1 = hd.jump := by
  simp [IsTotal.iterateJump_def, IsTotal.jump_def]

theorem IsTotal.iterateJump_succ {d : TuringDegree} (hd : d.IsTotal) (n : ℕ) :
    hd.iterateJump (n + 1) = (hd.isTotal_iterateJump n).jump := by
  rw [IsTotal.iterateJump_def, Function.iterate_succ_apply',
    (hd.isTotal_iterateJump n).jump_eq_ofSet_jump rfl]

theorem IsTotal.iterateJump_mono {d₁ d₂ : TuringDegree} (hd₁ : d₁.IsTotal) (hd₂ : d₂.IsTotal)
    (hle : d₁ ≤ d₂) (n : ℕ) : hd₁.iterateJump n ≤ hd₂.iterateJump n := by
  have hle' : ofSet (isTotal_iff.mp hd₁).choose ≤ ofSet (isTotal_iff.mp hd₂).choose := by
    rwa [(isTotal_iff.mp hd₁).choose_spec, (isTotal_iff.mp hd₂).choose_spec]
  exact ofSet_le_ofSet_iff.mpr
    (Set.turingReducible_iterate_jump_iterate_jump (ofSet_le_ofSet_iff.mp hle') n)

theorem IsTotal.le_iterateJump {d : TuringDegree} (hd : d.IsTotal) (n : ℕ) :
    d ≤ hd.iterateJump n := by
  conv_lhs => rw [← (isTotal_iff.mp hd).choose_spec]
  rw [IsTotal.iterateJump_eq_ofSet hd (isTotal_iff.mp hd).choose_spec, ofSet_le_ofSet_iff]
  simpa using (Set.turingReducible_iterate_jump_iff (isTotal_iff.mp hd).choose).mpr (Nat.zero_le n)

theorem ofSet_iterate_jump_empty_le_iterateJump {d : TuringDegree} (hd : d.IsTotal) (n : ℕ) :
    ofSet (Set.jump^[n] ∅) ≤ hd.iterateJump n := by
  simpa only [isTotal_ofSet_iterateJump] using (isTotal_ofSet (∅ : Set ℕ)).iterateJump_mono hd
    (by simp) n

end TuringDegree

namespace FirstOrder.Language

open FirstOrder

/-! ### Private Computability Utilities -/

section Helpers

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computable_of_mem_or_const {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) {f g : α → β}
    (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ by classical exact if p a then f a else g a := by
  classical
  exact (Computable.cond hp.decide hf hg).of_eq fun a ↦ by by_cases ha : p a <;> simp [ha]

private lemma exists_gt_of_infinite {U : Set ℕ} (hInf : U.Infinite) (a : ℕ) :
    ∃ m, m ∈ U ∧ a < m := by
  obtain ⟨m, hmU, hmR⟩ := hInf.exists_notMem_finset (Finset.range (a + 1))
  exact ⟨m, hmU, Nat.lt_of_not_le fun hle ↦ hmR (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))⟩

private noncomputable def enumInf (U : Set ℕ) (hInf : U.Infinite) : ℕ → ℕ :=
  let e0 : ℕ := by classical exact Nat.find hInf.nonempty
  let step : ℕ → ℕ := fun a ↦ by classical exact Nat.find (exists_gt_of_infinite hInf a)
  fun n ↦ step^[n] e0

private lemma computable_enumInf {U : Set ℕ} (hU : ComputablePred (· ∈ U)) (hInf : U.Infinite) :
    Computable (enumInf U hInf) := by
  classical
  have he0 : Computable (fun _ : ℕ ↦ Nat.find hInf.nonempty) :=
    Computable.const (Nat.find hInf.nonempty)
  have hlt : ComputablePred fun p : ℕ × ℕ ↦ p.1 < p.2 :=
    (Primrec.nat_lt.decide.to_comp.computablePred_eq (Computable.const true)).of_eq fun p ↦ by
      simp
  have hstep : Computable fun a : ℕ ↦ Nat.find (exists_gt_of_infinite hInf a) :=
    Computable.find
      ((computablePred_and (computablePred_comp hU Computable.snd) hlt).of_eq fun _ ↦ by
        simp [and_comm])
      (exists_gt_of_infinite hInf)
  refine (Computable.nat_rec Computable.id he0
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => simp [enumInf]
  | succ k ih =>
    dsimp only [enumInf] at ih ⊢
    rw [Function.iterate_succ_apply', ← ih]; rfl

private lemma enumInf_mem {U : Set ℕ} (hInf : U.Infinite) (n : ℕ) : enumInf U hInf n ∈ U := by
  classical
  induction n with
  | zero => exact Nat.find_spec hInf.nonempty
  | succ _ _ =>
    dsimp only [enumInf]; rw [Function.iterate_succ_apply']
    exact (Nat.find_spec (exists_gt_of_infinite hInf _)).1

private lemma strictMono_enumInf {U : Set ℕ} (hInf : U.Infinite) :
    StrictMono (enumInf U hInf) := by
  classical
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [enumInf]; rw [Function.iterate_succ_apply']
  exact (Nat.find_spec (exists_gt_of_infinite hInf _)).2

private lemma enumInf_surjOn {U : Set ℕ} (hInf : U.Infinite) :
    Set.range (enumInf U hInf) = U := by
  classical
  ext u; constructor
  · rintro ⟨n, rfl⟩; exact enumInf_mem hInf n
  · intro hu
    have hge : ∀ k, k ≤ enumInf U hInf k := (strictMono_enumInf hInf).id_le
    have hex : ∃ k, u ≤ enumInf U hInf k := ⟨u + 1, le_trans (Nat.le_succ u) (hge (u + 1))⟩
    let n : ℕ := Nat.find hex
    have hn : u ≤ enumInf U hInf n := Nat.find_spec hex
    cases hnc : n with
    | zero =>
      have h0 : enumInf U hInf 0 ≤ u := Nat.find_min' hInf.nonempty hu
      exact ⟨0, le_antisymm h0 (hnc ▸ hn)⟩
    | succ m =>
      have hlt : enumInf U hInf m < u :=
        lt_of_not_ge (Nat.find_min hex (show m < Nat.find hex by dsimp only [n] at hnc; omega))
      have hle : enumInf U hInf (m + 1) ≤ u := by
        dsimp only [enumInf]; rw [Function.iterate_succ_apply']
        exact Nat.find_min' (exists_gt_of_infinite hInf _) ⟨hu, hlt⟩
      exact ⟨m + 1, le_antisymm hle (hnc ▸ hn)⟩

private noncomputable def enumInfEquiv {U : Set ℕ} (hInf : U.Infinite) : ℕ ≃ U where
  toFun n := ⟨enumInf U hInf n, enumInf_mem hInf n⟩
  invFun u := by
    classical
    have hex : ∃ n, enumInf U hInf n = u.1 := (enumInf_surjOn hInf).symm.subset u.2
    exact Nat.find hex
  left_inv n := by
    classical
    exact (strictMono_enumInf hInf).injective
      (Nat.find_spec (show ∃ m, enumInf U hInf m = enumInf U hInf n from ⟨n, rfl⟩))
  right_inv u := by
    classical
    have hex : ∃ m, enumInf U hInf m = u.1 := (enumInf_surjOn hInf).symm.subset u.2
    exact Subtype.ext (Nat.find_spec hex)

private lemma computable_enumInfEquiv_inv {U : Set ℕ} (hU : ComputablePred (· ∈ U))
    (hInf : U.Infinite) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ u : U, g u.1 = (enumInfEquiv hInf).symm u := by
  classical
  let e := enumInf U hInf
  have he := computable_enumInf hU hInf
  let P : ℕ → ℕ → Prop := fun x n ↦ x ∈ U → e n = x
  have hP : ComputablePred fun q : ℕ × ℕ ↦ P q.1 q.2 :=
    (computablePred_or (computablePred_comp hU.not Computable.fst)
      ((he.comp Computable.snd).computablePred_eq Computable.fst)).of_eq
      fun q ↦ by simp [P, e, imp_iff_not_or]
  have hEx : ∀ x : ℕ, ∃ n, P x n := fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := (enumInf_surjOn hInf).symm.subset hx
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  refine ⟨fun x ↦ Nat.find (hEx x), Computable.find hP hEx, fun u ↦ ?_⟩
  have hspec := Nat.find_spec (hEx u.1) u.2
  have hex : ∃ m, enumInf U hInf m = u.1 := (enumInf_surjOn hInf).symm.subset u.2
  exact (strictMono_enumInf hInf).injective (hspec.trans (Nat.find_spec hex).symm)

private def mapAtomCode0 (U : Set ℕ) [DecidablePred (· ∈ U)] (f : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c.unpair.2.unpair.1 ∈ U ∧ c.unpair.2.unpair.2 ∈ U then
    eqAtomCode (f c.unpair.2.unpair.1) (f c.unpair.2.unpair.2)
  else Nat.pair 3 0

private noncomputable def mapAtomCode1 (U : Set ℕ) (f : ℕ → ℕ) (c : ℕ) : ℕ := by
  classical
  let args := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2
  exact if ∀ a ∈ args, a ∈ U then
    relAtomCode c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 (args.map f)
  else Nat.pair 3 0

private noncomputable def mapAtomCode2 (U : Set ℕ) (f : ℕ → ℕ) (c : ℕ) : ℕ := by
  classical
  let b := c.unpair.2
  let args := Denumerable.ofNat (List ℕ) b.unpair.2.unpair.2.unpair.1
  exact if (∀ a ∈ args, a ∈ U) ∧ b.unpair.2.unpair.2.unpair.2 ∈ U then
    funAtomCode b.unpair.1 b.unpair.2.unpair.1 (args.map f) (f b.unpair.2.unpair.2.unpair.2)
  else Nat.pair 3 0

private noncomputable def mapAtomCode (U : Set ℕ) [DecidablePred (· ∈ U)] (f : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c.unpair.1 = 0 then mapAtomCode0 U f c
  else if c.unpair.1 = 1 then mapAtomCode1 U f c
  else if c.unpair.1 = 2 then mapAtomCode2 U f c
  else Nat.pair 3 0

private lemma computable_mapAtomCode0 {U : Set ℕ} [DecidablePred (· ∈ U)]
    (hU : ComputablePred (· ∈ U)) {f : ℕ → ℕ} (hf : Computable f) :
    Computable (mapAtomCode0 U f) := by
  let body := fun c : ℕ ↦ c.unpair.2
  have hbody : Computable body := Computable.snd.comp Computable.unpair
  have hc0 : Computable fun c : ℕ ↦ eqAtomCode (f (body c).unpair.1) (f (body c).unpair.2) :=
    primrec₂_eqAtomCode.to_comp.comp
      (hf.comp (Computable.fst.comp (Computable.unpair.comp hbody)))
      (hf.comp (Computable.snd.comp (Computable.unpair.comp hbody)))
  have hp0 : Computable fun c : ℕ ↦ decide ((body c).unpair.1 ∈ U ∧ (body c).unpair.2 ∈ U) :=
    (Primrec.and.to_comp.comp
      (hU.decide.comp (Computable.fst.comp (Computable.unpair.comp hbody)))
      (hU.decide.comp (Computable.snd.comp (Computable.unpair.comp hbody)))).of_eq fun _ ↦ by
      simp
  exact (Computable.cond hp0 hc0 (Computable.const (Nat.pair 3 0))).of_eq fun c ↦ by
    dsimp only [mapAtomCode0, body]
    by_cases h : c.unpair.2.unpair.1 ∈ U ∧ c.unpair.2.unpair.2 ∈ U <;> simp [h]

private lemma computable_list_all_pred {U : Set ℕ} [DecidablePred (· ∈ U)]
    (hU : ComputablePred (· ∈ U)) :
    Computable fun l : List ℕ ↦ l.all (fun a ↦ decide (a ∈ U)) := by
  have hall : ComputablePred fun l : List ℕ ↦ ∀ a ∈ l, a ∈ U :=
    ComputablePred.forall_mem_list Computable.id (computablePred_comp hU Computable.snd)
  refine hall.decide.of_eq fun l ↦ ?_
  by_cases h : ∀ a ∈ l, a ∈ U
  · rw [decide_eq_true h, List.all_eq_true.mpr fun a ha ↦ decide_eq_true (h a ha)]
  · have hf : l.all (fun a ↦ decide (a ∈ U)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h fun a ha ↦ of_decide_eq_true (List.all_eq_true.mp ht a ha)
    rw [decide_eq_false h, hf]

private lemma computable_proj1 : Computable fun c : ℕ ↦
    (c.unpair.2.unpair.1, c.unpair.2.unpair.2.unpair.1,
      Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2) :=
  (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))).pair
    ((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp Computable.unpair))))).pair
      ((Computable.ofNat (List ℕ)).comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))))))

private lemma computable_proj2 : Computable fun c : ℕ ↦
    ((c.unpair.2.unpair.1, c.unpair.2.unpair.2.unpair.1),
      (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2.unpair.1,
        c.unpair.2.unpair.2.unpair.2.unpair.2)) :=
  ((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))).pair
    (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp Computable.unpair)))))).pair
    (((Computable.ofNat (List ℕ)).comp (Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp Computable.unpair)))))))).pair
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))))))

private lemma computable_forall_mem_list_comp {U : Set ℕ}
    (hU : ComputablePred (· ∈ U)) :
    ComputablePred fun l : List ℕ ↦ ∀ a ∈ l, a ∈ U :=
  ComputablePred.forall_mem_list Computable.id (computablePred_comp hU Computable.snd)

private lemma computable_list_map_nat {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun l : List ℕ ↦ l.map f := by
  let prefixMap : List ℕ → ℕ → List ℕ := fun l k ↦ (l.take k).map f
  let stepFn : List ℕ → ℕ × List ℕ → List ℕ :=
    fun l p ↦ Option.casesOn (l[p.1]?) p.2 (fun a ↦ p.2 ++ [f a])
  have h0 : Computable fun _ : List ℕ ↦ ([] : List ℕ) := Computable.const ([] : List ℕ)
  have hstep : Computable₂ stepFn := by
    have hopt : Computable fun q : List ℕ × (ℕ × List ℕ) ↦ q.1[q.2.1]? :=
      Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hacc : Computable fun q : List ℕ × (ℕ × List ℕ) ↦ q.2.2 :=
      Computable.snd.comp Computable.snd
    have hsome : Computable₂ fun (q : List ℕ × (ℕ × List ℕ)) (a : ℕ) ↦ q.2.2 ++ [f a] :=
      (Primrec.list_concat.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hf.comp Computable.snd)).to₂.of_eq fun _ ↦ by simp
    exact Computable.option_casesOn hopt hacc hsome
  let stepFn2 : List ℕ × ℕ → ℕ × List ℕ → List ℕ := fun p q ↦ stepFn p.1 q
  have hstep2 : Computable₂ stepFn2 :=
    hstep.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hrec : Computable fun p : List ℕ × ℕ ↦ prefixMap p.1 p.2 := by
    have hnatrec : Computable fun p : List ℕ × ℕ ↦
        Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ) (fun y IH ↦ stepFn2 p (y, IH)) p.2 :=
      Computable.nat_rec Computable.snd (h0.comp Computable.fst) hstep2
    refine hnatrec.of_eq fun p ↦ ?_
    rcases p with ⟨l, k⟩
    induction k with
    | zero => simp [prefixMap]
    | succ m ih =>
      change stepFn l (m, Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ)
          (fun y IH ↦ stepFn2 (l, m + 1) (y, IH)) m) = (l.take (m + 1)).map f
      have hih : Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ)
          (fun y IH ↦ stepFn2 (l, m + 1) (y, IH)) m = (l.take m).map f := ih
      rw [hih]
      dsimp only [stepFn]
      by_cases hm : m < l.length
      · have htake : l.take (m + 1) = l.take m ++ [ l[m] ] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hm]; simp
        rw [List.getElem?_eq_getElem hm, htake, List.map_append, List.map_singleton]
      · have hle : l.length ≤ m := Nat.le_of_not_lt hm
        rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
          List.take_of_length_le (Nat.le_succ_of_le hle)]
  exact (hrec.comp (Computable.id.pair Primrec.list_length.to_comp)).of_eq fun l ↦ by
    simp [prefixMap]

private lemma computable_relAtomCode_map {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun p : ℕ × ℕ × List ℕ ↦ relAtomCode p.1 p.2.1 (p.2.2.map f) := by
  have h1 : Computable fun p : ℕ × ℕ × List ℕ ↦ p.1 := Computable.fst
  have h2 : Computable fun p : ℕ × ℕ × List ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun p : ℕ × ℕ × List ℕ ↦ Encodable.encode (p.2.2.map f) :=
    (Computable.encode (α := List ℕ)).comp
      ((computable_list_map_nat hf).comp (Computable.snd.comp Computable.snd))
  have hnat : Computable fun p : ℕ × ℕ × List ℕ ↦
      Nat.pair 1 (Nat.pair p.1 (Nat.pair p.2.1 (Encodable.encode (p.2.2.map f)))) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 1)
      (Primrec₂.natPair.to_comp.comp h1 (Primrec₂.natPair.to_comp.comp h2 h3))
  exact hnat.of_eq fun p ↦ by simp [relAtomCode_def]

private lemma computable_funAtomCode_map {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦
      funAtomCode p.1.1 p.1.2 (p.2.1.map f) (f p.2.2) := by
  have h1 : Computable fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have h2 : Computable fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦ p.1.2 :=
    Computable.snd.comp Computable.fst
  have h3 : Computable fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦ Encodable.encode (p.2.1.map f) :=
    (Computable.encode (α := List ℕ)).comp
      ((computable_list_map_nat hf).comp (Computable.fst.comp Computable.snd))
  have h4 : Computable fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦ f p.2.2 :=
    hf.comp (Computable.snd.comp Computable.snd)
  have hnat : Computable fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦
      Nat.pair 2 (Nat.pair p.1.1 (Nat.pair p.1.2
        (Nat.pair (Encodable.encode (p.2.1.map f)) (f p.2.2)))) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 2)
      (Primrec₂.natPair.to_comp.comp h1
        (Primrec₂.natPair.to_comp.comp h2 (Primrec₂.natPair.to_comp.comp h3 h4)))
  exact hnat.of_eq fun p ↦ by simp [funAtomCode_def]

private lemma computable_mapAtomCode1 {U : Set ℕ}
    (hU : ComputablePred (· ∈ U)) {f : ℕ → ℕ} (hf : Computable f) :
    Computable (mapAtomCode1 U f) := by
  classical
  have hp : ComputablePred fun p : ℕ × ℕ × List ℕ ↦ ∀ a ∈ p.2.2, a ∈ U :=
    computablePred_comp (computable_forall_mem_list_comp hU) (Computable.snd.comp Computable.snd)
  have hfn := computable_of_mem_or_const hp (computable_relAtomCode_map hf)
    (Computable.const (Nat.pair 3 0))
  exact (hfn.comp computable_proj1).of_eq fun c ↦ by
    dsimp only [mapAtomCode1]
    by_cases h : ∀ a ∈ Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2, a ∈ U <;>
      simp [h]

private lemma computable_mapAtomCode2 {U : Set ℕ}
    (hU : ComputablePred (· ∈ U)) {f : ℕ → ℕ} (hf : Computable f) :
    Computable (mapAtomCode2 U f) := by
  classical
  have hp : ComputablePred fun p : (ℕ × ℕ) × (List ℕ × ℕ) ↦
      (∀ a ∈ p.2.1, a ∈ U) ∧ p.2.2 ∈ U :=
    computablePred_and
      (computablePred_comp (computable_forall_mem_list_comp hU)
        (Computable.fst.comp Computable.snd))
      (computablePred_comp hU (Computable.snd.comp Computable.snd))
  have hfn := computable_of_mem_or_const hp (computable_funAtomCode_map hf)
    (Computable.const (Nat.pair 3 0))
  exact (hfn.comp computable_proj2).of_eq fun c ↦ by
    dsimp only [mapAtomCode2]
    by_cases h : (∀ a ∈ Denumerable.ofNat (List ℕ)
        c.unpair.2.unpair.2.unpair.2.unpair.1, a ∈ U) ∧
        c.unpair.2.unpair.2.unpair.2.unpair.2 ∈ U <;>
      simp [h]

private lemma computable_mapAtomCode {U : Set ℕ} [DecidablePred (· ∈ U)]
    (hU : ComputablePred (· ∈ U)) {f : ℕ → ℕ} (hf : Computable f) :
    Computable (mapAtomCode U f) := by
  have htag : Computable fun c : ℕ ↦ c.unpair.1 := Computable.fst.comp Computable.unpair
  have ht2 := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 2))
    (computable_mapAtomCode2 hU hf) (Computable.const (Nat.pair 3 0))
  have ht1 := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
    (computable_mapAtomCode1 hU hf) ht2
  have ht0 := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
    (computable_mapAtomCode0 hU hf) ht1
  refine ht0.of_eq fun c ↦ ?_
  dsimp only [mapAtomCode]
  by_cases h0 : c.unpair.1 = 0
  · simp [h0]
  · by_cases h1 : c.unpair.1 = 1
    · simp [h1]
    · by_cases h2 : c.unpair.1 = 2 <;> simp [h0, h1, h2]

private lemma exists_fin_ofFn_eq {M : Type*} (ι : M ↪ ℕ) {n : ℕ} {args : List ℕ}
    (hlen : args.length = n) (hp : ∀ a ∈ args, a ∈ Set.range ι) :
    ∃ xs : Fin n → M, (List.ofFn fun i ↦ ι (xs i)) = args := by
  have hmem : ∀ i : Fin n, args[i.1]'(hlen ▸ i.2) ∈ Set.range ι := fun i ↦
    hp _ (List.getElem_mem _)
  refine ⟨fun i ↦ Classical.choose (hmem i), List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_⟩
  simpa using Classical.choose_spec (hmem ⟨i, by omega⟩)

private lemma manyOneReducible_atomicDiagramOn_of_computable_equiv {L : Language.{0, 0}}
    [ComputableLanguage L] {M N : Type*} [L.Structure M] [L.Structure N]
    {ι_M : M ↪ ℕ} {ι_N : N ↪ ℕ} (e : M ≃[L] N)
    (hU : ComputablePred (· ∈ Set.range ι_M))
    (f : ℕ → ℕ) (hf : Computable f) (hfe : ∀ m : M, f (ι_M m) = ι_N (e m)) :
    ManyOneReducible (· ∈ atomicDiagramOn L ι_M) (· ∈ atomicDiagramOn L ι_N) := by
  classical
  have hbad : Nat.pair 3 0 ∉ atomicDiagramOn L ι_N := by
    intro h; rw [mem_atomicDiagramOn_iff] at h
    rcases h with ⟨x, y, _, hc⟩ | ⟨n, r, xs, _, hc⟩ | ⟨n, f', xs, hc⟩
    · have h0 := congrArg (·.unpair.1) hc; rw [eqAtomCode_def] at h0; simp at h0
    · have h0 := congrArg (·.unpair.1) hc; rw [relAtomCode_def] at h0; simp at h0
    · have h0 := congrArg (·.unpair.1) hc; rw [funAtomCode_def] at h0; simp at h0
  refine ⟨mapAtomCode (Set.range ι_M) f, computable_mapAtomCode hU hf, fun c ↦ ?_⟩
  dsimp only [mapAtomCode]
  by_cases ht0 : c.unpair.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
    dsimp only [mapAtomCode0]
    have hceq : c = eqAtomCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
      rw [eqAtomCode_def, ← ht0, Nat.pair_unpair, Nat.pair_unpair]
    by_cases hp : c.unpair.2.unpair.1 ∈ Set.range ι_M ∧ c.unpair.2.unpair.2 ∈ Set.range ι_M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; conv_lhs => rw [hceq]
      rw [eqAtomCode_mem_atomicDiagramOn_iff, eqAtomCode_mem_atomicDiagramOn_iff]
      obtain ⟨m₁, hm₁⟩ := hp.1; obtain ⟨m₂, hm₂⟩ := hp.2
      rw [← hm₁, ← hm₂, hfe m₁, hfe m₂]
      simp only [Set.mem_range, exists_apply_eq_apply, true_and]
      exact ⟨fun h ↦ by rw [ι_M.injective h], fun h ↦ congrArg ι_M (e.injective (ι_N.injective h))⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]; refine ⟨fun hc ↦ ?_, fun h ↦ absurd h hbad⟩
      exfalso; apply hp; rw [hceq, eqAtomCode_mem_atomicDiagramOn_iff] at hc
      exact ⟨hc.1, hc.2 ▸ hc.1⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    by_cases ht1 : c.unpair.1 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
      dsimp only [mapAtomCode1]
      let n := c.unpair.2.unpair.1; let rCode := c.unpair.2.unpair.2.unpair.1
      let args := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2
      have hceq : c = relAtomCode n rCode args := by
        rw [relAtomCode_def, ← ht1, Denumerable.encode_ofNat]; simp [n, rCode]
      by_cases hp : ∀ a ∈ args, a ∈ Set.range ι_M
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; conv_lhs => rw [hceq]
        rw [relAtomCode_mem_atomicDiagramOn_iff, relAtomCode_mem_atomicDiagramOn_iff]
        constructor
        · rintro ⟨r', xs, hr', hxs, hrel⟩
          refine ⟨r', fun i ↦ e (xs i), hr', ?_, (e.map_rel r' xs).mpr hrel⟩
          change (List.ofFn fun i ↦ ι_N (e (xs i))) = args.map f
          rw [← hxs]; simp [List.map_ofFn, Function.comp_def, hfe]
        · rintro ⟨r', ys, hr', hys, hrel⟩
          change _ = args.map f at hys
          have hlen : args.length = n := by simpa using (congrArg List.length hys).symm
          obtain ⟨xs, hxs⟩ := exists_fin_ofFn_eq ι_M hlen hp
          have hys_eq : (List.ofFn fun i ↦ ι_N (e (xs i))) = List.ofFn fun i ↦ ι_N (ys i) := by
            rw [hys, ← hxs, List.map_ofFn]; simp [Function.comp_def, hfe]
          have hxy : (fun i ↦ e (xs i)) = ys := funext fun i ↦ by
            have hcon := congrArg (·[i.1]?) hys_eq
            have hi' : i.1 < (Nat.unpair (Nat.unpair c).2).1 := i.2
            simp only [List.getElem?_ofFn, i.2, hi', ↓reduceDIte, Option.some.injEq] at hcon
            exact ι_N.injective hcon
          refine ⟨r', xs, hr', hxs, (e.map_rel r' xs).mp ?_⟩
          change Structure.RelMap r' (fun i ↦ e (xs i))
          rw [hxy]; exact hrel
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]; refine ⟨fun hc ↦ ?_, fun h ↦ absurd h hbad⟩
        exfalso; apply hp; rw [hceq, relAtomCode_mem_atomicDiagramOn_iff] at hc
        obtain ⟨_, xs, _, hxs, _⟩ := hc
        intro a ha; rw [← hxs, List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact ⟨xs i, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1]
      by_cases ht2 : c.unpair.1 = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht2 h]
        dsimp only [mapAtomCode2]
        let n := c.unpair.2.unpair.1; let fCode := c.unpair.2.unpair.2.unpair.1
        let args := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2.unpair.1
        let b := c.unpair.2.unpair.2.unpair.2.unpair.2
        have hceq : c = funAtomCode n fCode args b := by
          rw [funAtomCode_def, ← ht2, Denumerable.encode_ofNat]; simp [n, fCode, b]
        by_cases hp : (∀ a ∈ args, a ∈ Set.range ι_M) ∧ b ∈ Set.range ι_M
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; conv_lhs => rw [hceq]
          rw [funAtomCode_mem_atomicDiagramOn_iff, funAtomCode_mem_atomicDiagramOn_iff]
          obtain ⟨m_b, hm_b⟩ := hp.2
          constructor
          · rintro ⟨f', xs, hf', hxs, hval⟩
            refine ⟨f', fun i ↦ e (xs i), hf', ?_, ?_⟩
            · change (List.ofFn fun i ↦ ι_N (e (xs i))) = args.map f
              rw [← hxs]; simp [List.map_ofFn, Function.comp_def, hfe]
            · change ι_N (Structure.funMap f' (fun i ↦ e (xs i))) =
                f c.unpair.2.unpair.2.unpair.2.unpair.2
              have hfb : c.unpair.2.unpair.2.unpair.2.unpair.2 = ι_M m_b := hm_b.symm
              rw [hfb, hfe m_b]
              have hmap : Structure.funMap f' (fun i ↦ e (xs i)) = e (Structure.funMap f' xs) :=
                (e.map_fun f' xs).symm
              rw [hmap, ι_M.injective (hval.trans hm_b.symm)]
          · rintro ⟨f', ys, hf', hys, hval⟩
            change _ = args.map f at hys
            have hlen : args.length = n := by simpa using (congrArg List.length hys).symm
            obtain ⟨xs, hxs⟩ := exists_fin_ofFn_eq ι_M hlen hp.1
            have hys_eq : (List.ofFn fun i ↦ ι_N (e (xs i))) = List.ofFn fun i ↦ ι_N (ys i) := by
              rw [hys, ← hxs, List.map_ofFn]; simp [Function.comp_def, hfe]
            have hxy : (fun i ↦ e (xs i)) = ys := funext fun i ↦ by
              have hcon := congrArg (·[i.1]?) hys_eq
              have hi' : i.1 < (Nat.unpair (Nat.unpair c).2).1 := i.2
              simp only [List.getElem?_ofFn, i.2, hi', ↓reduceDIte, Option.some.injEq] at hcon
              exact ι_N.injective hcon
            refine ⟨f', xs, hf', hxs, ?_⟩
            change ι_N (Structure.funMap f' ys) =
              f c.unpair.2.unpair.2.unpair.2.unpair.2 at hval
            have hfb : c.unpair.2.unpair.2.unpair.2.unpair.2 = ι_M m_b := hm_b.symm
            rw [hfb, hfe m_b, ← hxy] at hval
            have hmap : Structure.funMap f' (fun i ↦ e (xs i)) = e (Structure.funMap f' xs) :=
              (e.map_fun f' xs).symm
            rw [hmap] at hval
            rw [← hm_b, congrArg ι_M (e.injective (ι_N.injective hval))]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]; refine ⟨fun hc ↦ ?_, fun h ↦ absurd h hbad⟩
          exfalso; apply hp; rw [hceq, funAtomCode_mem_atomicDiagramOn_iff] at hc
          obtain ⟨f', xs, _, hxs, hval⟩ := hc
          refine ⟨fun a ha ↦ ?_, ⟨Structure.funMap f' xs, hval⟩⟩
          rw [← hxs, List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact ⟨xs i, rfl⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht2]; refine ⟨fun hc ↦ ?_, fun h ↦ absurd h hbad⟩
        rw [mem_atomicDiagramOn_iff] at hc
        rcases hc with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, hc⟩ | ⟨_, _, _, hc⟩
        · exact absurd (by simpa [eqAtomCode_def] using congrArg (·.unpair.1) hc) ht0
        · exact absurd (by simpa [relAtomCode_def] using congrArg (·.unpair.1) hc) ht1
        · exact absurd (by simpa [funAtomCode_def] using congrArg (·.unpair.1) hc) ht2

end Helpers

/-! ### 1. Degree Spectra and Iterated Jump Spectra -/

section DegreeSpectra

/-- The **degree spectrum** of a first-order `L`-structure `M` over a computable language `L`:
the set of Turing degrees of atomic diagrams of copies of `M` hosted on computable subsets of `ℕ`.
For countably infinite `M`, this coincides with `univDegreeSpectrum L M` (copies on `ℕ`). -/
def degreeSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Set TuringDegree :=
  { d : TuringDegree |
    ∃ (U : Set ℕ) (_ : L.Structure U), ComputablePred (· ∈ U) ∧
      d = TuringDegree.ofSet
        (atomicDiagramOn L (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ ℕ)) ∧
      Nonempty (M ≃[L] U) }

theorem degreeSpectrum_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    degreeSpectrum L M =
      { d : TuringDegree |
        ∃ (U : Set ℕ) (_ : L.Structure U), ComputablePred (· ∈ U) ∧
          d = TuringDegree.ofSet
            (atomicDiagramOn L (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ ℕ)) ∧
          Nonempty (M ≃[L] U) } := rfl

@[simp, grind =]
theorem mem_degreeSpectrum_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) :
    d ∈ degreeSpectrum L M ↔
      ∃ (U : Set ℕ) (_ : L.Structure U), ComputablePred (· ∈ U) ∧
        d = TuringDegree.ofSet
          (atomicDiagramOn L (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ ℕ)) ∧
        Nonempty (M ≃[L] U) := Iff.rfl

/-- Every degree in `degreeSpectrum L M` is total. -/
theorem degreeSpectrum_sub_isTotal (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] {d : TuringDegree} (hd : d ∈ degreeSpectrum L M) :
    d.IsTotal := by
  obtain ⟨_, _, _, rfl, _⟩ := hd
  exact TuringDegree.isTotal_ofSet _

/-- `degreeSpectrum L M` is invariant under `L`-isomorphism. -/
theorem degreeSpectrum_eq_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    degreeSpectrum L M = degreeSpectrum L N := by
  ext d; simp only [mem_degreeSpectrum_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨f⟩ ↦ ⟨f.comp e.symm⟩, fun ⟨g⟩ ↦ ⟨g.comp e⟩⟩

/-- `M` is *computably presentable* if it has a computable copy (`Nonempty (IsomorphicCopies L M)`).
-/
def IsComputablyPresentable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop :=
  Nonempty (IsomorphicCopies L M)

theorem isComputablyPresentable_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    IsComputablyPresentable L M = Nonempty (IsomorphicCopies L M) := rfl

theorem bot_mem_degreeSpectrum_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    ⊥ ∈ degreeSpectrum L M ↔ IsComputablyPresentable L M := by
  constructor
  · rintro ⟨U, sU, hU, hbot, e⟩
    have hD : ComputablePred
        (· ∈ @atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ sU) :=
      TuringDegree.ofSet_eq_bot_iff.mp hbot.symm
    exact ⟨⟨⟨U, hU, sU, ⟨by simpa using hU, hD⟩⟩, e⟩⟩
  · rintro ⟨⟨A, e⟩⟩
    exact ⟨A.carrier, A.str, A.carrier_computable,
      (TuringDegree.ofSet_eq_bot_iff.mpr A.computablePred_diagram).symm, e⟩

theorem isComputablyPresentable_ofPrimcodable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [IsComputableStructure L M] :
    IsComputablyPresentable L M :=
  nonempty_isomorphicCopies_ofPrimcodable L M

theorem bot_mem_degreeSpectrum_ofPrimcodable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [IsComputableStructure L M] :
    ⊥ ∈ degreeSpectrum L M :=
  (bot_mem_degreeSpectrum_iff L M).mpr (isComputablyPresentable_ofPrimcodable L M)

/-- The **domain-`ℕ` degree spectrum** of `M`: Turing degrees of copies with carrier `ℕ`. -/
def univDegreeSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Set TuringDegree :=
  { d : TuringDegree |
    ∃ (_ : L.Structure ℕ), d = TuringDegree.ofSet (atomicDiagram L ℕ) ∧ Nonempty (M ≃[L] ℕ) }

theorem univDegreeSpectrum_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    univDegreeSpectrum L M =
      { d : TuringDegree |
        ∃ (_ : L.Structure ℕ), d = TuringDegree.ofSet (atomicDiagram L ℕ) ∧
          Nonempty (M ≃[L] ℕ) } := rfl

theorem univDegreeSpectrum_subset_degreeSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    univDegreeSpectrum L M ⊆ degreeSpectrum L M := by
  rintro d ⟨sN, rfl, ⟨e⟩⟩
  let eqvU : ℕ ≃ (Set.univ : Set ℕ) := (Equiv.Set.univ ℕ).symm
  let sU : L.Structure (Set.univ : Set ℕ) := @Equiv.inducedStructure L ℕ _ sN eqvU
  let eU : ℕ ≃[L] (Set.univ : Set ℕ) := @Equiv.inducedStructureEquiv L ℕ _ sN eqvU
  have hD : @atomicDiagramOn L _ (Set.univ : Set ℕ) ⟨Subtype.val, Subtype.val_injective⟩ sU =
      @atomicDiagram L _ ℕ _ sN :=
    @atomicDiagramOn_eq_of_equiv L _ ℕ _ sN sU
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ eU
      fun _ ↦ rfl
  exact ⟨Set.univ, sU, PaperLib.ComputablePred.univ,
    congrArg TuringDegree.ofSet hD.symm, ⟨eU.comp e⟩⟩

/-- For infinite `M`, `degreeSpectrum L M` coincides with the domain-`ℕ` spectrum
`univDegreeSpectrum L M`. -/
theorem degreeSpectrum_eq_univDegreeSpectrum_of_infinite (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] [Infinite M] :
    degreeSpectrum L M = univDegreeSpectrum L M := by
  refine subset_antisymm ?_ (univDegreeSpectrum_subset_degreeSpectrum L M)
  rintro d ⟨U, sU, hU, rfl, ⟨e⟩⟩
  have hInfU : U.Infinite := by
    have : Infinite U := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    exact Set.infinite_coe_iff.mp this
  let eqv : U ≃ ℕ := (enumInfEquiv hInfU).symm
  let sN : L.Structure ℕ := @Equiv.inducedStructure L U _ sU eqv
  let eN : U ≃[L] ℕ := @Equiv.inducedStructureEquiv L U _ sU eqv
  have he : Computable (enumInf U hInfU) := computable_enumInf hU hInfU
  obtain ⟨g, hg, hgSpec⟩ := computable_enumInfEquiv_inv hU hInfU
  have hred₁ : ManyOneReducible
      (· ∈ @atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ sU)
      (· ∈ @atomicDiagram L _ ℕ _ sN) :=
    @manyOneReducible_atomicDiagramOn_of_computable_equiv L _ U ℕ sU sN
      ⟨Subtype.val, Subtype.val_injective⟩ ⟨Encodable.encode, Encodable.encode_injective⟩ eN
      (by simpa using hU) g hg (fun u ↦ by simpa [eN] using hgSpec u)
  have hred₂ : ManyOneReducible
      (· ∈ @atomicDiagram L _ ℕ _ sN)
      (· ∈ @atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ sU) :=
    @manyOneReducible_atomicDiagramOn_of_computable_equiv L _ ℕ U sN sU
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ eN.symm
      Primcodable.mem_range_encode.computablePred (enumInf U hInfU) he (fun _ ↦ rfl)
  have hdeg : TuringDegree.ofSet (@atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ sU) =
      TuringDegree.ofSet (@atomicDiagram L _ ℕ _ sN) :=
    TuringDegree.ofSet_eq_ofSet_iff.mpr (ManyOneEquiv.turingEquivalent_oracle ⟨hred₁, hred₂⟩)
  exact ⟨sN, hdeg, ⟨eN.comp e⟩⟩

/-- The **`n`-th jump degree spectrum** of `M`: the image of `degreeSpectrum L M` under the
`n`-th Turing jump on total degrees. -/
def nthJumpDegreeSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (n : ℕ) : Set TuringDegree :=
  { d : TuringDegree |
    ∃ (d₀ : TuringDegree) (hd₀ : d₀ ∈ degreeSpectrum L M),
      d = (degreeSpectrum_sub_isTotal L M hd₀).iterateJump n }

theorem nthJumpDegreeSpectrum_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (n : ℕ) :
    nthJumpDegreeSpectrum L M n =
      { d : TuringDegree |
        ∃ (d₀ : TuringDegree) (hd₀ : d₀ ∈ degreeSpectrum L M),
          d = (degreeSpectrum_sub_isTotal L M hd₀).iterateJump n } := rfl

@[simp, grind =]
theorem nthJumpDegreeSpectrum_zero (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : nthJumpDegreeSpectrum L M 0 = degreeSpectrum L M := by
  ext d; constructor
  · rintro ⟨d₀, hd₀, rfl⟩; simpa using hd₀
  · intro hd; exact ⟨d, hd, (degreeSpectrum_sub_isTotal L M hd).iterateJump_zero.symm⟩

/-- The **jump degree spectrum** of `M` (`nthJumpDegreeSpectrum L M 1`). -/
def jumpDegreeSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Set TuringDegree :=
  nthJumpDegreeSpectrum L M 1

theorem mem_jumpDegreeSpectrum_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) :
    d ∈ jumpDegreeSpectrum L M ↔
      ∃ (d₀ : TuringDegree) (hd₀ : d₀ ∈ degreeSpectrum L M),
        d = (degreeSpectrum_sub_isTotal L M hd₀).jump := by
  simp [jumpDegreeSpectrum, nthJumpDegreeSpectrum_def]

/-- Every countable structure in `Language.empty` has computable degree spectrum `{⊥}`. -/
theorem degreeSpectrum_empty_eq_singleton_bot (M : Type*) [Countable M]
    [Language.empty.Structure M] : degreeSpectrum Language.empty M = {⊥} := by
  ext d; constructor
  · intro hd
    obtain ⟨U, sU, hU, rfl, _⟩ := hd
    rw [Set.mem_singleton_iff, TuringDegree.ofSet_eq_bot_iff]
    let _ := sU
    rw [← @isComputableOn_iff_computablePred_atomicDiagramOn Language.empty _ U
      ⟨Subtype.val, Subtype.val_injective⟩ sU, isComputableOn_of_isRelational_iff]
    exact ⟨by simpa using hU,
      PaperLib.ComputablePred.empty.of_eq fun _ ↦ ⟨False.elim, fun ⟨r, _⟩ ↦ Empty.elim r⟩⟩
  · rintro rfl
    rw [bot_mem_degreeSpectrum_iff]
    by_cases hFin : Finite M
    · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
      let U : Set ℕ := {k : ℕ | k < n}
      let eU : M ≃ U := e.trans
        ⟨fun i ↦ ⟨i.1, i.2⟩, fun k ↦ ⟨k.1, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let sU : Language.empty.Structure U := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
      let _ := sU
      let eL : M ≃[Language.empty] U :=
        { toEquiv := eU, map_fun' := fun f ↦ Empty.elim f, map_rel' := fun r ↦ Empty.elim r }
      have hU : ComputablePred (· ∈ U) :=
        (Primrec.nat_lt.comp Primrec.id (Primrec.const n)).computablePred
      have hcompU : @IsComputableOn Language.empty _ U ⟨Subtype.val, Subtype.val_injective⟩ sU := by
        rw [isComputableOn_of_isRelational_iff]
        exact ⟨by simpa using hU,
          PaperLib.ComputablePred.empty.of_eq fun _ ↦ ⟨False.elim, fun ⟨r, _⟩ ↦ Empty.elim r⟩⟩
      exact ⟨⟨⟨U, hU, sU, hcompU⟩, ⟨eL⟩⟩⟩
    · have : Infinite M := not_finite_iff_infinite.mp hFin
      obtain ⟨_⟩ := nonempty_denumerable M
      let eN : M ≃ ℕ := Denumerable.eqv M
      let sN : Language.empty.Structure ℕ := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
      let _ := sN
      let eL : M ≃[Language.empty] ℕ :=
        { toEquiv := eN, map_fun' := fun f ↦ Empty.elim f, map_rel' := fun r ↦ Empty.elim r }
      have hcomp : @IsComputableStructure Language.empty _ ℕ _ sN := by
        rw [isComputableStructure_of_isRelational_iff]
        exact PaperLib.ComputablePred.empty.of_eq fun _ ↦ ⟨False.elim, fun ⟨r, _⟩ ↦ Empty.elim r⟩
      exact ⟨⟨ComputableCopy.ofPrimcodable Language.empty ℕ,
        ⟨(ComputableCopy.equivOfPrimcodable Language.empty ℕ).comp eL⟩⟩⟩

private noncomputable def flipBitEquiv (A : Set ℕ) : ℕ ≃ ℕ where
  toFun k := by classical exact if k / 2 ∈ A then (if k % 2 = 0 then k + 1 else k - 1) else k
  invFun k := by classical exact if k / 2 ∈ A then (if k % 2 = 0 then k + 1 else k - 1) else k
  left_inv k := by
    classical
    by_cases hA : k / 2 ∈ A <;> simp only [hA, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h2 : (k + 1) % 2 ≠ 0 := by omega
      simp [hm, h1, hA, h2]
    · have h0 : k % 2 ≠ 0 := by omega
      have h1 : (k - 1) / 2 = k / 2 := by omega
      have h2 : (k - 1) % 2 = 0 := by omega
      simp [h0, h1, hA, h2]; omega
  right_inv k := by
    classical
    by_cases hA : k / 2 ∈ A <;> simp only [hA, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h2 : (k + 1) % 2 ≠ 0 := by omega
      simp [hm, h1, hA, h2]
    · have h0 : k % 2 ≠ 0 := by omega
      have h1 : (k - 1) / 2 = k / 2 := by omega
      have h2 : (k - 1) % 2 = 0 := by omega
      simp [h0, h1, hA, h2]; omega

private lemma orderDiagram_le_of_rel_computableIn (O : Set ℕ) (R : ℕ → ℕ → ℕ)
    (hR : ComputableIn {O.oracle} (fun p : ℕ × ℕ ↦ R p.1 p.2))
    (s : Language.order.Structure ℕ)
    (hs : ∀ x y : ℕ, @Structure.RelMap Language.order ℕ s 2 .le ![x, y] ↔ R x y = 1) :
    (@atomicDiagram Language.order _ ℕ _ s).oracle ≤ᵀ O.oracle := by
  let _ := s
  let D := @atomicDiagram Language.order _ ℕ _ s
  let leCode : ℕ := ComputableLanguage.encodeRel (L := Language.order) .le
  rw [Set.turingReducible_iff_computableIn_indicator]
  let test : ℕ → ℕ := fun c ↦
    if c.unpair.1 = 0 then (if c.unpair.2.unpair.1 = c.unpair.2.unpair.2 then 1 else 0)
    else if c.unpair.1 = 1 then
      let b := c.unpair.2
      let args := Denumerable.ofNat (List ℕ) b.unpair.2.unpair.2
      if b.unpair.1 = 2 ∧ b.unpair.2.unpair.1 = leCode ∧ args.length = 2 ∧
          R (args[0]?.getD 0) (args[1]?.getD 0) = 1 then 1 else 0
    else 0
  have ha : ∀ k : ℕ, Computable fun c : ℕ ↦
      (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)[k]?.getD 0 := fun k ↦
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))
      (Primrec.const k)) (Primrec.const 0)).to_comp
  have hR' : ComputableIn {O.oracle} fun c : ℕ ↦
      decide (R ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)[0]?.getD 0)
        ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)[1]?.getD 0) = 1) :=
    (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 1)).computableIn.comp
      (hR.comp ((ha 0).computableIn.pair (ha 1).computableIn))
  have hhdr : Computable fun c : ℕ ↦
      decide (c.unpair.2.unpair.1 = 2) && decide (c.unpair.2.unpair.2.unpair.1 = leCode) &&
        decide ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2).length = 2) :=
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
        Primrec.unpair))) (Primrec.const 2))
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))) (Primrec.const leCode)))
      (Primrec.eq.decide.comp (Primrec.list_length.comp ((Primrec.ofNat (List ℕ)).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
          (Primrec.snd.comp Primrec.unpair))))))) (Primrec.const 2))).to_comp
  have hbody1 : ComputableIn {O.oracle} fun c : ℕ ↦
      if c.unpair.2.unpair.1 = 2 ∧ c.unpair.2.unpair.2.unpair.1 = leCode ∧
          (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2).length = 2 ∧
          R ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)[0]?.getD 0)
            ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)[1]?.getD 0) = 1
      then 1 else 0 :=
    (Nat.RecursiveIn.cond (Primrec.and.to_comp.computableIn.comp (hhdr.computableIn.pair hR'))
      (Computable.const (α := ℕ) 1).computableIn
      (Computable.const (α := ℕ) 0).computableIn).of_eq fun c ↦ by
      by_cases h1 : c.unpair.2.unpair.1 = 2 <;>
      by_cases h2 : c.unpair.2.unpair.2.unpair.1 = leCode <;>
      by_cases h3 : (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2).length = 2 <;>
      by_cases h4 : R ((Denumerable.ofNat (List ℕ)
        c.unpair.2.unpair.2.unpair.2)[0]?.getD 0)
        ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)[1]?.getD 0) = 1 <;>
      simp [h1, h2, h3, h4] <;> split_ifs <;> rfl
  have heq0 : Computable fun c : ℕ ↦
      if c.unpair.2.unpair.1 = c.unpair.2.unpair.2 then 1 else 0 :=
    (Computable.cond
      (Primrec.eq.decide.to_comp.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
      (Computable.const 1) (Computable.const 0)).of_eq fun c ↦ by
      by_cases h : c.unpair.2.unpair.1 = c.unpair.2.unpair.2 <;> simp [h]
  have htest : ComputableIn {O.oracle} test :=
    (Nat.RecursiveIn.cond
      (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.const 0)).to_comp.computableIn
      heq0.computableIn
      (Nat.RecursiveIn.cond
        (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.const 1)).to_comp.computableIn
        hbody1 (Computable.const (α := ℕ) 0).computableIn)).of_eq fun c ↦ by
      dsimp only [test]
      by_cases h0 : c.unpair.1 = 0
      · simp [h0]
      · by_cases h1 : c.unpair.1 = 1 <;> simp [h0, h1]
  refine htest.of_eq fun c ↦ ?_
  by_cases hc : c ∈ D
  · rw [Set.indicator_of_mem hc, Pi.one_apply]
    dsimp only [D] at hc; rw [atomicDiagram_def, mem_atomicDiagramOn_iff] at hc
    rcases hc with ⟨x, _, rfl, rfl⟩ | ⟨n, r, xs, hrel, rfl⟩ | ⟨n, f, _⟩
    · simp [test, eqAtomCode_def]
    · cases r
      have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
      have hRxy : R (xs 0) (xs 1) = 1 := (hs (xs 0) (xs 1)).mp (hxs ▸ hrel)
      simp [test, relAtomCode_def, leCode, hRxy]
    · exact Empty.elim f
  · rw [Set.indicator_of_notMem hc]
    dsimp only [test]
    split_ifs with h0 h0eq h1 h1all
    · exfalso; apply hc
      have hceq : c = eqAtomCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        rw [eqAtomCode_def, ← h0, Nat.pair_unpair, Nat.pair_unpair]
      rw [hceq, h0eq]
      exact (@eqAtomCode_mem_atomicDiagramOn_iff Language.order _ ℕ
        ⟨Encodable.encode, Encodable.encode_injective⟩ s _ _).mpr
        ⟨⟨c.unpair.2.unpair.2, rfl⟩, rfl⟩
    · rfl
    · exfalso; apply hc
      rcases hargs : Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2 with
        _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · simp [hargs] at h1all
      · simp [hargs] at h1all
      · have hceq : c = relAtomCode 2 leCode [a, b] := by
          have hlen2 : c.unpair.2.unpair.2.unpair.2 = Encodable.encode [a, b] := by
            have := congrArg Encodable.encode hargs
            simpa using this
          rw [relAtomCode_def, ← h1, ← h1all.1, ← h1all.2.1]
          conv_lhs => rw [← Nat.pair_unpair c, ← Nat.pair_unpair c.unpair.2,
            ← Nat.pair_unpair c.unpair.2.unpair.2, hlen2]
        rw [hceq]
        exact @relAtomCode_ofFn_mem_atomicDiagramOn_iff Language.order _ ℕ
          ⟨Encodable.encode, Encodable.encode_injective⟩ s 2 .le ![a, b] |>.mpr
          ((hs a b).mpr (by simpa [hargs] using h1all.2.2))
      · simp [hargs] at h1all
    · rfl
    · rfl

/-- Benchmark degree spectrum: `(ℕ, ≤)` realizes **every** total Turing degree. -/
theorem degreeSpectrum_order_nat :
    @degreeSpectrum Language.order _ ℕ (orderStructure ℕ) = { d : TuringDegree | d.IsTotal } := by
  classical
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  ext d; constructor
  · exact fun hd ↦ degreeSpectrum_sub_isTotal Language.order ℕ hd
  · intro hd
    obtain ⟨A, rfl⟩ := TuringDegree.isTotal_iff.mp hd
    let π := flipBitEquiv A
    let sA : Language.order.Structure ℕ := @Equiv.inducedStructure Language.order ℕ _
      (orderStructure ℕ) π
    let eA : @Language.Equiv Language.order ℕ ℕ (orderStructure ℕ) sA :=
      @Equiv.inducedStructureEquiv Language.order ℕ _ (orderStructure ℕ) π
    let D := @atomicDiagram Language.order _ ℕ _ sA
    let leCode : ℕ := ComputableLanguage.encodeRel (L := Language.order) .le
    let R : ℕ → ℕ → ℕ := fun x y ↦ if π x ≤ π y then 1 else 0
    have hπ : ComputableIn {A.oracle} (π : ℕ → ℕ) := by
      have hmem : ComputableIn {A.oracle} fun k : ℕ ↦ A.indicator 1 (k / 2) :=
        (Set.computableIn_indicator A).comp
          (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp.computableIn
      have hb1 : ComputableIn {A.oracle} fun k : ℕ ↦ decide (A.indicator 1 (k / 2) = 1) :=
        (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 1)).computableIn.comp hmem
      have hb2 : Computable fun k : ℕ ↦ if k % 2 = 0 then k + 1 else k - 1 :=
        (Computable.cond
          (Primrec.eq.decide.to_comp.comp
            (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2)) (Computable.const 0))
          Primrec.succ.to_comp Primrec.pred.to_comp).of_eq fun k ↦ by
          by_cases h : k % 2 = 0 <;> simp [h]
      refine (Nat.RecursiveIn.cond hb1 hb2.computableIn
        (Computable.id : Computable fun k : ℕ ↦ k).computableIn).of_eq fun k ↦ ?_
      dsimp only [π, flipBitEquiv]
      by_cases hk : k / 2 ∈ A <;> simp [hk]
    have hR : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ R p.1 p.2) := by
      have hle : ComputableIn {A.oracle} fun p : ℕ ↦
          decide (π p.unpair.1 ≤ π p.unpair.2) :=
        Primrec.nat_le.decide.to_comp.computableIn.comp
          ((hπ.comp (Computable.fst.comp Computable.unpair).computableIn).pair
            (hπ.comp (Computable.snd.comp Computable.unpair).computableIn))
      have hR_nat : ComputableIn {A.oracle} fun p : ℕ ↦
          if π p.unpair.1 ≤ π p.unpair.2 then 1 else 0 :=
        (Nat.RecursiveIn.cond hle (Computable.const (α := ℕ) 1).computableIn
          (Computable.const (α := ℕ) 0).computableIn).of_eq fun p ↦ by
          by_cases h : π p.unpair.1 ≤ π p.unpair.2 <;> simp [h]
      exact (hR_nat.comp (Primrec₂.natPair.to_comp.computableIn :
        ComputableIn {A.oracle} fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)).of_eq fun p ↦ by
        dsimp only [R]; simp
    have hD_le_A : D.oracle ≤ᵀ A.oracle :=
      orderDiagram_le_of_rel_computableIn A R hR sA fun x y ↦ by
        change (π ((![x, y] : Fin 2 → ℕ) 0) ≤ π ((![x, y] : Fin 2 → ℕ) 1)) ↔
          (if π x ≤ π y then 1 else 0) = 1
        simp
    have hA_le_D : A.oracle ≤ᵀ D.oracle := by
      have hm : ManyOneReducible (· ∈ A) (· ∈ Dᶜ) := by
        refine ⟨fun n ↦ relAtomCode 2 leCode [2 * n, 2 * n + 1], ?_, fun n ↦ ?_⟩
        · exact (primrec_relAtomCode.comp ((Primrec.const 2).pair ((Primrec.const leCode).pair
            (Primrec.list_cons.comp Primrec.nat_double
              (Primrec.list_cons.comp Primrec.nat_double_succ (Primrec.const [])))))).to_comp
        · dsimp only [D]
          rw [Set.mem_compl_iff, atomicDiagram_def, @relAtomCode_mem_atomicDiagramOn_iff
            Language.order _ ℕ ⟨Encodable.encode, Encodable.encode_injective⟩ sA]
          simp only [leCode]
          constructor
          · rintro hnA ⟨r, xs, hr, hxs, hrel⟩
            cases r
            have h0 : xs 0 = 2 * n := by
              have hcon := congrArg (·[0]?) hxs
              simpa using hcon
            have h1 : xs 1 = 2 * n + 1 := by
              have hcon := congrArg (·[1]?) hxs
              simpa using hcon
            have hle : π (2 * n) ≤ π (2 * n + 1) := by
              change @Structure.RelMap Language.order ℕ sA 2 .le xs at hrel
              have hxs' : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
              rw [hxs', h0, h1] at hrel
              exact hrel
            have hπ0 : π (2 * n) = 2 * n + 1 := by
              change (if (2 * n) / 2 ∈ A then if (2 * n) % 2 = 0 then 2 * n + 1 else 2 * n - 1
                else 2 * n) = 2 * n + 1
              simp [show (2 * n) / 2 = n by omega, hnA, show (2 * n) % 2 = 0 by omega]
            have hπ1 : π (2 * n + 1) = 2 * n := by
              change (if (2 * n + 1) / 2 ∈ A then
                if (2 * n + 1) % 2 = 0 then (2 * n + 1) + 1 else (2 * n + 1) - 1
                else 2 * n + 1) = 2 * n
              simp [show (2 * n + 1) / 2 = n by omega, hnA]
            rw [hπ0, hπ1] at hle
            omega
          · intro hnot; by_contra hnA; apply hnot
            refine ⟨.le, ![2 * n, 2 * n + 1], rfl, by simp, ?_⟩
            change π (2 * n) ≤ π (2 * n + 1)
            have hπ0 : π (2 * n) = 2 * n := by
              change (if (2 * n) / 2 ∈ A then if (2 * n) % 2 = 0 then 2 * n + 1 else 2 * n - 1
                else 2 * n) = 2 * n
              simp [show (2 * n) / 2 = n by omega, hnA]
            have hπ1 : π (2 * n + 1) = 2 * n + 1 := by
              change (if (2 * n + 1) / 2 ∈ A then
                if (2 * n + 1) % 2 = 0 then (2 * n + 1) + 1 else (2 * n + 1) - 1
                else 2 * n + 1) = 2 * n + 1
              simp [show (2 * n + 1) / 2 = n by omega, hnA]
            rw [hπ0, hπ1]
            omega
      exact (hm.turingReducible_oracle).trans (Set.turingReducible_compl D)
    have hsA_mem : TuringDegree.ofSet A ∈
        @univDegreeSpectrum Language.order _ ℕ (orderStructure ℕ) :=
      ⟨sA, (TuringDegree.ofSet_eq_ofSet_iff.mpr ⟨hD_le_A, hA_le_D⟩).symm, ⟨eA⟩⟩
    exact @univDegreeSpectrum_subset_degreeSpectrum Language.order _ ℕ (orderStructure ℕ) _ hsA_mem

end DegreeSpectra

/-! ### 2. Index Sets of Computable Presentations -/

section IndexSets

/-- The set of codes `e : ℕ` (via `Denumerable.ofNat Nat.Partrec.Code e`) whose decoded program
computes the `{0, 1}`-characteristic function of the atomic diagram of some `L`-structure on a
subset of `ℕ`. -/
def structureCodes (L : Language.{0, 0}) [ComputableLanguage L] : Set ℕ :=
  { e : ℕ |
    ∃ (U : Set ℕ) (s : L.Structure U),
      ∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
        Part.some ((@atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ s).indicator 1 c) }

theorem structureCodes_def (L : Language.{0, 0}) [ComputableLanguage L] :
    structureCodes L =
      { e : ℕ |
        ∃ (U : Set ℕ) (s : L.Structure U),
          ∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
            Part.some ((@atomicDiagramOn L _ U
              ⟨Subtype.val, Subtype.val_injective⟩ s).indicator 1 c) } := rfl

/-- The **index set** `indexSet L M` of computable copies isomorphic to `M`. -/
def indexSet (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Set ℕ :=
  { e : ℕ |
    ∃ (U : Set ℕ) (s : L.Structure U),
      (∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
        Part.some
          ((@atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ s).indicator 1 c)) ∧
      Nonempty (M ≃[L] U) }

theorem indexSet_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    indexSet L M =
      { e : ℕ |
        ∃ (U : Set ℕ) (s : L.Structure U),
          (∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
            Part.some ((@atomicDiagramOn L _ U
              ⟨Subtype.val, Subtype.val_injective⟩ s).indicator 1 c)) ∧
          Nonempty (M ≃[L] U) } := rfl

theorem indexSet_subset_structureCodes (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : indexSet L M ⊆ structureCodes L :=
  fun _ ⟨U, s, hs, _⟩ ↦ ⟨U, s, hs⟩

theorem mem_indexSet_iff_exists_computableCopy (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (e : ℕ) :
    e ∈ indexSet L M ↔
      ∃ A : ComputableCopy L, Nonempty (M ≃[L] A.carrier) ∧
        ∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
          Part.some (A.diagram.indicator 1 c) := by
  constructor
  · rintro ⟨U, s, hs, hIso⟩
    have hD : ComputablePred
        (· ∈ @atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ s) := by
      have htot : Computable
          ((@atomicDiagramOn L _ U
            ⟨Subtype.val, Subtype.val_injective⟩ s).indicator 1 : ℕ → ℕ) :=
        (Nat.Partrec.Code.eval_part.comp
          (Computable.const (Denumerable.ofNat Nat.Partrec.Code e)) Computable.id).of_eq_tot
          fun c ↦ by simp [hs c]
      exact (htot.computablePred_eq (Computable.const 1)).of_eq fun c ↦ by
        by_cases hc : c ∈ @atomicDiagramOn L _ U ⟨Subtype.val, Subtype.val_injective⟩ s <;>
          simp [hc]
    have hU : ComputablePred (· ∈ U) := by
      refine (computablePred_comp hD (primrec₂_eqAtomCode.to_comp.comp Computable.id
        Computable.id)).of_eq fun x ↦ ?_
      have heq := @eqAtomCode_mem_atomicDiagramOn_iff L _ U
        ⟨Subtype.val, Subtype.val_injective⟩ s x x
      simp [heq]
    exact ⟨⟨U, hU, s, ⟨by simpa using hU, hD⟩⟩, hIso, hs⟩
  · rintro ⟨A, hIso, hs⟩
    exact ⟨A.carrier, A.str, hs, hIso⟩

theorem indexSet_eq_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (eqv : M ≃[L] N) :
    indexSet L M = indexSet L N := by
  ext e; simp only [indexSet_def, Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨f.comp eqv.symm⟩, fun ⟨g⟩ ↦ ⟨g.comp eqv⟩⟩

theorem indexSet_nonempty_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : (indexSet L M).Nonempty ↔ IsComputablyPresentable L M := by
  classical
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨A, hIso, _⟩ := (mem_indexSet_iff_exists_computableCopy L M e).mp he
    exact ⟨⟨A, hIso⟩⟩
  · rintro ⟨⟨A, hIso⟩⟩
    have hchi : Computable (A.diagram.indicator 1 : ℕ → ℕ) :=
      (ComputablePred.ite (Computable.const 1) (Computable.const 0)
        A.computablePred_diagram).of_eq fun c ↦ by by_cases hc : c ∈ A.diagram <;> simp [hc]
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hchi.partrec
    refine ⟨Encodable.encode c, (mem_indexSet_iff_exists_computableCopy L M _).mpr ⟨A, hIso, ?_⟩⟩
    intro x
    simp [congrFun hc x]

theorem disjoint_indexSet_of_not_nonempty_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (h : ¬ Nonempty (M ≃[L] N)) :
    Disjoint (indexSet L M) (indexSet L N) :=
  Set.disjoint_left.mpr fun e heM heN ↦ by
    obtain ⟨A, ⟨eM⟩, hA⟩ := (mem_indexSet_iff_exists_computableCopy L M e).mp heM
    obtain ⟨B, ⟨eN⟩, hB⟩ := (mem_indexSet_iff_exists_computableCopy L N e).mp heN
    have hD : A.diagram = B.diagram := by
      ext c
      have heq := Part.some_inj.mp ((hA c).symm.trans (hB c))
      by_cases hcA : c ∈ A.diagram <;> by_cases hcB : c ∈ B.diagram <;>
        simp [hcA, hcB] at heq ⊢
    have hU : A.carrier = B.carrier := by
      ext x
      have hxA : x ∈ A.carrier ↔ eqAtomCode x x ∈ A.diagram := by
        rw [ComputableCopy.diagram_def, @eqAtomCode_mem_atomicDiagramOn_iff L _ A.carrier
          ⟨Subtype.val, Subtype.val_injective⟩ A.str x x]
        simp
      have hxB : x ∈ B.carrier ↔ eqAtomCode x x ∈ B.diagram := by
        rw [ComputableCopy.diagram_def, @eqAtomCode_mem_atomicDiagramOn_iff L _ B.carrier
          ⟨Subtype.val, Subtype.val_injective⟩ B.str x x]
        simp
      rw [hxA, hxB, hD]
    have hAB : A = B := ComputableCopy.ext_carrier_diagram hU hD
    subst hAB
    exact h ⟨eN.symm.comp eM⟩

end IndexSets

end FirstOrder.Language
