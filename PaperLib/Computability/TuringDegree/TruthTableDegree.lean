module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Logic.ReverseMathematics.TuringIdeal
public import PaperLib.Topology.Instances.CantorSpace

import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Computability.RecursiveIn
import TauCeti.Data.PFun.Basic

/-!
# Total Computable Functionals on Cantor Space, Nerode's Theorem, and Truth-Table Degrees

This module develops total computable functionals on Cantor space `ℕ → Bool`, Nerode's
characterization of truth-table reducibility (`TruthTableReducible`), and the upper semilattice
with bottom of truth-table degrees (`PaperLib.Computability.TruthTableDegree`), all proved
under standard Lean axioms inside `namespace PaperLib.Computability`.

## Main declarations

- `PaperLib.Computability.cantorToSet`, `PaperLib.Computability.setToCantor`,
  `PaperLib.Computability.cantorSetEquiv`, `PaperLib.Computability.cantorJoin`,
  `PaperLib.Computability.IsTTCode`, `PaperLib.Computability.evalTT`,
  `PaperLib.Computability.IsTTFunctional`,
  `PaperLib.Computability.isTTFunctional_iff_exists_queries`,
  `PaperLib.Computability.IsTTFunctional.exists_leftInverse_on_wordCylinder`.
- `PaperLib.Computability.TruthTableEquivalent`, `PaperLib.Computability.TruthTableDegree`,
  `PaperLib.Computability.TruthTableDegree.ofSet`,
  `PaperLib.Computability.TruthTableDegree.ofCantor`,
  `PaperLib.Computability.ManyOneDegree.toTruthTableDegree`, and
  `PaperLib.Computability.TruthTableDegree.toTuringDegree`.

## References

* E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316, doi:10.1090/s0002-9904-1944-08111-1.
* J. Mohrherr, *Density of a final segment of the truth-table degrees*, Pacific J. Math. 115(2)
  (1984), 409–419, doi:10.2140/pjm.1984.115.409.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7, MR882921.
* P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  North-Holland, Amsterdam, 1989, ISBN 9780444872951.
* P. Odifreddi, *Classical Recursion Theory*, Studies in Logic and the Foundations of
  Mathematics, vol. 143, North-Holland, Amsterdam, 1999,
  doi:10.1016/s0049-237x(99)x8037-2.
-/

public section

namespace PaperLib.Computability

open scoped _root_.Computability
open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Oracle.Single

/-! ### Cantor--set correspondence and continuous parity join -/

/-- Support subset `{n | X n = true}` associated to a binary sequence `X : ℕ → Bool`. -/
def cantorToSet (X : ℕ → Bool) : Set ℕ := {n | X n = true}

theorem cantorToSet_def (X : ℕ → Bool) : cantorToSet X = {n | X n = true} := by rfl

@[simp, grind =] theorem mem_cantorToSet_iff {X : ℕ → Bool} {n : ℕ} :
    n ∈ cantorToSet X ↔ X n = true := by exact Iff.rfl

@[simp, grind =] theorem cantorToSet_false :
    cantorToSet (fun _ ↦ false) = ∅ := by ext n; simp

/-- Characteristic sequence `ℕ → Bool` of a subset `A : Set ℕ`. -/
noncomputable def setToCantor (A : Set ℕ) : ℕ → Bool :=
  fun n ↦ @decide (n ∈ A) (Classical.propDecidable _)

theorem setToCantor_def (A : Set ℕ) :
    setToCantor A = fun n ↦ @decide (n ∈ A) (Classical.propDecidable _) := by rfl

@[simp, grind =] theorem setToCantor_apply_eq_true_iff {A : Set ℕ} {n : ℕ} :
    setToCantor A n = true ↔ n ∈ A := by simp [setToCantor_def]

@[simp, grind =] theorem setToCantor_cantorToSet (X : ℕ → Bool) :
    setToCantor (cantorToSet X) = X := by
  ext n; cases h : X n <;> simp [setToCantor_def, h]

@[simp, grind =] theorem cantorToSet_setToCantor (A : Set ℕ) :
    cantorToSet (setToCantor A) = A := by
  ext n; simp

private lemma oracle_cantorToSet_apply (X : ℕ → Bool) (n : ℕ) :
    (cantorToSet X).oracle n = Part.some (cond (X n) 1 0) := by
  rw [Set.oracle_apply]; cases h : X n <;> simp [h]

private lemma setAnswers_cantorToSet_apply (X : ℕ → Bool) (n : ℕ) :
    Code.setAnswers (cantorToSet X) n = some (cond (X n) 1 0) := by
  rw [Code.setAnswers_apply]; cases h : X n <;> simp [h]

/-- Canonical bijection `(ℕ → Bool) ≃ Set ℕ` identifying binary sequences with subsets of `ℕ`. -/
noncomputable def cantorSetEquiv : (ℕ → Bool) ≃ Set ℕ :=
  ⟨cantorToSet, setToCantor, setToCantor_cantorToSet, cantorToSet_setToCantor⟩

theorem cantorSetEquiv_def :
    cantorSetEquiv =
      ⟨cantorToSet, setToCantor, setToCantor_cantorToSet, cantorToSet_setToCantor⟩ := by
  rfl

@[simp, grind =] theorem cantorSetEquiv_apply (X : ℕ → Bool) :
    cantorSetEquiv X = cantorToSet X := by rfl

@[simp, grind =] theorem cantorSetEquiv_symm_apply (A : Set ℕ) :
    cantorSetEquiv.symm A = setToCantor A := by rfl

/-- A sequence `X : ℕ → Bool` is computable iff membership in `cantorToSet X` is computable. -/
theorem computable_iff_computablePred_cantorToSet {X : ℕ → Bool} :
    Computable X ↔ ComputablePred (· ∈ cantorToSet X) := by
  classical
  refine ⟨fun hX ↦ (hX.of_eq fun n ↦ by cases h : X n <;> simp [h]).computablePred, ?_⟩
  rintro ⟨D, hD⟩; exact hD.of_eq fun n ↦ by cases h : X n <;> simp [h]

/-- Binary parity join `X ⊕ Y` on Cantor space `ℕ → Bool`. -/
def cantorJoin (X Y : ℕ → Bool) : ℕ → Bool := fun n ↦ bif n.bodd then Y n.div2 else X n.div2

theorem cantorJoin_def (X Y : ℕ → Bool) :
    cantorJoin X Y = fun n ↦ bif n.bodd then Y n.div2 else X n.div2 := by rfl

@[simp, grind =] theorem cantorJoin_two_mul (X Y : ℕ → Bool) (n : ℕ) :
    cantorJoin X Y (2 * n) = X n := by simp [cantorJoin_def, Nat.div2_val]

@[simp, grind =] theorem cantorJoin_two_mul_add_one (X Y : ℕ → Bool) (n : ℕ) :
    cantorJoin X Y (2 * n + 1) = Y n := by simp [cantorJoin_def, Nat.div2_val, Nat.bodd_mul]

/-- `cantorToSet` intertwines `cantorJoin` with `Set.turingJoin`. -/
@[simp, grind =] theorem cantorToSet_cantorJoin (X Y : ℕ → Bool) :
    cantorToSet (cantorJoin X Y) = (cantorToSet X).turingJoin (cantorToSet Y) := by
  ext n; rw [mem_cantorToSet_iff, Set.mem_turingJoin]
  change (bif n.bodd then Y n.div2 else X n.div2) = true ↔ _; cases n.bodd <;> simp

/-- `cantorJoin` is continuous for the product topology on `(ℕ → Bool) × (ℕ → Bool)`. -/
@[continuity, fun_prop] theorem continuous_cantorJoin :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ cantorJoin p.1 p.2) := by
  refine continuous_pi fun n ↦ ?_; dsimp only [cantorJoin]
  cases n.bodd <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact (continuous_apply n.div2).comp continuous_fst
  · exact (continuous_apply n.div2).comp continuous_snd

@[simp, grind =] theorem setToCantor_turingJoin (A B : Set ℕ) :
    setToCantor (A.turingJoin B) = cantorJoin (setToCantor A) (setToCantor B) :=
  cantorSetEquiv.injective (by simp)

/-! ### Truth-table codes, total computable functionals, and Nerode's theorem -/

/-- A single-oracle program `c` is a *truth-table code* if it halts with a `{0, 1}` output on every
Cantor oracle `(cantorToSet Y).oracle` and input `n : ℕ`. -/
@[expose] def IsTTCode (c : Code) : Prop :=
  ∀ (Y : ℕ → Bool) (n : ℕ), ∃ b : Bool, cond b 1 0 ∈ Code.eval (cantorToSet Y).oracle c n

theorem isTTCode_def (c : Code) : IsTTCode c =
    ∀ (Y : ℕ → Bool) (n : ℕ), ∃ b : Bool, cond b 1 0 ∈ Code.eval (cantorToSet Y).oracle c n := by
  rfl

@[grind =] theorem isTTCode_iff {c : Code} : IsTTCode c ↔
    ∀ (Y : ℕ → Bool) (n : ℕ), ∃ b : Bool, cond b 1 0 ∈ Code.eval (cantorToSet Y).oracle c n := by
  exact Iff.rfl

/-- Every truth-table code halts on every set oracle `A.oracle` and input `n`. -/
theorem IsTTCode.dom_oracle {c : Code} (hc : IsTTCode c) (A : Set ℕ) (n : ℕ) :
    (Code.eval A.oracle c n).Dom := by
  obtain ⟨b, hb⟩ := hc (setToCantor A) n
  exact Part.dom_iff_mem.2 ⟨cond b 1 0, by simpa using hb⟩

/-- Total functional `(ℕ → Bool) → (ℕ → Bool)` computed by a truth-table code `c`. -/
noncomputable def evalTT (c : Code) (hc : IsTTCode c) (Y : ℕ → Bool) (n : ℕ) : Bool :=
  (hc Y n).choose

theorem evalTT_def (c : Code) (hc : IsTTCode c) (Y : ℕ → Bool) (n : ℕ) :
    evalTT c hc Y n = (hc Y n).choose := by rfl

theorem cond_evalTT_mem_eval (c : Code) (hc : IsTTCode c) (Y : ℕ → Bool) (n : ℕ) :
    cond (evalTT c hc Y n) 1 0 ∈ Code.eval (cantorToSet Y).oracle c n := (hc Y n).choose_spec

theorem evalTT_eq_iff {c : Code} (hc : IsTTCode c) {Y : ℕ → Bool} {n : ℕ} {b : Bool} :
    evalTT c hc Y n = b ↔ cond b 1 0 ∈ Code.eval (cantorToSet Y).oracle c n := by
  refine ⟨fun h ↦ h ▸ cond_evalTT_mem_eval c hc Y n, fun h ↦ ?_⟩
  have heq := Part.mem_unique (cond_evalTT_mem_eval c hc Y n) h
  cases h₁ : evalTT c hc Y n <;> cases b <;> simp_all

section NerodeHelpers

private def listQueryBound (xs : List ℕ) : ℕ := xs.foldr (fun x acc ↦ max (x + 1) acc) 0

private lemma primrec_listQueryBound : Primrec listQueryBound :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private lemma lt_listQueryBound_of_mem {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x < listQueryBound xs := by
  induction xs with
  | nil => simp at hx
  | cons _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact (Nat.lt_succ_self x).trans_le (le_max_left _ _)
    · exact (ih h).trans_le (le_max_right _ _)

private theorem computable_list_map {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β] [Primcodable γ] {f : α → List β} {g : α → β → γ} (hf : Computable f)
    (hg : Computable₂ g) : Computable (fun a ↦ (f a).map (g a)) := by
  have hstep : ComputableIn₂ (∅ : Set (ℕ →. ℕ)) (fun a i ↦ g a ((f a).getD i default)) :=
    hg.computableIn.comp (ComputableIn.fst.pair
      ((Primrec.list_getD default).computableIn.comp
        ((hf.computableIn.comp ComputableIn.fst).pair ComputableIn.snd)))
  refine recursiveIn_empty_iff.1 (((ComputableIn₂.list_range_map hstep).comp
    (ComputableIn.id.pair (Primrec.list_length.computableIn.comp hf.computableIn))).of_eq
    fun a ↦ congrArg Part.some (List.ext_getElem (by simp) fun i _ h₂ ↦ ?_))
  simp [List.getD_eq_getElem?_getD, show i < (f a).length by simpa using h₂]

private lemma computable_range_queryBound {q : ℕ → List ℕ} (hq : Computable q) :
    Computable (fun n : ℕ ↦ listQueryBound (((List.range n).map q).flatten)) :=
  primrec_listQueryBound.to_comp.comp <| Primrec.list_flatten.to_comp.comp <|
    computable_list_map Primrec.list_range.to_comp (hq.comp Computable.snd).to₂

private lemma lt_range_queryBound {q : ℕ → List ℕ} {i n x : ℕ} (hi : i < n) (hx : x ∈ q i) :
    x < listQueryBound (((List.range n).map q).flatten) :=
  lt_listQueryBound_of_mem
    (List.mem_flatten.2 ⟨q i, List.mem_map_of_mem (List.mem_range.2 hi), hx⟩)

private lemma primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) :=
  (Primrec.list_foldr Primrec.id (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l ↦ by induction l with | nil => rfl | cons _ _ ih => simp [← ih]

private theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β] {f : α → List β} {p : α → β → Bool} (hf : Computable f)
    (hp : Computable₂ p) : Computable (fun a ↦ (f a).all (p a)) :=
  (primrec_list_all_id.to_comp.comp (computable_list_map hf hp)).of_eq fun _ ↦ by
    simp [List.all_map]

private theorem computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β] {f : α → List β} {p : α → β → Bool} (hf : Computable f)
    (hp : Computable₂ p) : Computable (fun a ↦ (f a).any (p a)) :=
  (Primrec.not.to_comp.comp (computable_list_all hf (Primrec.not.to_comp.comp hp).to₂)).of_eq
    fun a ↦ by induction f a <;> simp_all

private lemma cAnd {α : Type*} [Primcodable α] {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable (fun a ↦ f a && g a) := Primrec.and.to_comp.comp hf hg

private lemma cNot {α : Type*} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    Computable (fun a ↦ !f a) := Primrec.not.to_comp.comp hf

private lemma cBeq {α : Type*} [Primcodable α] {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable (fun a ↦ f a == g a) := Primrec.beq.to_comp.comp hf hg

private theorem exists_computable_nat_find {p : ℕ → ℕ → Bool} (hp : Computable₂ p)
    (hex : ∀ n, ∃ k, p n k = true) : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, p n (f n) = true :=
  ⟨fun n ↦ Nat.find (hex n), (Partrec.rfind hp.partrec₂).of_eq_tot fun n ↦ Nat.mem_rfind.2
    ⟨Part.mem_some_iff.2 (Nat.find_spec (hex n)).symm,
      fun {_} hk ↦
        Part.mem_some_iff.2 (Bool.eq_false_iff.2 (Nat.find_min (hex n) hk)).symm⟩,
    fun n ↦ Nat.find_spec (hex n)⟩

private theorem exists_code_of_computable_nat {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ O n, Code.eval O c n = Part.some (g n) :=
  (Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.1 hg.partrec)).imp fun _ h O n ↦ by
    simp [h O]

private theorem exists_code_prefix_oracle :
    ∃ c : Code, ∀ (Y : ℕ → Bool) (k : ℕ),
      Code.eval (cantorToSet Y).oracle c (Nat.pair 0 k) =
        Part.some (encode ((List.range k).map fun z ↦ cond (Y z) 1 0)) := by
  obtain ⟨cs, hcs⟩ := exists_code_of_computable_nat
    (g := fun m ↦ encode (ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2]))
    (Primrec.encode.comp <| Primrec.list_append.comp
      ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const []))).to_comp
  refine ⟨.prec .zero
      (.comp cs (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))),
    fun Y k ↦ ?_⟩
  rw [show (cantorToSet Y).oracle = ((fun z ↦ cond (Y z) 1 0 : ℕ → ℕ) : ℕ →. ℕ) from
    funext (oracle_cantorToSet_apply Y)]
  induction k with
  | zero => simp
  | succ k ih => rw [Code.eval_prec_succ, ih]; simp [hcs, Seq.seq, List.range_succ]

private theorem exists_lt_two_pow_testBit_eq (Z : ℕ → Bool) :
    ∀ K : ℕ, ∃ m < 2 ^ K, ∀ x < K, m.testBit x = Z x
  | 0 => ⟨0, by simp, fun _ hx ↦ absurd hx (by omega)⟩
  | K + 1 => by
    obtain ⟨m', hm', hZ⟩ := exists_lt_two_pow_testBit_eq (fun i ↦ Z (i + 1)) K
    have : cond (Z 0) 1 0 ≤ 1 := by cases Z 0 <;> decide
    refine ⟨2 * m' + cond (Z 0) 1 0, by rw [Nat.pow_succ]; omega, fun x hx ↦ ?_⟩
    cases x with
    | zero => cases Z 0 <;> simp [Nat.testBit_zero]
    | succ x =>
      rw [Nat.testBit_succ, show (2 * m' + cond (Z 0) 1 0) / 2 = m' by omega]
      exact hZ x (Nat.lt_of_succ_lt_succ hx)

private def haltsAllBitCodes (c : Code) (n k : ℕ) : Bool :=
  (List.range (2 ^ k)).all fun m ↦
    (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0)) k c n).isSome

private lemma computable₂_haltsAllBitCodes (c : Code) : Computable₂ (haltsAllBitCodes c) :=
  (computable_list_all (Primrec.list_range.to_comp.comp
      (Primrec.nat_pow.to_comp.comp (Computable.const 2) Computable.snd))
    (Primrec.option_isSome.comp <| Code.primrec_evaln_equivBitIndices.comp <|
      Primrec.snd.pair <| (Primrec.snd.comp Primrec.fst).pair <|
        (Primrec.const c).pair (Primrec.fst.comp Primrec.fst)).to_comp.to₂).to₂

private lemma setAnswers_equivBitIndices_eq (m : ℕ) :
    Code.setAnswers (Finset.equivBitIndices m) =
      fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0) := by
  funext z; simp [Code.setAnswers_apply, Set.indicator_apply]

end NerodeHelpers

/-- A functional `Φ : (ℕ → Bool) → (ℕ → Bool)` is a *total computable functional* if some program
`c : Code` computes `cond (Φ Y n) 1 0` on every `Y : ℕ → Bool` and `n : ℕ`. -/
def IsTTFunctional (Φ : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ c : Code, ∀ (Y : ℕ → Bool) (n : ℕ), cond (Φ Y n) 1 0 ∈ Code.eval (cantorToSet Y).oracle c n

theorem isTTFunctional_def (Φ : (ℕ → Bool) → (ℕ → Bool)) :
    IsTTFunctional Φ = ∃ c : Code, ∀ (Y : ℕ → Bool) (n : ℕ),
      cond (Φ Y n) 1 0 ∈ Code.eval (cantorToSet Y).oracle c n := by rfl

@[grind =] theorem isTTFunctional_iff {Φ : (ℕ → Bool) → (ℕ → Bool)} :
    IsTTFunctional Φ ↔ ∃ c : Code, ∀ (Y : ℕ → Bool) (n : ℕ),
      cond (Φ Y n) 1 0 ∈ Code.eval (cantorToSet Y).oracle c n := by exact Iff.rfl

/-- Characterization of `IsTTFunctional` via `IsTTCode` and `evalTT`. -/
theorem isTTFunctional_iff_exists_isTTCode {Φ : (ℕ → Bool) → (ℕ → Bool)} :
    IsTTFunctional Φ ↔ ∃ (c : Code) (hc : IsTTCode c), evalTT c hc = Φ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc, hΦ⟩ ↦ ⟨c, fun Y n ↦ hΦ ▸ cond_evalTT_mem_eval c hc Y n⟩⟩
  have hTT : IsTTCode c := fun Y n ↦ ⟨Φ Y n, hc Y n⟩
  exact ⟨c, hTT, funext₂ fun Y n ↦ (evalTT_eq_iff hTT).2 (hc Y n)⟩

/-- **Nerode's characterization of total computable functionals**: `Φ` is a total computable
functional on `ℕ → Bool` iff `Φ Y n = e n ((q n).map Y)` for computable `(q, e)`. -/
theorem isTTFunctional_iff_exists_queries {Φ : (ℕ → Bool) → (ℕ → Bool)} :
    IsTTFunctional Φ ↔ ∃ (q : ℕ → List ℕ) (e : ℕ → List Bool → Bool),
      Computable q ∧ Computable₂ e ∧ ∀ (Y : ℕ → Bool) (n : ℕ), Φ Y n = e n ((q n).map Y) := by
  constructor
  · rintro ⟨c, hc⟩
    have hTT : IsTTCode c := fun Y n ↦ ⟨Φ Y n, hc Y n⟩
    have hex : ∀ n : ℕ, ∃ k : ℕ, haltsAllBitCodes c n k = true := fun n ↦ by
      obtain ⟨k, hk⟩ :=
        (Code.forall_dom_eval_oracle_iff_exists_uniform_fuel (c := c) (x := n)).1
          fun A ↦ hTT.dom_oracle A n
      exact ⟨k, List.all_eq_true.2 fun m hm ↦ by
        rw [← setAnswers_equivBitIndices_eq m]; exact hk m (List.mem_range.1 hm)⟩
    obtain ⟨fuel, hfuel, hfuel_spec⟩ :=
      exists_computable_nat_find (computable₂_haltsAllBitCodes c) hex
    let q : ℕ → List ℕ := fun n ↦ List.range (fuel n)
    let e : ℕ → List Bool → Bool := fun n bs ↦ Option.casesOn
      (Code.evaln (fun z ↦ (bs.map fun b : Bool ↦ cond b (1 : ℕ) 0)[z]?) (fuel n) c n)
      false fun d ↦ decide (d.output = 1)
    have hlist :
        Computable (fun p : ℕ × List Bool ↦ p.2.map fun b : Bool ↦ cond b (1 : ℕ) 0) :=
      (Primrec.list_map Primrec.snd
        (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to₂).to_comp
    have he : Computable₂ e := (Computable.option_casesOn
      (Code.primrec_evaln_list.to_comp.comp <| hlist.pair <|
        (hfuel.comp Computable.fst).pair <| (Computable.const c).pair Computable.fst)
      (Computable.const false) ((Primrec.eq.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 1)).decide.to_comp).to₂).to₂
    refine ⟨q, e, Primrec.list_range.to_comp.comp hfuel, he, fun Y n ↦ ?_⟩
    have hall : ∀ m < 2 ^ fuel n,
        (Code.evaln (Code.setAnswers (Finset.equivBitIndices m)) (fuel n) c n).isSome :=
      fun m hm ↦ by
        rw [setAnswers_equivBitIndices_eq]
        exact List.all_eq_true.1 (hfuel_spec n) m (List.mem_range.2 hm)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
      ((Code.forall_setAnswers_isSome_iff_forall_lt_two_pow.2 hall) (cantorToSet Y))
    have hrun : Code.evaln (fun z ↦ (((q n).map Y).map fun b : Bool ↦ cond b (1 : ℕ) 0)[z]?)
        (fuel n) c n = some d := by
      rw [show ((q n).map Y).map (fun b : Bool ↦ cond b (1 : ℕ) 0) =
          (List.range (fuel n)).map (fun z ↦ cond (Y z) 1 0) by
        simp [q, List.map_map, Function.comp_def], Code.evaln_range_map]
      rwa [show (fun z ↦ some (cond (Y z) 1 0)) = Code.setAnswers (cantorToSet Y) from
        funext fun z ↦ (setAnswers_cantorToSet_apply Y z).symm]
    have hout : d.output ∈ Code.eval (cantorToSet Y).oracle c n :=
      Code.evaln_sound hd fun z _ y hy ↦ by
        rw [setAnswers_cantorToSet_apply, Option.some.injEq] at hy
        rw [oracle_cantorToSet_apply, hy]; exact Part.mem_some _
    have heq : d.output = cond (Φ Y n) 1 0 := Part.mem_unique hout (hc Y n)
    dsimp only [e]; rw [hrun]; dsimp only; rw [heq]; cases Φ Y n <;> rfl
  · rintro ⟨q, e, hq, he, hΦ⟩
    obtain ⟨ca, hca⟩ := exists_code_prefix_oracle
    let M : ℕ → ℕ := fun n ↦ listQueryBound (q n)
    obtain ⟨cm, hcm⟩ := exists_code_of_computable_nat (g := fun n ↦ Nat.pair 0 (M n))
      (Primrec₂.natPair.to_comp.comp (Computable.const 0)
        (primrec_listQueryBound.to_comp.comp hq))
    let g : ℕ → ℕ := fun p ↦ cond (e p.unpair.1 ((q p.unpair.1).map fun x ↦
      decide ((ofNat (List ℕ) p.unpair.2).getD x 0 = 1))) 1 0
    have hn : Computable (fun p : ℕ ↦ p.unpair.1) := (Primrec.fst.comp Primrec.unpair).to_comp
    have hvals : Computable (fun p : ℕ ↦ ofNat (List ℕ) p.unpair.2) :=
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)).to_comp
    have hg : Computable g := Computable.cond
      (he.comp hn (computable_list_map (hq.comp hn)
        ((Primrec.eq.decide.to_comp.comp
          ((Primrec.list_getD 0).to_comp.comp (hvals.comp Computable.fst) Computable.snd)
          (Computable.const 1)).to₂)))
      (Computable.const 1) (Computable.const 0)
    obtain ⟨cg, hcg⟩ := exists_code_of_computable_nat hg
    refine ⟨.comp cg (.pair (.pair .left .right) (.comp ca cm)), fun Y n ↦ ?_⟩
    have heval :
        Code.eval (cantorToSet Y).oracle (.comp cg (.pair (.pair .left .right) (.comp ca cm))) n =
          Part.some
            (g (Nat.pair n (encode ((List.range (M n)).map fun z ↦ cond (Y z) 1 0)))) := by
      simp [hcm, hca, hcg, Seq.seq]
    rw [heval, Part.mem_some_iff]; dsimp only [g]; rw [Nat.unpair_pair, ofNat_encode]
    have hmap : ((q n).map fun x ↦
        decide (((List.range (M n)).map fun z ↦ cond (Y z) 1 0).getD x 0 = 1)) = (q n).map Y :=
      List.map_congr_left fun x hx ↦ by
        have hxM : x < M n := lt_listQueryBound_of_mem hx
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hxM,
          Option.map_some, Option.getD_some]
        cases Y x <;> rfl
    rw [hmap, ← hΦ Y n]

/-- **Nerode's theorem on Cantor space**: `cantorToSet A` is truth-table reducible to
`cantorToSet B` if and only if `Φ B = A` for some total computable functional `Φ`. -/
theorem truthTableReducible_cantorToSet_iff_exists_isTTFunctional {A B : ℕ → Bool} :
    TruthTableReducible (cantorToSet A) (cantorToSet B) ↔
      ∃ Φ, IsTTFunctional Φ ∧ Φ B = A := by
  rw [truthTableReducible_iff]
  have hB : (fun x ↦ @decide (x ∈ cantorToSet B) (Classical.propDecidable _)) = B :=
    setToCantor_cantorToSet B
  refine ⟨fun ⟨q, e, hq, he, hAB⟩ ↦ ⟨fun Y n ↦ e n ((q n).map Y),
    isTTFunctional_iff_exists_queries.2 ⟨q, e, hq, he, fun _ _ ↦ rfl⟩, ?_⟩, ?_⟩
  · ext n; have hn := hAB n; rw [mem_cantorToSet_iff, hB] at hn
    cases hAn : A n <;> simp_all
  · rintro ⟨Φ, hΦ, rfl⟩
    obtain ⟨q, e, hq, he, hΦ_eq⟩ := isTTFunctional_iff_exists_queries.1 hΦ
    exact ⟨q, e, hq, he, fun n ↦ by rw [mem_cantorToSet_iff, hB, hΦ_eq B n]⟩

/-- The set of all total computable functionals `(ℕ → Bool) → (ℕ → Bool)` is countable. -/
theorem countable_setOf_isTTFunctional :
    {Φ : (ℕ → Bool) → (ℕ → Bool) | IsTTFunctional Φ}.Countable := by
  refine (Set.countable_range (fun p : {c : Code // IsTTCode c} ↦ evalTT p.1 p.2)).mono ?_
  intro _ hΦ; obtain ⟨c, hc, rfl⟩ := isTTFunctional_iff_exists_isTTCode.1 hΦ
  exact ⟨⟨c, hc⟩, rfl⟩

namespace IsTTFunctional

private lemma of_single_query {f : ℕ → ℕ} {g : ℕ → Bool → Bool}
    (hf : Computable f) (hg : Computable₂ g) : IsTTFunctional (fun Y n ↦ g n (Y (f n))) :=
  isTTFunctional_iff_exists_queries.2 ⟨fun n ↦ [f n], fun n bs ↦ g n (bs.getD 0 false),
    Computable.list_cons.comp hf (Computable.const []),
    (hg.comp Computable.fst
      (((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)).to_comp)).to₂,
    fun _ _ ↦ by simp⟩

/-- The identity map on `ℕ → Bool` is a total computable functional. -/
protected theorem id : IsTTFunctional _root_.id :=
  of_single_query Computable.id Computable.snd.to₂

/-- Every computable sequence `P : ℕ → Bool` defines a constant total computable functional. -/
theorem const {P : ℕ → Bool} (hP : Computable P) : IsTTFunctional (fun _ ↦ P) :=
  isTTFunctional_iff_exists_queries.2 ⟨fun _ ↦ [], fun n _ ↦ P n,
    Computable.const [], (hP.comp Computable.fst).to₂, fun _ _ ↦ rfl⟩

/-- Total computable functionals are closed under composition via `Code.substOracle`. -/
theorem comp {Φ Ψ : (ℕ → Bool) → (ℕ → Bool)} (hΦ : IsTTFunctional Φ) (hΨ : IsTTFunctional Ψ) :
    IsTTFunctional (fun Y ↦ Φ (Ψ Y)) := by
  obtain ⟨c₁, hc₁⟩ := hΦ; obtain ⟨c₂, hc₂⟩ := hΨ
  refine ⟨Code.substOracle c₁ c₂, fun Y n ↦ ?_⟩
  have hO : Code.eval (cantorToSet Y).oracle c₂ = (cantorToSet (Ψ Y)).oracle := by
    ext x y; rw [Part.eq_some_iff.2 (hc₂ Y x), oracle_cantorToSet_apply]
  rw [Code.eval_substOracle, hO]; exact hc₁ (Ψ Y) n

/-- Finite iterates `Θ^[m]` of a total computable functional are total computable functionals. -/
theorem iterate {Θ : (ℕ → Bool) → (ℕ → Bool)} (hΘ : IsTTFunctional Θ) :
    ∀ m : ℕ, IsTTFunctional (Θ^[m])
  | 0 => IsTTFunctional.id
  | m + 1 => (iterate hΘ m).comp hΘ

/-- Total computable functionals are closed under `cantorJoin`. -/
theorem cantorJoin {Φ Ψ : (ℕ → Bool) → (ℕ → Bool)}
    (hΦ : IsTTFunctional Φ) (hΨ : IsTTFunctional Ψ) :
    IsTTFunctional (fun A ↦ PaperLib.Computability.cantorJoin (Φ A) (Ψ A)) := by
  obtain ⟨q₁, e₁, hq₁, he₁, h₁⟩ := isTTFunctional_iff_exists_queries.1 hΦ
  obtain ⟨q₂, e₂, hq₂, he₂, h₂⟩ := isTTFunctional_iff_exists_queries.1 hΨ
  refine isTTFunctional_iff_exists_queries.2
    ⟨fun n ↦ bif n.bodd then q₂ n.div2 else q₁ n.div2,
      fun n bs ↦ bif n.bodd then e₂ n.div2 bs else e₁ n.div2 bs,
      Computable.cond Computable.nat_bodd (hq₂.comp Computable.nat_div2)
        (hq₁.comp Computable.nat_div2),
      (Computable.cond (Computable.nat_bodd.comp Computable.fst)
        (he₂.comp (Computable.nat_div2.comp Computable.fst) Computable.snd)
        (he₁.comp (Computable.nat_div2.comp Computable.fst) Computable.snd)).to₂,
      fun Y n ↦ by rw [cantorJoin_def]; cases hb : n.bodd <;> simp [hb, h₁, h₂]⟩

/-- Even-coordinate projection `Z ↦ (n ↦ Z (2 * n))` is a total computable functional. -/
theorem evenProj : IsTTFunctional (fun Z n ↦ Z (2 * n)) :=
  of_single_query Primrec.nat_double.to_comp Computable.snd.to₂

/-- Odd-coordinate projection `Z ↦ (n ↦ Z (2 * n + 1))` is a total computable functional. -/
theorem oddProj : IsTTFunctional (fun Z n ↦ Z (2 * n + 1)) :=
  of_single_query Primrec.nat_double_succ.to_comp Computable.snd.to₂

/-- Joining with a fixed computable sequence on the right is a total computable functional. -/
theorem cantorJoin_const_right {P : ℕ → Bool} (hP : Computable P) :
    IsTTFunctional (fun A ↦ PaperLib.Computability.cantorJoin A P) :=
  IsTTFunctional.id.cantorJoin (const hP)

/-- Prepending any finite binary word `σ : List Bool` is a total computable functional. -/
theorem prependWord (σ : List Bool) : IsTTFunctional (PiNat.prependWord σ) := by
  refine isTTFunctional_iff_exists_queries.2
    ⟨fun n ↦ if n < σ.length then [] else [n - σ.length],
      fun n bs ↦ if n < σ.length then σ.getD n false else bs.getD 0 false,
      (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const σ.length)) (Primrec.const [])
        (Primrec.list_cons.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const σ.length))
          (Primrec.const []))).to_comp,
      (Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.const σ.length))
        ((Primrec.list_getD false).comp (Primrec.const σ) Primrec.fst)
        ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))).to_comp.to₂,
      fun Y n ↦ ?_⟩
  rcases lt_or_ge n σ.length with hn | hn
  · simp [PiNat.prependWord_apply_of_lt hn, hn, List.getD_eq_getElem?_getD]
  · simp [PiNat.prependWord_apply_of_le hn, not_lt.2 hn]

/-- The one-sided shift `PiNat.shift` on `ℕ → Bool` is a total computable functional. -/
theorem shift : IsTTFunctional (PiNat.shift : (ℕ → Bool) → (ℕ → Bool)) :=
  of_single_query Computable.succ Computable.snd.to₂

/-- Coordinatewise XOR translation by a computable `P : ℕ → Bool` is a total computable functional.
-/
theorem xor_computable {P : ℕ → Bool} (hP : Computable P) :
    IsTTFunctional (fun A n ↦ xor (P n) (A n)) :=
  of_single_query Computable.id
    ((Primrec.dom_bool₂ xor).to_comp.comp (hP.comp Computable.fst) Computable.snd).to₂

/-- Coordinatewise XOR with a fixed Boolean constant `b` is a total computable functional. -/
theorem xor_const (b : Bool) : IsTTFunctional (fun A n ↦ xor b (A n)) :=
  xor_computable (Computable.const b)

/-- Single-bit case distinction `A ↦ cond (A j) (Φ₁ A) (Φ₀ A)` between total computable functionals
is a total computable functional. -/
theorem cases_bit (j : ℕ) {Φ₀ Φ₁ : (ℕ → Bool) → (ℕ → Bool)}
    (h₀ : IsTTFunctional Φ₀) (h₁ : IsTTFunctional Φ₁) :
    IsTTFunctional (fun A ↦ cond (A j) (Φ₁ A) (Φ₀ A)) := by
  obtain ⟨q₀, e₀, hq₀, he₀, hΦ₀⟩ := isTTFunctional_iff_exists_queries.1 h₀
  obtain ⟨q₁, e₁, hq₁, he₁, hΦ₁⟩ := isTTFunctional_iff_exists_queries.1 h₁
  let q : ℕ → List ℕ := fun n ↦ j :: (q₀ n ++ q₁ n)
  let e : ℕ → List Bool → Bool := fun n bs ↦ cond (bs.getD 0 false)
    (e₁ n ((bs.drop 1).drop (q₀ n).length)) (e₀ n ((bs.drop 1).take (q₀ n).length))
  have htail : Computable (fun p : ℕ × List Bool ↦ p.2.drop 1) :=
    Primrec.list_drop.to_comp.comp (Computable.const 1) Computable.snd
  have hlen : Computable (fun p : ℕ × List Bool ↦ (q₀ p.1).length) :=
    Computable.list_length.comp (hq₀.comp Computable.fst)
  refine isTTFunctional_iff_exists_queries.2
    ⟨q, e, Computable.list_cons.comp (Computable.const j) (Computable.list_append.comp hq₀ hq₁),
      (Computable.cond (((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)).to_comp)
        (he₁.comp Computable.fst (Primrec.list_drop.to_comp.comp hlen htail))
        (he₀.comp Computable.fst (Primrec.list_take.to_comp.comp hlen htail))).to₂,
      fun A n ↦ ?_⟩
  have hlen₀ : ((q₀ n).map A).length = (q₀ n).length := List.length_map A
  dsimp only [q, e]
  simp only [List.map_cons, List.map_append, List.getD_cons_zero, List.drop_succ_cons,
    List.drop_zero]
  rw [← hlen₀, List.drop_left, List.take_left, ← hΦ₁ A n, ← hΦ₀ A n]; cases A j <;> rfl

/-- **Uniform functional iteration**: for total computable functionals `Θ` and `Ψ` and any `j : ℕ`,
the orbit-evaluation map `A ↦ (m ↦ Ψ (Θ^[m] A) j)` is a total computable functional. -/
theorem iterate_coord (j : ℕ) {Θ Ψ : (ℕ → Bool) → (ℕ → Bool)}
    (hΘ : IsTTFunctional Θ) (hΨ : IsTTFunctional Ψ) :
    IsTTFunctional (fun A m ↦ Ψ (Θ^[m] A) j) := by
  obtain ⟨qΘ, eΘ, hqΘ, heΘ, hΘ_eq⟩ := isTTFunctional_iff_exists_queries.1 hΘ
  obtain ⟨qΨ, eΨ, _, heΨ, hΨ_eq⟩ := isTTFunctional_iff_exists_queries.1 hΨ
  let stepBound : ℕ → ℕ := fun U ↦ max U (listQueryBound (((List.range U).map qΘ).flatten))
  have hstepBound : Computable stepBound :=
    Primrec.nat_max.to_comp.comp Computable.id (computable_range_queryBound hqΘ)
  let U₀ : ℕ := listQueryBound (qΨ j)
  let boundAt : ℕ → ℕ := fun r ↦ stepBound^[r] U₀
  have hboundAt : Computable boundAt := (Computable.nat_rec Computable.id (Computable.const U₀)
    (hstepBound.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun r ↦ by
      dsimp only [id_eq]; induction r with
      | zero => rfl
      | succ _ ih => dsimp only [boundAt] at ih ⊢; rw [Function.iterate_succ_apply', ← ih]
  let iterLayer : List Bool → ℕ → List Bool := fun L nextU ↦
    (List.range nextU).map fun k ↦ eΘ k ((qΘ k).map fun x ↦ L.getD x false)
  have hiterLayer : Computable₂ iterLayer :=
    (computable_list_map (Primrec.list_range.to_comp.comp Computable.snd)
      (heΘ.comp Computable.snd (computable_list_map (hqΘ.comp Computable.snd)
        (((Primrec.list_getD false).to_comp.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))
          Computable.snd).to₂))).to₂).to₂
  have hiterLayer_spec (Y : ℕ → Bool) (nextU : ℕ) :
      iterLayer ((List.range (stepBound nextU)).map Y) nextU = (List.range nextU).map (Θ Y) :=
    List.map_congr_left fun k hk ↦ by
      have hq_eq : ((qΘ k).map fun x ↦ ((List.range (stepBound nextU)).map Y).getD x false) =
          (qΘ k).map Y := List.map_congr_left fun x hx ↦ by
        have hxB : x < stepBound nextU :=
          (lt_range_queryBound (List.mem_range.1 hk) hx).trans_le (le_max_right _ _)
        simp [List.getD_eq_getElem?_getD, List.getElem?_range hxB]
      rw [hq_eq, hΘ_eq]
  let runLayers : ℕ × List Bool → List Bool := fun p ↦
    Nat.rec p.2 (fun t cur ↦ iterLayer cur (boundAt (p.1 - (t + 1)))) p.1
  have hrunLayers : Computable runLayers := Computable.nat_rec Computable.fst Computable.snd
    (hiterLayer.comp (Computable.snd.comp Computable.snd) (hboundAt.comp
      (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd))))).to₂
  let q : ℕ → List ℕ := fun m ↦ List.range (boundAt m)
  let e : ℕ → List Bool → Bool := fun m bs ↦
    eΨ j ((qΨ j).map fun x ↦ (runLayers (m, bs)).getD x false)
  have he : Computable₂ e := (heΨ.comp (Computable.const j)
    (computable_list_map (Computable.const (qΨ j)) (((Primrec.list_getD false).to_comp.comp
      (hrunLayers.comp Computable.fst) Computable.snd).to₂))).to₂
  refine isTTFunctional_iff_exists_queries.2
    ⟨q, e, Primrec.list_range.to_comp.comp hboundAt, he, fun A m ↦ ?_⟩
  have hrec : ∀ t ≤ m,
      Nat.rec ((q m).map A) (fun s cur ↦ iterLayer cur (boundAt (m - (s + 1)))) t =
        (List.range (boundAt (m - t))).map (Θ^[t] A) := fun t ht ↦ by
    induction t with
    | zero => simp [q]
    | succ t ih =>
      change iterLayer
          (Nat.rec ((q m).map A) (fun s cur ↦ iterLayer cur (boundAt (m - (s + 1)))) t)
          (boundAt (m - (t + 1))) = _
      rw [ih (Nat.le_of_succ_le ht)]
      have hb : boundAt (m - t) = stepBound (boundAt (m - (t + 1))) := by
        dsimp only [boundAt]; rw [show m - t = (m - (t + 1)) + 1 by omega,
          Function.iterate_succ_apply']
      rw [hb, hiterLayer_spec, Function.iterate_succ_apply']
  have hfinal : runLayers (m, (q m).map A) = (List.range U₀).map (Θ^[m] A) := by
    simpa [runLayers, boundAt] using hrec m le_rfl
  dsimp only [e]; rw [hfinal]
  have hqΨ_eq : ((qΨ j).map fun x ↦ ((List.range U₀).map (Θ^[m] A)).getD x false) =
      (qΨ j).map (Θ^[m] A) := List.map_congr_left fun x hx ↦ by
    have hxU : x < U₀ := lt_listQueryBound_of_mem hx
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hxU]
  rw [hqΨ_eq, hΨ_eq]

/-- Every total computable functional is continuous for the product topology on `ℕ → Bool`. -/
@[continuity, fun_prop] theorem continuous {Φ : (ℕ → Bool) → (ℕ → Bool)}
    (hΦ : IsTTFunctional Φ) : Continuous Φ := by
  obtain ⟨q, e, _, _, hΦ_eq⟩ := isTTFunctional_iff_exists_queries.1 hΦ
  refine continuous_pi fun n ↦ IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).2 fun Y ↦ ?_
  filter_upwards [(PiNat.isOpen_cylinder _ Y (listQueryBound (q n))).mem_nhds
    (PiNat.self_mem_cylinder Y (listQueryBound (q n)))] with Z hZ
  rw [hΦ_eq Z n, hΦ_eq Y n]
  exact congrArg (e n) (List.map_congr_left fun x hx ↦
    PiNat.mem_cylinder_iff.1 hZ x (lt_listQueryBound_of_mem hx))

/-- Every total computable functional maps computable sequences to computable sequences. -/
theorem computable_apply {Φ : (ℕ → Bool) → (ℕ → Bool)} (hΦ : IsTTFunctional Φ)
    {X : ℕ → Bool} (hX : Computable X) : Computable (Φ X) := by
  obtain ⟨q, e, hq, he, hΦ_eq⟩ := isTTFunctional_iff_exists_queries.1 hΦ
  exact (he.comp Computable.id (computable_list_map hq (hX.comp Computable.snd).to₂)).of_eq
    fun n ↦ (hΦ_eq X n).symm

/-- **Cylinder Left-Inverse Theorem**: if a total computable functional `Λ` is injective on a basic
clopen cylinder `PiNat.wordCylinder τ`, there exists a total computable functional `Γ` satisfying
`Γ (Λ Z) = Z` for every `Z ∈ PiNat.wordCylinder τ`. -/
theorem exists_leftInverse_on_wordCylinder {Λ : (ℕ → Bool) → (ℕ → Bool)}
    (hΛ : IsTTFunctional Λ) (τ : List Bool) (hinj : Set.InjOn Λ (PiNat.wordCylinder τ)) :
    ∃ Γ, IsTTFunctional Γ ∧ ∀ Z ∈ PiNat.wordCylinder τ, Γ (Λ Z) = Z := by
  obtain ⟨qΛ, eΛ, hqΛ, heΛ, hΛ_eq⟩ := isTTFunctional_iff_exists_queries.1 hΛ
  let M : ℕ → ℕ → ℕ := fun n L ↦
    max (max τ.length (n + 1)) (listQueryBound (((List.range L).map qΛ).flatten))
  have hM : Computable₂ M := (Primrec.nat_max.to_comp.comp
    (Primrec.nat_max.to_comp.comp (Computable.const τ.length) (Computable.succ.comp Computable.fst))
    ((computable_range_queryBound hqΛ).comp Computable.snd)).to₂
  let inTau : ℕ → Bool := fun m ↦
    (List.range τ.length).all fun i ↦ m.testBit i == τ.getD i false
  have hinTau : Computable inTau := computable_list_all (Computable.const (List.range τ.length))
    (cBeq (Primrec.nat_testBit.to_comp.comp Computable.fst Computable.snd)
      ((Primrec.list_getD false).to_comp.comp (Computable.const τ) Computable.snd)).to₂
  have hinTau_iff (m : ℕ) : inTau m = true ↔ m.testBit ∈ PiNat.wordCylinder τ := by
    simp only [inTau, List.all_eq_true, List.mem_range, beq_iff_eq, PiNat.mem_wordCylinder_iff]
    exact ⟨fun h i hi ↦ by simpa [List.getD_eq_getElem?_getD, hi] using h i hi,
      fun h i hi ↦ by simp [List.getD_eq_getElem?_getD, hi, h i hi]⟩
  let evalCode : ℕ → ℕ → Bool := fun m i ↦ eΛ i ((qΛ i).map m.testBit)
  have hevalCode : Computable₂ evalCode := (heΛ.comp Computable.snd
    (computable_list_map (hqΛ.comp Computable.snd) (Primrec.nat_testBit.to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd).to₂)).to₂
  let sep : ℕ → ℕ → Bool := fun n L ↦ (List.range (2 ^ M n L)).all fun m₀ ↦
    (List.range (2 ^ M n L)).all fun m₁ ↦ !(inTau m₀ && inTau m₁ && !m₀.testBit n &&
      m₁.testBit n && (List.range L).all fun i ↦ evalCode m₀ i == evalCode m₁ i)
  have hsep : Computable₂ sep := by
    have hB : Computable (fun p : ℕ × ℕ ↦ List.range (2 ^ M p.1 p.2)) :=
      Primrec.list_range.to_comp.comp (Primrec.nat_pow.to_comp.comp (Computable.const 2) hM)
    have hm₀ : Computable (fun w : ((ℕ × ℕ) × ℕ) × ℕ ↦ w.1.2) := Computable.snd.comp Computable.fst
    have hm₁ : Computable (fun w : ((ℕ × ℕ) × ℕ) × ℕ ↦ w.2) := Computable.snd
    have hn : Computable (fun w : ((ℕ × ℕ) × ℕ) × ℕ ↦ w.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have heqL := computable_list_all
      (Primrec.list_range.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (cBeq (hevalCode.comp (hm₀.comp Computable.fst) Computable.snd)
        (hevalCode.comp (hm₁.comp Computable.fst) Computable.snd)).to₂
    have hbody := cNot <| cAnd (cAnd (cAnd (cAnd (hinTau.comp hm₀) (hinTau.comp hm₁))
      (cNot (Primrec.nat_testBit.to_comp.comp hm₀ hn)))
      (Primrec.nat_testBit.to_comp.comp hm₁ hn)) heqL
    exact (computable_list_all hB
      (computable_list_all (hB.comp Computable.fst) hbody.to₂).to₂).to₂
  have hex_sep : ∀ n : ℕ, ∃ L : ℕ, sep n L = true := fun n ↦ by
    let C : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun L ↦
      ((Prod.fst ⁻¹' PiNat.wordCylinder τ) ∩ (Prod.snd ⁻¹' PiNat.wordCylinder τ)) ∩
        (({p | p.1 n = false} ∩ {p | p.2 n = true}) ∩
          ⋂ i ∈ Finset.range L, {p | Λ p.1 i = Λ p.2 i})
    have hC_closed (L : ℕ) : IsClosed (C L) :=
      (((PiNat.isClosed_wordCylinder τ).preimage continuous_fst).inter
        ((PiNat.isClosed_wordCylinder τ).preimage continuous_snd)).inter <|
        ((isClosed_eq ((continuous_apply n).comp continuous_fst) continuous_const).inter
          (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_const)).inter <|
        isClosed_biInter fun i _ ↦ isClosed_eq
          ((continuous_apply i).comp (hΛ.continuous.comp continuous_fst))
          ((continuous_apply i).comp (hΛ.continuous.comp continuous_snd))
    have hC_anti : Antitone C := fun _ _ hL _ hp ↦ ⟨hp.1, hp.2.1, Set.mem_biInter fun i hi ↦
      Set.mem_iInter₂.1 hp.2.2 i (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hL))⟩
    have hC_empty : (⋂ L : ℕ, C L) = ∅ := by
      ext ⟨Z₀, Z₁⟩; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]; intro hall
      have h0 := hall 0; have hZeq := hinj h0.1.1 h0.1.2 (funext fun i ↦
        Set.mem_iInter₂.1 (hall (i + 1)).2.2 i (Finset.mem_range.2 (Nat.lt_succ_self i)))
      exact Bool.false_ne_true (h0.2.1.1.symm.trans (congrFun hZeq n |>.trans h0.2.1.2))
    obtain ⟨t, ht⟩ :=
      isCompact_univ.elim_finite_subfamily_closed C hC_closed (by simp [hC_empty])
    have ht_empty : (⋂ i ∈ t, C i) = ∅ := by simpa using ht
    let L := t.sup _root_.id
    have hCL_empty : C L = ∅ := Set.subset_empty_iff.1 fun p hp ↦ by
      rw [← ht_empty]; exact Set.mem_biInter fun i hi ↦
        hC_anti (Finset.le_sup (f := _root_.id) hi) hp
    refine ⟨L, List.all_eq_true.2 fun m₀ _ ↦ List.all_eq_true.2 fun m₁ _ ↦ ?_⟩
    cases ht₀ : inTau m₀ <;> cases ht₁ : inTau m₁ <;> cases hn₀ : m₀.testBit n <;>
      cases hn₁ : m₁.testBit n <;>
      cases hall : ((List.range L).all fun i ↦ evalCode m₀ i == evalCode m₁ i) <;> try rfl
    exfalso
    have hmem : (m₀.testBit, m₁.testBit) ∈ C L := ⟨⟨(hinTau_iff m₀).1 ht₀, (hinTau_iff m₁).1 ht₁⟩,
      ⟨hn₀, hn₁⟩, Set.mem_biInter fun i hi ↦ by
        simpa [evalCode, ← hΛ_eq, beq_iff_eq] using
          List.all_eq_true.1 hall i (List.mem_range.2 (Finset.mem_range.1 hi))⟩
    rw [hCL_empty] at hmem; exact hmem
  obtain ⟨Lfn, hLfn, hLfn_spec⟩ := exists_computable_nat_find hsep hex_sep
  let qΓ : ℕ → List ℕ := fun n ↦ List.range (Lfn n)
  let eΓ : ℕ → List Bool → Bool := fun n bs ↦ (List.range (2 ^ M n (Lfn n))).any fun m ↦
    inTau m && m.testBit n &&
      ((List.range (Lfn n)).all fun i ↦ evalCode m i == bs.getD i false)
  have hlist : Computable (fun p : ℕ × List Bool ↦ List.range (2 ^ M p.1 (Lfn p.1))) :=
    Primrec.list_range.to_comp.comp (Primrec.nat_pow.to_comp.comp (Computable.const 2)
      (hM.comp Computable.fst (hLfn.comp Computable.fst)))
  have hpref := computable_list_all
    (Primrec.list_range.to_comp.comp (hLfn.comp (Computable.fst.comp Computable.fst)))
    (cBeq (hevalCode.comp (Computable.snd.comp Computable.fst) Computable.snd)
      ((Primrec.list_getD false).to_comp.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)).to₂
  have heΓ : Computable₂ eΓ := (computable_list_any hlist
    (cAnd (cAnd (hinTau.comp Computable.snd)
      (Primrec.nat_testBit.to_comp.comp Computable.snd
        (Computable.fst.comp Computable.fst))) hpref).to₂).to₂
  refine ⟨fun W n ↦ eΓ n ((qΓ n).map W), isTTFunctional_iff_exists_queries.2
    ⟨qΓ, eΓ, Primrec.list_range.to_comp.comp hLfn, heΓ, fun _ _ ↦ rfl⟩,
    fun Z hZ ↦ funext fun n ↦ ?_⟩
  obtain ⟨mZ, hmZ_lt, hmZ_eq⟩ := exists_lt_two_pow_testBit_eq Z (M n (Lfn n))
  have hmZ_tau : inTau mZ = true := (hinTau_iff mZ).2 <| PiNat.mem_wordCylinder_iff.2 fun i hi ↦
    (hmZ_eq i (hi.trans_le ((le_max_left _ _).trans (le_max_left _ _)))).trans
      (PiNat.mem_wordCylinder_iff.1 hZ i hi)
  have hmZ_n : mZ.testBit n = Z n :=
    hmZ_eq n ((Nat.lt_succ_self n).trans_le ((le_max_right _ _).trans (le_max_left _ _)))
  have hmZ_eval (i : ℕ) (hi : i < Lfn n) : evalCode mZ i = Λ Z i := by
    dsimp only [evalCode]; rw [hΛ_eq Z i]
    exact congrArg (eΛ i) (List.map_congr_left fun x hx ↦
      hmZ_eq x ((lt_range_queryBound hi hx).trans_le (le_max_right _ _)))
  dsimp only [eΓ, qΓ]; cases hZn : Z n
  · rw [Bool.eq_false_iff]; intro htrue
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at htrue
    obtain ⟨m, hm_lt, ⟨hm_tau, hm_n⟩, hm_pref⟩ := htrue
    have hcontra := List.all_eq_true.1
      (List.all_eq_true.1 (hLfn_spec n) mZ (List.mem_range.2 hmZ_lt))
      m (List.mem_range.2 hm_lt)
    have heq_all : ((List.range (Lfn n)).all fun i ↦ evalCode mZ i == evalCode m i) = true :=
      List.all_eq_true.2 fun i hi ↦ by
        have hi' := List.mem_range.1 hi; rw [beq_iff_eq, hmZ_eval i hi', hm_pref i hi']
        simp [List.getD_eq_getElem?_getD, List.getElem?_range hi']
    rw [hmZ_tau, hm_tau, hmZ_n, hZn, hm_n, heq_all] at hcontra; simp at hcontra
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq]
    refine ⟨mZ, hmZ_lt, ⟨hmZ_tau, hmZ_n.trans hZn⟩, fun i hi ↦ ?_⟩
    rw [hmZ_eval i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

end IsTTFunctional

/-- Preorder relation instance on `Set ℕ` for `TruthTableReducible`. -/
instance truthTableReducible_instIsPreorder : IsPreorder (Set ℕ) TruthTableReducible where

/-- **Nerode's theorem for subsets of `ℕ`**: `A` is truth-table reducible to `B` if and only if
`Φ (setToCantor B) = setToCantor A` for some total computable functional
`Φ : (ℕ → Bool) → (ℕ → Bool)`. -/
theorem truthTableReducible_iff_exists_isTTFunctional {A B : Set ℕ} :
    TruthTableReducible A B ↔ ∃ Φ, IsTTFunctional Φ ∧ Φ (setToCantor B) = setToCantor A := by
  conv_lhs => rw [← cantorToSet_setToCantor A, ← cantorToSet_setToCantor B]
  exact truthTableReducible_cantorToSet_iff_exists_isTTFunctional

/-! ### Truth-table equivalence, truth-table degrees, and comparison homomorphisms -/

/-- Truth-table equivalence `A ≡_tt B`, defined as mutual `TruthTableReducible` reducibility. -/
@[expose] def TruthTableEquivalent (A B : Set ℕ) : Prop := AntisymmRel TruthTableReducible A B

section TruthTableEquivalenceLemmas
variable {A A' B B' C : Set ℕ}

theorem truthTableEquivalent_def (A B : Set ℕ) :
    TruthTableEquivalent A B = AntisymmRel TruthTableReducible A B := by rfl

@[grind =] theorem truthTableEquivalent_iff :
    TruthTableEquivalent A B ↔ TruthTableReducible A B ∧ TruthTableReducible B A := by
  exact Iff.rfl

@[refl] theorem truthTableEquivalent_refl (A : Set ℕ) : TruthTableEquivalent A A :=
  AntisymmRel.refl TruthTableReducible A

@[symm] theorem TruthTableEquivalent.symm (h : TruthTableEquivalent A B) :
    TruthTableEquivalent B A := AntisymmRel.symm h

@[trans] theorem TruthTableEquivalent.trans (hAB : TruthTableEquivalent A B)
    (hBC : TruthTableEquivalent B C) : TruthTableEquivalent A C := AntisymmRel.trans hAB hBC

/-- Truth-table equivalent sets have Turing equivalent characteristic oracles. -/
theorem TruthTableEquivalent.turingEquivalent_oracle (h : TruthTableEquivalent A B) :
    A.oracle ≡ᵀ B.oracle := ⟨h.1.turingReducible_oracle, h.2.turingReducible_oracle⟩

/-- Every subset of `ℕ` is truth-table equivalent to its complement. -/
theorem truthTableEquivalent_compl (A : Set ℕ) : TruthTableEquivalent Aᶜ A :=
  ⟨truthTableReducible_compl A, by simpa only [compl_compl] using truthTableReducible_compl Aᶜ⟩

/-- Left projection `A ≤_tt A.turingJoin B` into the parity join. -/
theorem truthTableReducible_turingJoin_left (A B : Set ℕ) :
    TruthTableReducible A (A.turingJoin B) := by
  rw [Set.turingJoin_eq_join]; exact Set.oneOneReducible_join_left.truthTableReducible

/-- Right projection `B ≤_tt A.turingJoin B` into the parity join. -/
theorem truthTableReducible_turingJoin_right (A B : Set ℕ) :
    TruthTableReducible B (A.turingJoin B) := by
  rw [Set.turingJoin_eq_join]; exact Set.oneOneReducible_join_right.truthTableReducible

/-- Least-upper-bound property of `Set.turingJoin` for `TruthTableReducible`. -/
theorem turingJoin_truthTableReducible (hA : TruthTableReducible A C)
    (hB : TruthTableReducible B C) : TruthTableReducible (A.turingJoin B) C := by
  obtain ⟨Φ, hΦ, hΦC⟩ := truthTableReducible_iff_exists_isTTFunctional.1 hA
  obtain ⟨Ψ, hΨ, hΨC⟩ := truthTableReducible_iff_exists_isTTFunctional.1 hB
  refine truthTableReducible_iff_exists_isTTFunctional.2
    ⟨fun Y ↦ cantorJoin (Φ Y) (Ψ Y), hΦ.cantorJoin hΨ, ?_⟩
  dsimp only; rw [hΦC, hΨC, setToCantor_turingJoin]

/-- `Set.turingJoin` respects `TruthTableEquivalent` in both arguments. -/
theorem TruthTableEquivalent.turingJoin (hA : TruthTableEquivalent A A')
    (hB : TruthTableEquivalent B B') :
    TruthTableEquivalent (A.turingJoin B) (A'.turingJoin B') :=
  ⟨turingJoin_truthTableReducible (hA.1.trans (truthTableReducible_turingJoin_left A' B'))
      (hB.1.trans (truthTableReducible_turingJoin_right A' B')),
    turingJoin_truthTableReducible (hA.2.trans (truthTableReducible_turingJoin_left A B))
      (hB.2.trans (truthTableReducible_turingJoin_right A B))⟩

end TruthTableEquivalenceLemmas

/-- The type $\mathcal{D}_{\mathrm{tt}}$ of **truth-table degrees**, defined as the quotient of
`Set ℕ` by `TruthTableEquivalent` (`Antisymmetrization (Set ℕ) TruthTableReducible`). -/
abbrev TruthTableDegree : Type := Antisymmetrization (Set ℕ) TruthTableReducible

namespace TruthTableDegree
variable {A B : Set ℕ} {X Y : ℕ → Bool}

/-- Partial order on `TruthTableDegree` induced by `TruthTableReducible`. -/
instance instPartialOrder : PartialOrder TruthTableDegree where
  le := Quotient.lift₂ TruthTableReducible fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl d := Quotient.inductionOn' d truthTableReducible_refl
  le_trans d₁ d₂ d₃ := Quotient.inductionOn₃' d₁ d₂ d₃ fun _ _ _ ↦ TruthTableReducible.trans
  le_antisymm d₁ d₂ := Quotient.inductionOn₂' d₁ d₂ fun _ _ h₁ h₂ ↦ Quotient.sound' ⟨h₁, h₂⟩

/-- The truth-table degree of a subset `A : Set ℕ`. -/
def ofSet (A : Set ℕ) : TruthTableDegree := toAntisymmetrization TruthTableReducible A

theorem ofSet_def (A : Set ℕ) : ofSet A = toAntisymmetrization TruthTableReducible A := by rfl

@[elab_as_elim] protected theorem ind {motive : TruthTableDegree → Prop}
    (h : ∀ A : Set ℕ, motive (ofSet A)) (d : TruthTableDegree) : motive d :=
  Quotient.inductionOn' d h

@[simp, grind =] theorem ofSet_le_ofSet_iff :
    ofSet A ≤ ofSet B ↔ TruthTableReducible A B := by exact Iff.rfl

@[simp, grind =] theorem ofSet_eq_ofSet_iff : ofSet A = ofSet B ↔ TruthTableEquivalent A B :=
  toAntisymmetrization_eq TruthTableReducible A B

@[simp, grind =] theorem ofSet_compl (A : Set ℕ) : ofSet Aᶜ = ofSet A :=
  ofSet_eq_ofSet_iff.2 (truthTableEquivalent_compl A)

/-- The truth-table degree `ofSet (cantorToSet X)` of a Cantor sequence `X : ℕ → Bool`. -/
def ofCantor (X : ℕ → Bool) : TruthTableDegree := ofSet (cantorToSet X)

theorem ofCantor_def (X : ℕ → Bool) : ofCantor X = ofSet (cantorToSet X) := by rfl

@[simp, grind =] theorem ofCantor_setToCantor (A : Set ℕ) :
    ofCantor (setToCantor A) = ofSet A := by
  rw [ofCantor_def, cantorToSet_setToCantor A]

/-- `TruthTableDegree.ofCantor` is surjective onto `TruthTableDegree`. -/
theorem ofCantor_surjective : Function.Surjective ofCantor :=
  fun d ↦ TruthTableDegree.ind (fun A ↦ ⟨setToCantor A, ofCantor_setToCantor A⟩) d

@[simp, grind =] theorem ofCantor_le_ofCantor_iff :
    ofCantor X ≤ ofCantor Y ↔ TruthTableReducible (cantorToSet X) (cantorToSet Y) := by
  exact Iff.rfl

/-- Nerode characterization of `ofCantor X ≤ ofCantor Y` via `IsTTFunctional`. -/
theorem ofCantor_le_ofCantor_iff_exists_isTTFunctional :
    ofCantor X ≤ ofCantor Y ↔ ∃ Φ, IsTTFunctional Φ ∧ Φ Y = X :=
  truthTableReducible_cantorToSet_iff_exists_isTTFunctional

@[simp, grind =] theorem ofCantor_eq_ofCantor_iff :
    ofCantor X = ofCantor Y ↔ TruthTableEquivalent (cantorToSet X) (cantorToSet Y) :=
  ofSet_eq_ofSet_iff

/-- Upper semilattice structure on `TruthTableDegree` with supremum induced by `Set.turingJoin`. -/
instance instSemilatticeSup : SemilatticeSup TruthTableDegree where
  sup := Quotient.map₂ Set.turingJoin fun _ _ hA _ _ hB ↦ TruthTableEquivalent.turingJoin hA hB
  le_sup_left a b := Quotient.inductionOn₂' a b truthTableReducible_turingJoin_left
  le_sup_right a b := Quotient.inductionOn₂' a b truthTableReducible_turingJoin_right
  sup_le a b c := Quotient.inductionOn₃' a b c fun _ _ _ ↦ turingJoin_truthTableReducible

@[simp, grind =] theorem ofSet_sup_ofSet (A B : Set ℕ) :
    ofSet A ⊔ ofSet B = ofSet (A.turingJoin B) := by rfl

theorem ofSet_turingJoin (A B : Set ℕ) : ofSet (A.turingJoin B) = ofSet A ⊔ ofSet B := by rfl

@[simp, grind =] theorem ofCantor_cantorJoin (X Y : ℕ → Bool) :
    ofCantor (PaperLib.Computability.cantorJoin X Y) = ofCantor X ⊔ ofCantor Y := by
  rw [ofCantor_def, cantorToSet_cantorJoin, ofSet_turingJoin, ← ofCantor_def, ← ofCantor_def]

/-- Least element `⊥ = ofSet ∅` on `TruthTableDegree`, consisting of all computable sets. -/
instance instOrderBot : OrderBot TruthTableDegree where
  bot := ofSet ∅
  bot_le d := TruthTableDegree.ind (fun B ↦ ofSet_le_ofSet_iff.2
    (truthTableReducible_of_computablePred (Set.computablePred_of_finite Set.finite_empty) B)) d

theorem bot_def : (⊥ : TruthTableDegree) = ofSet ∅ := by rfl

@[simp, grind =] theorem ofSet_empty : ofSet ∅ = ⊥ := by rfl

@[simp, grind =] theorem ofCantor_false : ofCantor (fun _ ↦ false) = ⊥ := by
  rw [ofCantor_def, cantorToSet_false, ofSet_empty]

@[simp, grind =] theorem ofSet_eq_bot_iff : ofSet A = ⊥ ↔ ComputablePred (· ∈ A) := by
  rw [eq_bot_iff, bot_def, ofSet_le_ofSet_iff]
  exact ⟨fun h ↦ (Set.turingReducible_empty_iff A).1 h.turingReducible_oracle,
    fun h ↦ truthTableReducible_of_computablePred h ∅⟩

@[simp, grind =] theorem ofCantor_eq_bot_iff : ofCantor X = ⊥ ↔ Computable X := by
  rw [ofCantor_def, ofSet_eq_bot_iff, computable_iff_computablePred_cantorToSet]

/-- Every set `Z : Set ℕ` has truth-table degree strictly below its Turing jump `Z.jump`. -/
theorem ofSet_lt_ofSet_jump (Z : Set ℕ) : ofSet Z < ofSet Z.jump :=
  lt_iff_le_not_ge.2 ⟨Z.oneOneReducible_jump.truthTableReducible, not_jump_truthTableReducible Z⟩

/-- For every `Z : Set ℕ`, `⊥ < ofSet Z.jump` in `TruthTableDegree`. -/
theorem bot_lt_ofSet_jump (Z : Set ℕ) : ⊥ < ofSet Z.jump := bot_le.trans_lt (ofSet_lt_ofSet_jump Z)

/-- `TruthTableDegree` is nontrivial (`⊥ < ofSet (∅ : Set ℕ).jump`). -/
instance instNontrivial : Nontrivial TruthTableDegree :=
  ⟨⟨⊥, ofSet (∅ : Set ℕ).jump, (bot_lt_ofSet_jump ∅).ne⟩⟩

/-- Prepending any finite binary word `σ : List Bool` preserves the truth-table degree of `X`. -/
@[simp, grind =] theorem ofCantor_prependWord (σ : List Bool) (X : ℕ → Bool) :
    ofCantor (PiNat.prependWord σ X) = ofCantor X :=
  le_antisymm (ofCantor_le_ofCantor_iff_exists_isTTFunctional.2
      ⟨PiNat.prependWord σ, IsTTFunctional.prependWord σ, rfl⟩)
    (ofCantor_le_ofCantor_iff_exists_isTTFunctional.2
      ⟨PiNat.shift^[σ.length], IsTTFunctional.shift.iterate σ.length,
        PiNat.shift_iterate_prependWord σ X⟩)

/-- Applying the one-sided shift `PiNat.shift` preserves the truth-table degree of `X`. -/
@[simp, grind =] theorem ofCantor_shift (X : ℕ → Bool) : ofCantor (PiNat.shift X) = ofCantor X := by
  conv_rhs => rw [← PiNat.headTail_zero_shift X, PiNat.headTail_eq_prependWord]
  exact (ofCantor_prependWord [X 0] (PiNat.shift X)).symm

/-- For every truth-table degree `d`, `{X : ℕ → Bool | ofCantor X ≤ d}` is countable. -/
theorem countable_ofCantor_le (d : TruthTableDegree) :
    {X : ℕ → Bool | ofCantor X ≤ d}.Countable := by
  obtain ⟨Y, rfl⟩ := ofCantor_surjective d
  refine (countable_setOf_isTTFunctional.image fun Φ ↦ Φ Y).mono fun X hX ↦ ?_
  obtain ⟨Φ, hΦ, rfl⟩ := ofCantor_le_ofCantor_iff_exists_isTTFunctional.1 hX; exact ⟨Φ, hΦ, rfl⟩

/-- Every truth-table equivalence class `ofCantor ⁻¹' {d}` in Cantor space is countable. -/
theorem countable_preimage_ofCantor (d : TruthTableDegree) : (ofCantor ⁻¹' {d}).Countable :=
  (countable_ofCantor_le d).mono fun _ h ↦ le_of_eq h

/-- Every principal ideal `Set.Iic d` in `TruthTableDegree` is countable. -/
theorem countable_Iic (d : TruthTableDegree) : (Set.Iic d : Set TruthTableDegree).Countable := by
  refine ((countable_ofCantor_le d).image ofCantor).mono fun c hc ↦ ?_
  obtain ⟨X, rfl⟩ := ofCantor_surjective c; exact ⟨X, hc, rfl⟩

/-- **Countable-family avoidance**: every countable set `S` of truth-table degrees omits some
`ofCantor X` from its downward closure. -/
theorem exists_cantor_not_le_of_countable {S : Set TruthTableDegree} (hS : S.Countable) :
    ∃ X : ℕ → Bool, ∀ d ∈ S, ¬ ofCantor X ≤ d := by
  obtain ⟨F, hF⟩ := Set.countable_iff_exists_subset_range.1
    (hS.biUnion fun d _ ↦ countable_ofCantor_le d)
  refine ⟨fun n ↦ !F n n, fun d hd hle ↦ ?_⟩
  obtain ⟨n, hn⟩ := hF (Set.mem_biUnion hd hle)
  have hnn := congrFun hn n; cases hval : F n n <;> simp [hval] at hnn

/-- The poset `TruthTableDegree` is uncountable. -/
instance instUncountable : Uncountable TruthTableDegree :=
  not_countable_iff.1 fun _ ↦ let ⟨X, hX⟩ := exists_cantor_not_le_of_countable Set.countable_univ
    hX (ofCantor X) trivial le_rfl

/-- `TruthTableDegree` has no maximal element. -/
instance instNoMaxOrder : NoMaxOrder TruthTableDegree :=
  ⟨fun d ↦ let ⟨X, hX⟩ := exists_cantor_not_le_of_countable (Set.countable_singleton d)
    have hnot : ¬ ofCantor X ≤ d := hX d rfl
    ⟨d ⊔ ofCantor X,
      lt_iff_le_not_ge.2 ⟨le_sup_left, fun hle ↦ hnot (le_sup_right.trans hle)⟩⟩⟩

/-- Canonical bottom- and supremum-preserving homomorphism `TruthTableDegree → TuringDegree`. -/
noncomputable def toTuringDegree : SupBotHom TruthTableDegree TuringDegree where
  toFun := Quotient.lift TuringDegree.ofSet fun _ _ h ↦
    TuringDegree.ofSet_eq_ofSet_iff.2 (TruthTableEquivalent.turingEquivalent_oracle h)
  map_sup' d₁ d₂ :=
    Quotient.inductionOn₂' d₁ d₂ fun A B ↦ (TuringDegree.ofSet_sup_ofSet A B).symm
  map_bot' := TuringDegree.ofSet_empty

theorem toTuringDegree_def (d : TruthTableDegree) :
    toTuringDegree d = Quotient.lift TuringDegree.ofSet (fun _ _ h ↦
      TuringDegree.ofSet_eq_ofSet_iff.2 (TruthTableEquivalent.turingEquivalent_oracle h)) d := by
  rfl

@[simp, grind =] theorem toTuringDegree_ofSet (A : Set ℕ) :
    toTuringDegree (ofSet A) = TuringDegree.ofSet A := by rfl

@[simp, grind =] theorem toTuringDegree_ofCantor (X : ℕ → Bool) :
    toTuringDegree (ofCantor X) = TuringDegree.ofSet (cantorToSet X) := by rfl

/-- `TruthTableDegree.toTuringDegree` is monotone. -/
theorem toTuringDegree_mono : Monotone toTuringDegree := OrderHomClass.mono toTuringDegree

@[simp, grind =] theorem toTuringDegree_eq_bot_iff {d : TruthTableDegree} :
    toTuringDegree d = ⊥ ↔ d = ⊥ := by
  induction d using TruthTableDegree.ind with | h A =>
    rw [toTuringDegree_ofSet, TuringDegree.ofSet_eq_bot_iff, ofSet_eq_bot_iff]

/-- Every Turing degree in the range of `TruthTableDegree.toTuringDegree` is total. -/
theorem isTotal_toTuringDegree (d : TruthTableDegree) : (toTuringDegree d).IsTotal :=
  TruthTableDegree.ind (fun A ↦ TuringDegree.isTotal_ofSet A) d

/-- The range of `TruthTableDegree.toTuringDegree` is the set of total Turing degrees. -/
theorem range_toTuringDegree : Set.range toTuringDegree = {d : TuringDegree | d.IsTotal} := by
  ext d; simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ isTotal_toTuringDegree c,
    fun hd ↦ let ⟨A, hA⟩ := TuringDegree.isTotal_iff.1 hd; ⟨ofSet A, hA⟩⟩

end TruthTableDegree

namespace ManyOneDegree

open _root_.ManyOneDegree

private lemma lift_toTruthTable_mono :
    Monotone (fun d : _root_.ManyOneDegree ↦ d.liftOn TruthTableDegree.ofSet fun _ _ h ↦
      TruthTableDegree.ofSet_eq_ofSet_iff.2
        ⟨h.1.truthTableReducible, h.2.truthTableReducible⟩) :=
  fun d₁ d₂ h ↦ by
    induction d₁ using _root_.ManyOneDegree.ind_on with | h A
    induction d₂ using _root_.ManyOneDegree.ind_on with | h B
    simpa only [_root_.ManyOneDegree.liftOn_eq, TruthTableDegree.ofSet_le_ofSet_iff] using
      (of_le_of.1 h).truthTableReducible

/-- Canonical supremum-preserving homomorphism `ManyOneDegree → TruthTableDegree`. -/
def toTruthTableDegree : SupHom _root_.ManyOneDegree TruthTableDegree where
  toFun d := d.liftOn TruthTableDegree.ofSet fun _ _ h ↦
    TruthTableDegree.ofSet_eq_ofSet_iff.2 ⟨h.1.truthTableReducible, h.2.truthTableReducible⟩
  map_sup' d₁ d₂ := by
    refine le_antisymm ?_ (lift_toTruthTable_mono.le_map_sup d₁ d₂)
    induction d₁ using _root_.ManyOneDegree.ind_on with | h A
    induction d₂ using _root_.ManyOneDegree.ind_on with | h B
    have hle : of A ⊔ of B ≤ of (A.join B) :=
      sup_le (of_le_of.2 Set.oneOneReducible_join_left.to_many_one)
        (of_le_of.2 Set.oneOneReducible_join_right.to_many_one)
    simpa only [_root_.ManyOneDegree.liftOn_eq, ← Set.turingJoin_eq_join,
      TruthTableDegree.ofSet_turingJoin] using lift_toTruthTable_mono hle

theorem toTruthTableDegree_def (d : _root_.ManyOneDegree) :
    toTruthTableDegree d = d.liftOn TruthTableDegree.ofSet (fun _ _ h ↦
      TruthTableDegree.ofSet_eq_ofSet_iff.2
        ⟨h.1.truthTableReducible, h.2.truthTableReducible⟩) := by
  rfl

@[simp, grind =] theorem toTruthTableDegree_of {α : Type*} [Primcodable α] [Inhabited α]
    (p : Set α) : toTruthTableDegree (of p) = TruthTableDegree.ofSet (toNat p) := by
  rw [of_eq_of.2 (toNat_manyOneEquiv (p := p)).symm, toTruthTableDegree_def,
    _root_.ManyOneDegree.liftOn_eq]

@[grind =] theorem toTruthTableDegree_of_nat (A : Set ℕ) :
    toTruthTableDegree (of A) = TruthTableDegree.ofSet A := by
  simp only [toTruthTableDegree_of, toNat_nat]

/-- `PaperLib.Computability.ManyOneDegree.toTruthTableDegree` is monotone. -/
theorem toTruthTableDegree_mono : Monotone toTruthTableDegree :=
  OrderHomClass.mono toTruthTableDegree

/-- `PaperLib.Computability.ManyOneDegree.toTruthTableDegree` is surjective. -/
theorem toTruthTableDegree_surjective : Function.Surjective toTruthTableDegree :=
  fun d ↦ TruthTableDegree.ind (fun A ↦ ⟨of A, toTruthTableDegree_of_nat A⟩) d

/-- `PaperLib.Computability.ManyOneDegree.toTruthTableDegree` is not injective
(`(∅ : Set ℕ).jump` vs its complement). -/
theorem not_injective_toTruthTableDegree : ¬ Function.Injective toTruthTableDegree :=
  fun hinj ↦
    of_jump_empty_ne_of_compl_jump_empty <| hinj <| by
      rw [toTruthTableDegree_of_nat, toTruthTableDegree_of_nat, TruthTableDegree.ofSet_compl]

/-- Composing `PaperLib.Computability.ManyOneDegree.toTruthTableDegree` with
`PaperLib.Computability.TruthTableDegree.toTuringDegree` recovers
`ManyOneDegree.toTuringDegree`. -/
@[simp, grind =] theorem toTuringDegree_toTruthTableDegree (d : _root_.ManyOneDegree) :
    TruthTableDegree.toTuringDegree (toTruthTableDegree d) = d.toTuringDegree := by
  induction d using _root_.ManyOneDegree.ind_on with | h A =>
    rw [toTruthTableDegree_of_nat, TruthTableDegree.toTuringDegree_ofSet,
      _root_.ManyOneDegree.toTuringDegree_of_nat]

end ManyOneDegree

end PaperLib.Computability
