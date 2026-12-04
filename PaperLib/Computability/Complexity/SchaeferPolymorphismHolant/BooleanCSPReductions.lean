module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.BooleanCSPComplexity

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Boolean CSP Hardness Reductions: Primitive-Positive Gadget Reductions from `NAE-3-SAT`

This module establishes the polynomial-time primitive-positive gadget reduction from canonical
monotone `NAE-3-SAT` (`Computability.mnae3SATLanguage`, `Computability.encodeMNAE3`) to
`cspLanguage L` under standard Lean axioms:

- **Equality-eliminated primitive-positive gadget reduction (`NAE-3-SAT ≤_m^p CSP(L)`)**:
  `manyOneReducible_nae3SAT_csp_of_ppGadget`, collapsing any equality atoms in a PP-definition
  of the ternary not-all-equal relation onto a finite quotient of variables (since `nae3Rel`
  separates distinct coordinates).

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.manyOneReducible_nae3SAT_csp_of_ppGadget`:
  polynomial-time many-one reduction `mnae3SATLanguage ≤_m^p cspLanguage L` from any
  primitive-positive definition of `nae3Rel` in `L`.

## References

- T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978), 216–226,
  doi:10.1145/800133.804350.
- L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and how to use them*, in *The Constraint
  Satisfaction Problem: Complexity and Approximability*, Dagstuhl Follow-Ups **7** (2017), 1–44,
  doi:10.4230/DFU.Vol7.15301.1.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

private def mnaeClauseAt {n : ℕ} (c : MNAE3Clause n) : Fin 3 → Fin n
  | ⟨0, _⟩ => c.1
  | ⟨1, _⟩ => c.2.1
  | ⟨2, _⟩ => c.2.2

private def mnaeClauseVar (Φ : MNAE3SATInstance) (j : ℕ) (a : Fin 3) : ℕ :=
  match a with
  | ⟨0, _⟩ => (Φ.clauses[j]?.map fun c ↦ c.1.val).getD 0
  | ⟨1, _⟩ => (Φ.clauses[j]?.map fun c ↦ c.2.1.val).getD 0
  | ⟨2, _⟩ => (Φ.clauses[j]?.map fun c ↦ c.2.2.val).getD 0

private lemma mnaeClauseVar_of_lt {Φ : MNAE3SATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (a : Fin 3) : mnaeClauseVar Φ j a = (mnaeClauseAt (Φ.clauses[j]'hj) a).1 := by
  fin_cases a <;> simp [mnaeClauseVar, mnaeClauseAt, hj]

private lemma computableInPolyTime_mnaeClauseVar (a : Fin 3) :
    ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit
      (fun p ↦ mnaeClauseVar p.1 p.2 a) := by
  fin_cases a
  · exact computableInPolyTime_clauseVar1_mnae3
  · exact computableInPolyTime_clauseVar2_mnae3
  · exact computableInPolyTime_clauseVar3_mnae3

/-- Equality-free primitive-positive gadget reduction from canonical monotone `NAE-3-SAT`
(`Computability.mnae3SATLanguage`) to `cspLanguage L`. Given any PP-definition of `nae3Rel` in `L`,
any equality atoms in the gadget are collapsed onto a finite quotient of variables (since `nae3Rel`
separates distinct coordinates), producing a direct polynomial-time many-one reduction. -/
theorem manyOneReducible_nae3SAT_csp_of_ppGadget (L : BoolCSPLang)
    {m p q : ℕ} (lhs rhs : Fin q → Fin 3 ⊕ Fin m) (ar : Fin p → ℕ)
    (rel : ∀ j : Fin p, Set (Fin (ar j) → Bool))
    (hmem : ∀ j : Fin p, rel j ∈ L.relSet (ar j))
    (args : ∀ j : Fin p, Fin (ar j) → Fin 3 ⊕ Fin m)
    (hiff : ∀ x : Fin 3 → Bool,
      ¬ (x 0 = x 1 ∧ x 1 = x 2) ↔
        ∃ y : Fin m → Bool,
          (∀ i : Fin q, Sum.elim x y (lhs i) = Sum.elim x y (rhs i)) ∧
          (∀ j : Fin p, (fun t ↦ Sum.elim x y (args j t)) ∈ rel j)) :
    PolyTimeManyOneReducible encodeMNAE3 (encodeBoolCSP L)
      mnae3SATLanguage (cspLanguage L) := by
  classical
  let E₀ : (Fin 3 ⊕ Fin m) → (Fin 3 ⊕ Fin m) → Prop :=
    fun u v ↦ ∃ i : Fin q, lhs i = u ∧ rhs i = v
  let E : (Fin 3 ⊕ Fin m) → (Fin 3 ⊕ Fin m) → Prop := Relation.EqvGen E₀
  have hinl_inj : ∀ a b : Fin 3, E (Sum.inl a) (Sum.inl b) → a = b := by
    intro a b hab
    by_contra hne
    let x : Fin 3 → Bool := fun t ↦ decide (t = a)
    have hx : ¬ (x 0 = x 1 ∧ x 1 = x 2) := by
      fin_cases a <;> fin_cases b <;> simp_all [x]
    rcases (hiff x).mp hx with ⟨y, heq, _⟩
    have hcong : ∀ u v, E u v → Sum.elim x y u = Sum.elim x y v := by
      intro u v huv
      induction huv with
      | rel _ _ h => rcases h with ⟨i, rfl, rfl⟩; exact heq i
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hcontra := hcong (Sum.inl a) (Sum.inl b) hab
    simp [x, Ne.symm hne] at hcontra
  let Q := Quot E₀
  let _ : Finite Q := Finite.of_surjective (Quot.mk E₀) Quot.exists_rep
  let _ : Fintype Q := Fintype.ofFinite Q
  let m' : ℕ := Fintype.card Q
  let eQ : Q ≃ Fin m' := Fintype.equivFin Q
  let φ : Fin 3 ⊕ Fin m → Fin 3 ⊕ Fin m' := fun u ↦
    if h : ∃ a : Fin 3, Quot.mk E₀ u = Quot.mk E₀ (Sum.inl a) then
      Sum.inl (Classical.choose h)
    else Sum.inr (eQ (Quot.mk E₀ u))
  have hφ_quot : ∀ u v, Quot.mk E₀ u = Quot.mk E₀ v → φ u = φ v := fun u v huv ↦ by
    simp only [φ, huv]
  have hφ_inl : ∀ a : Fin 3, φ (Sum.inl a) = Sum.inl a := fun a ↦ by
    have hex : ∃ b : Fin 3, Quot.mk E₀ (Sum.inl a) = Quot.mk E₀ (Sum.inl b) := ⟨a, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    congr 1
    exact (hinl_inj a _ (Quot.eq.mp (Classical.choose_spec hex))).symm
  have hq0 : ∀ x : Fin 3 → Bool,
      ¬ (x 0 = x 1 ∧ x 1 = x 2) ↔
        ∃ y' : Fin m' → Bool, ∀ j : Fin p, (fun t ↦ Sum.elim x y' (φ (args j t))) ∈ rel j := by
    intro x
    constructor
    · intro hx
      rcases (hiff x).mp hx with ⟨y, heq, hrel⟩
      let qfun : Q → Bool := Quot.lift (Sum.elim x y) fun _ _ ⟨i, h1, h2⟩ ↦ by
        rw [← h1, ← h2]; exact heq i
      let y' : Fin m' → Bool := fun c ↦ qfun (eQ.symm c)
      refine ⟨y', fun j ↦ ?_⟩
      have hpt : ∀ u, Sum.elim x y' (φ u) = Sum.elim x y u := fun u ↦ by
        by_cases h : ∃ a : Fin 3, Quot.mk E₀ u = Quot.mk E₀ (Sum.inl a)
        · simp only [φ, h, ↓reduceDIte, Sum.elim_inl]
          have hq := congrArg qfun (Classical.choose_spec h)
          simpa [qfun] using hq.symm
        · simp only [φ, h, ↓reduceDIte, Sum.elim_inr, y', Equiv.symm_apply_apply, qfun]
      convert hrel j using 1
      funext t; exact hpt (args j t)
    · rintro ⟨y', hrel⟩
      let y : Fin m → Bool := fun z ↦ Sum.elim x y' (φ (Sum.inr z))
      have hpt : ∀ u, Sum.elim x y u = Sum.elim x y' (φ u) := fun u ↦ by
        cases u with
        | inl a => simp [hφ_inl a]
        | inr z => rfl
      refine (hiff x).mpr ⟨y, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [hpt]
        exact congrArg (Sum.elim x y') (hφ_quot _ _ (Quot.sound ⟨i, rfl, rfl⟩))
      · convert hrel j using 1
        funext t; exact hpt (args j t)
  have hgSpec : ∀ j : Fin p, ∃ (i : Fin L.length) (h : L[i].1 = ar j),
      rel j = relOfEntry L[i] h := fun j ↦ by
    have hj := hmem j
    rw [L.relSet_def] at hj
    rcases hj with ⟨g, hg, har, hrel⟩
    rcases List.getElem_of_mem hg with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, har, hrel⟩
  choose gIdx hgAr hgRel using hgSpec
  let mkClause (Φ : MNAE3SATInstance) (cIdx : ℕ) (hc : cIdx < Φ.clauses.length) (k : Fin p) :
      Σ i : Fin L.length, Fin L[i].1 → Fin (Φ.numVars + Φ.clauses.length * m') :=
    ⟨gIdx k, fun t : Fin L[gIdx k].1 ↦
      match φ (args k (Fin.cast (hgAr k) t)) with
      | Sum.inl a => ⟨(mnaeClauseAt (Φ.clauses[cIdx]'hc) a).1, by omega⟩
      | Sum.inr z => ⟨Φ.numVars + cIdx * m' + z.1, by
          have hz := z.isLt
          have hm' : cIdx * m' + z.1 < Φ.clauses.length * m' := by
            calc cIdx * m' + z.1 < cIdx * m' + m' := by omega
              _ = (cIdx + 1) * m' := by ring
              _ ≤ Φ.clauses.length * m' := Nat.mul_le_mul_right m' hc
          omega⟩⟩
  let reduce (Φ : MNAE3SATInstance) : BoolCSPInstance L := {
    numVars := Φ.numVars + Φ.clauses.length * m'
    clauses := (List.range Φ.clauses.length).flatMap fun cIdx ↦
      if hc : cIdx < Φ.clauses.length then (List.finRange p).map (mkClause Φ cIdx hc) else [] }
  let slotExpr (Φ : MNAE3SATInstance) (cIdx : ℕ) (k : Fin p) (t : Fin L.maxArity) : ℕ :=
    if ht : t.1 < L[gIdx k].1 then
      match φ (args k (Fin.cast (hgAr k) ⟨t.1, ht⟩)) with
      | Sum.inl a => mnaeClauseVar Φ cIdx a
      | Sum.inr z => Φ.numVars + cIdx * m' + z.1
    else 0
  have henc : ∀ Φ, encodeBoolCSP L (reduce Φ) =
      encodeUnaryNat (Φ.numVars + Φ.clauses.length * m') ++
      encodeUnaryNat (Φ.clauses.length * p) ++
      (List.range Φ.clauses.length).flatMap fun cIdx ↦
        (List.finRange p).flatMap fun k : Fin p ↦
          encodeUnaryNat (gIdx k).1 ++
          (List.finRange L.maxArity).flatMap fun t ↦ encodeUnaryNat (slotExpr Φ cIdx k t) := by
    intro Φ
    have hcl : (reduce Φ).clauses.length = Φ.clauses.length * p := by
      dsimp only [reduce]
      let f : ℕ →
          List (Σ i : Fin L.length, Fin L[i].1 → Fin (Φ.numVars + Φ.clauses.length * m')) :=
        fun cIdx ↦ if hc : cIdx < Φ.clauses.length then
          (List.finRange p).map (mkClause Φ cIdx hc) else []
      change ((List.range Φ.clauses.length).flatMap f).length = Φ.clauses.length * p
      have hlenAux : ∀ r ≤ Φ.clauses.length, ((List.range r).flatMap f).length = r * p := by
        intro r hr; induction r with
        | zero => simp
        | succ r ih =>
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, f, show r < Φ.clauses.length by omega, ↓reduceDIte,
            List.length_map, List.length_finRange]
          rw [ih (by omega)]; ring
      exact hlenAux Φ.clauses.length le_rfl
    rw [encodeBoolCSP_def]
    simp only [hcl, reduce, flatMap_flatMap_eq, List.append_assoc]
    congr 2
    refine List.flatMap_congr fun cIdx hcIdx ↦ ?_
    rw [List.mem_range] at hcIdx
    simp only [hcIdx, ↓reduceDIte, List.flatMap_map]
    refine List.flatMap_congr fun k _ ↦ ?_
    congr 1
    refine List.flatMap_congr fun t _ ↦ ?_
    dsimp only [slotExpr, mkClause]
    split_ifs with ht
    · cases φ (args k (Fin.cast (hgAr k) ⟨t.1, ht⟩)) with
      | inl a => dsimp only; rw [mnaeClauseVar_of_lt hcIdx a]
      | inr z => rfl
    · rfl
  have hcomp : ComputableInPolyTime encodeMNAE3 (encodeBoolCSP L) reduce := by
    let uTok0 {f : MNAE3SATInstance → ℕ}
        (hf : ComputableInPolyTime encodeMNAE3 unaryUnit f) :
        ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool)
          (fun x ↦ encodeUnaryNat (f x)) :=
      hf.comp computableInPolyTime_encodeUnaryNat
    let app0 {f g : MNAE3SATInstance → List Bool}
        (hf : ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool) f)
        (hg : ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool) g) :
        ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
      (hf.prodMk hg).comp computableInPolyTime_list_append
    let enc := encodeProdList encodeMNAE3 unaryUnit
    let uTok1 {f : MNAE3SATInstance × ℕ → ℕ} (hf : ComputableInPolyTime enc unaryUnit f) :
        ComputableInPolyTime enc (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
      hf.comp computableInPolyTime_encodeUnaryNat
    let app1 {f g : MNAE3SATInstance × ℕ → List Bool}
        (hf : ComputableInPolyTime enc (id : List Bool → List Bool) f)
        (hg : ComputableInPolyTime enc (id : List Bool → List Bool) g) :
        ComputableInPolyTime enc (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
      (hf.prodMk hg).comp computableInPolyTime_list_append
    have hn := computableInPolyTime_numVars_mnae3
    have hm := computableInPolyTime_numClauses_mnae3
    have hNV := (hn.prodMk ((hm.prodMk (computableInPolyTime_const encodeMNAE3 unaryUnit m')).comp
      computableInPolyTime_mul_unary)).comp computableInPolyTime_add_unary
    have hNC := (hm.prodMk (computableInPolyTime_const encodeMNAE3 unaryUnit p)).comp
      computableInPolyTime_mul_unary
    have hBody : ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool)
        (fun Φ ↦ (List.range Φ.clauses.length).flatMap fun cIdx ↦
          (List.finRange p).flatMap fun k : Fin p ↦
            encodeUnaryNat (gIdx k).1 ++
            (List.finRange L.maxArity).flatMap fun t ↦
              encodeUnaryNat (slotExpr Φ cIdx k t)) := by
      refine hm.build_flatMap_bool (f := fun q ↦
        (List.finRange p).flatMap fun k : Fin p ↦
          encodeUnaryNat (gIdx k).1 ++
          (List.finRange L.maxArity).flatMap fun t ↦
            encodeUnaryNat (slotExpr q.1 q.2 k t)) ?_
      have hΦn := (computableInPolyTime_fst encodeMNAE3 unaryUnit).comp hn
      have hcIdx := computableInPolyTime_snd encodeMNAE3 unaryUnit
      have hslot : ∀ (k : Fin p) (t : Fin L.maxArity),
          ComputableInPolyTime enc unaryUnit (fun q ↦ slotExpr q.1 q.2 k t) := fun k t ↦ by
        dsimp only [slotExpr]
        split_ifs with ht
        · cases φ (args k (Fin.cast (hgAr k) ⟨t.1, ht⟩)) with
          | inl a => exact computableInPolyTime_mnaeClauseVar a
          | inr z =>
            have hcm := (hcIdx.prodMk (computableInPolyTime_const enc unaryUnit m')).comp
              computableInPolyTime_mul_unary
            exact ((hΦn.prodMk hcm).comp computableInPolyTime_add_unary).prodMk
              (computableInPolyTime_const enc unaryUnit z.1) |>.comp
              computableInPolyTime_add_unary
        · exact computableInPolyTime_const enc unaryUnit 0
      have hslots : ∀ (k : Fin p) (ts : List (Fin L.maxArity)),
          ComputableInPolyTime enc (id : List Bool → List Bool)
            (fun q ↦ ts.flatMap fun t ↦ encodeUnaryNat (slotExpr q.1 q.2 k t)) := fun k ts ↦ by
        induction ts with
        | nil => exact computableInPolyTime_const enc (id : List Bool → List Bool) []
        | cons t ts ih => exact app1 (uTok1 (hslot k t)) ih
      have hks : ∀ (ks : List (Fin p)),
          ComputableInPolyTime enc (id : List Bool → List Bool)
            (fun q ↦ ks.flatMap fun k ↦ encodeUnaryNat (gIdx k).1 ++
              (List.finRange L.maxArity).flatMap
                fun t ↦ encodeUnaryNat (slotExpr q.1 q.2 k t)) := by
        intro ks; induction ks with
        | nil => exact computableInPolyTime_const enc (id : List Bool → List Bool) []
        | cons k ks ih =>
          exact app1 (app1 (computableInPolyTime_const enc (id : List Bool → List Bool)
            (encodeUnaryNat (gIdx k).1)) (hslots k (List.finRange L.maxArity))) ih
      exact hks (List.finRange p)
    exact ComputableInPolyTime.of_encode_eq (app0 (app0 (uTok0 hNV) (uTok0 hNC)) hBody) fun Φ ↦
      (henc Φ).trans (by simp [List.append_assoc])
  refine polyTimeManyOneReducible_iff.mpr ⟨reduce, hcomp, fun Φ ↦ ?_⟩
  simp only [mem_mnae3SATLanguage_iff, MNAE3SATInstance.isFeasible_iff, mem_cspLanguage_iff,
    BoolCSPInstance.isSatisfiable_def, BoolCSPInstance.satisfies_def, MNAE3Clause.satisfies_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    have hyExists : ∀ cIdx : Fin Φ.clauses.length, ∃ y' : Fin m' → Bool,
        ∀ k : Fin p,
          (fun t ↦ Sum.elim (τ ∘ mnaeClauseAt Φ.clauses[cIdx.1]) y' (φ (args k t))) ∈ rel k :=
      fun cIdx ↦ (hq0 (τ ∘ mnaeClauseAt Φ.clauses[cIdx.1])).mp (hτ _ (List.getElem_mem cIdx.isLt))
    choose ys hys using hyExists
    let τ' : Fin (reduce Φ).numVars → Bool := fun u ↦
      if hu : u.1 < Φ.numVars then τ ⟨u.1, hu⟩
      else
        let r := u.1 - Φ.numVars
        if hq : r / m' < Φ.clauses.length then
          if hm' : m' = 0 then false else
            ys ⟨r / m', hq⟩ ⟨r % m', Nat.mod_lt r (Nat.pos_of_ne_zero hm')⟩
        else false
    refine ⟨τ', fun c hc ↦ ?_⟩
    dsimp only [reduce] at hc
    rcases List.mem_flatMap.mp hc with ⟨cIdx, hcIdx, hmem'⟩
    rw [List.mem_range] at hcIdx
    simp only [hcIdx, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at hmem'
    rcases hmem' with ⟨k, rfl⟩
    have hrel := hys ⟨cIdx, hcIdx⟩ k
    rw [hgRel k, mem_relOfEntry_iff] at hrel
    refine Eq.trans (congrArg L[gIdx k].2 (funext fun t ↦ ?_)) hrel
    dsimp only [Function.comp_apply, mkClause]
    cases hφ : φ (args k (Fin.cast (hgAr k) t)) with
    | inl a =>
      have ha := (mnaeClauseAt (Φ.clauses[cIdx]'hcIdx) a).isLt
      simp [τ', ha]
    | inr z =>
      have hmpos : 0 < m' := Fin.pos z
      have hdiv : (cIdx * m' + z.1) / m' = cIdx := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt z.isLt, Nat.zero_add]
      have hmod : (cIdx * m' + z.1) % m' = z.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]
      have hnot : ¬ (Φ.numVars + cIdx * m' + z.1 < Φ.numVars) := by omega
      have hsub : Φ.numVars + cIdx * m' + z.1 - Φ.numVars = cIdx * m' + z.1 := by omega
      simp [τ', hnot, hsub, hdiv, hmod, hcIdx, hmpos.ne']
  · rintro ⟨τ', hτ'⟩
    have hnv : (reduce Φ).numVars = Φ.numVars + Φ.clauses.length * m' := rfl
    refine ⟨fun v ↦ τ' ⟨v.1, hnv ▸ Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩,
      fun c hc ↦ ?_⟩
    rcases List.getElem_of_mem hc with ⟨cIdx, hcIdx, rfl⟩
    refine (hq0 (fun a ↦ τ' ⟨(mnaeClauseAt (Φ.clauses[cIdx]'hcIdx) a).1,
        hnv ▸ Nat.lt_of_lt_of_le (mnaeClauseAt (Φ.clauses[cIdx]'hcIdx) a).isLt
          (Nat.le_add_right _ _)⟩)).mpr ⟨fun z ↦ τ' ⟨Φ.numVars + cIdx * m' + z.1, hnv ▸ by
        have hz := z.isLt
        have hm' : cIdx * m' + z.1 < Φ.clauses.length * m' := by
          calc cIdx * m' + z.1 < cIdx * m' + m' := by omega
            _ = (cIdx + 1) * m' := by ring
            _ ≤ Φ.clauses.length * m' := Nat.mul_le_mul_right m' hcIdx
        omega⟩, fun k ↦ ?_⟩
    have hcMem : mkClause Φ cIdx hcIdx k ∈ (reduce Φ).clauses := by
      dsimp only [reduce]
      refine List.mem_flatMap.mpr ⟨cIdx, List.mem_range.mpr hcIdx, ?_⟩
      simp only [hcIdx, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
      exact ⟨k, rfl⟩
    have hsat := hτ' _ hcMem
    rw [hgRel k, mem_relOfEntry_iff]
    refine Eq.trans (congrArg L[gIdx k].2 (funext fun t ↦ ?_)) hsat
    dsimp only [Function.comp_apply, mkClause]
    cases hφ : φ (args k (Fin.cast (hgAr k) t)) with
    | inl a => rfl
    | inr z => rfl

end PaperLib.Computability.SchaeferHolantKernel
