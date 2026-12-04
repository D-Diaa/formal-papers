module

public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferCloneClassification
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.BooleanCSPReductions
public import PaperLib.Computability.Complexity.ThreeSAT
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.Hardness
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferHornSolvers
import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferTractableSolvers
import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferAffineSolver
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Polymorphism Clones, Schaefer's Boolean CSP Dichotomy, and Valiant's Holant Basis Invariance

This module unites, under standard Lean axioms, three foundational pillars of constraint
satisfaction and counting complexity:

1. **Polymorphism clones and the Geiger–Bodnárčuk–Kalužnin–Kotov–Romov `Pol–Inv` Galois
   connection** (`polymorphismSet_isClone_galoisConn`, building on `SchaeferCloneClassification`).
2. **Schaefer's Boolean CSP P / NP-complete dichotomy theorem**
   (`schaefer_sixTractableBooleanCases_dichotomy`, combining `SchaeferHornSolvers`,
   `SchaeferTractableSolvers`, `SchaeferAffineSolver`, `BooleanCSPReductions`, and
   `SchaeferCloneClassification`).
3. **Valiant's Holant holographic basis invariance** (`BipartiteHolantGrid`, `holant`,
   `transformLeft`, `transformRight`, `valiant_holant_holographicBasisInvariance`) over arbitrary
   commutative semirings and specialized to `GL (Fin q) ℂ`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.BipartiteHolantGrid`,
  `PaperLib.Computability.SchaeferHolantKernel.holant`,
  `PaperLib.Computability.SchaeferHolantKernel.transformLeft`,
  `PaperLib.Computability.SchaeferHolantKernel.transformRight`: bipartite signature grids,
  Holant partition function, and contravariant/covariant holographic basis transformations.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.polymorphismSet_isClone_galoisConn`
- `PaperLib.Computability.SchaeferHolantKernel.schaefer_sixTractableBooleanCases_dichotomy`
- `PaperLib.Computability.SchaeferHolantKernel.valiant_holant_holographicBasisInvariance`

## References

- T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978), 216–226,
  doi:10.1145/800133.804350.
- L. G. Valiant, *Holographic algorithms*, SIAM J. Comput. **37** (2008), 1565–1594,
  doi:10.1137/070682575.
- L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and how to use them*, in *The Constraint
  Satisfaction Problem: Complexity and Approximability*, Dagstuhl Follow-Ups **7** (2017), 1–44,
  doi:10.4230/DFU.Vol7.15301.1.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v w

/-! ### Section 1: Combined `Pol–Inv` Galois Connection -/

section PolymorphismGalois

/-- Combined `Pol–Inv` Galois connection and primitive-positive definability characterization:
`(a)` `polymorphismClone` and `invariantRelations` form an antitone Galois connection,
`(b)` every primitive-positively definable relation is invariant under `polymorphismClone Γ`,
and `(c)` on any finite domain `D`, invariance under `polymorphismClone Γ` coincides with
primitive-positive definability for every nonempty relation. -/
theorem polymorphismSet_isClone_galoisConn {D : Type u} (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) :
    (∀ C : Clone D, (∀ r, Γ r ⊆ invariantRelations C r) ↔ C ≤ polymorphismClone Γ) ∧
    (∀ {r : ℕ} {R : Set (Fin r → D)},
      IsPPDefinable Γ R → R ∈ invariantRelations (polymorphismClone Γ) r) ∧
    (∀ [Finite D] {r : ℕ} {R : Set (Fin r → D)},
      R.Nonempty → (R ∈ invariantRelations (polymorphismClone Γ) r ↔ IsPPDefinable Γ R)) :=
  ⟨fun _ ↦ subset_invariantRelations_iff_le_polymorphismClone,
   fun h ↦ invariantRelations_polymorphismClone_of_isPPDefinable h,
   fun hR ↦ mem_invariantRelations_polymorphismClone_iff hR⟩

end PolymorphismGalois

/-! ### Section 2: Schaefer's Six-Class Boolean CSP Dichotomy -/

section SchaeferDichotomy

private def allBoolTuples : (r : ℕ) → List (Fin r → Bool)
  | 0 => [Fin.elim0]
  | r + 1 => (allBoolTuples r).map (Fin.cons false) ++ (allBoolTuples r).map (Fin.cons true)

private lemma mem_allBoolTuples : ∀ {r : ℕ} (f : Fin r → Bool), f ∈ allBoolTuples r
  | 0, f => by
    simp only [allBoolTuples, List.mem_singleton]
    exact funext fun i ↦ Fin.elim0 i
  | r + 1, f => by
    have hcons : f = Fin.cons (f 0) (fun i : Fin r ↦ f i.succ) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons]
    simp only [allBoolTuples, List.mem_append, List.mem_map]
    cases f 0
    · exact Or.inl ⟨fun i ↦ f i.succ, mem_allBoolTuples _, rfl⟩
    · exact Or.inr ⟨fun i ↦ f i.succ, mem_allBoolTuples _, rfl⟩

private lemma computableInPolyTime_any_fin {α αΓ ι : Type} [Finite αΓ]
    {ea : α → List αΓ} (xs : List ι) (P : ι → α → Bool)
    (hP : ∀ i ∈ xs, ComputableInPolyTime ea encodeBool (P i)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.any fun i ↦ P i x) := by
  induction xs with
  | nil => exact computableInPolyTime_const ea encodeBool false
  | cons i is ih =>
    have hi := hP i List.mem_cons_self
    have his := ih fun j hj ↦ hP j (List.mem_cons_of_mem i hj)
    exact (hi.or his).of_eq fun _ ↦ rfl

private lemma inP_of_all_clauses_nonempty_iff (L : BoolCSPLang)
    (hiff : ∀ Φ : BoolCSPInstance L,
      Φ ∈ cspLanguage L ↔ ∀ j (hj : j < Φ.clauses.length),
        ∃ x : Fin L[(Φ.clauses[j]'hj).1].1 → Bool, L[(Φ.clauses[j]'hj).1].2 x = true) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  let dec (Φ : BoolCSPInstance L) : Bool :=
    (List.range Φ.clauses.length).all fun j ↦
      (List.finRange L.length).any fun i ↦
        decide (Φ.clauseRelIdx j = i.1) && (allBoolTuples L[i].1).any L[i].2
  have hdec : ComputableInPolyTime (encodeBoolCSP L) encodeBool dec := by
    refine ((computableInPolyTime_numClauses_csp L).forall_lt (P := fun p ↦
        (List.finRange L.length).any fun i ↦
          decide (p.1.clauseRelIdx p.2 = i.1) && (allBoolTuples L[i].1).any L[i].2) ?_).of_eq
      fun _ ↦ rfl
    refine computableInPolyTime_any_fin (List.finRange L.length) _ fun i _ ↦ ?_
    have heqi := ((computableInPolyTime_clauseRelIdx L).prodMk
      (computableInPolyTime_const _ unaryUnit i.1)).comp computableInPolyTime_eq_unary
    exact heqi.and (computableInPolyTime_const _ encodeBool ((allBoolTuples L[i].1).any L[i].2))
  refine inP_iff.mpr ⟨dec, fun Φ ↦ ?_, hdec⟩
  rw [hiff Φ]
  simp only [dec, List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hj
    refine ⟨(Φ.clauses[j]'hj).1, by rw [BoolCSPInstance.clauseRelIdx_def]; simp [hj], ?_⟩
    rcases h j hj with ⟨x, hx⟩
    exact ⟨x, mem_allBoolTuples x, hx⟩
  · intro h j hj
    rcases h j hj with ⟨i, hrel, x, _, hx⟩
    rw [BoolCSPInstance.clauseRelIdx_def] at hrel
    simp only [hj, ↓reduceDIte] at hrel
    have hi : (Φ.clauses[j]'hj).1 = i := Fin.ext hrel
    let jIdx : Fin L.length := (Φ.clauses[j]'hj).1
    change ∃ x : Fin L[jIdx].1 → Bool, L[jIdx].2 x = true
    have hjIdx : jIdx = i := hi
    subst hjIdx
    exact ⟨x, hx⟩

private lemma relOfEntry_rfl_mem {L : BoolCSPLang} {g : Σ r : ℕ, (Fin r → Bool) → Bool}
    (hg : g ∈ L) : relOfEntry g rfl ∈ L.relSet g.1 := by
  rw [BoolCSPLang.relSet_def]
  exact ⟨g, hg, rfl, rfl⟩

private lemma isPolymorphismOf_lang_mem {L : BoolCSPLang} {k : ℕ} {op : (Fin k → Bool) → Bool}
    (hop : op ∈ (polymorphismClone L.relSet).ops k) {g : Σ r : ℕ, (Fin r → Bool) → Bool}
    (hg : g ∈ L) :
    ∀ M : Fin k → Fin g.1 → Bool,
      (∀ i, g.2 (M i) = true) → g.2 (fun t ↦ op (fun i ↦ M i t)) = true := by
  intro M hM
  have hpol := isPolymorphismOf_iff.mp
    (((mem_polymorphismClone_ops_iff).mp hop).2 g.1 (relOfEntry g rfl)
      (relOfEntry_rfl_mem hg)) M fun i ↦ by
        simpa [mem_relOfEntry_iff] using hM i
  simpa [mem_relOfEntry_iff] using hpol

private lemma inP_cspLanguage_of_isSchaeferTractable {L : BoolCSPLang}
    (hL : IsSchaeferTractable L.relSet) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  rcases isSchaeferTractable_iff.mp hL with hcf | hct | hand | hor | hmaj | haff
  · refine inP_of_all_clauses_nonempty_iff L fun Φ ↦ ?_
    simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
      BoolCSPInstance.satisfies_def]
    constructor
    · rintro ⟨τ, hτ⟩ j hj
      exact ⟨τ ∘ (Φ.clauses[j]'hj).2, hτ _ (List.getElem_mem hj)⟩
    · intro hne
      refine ⟨fun _ ↦ false, fun c hc ↦ ?_⟩
      rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
      rcases hne j hj with ⟨x, hx⟩
      have hpol := isPolymorphismOf_lang_mem hcf (List.getElem_mem _) (fun _ ↦ x) fun _ ↦ hx
      simpa [constFalseOp_apply] using hpol
  · refine inP_of_all_clauses_nonempty_iff L fun Φ ↦ ?_
    simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
      BoolCSPInstance.satisfies_def]
    constructor
    · rintro ⟨τ, hτ⟩ j hj
      exact ⟨τ ∘ (Φ.clauses[j]'hj).2, hτ _ (List.getElem_mem hj)⟩
    · intro hne
      refine ⟨fun _ ↦ true, fun c hc ↦ ?_⟩
      rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
      rcases hne j hj with ⟨x, hx⟩
      have hpol := isPolymorphismOf_lang_mem hct (List.getElem_mem _) (fun _ ↦ x) fun _ ↦ hx
      simpa [constTrueOp_apply] using hpol
  · refine inP_cspLanguage_of_isHorn (isHornLang_iff.mpr fun g hg x y hx hy ↦ ?_)
    have hpol := isPolymorphismOf_lang_mem hand hg ![x, y] fun i ↦ by
      fin_cases i
      · exact hx
      · exact hy
    simpa [andOp_apply] using hpol
  · refine inP_cspLanguage_of_isDualHorn (isDualHornLang_iff.mpr fun g hg x y hx hy ↦ ?_)
    have hpol := isPolymorphismOf_lang_mem hor hg ![x, y] fun i ↦ by
      fin_cases i
      · exact hx
      · exact hy
    simpa [orOp_apply] using hpol
  · refine inP_cspLanguage_of_isBijunctive
        (isBijunctiveLang_iff.mpr fun g hg x y z hx hy hz ↦ ?_)
    have hpol := isPolymorphismOf_lang_mem hmaj hg ![x, y, z] fun i ↦ by
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    simpa [majOp_apply] using hpol
  · refine inP_cspLanguage_of_isAffine (isAffineLang_iff.mpr fun g hg x y z hx hy hz ↦ ?_)
    have hpol := isPolymorphismOf_lang_mem haff hg ![x, y, z] fun i ↦ by
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    simpa [affineOp_apply] using hpol

/-- **Schaefer's Boolean CSP dichotomy theorem**: for every finite Boolean constraint language
`L : BoolCSPLang`:
- if `IsSchaeferTractable L.relSet` (meaning `polymorphismClone L.relSet` contains at least one
  of the six canonical Schaefer polymorphisms `constFalseOp`, `constTrueOp`, `andOp`, `orOp`,
  `majOp`, or `affineOp`), then `cspLanguage L` is in deterministic polynomial time `InP`;
- otherwise (`¬ IsSchaeferTractable L.relSet`), `cspLanguage L` is `NP`-complete
  (`IsNPComplete (encodeBoolCSP L) (cspLanguage L)`) and canonical `3-SAT`
  (`Computability.threeSATLanguage`) reduces to `cspLanguage L` in polynomial time
  (`PolyTimeManyOneReducible Computability.encodeThreeSAT (encodeBoolCSP L)
  Computability.threeSATLanguage (cspLanguage L)`).
-/
theorem schaefer_sixTractableBooleanCases_dichotomy (L : BoolCSPLang) :
    (IsSchaeferTractable L.relSet → InP (encodeBoolCSP L) (cspLanguage L)) ∧
    (¬ IsSchaeferTractable L.relSet →
      IsNPComplete (encodeBoolCSP L) (cspLanguage L) ∧
        PolyTimeManyOneReducible encodeThreeSAT (encodeBoolCSP L)
          threeSATLanguage (cspLanguage L)) := by
  refine ⟨inP_cspLanguage_of_isSchaeferTractable, fun hnot ↦ ?_⟩
  rcases isPPDefinable_iff.mp (isPPDefinable_nae3Rel_of_not_isSchaefer hnot) with
    ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, hiff⟩
  have hnae : PolyTimeManyOneReducible encodeMNAE3 (encodeBoolCSP L)
      mnae3SATLanguage (cspLanguage L) :=
    manyOneReducible_nae3SAT_csp_of_ppGadget L lhs rhs ar rel hmem args fun x ↦ by
      simpa [mem_nae3Rel_iff] using hiff x
  have hred3 : PolyTimeManyOneReducible encodeThreeSAT (encodeBoolCSP L)
      threeSATLanguage (cspLanguage L) :=
    polyTimeManyOneReducible_threeSAT_mnae3.trans hnae
  exact ⟨IsNPComplete.of_threeSAT_reducible (inNP_cspLanguage L) hred3, hred3⟩

/-- Concrete non-vacuity witness for both branches of Schaefer's dichotomy:
1. The ternary affine parity language `[⟨3, fun x ↦ decide (xor (xor (x 0) (x 1)) (x 2) = true)⟩]`
   is Schaefer-tractable (via `affineOp`) and hence in `InP`.
2. The `NAE-3-SAT` language `[⟨3, fun x ↦ !(decide (x 0 = x 1 ∧ x 1 = x 2))⟩]` is not
   Schaefer-tractable and hence is `IsNPComplete` with a polynomial-time reduction from canonical
   `3-SAT`. -/
private theorem witness_schaefer_dichotomy_branches :
    let L_aff : BoolCSPLang := [⟨3, fun x ↦ decide (xor (xor (x 0) (x 1)) (x 2) = true)⟩]
    let L_nae : BoolCSPLang := [⟨3, fun x ↦ !(decide (x 0 = x 1 ∧ x 1 = x 2))⟩]
    (IsSchaeferTractable L_aff.relSet ∧ InP (encodeBoolCSP L_aff) (cspLanguage L_aff)) ∧
    (¬ IsSchaeferTractable L_nae.relSet ∧
      IsNPComplete (encodeBoolCSP L_nae) (cspLanguage L_nae) ∧
      PolyTimeManyOneReducible encodeThreeSAT (encodeBoolCSP L_nae)
        threeSATLanguage (cspLanguage L_nae)) := by
  let L_aff : BoolCSPLang := [⟨3, fun x ↦ decide (xor (xor (x 0) (x 1)) (x 2) = true)⟩]
  let L_nae : BoolCSPLang := [⟨3, fun x ↦ !(decide (x 0 = x 1 ∧ x 1 = x 2))⟩]
  have haff : IsSchaeferTractable L_aff.relSet := by
    rw [isSchaeferTractable_iff]
    right; right; right; right; right
    refine mem_polymorphismClone_ops_iff.mpr ⟨by decide, fun r R hR ↦ ?_⟩
    rw [BoolCSPLang.relSet_def] at hR
    rcases hR with ⟨g, hg, hgar, rfl⟩
    simp only [L_aff, List.mem_singleton] at hg
    subst hg
    rcases show r = 3 from hgar.symm with rfl
    rw [isPolymorphismOf_iff]
    intro M hM
    have h0 := hM 0; have h1 := hM 1; have h2 := hM 2
    simp only [mem_relOfEntry_iff, Fin.cast_refl] at h0 h1 h2 ⊢
    simp only [affineOp_apply, decide_eq_true_eq] at h0 h1 h2 ⊢
    have hrow : ∀ a b c : Bool, xor (xor a b) c = true → c = !(xor a b) := by
      intro a b c h; cases a <;> cases b <;> cases c <;> first | rfl | cases h
    rw [hrow _ _ _ h0, hrow _ _ _ h1, hrow _ _ _ h2]
    have h64 : ∀ a0 b0 a1 b1 a2 b2 : Bool,
        xor (xor (xor (xor a0 a1) a2) (xor (xor b0 b1) b2))
          (xor (xor (Bool.not (xor a0 b0)) (Bool.not (xor a1 b1)))
            (Bool.not (xor a2 b2))) = true := by decide
    exact h64 _ _ _ _ _ _
  have hnae_mem : nae3Rel ∈ L_nae.relSet 3 := by
    rw [BoolCSPLang.relSet_def]
    refine ⟨⟨3, fun x ↦ !(decide (x 0 = x 1 ∧ x 1 = x 2))⟩, List.mem_singleton_self _, rfl, ?_⟩
    ext x; simp [mem_relOfEntry_iff]; tauto
  have hnae_not : ¬ IsSchaeferTractable L_nae.relSet := by
    intro h
    rcases not_isPolymorphismOf_schaefer_nae3Rel with ⟨h0, h1, h2, h3, h4, h5⟩
    rcases isSchaeferTractable_iff.mp h with hc | hc | hc | hc | hc | hc
    · exact h0 ((mem_polymorphismClone_ops_iff.mp hc).2 3 nae3Rel hnae_mem)
    · exact h1 ((mem_polymorphismClone_ops_iff.mp hc).2 3 nae3Rel hnae_mem)
    · exact h2 ((mem_polymorphismClone_ops_iff.mp hc).2 3 nae3Rel hnae_mem)
    · exact h3 ((mem_polymorphismClone_ops_iff.mp hc).2 3 nae3Rel hnae_mem)
    · exact h4 ((mem_polymorphismClone_ops_iff.mp hc).2 3 nae3Rel hnae_mem)
    · exact h5 ((mem_polymorphismClone_ops_iff.mp hc).2 3 nae3Rel hnae_mem)
  exact ⟨⟨haff, (schaefer_sixTractableBooleanCases_dichotomy L_aff).1 haff⟩,
    ⟨hnae_not, (schaefer_sixTractableBooleanCases_dichotomy L_nae).2 hnae_not⟩⟩

end SchaeferDichotomy

/-! ### Section 3: Valiant's Holant Holographic Basis Invariance -/

section ValiantHolant

/-- A bipartite signature grid over coefficient semiring `R` and edge-assignment alphabet `Q`.
Left vertices `L` and right vertices `V` attach to a shared finite edge set `E` via bijections
`leftEdge` and `rightEdge`, and carry local signature functions `leftSig` and `rightSig`. -/
structure BipartiteHolantGrid (R : Type v) (Q : Type w) where
  /-- Left vertex type. -/
  L : Type u
  /-- Right vertex type. -/
  V : Type u
  /-- Edge set type. -/
  E : Type u
  /-- Finiteness of left vertices. -/
  finL : Fintype L
  /-- Finiteness of right vertices. -/
  finV : Fintype V
  /-- Finiteness of edges. -/
  finE : Fintype E
  /-- Decidable equality on edges. -/
  decE : DecidableEq E
  /-- Arity (degree) of each left vertex. -/
  leftArity : L → ℕ
  /-- Arity (degree) of each right vertex. -/
  rightArity : V → ℕ
  /-- Incidence bijection matching left half-edges to edges `E`. -/
  leftEdge : (Σ u : L, Fin (leftArity u)) ≃ E
  /-- Incidence bijection matching right half-edges to edges `E`. -/
  rightEdge : (Σ v : V, Fin (rightArity v)) ≃ E
  /-- Local constraint signature at each left vertex. -/
  leftSig : ∀ u : L, (Fin (leftArity u) → Q) → R
  /-- Local constraint signature at each right vertex. -/
  rightSig : ∀ v : V, (Fin (rightArity v) → Q) → R

/-- Partition function (`Holant`) of a bipartite signature grid `G`. -/
def holant {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) : R :=
  let _ := G.finL; let _ := G.finV; let _ := G.finE; let _ := G.decE
  ∑ σ : G.E → Q,
    (∏ u : G.L, G.leftSig u (fun i ↦ σ (G.leftEdge ⟨u, i⟩))) *
      (∏ v : G.V, G.rightSig v (fun j ↦ σ (G.rightEdge ⟨v, j⟩)))

/-- Definitional unfolding of `holant`. -/
lemma holant_def {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) :
    holant G =
      let _ := G.finL; let _ := G.finV; let _ := G.finE; let _ := G.decE
      ∑ σ : G.E → Q,
        (∏ u : G.L, G.leftSig u (fun i ↦ σ (G.leftEdge ⟨u, i⟩))) *
          (∏ v : G.V, G.rightSig v (fun j ↦ σ (G.rightEdge ⟨v, j⟩))) := by rfl

/-- Contravariant linear basis transformation `M` applied to all left signatures of `G`. -/
@[expose] def transformLeft {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    BipartiteHolantGrid.{u, v, w} R Q where
  L := G.L; V := G.V; E := G.E; finL := G.finL; finV := G.finV; finE := G.finE; decE := G.decE
  leftArity := G.leftArity; rightArity := G.rightArity
  leftEdge := G.leftEdge; rightEdge := G.rightEdge
  leftSig u x := ∑ y : Fin (G.leftArity u) → Q, (∏ i, M (y i) (x i)) * G.leftSig u y
  rightSig := G.rightSig

@[simp, grind =] lemma transformLeft_L {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    (transformLeft G M).L = G.L := by rfl

@[simp, grind =] lemma transformLeft_V {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    (transformLeft G M).V = G.V := by rfl

@[simp, grind =] lemma transformLeft_E {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    (transformLeft G M).E = G.E := by rfl

@[simp, grind =] lemma transformLeft_leftArity {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    (transformLeft G M).leftArity = G.leftArity := by rfl

@[simp, grind =] lemma transformLeft_rightArity {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    (transformLeft G M).rightArity = G.rightArity := by rfl

@[simp, grind =] lemma transformLeft_leftSig {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R)
    (u : G.L) (x : Fin (G.leftArity u) → Q) :
    (transformLeft G M).leftSig u x =
      ∑ y : Fin (G.leftArity u) → Q, (∏ i, M (y i) (x i)) * G.leftSig u y := by rfl

@[simp, grind =] lemma transformLeft_rightSig {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (M : Matrix Q Q R) :
    (transformLeft G M).rightSig = G.rightSig := by rfl

/-- Covariant linear basis transformation `N` applied to all right signatures of `G`. -/
@[expose] def transformRight {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    BipartiteHolantGrid.{u, v, w} R Q where
  L := G.L; V := G.V; E := G.E; finL := G.finL; finV := G.finV; finE := G.finE; decE := G.decE
  leftArity := G.leftArity; rightArity := G.rightArity
  leftEdge := G.leftEdge; rightEdge := G.rightEdge
  leftSig := G.leftSig
  rightSig v z := ∑ y : Fin (G.rightArity v) → Q, (∏ j, N (z j) (y j)) * G.rightSig v y

@[simp, grind =] lemma transformRight_L {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    (transformRight G N).L = G.L := by rfl

@[simp, grind =] lemma transformRight_V {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    (transformRight G N).V = G.V := by rfl

@[simp, grind =] lemma transformRight_E {R : Type v} {Q : Type w} [CommSemiring R] [Fintype Q]
    (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    (transformRight G N).E = G.E := by rfl

@[simp, grind =] lemma transformRight_leftArity {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    (transformRight G N).leftArity = G.leftArity := by rfl

@[simp, grind =] lemma transformRight_rightArity {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    (transformRight G N).rightArity = G.rightArity := by rfl

@[simp, grind =] lemma transformRight_leftSig {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R) :
    (transformRight G N).leftSig = G.leftSig := by rfl

@[simp, grind =] lemma transformRight_rightSig {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] (G : BipartiteHolantGrid.{u, v, w} R Q) (N : Matrix Q Q R)
    (v : G.V) (z : Fin (G.rightArity v) → Q) :
    (transformRight G N).rightSig v z =
      ∑ y : Fin (G.rightArity v) → Q, (∏ j, N (z j) (y j)) * G.rightSig v y := by rfl

private lemma sum_eq_equiv_pi {R : Type*} [AddCommMonoid R] {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Q : Type*} [Fintype Q] (e : A ≃ B) (f : (B → Q) → R) :
    (∑ α : A → Q, f (α ∘ e.symm)) = ∑ β : B → Q, f β :=
  Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Q) e) _ _ fun _ ↦ rfl

private lemma sum_eq_sigma_pi {R : Type*} [AddCommMonoid R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ar : ι → ℕ) {Q : Type*} [Fintype Q] (f : ((Σ u : ι, Fin (ar u)) → Q) → R) :
    (∑ x : (∀ u : ι, Fin (ar u) → Q), f (fun p ↦ x p.1 p.2)) =
      ∑ α : (Σ u : ι, Fin (ar u)) → Q, f α :=
  Fintype.sum_equiv
    { toFun := fun x p ↦ x p.1 p.2
      invFun := fun α u i ↦ α ⟨u, i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private lemma prod_sigma_eq_prod {R : Type*} [CommMonoid R] {ι : Type*} [Fintype ι]
    (ar : ι → ℕ) (g : (Σ u : ι, Fin (ar u)) → R) :
    (∏ u : ι, ∏ i : Fin (ar u), g ⟨u, i⟩) = ∏ p : (Σ u : ι, Fin (ar u)), g p :=
  (Fintype.prod_sigma g).symm

/-- **Valiant's Holant basis invariance theorem**: transforming left signatures by `M` and right
signatures by `N` with `M * N = 1` over any commutative semiring `R` preserves the Holant value. -/
theorem valiant_holant_holographicBasisInvariance {R : Type v} {Q : Type w} [CommSemiring R]
    [Fintype Q] [DecidableEq Q] (G : BipartiteHolantGrid.{u, v, w} R Q)
    (M N : Matrix Q Q R) (hMN : M * N = 1) :
    holant (transformRight (transformLeft G M) N) = holant G := by
  let _ := G.finL; let _ := G.finV; let _ := G.finE; let _ := G.decE
  let _ : DecidableEq G.L := Classical.decEq G.L
  let _ : DecidableEq G.V := Classical.decEq G.V
  let _ : DecidableEq (Σ u : G.L, Fin (G.leftArity u)) := inferInstance
  let _ : DecidableEq (Σ v : G.V, Fin (G.rightArity v)) := inferInstance
  unfold holant transformRight transformLeft
  dsimp only
  have hL : ∀ σ : G.E → Q,
      (∏ u : G.L, ∑ y : Fin (G.leftArity u) → Q,
        (∏ i, M (y i) (σ (G.leftEdge ⟨u, i⟩))) * G.leftSig u y) =
      ∑ α : G.E → Q,
        (∏ e : G.E, M (α e) (σ e)) *
          (∏ u : G.L, G.leftSig u (fun i ↦ α (G.leftEdge ⟨u, i⟩))) := by
    intro σ
    rw [Fintype.prod_sum (fun u y ↦ (∏ i, M (y i) (σ (G.leftEdge ⟨u, i⟩))) * G.leftSig u y),
      sum_eq_sigma_pi G.leftArity fun α ↦
        ∏ u : G.L, (∏ i, M (α ⟨u, i⟩) (σ (G.leftEdge ⟨u, i⟩))) * G.leftSig u fun i ↦ α ⟨u, i⟩]
    refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans (sum_eq_equiv_pi G.leftEdge fun α ↦
      (∏ e : G.E, M (α e) (σ e)) *
        (∏ u : G.L, G.leftSig u (fun i ↦ α (G.leftEdge ⟨u, i⟩))))
    rw [Finset.prod_mul_distrib,
      prod_sigma_eq_prod G.leftArity (fun p ↦ M (α p) (σ (G.leftEdge p)))]
    congr 1
    · rw [Fintype.prod_equiv G.leftEdge (fun p ↦ M (α p) (σ (G.leftEdge p)))
        (fun e ↦ M ((α ∘ G.leftEdge.symm) e) (σ e)) fun p ↦ by simp]
    · congr 1; ext u; congr 1; ext i; simp
  have hR : ∀ σ : G.E → Q,
      (∏ v : G.V, ∑ y : Fin (G.rightArity v) → Q,
        (∏ j, N (σ (G.rightEdge ⟨v, j⟩)) (y j)) * G.rightSig v y) =
      ∑ β : G.E → Q, (∏ e : G.E, N (σ e) (β e)) *
        (∏ v : G.V, G.rightSig v (fun j ↦ β (G.rightEdge ⟨v, j⟩))) := by
    intro σ
    rw [Fintype.prod_sum (fun v y ↦ (∏ j, N (σ (G.rightEdge ⟨v, j⟩)) (y j)) * G.rightSig v y),
      sum_eq_sigma_pi G.rightArity fun β ↦
        ∏ v : G.V, (∏ j, N (σ (G.rightEdge ⟨v, j⟩)) (β ⟨v, j⟩)) * G.rightSig v fun j ↦ β ⟨v, j⟩]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans (sum_eq_equiv_pi G.rightEdge fun β ↦
      (∏ e : G.E, N (σ e) (β e)) *
        (∏ v : G.V, G.rightSig v (fun j ↦ β (G.rightEdge ⟨v, j⟩))))
    rw [Finset.prod_mul_distrib,
      prod_sigma_eq_prod G.rightArity (fun p ↦ N (σ (G.rightEdge p)) (β p))]
    congr 1
    · rw [Fintype.prod_equiv G.rightEdge (fun p ↦ N (σ (G.rightEdge p)) (β p))
        (fun e ↦ N (σ e) ((β ∘ G.rightEdge.symm) e)) fun p ↦ by simp]
    · congr 1; ext v; congr 1; ext j; simp
  simp_rw [hL, hR, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ β : G.E → Q,
      (∑ σ : G.E → Q,
        (∏ e, M (α e) (σ e)) * (∏ u, G.leftSig u fun i ↦ α (G.leftEdge ⟨u, i⟩)) *
          ((∏ e, N (σ e) (β e)) * (∏ v, G.rightSig v fun j ↦ β (G.rightEdge ⟨v, j⟩)))) =
      if α = β then
        (∏ u, G.leftSig u fun i ↦ α (G.leftEdge ⟨u, i⟩)) *
          (∏ v, G.rightSig v fun j ↦ β (G.rightEdge ⟨v, j⟩))
      else 0 := by
    intro β
    have hpull : (∑ σ : G.E → Q,
        (∏ e, M (α e) (σ e)) * (∏ u, G.leftSig u fun i ↦ α (G.leftEdge ⟨u, i⟩)) *
          ((∏ e, N (σ e) (β e)) * (∏ v, G.rightSig v fun j ↦ β (G.rightEdge ⟨v, j⟩)))) =
        (∑ σ : G.E → Q, ∏ e : G.E, M (α e) (σ e) * N (σ e) (β e)) *
          ((∏ u, G.leftSig u fun i ↦ α (G.leftEdge ⟨u, i⟩)) *
            (∏ v, G.rightSig v fun j ↦ β (G.rightEdge ⟨v, j⟩))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [hpull]
    have hprod : (∑ σ : G.E → Q, ∏ e : G.E, M (α e) (σ e) * N (σ e) (β e)) =
        ∏ e : G.E, (M * N) (α e) (β e) := by
      rw [← Fintype.prod_sum (fun e q ↦ M (α e) q * N q (β e))]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      exact Matrix.mul_apply.symm
    rw [hprod, hMN]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · have hex : ∃ e : G.E, α e ≠ β e := Function.ne_iff.mp hαβ
      rcases hex with ⟨e₀, he₀⟩
      have hzero : (∏ e : G.E, (1 : Matrix Q Q R) (α e) (β e)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])
      simp [hαβ, hzero]
  simp_rw [hinner]
  simp

/-- Specialization of Valiant's Holant basis invariance to `GL (Fin q) ℂ`. -/
theorem valiant_holant_holographicBasisInvariance_gl {q : ℕ}
    (G : BipartiteHolantGrid.{u, 0, 0} ℂ (Fin q)) (M : Matrix.GeneralLinearGroup (Fin q) ℂ) :
    holant (transformRight (transformLeft G M.1) M⁻¹.1) = holant G :=
  valiant_holant_holographicBasisInvariance G M.1 M⁻¹.1 (by simp)

/-- Unnormalized `2 × 2` rational Hadamard matrix `[[1, 1], [1, -1]]`. -/
def hadamardTwoRat : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, -1]

/-- Definitional unfolding of `hadamardTwoRat`. -/
lemma hadamardTwoRat_def : hadamardTwoRat = !![1, 1; 1, -1] := by rfl

/-- Evaluation rule for `hadamardTwoRat`. -/
@[simp, grind =] lemma hadamardTwoRat_apply (i j : Fin 2) :
    hadamardTwoRat i j = (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℚ) i j := by rfl

/-- Rational inverse `[[1/2, 1/2], [1/2, -1/2]]` of `hadamardTwoRat`. -/
def hadamardTwoRatInv : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]

/-- Definitional unfolding of `hadamardTwoRatInv`. -/
lemma hadamardTwoRatInv_def : hadamardTwoRatInv = !![1 / 2, 1 / 2; 1 / 2, -1 / 2] := by rfl

/-- Evaluation rule for `hadamardTwoRatInv`. -/
@[simp, grind =] lemma hadamardTwoRatInv_apply (i j : Fin 2) :
    hadamardTwoRatInv i j = (!![1 / 2, 1 / 2; 1 / 2, -1 / 2] : Matrix (Fin 2) (Fin 2) ℚ) i j := by
  rfl

/-- Explicit non-vacuity witness for `valiant_holant_holographicBasisInvariance` over `ℚ` using a
nontrivial bipartite grid and the Hadamard basis change `(hadamardTwoRat, hadamardTwoRatInv)`. -/
private theorem witness_valiant_holant_hadamard_rat :
    ∃ (G : BipartiteHolantGrid.{0, 0, 0} ℚ (Fin 2)),
      holant G ≠ 0 ∧ transformLeft G hadamardTwoRat ≠ G ∧
      holant (transformRight (transformLeft G hadamardTwoRat) hadamardTwoRatInv) = holant G := by
  let G : BipartiteHolantGrid.{0, 0, 0} ℚ (Fin 2) :=
    { L := Fin 1, V := Fin 1, E := Fin 2
      finL := inferInstance, finV := inferInstance, finE := inferInstance, decE := inferInstance
      leftArity := fun _ ↦ 2, rightArity := fun _ ↦ 2
      leftEdge := Equiv.mk (fun p ↦ p.2) (fun e ↦ ⟨0, e⟩)
        (fun ⟨u, e⟩ ↦ Sigma.ext (Fin.eq_zero u).symm HEq.rfl) (fun _ ↦ rfl)
      rightEdge := Equiv.mk (fun p ↦ p.2) (fun e ↦ ⟨0, e⟩)
        (fun ⟨v, e⟩ ↦ Sigma.ext (Fin.eq_zero v).symm HEq.rfl) (fun _ ↦ rfl)
      leftSig := fun _ x ↦ if x 0 = x 1 then 1 else 0
      rightSig := fun _ z ↦ if z 0 = 0 ∧ z 1 = 0 then 2 else 1 }
  have hMN : hadamardTwoRat * hadamardTwoRatInv = 1 := by
    unfold hadamardTwoRat hadamardTwoRatInv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hsum2 : ∀ f : (Fin 2 → Fin 2) → ℚ,
      (∑ x : Fin 2 → Fin 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    rw [Fintype.sum_equiv
      (Equiv.mk (fun x : Fin 2 → Fin 2 ↦ (x 0, x 1)) (fun p : Fin 2 × Fin 2 ↦ ![p.1, p.2])
        (fun x ↦ funext fun i ↦ by fin_cases i <;> rfl)
        (fun ⟨a, b⟩ ↦ rfl))
      f (fun p ↦ f ![p.1, p.2]) (fun x ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl))]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hne0 : holant G ≠ 0 := by
    have hval : holant G = 3 := by
      unfold holant
      dsimp only [G]
      rw [hsum2]
      norm_num [Fin.prod_univ_one]
    rw [hval]; norm_num
  have hdiff : transformLeft G hadamardTwoRat ≠ G := by
    intro h
    have hhol : holant (transformLeft G hadamardTwoRat) = holant G := congrArg holant h
    have hval1 : holant (transformLeft G hadamardTwoRat) = 6 := by
      unfold holant transformLeft hadamardTwoRat
      dsimp only [G]
      rw [hsum2]
      simp only [Fin.prod_univ_one]
      simp_rw [hsum2]
      norm_num
    have hval2 : holant G = 3 := by
      unfold holant
      dsimp only [G]
      rw [hsum2]
      norm_num [Fin.prod_univ_one]
    rw [hval1, hval2] at hhol
    norm_num at hhol
  exact ⟨G, hne0, hdiff, valiant_holant_holographicBasisInvariance G _ _ hMN⟩

end ValiantHolant

end PaperLib.Computability.SchaeferHolantKernel
