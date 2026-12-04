module

public import PaperLib.ModelTheory.Classification.DistalTheory

import PaperLib.Combinatorics.SetFamily.MatousekHelly
import PaperLib.ModelTheory.NIP.DistalNip
import PaperLib.ModelTheory.NIP.DistalPairTower
import Mathlib.Data.Fintype.Pi
import Mathlib.ModelTheory.Satisfiability

/-!
# Weak Distal Cell Decompositions from Strong Honest Definitions

This module proves Simon's theorem that every partitioned first-order formula over a model of a
distal complete theory admits a weak distal cell decomposition
(`PaperLib.FirstOrder.Language.Theory.IsDistal.admitsWeakDistalDecompIn` and its
arbitrary-finite-variable form
`PaperLib.FirstOrder.Language.Theory.IsDistal.admitsWeakDistalDecompIn_of_finite`), together with
the resulting characterization of distality of complete theories
(`PaperLib.FirstOrder.Language.Theory.isDistal_completeTheory_iff_forall_admitsWeakDistalDecompIn`),
under standard Lean axioms.

The proof combines:
1. `PaperLib.FirstOrder.Language.Theory.IsDistal.isNIPIn_of_finite` and Assouad's dual shatter
   bound `FirstOrder.Language.Formula.not_hasShatteredSetOfCard_opp_two_pow` for cell-honesty
   formulas;
2. Simon's strong honest definition theorem in saturated pair extensions
   (`PaperLib.FirstOrder.Language.exists_strongHonestDef_in_saturated_extension`) and first-order
   compactness (`FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`) to extract a
   uniform finite list of candidate cell formulas satisfying a $k$-intersection property;
3. Matoušek's $(k, k)$-piercing theorem (`PaperLib.Finset.exists_hittingSet_of_forall_kInter`) to
   turn the $k$-intersection property into a uniformly bounded conjunction of honest cell formulas.

## Main results

- `PaperLib.FirstOrder.Language.Theory.IsDistal.admitsWeakDistalDecompIn`: every partitioned
  formula `φ : L.Formula (Fin p ⊕ Fin q)` over a nonempty model `M` of a distal complete theory
  admits a weak distal cell decomposition in `M`.
- `PaperLib.FirstOrder.Language.Theory.IsDistal.admitsWeakDistalDecompIn_of_finite`: arbitrary
  finite-tuple form for `φ : L.Formula (α ⊕ β)` with `[Finite α] [Finite β]`.
- `PaperLib.FirstOrder.Language.Theory.isDistal_completeTheory_iff_forall_admitsWeakDistalDecompIn`:
  a complete theory `L.completeTheory M` is distal if and only if every partitioned `L`-formula in
  finite variable tuples admits a weak distal cell decomposition in `M`.

## References

- P. Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic 164 (2013), 294–318,
  https://doi.org/10.1016/j.apal.2012.10.015.
- A. Chernikov and S. Starchenko, *Regularity lemma for distal structures*, J. Eur. Math. Soc.
  20 (2018), 2437–2466, https://doi.org/10.4171/JEMS/816.
-/

public section

universe u v w u₁ u₂

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Cell-Honesty Formulas and Pair-Language Intersection Sentences -/

section HonestFormulas

private noncomputable def honestFormula {L : Language.{u, v}} {p q : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) :
    L.Formula ((Fin (c.1 + 1) × Fin q) ⊕ (Fin p ⊕ Fin q)) :=
  let θa : L.Formula ((Fin (c.1 + 1) × Fin q) ⊕ (Fin p ⊕ Fin q)) :=
    c.2.relabel (Sum.elim (fun i ↦ Sum.inr (Sum.inl i)) Sum.inl)
  let θx : L.Formula (((Fin (c.1 + 1) × Fin q) ⊕ (Fin p ⊕ Fin q)) ⊕ Fin p) :=
    c.2.relabel (Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inl s)))
  let φx : L.Formula (((Fin (c.1 + 1) × Fin q) ⊕ (Fin p ⊕ Fin q)) ⊕ Fin p) :=
    φ.relabel (Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inr (Sum.inr j))))
  let φa : L.Formula (((Fin (c.1 + 1) × Fin q) ⊕ (Fin p ⊕ Fin q)) ⊕ Fin p) :=
    φ.relabel (Sum.elim (fun i ↦ Sum.inl (Sum.inr (Sum.inl i)))
      (fun j ↦ Sum.inl (Sum.inr (Sum.inr j))))
  θa ⊓ (θx.imp (φx.iff φa)).iAlls (Fin p)

private lemma realize_honestFormula_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))
    (b : Fin (c.1 + 1) × Fin q → M) (a : Fin p → M) (d : Fin q → M) :
    (honestFormula φ c).Realize (Sum.elim b (Sum.elim a d)) ↔
      c.2.Realize (Sum.elim a b) ∧
      ∀ x : Fin p → M, c.2.Realize (Sum.elim x b) →
        (φ.Realize (Sum.elim x d) ↔ φ.Realize (Sum.elim a d)) := by
  simp only [honestFormula, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_relabel]
  refine and_congr (Eq.to_iff (congrArg c.2.Realize (by ext (_ | _) <;> rfl))) ?_
  refine forall_congr' fun x ↦ imp_congr
    (Eq.to_iff (congrArg c.2.Realize (by ext (_ | _) <;> rfl)))
    (iff_congr (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)))
      (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))))

private def pairPredFormula (L : Language.{u, v}) (p q : ℕ) :
    (pairExtLang L p q).Formula (Fin q) :=
  (pairExtRel L p q).formula Term.var

private lemma realize_pairPredFormula_iff {L : Language.{u, v}} {N : Type w}
    {p q : ℕ} [(pairExtLang L p q).Structure N] (d : Fin q → N) :
    (pairPredFormula L p q).Realize d ↔ d ∈ pairExtPred L p q N := by
  simp [pairPredFormula, Formula.realize_rel]

private noncomputable def pairNonemptySentence (L : Language.{u, v}) (p q : ℕ) :
    (pairExtLang L p q).Sentence :=
  ((pairPredFormula L p q).relabel (Sum.inr : Fin q → Empty ⊕ Fin q)).iExs (Fin q)

private lemma realize_pairNonemptySentence_iff {L : Language.{u, v}} {N : Type w}
    {p q : ℕ} [(pairExtLang L p q).Structure N] :
    N ⊨ pairNonemptySentence L p q ↔ (pairExtPred L p q N).Nonempty := by
  rw [pairNonemptySentence, Sentence.Realize, Formula.realize_iExs]
  refine exists_congr fun d ↦ ?_
  rw [Formula.realize_relabel, show Sum.elim (default : Empty → N) d ∘ Sum.inr = d by rfl,
    realize_pairPredFormula_iff]

private noncomputable def pairHonestExistFormula {L : Language.{u, v}} {p q : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) (k : ℕ) :
    (pairExtLang L p q).Formula (Fin k × Fin q) :=
  let predConj : (pairExtLang L p q).Formula ((Fin k × Fin q) ⊕ (Fin (c.1 + 1) × Fin q)) :=
    Formula.iInf fun j : Fin (c.1 + 1) ↦
      (pairPredFormula L p q).relabel (fun t : Fin q ↦ Sum.inr (j, t))
  let honestConj : (pairExtLang L p q).Formula ((Fin k × Fin q) ⊕ (Fin (c.1 + 1) × Fin q)) :=
    Formula.iInf fun i : Fin k ↦
      ((pairExtHom L p q).onFormula (honestFormula φ c)).subst
        (Sum.elim (fun s : Fin (c.1 + 1) × Fin q ↦ Term.var (Sum.inr s))
          (Sum.elim (fun u : Fin p ↦ (pairExtConst L p q u).term)
            (fun t : Fin q ↦ Term.var (Sum.inl (i, t)))))
  (predConj ⊓ honestConj).iExs (Fin (c.1 + 1) × Fin q)

private lemma realize_pairHonestExistFormula_iff {L : Language.{u, v}} {N : Type w}
    {p q : ℕ} [(pairExtLang L p q).Structure N]
    (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) (k : ℕ)
    (d : Fin k → Fin q → N) :
    (pairHonestExistFormula φ c k).Realize (Function.uncurry d) ↔
      ∃ b : Fin (c.1 + 1) → Fin q → N,
        (∀ j, b j ∈ pairExtPred L p q N) ∧
        ∀ i : Fin k,
          @Formula.Realize L N ((pairExtHom L p q).reduct N) _ (honestFormula φ c)
            (Sum.elim (Function.uncurry b) (Sum.elim (pairExtParam L p q N) (d i))) := by
  let _ : L.Structure N := (pairExtHom L p q).reduct N
  have _ : (pairExtHom L p q).IsExpansionOn N := LHom.isExpansionOn_reduct _ N
  rw [pairHonestExistFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨bFlat, hb⟩
    rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf] at hb
    refine ⟨Function.curry bFlat, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := hb.1 j
      rw [Formula.realize_relabel, realize_pairPredFormula_iff] at hj
      exact hj
    · have hi := hb.2 i
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula] at hi
      exact (congrArg (honestFormula φ c).Realize
        (by ext (_ | (_ | _)) <;> simp [pairExtParam_apply])).mp hi
  · rintro ⟨b, hbPred, hbHon⟩
    refine ⟨Function.uncurry b, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · rw [Formula.realize_iInf]
      intro j
      rw [Formula.realize_relabel, realize_pairPredFormula_iff]
      exact hbPred j
    · rw [Formula.realize_iInf]
      intro i
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula]
      exact (congrArg (honestFormula φ c).Realize
        (by ext (_ | (_ | _)) <;> simp [pairExtParam_apply])).mpr (hbHon i)

private noncomputable def pairKInterSentence {L : Language.{u, v}} {p q : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) (k : ℕ) :
    (pairExtLang L p q).Sentence :=
  let prem : (pairExtLang L p q).Formula (Fin k × Fin q) :=
    Formula.iInf fun i : Fin k ↦ (pairPredFormula L p q).relabel (fun t : Fin q ↦ (i, t))
  ((prem.imp (pairHonestExistFormula φ c k)).relabel
    (Sum.inr : Fin k × Fin q → Empty ⊕ (Fin k × Fin q))).iAlls (Fin k × Fin q)

private lemma realize_pairKInterSentence_iff {L : Language.{u, v}} {N : Type w}
    {p q : ℕ} [(pairExtLang L p q).Structure N]
    (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) (k : ℕ) :
    N ⊨ pairKInterSentence φ c k ↔
      ∀ d : Fin k → Fin q → N, (∀ i, d i ∈ pairExtPred L p q N) →
        ∃ b : Fin (c.1 + 1) → Fin q → N,
          (∀ j, b j ∈ pairExtPred L p q N) ∧
          ∀ i : Fin k,
            @Formula.Realize L N ((pairExtHom L p q).reduct N) _ (honestFormula φ c)
              (Sum.elim (Function.uncurry b) (Sum.elim (pairExtParam L p q N) (d i))) := by
  rw [pairKInterSentence, Sentence.Realize, Formula.realize_iAlls]
  constructor
  · intro h d hd
    have h1 := h (Function.uncurry d)
    rw [Formula.realize_relabel,
      show Sum.elim (default : Empty → N) (Function.uncurry d) ∘ Sum.inr = Function.uncurry d
        by rfl,
      Formula.realize_imp, Formula.realize_iInf, realize_pairHonestExistFormula_iff] at h1
    exact h1 fun i ↦ by
      rw [Formula.realize_relabel, realize_pairPredFormula_iff]
      exact hd i
  · intro h dFlat
    rw [Formula.realize_relabel,
      show Sum.elim (default : Empty → N) dFlat ∘ Sum.inr = dFlat by rfl,
      Formula.realize_imp, Formula.realize_iInf]
    intro hd
    have hcur : (pairHonestExistFormula φ c k).Realize
        (Function.uncurry (Function.curry dFlat)) :=
      (realize_pairHonestExistFormula_iff φ c k (Function.curry dFlat)).mpr
        (h (Function.curry dFlat) fun i ↦ by
          have hi := hd i
          rwa [Formula.realize_relabel, realize_pairPredFormula_iff] at hi)
    simpa only [Function.uncurry_curry] using hcur

end HonestFormulas

/-! ### 2. Unsatisfiability and Compactness Extraction -/

section CompactnessExtraction

private lemma exists_finlist_pairKInterSentence
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q))
    (kOf : (Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) → ℕ) :
    ∃ C : List (Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))),
      C ≠ [] ∧
      ∀ (B₀ : Finset (Fin q → M)), B₀.Nonempty → ∀ (a₀ : Fin p → M),
        ∃ c ∈ C,
          @Sentence.Realize (pairExtLang L p q) M
            (pairExtStructure p q a₀ (B₀ : Set (Fin q → M)))
            (pairKInterSentence φ c (kOf c)) := by
  classical
  let Cell := Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))
  let Γ : (pairExtLang L p q).Theory :=
    (pairExtHom L p q).onTheory (L.completeTheory M) ∪ {pairNonemptySentence L p q} ∪
      Set.range (fun c : Cell ↦ ∼(pairKInterSentence φ c (kOf c)))
  have hunsat : ¬ Γ.IsSatisfiable := by
    rintro ⟨M₀⟩
    let _ : L.Structure M₀ := (pairExtHom L p q).reduct M₀
    have _ : (pairExtHom L p q).IsExpansionOn M₀ := LHom.isExpansionOn_reduct _ M₀
    have hM₀T : (M₀ : Type (max u v)) ⊨ L.completeTheory M :=
      (LHom.onTheory_model (pairExtHom L p q) (L.completeTheory M)).mp
        (M₀.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
    have hB₀ : (pairExtPred L p q M₀).Nonempty := by
      have hne : (M₀ : Type (max u v)) ⊨ pairNonemptySentence L p q :=
        M₀.is_model.realize_of_mem _
          (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _)))
      exact (realize_pairNonemptySentence_iff).mp hne
    obtain ⟨N, instN, e, r, θ, bStar, hbStar_pred, hθ_a, hθ_honest⟩ :=
      exists_strongHonestDef_in_saturated_extension (Theory.isDistal_iff.mp hdist) φ M₀ hM₀T hB₀
    let c : Cell := ⟨r, θ⟩
    have hM₀_kInter : (M₀ : Type (max u v)) ⊨ pairKInterSentence φ c (kOf c) := by
      rw [realize_pairKInterSentence_iff]
      intro d hd
      rw [← realize_pairHonestExistFormula_iff, ← e.map_formula]
      have hcomp : e ∘ Function.uncurry d = Function.uncurry (fun i ↦ e ∘ d i) := by
        ext ⟨i, t⟩; rfl
      rw [hcomp, realize_pairHonestExistFormula_iff]
      refine ⟨bStar, hbStar_pred, fun i ↦ ?_⟩
      let _ : L.Structure N := (pairExtHom L p q).reduct N
      have hparam : pairExtParam L p q N = fun u ↦ e (pairExtParam L p q M₀ u) :=
        funext fun u ↦ (map_pairExtParam e u).symm
      rw [hparam, realize_honestFormula_iff]
      exact ⟨hθ_a, fun a' ha' ↦ hθ_honest a' (d i) (hd i) ha'⟩
    have hM₀_not : (M₀ : Type (max u v)) ⊨ ∼(pairKInterSentence φ c (kOf c)) :=
      M₀.is_model.realize_of_mem _ (Set.mem_union_right _ ⟨c, rfl⟩)
    rw [Sentence.realize_not] at hM₀_not
    exact hM₀_not hM₀_kInter
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
  simp only [Theory.IsFinitelySatisfiable, not_forall] at hunsat
  obtain ⟨Δ, hΔ_sub, hΔ_unsat⟩ := hunsat
  let Δneg : Finset ((pairExtLang L p q).Sentence) :=
    Δ.filter (fun σ ↦ ∃ c : Cell, σ = ∼(pairKInterSentence φ c (kOf c)))
  have hmemNeg : ∀ s : ↥Δneg, ∃ c : Cell, s.1 = ∼(pairKInterSentence φ c (kOf c)) :=
    fun s ↦ (Finset.mem_filter.mp s.2).2
  let C : List Cell := Δneg.attach.toList.map fun s ↦ Classical.choose (hmemNeg s)
  have hcover : ∀ (B₀ : Finset (Fin q → M)), B₀.Nonempty → ∀ (a₀ : Fin p → M),
      ∃ c ∈ C,
        @Sentence.Realize (pairExtLang L p q) M
          (pairExtStructure p q a₀ (B₀ : Set (Fin q → M)))
          (pairKInterSentence φ c (kOf c)) := by
    intro B₀ hB₀ a₀
    by_contra hnone
    push Not at hnone
    let _ : (pairExtLang L p q).Structure M :=
      pairExtStructure p q a₀ (B₀ : Set (Fin q → M))
    have _ : (pairExtHom L p q).IsExpansionOn M :=
      pairExtHom_isExpansionOn_pairExtStructure p q a₀ (B₀ : Set (Fin q → M))
    have hModΔ : M ⊨ (Δ : (pairExtLang L p q).Theory) := by
      rw [Theory.model_iff]
      intro σ hσΔ
      rcases hΔ_sub hσΔ with (hT | hne) | ⟨c, rfl⟩
      · rcases hT with ⟨τ, hτ, rfl⟩
        exact (LHom.realize_onSentence M (pairExtHom L p q) τ).mpr hτ
      · rw [Set.mem_singleton_iff] at hne
        subst hne
        exact (realize_pairNonemptySentence_iff).mpr (by
          rw [pairExtPred_pairExtStructure]
          exact Finset.coe_nonempty.mpr hB₀)
      · dsimp only
        have hmem : ∼(pairKInterSentence φ c (kOf c)) ∈ Δneg :=
          Finset.mem_filter.mpr ⟨hσΔ, c, rfl⟩
        let s : ↥Δneg := ⟨∼(pairKInterSentence φ c (kOf c)), hmem⟩
        let c' : Cell := Classical.choose (hmemNeg s)
        have hc'_eq : ∼(pairKInterSentence φ c (kOf c)) = ∼(pairKInterSentence φ c' (kOf c')) :=
          Classical.choose_spec (hmemNeg s)
        have hc'_mem : c' ∈ C :=
          List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_attach Δneg s), rfl⟩
        rw [hc'_eq, Sentence.realize_not]
        exact hnone c' hc'_mem
    exact hΔ_unsat (Theory.Model.isSatisfiable (T := (Δ : (pairExtLang L p q).Theory)) M)
  refine ⟨C, ?_, hcover⟩
  intro hCnil
  obtain ⟨c, hc, _⟩ :=
    hcover {fun _ ↦ Classical.arbitrary M} (Finset.singleton_nonempty _)
      (fun _ ↦ Classical.arbitrary M)
  rw [hCnil] at hc
  exact List.not_mem_nil hc

end CompactnessExtraction

/-! ### 3. Matoušek Piercing and Conjunction Cells -/

section MatousekPiercing

private def conjCellIdxEquiv (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    Fin m × Fin (r + 1) ≃ Fin (m * (r + 1) - 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by
    have hpos : 1 ≤ m * (r + 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero r))
    omega))

private noncomputable def conjCell {L : Language.{u, v}} {p q : ℕ}
    (m : ℕ) (hm : 1 ≤ m)
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))) :
    Σ r' : ℕ, L.Formula (Fin p ⊕ (Fin (r' + 1) × Fin q)) :=
  ⟨m * (c.1 + 1) - 1, Formula.iInf fun t : Fin m ↦
    c.2.relabel (Sum.map id fun s : Fin (c.1 + 1) × Fin q ↦
      (conjCellIdxEquiv m hm c.1 (t, s.1), s.2))⟩

private lemma realize_conjCell_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p q : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))
    (a : Fin p → M) (b : Fin m → Fin (c.1 + 1) → Fin q → M) :
    (conjCell m hm c).2.Realize
        (Sum.elim a (fun s ↦
          b ((conjCellIdxEquiv m hm c.1).symm s.1).1
            ((conjCellIdxEquiv m hm c.1).symm s.1).2 s.2)) ↔
      ∀ t : Fin m, c.2.Realize (Sum.elim a (fun s ↦ b t s.1 s.2)) := by
  dsimp only [conjCell]
  rw [Formula.realize_iInf]
  refine forall_congr' fun t ↦ ?_
  rw [Formula.realize_relabel]
  exact Eq.to_iff (congrArg c.2.Realize (by
    ext (_ | ⟨j, u⟩)
    · rfl
    · have h : (conjCellIdxEquiv m hm c.1).symm (conjCellIdxEquiv m hm c.1 (t, j)) = (t, j) :=
        (conjCellIdxEquiv m hm c.1).symm_apply_apply (t, j)
      simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
      exact congrArg (fun p : Fin m × Fin (c.1 + 1) ↦ b p.1 p.2 u) h))

private lemma exists_conjCell_of_pairKInter
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q))
    (c : Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))
    {d : ℕ} (hd : ¬ (honestFormula φ c).HasShatteredSetOfCard M d)
    {B₀ : Finset (Fin q → M)} (hB₀ : B₀.Nonempty) (a₀ : Fin p → M)
    (hkInter : @Sentence.Realize (pairExtLang L p q) M
      (pairExtStructure p q a₀ (B₀ : Set (Fin q → M)))
      (pairKInterSentence φ c (2 ^ d))) :
    let m : ℕ := PaperLib.Finset.matousekPiercingBound d (2 ^ d)
    let c' := conjCell m (PaperLib.Finset.matousekPiercingBound_pos d (2 ^ d)) c
    ∃ bBar : Fin (c'.1 + 1) → Fin q → M,
      (∀ j, bBar j ∈ B₀) ∧
      c'.2.Realize (Sum.elim a₀ (fun s ↦ bBar s.1 s.2)) ∧
      ∀ (a' : Fin p → M), ∀ y ∈ B₀,
        c'.2.Realize (Sum.elim a' (fun s ↦ bBar s.1 s.2)) →
          (φ.Realize (Sum.elim a' y) ↔ φ.Realize (Sum.elim a₀ y)) := by
  classical
  let k : ℕ := 2 ^ d
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hkOpp : ¬ (honestFormula φ c).opp.HasShatteredSetOfCard M k :=
    Formula.not_hasShatteredSetOfCard_opp_two_pow hd
  let V := Fin (c.1 + 1) → ↥B₀
  let flat : V → (Fin (c.1 + 1) × Fin q → M) := fun v s ↦ (v s.1).1 s.2
  have hflat_inj : Function.Injective flat := by
    intro v₁ v₂ hEq
    funext j
    apply Subtype.ext
    funext u
    exact congrFun hEq (j, u)
  let cellSet : (Fin q → M) → Finset V := fun y ↦
    Finset.univ.filter fun v : V ↦
      (honestFormula φ c).Realize (Sum.elim (flat v) (Sum.elim a₀ y))
  let ℱ : Finset (Finset V) := B₀.image cellSet
  have hℱ_ne : ℱ.Nonempty := hB₀.image cellSet
  have hvc : ℱ.vcDim ≤ d := by
    refine Finset.sup_le fun s hs ↦ ?_
    by_contra hgt
    have hle : d ≤ s.card := by omega
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hle
    have hs'_shat : ℱ.Shatters s' := (Finset.mem_shatterer.mp hs).mono_right hs'_sub
    refine hd ⟨s'.image flat, by rw [Finset.card_image_of_injective _ hflat_inj, hs'_card],
      fun U hU ↦ ?_⟩
    obtain ⟨A, hAℱ, hAs'⟩ :=
      hs'_shat (t := s'.filter fun v ↦ flat v ∈ U) (Finset.filter_subset _ _)
    rcases Finset.mem_image.mp hAℱ with ⟨y, _, rfl⟩
    refine ⟨Sum.elim a₀ y, Set.ext fun w ↦ ?_⟩
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Formula.mem_fiber_iff]
    constructor
    · rintro ⟨⟨v, hvs', rfl⟩, hhon⟩
      have hv_inter : v ∈ s' ∩ cellSet y :=
        Finset.mem_inter.mpr ⟨hvs', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhon⟩⟩
      rw [hAs', Finset.mem_filter] at hv_inter
      exact hv_inter.2
    · intro hwU
      rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hwU)) with ⟨v, hvs', rfl⟩
      have hv_inter : v ∈ s' ∩ cellSet y := hAs'.symm ▸ Finset.mem_filter.mpr ⟨hvs', hwU⟩
      exact ⟨⟨v, hvs', rfl⟩, (Finset.mem_filter.mp (Finset.mem_inter.mp hv_inter).2).2⟩
  have hdual : ∀ T : Finset (Finset V), T ⊆ ℱ →
      (Finset.univ.image (fun v : V ↦ T.filter (fun S ↦ v ∈ S))).card ≤
        ∑ j ∈ Finset.range k, T.card.choose j := by
    intro T hT
    let yOf : ↥T → Fin q → M := fun A ↦ Classical.choose (Finset.mem_image.mp (hT A.2))
    have hyOf_eq : ∀ A : ↥T, cellSet (yOf A) = A.1 := fun A ↦
      (Classical.choose_spec (Finset.mem_image.mp (hT A.2))).2
    let embT : ↥T → (Fin p ⊕ Fin q → M) := fun A ↦ Sum.elim a₀ (yOf A)
    have hembT_inj : Function.Injective embT := by
      intro A₁ A₂ hEq
      have hy : yOf A₁ = yOf A₂ := funext fun u ↦ by
        simpa [embT] using congrFun hEq (Sum.inr u)
      exact Subtype.ext (by rw [← hyOf_eq A₁, ← hyOf_eq A₂, hy])
    let D : Set (Fin p ⊕ Fin q → M) := Set.range embT
    have hD_fin : D.Finite := Set.finite_range embT
    have hD_ncard : D.ncard = T.card := by
      rw [Set.ncard_range_of_injective hembT_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
    let toTrace : Finset (Finset V) → Set (Fin p ⊕ Fin q → M) := fun R ↦
      {z | ∃ A : ↥T, A.1 ∈ R ∧ embT A = z}
    let img := Finset.univ.image (fun v : V ↦ T.filter (fun S ↦ v ∈ S))
    have htoTrace_mem : ∀ R ∈ img, toTrace R ∈ (honestFormula φ c).opp.traceFamily M D := by
      intro R hR
      rcases Finset.mem_image.mp hR with ⟨v, -, rfl⟩
      refine ⟨flat v, Set.ext fun z ↦ ?_⟩
      simp only [toTrace, Set.mem_ofPred_eq, Set.mem_inter_iff, D, Set.mem_range,
        Formula.mem_fiber_iff, Formula.realize_opp, Finset.mem_filter]
      constructor
      · rintro ⟨A, ⟨_, hvA⟩, rfl⟩
        refine ⟨⟨A, rfl⟩, ?_⟩
        rw [← hyOf_eq A, Finset.mem_filter] at hvA
        exact hvA.2
      · rintro ⟨⟨A, rfl⟩, hhon⟩
        refine ⟨A, ⟨A.2, ?_⟩, rfl⟩
        rw [← hyOf_eq A]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhon⟩
    have htoTrace_inj : Set.InjOn toTrace (img : Set (Finset (Finset V))) := by
      intro R₁ hR₁ R₂ hR₂ hEq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hR₁) with ⟨v₁, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hR₂) with ⟨v₂, -, rfl⟩
      ext A
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hAT, hv₁⟩
        have hmem : embT ⟨A, hAT⟩ ∈ toTrace (T.filter fun S ↦ v₁ ∈ S) :=
          ⟨⟨A, hAT⟩, Finset.mem_filter.mpr ⟨hAT, hv₁⟩, rfl⟩
        rw [hEq] at hmem
        rcases hmem with ⟨B, hB, hBA⟩
        have hBA' : B = ⟨A, hAT⟩ := hembT_inj hBA
        subst hBA'
        exact ⟨hAT, (Finset.mem_filter.mp hB).2⟩
      · rintro ⟨hAT, hv₂⟩
        have hmem : embT ⟨A, hAT⟩ ∈ toTrace (T.filter fun S ↦ v₂ ∈ S) :=
          ⟨⟨A, hAT⟩, Finset.mem_filter.mpr ⟨hAT, hv₂⟩, rfl⟩
        rw [← hEq] at hmem
        rcases hmem with ⟨B, hB, hBA⟩
        have hBA' : B = ⟨A, hAT⟩ := hembT_inj hBA
        subst hBA'
        exact ⟨hAT, (Finset.mem_filter.mp hB).2⟩
    have htr_fin := (honestFormula φ c).opp.finite_traceFamily (M := M) hD_fin
    have hcard_le : img.card ≤ ((honestFormula φ c).opp.traceFamily M D).ncard := by
      have hsub : img.image toTrace ⊆ htr_fin.toFinset := by
        intro Z hZ
        rcases Finset.mem_image.mp hZ with ⟨R, hR, rfl⟩
        exact htr_fin.mem_toFinset.mpr (htoTrace_mem R hR)
      calc
        img.card = (img.image toTrace).card := (Finset.card_image_of_injOn htoTrace_inj).symm
        _ ≤ htr_fin.toFinset.card := Finset.card_le_card hsub
        _ = ((honestFormula φ c).opp.traceFamily M D).ncard :=
          (Set.ncard_eq_toFinset_card _ htr_fin).symm
    have hbound := Formula.ncard_traceFamily_le_sum_choose hk1 hkOpp hD_fin
    rw [hD_ncard] at hbound
    exact hcard_le.trans hbound
  have hinter : ∀ g : Fin k → Finset V, (∀ i, g i ∈ ℱ) → ∃ v : V, ∀ i, v ∈ g i := by
    intro g hg
    let y : Fin k → Fin q → M := fun i ↦ Classical.choose (Finset.mem_image.mp (hg i))
    have hy_mem : ∀ i, y i ∈ B₀ := fun i ↦ (Classical.choose_spec (Finset.mem_image.mp (hg i))).1
    have hy_eq : ∀ i, cellSet (y i) = g i := fun i ↦
      (Classical.choose_spec (Finset.mem_image.mp (hg i))).2
    let instPair : (pairExtLang L p q).Structure M :=
      pairExtStructure p q a₀ (B₀ : Set (Fin q → M))
    have hkInter' := (@realize_pairKInterSentence_iff L M p q instPair φ c k).mp hkInter
    obtain ⟨b, hbPred, hbHon⟩ := hkInter' y (fun i ↦ by
      rw [pairExtPred_pairExtStructure]; exact hy_mem i)
    have hbB₀ : ∀ j, b j ∈ B₀ := fun j ↦ by
      have hj := hbPred j; rwa [pairExtPred_pairExtStructure] at hj
    refine ⟨fun j ↦ ⟨b j, hbB₀ j⟩, fun i ↦ ?_⟩
    rw [← hy_eq i, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi := hbHon i
    rw [pairExtHom_reduct_pairExtStructure, pairExtParam_pairExtStructure] at hi
    exact hi
  let m : ℕ := PaperLib.Finset.matousekPiercingBound d k
  have hm : 1 ≤ m := PaperLib.Finset.matousekPiercingBound_pos d k
  obtain ⟨H, hHcard, hHhit⟩ :=
    PaperLib.Finset.exists_hittingSet_of_forall_kInter ℱ hℱ_ne hk1 hvc hdual hinter
  let H' : Finset V := H.filter fun v ↦ c.2.Realize (Sum.elim a₀ (flat v))
  have hH'_hit : ∀ y ∈ B₀, ∃ v ∈ H', v ∈ cellSet y := by
    intro y hy
    obtain ⟨v, hv⟩ := hHhit (cellSet y) (Finset.mem_image_of_mem cellSet hy)
    rcases Finset.mem_inter.mp hv with ⟨hvCell, hvH⟩
    have hhon : (honestFormula φ c).Realize (Sum.elim (flat v) (Sum.elim a₀ y)) :=
      (Finset.mem_filter.mp hvCell).2
    have hθa : c.2.Realize (Sum.elim a₀ (flat v)) :=
      ((realize_honestFormula_iff φ c (flat v) a₀ y).mp hhon).1
    exact ⟨v, Finset.mem_filter.mpr ⟨hvH, hθa⟩, hvCell⟩
  obtain ⟨y₀, hy₀⟩ := hB₀
  obtain ⟨v₀, hv₀H', _⟩ := hH'_hit y₀ hy₀
  have hH'_card : H'.card ≤ m := (Finset.card_filter_le _ _).trans hHcard
  let eH : Fin H'.card ≃ ↥H' := H'.equivFin.symm
  let f : Fin m → V := fun t ↦ if ht : t.1 < H'.card then (eH ⟨t.1, ht⟩).1 else v₀
  have hf_mem : ∀ t : Fin m, f t ∈ H' := fun t ↦ by
    dsimp only [f]; split_ifs with ht
    · exact (eH ⟨t.1, ht⟩).2
    · exact hv₀H'
  have hf_surj : ∀ v ∈ H', ∃ t : Fin m, f t = v := fun v hv ↦ by
    let idx : Fin H'.card := eH.symm ⟨v, hv⟩
    refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hH'_card⟩, ?_⟩
    dsimp only [f]
    simp only [idx.2, ↓reduceDIte]
    change (eH (eH.symm ⟨v, hv⟩)).1 = v
    simp
  let e := conjCellIdxEquiv m hm c.1
  let bTuple : Fin m → Fin (c.1 + 1) → Fin q → M := fun t j ↦ (f t j).1
  refine ⟨fun idx ↦ bTuple (e.symm idx).1 (e.symm idx).2,
    fun idx ↦ (f (e.symm idx).1 (e.symm idx).2).2, ?_, ?_⟩
  · exact (realize_conjCell_iff m hm c a₀ bTuple).mpr fun t ↦ (Finset.mem_filter.mp (hf_mem t)).2
  · intro a' y hy ha'
    have ha'' := (realize_conjCell_iff m hm c a' bTuple).mp ha'
    obtain ⟨v, hvH', hvCell⟩ := hH'_hit y hy
    obtain ⟨t, rfl⟩ := hf_surj v hvH'
    have hhon : (honestFormula φ c).Realize (Sum.elim (flat (f t)) (Sum.elim a₀ y)) :=
      (Finset.mem_filter.mp hvCell).2
    exact ((realize_honestFormula_iff φ c (flat (f t)) a₀ y).mp hhon).2 a' (ha'' t)

end MatousekPiercing

/-! ### 4. Weak Distal Cell Decompositions for Distal Complete Theories -/

section MainDecomp

/-- **Simon's Weak Distal Cell Decomposition Theorem**: if the complete theory `L.completeTheory M`
of a nonempty `L`-structure `M` is distal, then every partitioned formula
`φ : L.Formula (Fin p ⊕ Fin q)` admits a weak distal cell decomposition in `M`. -/
theorem Theory.IsDistal.admitsWeakDistalDecompIn
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q)) :
    φ.AdmitsWeakDistalDecompIn M := by
  classical
  let Cell := Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q))
  let dOf : Cell → ℕ := fun c ↦
    Classical.choose (Theory.IsDistal.isNIPIn_of_finite hdist (honestFormula φ c))
  have hdOf : ∀ c : Cell, ¬ (honestFormula φ c).HasShatteredSetOfCard M (dOf c) := fun c ↦
    Classical.choose_spec (Theory.IsDistal.isNIPIn_of_finite hdist (honestFormula φ c))
  let kOf : Cell → ℕ := fun c ↦ 2 ^ (dOf c)
  obtain ⟨C, hCne, hCcover⟩ := exists_finlist_pairKInterSentence hdist φ kOf
  let mkCell : Cell → Cell := fun c ↦
    conjCell (PaperLib.Finset.matousekPiercingBound (dOf c) (kOf c))
      (PaperLib.Finset.matousekPiercingBound_pos (dOf c) (kOf c)) c
  refine ⟨C.map mkCell, ?_, fun B₀ hB₀ a₀ ↦ ?_⟩
  · intro hnil
    exact hCne (List.map_eq_nil_iff.mp hnil)
  · obtain ⟨c, hcC, hkInter⟩ := hCcover B₀ hB₀ a₀
    obtain ⟨bBar, hbBar, ha₀, hhon⟩ :=
      exists_conjCell_of_pairKInter φ c (hdOf c) hB₀ a₀ hkInter
    exact ⟨mkCell c, List.mem_map_of_mem hcC, bBar, hbBar, ha₀, hhon⟩

/-- Arbitrary finite-variable-tuple form of `Theory.IsDistal.admitsWeakDistalDecompIn`: if
`L.completeTheory M` is distal for a nonempty `L`-structure `M`, then every partitioned formula
`φ : L.Formula (α ⊕ β)` with `[Finite α] [Finite β]` admits a weak distal cell decomposition in
`M`. -/
theorem Theory.IsDistal.admitsWeakDistalDecompIn_of_finite
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {α : Type u₁} {β : Type u₂} [Finite α] [Finite β]
    (φ : L.Formula (α ⊕ β)) :
    φ.AdmitsWeakDistalDecompIn M := by
  classical
  let eα : Fin (Nat.card α) ≃ α := (Finite.equivFin α).symm
  let eβ : Fin (Nat.card β) ≃ β := (Finite.equivFin β).symm
  let ψ : L.Formula (Fin (Nat.card α) ⊕ Fin (Nat.card β)) := φ.relabel (Sum.map eα.symm eβ.symm)
  obtain ⟨Ψ, hΨne, hΨ⟩ := Theory.IsDistal.admitsWeakDistalDecompIn hdist ψ
  let liftCell :
      (Σ r : ℕ, L.Formula (Fin (Nat.card α) ⊕ (Fin (r + 1) × Fin (Nat.card β)))) →
        Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)) :=
    fun c ↦ ⟨c.1, c.2.relabel (Sum.map eα (Prod.map id eβ))⟩
  have hφ_iff : ∀ (x : α → M) (y : β → M),
      φ.Realize (Sum.elim x y) ↔ ψ.Realize (Sum.elim (x ∘ eα) (y ∘ eβ)) := by
    intro x y
    rw [Formula.realize_relabel]
    exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> simp))
  refine ⟨Ψ.map liftCell, by simpa using hΨne, fun B₀ hB₀ a ↦ ?_⟩
  let B₁ : Finset (Fin (Nat.card β) → M) := B₀.image (fun y ↦ y ∘ eβ)
  obtain ⟨c, hcΨ, bBar₁, hbBar₁, ha₁, hhon₁⟩ := hΨ B₁ (hB₀.image _) (a ∘ eα)
  let bBar : Fin (c.1 + 1) → β → M := fun j ↦ bBar₁ j ∘ eβ.symm
  have hbBar_mem : ∀ j, bBar j ∈ B₀ := fun j ↦ by
    rcases Finset.mem_image.mp (hbBar₁ j) with ⟨y, hyB₀, hyEq⟩
    have hEq : bBar j = y := funext fun u ↦ by
      dsimp only [bBar]; rw [← hyEq]; simp
    exact hEq ▸ hyB₀
  have hlift_iff : ∀ x : α → M,
      (liftCell c).2.Realize (Sum.elim x (fun s ↦ bBar s.1 s.2)) ↔
        c.2.Realize (Sum.elim (x ∘ eα) (fun s ↦ bBar₁ s.1 s.2)) := by
    intro x
    dsimp only [liftCell]
    rw [Formula.realize_relabel]
    exact Eq.to_iff (congrArg c.2.Realize (by ext (_ | ⟨j, u⟩) <;> simp [bBar]))
  refine ⟨liftCell c, List.mem_map_of_mem hcΨ, bBar, hbBar_mem, (hlift_iff a).mpr ha₁,
    fun a' y hyB₀ ha' ↦ ?_⟩
  rw [hφ_iff a' y, hφ_iff a y]
  exact hhon₁ (a' ∘ eα) (y ∘ eβ) (Finset.mem_image_of_mem _ hyB₀) ((hlift_iff a').mp ha')

end MainDecomp

/-! ### 5. Characterization of Distal Complete Theories -/

section Characterization

private noncomputable def weakDistalCardSentence {L : Language.{u, v}} {p q : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q))
    (Ψ : List (Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))) (m : ℕ) : L.Sentence :=
  let body : L.Formula ((Fin m × Fin q) ⊕ Fin p) :=
    Formula.iSup fun k : Fin Ψ.length ↦
      let c := Ψ[k]
      Formula.iSup fun idx : Fin (c.1 + 1) → Fin m ↦
        let θa : L.Formula ((Fin m × Fin q) ⊕ Fin p) :=
          c.2.relabel (Sum.elim Sum.inr (fun s ↦ Sum.inl (idx s.1, s.2)))
        let θx : L.Formula (((Fin m × Fin q) ⊕ Fin p) ⊕ Fin p) :=
          c.2.relabel (Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inl (idx s.1, s.2))))
        let agreeConj : L.Formula (((Fin m × Fin q) ⊕ Fin p) ⊕ Fin p) :=
          Formula.iInf fun i : Fin m ↦
            (φ.relabel (Sum.elim Sum.inr (fun u ↦ Sum.inl (Sum.inl (i, u))))).iff
              (φ.relabel (Sum.elim (fun r ↦ Sum.inl (Sum.inr r))
                (fun u ↦ Sum.inl (Sum.inl (i, u)))))
        θa ⊓ (θx.imp agreeConj).iAlls (Fin p)
  (body.relabel (Sum.inr : ((Fin m × Fin q) ⊕ Fin p) → Empty ⊕ ((Fin m × Fin q) ⊕ Fin p))).iAlls
    ((Fin m × Fin q) ⊕ Fin p)

private lemma realize_weakDistalCardSentence_iff {L : Language.{u, v}} {N : Type w} [L.Structure N]
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q))
    (Ψ : List (Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))) (m : ℕ) :
    N ⊨ weakDistalCardSentence φ Ψ m ↔
      ∀ (d : Fin m → Fin q → N) (a : Fin p → N),
        ∃ c ∈ Ψ, ∃ idx : Fin (c.1 + 1) → Fin m,
          c.2.Realize (Sum.elim a (fun s ↦ d (idx s.1) s.2)) ∧
          ∀ (a' : Fin p → N),
            c.2.Realize (Sum.elim a' (fun s ↦ d (idx s.1) s.2)) →
            ∀ i : Fin m, (φ.Realize (Sum.elim a' (d i)) ↔ φ.Realize (Sum.elim a (d i))) := by
  rw [weakDistalCardSentence, Sentence.Realize, Formula.realize_iAlls]
  have hbody : ∀ (d : Fin m → Fin q → N) (a : Fin p → N),
      (Formula.iSup fun k : Fin Ψ.length ↦
        let c := Ψ[k]
        Formula.iSup fun idx : Fin (c.1 + 1) → Fin m ↦
          let θa : L.Formula ((Fin m × Fin q) ⊕ Fin p) :=
            c.2.relabel (Sum.elim Sum.inr (fun s ↦ Sum.inl (idx s.1, s.2)))
          let θx : L.Formula (((Fin m × Fin q) ⊕ Fin p) ⊕ Fin p) :=
            c.2.relabel (Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inl (idx s.1, s.2))))
          let agreeConj : L.Formula (((Fin m × Fin q) ⊕ Fin p) ⊕ Fin p) :=
            Formula.iInf fun i : Fin m ↦
              (φ.relabel (Sum.elim Sum.inr (fun u ↦ Sum.inl (Sum.inl (i, u))))).iff
                (φ.relabel (Sum.elim (fun r ↦ Sum.inl (Sum.inr r))
                  (fun u ↦ Sum.inl (Sum.inl (i, u)))))
          θa ⊓ (θx.imp agreeConj).iAlls (Fin p)).Realize
        (Sum.elim (Function.uncurry d) a) ↔
      ∃ c ∈ Ψ, ∃ idx : Fin (c.1 + 1) → Fin m,
        c.2.Realize (Sum.elim a (fun s ↦ d (idx s.1) s.2)) ∧
        ∀ (a' : Fin p → N),
          c.2.Realize (Sum.elim a' (fun s ↦ d (idx s.1) s.2)) →
          ∀ i : Fin m, (φ.Realize (Sum.elim a' (d i)) ↔ φ.Realize (Sum.elim a (d i))) := by
    intro d a
    simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_iInf, Formula.realize_iff, Formula.realize_relabel]
    constructor
    · rintro ⟨k, idx, ha, hall⟩
      refine ⟨Ψ[k], List.getElem_mem k.2, idx,
        (congrArg Ψ[k].2.Realize (by ext (_ | _) <;> rfl)).mp ha, fun a' ha' i ↦ ?_⟩
      have hi := hall a' ((congrArg Ψ[k].2.Realize (by ext (_ | _) <;> rfl)).mpr ha') i
      exact (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))).symm.trans
        (hi.trans (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))))
    · rintro ⟨c, hc, idx, ha, hall⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨⟨k, hk⟩, idx, (congrArg Ψ[k].2.Realize (by ext (_ | _) <;> rfl)).mpr ha,
        fun a' ha' i ↦ ?_⟩
      have hi := hall a' ((congrArg Ψ[k].2.Realize (by ext (_ | _) <;> rfl)).mp ha') i
      exact (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))).trans
        (hi.trans (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))).symm)
  constructor
  · intro h d a
    have h1 := h (Sum.elim (Function.uncurry d) a)
    rw [Formula.realize_relabel,
      show Sum.elim (default : Empty → N) (Sum.elim (Function.uncurry d) a) ∘ Sum.inr =
        Sum.elim (Function.uncurry d) a by rfl] at h1
    exact (hbody d a).mp h1
  · intro h v
    rw [Formula.realize_relabel,
      show Sum.elim (default : Empty → N) v ∘ Sum.inr = v by rfl]
    let d : Fin m → Fin q → N := fun i u ↦ v (Sum.inl (i, u))
    let a : Fin p → N := fun r ↦ v (Sum.inr r)
    have hv : v = Sum.elim (Function.uncurry d) a := by ext (⟨_, _⟩ | _) <;> rfl
    rw [hv]
    exact (hbody d a).mpr (h d a)

private lemma isWeakDistalDecompIn_of_models_completeTheory
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {N : Type (max u v)} [L.Structure N] (hN : N ⊨ L.completeTheory M)
    {p q : ℕ} {φ : L.Formula (Fin p ⊕ Fin q)}
    {Ψ : List (Σ r : ℕ, L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))}
    (hΨ : φ.IsWeakDistalDecompIn M Ψ) :
    φ.IsWeakDistalDecompIn N Ψ := by
  classical
  refine ⟨hΨ.1, fun B₀ hB₀ a ↦ ?_⟩
  let m : ℕ := B₀.card
  have hm : 0 < m := Finset.card_pos.mpr hB₀
  have hM_sent : M ⊨ weakDistalCardSentence φ Ψ m := by
    rw [realize_weakDistalCardSentence_iff]
    intro d aM
    let BM : Finset (Fin q → M) := Finset.univ.image d
    have hBM : BM.Nonempty := ⟨d ⟨0, hm⟩, Finset.mem_image_of_mem d (Finset.mem_univ _)⟩
    obtain ⟨c, hcΨ, bBar, hbBar, haM, hhon⟩ := hΨ.2 BM hBM aM
    let idx : Fin (c.1 + 1) → Fin m := fun j ↦ Classical.choose (Finset.mem_image.mp (hbBar j))
    have hidx : ∀ j, d (idx j) = bBar j := fun j ↦
      (Classical.choose_spec (Finset.mem_image.mp (hbBar j))).2
    have hfun : (fun s : Fin (c.1 + 1) × Fin q ↦ d (idx s.1) s.2) =
        (fun s : Fin (c.1 + 1) × Fin q ↦ bBar s.1 s.2) :=
      funext fun s ↦ congrFun (hidx s.1) s.2
    refine ⟨c, hcΨ, idx, hfun ▸ haM, fun a' ha' i ↦ ?_⟩
    exact hhon a' (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i)) (hfun ▸ ha')
  have hN_sent : N ⊨ weakDistalCardSentence φ Ψ m := hN.realize_of_mem _ hM_sent
  rw [realize_weakDistalCardSentence_iff] at hN_sent
  let eB : Fin m ≃ ↥B₀ := B₀.equivFin.symm
  let dN : Fin m → Fin q → N := fun i ↦ (eB i).1
  obtain ⟨c, hcΨ, idx, haN, hhonN⟩ := hN_sent dN a
  refine ⟨c, hcΨ, fun j ↦ dN (idx j), fun j ↦ (eB (idx j)).2, haN, fun a' y hy ha' ↦ ?_⟩
  let i : Fin m := eB.symm ⟨y, hy⟩
  have hdi : dN i = y := by
    dsimp only [dN, i]; simp
  simpa only [hdi] using hhonN a' ha' i

/-- **Characterization of Distal Complete Theories via Weak Distal Cell Decompositions**: for any
nonempty `L`-structure `M`, its complete theory `L.completeTheory M` is distal if and only if every
partitioned formula `φ : L.Formula (Fin p ⊕ Fin q)` admits a weak distal cell decomposition in
`M`. -/
theorem Theory.isDistal_completeTheory_iff_forall_admitsWeakDistalDecompIn
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] :
    (L.completeTheory M).IsDistal ↔
      ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q)), φ.AdmitsWeakDistalDecompIn M := by
  constructor
  · intro hdist _ _ φ
    exact Theory.IsDistal.admitsWeakDistalDecompIn hdist φ
  · intro hcell
    rw [Theory.isDistal_iff]
    intro N _ _ hN
    refine isDistalIn_of_forall_admitsWeakDistalDecompIn fun p q φ ↦ ?_
    obtain ⟨Ψ, hΨ⟩ := hcell p q φ
    exact ⟨Ψ, isWeakDistalDecompIn_of_models_completeTheory hN hΨ⟩

end Characterization

end PaperLib.FirstOrder.Language
