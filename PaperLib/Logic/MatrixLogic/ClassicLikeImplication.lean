module

public import PaperLib.Logic.MatrixLogic.PNMatrix
public import PaperLib.Logic.MatrixLogic.Disjunction

/-!
# Implication, Classic-Like Implication, and Sharp Semantic Characterization

General theory of $\textsc{Set-Set}$ implication and classic-like implication on partial
nondeterministic matrices (PNmatrices) over arbitrary algebraic signatures
`L : FirstOrder.Language`, including condition `(A1)`, the sharp characterization `(A1)*` on total
PNmatrices, and 2-element sharpness counterexamples on `Bool`. All results are proved under
standard Lean axioms.

## Main declarations

- `MatrixLogic.IsSetSetImplication`, `MatrixLogic.IsSetSetImplication.hasDedProp`,
  `MatrixLogic.IsClassicLikeImplication`, `MatrixLogic.IsClassicLikeImplication.hasDedProp`,
  `MatrixLogic.IsClassicLikeImplication.isSetSetImplication_of_disj`:
  $\textsc{Set-Set}$ implication and classic-like implication, their deduction property, and the
  reduction from classic-like implication to $\textsc{Set-Set}$ implication in the presence of a
  disjunction.
- `MatrixLogic.PNMatrix.SatisfiesWeakClassicImpCond`,
  `MatrixLogic.PNMatrix.SatisfiesClassicImpCond`,
  `MatrixLogic.PNMatrix.SatisfiesClassicImpCond.satisfiesWeakClassicImpCond_of_isTotal`,
  `MatrixLogic.PNMatrix.isClassicLikeImplication_of_satisfiesClassicImpCond`,
  `MatrixLogic.PNMatrix.isClassicLikeImplication_iff_satisfiesClassicImpCond`:
  weak and sharp classic-like implication conditions and the sharp semantic characterization on
  total PNmatrices.
- `MatrixLogic.ImpOnlyOp`, `MatrixLogic.impOnlyLang`, `MatrixLogic.impOnlySym`,
  `MatrixLogic.impOnlyTerm`, `MatrixLogic.exists_total_weakClassicImpCond_not_classicLike`,
  `MatrixLogic.exists_partial_classicLike_not_classicImpCond`:
  2-element sharpness counterexamples on `Bool`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

private theorem insert_empty_eq_singleton {α : Type*} (x : α) :
    insert x (∅ : Set α) = {x} :=
  Set.ext fun _ ↦ by simp

/-! ### 1. Implication, Classic-Like Implication, Condition (A1), and Sharpness -/

section ClassicLikeImplication

variable {L : Language.{u, v}} {P : Type*}

/-- A binary schema `impTerm` is a $\textsc{Set-Set}$ implication relative to `orTerm` for `R`. -/
def IsSetSetImplication (orTerm impTerm : L.Term (Fin 2)) (R : SetSetRelation L P) : Prop :=
  ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P) (l : List (L.Term P)),
    R (insert φ Γ) (insert ψ {χ | χ ∈ l}) ↔
      R Γ {impTerm.applyBin φ (Term.disjList1 orTerm ψ l)}

/-- Definitional expansion of `IsSetSetImplication`. -/
theorem isSetSetImplication_def (orTerm impTerm : L.Term (Fin 2)) (R : SetSetRelation L P) :
    IsSetSetImplication orTerm impTerm R =
      ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P) (l : List (L.Term P)),
        R (insert φ Γ) (insert ψ {χ | χ ∈ l}) ↔
          R Γ {impTerm.applyBin φ (Term.disjList1 orTerm ψ l)} := by rfl

/-- Characterization of `IsSetSetImplication`. -/
@[simp, grind =]
theorem isSetSetImplication_iff (orTerm impTerm : L.Term (Fin 2)) (R : SetSetRelation L P) :
    IsSetSetImplication orTerm impTerm R ↔
      ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P) (l : List (L.Term P)),
        R (insert φ Γ) (insert ψ {χ | χ ∈ l}) ↔
          R Γ {impTerm.applyBin φ (Term.disjList1 orTerm ψ l)} := by rfl

/-- Every $\textsc{Set-Set}$ implication satisfies `(ded)` for `setSetCompanion R`. -/
theorem IsSetSetImplication.hasDedProp {orTerm impTerm : L.Term (Fin 2)} {R : SetSetRelation L P}
    (h : IsSetSetImplication orTerm impTerm R) :
    HasDedProp impTerm (setSetCompanion R) := by
  intro Γ φ ψ
  simpa only [setSetCompanion_iff, List.not_mem_nil, Set.ofPred_false, insert_empty_eq_singleton,
    Term.disjList1_nil] using h Γ φ ψ []

/-- A binary schema `impTerm` is a *classic-like implication* for `R`. -/
def IsClassicLikeImplication (impTerm : L.Term (Fin 2)) (R : SetSetRelation L P) : Prop :=
  ∀ (Γ Δ : Set (L.Term P)) (φ ψ : L.Term P),
    R (insert φ Γ) (insert ψ Δ) ↔ R Γ (insert (impTerm.applyBin φ ψ) Δ)

/-- Definitional expansion of `IsClassicLikeImplication`. -/
theorem isClassicLikeImplication_def (impTerm : L.Term (Fin 2)) (R : SetSetRelation L P) :
    IsClassicLikeImplication impTerm R =
      ∀ (Γ Δ : Set (L.Term P)) (φ ψ : L.Term P),
        R (insert φ Γ) (insert ψ Δ) ↔ R Γ (insert (impTerm.applyBin φ ψ) Δ) := by rfl

/-- Characterization of `IsClassicLikeImplication`. -/
@[simp, grind =]
theorem isClassicLikeImplication_iff (impTerm : L.Term (Fin 2)) (R : SetSetRelation L P) :
    IsClassicLikeImplication impTerm R ↔
      ∀ (Γ Δ : Set (L.Term P)) (φ ψ : L.Term P),
        R (insert φ Γ) (insert ψ Δ) ↔ R Γ (insert (impTerm.applyBin φ ψ) Δ) := by rfl

/-- Every classic-like implication satisfies `(ded)` for `setSetCompanion R`. -/
theorem IsClassicLikeImplication.hasDedProp {impTerm : L.Term (Fin 2)} {R : SetSetRelation L P}
    (h : IsClassicLikeImplication impTerm R) :
    HasDedProp impTerm (setSetCompanion R) := by
  intro Γ φ ψ
  simpa only [setSetCompanion_iff, insert_empty_eq_singleton] using h Γ ∅ φ ψ

/-- Every classic-like implication `impTerm` in a $\textsc{Set-Set}$ logic `R` equipped with a
disjunction schema `orTerm` satisfying introduction and elimination is a $\textsc{Set-Set}$
implication relative to `orTerm`. -/
theorem IsClassicLikeImplication.isSetSetImplication_of_disj
    {orTerm impTerm : L.Term (Fin 2)} {R : SetSetRelation L P} [IsSetSetLogic R]
    (himp : IsClassicLikeImplication impTerm R)
    (horL : ∀ φ ψ : L.Term P, R {φ} {orTerm.applyBin φ ψ})
    (horR : ∀ φ ψ : L.Term P, R {ψ} {orTerm.applyBin φ ψ})
    (horE : ∀ φ ψ : L.Term P, R {orTerm.applyBin φ ψ} {φ, ψ}) :
    IsSetSetImplication orTerm impTerm R := by
  have hpair : ∀ (Γ Δ : Set (L.Term P)) (ψ₁ ψ₂ : L.Term P),
      R Γ (insert ψ₁ (insert ψ₂ Δ)) ↔ R Γ (insert (orTerm.applyBin ψ₁ ψ₂) Δ) := by
    intro Γ Δ ψ₁ ψ₂
    let D := orTerm.applyBin ψ₁ ψ₂
    constructor
    · intro h
      have h1 : R Γ (insert ψ₂ (insert D Δ)) := by
        refine IsSetSetLogic.cut_singleton (χ := ψ₁) ?_ ?_
        · exact IsSetSetLogic.dilution (horL ψ₁ ψ₂)
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
            (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · refine IsSetSetLogic.dilution h Set.Subset.rfl ?_
          intro x hx
          simp only [Set.mem_insert_iff] at hx ⊢
          rcases hx with rfl | rfl | hxΔ
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hxΔ))
      refine IsSetSetLogic.cut_singleton (χ := ψ₂) ?_ h1
      exact IsSetSetLogic.dilution (horR ψ₁ ψ₂)
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    · intro h
      refine IsSetSetLogic.cut_singleton (χ := D) ?_ ?_
      · refine IsSetSetLogic.dilution (horE ψ₁ ψ₂)
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · refine IsSetSetLogic.dilution h Set.Subset.rfl ?_
        intro x hx
        simp only [Set.mem_insert_iff] at hx ⊢
        rcases hx with rfl | hxΔ
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hxΔ))
  have hlist : ∀ (Γ : Set (L.Term P)) (l : List (L.Term P)) (ψ : L.Term P),
      R Γ (insert ψ {χ | χ ∈ l}) ↔ R Γ {Term.disjList1 orTerm ψ l} := by
    intro Γ l
    induction l with
    | nil =>
      intro ψ
      simp only [List.not_mem_nil, Set.ofPred_false, insert_empty_eq_singleton, Term.disjList1_nil]
    | cons b tl ih =>
      intro ψ
      have hset : insert ψ {χ | χ ∈ b :: tl} = insert ψ (insert b {χ | χ ∈ tl}) := by
        ext χ; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      rw [hset, Term.disjList1_cons, hpair, ih]
  intro Γ φ ψ l
  rw [hlist (insert φ Γ) l ψ]
  simpa only [insert_empty_eq_singleton] using himp Γ ∅ φ (Term.disjList1 orTerm ψ l)

private theorem applyBin_func_var_pair (impSym : L.Functions 2) (φ ψ : L.Term P) :
    (Term.func impSym ![Term.var (0 : Fin 2), Term.var 1]).applyBin φ ψ =
      Term.func impSym ![φ, ψ] := by
  rw [Term.applyBin_func]
  refine congrArg (Term.func impSym) (funext fun i ↦ ?_)
  fin_cases i
  · exact Term.applyBin_var_zero φ ψ
  · exact Term.applyBin_var_one φ ψ

variable {A : Type w} [MultiStructure L A] [Nonempty A]

/-- Weak classic-like implication condition `(A1)` on `impSym` in `M`. -/
def PNMatrix.SatisfiesWeakClassicImpCond (M : PNMatrix L A) (impSym : L.Functions 2) : Prop :=
  ∀ a b : A, MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designated ↔
    a ∉ M.designated ∨ b ∈ M.designated

/-- Definitional expansion of `PNMatrix.SatisfiesWeakClassicImpCond`. -/
theorem PNMatrix.satisfiesWeakClassicImpCond_def (M : PNMatrix L A) (impSym : L.Functions 2) :
    M.SatisfiesWeakClassicImpCond impSym =
      ∀ a b : A, MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designated ↔
        a ∉ M.designated ∨ b ∈ M.designated := by rfl

/-- Characterization of `PNMatrix.SatisfiesWeakClassicImpCond`. -/
@[simp, grind =]
theorem PNMatrix.satisfiesWeakClassicImpCond_iff (M : PNMatrix L A) (impSym : L.Functions 2) :
    M.SatisfiesWeakClassicImpCond impSym ↔
      ∀ a b : A, MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designated ↔
        a ∉ M.designated ∨ b ∈ M.designated := by rfl

/-- Sharp classic-like implication condition `(A1)*` on `impSym` in `M`. -/
def PNMatrix.SatisfiesClassicImpCond (M : PNMatrix L A) (impSym : L.Functions 2) : Prop :=
  ∀ a b : A,
    (a ∉ M.designated ∨ b ∈ M.designated →
      MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designated) ∧
    (a ∈ M.designated ∧ b ∉ M.designated →
      MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designatedᶜ)

/-- Definitional expansion of `PNMatrix.SatisfiesClassicImpCond`. -/
theorem PNMatrix.satisfiesClassicImpCond_def (M : PNMatrix L A) (impSym : L.Functions 2) :
    M.SatisfiesClassicImpCond impSym =
      ∀ a b : A,
        (a ∉ M.designated ∨ b ∈ M.designated →
          MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designated) ∧
        (a ∈ M.designated ∧ b ∉ M.designated →
          MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designatedᶜ) := by rfl

/-- Characterization of `PNMatrix.SatisfiesClassicImpCond`. -/
@[simp, grind =]
theorem PNMatrix.satisfiesClassicImpCond_iff (M : PNMatrix L A) (impSym : L.Functions 2) :
    M.SatisfiesClassicImpCond impSym ↔
      ∀ a b : A,
        (a ∉ M.designated ∨ b ∈ M.designated →
          MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designated) ∧
        (a ∈ M.designated ∧ b ∉ M.designated →
          MultiStructure.multiFunMap impSym ![a, b] ⊆ M.designatedᶜ) := by rfl

/-- Over a total multialgebra, `SatisfiesClassicImpCond` implies `SatisfiesWeakClassicImpCond`. -/
theorem PNMatrix.SatisfiesClassicImpCond.satisfiesWeakClassicImpCond_of_isTotal
    {M : PNMatrix L A} {impSym : L.Functions 2}
    (htot : MultiStructure.IsTotal L A) (h : M.SatisfiesClassicImpCond impSym) :
    M.SatisfiesWeakClassicImpCond impSym := by
  intro a b
  refine ⟨fun hsub ↦ ?_, (h a b).1⟩
  by_contra hnot; push Not at hnot
  obtain ⟨c, hc⟩ := (MultiStructure.isTotal_iff L A).mp htot impSym ![a, b]
  exact (h a b).2 hnot hc (hsub hc)

/-- Sufficiency of `(A1)*`: without requiring totality or nontriviality of `P`,
`SatisfiesClassicImpCond` implies classic-like implication for `M.setSetRel P`. -/
theorem PNMatrix.isClassicLikeImplication_of_satisfiesClassicImpCond
    (M : PNMatrix L A) {impSym : L.Functions 2} (h : M.SatisfiesClassicImpCond impSym) :
    IsClassicLikeImplication (Term.func impSym ![Term.var 0, Term.var 1]) (M.setSetRel P) := by
  intro Γ Δ φ ψ
  rw [applyBin_func_var_pair, PNMatrix.setSetRel_iff, PNMatrix.setSetRel_iff]
  have hval : ∀ v : L.Term P → A, MultiStructure.IsValuation v →
      (v (Term.func impSym ![φ, ψ]) ∈ M.designated ↔
        (v φ ∈ M.designated → v ψ ∈ M.designated)) := by
    intro v hv
    have hmem : v (Term.func impSym ![φ, ψ]) ∈
        MultiStructure.multiFunMap impSym ![v φ, v ψ] := by
      have hargs : (fun i : Fin 2 ↦ v (![φ, ψ] i)) = ![v φ, v ψ] := by
        funext i; fin_cases i <;> rfl
      simpa only [hargs] using (MultiStructure.isValuation_iff v).mp hv impSym ![φ, ψ]
    refine ⟨fun himp hφ ↦ ?_, fun himp ↦ ?_⟩
    · by_contra hψ; exact (h (v φ) (v ψ)).2 ⟨hφ, hψ⟩ hmem himp
    · by_cases hφ : v φ ∈ M.designated
      · exact (h (v φ) (v ψ)).1 (Or.inr (himp hφ)) hmem
      · exact (h (v φ) (v ψ)).1 (Or.inl hφ) hmem
  constructor
  · intro hL v hv hΓ
    by_cases hφ : v φ ∈ M.designated
    · obtain ⟨δ, hδ, hδD⟩ := hL v hv fun γ hγ ↦ hγ.elim (fun heq ↦ heq ▸ hφ) (hΓ γ)
      rcases hδ with hδψ | hδΔ
      · exact ⟨Term.func impSym ![φ, ψ], Set.mem_insert _ _,
          (hval v hv).mpr fun _ ↦ hδψ ▸ hδD⟩
      · exact ⟨δ, Set.mem_insert_of_mem _ hδΔ, hδD⟩
    · exact ⟨Term.func impSym ![φ, ψ], Set.mem_insert _ _,
        (hval v hv).mpr fun hcontr ↦ False.elim (hφ hcontr)⟩
  · intro hR v hv hΓ
    have hφ : v φ ∈ M.designated := hΓ φ (Set.mem_insert _ _)
    obtain ⟨δ, hδ, hδD⟩ := hR v hv fun γ hγ ↦ hΓ γ (Set.mem_insert_of_mem _ hγ)
    rcases hδ with rfl | hδΔ
    · exact ⟨ψ, Set.mem_insert _ _, (hval v hv).mp hδD hφ⟩
    · exact ⟨δ, Set.mem_insert_of_mem _ hδΔ, hδD⟩

/-- Sharp semantic characterization of classic-like implication on total PNmatrices: for any total
PNmatrix `M`, nontrivial variable set `P`, and binary connective `impSym`, `impSym` is a
classic-like implication for `M.setSetRel P` iff `M.SatisfiesClassicImpCond impSym`. -/
theorem PNMatrix.isClassicLikeImplication_iff_satisfiesClassicImpCond [Nontrivial P]
    (M : PNMatrix L A) (htot : MultiStructure.IsTotal L A) (impSym : L.Functions 2) :
    IsClassicLikeImplication (Term.func impSym ![Term.var 0, Term.var 1]) (M.setSetRel P) ↔
      M.SatisfiesClassicImpCond impSym := by
  refine ⟨fun himp a b ↦ ?_, M.isClassicLikeImplication_of_satisfiesClassicImpCond⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let vp : L.Term P := Term.var p
  let vq : L.Term P := Term.var q
  let impPQ : L.Term P := Term.func impSym ![vp, vq]
  have happ : (Term.func impSym ![Term.var (0 : Fin 2), Term.var 1]).applyBin vp vq = impPQ :=
    applyBin_func_var_pair impSym vp vq
  constructor
  · intro hab c hc
    obtain ⟨v, hv, hvp, hvq, hvimp⟩ :=
      MultiStructure.exists_isValuation_extending_bin htot impSym hpq hc
    rcases hab with ha | hb
    · have h1 : M.setSetRel P ∅ (insert impPQ {vp}) := by
        rw [← happ, ← himp ∅ {vp} vp vq]
        exact M.setSetRel_overlap ⟨vp, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
      obtain ⟨δ, hδ, hδD⟩ := (PNMatrix.setSetRel_iff M).mp h1 v hv fun _ h ↦ False.elim h
      rcases hδ with rfl | hδp
      · exact hvimp ▸ hδD
      · rw [Set.mem_singleton_iff] at hδp; subst hδp; exact False.elim (ha (hvp ▸ hδD))
    · have h2 : M.setSetRel P {vq} {impPQ} := by
        have hstep := (himp {vq} ∅ vp vq).mp
          (M.setSetRel_overlap ⟨vq, Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩)
        simpa only [happ, insert_empty_eq_singleton] using hstep
      obtain ⟨δ, hδ, hδD⟩ := (PNMatrix.setSetRel_iff M).mp h2 v hv fun γ hγ ↦ by
        rw [Set.mem_singleton_iff] at hγ; subst hγ; exact hvq.symm ▸ hb
      rw [Set.mem_singleton_iff] at hδ; subst hδ; exact hvimp ▸ hδD
  · rintro ⟨ha, hb⟩ c hc hcD
    obtain ⟨v, hv, hvp, hvq, hvimp⟩ :=
      MultiStructure.exists_isValuation_extending_bin htot impSym hpq hc
    have hmp : M.setSetRel P (insert vp {impPQ}) {vq} := by
      have hstep := (himp {impPQ} ∅ vp vq).mpr (by
        rw [happ]; exact M.setSetRel_overlap ⟨impPQ, rfl, Set.mem_insert _ _⟩)
      simpa only [insert_empty_eq_singleton] using hstep
    obtain ⟨δ, hδ, hδD⟩ := (PNMatrix.setSetRel_iff M).mp hmp v hv fun γ hγ ↦ by
      rcases hγ with rfl | hγi
      · exact hvp.symm ▸ ha
      · rw [Set.mem_singleton_iff] at hγi; subst hγi; exact hvimp.symm ▸ hcD
    rw [Set.mem_singleton_iff] at hδ; subst hδ; exact hb (hvq ▸ hδD)

/-! #### Sharpness Counterexamples on `Bool` -/

/-- Single binary implication connective symbol for sharpness counterexamples. -/
inductive ImpOnlyOp : Type
  | imp : ImpOnlyOp
deriving DecidableEq

/-- Algebraic signature consisting of a single binary implication connective symbol. -/
@[expose]
def impOnlyLang : Language.{0, 0} where
  Functions
    | 2 => ImpOnlyOp
    | _ => PEmpty
  Relations _ := PEmpty

/-- Definitional expansion of `impOnlyLang`. -/
theorem impOnlyLang_def :
    impOnlyLang = ⟨fun | 2 => ImpOnlyOp | _ => PEmpty, fun _ ↦ PEmpty⟩ := by rfl

/-- The unique binary implication symbol in `impOnlyLang`. -/
def impOnlySym : impOnlyLang.Functions 2 := ImpOnlyOp.imp

/-- Definitional expansion of `impOnlySym`. -/
theorem impOnlySym_def : impOnlySym = (ImpOnlyOp.imp : impOnlyLang.Functions 2) := by rfl

/-- The binary implication formula schema `impOnlySym (var 0) (var 1)` in `impOnlyLang`. -/
def impOnlyTerm : impOnlyLang.Term (Fin 2) :=
  Term.func impOnlySym ![Term.var 0, Term.var 1]

/-- Definitional expansion of `impOnlyTerm`. -/
theorem impOnlyTerm_def : impOnlyTerm = Term.func impOnlySym ![Term.var 0, Term.var 1] := by rfl

/-- Instantiation of `impOnlyTerm` at two formulas `φ, ψ`. -/
@[simp, grind =]
theorem impOnlyTerm_applyBin (φ ψ : impOnlyLang.Term P) :
    impOnlyTerm.applyBin φ ψ = Term.func impOnlySym ![φ, ψ] :=
  applyBin_func_var_pair impOnlySym φ ψ

/-- Sharpness counterexample 1: a total 2-element PNmatrix on `Bool`
(`true ⇒ false = {false, true}`) satisfying `SatisfiesWeakClassicImpCond` whose implication is
NOT classic-like. -/
theorem exists_total_weakClassicImpCond_not_classicLike [Nontrivial P] :
    ∃ (s : MultiStructure impOnlyLang Bool) (M : @PNMatrix impOnlyLang Bool s _),
      @MultiStructure.IsTotal impOnlyLang Bool s ∧
      M.SatisfiesWeakClassicImpCond impOnlySym ∧
      ¬ IsClassicLikeImplication impOnlyTerm (M.setSetRel P) := by
  let s : MultiStructure impOnlyLang Bool :=
    { multiFunMap := fun {n} f a ↦
        match n, f with
        | 2, ImpOnlyOp.imp => if a 0 = true ∧ a 1 = false then Set.univ else {true}
        | 0, f => PEmpty.elim f
        | 1, f => PEmpty.elim f
        | _ + 3, f => PEmpty.elim f }
  let M : @PNMatrix impOnlyLang Bool s _ := ⟨{true}⟩
  have htot : @MultiStructure.IsTotal impOnlyLang Bool s := by
    rw [@MultiStructure.isTotal_iff impOnlyLang Bool s]
    intro n f a
    match n, f with
    | 2, ImpOnlyOp.imp =>
      change (if a 0 = true ∧ a 1 = false then Set.univ else {true} : Set Bool).Nonempty
      split_ifs
      · exact ⟨true, Set.mem_univ true⟩
      · exact ⟨true, rfl⟩
    | 0, f => exact PEmpty.elim f
    | 1, f => exact PEmpty.elim f
    | _ + 3, f => exact PEmpty.elim f
  have hweak : M.SatisfiesWeakClassicImpCond impOnlySym := by
    intro a b
    change (if a = true ∧ b = false then Set.univ else {true} : Set Bool) ⊆ {true} ↔
      a ∉ ({true} : Set Bool) ∨ b ∈ ({true} : Set Bool)
    cases a <;> cases b <;> simp [Set.subset_def]
  have hnotsharp : ¬ M.SatisfiesClassicImpCond impOnlySym := by
    intro hsharp
    have htf := (hsharp true false).2 ⟨rfl, by simp [M]⟩
    have hmem : true ∈
        @MultiStructure.multiFunMap impOnlyLang Bool s 2 impOnlySym ![true, false] :=
      Set.mem_univ true
    exact htf hmem rfl
  have hnotcl : ¬ IsClassicLikeImplication impOnlyTerm (M.setSetRel P) := by
    rw [impOnlyTerm_def, M.isClassicLikeImplication_iff_satisfiesClassicImpCond htot impOnlySym]
    exact hnotsharp
  exact ⟨s, M, htot, hweak, hnotcl⟩

/-- Sharpness counterexample 2: a partial 2-element PNmatrix on `Bool` admitting no valuations
(hence vacuously classic-like) yet violating both `SatisfiesWeakClassicImpCond` and
`SatisfiesClassicImpCond`. -/
theorem exists_partial_classicLike_not_classicImpCond [Nonempty P] :
    ∃ (s : MultiStructure impOnlyLang Bool) (M : @PNMatrix impOnlyLang Bool s _),
      IsClassicLikeImplication impOnlyTerm (M.setSetRel P) ∧
      ¬ M.SatisfiesWeakClassicImpCond impOnlySym ∧
      ¬ M.SatisfiesClassicImpCond impOnlySym := by
  let s : MultiStructure impOnlyLang Bool :=
    { multiFunMap := fun {n} f a ↦
        match n, f with
        | 2, ImpOnlyOp.imp => if a 0 = true ∧ a 1 = false then {true} else ∅
        | 0, f => PEmpty.elim f
        | 1, f => PEmpty.elim f
        | _ + 3, f => PEmpty.elim f }
  let M : @PNMatrix impOnlyLang Bool s _ := ⟨{true}⟩
  have hnoval : ∀ v : impOnlyLang.Term P → Bool,
      ¬ @MultiStructure.IsValuation impOnlyLang Bool P s v := by
    intro v hv
    obtain ⟨p⟩ := ‹Nonempty P›
    have hmem := (@MultiStructure.isValuation_iff impOnlyLang Bool P s v).mp hv
      impOnlySym ![Term.var p, Term.var p]
    change v (Term.func impOnlySym ![Term.var p, Term.var p]) ∈
      (if v (Term.var p) = true ∧ v (Term.var p) = false then {true} else ∅ : Set Bool) at hmem
    cases hvp : v (Term.var p) <;> simp [hvp] at hmem
  have hcl : IsClassicLikeImplication impOnlyTerm (M.setSetRel P) := by
    intro Γ Δ φ ψ
    rw [PNMatrix.setSetRel_iff, PNMatrix.setSetRel_iff]
    constructor <;> intro _ v hv _ <;> exact False.elim (hnoval v hv)
  have hnotweak : ¬ M.SatisfiesWeakClassicImpCond impOnlySym := by
    intro hweak
    have htf := (hweak true false).mp (by
      change (if true = true ∧ false = false then {true} else ∅ : Set Bool) ⊆ {true}; simp)
    simp [M] at htf
  have hnotsharp : ¬ M.SatisfiesClassicImpCond impOnlySym := by
    intro hsharp
    have htf := (hsharp true false).2 ⟨rfl, by simp [M]⟩
    have hmem : true ∈
        @MultiStructure.multiFunMap impOnlyLang Bool s 2 impOnlySym ![true, false] := by
      change true ∈ (if true = true ∧ false = false then {true} else ∅ : Set Bool); simp
    exact htf hmem rfl
  exact ⟨s, M, hcl, hnotweak, hnotsharp⟩

end ClassicLikeImplication

end MatrixLogic
