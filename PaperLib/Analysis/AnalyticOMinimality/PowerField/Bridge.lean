/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.ModelTheory.Algebra.ModelCompleteness
public import Mathlib.Algebra.Field.Subfield.Basic

import PaperLib.ModelTheory.OMinimality.RealClosedField

/-!
# First-Order Bridges, Restricted Power Families, and Finite-Support Reductions

Establishes the first-order model-theoretic bridge between existential definable-set elimination
and model completeness for `FirstOrder.Language.realExpansion F`, defines the compactly restricted
power families on `[1/2, 2]`, and proves finite-support reductions from arbitrary subfields
`K : Subfield ℝ` to countable subfields and finite exponent sets.

## Main declarations

* `FirstOrder.Language.hasExistentialDefinableElimination_iff_isModelComplete`: equivalence between
  `HasExistentialDefinableElimination F` and `(realExpansionTheory F).IsModelComplete`.
* `Real.isOMinimal_of_hasExistentialDefinableElimination_of_finiteUnions`: first-order o-minimality
  from existential elimination and 1D existential tameness.
* `Real.restrictedPowerUnaryFun`, `Real.unaryFunctionFamily`, `Real.restrictedPowerFamily`,
  `Real.finiteRestrictedPowerFamily`: compactly restricted power functions and unary families.
* `Real.exists_finset_subset_definable_unaryFamily`,
  `Real.exists_countable_subfield_le_definable_powerFunctionFamily`,
  `Real.miller_powerField_of_countable`, `Real.compl_closed_restrictedPowerFamily_of_finite`:
  finite-support reductions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

namespace FirstOrder.Language

private lemma isTermFun_of_term_finSum {F : Real.FunctionFamily} {k m : ℕ}
    (t : (realExpansion F).Term (Fin k ⊕ Fin m)) :
    IsTermFun F (fun z : Fin (k + m) → ℝ ↦
      t.realize (Sum.elim (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd k))) := by
  refine isTermFun_iff_exists_term.mpr
    ⟨t.relabel (Sum.elim (Fin.castAdd m) (Fin.natAdd k)), fun z ↦ ?_⟩
  rw [Term.realize_relabel]
  congr 1
  ext (i | j) <;> rfl

private lemma isQFDefinableIn_of_isQF_bd {F : Real.FunctionFamily} {k m : ℕ}
    {φ : (realExpansion F).BoundedFormula (Fin k) m} (hφ : φ.IsQF) :
    IsQFDefinableIn F
      {z : Fin (k + m) → ℝ | φ.Realize (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd k)} := by
  induction hφ with
  | falsum =>
    exact IsQFDefinableIn.empty.of_eq (by ext z; simp [BoundedFormula.Realize])
  | of_isAtomic hat =>
    rcases hat with ⟨t₁, t₂⟩ | ⟨R, ts⟩
    · exact (IsQFDefinableIn.eqLocus (isTermFun_of_term_finSum t₁)
        (isTermFun_of_term_finSum t₂)).of_eq (by ext z; simp [BoundedFormula.realize_bdEqual])
    · cases R
      exact (IsQFDefinableIn.sublevel (isTermFun_of_term_finSum (ts 0))
        (isTermFun_of_term_finSum (ts 1))).of_eq
        (by ext z; simp only [mem_basicSublevelSet_iff, Set.mem_ofPred_eq]; rfl)
  | imp _ _ ih₁ ih₂ =>
    exact (ih₁.compl.union ih₂).of_eq (by ext z; simp [imp_iff_not_or])

private lemma isExistentialDefinableIn_of_isExistential_bd {F : Real.FunctionFamily} {k : ℕ}
    {n : ℕ} {ψ : (realExpansion F).BoundedFormula (Fin k) n} (hψ : ψ.IsExistential) :
    IsExistentialDefinableIn F
      {z : Fin (k + n) → ℝ | ψ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)} := by
  induction hψ with
  | of_isQF hφ =>
    exact IsExistentialDefinableIn.of_isQFDefinableIn (isQFDefinableIn_of_isQF_bd hφ)
  | @ex m φ _ ih =>
    refine ih.proj_snoc.of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_ex]
    refine exists_congr fun a ↦ ?_
    have h1 : Fin.snoc z a ∘ Fin.castAdd (m + 1) = z ∘ Fin.castAdd m := by
      ext i
      simp only [Function.comp_apply]
      rw [show Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc by ext; rfl, Fin.snoc_castSucc]
    have h2 : Fin.snoc z a ∘ Fin.natAdd k = Fin.snoc (z ∘ Fin.natAdd k) a := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Function.comp_apply, Fin.snoc_last]
        have hlast : Fin.natAdd k (Fin.last m) = Fin.last (k + m) := by ext; simp
        rw [hlast]
        exact Fin.snoc_last (α := fun _ ↦ ℝ) a z
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        have hcs : Fin.natAdd k i.castSucc = (Fin.natAdd k i).castSucc := by ext; simp
        rw [hcs]
        exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) a z (Fin.natAdd k i)
    change φ.Realize (Fin.snoc z a ∘ Fin.castAdd (m + 1)) (Fin.snoc z a ∘ Fin.natAdd k) ↔ _
    rw [h1, h2]

private lemma exists_exs_isQF_of_isExistentialDefinableIn {F : Real.FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsExistentialDefinableIn F S) :
    ∃ (m : ℕ) (θ : (realExpansion F).BoundedFormula (Fin n) m),
      θ.IsQF ∧ ∀ x : Fin n → ℝ, x ∈ S ↔ θ.exs.Realize x := by
  rcases hS with ⟨m, A, hA, rfl⟩
  obtain ⟨φ, hφ_qf, hφ_eq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hA)
  let g : Fin (n + m) → Fin n ⊕ Fin m := Fin.addCases Sum.inl Sum.inr
  let θ : (realExpansion F).BoundedFormula (Fin n) m :=
    (BoundedFormula.relabel g φ).castLE (Nat.add_zero m).le
  refine ⟨m, θ, (BoundedFormula.IsQF.relabel hφ_qf g).castLE, fun x ↦ ?_⟩
  rw [BoundedFormula.realize_exs]
  refine exists_congr fun y ↦ ?_
  have hmem : Fin.append x y ∈ A ↔ Formula.Realize φ (Fin.append x y) := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hφ_eq (Fin.append x y)
  have hrel : θ.Realize x y ↔ Formula.Realize φ (Fin.append x y) := by
    dsimp only [θ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero m), BoundedFormula.realize_relabel,
      Formula.Realize]
    have hcomp :
        Sum.elim x ((y ∘ Fin.cast (Nat.add_zero m)) ∘ Fin.castAdd 0) ∘ g = Fin.append x y := by
      ext u
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [g]
    rw [hcomp]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  exact hmem.trans hrel.symm

private lemma realize_relabel_inr_alls {L : Language} {k : ℕ} (φ : L.Formula (Fin k))
    {M : Type*} [L.Structure M] :
    M ⊨ ((BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) φ).alls : L.Sentence) ↔
      ∀ x : Fin k → M, φ.Realize x := by
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_relabel, Formula.Realize]
  constructor
  · intro h x
    have hx := h (x ∘ Fin.cast (Nat.add_zero k))
    have hcomp :
        Sum.elim (default : Empty → M)
          ((x ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.castAdd 0) ∘ Sum.inr = x := by
      ext i; rfl
    rw [hcomp] at hx
    exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).mp hx
  · intro h xs
    have hcomp :
        Sum.elim (default : Empty → M) (xs ∘ Fin.castAdd 0) ∘ Sum.inr = xs ∘ Fin.castAdd 0 := by
      ext i; rfl
    rw [hcomp]
    exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).mpr (h (xs ∘ Fin.castAdd 0))

/-- For every real function family `F`, existential definable-set elimination on `ℝ` is equivalent
to model completeness of the complete theory `realExpansionTheory F`. -/
theorem hasExistentialDefinableElimination_iff_isModelComplete (F : Real.FunctionFamily) :
    HasExistentialDefinableElimination F ↔ (realExpansionTheory F).IsModelComplete := by
  constructor
  · intro hElim
    rw [Theory.isModelComplete_iff_reflect_exs_isQF]
    intro M N f k m θ hθ a hN
    let S : Set (Fin k → ℝ) := {x : Fin k → ℝ | ¬ θ.exs.Realize x}
    have hS_def : (Set.univ : Set ℝ).Definable (realExpansion F) S :=
      (Set.empty_definable_iff.mpr ⟨∼θ.exs, by ext x; simp [S, Formula.Realize]⟩).mono
        (Set.empty_subset _)
    obtain ⟨m', η, hη_qf, hη_iff⟩ := exists_exs_isQF_of_isExistentialDefinableIn (hElim k S hS_def)
    let ψ : (realExpansion F).Formula (Fin k) := (∼θ.exs) ⇔ η.exs
    let σ : (realExpansion F).Sentence :=
      (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) ψ).alls
    have hσ_mem : σ ∈ realExpansionTheory F := by
      rw [mem_realExpansionTheory_iff, realize_relabel_inr_alls]
      intro x
      simpa [ψ, S, Formula.Realize] using hη_iff x
    have hM_iff : ¬ θ.exs.Realize a ↔ η.exs.Realize a := by
      have hM_σ : M ⊨ σ := Theory.realize_sentence_of_mem (realExpansionTheory F) hσ_mem
      simpa [ψ, Formula.Realize] using (realize_relabel_inr_alls ψ).mp hM_σ a
    have hN_iff : ¬ θ.exs.Realize (f ∘ a) ↔ η.exs.Realize (f ∘ a) := by
      have hN_σ : N ⊨ σ := Theory.realize_sentence_of_mem (realExpansionTheory F) hσ_mem
      simpa [ψ, Formula.Realize] using (realize_relabel_inr_alls ψ).mp hN_σ (f ∘ a)
    by_contra hM_not
    have hM_η : η.exs.Realize a := hM_iff.mp hM_not
    have hN_η : η.exs.Realize (f ∘ a) := by
      have h := (hη_qf.isExistential.exs).realize_embedding f hM_η
      rwa [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] at h
    exact (hN_iff.mpr hN_η) hN
  · intro hMC n S hS
    obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp
      ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hS)
    have hR : ℝ ⊨ realExpansionTheory F := by
      rw [realExpansionTheory_def]
      infer_instance
    obtain ⟨ψ, hψ_ex, hiff⟩ := hMC.exists_isExistential φ
    have hEx := isExistentialDefinableIn_of_isExistential_bd hψ_ex
    refine hEx.of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    have hreal : φ.Realize x ↔ ψ.Realize x (x ∘ Fin.natAdd n) := by
      rw [Formula.Realize]
      have h := hiff.realize_bd_iff (M := ℝ) (v := x) (xs := x ∘ Fin.natAdd n)
      exact (iff_of_eq (congrArg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _))).trans h
    have h1 : x ∘ Fin.castAdd 0 = x := funext fun _ ↦ rfl
    rw [h1]
    exact hreal.symm

end FirstOrder.Language

namespace Real

/-! ### 1. O-Minimality from Existential Elimination and 1D Tameness -/

/-- If `F` has existential definable-set elimination and every 1D existentially definable subset
of `ℝ` is a finite union of points and intervals, then `realExpansion F` is o-minimal on `ℝ`. -/
theorem isOMinimal_of_hasExistentialDefinableElimination_of_finiteUnions
    {F : Real.FunctionFamily} (hElim : HasExistentialDefinableElimination F)
    (h1D : ∀ S : Set (Fin 1 → ℝ), IsExistentialDefinableIn F S →
      {t : ℝ | ![t] ∈ S}.IsFiniteUnionOfPointsAndIntervals) :
    (realExpansion F).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  have hS : (Set.univ : Set ℝ).Definable (realExpansion F) {x : Fin 1 → ℝ | x 0 ∈ s} := by
    simpa only [Set.Definable₁] using hs
  have h := h1D _ (hElim 1 _ hS)
  simpa using h

/-! ### 2. Unary Families, Restricted Power Functions, and Finite-Support Reduction -/

/-- Unary restricted real power function equal to `x₀ ^ r` on `[1/2, 2]` and `0` outside. -/
noncomputable def restrictedPowerUnaryFun (r : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 then (x 0) ^ r else 0

lemma restrictedPowerUnaryFun_def (r : ℝ) :
    restrictedPowerUnaryFun r =
      fun x : Fin 1 → ℝ ↦ if (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 then (x 0) ^ r else 0 := rfl

@[simp, grind =] lemma restrictedPowerUnaryFun_apply (r : ℝ) (x : Fin 1 → ℝ) :
    restrictedPowerUnaryFun r x =
      if (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 then (x 0) ^ r else 0 := rfl

/-- Generic arity-1 function family generated by a parameterized family `g : ℝ → (Fin 1 → ℝ) → ℝ`
over an index set `U : Set ℝ`. -/
def unaryFunctionFamily (g : ℝ → (Fin 1 → ℝ) → ℝ) (U : Set ℝ) : Real.FunctionFamily
  | 1 => {f | ∃ r ∈ U, f = g r}
  | _ => ∅

lemma unaryFunctionFamily_def (g : ℝ → (Fin 1 → ℝ) → ℝ) (U : Set ℝ) :
    unaryFunctionFamily g U = fun | 1 => {f | ∃ r ∈ U, f = g r} | _ => ∅ := rfl

@[simp, grind =] lemma unaryFunctionFamily_zero (g : ℝ → (Fin 1 → ℝ) → ℝ) (U : Set ℝ) :
    unaryFunctionFamily g U 0 = ∅ := rfl

@[simp, grind =] lemma unaryFunctionFamily_add_two (g : ℝ → (Fin 1 → ℝ) → ℝ) (U : Set ℝ) (n : ℕ) :
    unaryFunctionFamily g U (n + 2) = ∅ := rfl

@[simp, grind =] lemma mem_unaryFunctionFamily_one_iff {g : ℝ → (Fin 1 → ℝ) → ℝ} {U : Set ℝ}
    {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ unaryFunctionFamily g U 1 ↔ ∃ r ∈ U, f = g r := Iff.rfl

lemma unaryFunctionFamily_mono {g : ℝ → (Fin 1 → ℝ) → ℝ} {U V : Set ℝ} (hUV : U ⊆ V) (n : ℕ) :
    unaryFunctionFamily g U n ⊆ unaryFunctionFamily g V n := by
  rcases n with _ | _ | n
  · exact Set.Subset.rfl
  · rintro f ⟨r, hr, rfl⟩; exact ⟨r, hUV hr, rfl⟩
  · exact Set.Subset.rfl

lemma powerFunctionFamily_eq_unaryFunctionFamily (K : Subfield ℝ) :
    powerFunctionFamily K = unaryFunctionFamily powerUnaryFun (K : Set ℝ) := by
  funext n; rcases n with _ | _ | n <;> rfl

/-- The compactly restricted power-function family `{x ↦ x^r |_{[1/2, 2]} : r ∈ K}`. -/
noncomputable def restrictedPowerFamily (K : Subfield ℝ) : Real.FunctionFamily :=
  unaryFunctionFamily restrictedPowerUnaryFun (K : Set ℝ)

lemma restrictedPowerFamily_def (K : Subfield ℝ) :
    restrictedPowerFamily K = unaryFunctionFamily restrictedPowerUnaryFun (K : Set ℝ) := rfl

/-- The finite compactly restricted power-function family `{x ↦ x^r |_{[1/2, 2]} : r ∈ S}`. -/
noncomputable def finiteRestrictedPowerFamily (S : Finset ℝ) : Real.FunctionFamily :=
  unaryFunctionFamily restrictedPowerUnaryFun (S : Set ℝ)

lemma finiteRestrictedPowerFamily_def (S : Finset ℝ) :
    finiteRestrictedPowerFamily S = unaryFunctionFamily restrictedPowerUnaryFun (S : Set ℝ) := rfl

lemma finiteRestrictedPowerFamily_subset_restrictedPowerFamily {S : Finset ℝ} {K : Subfield ℝ}
    (hS : (S : Set ℝ) ⊆ (K : Set ℝ)) (n : ℕ) :
    finiteRestrictedPowerFamily S n ⊆ restrictedPowerFamily K n :=
  unaryFunctionFamily_mono hS n

/-- Inclusion `LHom` between real expansions induced by arity-wise inclusion of families. -/
def realExpansionLHom {F₁ F₂ : Real.FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n) :
    realExpansion F₁ →ᴸ realExpansion F₂ where
  onFunction := fun _ s ↦ match s with
    | .constSym r => .constSym r
    | .addSym => .addSym
    | .mulSym => .mulSym
    | .familySym f hf => .familySym f (hF _ hf)
  onRelation := fun _ r ↦ r

lemma realExpansionLHom_def {F₁ F₂ : Real.FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n) :
    realExpansionLHom hF =
      { onFunction := fun _ s ↦ match s with
          | .constSym r => .constSym r
          | .addSym => .addSym
          | .mulSym => .mulSym
          | .familySym f hf => .familySym f (hF _ hf)
        onRelation := fun _ r ↦ r } := rfl

instance instIsExpansionOnRealExpansionLHom {F₁ F₂ : Real.FunctionFamily}
    (hF : ∀ n, F₁ n ⊆ F₂ n) : (realExpansionLHom hF).IsExpansionOn ℝ where
  map_onFunction f _ := by cases f <;> rfl
  map_onRelation r _ := by cases r; rfl

lemma isTermFun_mono {F₁ F₂ : Real.FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n) {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F₁ f) : IsTermFun F₂ f := by
  induction hf with
  | proj i => exact IsTermFun.proj i
  | const r => exact IsTermFun.const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply g hg _ _ ih => exact IsTermFun.apply g (hF _ hg) _ ih

lemma isQFDefinableIn_mono {F₁ F₂ : Real.FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n) {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F₁ S) : IsQFDefinableIn F₂ S := by
  induction hS with
  | sublevel hf hg => exact IsQFDefinableIn.sublevel (isTermFun_mono hF hf) (isTermFun_mono hF hg)
  | empty => exact IsQFDefinableIn.empty
  | univ => exact IsQFDefinableIn.univ
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

lemma isExistentialDefinableIn_mono {F₁ F₂ : Real.FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n) {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsExistentialDefinableIn F₁ S) : IsExistentialDefinableIn F₂ S := by
  rcases hS with ⟨m, A, hA, rfl⟩
  exact ⟨m, A, isQFDefinableIn_mono hF hA, rfl⟩

/-- Every term function in a unary family uses only finitely many parameter indices. -/
theorem exists_finset_subset_isTermFun_unaryFamily {g : ℝ → (Fin 1 → ℝ) → ℝ} {U : Set ℝ} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun (unaryFunctionFamily g U) f) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ U ∧ IsTermFun (unaryFunctionFamily g (S : Set ℝ)) f := by
  classical
  induction hf with
  | proj i => exact ⟨∅, by simp, IsTermFun.proj i⟩
  | const r => exact ⟨∅, by simp, IsTermFun.const r⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁, hf₁⟩; rcases ih₂ with ⟨S₂, hS₂, hf₂⟩
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂, ?_⟩
    exact (isTermFun_mono (unaryFunctionFamily_mono (by simp)) hf₁).add
      (isTermFun_mono (unaryFunctionFamily_mono (by simp)) hf₂)
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁, hf₁⟩; rcases ih₂ with ⟨S₂, hS₂, hf₂⟩
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂, ?_⟩
    exact (isTermFun_mono (unaryFunctionFamily_mono (by simp)) hf₁).mul
      (isTermFun_mono (unaryFunctionFamily_mono (by simp)) hf₂)
  | @apply k h hh args _ ih =>
    rcases k with _ | _ | k
    · exact hh.elim
    · rcases hh with ⟨r, hr, rfl⟩
      rcases ih 0 with ⟨S₀, hS₀, harg0⟩
      refine ⟨insert r S₀, ?_, ?_⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hr hS₀
      · refine IsTermFun.apply (g r)
          (mem_unaryFunctionFamily_one_iff.mpr
            ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self r S₀), rfl⟩)
          args fun j ↦ ?_
        fin_cases j
        exact isTermFun_mono (unaryFunctionFamily_mono (by simp)) harg0
    · exact hh.elim

/-- Every QF-definable set in a unary family uses only finitely many parameter indices. -/
theorem exists_finset_subset_isQFDefinableIn_unaryFamily {g : ℝ → (Fin 1 → ℝ) → ℝ} {U : Set ℝ}
    {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsQFDefinableIn (unaryFunctionFamily g U) A) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ U ∧ IsQFDefinableIn (unaryFunctionFamily g (S : Set ℝ)) A := by
  classical
  induction hA with
  | sublevel hf hg =>
    obtain ⟨S₁, hS₁, hf₁⟩ := exists_finset_subset_isTermFun_unaryFamily hf
    obtain ⟨S₂, hS₂, hg₂⟩ := exists_finset_subset_isTermFun_unaryFamily hg
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂, ?_⟩
    exact IsQFDefinableIn.sublevel
      (isTermFun_mono (unaryFunctionFamily_mono (by simp)) hf₁)
      (isTermFun_mono (unaryFunctionFamily_mono (by simp)) hg₂)
  | empty => exact ⟨∅, by simp, IsQFDefinableIn.empty⟩
  | univ => exact ⟨∅, by simp, IsQFDefinableIn.univ⟩
  | compl _ ih =>
    rcases ih with ⟨S, hS, hA'⟩
    exact ⟨S, hS, hA'.compl⟩
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁, hA₁⟩; rcases ih₂ with ⟨S₂, hS₂, hA₂⟩
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂, ?_⟩
    exact (isQFDefinableIn_mono (unaryFunctionFamily_mono (by simp)) hA₁).union
      (isQFDefinableIn_mono (unaryFunctionFamily_mono (by simp)) hA₂)
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁, hA₁⟩; rcases ih₂ with ⟨S₂, hS₂, hA₂⟩
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂, ?_⟩
    exact (isQFDefinableIn_mono (unaryFunctionFamily_mono (by simp)) hA₁).inter
      (isQFDefinableIn_mono (unaryFunctionFamily_mono (by simp)) hA₂)

/-- Every existentially definable set in a unary family uses only finitely many parameter
indices. -/
theorem exists_finset_subset_isExistentialDefinableIn_unaryFamily {g : ℝ → (Fin 1 → ℝ) → ℝ}
    {U : Set ℝ} {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : IsExistentialDefinableIn (unaryFunctionFamily g U) E) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ U ∧
      IsExistentialDefinableIn (unaryFunctionFamily g (S : Set ℝ)) E := by
  rcases hE with ⟨m, A, hA, rfl⟩
  obtain ⟨S, hS, hA'⟩ := exists_finset_subset_isQFDefinableIn_unaryFamily hA
  exact ⟨S, hS, m, A, hA', rfl⟩

/-- Every definable set in a unary family uses only finitely many parameter indices. -/
theorem exists_finset_subset_definable_unaryFamily {g : ℝ → (Fin 1 → ℝ) → ℝ} {U : Set ℝ} {A : Set ℝ}
    {n : ℕ} {E : Set (Fin n → ℝ)} (hE : A.Definable (realExpansion (unaryFunctionFamily g U)) E) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ U ∧
      (Set.univ : Set ℝ).Definable (realExpansion (unaryFunctionFamily g (S : Set ℝ))) E := by
  classical
  refine of_definable_realExpansion
    (P := fun {k} (X : Set (Fin k → ℝ)) ↦ ∃ S : Finset ℝ, (S : Set ℝ) ⊆ U ∧
      (Set.univ : Set ℝ).Definable (realExpansion (unaryFunctionFamily g (S : Set ℝ))) X)
    (fun hQF ↦ ?_) (fun hX ↦ ?_) (fun hX hY ↦ ?_) (fun {k} {X} hX ↦ ?_) hE
  · obtain ⟨S, hS, hQF'⟩ := exists_finset_subset_isQFDefinableIn_unaryFamily hQF
    exact ⟨S, hS, ((realExpansion_isQFDefinable_iff_isQFDefinableIn _).mpr hQF').definable⟩
  · rcases hX with ⟨S, hS, hX'⟩
    exact ⟨S, hS, hX'.compl⟩
  · rcases hX with ⟨S₁, hS₁, hX'⟩; rcases hY with ⟨S₂, hS₂, hY'⟩
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂, ?_⟩
    exact (realExpansion_definable_mono (unaryFunctionFamily_mono (by simp)) hX').union
      (realExpansion_definable_mono (unaryFunctionFamily_mono (by simp)) hY')
  · rcases hX with ⟨S, hS, hX'⟩
    refine ⟨S, hS, ?_⟩
    have hproj : (Set.univ : Set ℝ).Definable (realExpansion (unaryFunctionFamily g (S : Set ℝ)))
        {x : Fin k → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ Xᶜ} := by
      have himg := hX'.compl.image_comp Fin.castSucc
      convert himg using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_compl_iff]
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨Fin.snoc x t, ht, funext fun i ↦ by simp [Fin.snoc_castSucc]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z (Fin.last k), by
          have hs : Fin.snoc (z ∘ Fin.castSucc) (z (Fin.last k)) = z := Fin.snoc_init_self z
          rwa [hs]⟩
    convert hproj.compl using 1
    ext x; simp

/-- The subfield generated by a finite set of real numbers is countable. -/
theorem countable_subfield_closure_finset (S : Finset ℝ) :
    Countable (Subfield.closure (S : Set ℝ)) := by
  classical
  let step : ℕ → Set ℝ := Nat.rec ((S : Set ℝ) ∪ {0, 1}) fun _ T ↦
    T ∪ (Set.image2 (· + ·) T T) ∪ (Set.image2 (· * ·) T T) ∪ (Neg.neg '' T) ∪ (Inv.inv '' T)
  have hcount : ∀ n, (step n).Countable := by
    intro n
    induction n with
    | zero =>
      exact S.countable_toSet.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih =>
      exact ((((ih.union (ih.image2 ih _)).union (ih.image2 ih _)).union (ih.image _)).union
        (ih.image _))
  have hmono : ∀ n, step n ⊆ step (n + 1) := fun n x hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hmono_le : ∀ {m n}, m ≤ n → step m ⊆ step n := fun h ↦ by
    induction h with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let U : Set ℝ := ⋃ n, step n
  have hU_count : U.Countable := Set.countable_iUnion hcount
  let K₀ : Subfield ℝ :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inl (Or.inl (Or.inr
          ⟨a, hmono_le (le_max_left n m) hn, b, hmono_le (le_max_right n m) hm, rfl⟩)))⟩
      neg_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨a, hn, rfl⟩)⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inl (Or.inr
          ⟨a, hmono_le (le_max_left n m) hn, b, hmono_le (le_max_right n m) hm, rfl⟩))⟩
      inv_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩ }
  have hle : Subfield.closure (S : Set ℝ) ≤ K₀ :=
    Subfield.closure_le.mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact Set.Countable.to_subtype (hU_count.mono hle)

/-- Finite-support reduction for `powerFunctionFamily K`: any definable set is definable over a
countable subfield `K₀ ≤ K`. -/
theorem exists_countable_subfield_le_definable_powerFunctionFamily {K : Subfield ℝ} {A : Set ℝ}
    {n : ℕ} {E : Set (Fin n → ℝ)} (hE : A.Definable (realExpansion (powerFunctionFamily K)) E) :
    ∃ K₀ : Subfield ℝ, K₀ ≤ K ∧ Countable K₀ ∧
      (Set.univ : Set ℝ).Definable (realExpansion (powerFunctionFamily K₀)) E := by
  rw [powerFunctionFamily_eq_unaryFunctionFamily] at hE
  obtain ⟨S, hS, hES⟩ := exists_finset_subset_definable_unaryFamily hE
  refine ⟨Subfield.closure (S : Set ℝ), Subfield.closure_le.mpr hS,
    countable_subfield_closure_finset S, ?_⟩
  rw [powerFunctionFamily_eq_unaryFunctionFamily]
  exact realExpansion_definable_mono (unaryFunctionFamily_mono Subfield.subset_closure) hES

/-- Finite-support reduction for existential definability in `powerFunctionFamily K`. -/
theorem exists_countable_subfield_le_isExistentialDefinableIn_powerFunctionFamily {K : Subfield ℝ}
    {n : ℕ} {E : Set (Fin n → ℝ)} (hE : IsExistentialDefinableIn (powerFunctionFamily K) E) :
    ∃ K₀ : Subfield ℝ, K₀ ≤ K ∧ Countable K₀ ∧
      IsExistentialDefinableIn (powerFunctionFamily K₀) E := by
  rw [powerFunctionFamily_eq_unaryFunctionFamily] at hE
  obtain ⟨S, hS, hES⟩ := exists_finset_subset_isExistentialDefinableIn_unaryFamily hE
  refine ⟨Subfield.closure (S : Set ℝ), Subfield.closure_le.mpr hS,
    countable_subfield_closure_finset S, ?_⟩
  rw [powerFunctionFamily_eq_unaryFunctionFamily]
  exact isExistentialDefinableIn_mono (unaryFunctionFamily_mono Subfield.subset_closure) hES

/-- Lifting the full Miller–Bianconi theorem from countable subfields to arbitrary subfields of
`ℝ`. -/
theorem miller_powerField_of_countable
    (hCount : ∀ K₀ : Subfield ℝ, Countable K₀ →
      (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
        IsExistentialDefinableIn (powerFunctionFamily K₀) S →
          IsExistentialDefinableIn (powerFunctionFamily K₀) Sᶜ) ∧
      (realExpansionTheory (powerFunctionFamily K₀)).IsModelComplete ∧
      ∃ hOmin : (realExpansion (powerFunctionFamily K₀)).IsOMinimal ℝ,
        (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
        (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K₀)
    (K : Subfield ℝ) :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (powerFunctionFamily K) S →
        IsExistentialDefinableIn (powerFunctionFamily K) Sᶜ) ∧
    (realExpansionTheory (powerFunctionFamily K)).IsModelComplete ∧
    ∃ hOmin : (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K := by
  have hCompl : ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (powerFunctionFamily K) S →
        IsExistentialDefinableIn (powerFunctionFamily K) Sᶜ := by
    intro n S hS
    obtain ⟨K₀, hK₀, hC, hS₀⟩ :=
      exists_countable_subfield_le_isExistentialDefinableIn_powerFunctionFamily hS
    exact isExistentialDefinableIn_mono (powerFunctionFamily_mono hK₀) ((hCount K₀ hC).1 n S hS₀)
  have hMC : (realExpansionTheory (powerFunctionFamily K)).IsModelComplete :=
    (hasExistentialDefinableElimination_iff_isModelComplete _).mp
      (hasExistentialDefinableElimination_iff_compl_closed.mpr hCompl)
  have hOmin : (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ := by
    rw [isOMinimal_iff]
    intro s hs
    have hS : (Set.univ : Set ℝ).Definable (realExpansion (powerFunctionFamily K))
        {x : Fin 1 → ℝ | x 0 ∈ s} := by simpa only [Set.Definable₁] using hs
    obtain ⟨K₀, _, hC, hS₀⟩ := exists_countable_subfield_le_definable_powerFunctionFamily hS
    obtain ⟨hOmin₀, _, _⟩ := (hCount K₀ hC).2.2
    exact hOmin₀.isFiniteUnionOfPointsAndIntervals_of_definable₁ hS₀
  have hPoly : (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded := by
    intro f ⟨a, ha⟩
    have hdef : (Set.univ : Set ℝ).Definable (realExpansion (powerFunctionFamily K))
        {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} := by
      have h := (mem_toOMinimalStructureOfRealExpansion_definableSets_iff (h := hOmin)).mp ha
      convert h using 1
      ext z; rfl
    obtain ⟨K₀, _, hC, hdef₀⟩ := exists_countable_subfield_le_definable_powerFunctionFamily hdef
    obtain ⟨hOmin₀, hPoly₀, _⟩ := (hCount K₀ hC).2.2
    refine hPoly₀ f ⟨a, ?_⟩
    exact (mem_toOMinimalStructureOfRealExpansion_definableSets_iff (h := hOmin₀)).mpr
      (by convert hdef₀ using 1; ext z; rfl)
  have hExp : (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K := by
    apply Set.Subset.antisymm
    · intro r ⟨a, ha⟩
      have hdef : (Set.univ : Set ℝ).Definable (realExpansion (powerFunctionFamily K))
          {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = (z 0) ^ r} := by
        have h := (mem_toOMinimalStructureOfRealExpansion_definableSets_iff (h := hOmin)).mp ha
        convert h using 1
        ext z; rfl
      obtain ⟨K₀, hK₀, hC, hdef₀⟩ := exists_countable_subfield_le_definable_powerFunctionFamily hdef
      obtain ⟨hOmin₀, _, hExp₀⟩ := (hCount K₀ hC).2.2
      have hr₀ : r ∈ (toOMinimalStructureOfRealExpansion hOmin₀).definableExponents :=
        ⟨a, (mem_toOMinimalStructureOfRealExpansion_definableSets_iff (h := hOmin₀)).mpr
          (by convert hdef₀ using 1; ext z; rfl)⟩
      rw [hExp₀] at hr₀
      exact hK₀ hr₀
    · exact (OMinimalStructure.isExpansion_powerFunctionFamily_iff_subset_definableExponents
        (D := toOMinimalStructureOfRealExpansion hOmin) K).mp
        (isExpansion_toOMinimalStructureOfRealExpansion hOmin)
  exact ⟨hCompl, hMC, hOmin, hPoly, hExp⟩

/-- Lifting existential complement closure from `finiteRestrictedPowerFamily S` to
`restrictedPowerFamily K`. -/
theorem compl_closed_restrictedPowerFamily_of_finite
    (hFin : ∀ (S : Finset ℝ) (n : ℕ) (E : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (finiteRestrictedPowerFamily S) E →
        IsExistentialDefinableIn (finiteRestrictedPowerFamily S) Eᶜ)
    (K : Subfield ℝ) (n : ℕ) (E : Set (Fin n → ℝ))
    (hE : IsExistentialDefinableIn (restrictedPowerFamily K) E) :
    IsExistentialDefinableIn (restrictedPowerFamily K) Eᶜ := by
  rw [restrictedPowerFamily_def] at hE ⊢
  obtain ⟨S, hS, hES⟩ := exists_finset_subset_isExistentialDefinableIn_unaryFamily hE
  exact isExistentialDefinableIn_mono (unaryFunctionFamily_mono hS) (hFin S n E hES)

end Real
