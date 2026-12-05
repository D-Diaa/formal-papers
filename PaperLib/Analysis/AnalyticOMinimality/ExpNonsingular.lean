/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpGlobalRank
public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion

import PaperLib.ModelTheory.Algebra.ModelCompleteness

/-!
# Wilkie Part I: Exponential Unnesting and Model-Completeness Reduction

Completes Wilkie's geometric reduction (Wilkie 1996, Section 2) for the full exponential language
`realExpansion expFunctionFamily`:

1. **First-order encoding of exponential polynomials (`Real.expPolyTerm`)**: represents every
   exponential polynomial `P : MvPolynomial (Fin N ⊕ Fin N) ℝ` as a first-order term of
   `realExpansion expFunctionFamily`, together with `Real.realize_expPolyTerm_real`.
2. **Existential unnesting (`Real.exists_expZeroBranches_of_isExistentialDefinableIn`)**: every
   existentially definable set in `ℝ_exp` is a finite union of projections of pure exponential
   zero sets `{ (x, w) | ∀ i, P_i(x, w) = 0 }`.
3. **Model-completeness reduction (`Real.isModelComplete_exp_of_nonsingular_reflection`)**:
   combines existential unnesting with `Real.exists_global_fullRank_of_rankPiece` and Robinson's
   test to reduce `(realExpansionTheory expFunctionFamily).IsModelComplete` to reflecting
   solutions of square nonsingular systems `H(f ∘ a, b) = 0, det(∂H/∂y)(f ∘ a, b) ≠ 0`.

## Main declarations

* `Real.expPolyTerm`: first-order `L_exp`-term representing an exponential polynomial `P`.
* `Real.realize_expPolyTerm_real`: on `ℝ`, `(expPolyTerm P).realize x = evalExpPoly le_rfl P x`.
* `Real.realize_expFormula_iff_of_real`: transfers any `ℝ`-valid equivalence of `L_exp`-formulas
  to every model `M ⊨ realExpansionTheory expFunctionFamily`.
* `Real.exists_expZeroBranches_of_isExistentialDefinableIn`: unnesting of existentially definable
  sets in `ℝ_exp` into finitely many projections of pure exponential-polynomial zero sets.
* `Real.isModelComplete_exp_of_nonsingular_reflection`: reduction of model completeness of
  `realExpansionTheory expFunctionFamily` to nonsingular solution reflection.
-/

open Filter Set Topology FirstOrder FirstOrder.Language
open scoped Matrix

namespace Real

private abbrev ExpPoly (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ℝ

private noncomputable abbrev Lexp := realExpansion expFunctionFamily

/-! ### Section 1: First-Order Term Encoding of Exponential Polynomials -/

private noncomputable def expConstTerm {N : ℕ} (r : ℝ) : Lexp.Term (Fin N) :=
  Term.func (RealExpansionFunc.constSym r) Fin.elim0

private noncomputable def expAddTerm {N : ℕ} (t₁ t₂ : Lexp.Term (Fin N)) :
    Lexp.Term (Fin N) :=
  Term.func RealExpansionFunc.addSym ![t₁, t₂]

private noncomputable def expMulTerm {N : ℕ} (t₁ t₂ : Lexp.Term (Fin N)) :
    Lexp.Term (Fin N) :=
  Term.func RealExpansionFunc.mulSym ![t₁, t₂]

private noncomputable def expExpTerm {N : ℕ} (t : Lexp.Term (Fin N)) : Lexp.Term (Fin N) :=
  Term.func (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily) ![t]

private noncomputable def expPowTerm {N : ℕ} (t : Lexp.Term (Fin N)) : ℕ → Lexp.Term (Fin N)
  | 0 => expConstTerm 1
  | n + 1 => expMulTerm t (expPowTerm t n)

private noncomputable def expAtomTerm {N : ℕ} : Fin N ⊕ Fin N → Lexp.Term (Fin N)
  | Sum.inl i => Term.var i
  | Sum.inr i => expExpTerm (Term.var i)

private noncomputable def expMonomialTerm {N : ℕ} (d : Fin N ⊕ Fin N →₀ ℕ) (c : ℝ) :
    Lexp.Term (Fin N) :=
  let factors : List (Lexp.Term (Fin N)) :=
    (List.finRange N).map (fun i ↦ expPowTerm (expAtomTerm (Sum.inl i)) (d (Sum.inl i))) ++
    (List.finRange N).map (fun i ↦ expPowTerm (expAtomTerm (Sum.inr i)) (d (Sum.inr i)))
  factors.foldr expMulTerm (expConstTerm c)

private lemma realize_expPowTerm_real {N : ℕ} (t : Lexp.Term (Fin N)) (n : ℕ)
    (x : Fin N → ℝ) : (expPowTerm t n).realize x = (t.realize x) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change t.realize x * (expPowTerm t n).realize x = (t.realize x) ^ (n + 1)
    rw [ih, pow_succ']

private lemma realize_foldr_expMulTerm_real {N : ℕ} (l : List (Lexp.Term (Fin N)))
    (init : Lexp.Term (Fin N)) (x : Fin N → ℝ) :
    (l.foldr expMulTerm init).realize x =
      (l.map fun t ↦ t.realize x).prod * init.realize x := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    change t.realize x * (ts.foldr expMulTerm init).realize x = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

private lemma realize_foldr_expAddTerm_real {N : ℕ} (l : List (Lexp.Term (Fin N)))
    (init : Lexp.Term (Fin N)) (x : Fin N → ℝ) :
    (l.foldr expAddTerm init).realize x =
      (l.map fun t ↦ t.realize x).sum + init.realize x := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    change t.realize x + (ts.foldr expAddTerm init).realize x = _
    rw [ih, List.map_cons, List.sum_cons, add_assoc]

private lemma realize_expMonomialTerm_real {N : ℕ} (d : Fin N ⊕ Fin N →₀ ℕ) (c : ℝ)
    (x : Fin N → ℝ) :
    (expMonomialTerm d c).realize x =
      c * ∏ s : Fin N ⊕ Fin N, Sum.elim x (fun i ↦ Real.exp (x i)) s ^ d s := by
  simp only [expMonomialTerm, realize_foldr_expMulTerm_real, List.map_append, List.prod_append,
    List.map_map, Function.comp_def, realize_expPowTerm_real]
  have h1 : (List.map (fun i : Fin N ↦ (expAtomTerm (Sum.inl i)).realize x ^ d (Sum.inl i))
      (List.finRange N)).prod = ∏ i : Fin N, x i ^ d (Sum.inl i) := by
    rw [← Fin.prod_univ_def]; rfl
  have h2 : (List.map (fun i : Fin N ↦ (expAtomTerm (Sum.inr i)).realize x ^ d (Sum.inr i))
      (List.finRange N)).prod = ∏ i : Fin N, Real.exp (x i) ^ d (Sum.inr i) := by
    rw [← Fin.prod_univ_def]; rfl
  rw [h1, h2, Fintype.prod_sum_type]
  change ((∏ i : Fin N, x i ^ d (Sum.inl i)) *
      ∏ i : Fin N, Real.exp (x i) ^ d (Sum.inr i)) * c = _
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

public section

/-- Explicit first-order term in `realExpansion expFunctionFamily` representing an exponential
polynomial `P : MvPolynomial (Fin N ⊕ Fin N) ℝ`. -/
noncomputable def expPolyTerm {N : ℕ} (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
    (realExpansion expFunctionFamily).Term (Fin N) :=
  (P.support.toList.map fun d ↦ expMonomialTerm d (P.coeff d)).foldr expAddTerm (expConstTerm 0)

/-- Realization of `Real.expPolyTerm P` on `ℝ` coincides with `Real.evalExpPoly le_rfl P`. -/
@[simp] lemma realize_expPolyTerm_real {N : ℕ} (P : MvPolynomial (Fin N ⊕ Fin N) ℝ)
    (x : Fin N → ℝ) :
    (expPolyTerm P).realize x = evalExpPoly le_rfl P x := by
  rw [expPolyTerm, realize_foldr_expAddTerm_real, List.map_map]
  change (List.map (fun d ↦ (expMonomialTerm d (P.coeff d)).realize x)
      P.support.toList).sum + 0 = _
  rw [add_zero, evalExpPoly_def, MvPolynomial.eval_eq']
  have hsum : (List.map (fun d ↦ (expMonomialTerm d (P.coeff d)).realize x)
      P.support.toList).sum =
      ∑ d ∈ P.support, (expMonomialTerm d (P.coeff d)).realize x := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [realize_expMonomialTerm_real]

end

/-! ### Section 2: Existential Unnesting of `L_exp`-Formulas into Pure Zero Systems -/

private structure ExpZeroBranch (k : ℕ) where
  n : ℕ
  p : ℕ
  P : Fin p → ExpPoly (k + n)

private def ExpZeroBranch.holds {k : ℕ} (B : ExpZeroBranch k) (x : Fin k → ℝ) : Prop :=
  ∃ w : Fin B.n → ℝ, ∀ i : Fin B.p, evalExpPoly le_rfl (B.P i) (Fin.append x w) = 0

private noncomputable def liftExpPolyLeft {N r₁ r₂ : ℕ} (P : ExpPoly (N + r₁)) :
    ExpPoly (N + (r₁ + r₂)) :=
  let e : Fin (N + r₁) → Fin (N + (r₁ + r₂)) :=
    Fin.addCases (Fin.castAdd (r₁ + r₂)) (fun j ↦ Fin.natAdd N (Fin.castAdd r₂ j))
  MvPolynomial.rename (Sum.map e e) P

private noncomputable def liftExpPolyRight {N r₁ r₂ : ℕ} (P : ExpPoly (N + r₂)) :
    ExpPoly (N + (r₁ + r₂)) :=
  let e : Fin (N + r₂) → Fin (N + (r₁ + r₂)) :=
    Fin.addCases (Fin.castAdd (r₁ + r₂)) (fun j ↦ Fin.natAdd N (Fin.natAdd r₁ j))
  MvPolynomial.rename (Sum.map e e) P

private lemma evalExpPoly_liftExpPolyLeft {N r₁ r₂ : ℕ} (P : ExpPoly (N + r₁))
    (x : Fin N → ℝ) (u₁ : Fin r₁ → ℝ) (u₂ : Fin r₂ → ℝ) :
    evalExpPoly le_rfl (liftExpPolyLeft P) (Fin.append x (Fin.append u₁ u₂)) =
      evalExpPoly le_rfl P (Fin.append x u₁) := by
  rw [evalExpPoly_def, evalExpPoly_def, liftExpPolyLeft, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  rcases s with a | a <;> refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp

private lemma evalExpPoly_liftExpPolyRight {N r₁ r₂ : ℕ} (P : ExpPoly (N + r₂))
    (x : Fin N → ℝ) (u₁ : Fin r₁ → ℝ) (u₂ : Fin r₂ → ℝ) :
    evalExpPoly le_rfl (liftExpPolyRight P) (Fin.append x (Fin.append u₁ u₂)) =
      evalExpPoly le_rfl P (Fin.append x u₂) := by
  rw [evalExpPoly_def, evalExpPoly_def, liftExpPolyRight, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  rcases s with a | a <;> refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp

private lemma fin_append_split {a b : ℕ} (w : Fin (a + b) → ℝ) :
    w = Fin.append (w ∘ Fin.castAdd b) (w ∘ Fin.natAdd a) := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

private lemma combine_unnest_pair {N r₁ r₂ : ℕ}
    {eqs₁ : Fin r₁ → ExpPoly (N + r₁)} {val₁ : ExpPoly (N + r₁)}
    {eqs₂ : Fin r₂ → ExpPoly (N + r₂)} {val₂ : ExpPoly (N + r₂)}
    {f₁ f₂ : (Fin N → ℝ) → ℝ}
    (h₁ : ∀ x : Fin N → ℝ,
      (∃ u : Fin r₁ → ℝ, ∀ i, evalExpPoly le_rfl (eqs₁ i) (Fin.append x u) = 0) ∧
      (∀ u : Fin r₁ → ℝ, (∀ i, evalExpPoly le_rfl (eqs₁ i) (Fin.append x u) = 0) →
        evalExpPoly le_rfl val₁ (Fin.append x u) = f₁ x))
    (h₂ : ∀ x : Fin N → ℝ,
      (∃ u : Fin r₂ → ℝ, ∀ j, evalExpPoly le_rfl (eqs₂ j) (Fin.append x u) = 0) ∧
      (∀ u : Fin r₂ → ℝ, (∀ j, evalExpPoly le_rfl (eqs₂ j) (Fin.append x u) = 0) →
        evalExpPoly le_rfl val₂ (Fin.append x u) = f₂ x)) :
    let eqs : Fin (r₁ + r₂) → ExpPoly (N + (r₁ + r₂)) :=
      Fin.addCases (fun i ↦ liftExpPolyLeft (eqs₁ i)) (fun j ↦ liftExpPolyRight (eqs₂ j))
    ∀ x : Fin N → ℝ,
      (∃ u : Fin (r₁ + r₂) → ℝ,
        ∀ k, evalExpPoly le_rfl (eqs k) (Fin.append x u) = 0) ∧
      (∀ u : Fin (r₁ + r₂) → ℝ,
        (∀ k, evalExpPoly le_rfl (eqs k) (Fin.append x u) = 0) →
        evalExpPoly le_rfl (liftExpPolyLeft val₁) (Fin.append x u) = f₁ x ∧
        evalExpPoly le_rfl (liftExpPolyRight val₂) (Fin.append x u) = f₂ x) := by
  intro eqs x
  constructor
  · obtain ⟨u₁, hu₁⟩ := (h₁ x).1
    obtain ⟨u₂, hu₂⟩ := (h₂ x).1
    refine ⟨Fin.append u₁ u₂, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
    · simpa only [eqs, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using hu₁ i
    · simpa only [eqs, Fin.addCases_right, evalExpPoly_liftExpPolyRight] using hu₂ j
  · intro u hu
    rw [fin_append_split u] at hu ⊢
    have hv₁ := (h₁ x).2 (u ∘ Fin.castAdd r₂) fun i ↦ by
      simpa only [eqs, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using hu (Fin.castAdd r₂ i)
    have hv₂ := (h₂ x).2 (u ∘ Fin.natAdd r₁) fun j ↦ by
      simpa only [eqs, Fin.addCases_right, evalExpPoly_liftExpPolyRight] using
        hu (Fin.natAdd r₁ j)
    rw [evalExpPoly_liftExpPolyLeft, evalExpPoly_liftExpPolyRight]
    exact ⟨hv₁, hv₂⟩

private lemma exists_unnest_termFun_exp {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : IsTermFun expFunctionFamily f) :
    ∃ (r : ℕ) (eqs : Fin r → ExpPoly (N + r)) (val : ExpPoly (N + r)),
      ∀ x : Fin N → ℝ,
        (∃ u : Fin r → ℝ, ∀ i : Fin r, evalExpPoly le_rfl (eqs i) (Fin.append x u) = 0) ∧
        (∀ u : Fin r → ℝ, (∀ i : Fin r, evalExpPoly le_rfl (eqs i) (Fin.append x u) = 0) →
          evalExpPoly le_rfl val (Fin.append x u) = f x) := by
  induction hf with
  | proj i =>
    refine ⟨0, Fin.elim0, MvPolynomial.X (Sum.inl (Fin.castAdd 0 i)), fun x ↦ ?_⟩
    exact ⟨⟨Fin.elim0, fun j ↦ j.elim0⟩, fun u _ ↦ by
      simp only [evalExpPoly_def, MvPolynomial.eval_X, Sum.elim_inl, Fin.append_left]⟩
  | const c =>
    refine ⟨0, Fin.elim0, MvPolynomial.C c, fun x ↦ ?_⟩
    exact ⟨⟨Fin.elim0, fun j ↦ j.elim0⟩, fun u _ ↦ by simp [evalExpPoly_def]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨r₁, eqs₁, val₁, h₁⟩ := ih₁
    obtain ⟨r₂, eqs₂, val₂, h₂⟩ := ih₂
    have hcomb := combine_unnest_pair h₁ h₂
    refine ⟨r₁ + r₂, _, liftExpPolyLeft val₁ + liftExpPolyRight val₂, fun x ↦
      ⟨(hcomb x).1, fun u hu ↦ ?_⟩⟩
    obtain ⟨hv₁, hv₂⟩ := (hcomb x).2 u hu
    rw [evalExpPoly_def, map_add, ← evalExpPoly_def le_rfl, ← evalExpPoly_def le_rfl,
      hv₁, hv₂]
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨r₁, eqs₁, val₁, h₁⟩ := ih₁
    obtain ⟨r₂, eqs₂, val₂, h₂⟩ := ih₂
    have hcomb := combine_unnest_pair h₁ h₂
    refine ⟨r₁ + r₂, _, liftExpPolyLeft val₁ * liftExpPolyRight val₂, fun x ↦
      ⟨(hcomb x).1, fun u hu ↦ ?_⟩⟩
    obtain ⟨hv₁, hv₂⟩ := (hcomb x).2 u hu
    rw [evalExpPoly_def, map_mul, ← evalExpPoly_def le_rfl, ← evalExpPoly_def le_rfl,
      hv₁, hv₂]
  | @apply k g hg args _ ih =>
    rcases k with _ | _ | k
    · exact False.elim (Set.notMem_empty g hg)
    · have hg_eq : g = expUnaryFun := hg
      subst hg_eq
      obtain ⟨r, eqs, val, h₀⟩ := ih 0
      let newEq : ExpPoly (N + (r + 1)) :=
        MvPolynomial.X (Sum.inl (Fin.natAdd N (Fin.natAdd r 0))) - liftExpPolyLeft val
      let eqs' : Fin (r + 1) → ExpPoly (N + (r + 1)) :=
        Fin.addCases (fun i ↦ liftExpPolyLeft (eqs i)) (fun _ ↦ newEq)
      let val' : ExpPoly (N + (r + 1)) :=
        MvPolynomial.X (Sum.inr (Fin.natAdd N (Fin.natAdd r 0)))
      refine ⟨r + 1, eqs', val', fun x ↦ ?_⟩
      constructor
      · obtain ⟨u, hu⟩ := (h₀ x).1
        have hval := (h₀ x).2 u hu
        refine ⟨Fin.append u (fun _ ↦ args 0 x), fun idx ↦
          Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) idx⟩
        · simpa only [eqs', Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using hu i
        · simp only [eqs', Fin.addCases_right, newEq, evalExpPoly_def, map_sub,
            MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right]
          rw [← evalExpPoly_def le_rfl, evalExpPoly_liftExpPolyLeft, hval, sub_self]
      · intro u hu
        rw [fin_append_split u] at hu ⊢
        have hv₀ := (h₀ x).2 (u ∘ Fin.castAdd 1) fun i ↦ by
          simpa only [eqs', Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using
            hu (Fin.castAdd 1 i)
        have hlast := hu (Fin.natAdd r 0)
        simp only [eqs', Fin.addCases_right, newEq, evalExpPoly_def, map_sub, MvPolynomial.eval_X,
          Sum.elim_inl, Fin.append_right] at hlast
        rw [← evalExpPoly_def le_rfl, evalExpPoly_liftExpPolyLeft, hv₀, sub_eq_zero] at hlast
        simp only [val', evalExpPoly_def, MvPolynomial.eval_X, Sum.elim_inr, Fin.eta,
          Fin.append_right, hlast, expUnaryFun_apply]
    · exact False.elim (Set.notMem_empty g hg)

private noncomputable def ExpZeroBranch.inter {N : ℕ} (B₁ B₂ : ExpZeroBranch N) :
    ExpZeroBranch N where
  n := B₁.n + B₂.n
  p := B₁.p + B₂.p
  P := Fin.addCases (fun i ↦ liftExpPolyLeft (B₁.P i)) (fun j ↦ liftExpPolyRight (B₂.P j))

private lemma ExpZeroBranch.holds_inter_iff {N : ℕ} (B₁ B₂ : ExpZeroBranch N)
    (x : Fin N → ℝ) : (B₁.inter B₂).holds x ↔ B₁.holds x ∧ B₂.holds x := by
  constructor
  · rintro ⟨w, hw⟩
    rw [fin_append_split w] at hw
    refine ⟨⟨w ∘ Fin.castAdd B₂.n, fun i ↦ ?_⟩,
      ⟨w ∘ Fin.natAdd B₁.n, fun j ↦ ?_⟩⟩
    · simpa only [ExpZeroBranch.inter, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using
        hw (Fin.castAdd B₂.p i)
    · simpa only [ExpZeroBranch.inter, Fin.addCases_right, evalExpPoly_liftExpPolyRight] using
        hw (Fin.natAdd B₁.p j)
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨Fin.append w₁ w₂, fun idx ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx⟩
    · simpa only [ExpZeroBranch.inter, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using
        hw₁ i
    · simpa only [ExpZeroBranch.inter, Fin.addCases_right, evalExpPoly_liftExpPolyRight] using
        hw₂ j

private def IsExpZeroUnion {N : ℕ} (S : Set (Fin N → ℝ)) : Prop :=
  ∃ L : List (ExpZeroBranch N), ∀ x : Fin N → ℝ, x ∈ S ↔ ∃ B ∈ L, B.holds x

private lemma isExpZeroUnion_empty {N : ℕ} : IsExpZeroUnion (∅ : Set (Fin N → ℝ)) :=
  ⟨[], fun _ ↦ by simp⟩

private lemma isExpZeroUnion_univ {N : ℕ} : IsExpZeroUnion (Set.univ : Set (Fin N → ℝ)) :=
  ⟨[⟨0, 0, Fin.elim0⟩], fun _ ↦ by simp [ExpZeroBranch.holds]⟩

private lemma isExpZeroUnion_union {N : ℕ} {S₁ S₂ : Set (Fin N → ℝ)}
    (h₁ : IsExpZeroUnion S₁) (h₂ : IsExpZeroUnion S₂) : IsExpZeroUnion (S₁ ∪ S₂) := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun x ↦ ?_⟩
  simp only [Set.mem_union, hL₁, hL₂, List.mem_append]
  aesop

private lemma isExpZeroUnion_inter {N : ℕ} {S₁ S₂ : Set (Fin N → ℝ)}
    (h₁ : IsExpZeroUnion S₁) (h₂ : IsExpZeroUnion S₂) : IsExpZeroUnion (S₁ ∩ S₂) := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  refine ⟨L₁.flatMap fun B₁ ↦ L₂.map fun B₂ ↦ B₁.inter B₂, fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hL₁, hL₂, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨B₁, hB₁, hx₁⟩, ⟨B₂, hB₂, hx₂⟩⟩
    exact ⟨B₁.inter B₂, ⟨B₁, hB₁, B₂, hB₂, rfl⟩,
      (B₁.holds_inter_iff B₂ x).mpr ⟨hx₁, hx₂⟩⟩
  · rintro ⟨_, ⟨B₁, hB₁, B₂, hB₂, rfl⟩, hx⟩
    obtain ⟨hx₁, hx₂⟩ := (B₁.holds_inter_iff B₂ x).mp hx
    exact ⟨⟨B₁, hB₁, hx₁⟩, ⟨B₂, hB₂, hx₂⟩⟩

private lemma isExpZeroUnion_and_compl_of_isQFDefinableIn_exp {N : ℕ} {S : Set (Fin N → ℝ)}
    (hS : IsQFDefinableIn expFunctionFamily S) :
    IsExpZeroUnion S ∧ IsExpZeroUnion Sᶜ := by
  induction hS with
  | @sublevel f g hf hg =>
    obtain ⟨r₁, eqs₁, val₁, h₁⟩ := exists_unnest_termFun_exp hf
    obtain ⟨r₂, eqs₂, val₂, h₂⟩ := exists_unnest_termFun_exp hg
    have hcomb := combine_unnest_pair h₁ h₂
    let r := r₁ + r₂
    let eqs : Fin r → ExpPoly (N + r) :=
      Fin.addCases (fun i ↦ liftExpPolyLeft (eqs₁ i)) (fun j ↦ liftExpPolyRight (eqs₂ j))
    let diff : ExpPoly (N + r) := liftExpPolyRight val₂ - liftExpPolyLeft val₁
    have hdiff : ∀ x : Fin N → ℝ,
        (∃ u : Fin r → ℝ, ∀ i : Fin r, evalExpPoly le_rfl (eqs i) (Fin.append x u) = 0) ∧
        (∀ u : Fin r → ℝ, (∀ i : Fin r, evalExpPoly le_rfl (eqs i) (Fin.append x u) = 0) →
          evalExpPoly le_rfl diff (Fin.append x u) = g x - f x) := fun x ↦
      ⟨(hcomb x).1, fun u hu ↦ by
        obtain ⟨hv₁, hv₂⟩ := (hcomb x).2 u hu
        rw [evalExpPoly_def, map_sub, ← evalExpPoly_def le_rfl, ← evalExpPoly_def le_rfl,
          hv₁, hv₂]⟩
    let sVar : ExpPoly (N + (r + 1)) := MvPolynomial.X (Sum.inl (Fin.natAdd N (Fin.natAdd r 0)))
    let Bpos : ExpZeroBranch N :=
      ⟨r + 1, r + 1, Fin.addCases (fun i ↦ liftExpPolyLeft (eqs i))
        (fun _ ↦ liftExpPolyLeft diff - sVar ^ 2)⟩
    let Bneg : ExpZeroBranch N :=
      ⟨r + 1, r + 1, Fin.addCases (fun i ↦ liftExpPolyLeft (eqs i))
        (fun _ ↦ sVar ^ 2 * liftExpPolyLeft diff + 1)⟩
    constructor
    · refine ⟨[Bpos], fun x ↦ ?_⟩
      simp only [List.mem_singleton, exists_eq_left, mem_basicSublevelSet_iff, ExpZeroBranch.holds]
      constructor
      · intro hfg
        obtain ⟨u, hu⟩ := (hdiff x).1
        have hd := (hdiff x).2 u hu
        refine ⟨Fin.append u (fun _ ↦ Real.sqrt (g x - f x)), fun idx ↦
          Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) idx⟩
        · simpa only [Bpos, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using hu i
        · simp only [Bpos, Fin.addCases_right, evalExpPoly_def, map_sub, map_pow, sVar,
            MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right]
          rw [← evalExpPoly_def le_rfl, evalExpPoly_liftExpPolyLeft, hd,
            Real.sq_sqrt (sub_nonneg.mpr hfg), sub_self]
      · rintro ⟨w, hw⟩
        rw [fin_append_split w] at hw
        have hd := (hdiff x).2 (w ∘ Fin.castAdd 1) fun i ↦ by
          simpa only [Bpos, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using
            hw (Fin.castAdd 1 i)
        have hlast := hw (Fin.natAdd r 0)
        simp only [Bpos, Fin.addCases_right, evalExpPoly_def, map_sub, map_pow, sVar,
          MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right] at hlast
        rw [← evalExpPoly_def le_rfl, evalExpPoly_liftExpPolyLeft, hd] at hlast
        nlinarith [sq_nonneg ((w ∘ Fin.natAdd r) 0)]
    · refine ⟨[Bneg], fun x ↦ ?_⟩
      simp only [List.mem_singleton, exists_eq_left, Set.mem_compl_iff, mem_basicSublevelSet_iff,
        not_le, ExpZeroBranch.holds]
      constructor
      · intro hgf
        obtain ⟨u, hu⟩ := (hdiff x).1
        have hd := (hdiff x).2 u hu
        have hpos : 0 < f x - g x := sub_pos.mpr hgf
        refine ⟨Fin.append u (fun _ ↦ Real.sqrt (f x - g x)⁻¹), fun idx ↦
          Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) idx⟩
        · simpa only [Bneg, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using hu i
        · simp only [Bneg, Fin.addCases_right, evalExpPoly_def, map_add, map_mul, map_pow,
            map_one, sVar, MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right]
          rw [← evalExpPoly_def le_rfl, evalExpPoly_liftExpPolyLeft, hd,
            Real.sq_sqrt (inv_nonneg.mpr hpos.le)]
          have hne : f x - g x ≠ 0 := hpos.ne'
          have hneg : g x - f x = -(f x - g x) := by ring
          rw [hneg, mul_neg, inv_mul_cancel₀ hne, neg_add_cancel]
      · rintro ⟨w, hw⟩
        rw [fin_append_split w] at hw
        have hd := (hdiff x).2 (w ∘ Fin.castAdd 1) fun i ↦ by
          simpa only [Bneg, Fin.addCases_left, evalExpPoly_liftExpPolyLeft] using
            hw (Fin.castAdd 1 i)
        have hlast := hw (Fin.natAdd r 0)
        simp only [Bneg, Fin.addCases_right, evalExpPoly_def, map_add, map_mul, map_pow, map_one,
          sVar, MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right] at hlast
        rw [← evalExpPoly_def le_rfl, evalExpPoly_liftExpPolyLeft, hd] at hlast
        nlinarith [sq_nonneg ((w ∘ Fin.natAdd r) 0)]
  | empty => exact ⟨isExpZeroUnion_empty, by simpa using isExpZeroUnion_univ⟩
  | univ => exact ⟨isExpZeroUnion_univ, by simpa using isExpZeroUnion_empty⟩
  | compl _ ih => exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
  | union _ _ ih₁ ih₂ =>
    exact ⟨isExpZeroUnion_union ih₁.1 ih₂.1, by
      rw [Set.compl_union]; exact isExpZeroUnion_inter ih₁.2 ih₂.2⟩
  | inter _ _ ih₁ ih₂ =>
    exact ⟨isExpZeroUnion_inter ih₁.1 ih₂.1, by
      rw [Set.compl_inter]; exact isExpZeroUnion_union ih₁.2 ih₂.2⟩

private lemma evalExpPoly_reassoc {k m r : ℕ} (P : ExpPoly ((k + m) + r))
    (x : Fin k → ℝ) (y : Fin m → ℝ) (w : Fin r → ℝ) :
    let e : Fin ((k + m) + r) ≃ Fin (k + (m + r)) := (Fin.castOrderIso (by omega)).toEquiv
    evalExpPoly le_rfl (MvPolynomial.rename (Sum.map e e) P) (Fin.append x (Fin.append y w)) =
      evalExpPoly le_rfl P (Fin.append (Fin.append x y) w) := by
  intro e
  rw [evalExpPoly_def, evalExpPoly_def, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  have hvec : ∀ a : Fin ((k + m) + r),
      Fin.append x (Fin.append y w) (e a) = Fin.append (Fin.append x y) w a := fun a ↦ by
    refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) a
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · have : e (Fin.castAdd r (Fin.castAdd m i)) = Fin.castAdd (m + r) i := Fin.ext rfl
        rw [this, Fin.append_left, Fin.append_left, Fin.append_left]
      · have : e (Fin.castAdd r (Fin.natAdd k j)) = Fin.natAdd k (Fin.castAdd r j) :=
          Fin.ext (by simp [e])
        rw [this, Fin.append_right, Fin.append_left, Fin.append_left, Fin.append_right]
    · have : e (Fin.natAdd (k + m) v) = Fin.natAdd k (Fin.natAdd m v) :=
        Fin.ext (by simp [e]; omega)
      rw [this, Fin.append_right, Fin.append_right, Fin.append_right]
  rcases s with a | a <;> simp [hvec]

private lemma exists_expZeroBranchList_of_isExistentialDefinableIn {k : ℕ}
    {S : Set (Fin k → ℝ)} (hS : IsExistentialDefinableIn expFunctionFamily S) :
    ∃ L : List (ExpZeroBranch k), ∀ x : Fin k → ℝ, x ∈ S ↔ ∃ B ∈ L, B.holds x := by
  obtain ⟨m, T, hT_qf, hS_eq⟩ := (isExistentialDefinableIn_def expFunctionFamily S).mp hS
  obtain ⟨branches, hbr⟩ := (isExpZeroUnion_and_compl_of_isQFDefinableIn_exp hT_qf).1
  let liftBranch (B : ExpZeroBranch (k + m)) : ExpZeroBranch k :=
    let e : Fin ((k + m) + B.n) ≃ Fin (k + (m + B.n)) := (Fin.castOrderIso (by omega)).toEquiv
    ⟨m + B.n, B.p, fun i ↦ MvPolynomial.rename (Sum.map e e) (B.P i)⟩
  refine ⟨branches.map liftBranch, fun x ↦ ?_⟩
  rw [hS_eq]
  simp only [Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨B, hB_mem, w, hw⟩ := (hbr (Fin.append x y)).mp hy
    refine ⟨liftBranch B, ⟨B, hB_mem, rfl⟩, Fin.append y w, fun i ↦ ?_⟩
    simpa only [liftBranch, evalExpPoly_reassoc] using hw i
  · rintro ⟨_, ⟨B, hB_mem, rfl⟩, u, hu⟩
    rw [fin_append_split u] at hu
    refine ⟨u ∘ Fin.castAdd B.n,
      (hbr (Fin.append x (u ∘ Fin.castAdd B.n))).mpr
        ⟨B, hB_mem, u ∘ Fin.natAdd m, fun i ↦ ?_⟩⟩
    simpa only [liftBranch, evalExpPoly_reassoc] using hu i

@[expose] public section

/-- **Existential Unnesting in `ℝ_exp`**: every existentially definable subset `S ⊆ ℝ^k` in
`realExpansion expFunctionFamily` is a finite union of projections of pure exponential-polynomial
zero sets `{ (x, w) ∈ ℝ^{k + n_l} | ∀ i, P_l i (x, w) = 0 }`. -/
theorem exists_expZeroBranches_of_isExistentialDefinableIn {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : IsExistentialDefinableIn expFunctionFamily S) :
    ∃ (L : ℕ) (n p : Fin L → ℕ)
      (P : ∀ l : Fin L, Fin (p l) → MvPolynomial (Fin (k + n l) ⊕ Fin (k + n l)) ℝ),
      S = ⋃ l : Fin L, {x : Fin k → ℝ | ∃ w : Fin (n l) → ℝ,
        ∀ i : Fin (p l), evalExpPoly le_rfl (P l i) (Fin.append x w) = 0} := by
  obtain ⟨branches, hbr⟩ := exists_expZeroBranchList_of_isExistentialDefinableIn hS
  refine ⟨branches.length, fun l ↦ (branches.get l).n, fun l ↦ (branches.get l).p,
    fun l ↦ (branches.get l).P, ?_⟩
  ext x
  rw [hbr x]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ExpZeroBranch.holds]
  exact ⟨fun ⟨B, hB, hw⟩ ↦ let ⟨l, hl⟩ := List.mem_iff_get.mp hB; ⟨l, hl ▸ hw⟩,
    fun ⟨l, hw⟩ ↦ ⟨branches.get l, List.get_mem _ _, hw⟩⟩

end

/-! ### Section 3: Embedding a Zero Branch into a Global Coercive Rank Piece -/

private lemma two_cosh_bounds (x : ℝ) :
    let u := Real.exp x / (Real.exp x ^ 2 + 1)
    0 < u ∧ u ≤ 1 / 2 ∧ u * |x| ≤ 1 ∧ u * Real.exp x ≤ Real.exp 1 := by
  intro u
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hden_pos : 0 < Real.exp x ^ 2 + 1 := by positivity
  have hu_pos : 0 < u := div_pos hexp_pos hden_pos
  have hu_le : u ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden_pos zero_lt_two]
    nlinarith [sq_nonneg (Real.exp x - 1)]
  have hu_inv : u⁻¹ = (Real.exp x ^ 2 + 1) / Real.exp x := by
    dsimp only [u]; exact inv_div _ _
  have hsum_eq : Real.exp x + Real.exp (-x) = u⁻¹ := by
    rw [Real.exp_neg, hu_inv]
    field_simp [hexp_pos.ne']
  have habs_le : |x| ≤ Real.exp x + Real.exp (-x) := by
    have h1 : x ≤ Real.exp x := (Real.add_one_le_exp x).trans' (by linarith)
    have h2 : -x ≤ Real.exp (-x) := (Real.add_one_le_exp (-x)).trans' (by linarith)
    rw [abs_le]
    exact ⟨by linarith [Real.exp_pos x], by linarith [Real.exp_pos (-x)]⟩
  have hu_abs : u * |x| ≤ 1 := by
    calc u * |x| ≤ u * (Real.exp x + Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left habs_le hu_pos.le
      _ = u * u⁻¹ := by rw [hsum_eq]
      _ = 1 := mul_inv_cancel₀ hu_pos.ne'
  have hu_exp : u * Real.exp x ≤ Real.exp 1 := by
    have h1 : u * Real.exp x ≤ 1 := by
      have hle : Real.exp x ≤ Real.exp x + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
      calc u * Real.exp x ≤ u * (Real.exp x + Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left hle hu_pos.le
        _ = u * u⁻¹ := by rw [hsum_eq]
        _ = 1 := mul_inv_cancel₀ hu_pos.ne'
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans he1
  exact ⟨hu_pos, hu_le, hu_abs, hu_exp⟩

private def zeroAddCast {n : ℕ} : Fin n ≃ Fin (0 + n) :=
  (Fin.castOrderIso (Nat.zero_add n).symm).toEquiv

private noncomputable def liftBranchPoly {k n : ℕ} (Q : ExpPoly (k + n)) :
    ExpPoly (k + (0 + (n + n))) :=
  let e : Fin (k + n) → Fin (k + (0 + (n + n))) :=
    Fin.addCases (Fin.castAdd (0 + (n + n)))
      (fun l ↦ Fin.natAdd k (zeroAddCast (Fin.castAdd n l)))
  MvPolynomial.rename (Sum.map e e) Q

private lemma evalExpPoly_liftBranchPoly {k n : ℕ} (Q : ExpPoly (k + n))
    (p : Fin k → ℝ) (y₁ u₁ : Fin n → ℝ) :
    evalExpPoly le_rfl (liftBranchPoly Q)
        (Fin.append p (Fin.append y₁ u₁ ∘ zeroAddCast.symm)) =
      evalExpPoly le_rfl Q (Fin.append p y₁) := by
  rw [evalExpPoly_def, evalExpPoly_def, liftBranchPoly, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun s ↦ ?_)
  rcases s with a | a <;> refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) a <;> simp

private noncomputable def globalRankPieceOfBranch {k : ℕ} (B : ExpZeroBranch k) :
    GlobalRankPiece k 0 (B.n + B.n) where
  q := B.p + B.n
  s := 0
  h := Fin.elim0
  f := Fin.addCases
    (fun i ↦ liftBranchPoly (B.P i))
    (fun l ↦
      let yIdx : Fin (k + (0 + (B.n + B.n))) :=
        Fin.natAdd k (zeroAddCast (Fin.castAdd B.n l))
      let uIdx' : Fin (k + (0 + (B.n + B.n))) :=
        Fin.natAdd k (zeroAddCast (Fin.natAdd B.n l))
      MvPolynomial.X (Sum.inl uIdx') * (MvPolynomial.X (Sum.inr yIdx) ^ 2 + 1) -
        MvPolynomial.X (Sum.inr yIdx))
  g := Fin.elim0
  U := ∏ l : Fin B.n,
    MvPolynomial.X (Sum.inl (Fin.natAdd k (zeroAddCast (Fin.natAdd B.n l))))
  hU := fun p y _ hf _ ↦ by
    let y₁ : Fin B.n → ℝ := fun l ↦ y (zeroAddCast (Fin.castAdd B.n l))
    let u₁ : Fin B.n → ℝ := fun l ↦ y (zeroAddCast (Fin.natAdd B.n l))
    have hu_eq : ∀ l : Fin B.n,
        u₁ l = Real.exp (y₁ l) / (Real.exp (y₁ l) ^ 2 + 1) := fun l ↦ by
      have hl := hf (Fin.natAdd B.p l)
      simp only [Fin.addCases_right, evalExpPoly_def, map_sub, map_mul, map_add, map_pow, map_one,
        MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, Fin.eta, Fin.append_right] at hl
      have hden : Real.exp (y₁ l) ^ 2 + 1 ≠ 0 := by positivity
      have hmul : u₁ l * (Real.exp (y₁ l) ^ 2 + 1) = Real.exp (y₁ l) := sub_eq_zero.mp hl
      exact eq_div_of_mul_eq hden hmul
    have hU_eval : evalExpPoly le_rfl
        (∏ l : Fin B.n,
          MvPolynomial.X (Sum.inl (Fin.natAdd k (zeroAddCast (Fin.natAdd B.n l)))))
        (Fin.append p y) = ∏ l : Fin B.n, u₁ l := by
      simp [u₁, evalExpPoly_def, map_prod]
    rw [hU_eval]
    have hfac_pos : ∀ l : Fin B.n, 0 < u₁ l := fun l ↦ by
      rw [hu_eq l]; exact (two_cosh_bounds (y₁ l)).1
    have hfac_le1 : ∀ l : Fin B.n, u₁ l ≤ 1 := fun l ↦ by
      rw [hu_eq l]; linarith [(two_cosh_bounds (y₁ l)).2.1]
    have hprod_le1 : ∀ s : Finset (Fin B.n), ∏ l ∈ s, u₁ l ≤ 1 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons]
        exact (mul_le_mul_of_nonneg_left ih (hfac_pos a).le).trans (by linarith [hfac_le1 a])
    have hU_pos : 0 < ∏ l : Fin B.n, u₁ l := Finset.prod_pos fun l _ ↦ hfac_pos l
    have hU_le1 : ∏ l : Fin B.n, u₁ l ≤ 1 := hprod_le1 Finset.univ
    have hU_le_fac : ∀ l : Fin B.n, ∏ l' : Fin B.n, u₁ l' ≤ u₁ l := fun l ↦ by
      rw [← Finset.mul_prod_erase Finset.univ u₁ (Finset.mem_univ l)]
      exact mul_le_of_le_one_right (hfac_pos l).le (hprod_le1 (Finset.univ.erase l))
    refine ⟨hU_pos, hU_le1, fun t ↦ ?_⟩
    have ht_eq : t = zeroAddCast (zeroAddCast.symm t) := (Equiv.apply_symm_apply _ _).symm
    rw [ht_eq]
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) (zeroAddCast.symm t)
    · have hbd := two_cosh_bounds (y₁ l)
      rw [← hu_eq l] at hbd
      exact ⟨(mul_le_mul_of_nonneg_right (hU_le_fac l) (abs_nonneg _)).trans hbd.2.2.1,
        (mul_le_mul_of_nonneg_right (hU_le_fac l) (Real.exp_pos _).le).trans hbd.2.2.2⟩
    · have habs : |u₁ l| ≤ 1 := by rw [abs_of_pos (hfac_pos l)]; exact hfac_le1 l
      have hexp : Real.exp (u₁ l) ≤ Real.exp 1 := Real.exp_le_exp.mpr (hfac_le1 l)
      exact ⟨(mul_le_mul_of_nonneg_left habs hU_pos.le).trans (by linarith),
        (mul_le_mul_of_nonneg_left hexp hU_pos.le).trans
          (mul_le_of_le_one_left (Real.exp_pos 1).le hU_le1)⟩

private lemma proj_globalRankPieceOfBranch {k : ℕ} (B : ExpZeroBranch k) (x : Fin k → ℝ) :
    x ∈ (globalRankPieceOfBranch B).proj ↔ B.holds x := by
  constructor
  · rintro ⟨y, hy⟩
    let y₁ : Fin B.n → ℝ := fun l ↦ y (zeroAddCast (Fin.castAdd B.n l))
    let u₁ : Fin B.n → ℝ := fun l ↦ y (zeroAddCast (Fin.natAdd B.n l))
    have hyeq : y = Fin.append y₁ u₁ ∘ zeroAddCast.symm := by
      ext t
      have ht : t = zeroAddCast (zeroAddCast.symm t) := (Equiv.apply_symm_apply _ _).symm
      rw [ht]
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) (zeroAddCast.symm t)
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.append_left]; rfl
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.append_right]; rfl
    refine ⟨y₁, fun i ↦ ?_⟩
    have hi := hy.2.2.1 (Fin.castAdd B.n i)
    rw [hyeq] at hi
    simpa only [globalRankPieceOfBranch, Fin.addCases_left, evalExpPoly_liftBranchPoly] using hi
  · rintro ⟨w, hw⟩
    let u : Fin B.n → ℝ := fun l ↦ Real.exp (w l) / (Real.exp (w l) ^ 2 + 1)
    refine ⟨Fin.append w u ∘ zeroAddCast.symm, fun i ↦ i.elim0, ?_, fun a ↦ ?_,
      fun b ↦ b.elim0⟩
    · have hdet1 : uJacDet (globalRankPieceOfBranch B).h = 1 := by
        rw [uJacDet_def]; exact Matrix.det_fin_zero
      rw [hdet1, evalExpPoly_def, map_one]; exact one_ne_zero
    · refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) a
      · simpa only [globalRankPieceOfBranch, Fin.addCases_left, evalExpPoly_liftBranchPoly] using
          hw i
      · simp only [globalRankPieceOfBranch, Fin.addCases_right, evalExpPoly_def, map_sub,
          map_mul, map_add, map_pow, map_one, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
          Fin.eta, Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply, Fin.append_left]
        have hden : Real.exp (w l) ^ 2 + 1 ≠ 0 := by positivity
        dsimp only [u]
        rw [div_mul_cancel₀ _ hden, sub_self]

/-! ### Section 4: Model-Completeness Reduction to Nonsingular Solution Reflection -/

private lemma realize_boundedFormula_embedding_of_isQF {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → M) (xs : Fin n → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction hφ with
  | falsum => rfl
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, ← Sum.comp_elim,
        HomClass.realize_term, HomClass.realize_term, EmbeddingLike.apply_eq_iff_eq f]
    | rel R ts =>
      rw [BoundedFormula.realize_rel, BoundedFormula.realize_rel]
      have hts : (fun i ↦ (ts i).realize (Sum.elim (f ∘ v) (f ∘ xs))) =
          f ∘ fun i ↦ (ts i).realize (Sum.elim v xs) := by
        ext i; rw [Function.comp_apply, ← Sum.comp_elim, HomClass.realize_term]
      rw [hts]
      exact StrongHomClass.map_rel f R _
  | imp _ _ ih₁ ih₂ => rw [BoundedFormula.Realize, ih₁, ih₂, BoundedFormula.Realize]

private noncomputable def expTermIn {k m : ℕ} (P : ExpPoly (k + m)) :
    Lexp.Term (Fin k ⊕ Fin m) :=
  (expPolyTerm P).relabel (finSumFinEquiv (m := k) (n := m)).symm

private lemma realize_expTermIn {M : Type*} [Lexp.Structure M] {k m : ℕ} (P : ExpPoly (k + m))
    (x : Fin k → M) (y : Fin m → M) :
    (expTermIn P).realize (Sum.elim x y) = (expPolyTerm P).realize (Fin.append x y) := by
  rw [expTermIn, Term.realize_relabel]
  congr 1
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp

private noncomputable def boundedAndList {α : Type*} {n : ℕ}
    (l : List (Lexp.BoundedFormula α n)) : Lexp.BoundedFormula α n :=
  l.foldr (· ⊓ ·) ⊤

private lemma isQF_boundedAndList {α : Type*} {n : ℕ} (l : List (Lexp.BoundedFormula α n))
    (hl : ∀ φ ∈ l, φ.IsQF) : (boundedAndList l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.imp BoundedFormula.isQF_bot BoundedFormula.isQF_bot
  | cons φ l ih =>
    have h1 := hl φ List.mem_cons_self
    have h2 := ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
    exact (h1.imp h2.not).not

private lemma realize_boundedAndList {M : Type*} [Lexp.Structure M] {α : Type*} {n : ℕ}
    (l : List (Lexp.BoundedFormula α n)) (v : α → M) (xs : Fin n → M) :
    (boundedAndList l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [boundedAndList]
  | cons φ l ih =>
    simp only [boundedAndList, List.foldr_cons, BoundedFormula.realize_inf, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr Iff.rfl ih

private noncomputable def formulaOrList {k : ℕ} (l : List (Lexp.Formula (Fin k))) :
    Lexp.Formula (Fin k) :=
  l.foldr (· ⊔ ·) ⊥

private lemma realize_formulaOrList {M : Type*} [Lexp.Structure M] {k : ℕ}
    (l : List (Lexp.Formula (Fin k))) (x : Fin k → M) :
    (formulaOrList l).Realize x ↔ ∃ φ ∈ l, φ.Realize x := by
  induction l with
  | nil => simp [formulaOrList, Formula.Realize]
  | cons φ l ih =>
    simp only [formulaOrList, List.foldr_cons, Formula.Realize, BoundedFormula.realize_sup,
      List.mem_cons, exists_eq_or_imp]
    exact or_congr Iff.rfl ih

private noncomputable def nonsingularBody {k m : ℕ} (Y : GlobalRankPiece k m 0) :
    Lexp.BoundedFormula (Fin k) m :=
  let zeroT : Lexp.Term (Fin k ⊕ Fin m) := Term.func (RealExpansionFunc.constSym 0) Fin.elim0
  let eqH := (List.finRange m).map fun i ↦ (expTermIn (Y.h i)).bdEqual zeroT
  let neDet := ∼((expTermIn (uJacDet Y.h)).bdEqual zeroT)
  let eqF := (List.finRange Y.q).map fun a ↦ (expTermIn (Y.f a)).bdEqual zeroT
  let posG := (List.finRange Y.s).map fun b ↦
    ∼(BoundedFormula.rel RealExpansionRel.leSym ![expTermIn (Y.g b), zeroT])
  boundedAndList (neDet :: (eqH ++ eqF ++ posG))

private lemma isQF_nonsingularBody {k m : ℕ} (Y : GlobalRankPiece k m 0) :
    (nonsingularBody Y).IsQF := by
  refine isQF_boundedAndList _ fun φ hφ ↦ ?_
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hφ
  rcases hφ with rfl | ((⟨i, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩)
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

private lemma realize_nonsingularBody_iff {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] {k m : ℕ}
    (Y : GlobalRankPiece k m 0) (x : Fin k → M) (y : Fin m → M) :
    (nonsingularBody Y).Realize x y ↔
      (expPolyTerm (uJacDet Y.h)).realize (Fin.append x y) ≠
        Structure.funMap (L := realExpansion expFunctionFamily)
          (RealExpansionFunc.constSym 0) Fin.elim0 ∧
      (∀ i : Fin m, (expPolyTerm (Y.h i)).realize (Fin.append x y) =
        Structure.funMap (L := realExpansion expFunctionFamily)
          (RealExpansionFunc.constSym 0) Fin.elim0) ∧
      (∀ a : Fin Y.q, (expPolyTerm (Y.f a)).realize (Fin.append x y) =
        Structure.funMap (L := realExpansion expFunctionFamily)
          (RealExpansionFunc.constSym 0) Fin.elim0) ∧
      (∀ b : Fin Y.s, ¬ Structure.RelMap (L := realExpansion expFunctionFamily)
        RealExpansionRel.leSym
        ![(expPolyTerm (Y.g b)).realize (Fin.append x y),
          Structure.funMap (L := realExpansion expFunctionFamily)
            (RealExpansionFunc.constSym 0) Fin.elim0]) := by
  let zeroM : M := Structure.funMap (L := realExpansion expFunctionFamily)
    (RealExpansionFunc.constSym 0) Fin.elim0
  have h0 : (Term.func (L := realExpansion expFunctionFamily)
      (RealExpansionFunc.constSym 0) Fin.elim0).realize (Sum.elim x y) = zeroM := by
    simp only [Term.realize, zeroM]; congr 1; ext i; exact i.elim0
  have hrel : ∀ b : Fin Y.s,
      (fun j : Fin 2 ↦ (![expTermIn (Y.g b),
        Term.func (L := realExpansion expFunctionFamily)
          (RealExpansionFunc.constSym 0) Fin.elim0] j).realize (Sum.elim x y)) =
      ![(expPolyTerm (Y.g b)).realize (Fin.append x y), zeroM] := fun b ↦ by
    ext j; fin_cases j
    · exact realize_expTermIn (Y.g b) x y
    · exact h0
  rw [nonsingularBody, realize_boundedAndList]
  constructor
  · intro hall
    refine ⟨?_, fun i ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
    · have h := hall _ List.mem_cons_self
      rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_expTermIn, h0] at h
      exact h
    · have h := hall _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
      rw [BoundedFormula.realize_bdEqual, realize_expTermIn, h0] at h
      exact h
    · have h := hall _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))))
      rw [BoundedFormula.realize_bdEqual, realize_expTermIn, h0] at h
      exact h
    · have h := hall _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)))
      rw [BoundedFormula.realize_not] at h
      change ¬ Structure.RelMap (L := realExpansion expFunctionFamily)
        RealExpansionRel.leSym _ at h
      rw [hrel b] at h
      exact h
  · rintro ⟨hdet, hH, hF, hG⟩ φ hφ
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hφ
    rcases hφ with rfl | ((⟨i, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩)
    · rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_expTermIn, h0]
      exact hdet
    · rw [BoundedFormula.realize_bdEqual, realize_expTermIn, h0]; exact hH i
    · rw [BoundedFormula.realize_bdEqual, realize_expTermIn, h0]; exact hF a
    · rw [BoundedFormula.realize_not]
      change ¬ Structure.RelMap (L := realExpansion expFunctionFamily) RealExpansionRel.leSym _
      rw [hrel b]
      exact hG b

private lemma realize_nonsingularBody_real {k m : ℕ} (Y : GlobalRankPiece k m 0)
    (x : Fin k → ℝ) (y : Fin m → ℝ) :
    (nonsingularBody Y).Realize x y ↔ Fin.append x y ∈ Y.locus := by
  rw [realize_nonsingularBody_iff]
  simp only [realize_expPolyTerm_real]
  change (evalExpPoly le_rfl (uJacDet Y.h) (Fin.append x y) ≠ 0) ∧
    (∀ i, evalExpPoly le_rfl (Y.h i) (Fin.append x y) = 0) ∧
    (∀ a, evalExpPoly le_rfl (Y.f a) (Fin.append x y) = 0) ∧
    (∀ b, ¬ (evalExpPoly le_rfl (Y.g b) (Fin.append x y) ≤ 0)) ↔
    (∀ i, evalExpPoly le_rfl (Y.h i) (Fin.append x y) = 0) ∧
    (evalExpPoly le_rfl (uJacDet Y.h) (Fin.append x y) ≠ 0) ∧
    (∀ a, evalExpPoly le_rfl (Y.f a) (Fin.append x y) = 0) ∧
    (∀ b, 0 < evalExpPoly le_rfl (Y.g b) (Fin.append x y))
  simp only [not_le]
  tauto

private lemma realize_alls_iff_sentence {L : Language} {k : ℕ} (φ ψ : L.Formula (Fin k))
    {P : Type*} [L.Structure P] :
    Sentence.Realize P
        ((BoundedFormula.unshiftFormula
          ((φ.iff ψ).relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k)))).alls) ↔
      ∀ z : Fin k → P, φ.Realize z ↔ ψ.Realize z := by
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  refine forall_congr' fun z ↦ ?_
  rw [BoundedFormula.realize_unshiftFormula, Formula.realize_relabel, Formula.realize_iff]
  rfl

@[expose] public section

/-- Transfers any `ℝ`-valid equivalence of `realExpansion expFunctionFamily`-formulas to every
model of `realExpansionTheory expFunctionFamily`. -/
theorem realize_expFormula_iff_of_real {k : ℕ}
    (φ ψ : (realExpansion expFunctionFamily).Formula (Fin k))
    (hreal : ∀ x : Fin k → ℝ, φ.Realize x ↔ ψ.Realize x)
    {M : Type*} [(realExpansion expFunctionFamily).Structure M]
    [M ⊨ realExpansionTheory expFunctionFamily] (x : Fin k → M) :
    φ.Realize x ↔ ψ.Realize x := by
  let χ : (realExpansion expFunctionFamily).Sentence :=
    (BoundedFormula.unshiftFormula
      ((φ.iff ψ).relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k)))).alls
  have hmem : χ ∈ realExpansionTheory expFunctionFamily :=
    (realize_alls_iff_sentence φ ψ (P := ℝ)).mpr hreal
  exact (realize_alls_iff_sentence φ ψ (P := M)).mp
    (Theory.realize_sentence_of_mem (realExpansionTheory expFunctionFamily) hmem) x

/-- **Wilkie Part I — Reduction of Model Completeness of `ℝ_exp` to Nonsingular Reflection**:
to prove `(realExpansionTheory expFunctionFamily).IsModelComplete`, it suffices to show that for
every `L_exp`-embedding `f : M ↪[L_exp] N` between models of `T_exp`, every nonsingular solution
`b ∈ N^m` of a square exponential polynomial system
`H(f ∘ a, b) = 0, det(∂H/∂y)(f ∘ a, b) ≠ 0` with `a ∈ M^k` lies in `Set.range f`. -/
theorem isModelComplete_exp_of_nonsingular_reflection
    (hrefl : ∀ (M N : (realExpansionTheory expFunctionFamily).ModelType.{0, 0, 0})
      (f : M ↪[realExpansion expFunctionFamily] N) (k m : ℕ)
      (H : Fin m → MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ)
      (a : Fin k → M) (b : Fin m → N),
      (∀ i : Fin m, (expPolyTerm (H i)).realize (Fin.append (f ∘ a) b) =
        Structure.funMap (L := realExpansion expFunctionFamily)
          (RealExpansionFunc.constSym 0) Fin.elim0) →
      (expPolyTerm (uJacDet (P := k) (k := m) (r := 0) H)).realize (Fin.append (f ∘ a) b) ≠
        Structure.funMap (L := realExpansion expFunctionFamily)
          (RealExpansionFunc.constSym 0) Fin.elim0 →
      ∃ c : Fin m → M, f ∘ c = b) :
    (realExpansionTheory expFunctionFamily).IsModelComplete := by
  rw [Theory.isModelComplete_iff_reflect_exs_isQF]
  intro M N f k m θ hθ a hN
  let θ0 : Lexp.BoundedFormula Empty (k + m) :=
    θ.relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k))
  have hθ0_qf : θ0.IsQF := hθ.relabel _
  have hT_qf : IsQFDefinableIn expFunctionFamily
      {z : Fin (k + m) → ℝ | θ0.Realize Empty.elim z} :=
    isQFDefinableIn_of_isQF_boundedFormula hθ0_qf
  have hS_ex : IsExistentialDefinableIn expFunctionFamily
      {x : Fin k → ℝ | θ.exs.Realize x} := by
    refine (isExistentialDefinableIn_def expFunctionFamily _).mpr ⟨m, _, hT_qf, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, θ0, BoundedFormula.realize_relabel]
    rw [BoundedFormula.realize_exs]
    refine exists_congr fun y ↦ ?_
    have h1 : (Sum.elim Empty.elim (Fin.append x y ∘ Fin.castAdd m) ∘
        fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k)) = x := by
      ext i; simp
    have h2 : Fin.append x y ∘ Fin.natAdd k = y := by
      ext j; simp
    rw [h1, h2]
  obtain ⟨branches, hbr⟩ := exists_expZeroBranchList_of_isExistentialDefinableIn hS_ex
  let Piece := Σ m' : ℕ, GlobalRankPiece k m' 0
  have hex_pieces : ∀ B : ExpZeroBranch k, ∃ ps : List Piece,
      {x : Fin k → ℝ | B.holds x} = ⋃ P ∈ ps, P.2.proj := fun B ↦ by
    obtain ⟨L, hL⟩ :=
      exists_global_fullRank_of_rankPiece (B.n + B.n) 0 (globalRankPieceOfBranch B)
    refine ⟨L.map fun Y ↦ ⟨0 + (B.n + B.n), Y⟩, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ← proj_globalRankPieceOfBranch B x, hL, Set.mem_iUnion,
      List.mem_map]
    exact ⟨fun ⟨Y, hY, hx⟩ ↦ ⟨⟨_, Y⟩, ⟨Y, hY, rfl⟩, hx⟩,
      fun ⟨_, ⟨Y, hY, rfl⟩, hx⟩ ↦ ⟨Y, hY, hx⟩⟩
  choose psOf hpsOf using hex_pieces
  let allPieces : List Piece := branches.flatMap psOf
  let disjForm : Lexp.Formula (Fin k) :=
    formulaOrList (allPieces.map fun P ↦ (nonsingularBody P.2).exs)
  have hreal_equiv : ∀ x : Fin k → ℝ, θ.exs.Realize x ↔ disjForm.Realize x := fun x ↦ by
    change x ∈ {x : Fin k → ℝ | θ.exs.Realize x} ↔ _
    dsimp only [disjForm, allPieces]
    rw [hbr x, realize_formulaOrList]
    simp only [List.mem_map, List.mem_flatMap, exists_exists_and_eq_and]
    constructor
    · rintro ⟨B, hB, hxB⟩
      have hmem : x ∈ ⋃ P ∈ psOf B, P.2.proj := hpsOf B ▸ hxB
      rcases Set.mem_iUnion₂.mp hmem with ⟨P, hP, y, hy⟩
      refine ⟨P, ⟨B, hB, hP⟩, ?_⟩
      rw [BoundedFormula.realize_exs]
      exact ⟨y, (realize_nonsingularBody_real P.2 x y).mpr hy⟩
    · rintro ⟨P, ⟨B, hB, hP⟩, hxP⟩
      rw [BoundedFormula.realize_exs] at hxP
      obtain ⟨y, hy⟩ := hxP
      have hmem : x ∈ ⋃ Q ∈ psOf B, Q.2.proj :=
        Set.mem_iUnion₂.mpr ⟨P, hP, y, (realize_nonsingularBody_real P.2 x y).mp hy⟩
      exact ⟨B, hB, show x ∈ {z | B.holds z} by rw [hpsOf B]; exact hmem⟩
  have hN_disj : disjForm.Realize (f ∘ a) :=
    (realize_expFormula_iff_of_real θ.exs disjForm hreal_equiv (f ∘ a)).mp hN
  dsimp only [disjForm] at hN_disj
  rw [realize_formulaOrList] at hN_disj
  simp only [List.mem_map, exists_exists_and_eq_and] at hN_disj
  obtain ⟨P, hP_mem, hNP⟩ := hN_disj
  rw [BoundedFormula.realize_exs] at hNP
  obtain ⟨b, hb⟩ := hNP
  have hb_cond := (realize_nonsingularBody_iff P.2 (f ∘ a) b).mp hb
  obtain ⟨c, rfl⟩ := hrefl M N f k P.1 P.2.h a b hb_cond.2.1 hb_cond.1
  have hc : (nonsingularBody P.2).Realize a c :=
    (realize_boundedFormula_embedding_of_isQF f (isQF_nonsingularBody P.2) a c).mp hb
  have hM_disj : disjForm.Realize a := by
    dsimp only [disjForm]
    rw [realize_formulaOrList]
    refine ⟨(nonsingularBody P.2).exs, List.mem_map.mpr ⟨P, hP_mem, rfl⟩, ?_⟩
    rw [BoundedFormula.realize_exs]
    exact ⟨c, hc⟩
  exact (realize_expFormula_iff_of_real θ.exs disjForm hreal_equiv a).mpr hM_disj

end

end Real
