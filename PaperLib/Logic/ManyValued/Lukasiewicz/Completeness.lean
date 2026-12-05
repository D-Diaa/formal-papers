module

public import PaperLib.Logic.ManyValued.Lukasiewicz.Syntax
public import PaperLib.Algebra.MVAlgebra.PolyhedralBound

/-!
# Lindenbaum Algebras, Normal Forms, and Finite Strong Standard Completeness

This module proves finite strong standard completeness (FSSC) for all four Łukasiewicz logics
introduced in `PaperLib.Logic.ManyValued.Lukasiewicz.Syntax`, together with the structural
bridges connecting them:

1. **Lindenbaum Wajsberg Algebra & FSSC of `Ł`**: We construct the Lindenbaum–Tarski quotient
   `LindenbaumLuk V` modulo empty-premise provable equivalence, equip it with a `WajsbergAlgebra`
   instance (`LindenbaumLuk.instWajsbergAlgebra`), prove `lukDeriv_empty_iff_mk_eq_wOne`, and
   establish finite strong standard completeness `lukDeriv_finset_iff_semConseq` via restriction
   to `Fin n` variables and the piecewise-linear Łojasiewicz bound
   `MVAlgebra.FreeMVAlgebra.exists_mvLe_mvNSMul_of_zeroLocus_subset`.
2. **FSSC of `Ł△`**: We prove `lukDeltaDeriv_finset_iff_semConseq` via finite `△`-subformula
   partition `(T, F)`, reduction to FSSC of `Ł` on `α ∨ ⋁_{β ∈ F} β`, elimination of disjuncts
   via `(Nec)` and `(△4)`, and elimination of `(T, F)` via `lukDeltaDeriv_insert_iff` (`DT_△`)
   and `(△1)`.
3. **NNF, Conflation Automorphism Invariance, and FSSC of `Ł²` and `Ł²_{(1,1)^↑}`**: We define
   mutually recursive negation normal forms `Luk2Formula.nnfPos` and `Luk2Formula.nnfNeg` without
   requiring `(Conf)`, prove the conflation involution theorem `evalLuk2_conflationMap` for
   `σ(x₁, x₂) = (1 - x₂, 1 - x₁)`, and establish FSSC for both `(1, 0)`-designated `Luk2Deriv`
   (`luk2Deriv_finset_iff_semConseq`) and `(1, 1)^↑`-designated `Luk2OneDeriv`
   (`luk2OneDeriv_finset_iff_semConseq`), together with theorem equivalence and rule separation.
4. **NNF and FSSC of `NŁ`**: We define mutually recursive normal forms `NLukFormula.nnfPos` and
   `NLukFormula.nnfNeg` into the `{→△, ~}`-fragment over literals, prove FSSC for `NLukDeriv`
   (`nlukDeriv_finset_iff_semConseq`), and provide paraconsistency and non-contraposition
   witnesses.

## Main declarations

- `lukEquiv`, `lindenbaumLukSetoid`, `LindenbaumLuk`, `LindenbaumLuk.mk`,
  `LindenbaumLuk.instWajsbergAlgebra`, `lukDeriv_empty_iff_mk_eq_wOne`, `LukDeriv.mul_intro`,
  `lukDeriv_finset_iff_semConseq`.
- `lukDeltaDeriv_finset_iff_semConseq`.
- `Luk2Formula.nnfPos`, `Luk2Formula.nnfNeg`, `conflationMap`, `evalLuk2_conflationMap`,
  `luk2OneDeriv_finset_iff_semConseq`, `luk2Deriv_finset_iff_semConseq`,
  `luk2Deriv_empty_iff_luk2OneDeriv_empty`, `not_luk2OneDeriv_var_conflation`.
- `NLukFormula.nnfPos`, `NLukFormula.nnfNeg`, `nlukDeriv_finset_iff_semConseq`,
  `not_nlukDeriv_paraconsistent`, `not_nlukDeriv_contrapose`.
-/

@[expose] public section

namespace Lukasiewicz

open PaperLib (ProductBilattice)

/-! ### Section 1: Lindenbaum Wajsberg Algebra and FSSC of `Ł` -/

section StandardLukasiewiczCompleteness

private def lukFirstVar {V : Type*} : LukFormula V → V
  | .var v => v | .imp α _ => lukFirstVar α | .neg α => lukFirstVar α

private def lukVars {V : Type*} : LukFormula V → List V
  | .var v => [v] | .imp α β => lukVars α ++ lukVars β | .neg α => lukVars α

private lemma lukVars_nonempty {V : Type*} (φ : LukFormula V) : lukVars φ ≠ [] := by
  induction φ with
  | var _ => simp [lukVars]
  | imp _ _ ih₁ _ => simp [lukVars, ih₁]
  | neg _ ih => exact ih

/-- Empty-premise provable equivalence `φ ≡_Ł ψ` on `LukFormula V`. -/
def lukEquiv {V : Type*} (φ ψ : LukFormula V) : Prop :=
  LukDeriv ∅ (φ.imp ψ) ∧ LukDeriv ∅ (ψ.imp φ)

lemma lukEquiv_def {V : Type*} (φ ψ : LukFormula V) :
    lukEquiv φ ψ = (LukDeriv ∅ (φ.imp ψ) ∧ LukDeriv ∅ (ψ.imp φ)) := rfl

@[simp, grind =] lemma lukEquiv_iff {V : Type*} (φ ψ : LukFormula V) :
    lukEquiv φ ψ ↔ LukDeriv ∅ (φ.imp ψ) ∧ LukDeriv ∅ (ψ.imp φ) := Iff.rfl

section LukEquivAPI
variable {V : Type*}

lemma lukEquiv_refl (φ : LukFormula V) : lukEquiv φ φ :=
  ⟨LukDeriv.imp_refl φ, LukDeriv.imp_refl φ⟩

lemma lukEquiv_symm {φ ψ : LukFormula V} (h : lukEquiv φ ψ) : lukEquiv ψ φ := ⟨h.2, h.1⟩

lemma lukEquiv_trans {φ ψ χ : LukFormula V} (h₁ : lukEquiv φ ψ) (h₂ : lukEquiv ψ χ) :
    lukEquiv φ χ :=
  ⟨LukDeriv.syllogism h₁.1 h₂.1, LukDeriv.syllogism h₂.2 h₁.2⟩

lemma lukEquiv_imp {α₁ α₂ β₁ β₂ : LukFormula V}
    (hα : lukEquiv α₁ α₂) (hβ : lukEquiv β₁ β₂) : lukEquiv (α₁.imp β₁) (α₂.imp β₂) :=
  ⟨LukDeriv.syllogism (.mp hα.2 (.sf α₂ α₁ β₁)) (.mp hβ.1 (.pref β₁ β₂ α₂)),
    LukDeriv.syllogism (.mp hα.1 (.sf α₁ α₂ β₂)) (.mp hβ.2 (.pref β₂ β₁ α₁))⟩

private lemma lukDeriv_imp_contra {φ ψ : LukFormula V} (h : LukDeriv ∅ (φ.imp ψ)) :
    LukDeriv ∅ (ψ.neg.imp φ.neg) := by
  let v₀ : V := lukFirstVar φ
  let one : LukFormula V := .topOf v₀
  let z : LukFormula V := .botOf v₀
  have hbot : ∀ x : LukFormula V, LukDeriv ∅ (z.imp x) := fun x ↦
    LukDeriv.syllogism (.w z x.neg) (LukDeriv.syllogism (.co one x) (.one_imp (.var v₀) x))
  have hneg_imp_bot_imp : ∀ y : LukFormula V, LukDeriv ∅ ((y.neg.imp z).imp y) := fun y ↦
    LukDeriv.syllogism (.co one y) (.one_imp (.var v₀) y)
  have himp_bot_imp_neg : ∀ y : LukFormula V, LukDeriv ∅ ((y.imp z).imp y.neg) := fun y ↦ by
    have h2 : LukDeriv ∅ ((y.imp z).imp ((y.neg.imp z).imp z)) :=
      .mp (hneg_imp_bot_imp y) (.sf (y.neg.imp z) y z)
    have h4 : LukDeriv ∅ (((z.imp y.neg).imp y.neg).imp y.neg) :=
      .mp (hbot y.neg) (.assert (z.imp y.neg) y.neg)
    exact LukDeriv.syllogism h2 (LukDeriv.syllogism (.waj y.neg z) h4)
  have hneg_imp_imp_bot : ∀ y : LukFormula V, LukDeriv ∅ (y.neg.imp (y.imp z)) := fun y ↦
    LukDeriv.syllogism (.w y.neg z.neg) (.co y z)
  exact LukDeriv.syllogism (hneg_imp_imp_bot ψ)
    (LukDeriv.syllogism (.mp h (.sf φ ψ z)) (himp_bot_imp_neg φ))

lemma lukEquiv_neg {φ ψ : LukFormula V} (h : lukEquiv φ ψ) : lukEquiv φ.neg ψ.neg :=
  ⟨lukDeriv_imp_contra h.2, lukDeriv_imp_contra h.1⟩

end LukEquivAPI

/-- Equivalence setoid on `LukFormula V` modulo empty-premise provable equivalence. -/
def lindenbaumLukSetoid (V : Type*) : Setoid (LukFormula V) where
  r := lukEquiv
  iseqv := ⟨lukEquiv_refl, fun h ↦ lukEquiv_symm h, fun h₁ h₂ ↦ lukEquiv_trans h₁ h₂⟩

lemma lindenbaumLukSetoid_r {V : Type*} (φ ψ : LukFormula V) :
    (lindenbaumLukSetoid V).r φ ψ ↔ lukEquiv φ ψ := Iff.rfl

/-- Lindenbaum–Tarski quotient algebra of `Ł` over variable type `V`. -/
def LindenbaumLuk (V : Type*) : Type _ := Quotient (lindenbaumLukSetoid V)

namespace LindenbaumLuk

/-- Quotient projection `φ ↦ [φ]` into `LindenbaumLuk V`. -/
def mk {V : Type*} (φ : LukFormula V) : LindenbaumLuk V :=
  Quotient.mk (lindenbaumLukSetoid V) φ

lemma mk_def {V : Type*} (φ : LukFormula V) :
    mk φ = Quotient.mk (lindenbaumLukSetoid V) φ := rfl

@[simp, grind =] lemma mk_eq_mk_iff {V : Type*} (φ ψ : LukFormula V) :
    (mk φ : LindenbaumLuk V) = mk ψ ↔ lukEquiv φ ψ := Quotient.eq

lemma ind {V : Type*} {P : LindenbaumLuk V → Prop} (h : ∀ φ, P (mk φ)) (x : LindenbaumLuk V) :
    P x := Quotient.ind h x

private lemma lukEquiv_of_deriv {V : Type*} {φ ψ : LukFormula V}
    (hφ : LukDeriv ∅ φ) (hψ : LukDeriv ∅ ψ) : lukEquiv φ ψ :=
  ⟨.mp hψ (.w ψ φ), .mp hφ (.w φ ψ)⟩

/-- Canonical `WajsbergAlgebra` instance on `LindenbaumLuk V` for any nonempty variable type `V`. -/
noncomputable instance instWajsbergAlgebra {V : Type*} [Nonempty V] :
    WajsbergAlgebra (LindenbaumLuk V) where
  wImp := Quotient.map₂ LukFormula.imp fun _ _ hα _ _ hβ ↦ lukEquiv_imp hα hβ
  wNeg := Quotient.map LukFormula.neg fun _ _ h ↦ lukEquiv_neg h
  wOne := mk (LukFormula.topOf (Classical.arbitrary V))
  one_wImp x := by
    induction x using ind with | h φ => exact Quotient.sound ⟨LukDeriv.one_imp _ φ, .w φ _⟩
  wImp_trans x y z := by
    induction x using ind with | h α =>
    induction y using ind with | h β =>
    induction z using ind with | h γ =>
    exact Quotient.sound (lukEquiv_of_deriv (.sf α β γ) (.imp_refl _))
  wImp_comm_sup x y := by
    induction x using ind with | h α =>
    induction y using ind with | h β =>
    exact Quotient.sound ⟨.waj α β, .waj β α⟩
  wImp_wNeg x y := by
    induction x using ind with | h α =>
    induction y using ind with | h β =>
    exact Quotient.sound (lukEquiv_of_deriv (.co β α) (.imp_refl _))

@[simp, grind =] lemma wImp_mk {V : Type*} [Nonempty V] (α β : LukFormula V) :
    WajsbergAlgebra.wImp (mk α) (mk β) = mk (α.imp β) := rfl

@[simp, grind =] lemma wNeg_mk {V : Type*} [Nonempty V] (α : LukFormula V) :
    WajsbergAlgebra.wNeg (mk α) = mk α.neg := rfl

lemma wOne_eq_mk {V : Type*} [Nonempty V] :
    (WajsbergAlgebra.wOne : LindenbaumLuk V) = mk (LukFormula.topOf (Classical.arbitrary V)) :=
  rfl

end LindenbaumLuk

/-- Completeness of `LindenbaumLuk V`: `∅ ⊢_{Ł} φ ↔ [φ] = 1`. -/
theorem lukDeriv_empty_iff_mk_eq_wOne {V : Type*} [Nonempty V] (φ : LukFormula V) :
    LukDeriv ∅ φ ↔ LindenbaumLuk.mk φ = WajsbergAlgebra.wOne := by
  rw [LindenbaumLuk.wOne_eq_mk, LindenbaumLuk.mk_eq_mk_iff, lukEquiv_iff]
  refine ⟨fun h ↦ LindenbaumLuk.lukEquiv_of_deriv h (.imp_refl _), fun ⟨_, h1⟩ ↦ ?_⟩
  exact .mp (.imp_refl _) h1

/-- Derived conjunction rule in `LukDeriv`: `Γ ⊢ α` and `Γ ⊢ β` imply `Γ ⊢ α & β`. -/
theorem LukDeriv.mul_intro {V : Type*} {Γ : Set (LukFormula V)} {α β : LukFormula V}
    (hα : LukDeriv Γ α) (hβ : LukDeriv Γ β) : LukDeriv Γ (α.mul β) := by
  have _ : Nonempty V := ⟨lukFirstVar α⟩
  have hthm : LukDeriv ∅ (α.imp (β.imp (α.mul β))) := by
    rw [lukDeriv_empty_iff_mk_eq_wOne]
    let _ : MVAlgebra (LindenbaumLuk V) := WajsbergAlgebra.toMVAlgebra (LindenbaumLuk V)
    change WajsbergAlgebra.wImp (LindenbaumLuk.mk α)
      (WajsbergAlgebra.wImp (LindenbaumLuk.mk β)
        (WajsbergAlgebra.wNeg (WajsbergAlgebra.wImp (LindenbaumLuk.mk α)
          (WajsbergAlgebra.wNeg (LindenbaumLuk.mk β))))) = WajsbergAlgebra.wOne
    have himp : ∀ x y : LindenbaumLuk V, WajsbergAlgebra.wImp x y = MVAlgebra.mvImp x y := by
      intro x y; rw [MVAlgebra.mvImp_def]
      exact (congrArg (WajsbergAlgebra.wImp · y) (WajsbergAlgebra.wNeg_wNeg x)).symm
    have hmul : ∀ x y : LindenbaumLuk V,
        WajsbergAlgebra.wNeg (WajsbergAlgebra.wImp x (WajsbergAlgebra.wNeg y)) =
          MVAlgebra.mvMul x y := fun x y ↦ by
      rw [MVAlgebra.mvMul_def, ← MVAlgebra.mvImp_def, ← himp]; rfl
    have hone : (WajsbergAlgebra.wOne : LindenbaumLuk V) = MVAlgebra.mvOne := by
      rw [MVAlgebra.mvOne_def]; exact (WajsbergAlgebra.wNeg_wNeg _).symm
    rw [hmul, himp, himp, hone, ← MVAlgebra.mvLe_iff_mvImp_eq_one,
      ← MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp, MVAlgebra.mvMul_comm]
    exact MVAlgebra.mvLe_refl _
  exact .mp hβ (.mp hα (hthm.mono (Set.empty_subset _)))

private def lukToMVTerm {n : ℕ} : LukFormula (Fin n) → MVTerm (Fin n)
  | .var i => .var i
  | .imp α β => .add (.neg (lukToMVTerm α)) (lukToMVTerm β)
  | .neg α => .neg (lukToMVTerm α)

private lemma eval_lukToMVTerm_unitInterval {n : ℕ} (x : Fin n → unitInterval)
    (φ : LukFormula (Fin n)) : (lukToMVTerm φ).eval x = evalLuk x φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ =>
    rw [lukToMVTerm, MVTerm.eval_add, MVTerm.eval_neg, ih₁, ih₂, evalLuk_imp, MVAlgebra.mvImp_def]
  | neg _ ih => rw [lukToMVTerm, MVTerm.eval_neg, ih, evalLuk_neg]

private lemma eval_lukToMVTerm_lindenbaum {n : ℕ} (hn : 0 < n) (φ : LukFormula (Fin n)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    @MVTerm.eval (Fin n) (LindenbaumLuk (Fin n))
      (WajsbergAlgebra.toMVAlgebra (LindenbaumLuk (Fin n)))
      (fun i ↦ LindenbaumLuk.mk (.var i)) (lukToMVTerm φ) = LindenbaumLuk.mk φ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : MVAlgebra (LindenbaumLuk (Fin n)) := WajsbergAlgebra.toMVAlgebra (LindenbaumLuk (Fin n))
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ =>
    change MVAlgebra.mvAdd (MVAlgebra.mvNeg ((lukToMVTerm α).eval _))
      ((lukToMVTerm β).eval _) = LindenbaumLuk.mk (α.imp β)
    rw [ih₁, ih₂]
    change WajsbergAlgebra.wImp (WajsbergAlgebra.wNeg (WajsbergAlgebra.wNeg (LindenbaumLuk.mk α)))
      (LindenbaumLuk.mk β) = LindenbaumLuk.mk (α.imp β)
    rw [WajsbergAlgebra.wNeg_wNeg]; rfl
  | neg α ih =>
    change MVAlgebra.mvNeg ((lukToMVTerm α).eval _) = LindenbaumLuk.mk α.neg; rw [ih]; rfl

private def bigMul {V : Type*} (v₀ : V) : List (LukFormula V) → LukFormula V
  | [] => .topOf v₀ | a :: as => a.mul (bigMul v₀ as)

private def powMul {V : Type*} (v₀ : V) : ℕ → LukFormula V → LukFormula V
  | 0, _ => .topOf v₀ | m + 1, a => (powMul v₀ m a).mul a

private lemma evalLuk_bigMul_eq_one_iff {n : ℕ} (i₀ : Fin n) (x : Fin n → unitInterval) :
    ∀ L : List (LukFormula (Fin n)), evalLuk x (bigMul i₀ L) = 1 ↔ ∀ γ ∈ L, evalLuk x γ = 1
  | [] => by simp [bigMul]
  | a :: as => by
    simp only [bigMul, evalLuk_mul, List.mem_cons, forall_eq_or_imp]
    rw [← evalLuk_bigMul_eq_one_iff i₀ x as]
    have hmul : ∀ u v : unitInterval, MVAlgebra.mvMul u v = 1 ↔ u = 1 ∧ v = 1 := fun u v ↦ by
      refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by
        rw [hu, hv, ← mvOne_eq_one_unitInterval, MVAlgebra.mvMul_one]⟩
      rw [← mvOne_eq_one_unitInterval] at h
      have h1 : MVAlgebra.mvLe MVAlgebra.mvOne (MVAlgebra.mvMul u v) := by
        rw [h]; exact MVAlgebra.mvLe_refl _
      have hu := MVAlgebra.mvLe_trans h1 (MVAlgebra.mvMul_le_left u v)
      have hv := MVAlgebra.mvLe_trans h1 (MVAlgebra.mvMul_le_right u v)
      rw [MVAlgebra.one_mvLe_iff] at hu hv
      exact ⟨hu.trans mvOne_eq_one_unitInterval, hv.trans mvOne_eq_one_unitInterval⟩
    exact hmul (evalLuk x a) (evalLuk x (bigMul i₀ as))

private lemma evalLuk_powMul_lindenbaum {n : ℕ} (hn : 0 < n) (i₀ : Fin n) (m : ℕ)
    (a : LukFormula (Fin n)) :
    @MVAlgebra.mvPow (LindenbaumLuk (Fin n))
      (@WajsbergAlgebra.toMVAlgebra _ (@LindenbaumLuk.instWajsbergAlgebra (Fin n) ⟨⟨0, hn⟩⟩))
      (LindenbaumLuk.mk a) m = LindenbaumLuk.mk (powMul i₀ m a) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : MVAlgebra (LindenbaumLuk (Fin n)) := WajsbergAlgebra.toMVAlgebra (LindenbaumLuk (Fin n))
  induction m with
  | zero =>
    rw [MVAlgebra.mvPow_zero, MVAlgebra.mvOne_def]
    change WajsbergAlgebra.wNeg (WajsbergAlgebra.wNeg WajsbergAlgebra.wOne) = _
    rw [WajsbergAlgebra.wNeg_wNeg, LindenbaumLuk.wOne_eq_mk]
    exact Quotient.sound (LindenbaumLuk.lukEquiv_of_deriv (.imp_refl _) (.imp_refl _))
  | succ m ih =>
    rw [MVAlgebra.mvPow_succ, ih]
    change WajsbergAlgebra.wNeg (WajsbergAlgebra.wImp
      (WajsbergAlgebra.wNeg (WajsbergAlgebra.wNeg (LindenbaumLuk.mk (powMul i₀ m a))))
      (WajsbergAlgebra.wNeg (LindenbaumLuk.mk a))) = _
    rw [WajsbergAlgebra.wNeg_wNeg]; rfl

private lemma lukDeriv_bigMul {V : Type*} (v₀ : V) (Γ : Set (LukFormula V)) :
    ∀ L : List (LukFormula V), (∀ γ ∈ L, γ ∈ Γ) → LukDeriv Γ (bigMul v₀ L)
  | [], _ => LukDeriv.imp_refl (.var v₀)
  | a :: as, h =>
    LukDeriv.mul_intro (.hyp (h a (List.mem_cons_self ..)))
      (lukDeriv_bigMul v₀ Γ as fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma lukDeriv_powMul {V : Type*} (v₀ : V) {Γ : Set (LukFormula V)} {a : LukFormula V}
    (ha : LukDeriv Γ a) : ∀ m : ℕ, LukDeriv Γ (powMul v₀ m a)
  | 0 => LukDeriv.imp_refl (.var v₀)
  | m + 1 => LukDeriv.mul_intro (lukDeriv_powMul v₀ ha m) ha

private lemma lukDeriv_fin_finset_of_semConseq {n : ℕ} (hn : 0 < n)
    (Γ : Finset (LukFormula (Fin n))) (α : LukFormula (Fin n))
    (hsem : LukSemConseq (↑Γ : Set (LukFormula (Fin n))) α) :
    LukDeriv (↑Γ : Set (LukFormula (Fin n))) α := by
  let i₀ : Fin n := ⟨0, hn⟩
  let G : LukFormula (Fin n) := bigMul i₀ Γ.toList
  let fG : MVAlgebra.FreeMVAlgebra (Fin n) := MVAlgebra.FreeMVAlgebra.mk (lukToMVTerm G)
  let fα : MVAlgebra.FreeMVAlgebra (Fin n) := MVAlgebra.FreeMVAlgebra.mk (lukToMVTerm α)
  have hsub :
      {x : Fin n → unitInterval |
        MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvNeg fG) x = MVAlgebra.mvZero} ⊆
      {x : Fin n → unitInterval |
        MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvNeg fα) x = MVAlgebra.mvZero} := by
    intro x hx
    change MVAlgebra.FreeMVAlgebra.eval (MVAlgebra.mvNeg fG) x = MVAlgebra.mvZero at hx
    change MVAlgebra.FreeMVAlgebra.eval (MVAlgebra.mvNeg fα) x = MVAlgebra.mvZero
    rw [MVAlgebra.FreeMVAlgebra.eval_mvNeg, MVAlgebra.FreeMVAlgebra.eval_mk,
      eval_lukToMVTerm_unitInterval] at hx ⊢
    have hG1 : evalLuk x G = 1 := by
      have h' := congrArg MVAlgebra.mvNeg hx
      rwa [MVAlgebra.mvNeg_neg, ← MVAlgebra.mvOne_def, mvOne_eq_one_unitInterval] at h'
    have hΓ1 : ∀ γ ∈ (↑Γ : Set (LukFormula (Fin n))), evalLuk x γ = 1 := fun γ hγ ↦
      (evalLuk_bigMul_eq_one_iff i₀ x Γ.toList).mp hG1 γ (Finset.mem_toList.mpr hγ)
    rw [hsem x hΓ1, ← mvOne_eq_one_unitInterval, MVAlgebra.mvNeg_one]
  obtain ⟨m, hm⟩ := MVAlgebra.FreeMVAlgebra.exists_mvLe_mvNSMul_of_zeroLocus_subset hsub
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  let _ : MVAlgebra (LindenbaumLuk (Fin n)) := WajsbergAlgebra.toMVAlgebra (LindenbaumLuk (Fin n))
  let w : Fin n → LindenbaumLuk (Fin n) := fun i ↦ LindenbaumLuk.mk (.var i)
  have hle := MVAlgebra.FreeMVAlgebra.eval_mono hm w
  rw [MVAlgebra.FreeMVAlgebra.eval_mvNeg, MVAlgebra.FreeMVAlgebra.eval_mvNSMul,
    MVAlgebra.FreeMVAlgebra.eval_mvNeg, ← MVAlgebra.mvNeg_mvPow,
    MVAlgebra.mvNeg_mvLe_mvNeg_iff, MVAlgebra.mvLe_iff_mvImp_eq_one,
    MVAlgebra.FreeMVAlgebra.eval_mk, MVAlgebra.FreeMVAlgebra.eval_mk,
    eval_lukToMVTerm_lindenbaum hn G, eval_lukToMVTerm_lindenbaum hn α,
    evalLuk_powMul_lindenbaum hn i₀ m G] at hle
  have himp_w : LindenbaumLuk.mk ((powMul i₀ m G).imp α) = WajsbergAlgebra.wOne := by
    rw [← LindenbaumLuk.wImp_mk]
    have h1 : WajsbergAlgebra.wImp (LindenbaumLuk.mk (powMul i₀ m G)) (LindenbaumLuk.mk α) =
        MVAlgebra.mvImp (LindenbaumLuk.mk (powMul i₀ m G)) (LindenbaumLuk.mk α) := by
      rw [MVAlgebra.mvImp_def]
      exact (congrArg (WajsbergAlgebra.wImp · _) (WajsbergAlgebra.wNeg_wNeg _)).symm
    have h2 : (MVAlgebra.mvOne : LindenbaumLuk (Fin n)) = WajsbergAlgebra.wOne := by
      rw [MVAlgebra.mvOne_def]; exact WajsbergAlgebra.wNeg_wNeg _
    rwa [h1, ← h2]
  have hthm : LukDeriv ∅ ((powMul i₀ m G).imp α) := (lukDeriv_empty_iff_mk_eq_wOne _).mpr himp_w
  have hG_deriv : LukDeriv (↑Γ : Set (LukFormula (Fin n))) G :=
    lukDeriv_bigMul i₀ _ Γ.toList fun γ hγ ↦ Finset.mem_toList.mp hγ
  exact .mp (lukDeriv_powMul i₀ hG_deriv m) (hthm.mono (Set.empty_subset _))

/-- **Finite Strong Standard Completeness (FSSC) of `Ł`**: for any finite premise set
`Γ : Finset (LukFormula V)` and `α : LukFormula V`, `Γ ⊢_{Ł} α ↔ Γ ⊨_{Ł} α`. -/
theorem lukDeriv_finset_iff_semConseq {V : Type*} (Γ : Finset (LukFormula V)) (α : LukFormula V) :
    LukDeriv (↑Γ : Set (LukFormula V)) α ↔ LukSemConseq (↑Γ : Set (LukFormula V)) α := by
  classical
  refine ⟨fun h ↦ h.sound, fun hsem ↦ ?_⟩
  let vs : List V := (Γ.toList.flatMap lukVars ++ lukVars α).dedup
  have hne_vs : vs ≠ [] := by
    intro heq
    rcases List.exists_mem_of_ne_nil _ (lukVars_nonempty α) with ⟨x, hx⟩
    have hx_vs : x ∈ vs := List.mem_dedup.mpr (List.mem_append_right _ hx)
    rw [heq] at hx_vs; simp at hx_vs
  have hn : 0 < vs.length := List.length_pos_of_ne_nil hne_vs
  let back : Fin vs.length → V := fun i ↦ vs[i]
  let idx : V → Fin vs.length := fun x ↦
    if h : ∃ i : Fin vs.length, vs[i] = x then h.choose else ⟨0, hn⟩
  have hback_idx : ∀ {x : V}, x ∈ vs → back (idx x) = x := fun {x} hx ↦ by
    obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp hx
    have hex : ∃ j : Fin vs.length, vs[j] = x := ⟨⟨i, hi_lt⟩, hi⟩
    dsimp only [idx]
    split_ifs with h'
    · exact h'.choose_spec
    · exact False.elim (h' hex)
  have hmap_back_idx : ∀ φ : LukFormula V, (∀ x ∈ lukVars φ, x ∈ vs) →
      (φ.map idx).map back = φ := fun φ hφ ↦ by
    induction φ with
    | var x => exact congrArg LukFormula.var (hback_idx (hφ x (List.mem_singleton.mpr rfl)))
    | imp a b iha ihb =>
      rw [LukFormula.map_imp, LukFormula.map_imp,
        iha (fun x hx ↦ hφ x (List.mem_append_left _ hx)),
        ihb (fun x hx ↦ hφ x (List.mem_append_right _ hx))]
    | neg a ih => rw [LukFormula.map_neg, LukFormula.map_neg, ih hφ]
  let Γfin : Finset (LukFormula (Fin vs.length)) := Γ.image (LukFormula.map idx)
  let αfin : LukFormula (Fin vs.length) := α.map idx
  have hsem_fin : LukSemConseq (↑Γfin : Set (LukFormula (Fin vs.length))) αfin := fun y hy ↦ by
    have hv : ∀ γ ∈ (↑Γ : Set (LukFormula V)), evalLuk (y ∘ idx) γ = 1 := fun γ hγ ↦ by
      have hmem : γ.map idx ∈ (↑Γfin : Set (LukFormula (Fin vs.length))) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hγ)
      simpa [evalLuk_map] using hy _ hmem
    simpa [αfin, evalLuk_map] using hsem (y ∘ idx) hv
  have hder_mapped := (lukDeriv_fin_finset_of_semConseq hn Γfin αfin hsem_fin).map back
  have hα_eq : αfin.map back = α :=
    hmap_back_idx α fun x hx ↦ List.mem_dedup.mpr (List.mem_append_right _ hx)
  have hΓ_sub : LukFormula.map back '' (↑Γfin : Set (LukFormula (Fin vs.length))) ⊆
      (↑Γ : Set (LukFormula V)) := by
    rintro _ ⟨_, hmem, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨γ, hγ, rfl⟩
    have hγ_vs : ∀ x ∈ lukVars γ, x ∈ vs := fun x hx ↦ List.mem_dedup.mpr
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨γ, Finset.mem_toList.mpr hγ, hx⟩))
    rwa [hmap_back_idx γ hγ_vs]
  rw [hα_eq] at hder_mapped; exact hder_mapped.mono hΓ_sub

end StandardLukasiewiczCompleteness

/-! ### Section 2: Finite Strong Standard Completeness of `Ł△` -/

section LukDeltaCompleteness

private def deltaInners {V : Type*} : LukDeltaFormula V → List (LukDeltaFormula V)
  | .var _ => [] | .imp α β => deltaInners α ++ deltaInners β
  | .neg α => deltaInners α | .delta α => α :: deltaInners α

private def stripDelta {V : Type*} : LukDeltaFormula V → LukFormula (V ⊕ LukDeltaFormula V)
  | .var v => .var (.inl v) | .imp α β => .imp (stripDelta α) (stripDelta β)
  | .neg α => .neg (stripDelta α) | .delta β => .var (.inr β)

private def unstripDelta {V : Type*} : LukFormula (V ⊕ LukDeltaFormula V) → LukDeltaFormula V
  | .var (.inl v) => .var v | .var (.inr β) => .delta β
  | .imp α β => .imp (unstripDelta α) (unstripDelta β) | .neg α => .neg (unstripDelta α)

private lemma unstripDelta_stripDelta {V : Type*} (φ : LukDeltaFormula V) :
    unstripDelta (stripDelta φ) = φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => exact congrArg₂ LukDeltaFormula.imp ih₁ ih₂
  | neg _ ih => exact congrArg LukDeltaFormula.neg ih
  | delta _ => rfl

private lemma lukDeriv_subst_unstripDelta {V : Type*}
    {Γ₀ : Set (LukFormula (V ⊕ LukDeltaFormula V))} {Γ : Set (LukDeltaFormula V)}
    {φ : LukFormula (V ⊕ LukDeltaFormula V)} (h : LukDeriv Γ₀ φ)
    (hΓ : ∀ γ ∈ Γ₀, LukDeltaDeriv Γ (unstripDelta γ)) :
    LukDeltaDeriv Γ (unstripDelta φ) := by
  let σ : V ⊕ LukDeltaFormula V → LukDeltaFormula V | .inl v => .var v | .inr β => .delta β
  have heq : ∀ ψ, substLukToDelta σ ψ = unstripDelta ψ := fun ψ ↦ by
    induction ψ with
    | var x => cases x <;> rfl
    | imp _ _ ih₁ ih₂ => exact congrArg₂ LukDeltaFormula.imp ih₁ ih₂
    | neg _ ih => exact congrArg LukDeltaFormula.neg ih
  rw [← heq φ]; exact h.subst_toLukDelta σ fun γ hγ ↦ by rw [heq]; exact hΓ γ hγ

private def foldOrLuk {V : Type*} : List (LukFormula V) → LukFormula V → LukFormula V
  | [], a => a | b :: bs, a => b.or (foldOrLuk bs a)

private def foldOrDelta {V : Type*} :
    List (LukDeltaFormula V) → LukDeltaFormula V → LukDeltaFormula V
  | [], a => a | b :: bs, a => b.or (foldOrDelta bs a)

private lemma unstripDelta_foldOrLuk {V : Type*} (L : List (LukDeltaFormula V))
    (α : LukDeltaFormula V) :
    unstripDelta (foldOrLuk (L.map stripDelta) (stripDelta α)) = foldOrDelta L α := by
  induction L with
  | nil => exact unstripDelta_stripDelta α
  | cons b bs ih =>
    simp only [List.map_cons, foldOrLuk, foldOrDelta, LukFormula.or_def, LukDeltaFormula.or_def,
      unstripDelta, unstripDelta_stripDelta, ih]

private lemma evalLuk_foldOrLuk_lt_one {V : Type*} (w : V → unitInterval) :
    ∀ L : List (LukFormula V), ∀ a : LukFormula V,
      evalLuk w (foldOrLuk L a) ≠ 1 → evalLuk w a ≠ 1 ∧ ∀ b ∈ L, evalLuk w b ≠ 1
  | [], a, h => ⟨h, fun _ hm ↦ by cases hm⟩
  | b :: bs, a, h => by
    simp only [foldOrLuk, evalLuk_or] at h
    have hnb : evalLuk w b ≠ 1 := fun hb ↦ by
      rw [hb, ← top_eq_one_unitInterval, top_sup_eq] at h; exact h rfl
    have hrest : evalLuk w (foldOrLuk bs a) ≠ 1 := fun hrs ↦ by
      rw [hrs, ← top_eq_one_unitInterval, sup_top_eq] at h; exact h rfl
    have ih := evalLuk_foldOrLuk_lt_one w bs a hrest
    exact ⟨ih.1, fun c hc ↦ (List.mem_cons.mp hc).elim (fun hc ↦ hc ▸ hnb) (ih.2 c)⟩

private lemma evalLukDelta_eq_evalLuk_stripDelta {V : Type*} {D : List (LukDeltaFormula V)}
    {T F : Set (LukDeltaFormula V)} (w : V ⊕ LukDeltaFormula V → unitInterval)
    (hT : ∀ β ∈ T, evalLuk w (stripDelta β) = 1 ∧ w (.inr β) = 1)
    (hF : ∀ β ∈ F, evalLuk w (stripDelta β) ≠ 1 ∧ w (.inr β) = 0)
    (hTF : ∀ β ∈ D, β ∈ T ∨ β ∈ F) :
    ∀ φ : LukDeltaFormula V, (∀ β ∈ deltaInners φ, β ∈ D) →
      evalLukDelta (fun v ↦ w (.inl v)) φ = evalLuk w (stripDelta φ) := by
  intro φ hφ
  induction φ with
  | var _ => rfl
  | imp a b iha ihb =>
    simp only [deltaInners, List.mem_append] at hφ
    rw [evalLukDelta_imp, stripDelta, evalLuk_imp,
      iha fun x hx ↦ hφ x (Or.inl hx), ihb fun x hx ↦ hφ x (Or.inr hx)]
  | neg a ih => rw [evalLukDelta_neg, stripDelta, evalLuk_neg, ih hφ]
  | delta β ih =>
    simp only [deltaInners, List.mem_cons] at hφ
    have hβ_eval := ih fun x hx ↦ hφ x (Or.inr hx)
    rw [evalLukDelta_delta, stripDelta, evalLuk_var, hβ_eval]
    rcases hTF β (hφ β (Or.inl rfl)) with hβT | hβF
    · rw [(hT β hβT).1, (hT β hβT).2, lukDelta_one]
    · rw [lukDelta_of_ne_one (hF β hβF).1, (hF β hβF).2]

private lemma lukDelta_elim_or_delta {V : Type*} {Γ : Set (LukDeltaFormula V)}
    {α : LukDeltaFormula V} :
    ∀ L : List (LukDeltaFormula V), (∀ β ∈ L, LukDeltaDeriv Γ β.delta.neg) →
      LukDeltaDeriv Γ (foldOrDelta L α).delta → LukDeltaDeriv Γ α
  | [], _, h => .mp h (.ax (.delta2 α))
  | b :: bs, hneg, h => by
    have hb := hneg b (List.mem_cons_self ..)
    have h4 : LukDeltaDeriv Γ (b.delta.or (foldOrDelta bs α).delta) :=
      .mp h (.ax (.delta4 b (foldOrDelta bs α)))
    rw [LukDeltaFormula.or_def] at h4
    have himp : LukDeltaDeriv Γ (b.delta.imp (foldOrDelta bs α).delta) :=
      .mp hb (.neg_imp_self b.delta (foldOrDelta bs α).delta)
    exact lukDelta_elim_or_delta bs (fun c hc ↦ hneg c (List.mem_cons_of_mem b hc)) (.mp himp h4)

private lemma lukDelta_neg_delta_imp_delta_neg_delta {V : Type*} {Γ : Set (LukDeltaFormula V)}
    (β : LukDeltaFormula V) : LukDeltaDeriv Γ (β.delta.neg.imp β.delta.neg.delta) := by
  have h3 : LukDeltaDeriv Γ (β.delta.delta.or β.delta.neg.delta) :=
    .mp (.nec (.ax (.delta1 β))) (.ax (.delta4 β.delta β.delta.neg))
  rw [LukDeltaFormula.or_def] at h3
  have he1 : LukDeltaDeriv Γ (β.delta.imp (β.delta.neg.imp β.delta.neg.delta)) :=
    .mp (.neg_imp_self β.delta β.delta.neg.delta) (.exchange β.delta.neg β.delta β.delta.neg.delta)
  have h6 : LukDeltaDeriv Γ (β.delta.neg.imp (β.delta.delta.imp β.delta.neg.delta)) :=
    .mp (LukDeltaDeriv.syllogism (.ax (.delta2 β.delta)) he1)
      (.exchange β.delta.delta β.delta.neg β.delta.neg.delta)
  exact .mp h3 (.mp h6 (.ax (.sf β.delta.neg (β.delta.delta.imp β.delta.neg.delta)
    β.delta.neg.delta)))

private lemma lukDelta_elim_list {V : Type*} (Γ : Set (LukDeltaFormula V)) (α : LukDeltaFormula V) :
    ∀ (S : List (LukDeltaFormula V)) (T₀ F₀ : Set (LukDeltaFormula V)),
      (∀ (T F : Set (LukDeltaFormula V)), (∀ x ∈ S, x ∈ T ∨ x ∈ F) →
        LukDeltaDeriv (Γ ∪ (T₀ ∪ T) ∪ ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) ''
          (F₀ ∪ F))) α) →
      LukDeltaDeriv (Γ ∪ T₀ ∪ ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' F₀)) α
  | [], T₀, F₀, h => by
    simpa only [Set.union_empty] using h ∅ ∅ fun _ hm ↦ by cases hm
  | β :: S', T₀, F₀, h => by
    have hT : LukDeltaDeriv (insert β (Γ ∪ T₀ ∪
        ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' F₀))) α := by
      have heq : insert β (Γ ∪ T₀ ∪ ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' F₀)) =
          Γ ∪ insert β T₀ ∪ ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' F₀) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
      rw [heq]
      refine lukDelta_elim_list Γ α S' (insert β T₀) F₀ fun T F hcov ↦ ?_
      have heq2 : Γ ∪ (insert β T₀ ∪ T) ∪
          ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' (F₀ ∪ F)) =
          Γ ∪ (T₀ ∪ insert β T) ∪
          ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' (F₀ ∪ F)) := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
      rw [heq2]
      refine h (insert β T) F fun x hx ↦ ?_
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl (Set.mem_insert _ _)
      · rcases hcov x hx' with ht | hf
        · exact Or.inl (Set.mem_insert_of_mem _ ht)
        · exact Or.inr hf
    have hF : LukDeltaDeriv (insert β.delta.neg (Γ ∪ T₀ ∪
        ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' F₀))) α := by
      have heq : insert β.delta.neg (Γ ∪ T₀ ∪
          ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' F₀)) =
          Γ ∪ T₀ ∪ ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' insert β F₀) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_image, Function.comp_apply]
        constructor
        · rintro (rfl | ((hΓ | hT0) | ⟨y, hy, rfl⟩))
          · exact Or.inr ⟨β, Or.inl rfl, rfl⟩
          · exact Or.inl (Or.inl hΓ)
          · exact Or.inl (Or.inr hT0)
          · exact Or.inr ⟨y, Or.inr hy, rfl⟩
        · rintro ((hΓ | hT0) | ⟨y, hyb | hy, rfl⟩)
          · exact Or.inr (Or.inl (Or.inl hΓ))
          · exact Or.inr (Or.inl (Or.inr hT0))
          · rw [hyb]; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      rw [heq]
      refine lukDelta_elim_list Γ α S' T₀ (insert β F₀) fun T F hcov ↦ ?_
      have heq2 : Γ ∪ (T₀ ∪ T) ∪
          ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' (insert β F₀ ∪ F)) =
          Γ ∪ (T₀ ∪ T) ∪
          ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' (F₀ ∪ insert β F)) := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro ((hΓ | hT0) | ⟨y, (hyb | hy) | hy, rfl⟩)
          · exact Or.inl (Or.inl hΓ)
          · exact Or.inl (Or.inr hT0)
          · rw [hyb]; exact Or.inr ⟨β, Or.inr (Or.inl rfl), rfl⟩
          · exact Or.inr ⟨y, Or.inl hy, rfl⟩
          · exact Or.inr ⟨y, Or.inr (Or.inr hy), rfl⟩
        · rintro ((hΓ | hT0) | ⟨y, hy | (hyb | hy), rfl⟩)
          · exact Or.inl (Or.inl hΓ)
          · exact Or.inl (Or.inr hT0)
          · exact Or.inr ⟨y, Or.inl (Or.inr hy), rfl⟩
          · rw [hyb]; exact Or.inr ⟨β, Or.inl (Or.inl rfl), rfl⟩
          · exact Or.inr ⟨y, Or.inr hy, rfl⟩
      rw [heq2]
      refine h T (insert β F) fun x hx ↦ ?_
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr (Set.mem_insert _ _)
      · rcases hcov x hx' with ht | hf
        · exact Or.inl ht
        · exact Or.inr (Set.mem_insert_of_mem _ hf)
    have h1 := (lukDeltaDeriv_insert_iff _ β α).mp hT
    have h2' := LukDeltaDeriv.syllogism (lukDelta_neg_delta_imp_delta_neg_delta β)
      ((lukDeltaDeriv_insert_iff _ β.delta.neg α).mp hF)
    exact .mp (.ax (.delta1 β)) (.mp h2' (.mp h1 (.join_elim β.delta β.delta.neg α)))

/-- **Finite Strong Standard Completeness (FSSC) of `Ł△`**: for any finite premise set
`Γ : Finset (LukDeltaFormula V)` and `α : LukDeltaFormula V`, `Γ ⊢_{Ł△} α ↔ Γ ⊨_{Ł△} α`. -/
theorem lukDeltaDeriv_finset_iff_semConseq {V : Type*} (Γ : Finset (LukDeltaFormula V))
    (α : LukDeltaFormula V) :
    LukDeltaDeriv (↑Γ : Set (LukDeltaFormula V)) α ↔
      LukDeltaSemConseq (↑Γ : Set (LukDeltaFormula V)) α := by
  classical
  refine ⟨fun h ↦ h.sound, fun hsem ↦ ?_⟩
  let D : List (LukDeltaFormula V) := (Γ.toList.flatMap deltaInners ++ deltaInners α).dedup
  have hpart := lukDelta_elim_list (↑Γ : Set (LukDeltaFormula V)) α D ∅ ∅ fun T F hcov ↦ ?_
  · simpa only [Set.union_empty, Set.image_empty] using hpart
  · let Tfin : Finset (LukDeltaFormula V) := D.toFinset.filter (fun β ↦ β ∈ T)
    let Ffin : Finset (LukDeltaFormula V) := D.toFinset \ Tfin
    have hTfin_sub : (↑Tfin : Set (LukDeltaFormula V)) ⊆ T := fun β hβ ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hβ)).2
    have hFfin_sub : (↑Ffin : Set (LukDeltaFormula V)) ⊆ F := fun β hβ ↦ by
      have hm := Finset.mem_sdiff.mp (Finset.mem_coe.mp hβ)
      rcases hcov β (List.mem_toFinset.mp hm.1) with hβT | hβF
      · exact False.elim (hm.2 (Finset.mem_filter.mpr ⟨hm.1, hβT⟩))
      · exact hβF
    let Γluk : Finset (LukFormula (V ⊕ LukDeltaFormula V)) :=
      Γ.image stripDelta ∪ Tfin.image stripDelta ∪
        Tfin.image (fun β ↦ LukFormula.var (.inr β)) ∪
        Ffin.image (fun β ↦ (LukFormula.var (.inr β)).neg)
    let ψluk : LukFormula (V ⊕ LukDeltaFormula V) :=
      foldOrLuk (Ffin.toList.map stripDelta) (stripDelta α)
    have hsem_luk : LukSemConseq (↑Γluk : Set (LukFormula (V ⊕ LukDeltaFormula V))) ψluk := by
      intro w hw; by_contra hnot
      have hlt := evalLuk_foldOrLuk_lt_one w (Ffin.toList.map stripDelta) (stripDelta α) hnot
      have hT_ok : ∀ β ∈ (↑Tfin : Set (LukDeltaFormula V)),
          evalLuk w (stripDelta β) = 1 ∧ w (.inr β) = 1 := fun β hβ ↦
        ⟨hw _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hβ)))))),
         hw _ (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hβ)))))⟩
      have hF_ok : ∀ β ∈ (↑Ffin : Set (LukDeltaFormula V)),
          evalLuk w (stripDelta β) ≠ 1 ∧ w (.inr β) = 0 := fun β hβ ↦
        ⟨hlt.2 (stripDelta β) (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_coe.mp hβ))),
         mvNeg_eq_one_iff.mp (hw _ (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hβ)))))⟩
      have hTF_D : ∀ β ∈ D, β ∈ (↑Tfin : Set (LukDeltaFormula V)) ∨
          β ∈ (↑Ffin : Set (LukDeltaFormula V)) := fun β hβ ↦ by
        by_cases hβT : β ∈ T
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hβ, hβT⟩))
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hβ,
            fun hmem ↦ hβT (Finset.mem_filter.mp hmem).2⟩))
      have heq_all := evalLukDelta_eq_evalLuk_stripDelta w hT_ok hF_ok hTF_D
      have hΓ_sat : ∀ γ ∈ (↑Γ : Set (LukDeltaFormula V)),
          evalLukDelta (fun v ↦ w (.inl v)) γ = 1 := fun γ hγ ↦ by
        rw [heq_all γ (fun x hx ↦ List.mem_dedup.mpr (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨γ, Finset.mem_toList.mpr (Finset.mem_coe.mp hγ), hx⟩)))]
        exact hw _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hγ))))))
      have hα_sat := hsem (fun v ↦ w (.inl v)) hΓ_sat
      rw [heq_all α (fun x hx ↦ List.mem_dedup.mpr (List.mem_append_right _ hx))] at hα_sat
      exact hlt.1 hα_sat
    have hder_luk := (lukDeriv_finset_iff_semConseq Γluk ψluk).mpr hsem_luk
    have hder_unstrip : LukDeltaDeriv (↑Γ ∪ (∅ ∪ T) ∪
        ((LukDeltaFormula.neg ∘ LukDeltaFormula.delta) '' (∅ ∪ F)))
        (foldOrDelta Ffin.toList α) := by
      rw [← unstripDelta_foldOrLuk Ffin.toList α]
      refine lukDeriv_subst_unstripDelta hder_luk fun γ hγ ↦ ?_
      simp only [Γluk, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe] at hγ
      rcases hγ with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
      · rw [unstripDelta_stripDelta]; exact .hyp (Or.inl (Or.inl ha))
      · rw [unstripDelta_stripDelta]; exact .hyp (Or.inl (Or.inr (Or.inr (hTfin_sub ha))))
      · exact .nec (.hyp (Or.inl (Or.inr (Or.inr (hTfin_sub ha)))))
      · exact .hyp (Or.inr ⟨a, Or.inr (hFfin_sub ha), rfl⟩)
    exact lukDelta_elim_or_delta Ffin.toList
      (fun β hβ ↦ .hyp (Or.inr ⟨β, Or.inr (hFfin_sub (Finset.mem_toList.mp hβ)), rfl⟩))
      (.nec hder_unstrip)

end LukDeltaCompleteness

/-! ### Section 3: NNF, Conflation Invariance, and FSSC of `Ł²` and `Ł²_{(1,1)^↑}` -/

section Luk2Completeness

namespace Luk2Formula

mutual
/-- Positive `¬`-negation normal form `φ⁺` of `φ : Luk2Formula V` (pushing `¬` to variables). -/
def nnfPos {V : Type*} : Luk2Formula V → Luk2Formula V
  | .var v => .var v | .imp α β => .imp (nnfPos α) (nnfPos β)
  | .sim α => .sim (nnfPos α) | .delta α => .delta (nnfPos α) | .neg α => nnfNeg α

/-- Negative `¬`-negation normal form `φ⁻` of `φ : Luk2Formula V` equivalent to `¬φ`. -/
def nnfNeg {V : Type*} : Luk2Formula V → Luk2Formula V
  | .var v => .neg (.var v) | .imp α β => .sim (.imp (.sim (nnfNeg α)) (.sim (nnfNeg β)))
  | .sim α => .sim (nnfNeg α) | .delta α => .sim (.delta (.sim (nnfNeg α))) | .neg α => nnfPos α
end

end Luk2Formula

private def Luk2Equiv1 {V : Type*} (a b : Luk2Formula V) : Prop :=
  Luk2OneDeriv ∅ (a.imp b) ∧ Luk2OneDeriv ∅ (b.imp a)

private lemma luk2OneDeriv_lift_luk {V : Type*} {k : ℕ} (σ : Fin k → Luk2Formula V)
    {φ : LukFormula (Fin k)} (h : LukSemConseq ∅ φ) :
    Luk2OneDeriv ∅ (substDeltaToLuk2 σ (substLukToDelta LukDeltaFormula.var φ)) :=
  (((lukDeriv_finset_iff_semConseq ∅ φ).mpr (by simpa using h)).subst_toLukDelta _
    fun _ hm ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hm))).subst_toLuk2One σ
      fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

private lemma luk2Equiv1_refl {V : Type*} (a : Luk2Formula V) : Luk2Equiv1 a a := by
  have h := luk2OneDeriv_lift_luk (fun _ : Fin 1 ↦ a) (φ := (LukFormula.var 0).imp (.var 0))
    fun v _ ↦ by simp only [evalLuk_imp, evalLuk_var, mvImp_eq_one_iff_le, le_refl]
  exact ⟨h, h⟩

private lemma luk2Equiv1_symm {V : Type*} {a b : Luk2Formula V} (h : Luk2Equiv1 a b) :
    Luk2Equiv1 b a := ⟨h.2, h.1⟩

private lemma luk2Equiv1_trans {V : Type*} {a b c : Luk2Formula V}
    (h₁ : Luk2Equiv1 a b) (h₂ : Luk2Equiv1 b c) : Luk2Equiv1 a c :=
  ⟨.mp h₂.1 (.mp h₁.1 (.ax (.sf a b c))), .mp h₁.2 (.mp h₂.2 (.ax (.sf c b a)))⟩

private lemma luk2Equiv1_imp {V : Type*} {a₁ a₂ b₁ b₂ : Luk2Formula V}
    (ha : Luk2Equiv1 a₁ a₂) (hb : Luk2Equiv1 b₁ b₂) : Luk2Equiv1 (a₁.imp b₁) (a₂.imp b₂) := by
  have hstep : ∀ {x₁ x₂ y₁ y₂ : Luk2Formula V}, Luk2OneDeriv ∅ (x₂.imp x₁) →
      Luk2OneDeriv ∅ (y₁.imp y₂) → Luk2OneDeriv ∅ ((x₁.imp y₁).imp (x₂.imp y₂)) := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hp := luk2OneDeriv_lift_luk
      (fun i : Fin 3 ↦ match i with | 0 => y₁ | 1 => y₂ | 2 => x₂)
      (φ := ((LukFormula.var 0).imp (.var 1)).imp
        (((LukFormula.var 2).imp (.var 0)).imp ((LukFormula.var 2).imp (.var 1))))
      fun v _ ↦ (LukDeriv.pref (.var 0) (.var 1) (.var 2)).sound v
        fun _ hm ↦ False.elim (Set.notMem_empty _ hm)
    exact .mp (.mp hy hp) (.mp (.mp hx (.ax (.sf x₂ x₁ y₁))) (.ax (.sf _ _ _)))
  exact ⟨hstep ha.2 hb.1, hstep ha.1 hb.2⟩

private lemma luk2Equiv1_sim {V : Type*} {a b : Luk2Formula V} (h : Luk2Equiv1 a b) :
    Luk2Equiv1 a.sim b.sim := by
  have hstep : ∀ {x y : Luk2Formula V}, Luk2OneDeriv ∅ (x.imp y) →
      Luk2OneDeriv ∅ (y.sim.imp x.sim) := fun {x y} hxy ↦ by
    have hc := luk2OneDeriv_lift_luk (fun i : Fin 2 ↦ match i with | 0 => x | 1 => y)
      (φ := ((LukFormula.var 0).imp (.var 1)).imp
        ((LukFormula.var 1).neg.imp (LukFormula.var 0).neg))
      fun v _ ↦ by
        simp only [evalLuk_imp, evalLuk_neg, evalLuk_var, mvImp_eq_one_iff_le]
        rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvAdd_comm]
    exact .mp hxy hc
  exact ⟨hstep h.2, hstep h.1⟩

private lemma luk2Equiv1_delta {V : Type*} {a b : Luk2Formula V} (h : Luk2Equiv1 a b) :
    Luk2Equiv1 a.delta b.delta :=
  ⟨.mp (.nec h.1) (.ax (.delta5 a b)), .mp (.nec h.2) (.ax (.delta5 b a))⟩

private lemma luk2Equiv1_dnSim {V : Type*} (a : Luk2Formula V) : Luk2Equiv1 a a.sim.sim := by
  have h1 := luk2OneDeriv_lift_luk (fun _ : Fin 1 ↦ a)
    (φ := (LukFormula.var 0).imp (LukFormula.var 0).neg.neg)
    fun v _ ↦ by simp only [evalLuk_imp, evalLuk_neg, evalLuk_var, MVAlgebra.mvNeg_neg,
      mvImp_eq_one_iff_le, le_refl]
  have h2 := luk2OneDeriv_lift_luk (fun _ : Fin 1 ↦ a)
    (φ := (LukFormula.var 0).neg.neg.imp (LukFormula.var 0))
    fun v _ ↦ by simp only [evalLuk_imp, evalLuk_neg, evalLuk_var, MVAlgebra.mvNeg_neg,
      mvImp_eq_one_iff_le, le_refl]
  exact ⟨h1, h2⟩

private lemma luk2OneDeriv_nnf_equiv {V : Type*} (φ : Luk2Formula V) :
    Luk2Equiv1 φ φ.nnfPos ∧ Luk2Equiv1 φ.neg φ.nnfNeg := by
  induction φ with
  | var v => exact ⟨luk2Equiv1_refl (.var v), luk2Equiv1_refl (.neg (.var v))⟩
  | imp α β ih₁ ih₂ =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg]
    refine ⟨luk2Equiv1_imp ih₁.1 ih₂.1, ?_⟩
    have hdn := luk2Equiv1_dnSim (α.imp β).neg
    have hk : Luk2Equiv1 (α.imp β).neg.sim (α.neg.sim.imp β.neg.sim) :=
      ⟨.ax (.kSimNeg_rl α β), .ax (.kSimNeg_lr α β)⟩
    exact luk2Equiv1_trans hdn (luk2Equiv1_sim (luk2Equiv1_trans hk
      (luk2Equiv1_imp (luk2Equiv1_sim ih₁.2) (luk2Equiv1_sim ih₂.2))))
  | sim α ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg]
    have hns : Luk2Equiv1 α.sim.neg α.neg.sim := ⟨.ax (.negSim_lr α), .ax (.negSim_rl α)⟩
    exact ⟨luk2Equiv1_sim ih.1, luk2Equiv1_trans hns (luk2Equiv1_sim ih.2)⟩
  | delta α ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg]
    have hnd : Luk2Equiv1 α.delta.neg α.neg.sim.delta.sim :=
      ⟨.ax (.negDelta_lr α), .ax (.negDelta_rl α)⟩
    exact ⟨luk2Equiv1_delta ih.1,
      luk2Equiv1_trans hnd (luk2Equiv1_sim (luk2Equiv1_delta (luk2Equiv1_sim ih.2)))⟩
  | neg α ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg]
    exact ⟨ih.2, luk2Equiv1_trans ⟨.ax (.dnNeg_lr α), .ax (.dnNeg_rl α)⟩ ih.1⟩

/-- Conflation involution `σ(x₁, x₂) = (1 - x₂, 1 - x₁)` on
`ProductBilattice unitInterval unitInterval`. -/
def conflationMap (x : ProductBilattice unitInterval unitInterval) :
    ProductBilattice unitInterval unitInterval :=
  ⟨MVAlgebra.mvNeg x.snd, MVAlgebra.mvNeg x.fst⟩

lemma conflationMap_def (x : ProductBilattice unitInterval unitInterval) :
    conflationMap x = ⟨MVAlgebra.mvNeg x.snd, MVAlgebra.mvNeg x.fst⟩ := rfl

@[simp, grind =] lemma conflationMap_fst (x : ProductBilattice unitInterval unitInterval) :
    (conflationMap x).fst = MVAlgebra.mvNeg x.snd := rfl

@[simp, grind =] lemma conflationMap_snd (x : ProductBilattice unitInterval unitInterval) :
    (conflationMap x).snd = MVAlgebra.mvNeg x.fst := rfl

@[simp, grind =] lemma conflationMap_conflationMap
    (x : ProductBilattice unitInterval unitInterval) :
    conflationMap (conflationMap x) = x := by ext <;> simp [MVAlgebra.mvNeg_neg]

@[simp, grind =] lemma conflationMap_top :
    conflationMap (⊤ : ProductBilattice unitInterval unitInterval) = ⊤ := by ext <;> simp

/-- **Conflation automorphism invariance** for `evalLuk2`:
`evalLuk2 (conflationMap ∘ v) φ = conflationMap (evalLuk2 v φ)`. -/
theorem evalLuk2_conflationMap {V : Type*}
    (v : V → ProductBilattice unitInterval unitInterval) (φ : Luk2Formula V) :
    evalLuk2 (conflationMap ∘ v) φ = conflationMap (evalLuk2 v φ) := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ =>
    simp only [evalLuk2_imp, ih₁, ih₂, conflationMap_def]
    ext <;> dsimp only
    · rw [MVAlgebra.mvNeg_mvSub, MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg,
        MVAlgebra.mvAdd_comm]
    · rw [MVAlgebra.mvNeg_mvImp, MVAlgebra.mvSub_def, MVAlgebra.mvSub_def, MVAlgebra.mvNeg_neg,
        MVAlgebra.mvMul_comm]
  | sim _ ih => simp only [evalLuk2_sim, ih]; ext <;> simp
  | delta _ ih => simp only [evalLuk2_delta, ih]; ext <;> simp [MVAlgebra.mvNeg_neg]
  | neg _ ih => simp only [evalLuk2_neg, ih]; ext <;> simp

private def luk2ToDelta {V : Type*} : Luk2Formula V → LukDeltaFormula (V ⊕ V)
  | .var v => .var (.inl v)
  | .neg (.var v) => .var (.inr v)
  | .imp α β => .imp (luk2ToDelta α) (luk2ToDelta β)
  | .sim α => .neg (luk2ToDelta α)
  | .delta α => .delta (luk2ToDelta α)
  | .neg α => luk2ToDelta α

private def deltaToLuk2 {V : Type*} : LukDeltaFormula (V ⊕ V) → Luk2Formula V
  | .var (.inl v) => .var v
  | .var (.inr v) => .neg (.var v)
  | .imp α β => .imp (deltaToLuk2 α) (deltaToLuk2 β)
  | .neg α => .sim (deltaToLuk2 α)
  | .delta α => .delta (deltaToLuk2 α)

private lemma deltaToLuk2_luk2ToDelta_nnf {V : Type*} (φ : Luk2Formula V) :
    deltaToLuk2 (luk2ToDelta φ.nnfPos) = φ.nnfPos ∧
      deltaToLuk2 (luk2ToDelta φ.nnfNeg) = φ.nnfNeg := by
  induction φ with
  | var _ => exact ⟨rfl, rfl⟩
  | imp _ _ ih₁ ih₂ =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg, luk2ToDelta, deltaToLuk2,
      ih₁.1, ih₂.1, ih₁.2, ih₂.2, and_self]
  | sim _ ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg, luk2ToDelta, deltaToLuk2, ih.1, ih.2,
      and_self]
  | delta _ ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg, luk2ToDelta, deltaToLuk2, ih.1, ih.2,
      and_self]
  | neg _ ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg]; exact ⟨ih.2, ih.1⟩

private lemma evalLukDelta_luk2ToDelta_nnf {V : Type*} (w : V ⊕ V → unitInterval)
    (φ : Luk2Formula V) :
    let v : V → ProductBilattice unitInterval unitInterval := fun p ↦ ⟨w (.inl p), w (.inr p)⟩
    evalLukDelta w (luk2ToDelta φ.nnfPos) = (evalLuk2 v φ).fst ∧
      evalLukDelta w (luk2ToDelta φ.nnfNeg) = (evalLuk2 v φ).snd := by
  intro v
  induction φ with
  | var _ => exact ⟨rfl, rfl⟩
  | imp α β ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [Luk2Formula.nnfPos, luk2ToDelta, evalLukDelta_imp, ih₁.1, ih₂.1, evalLuk2_imp]
    · simp only [Luk2Formula.nnfNeg, luk2ToDelta, evalLukDelta_neg, evalLukDelta_imp, ih₁.2, ih₂.2,
        evalLuk2_imp]
      rw [MVAlgebra.mvNeg_mvImp, MVAlgebra.mvSub_mvNeg]
  | sim _ ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg, luk2ToDelta, evalLukDelta_neg,
      ih.1, ih.2, evalLuk2_sim, and_self]
  | delta _ ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg, luk2ToDelta, evalLukDelta_delta,
      evalLukDelta_neg, ih.1, ih.2, evalLuk2_delta, and_self]
  | neg _ ih =>
    simp only [Luk2Formula.nnfPos, Luk2Formula.nnfNeg, evalLuk2_neg]; exact ⟨ih.2, ih.1⟩

private lemma lukDeltaDeriv_toLuk2One {V : Type*} {Γ₀ : Set (LukDeltaFormula (V ⊕ V))}
    {Γ : Set (Luk2Formula V)} {ψ : LukDeltaFormula (V ⊕ V)} (h : LukDeltaDeriv Γ₀ ψ)
    (hΓ : ∀ γ ∈ Γ₀, Luk2OneDeriv Γ (deltaToLuk2 γ)) : Luk2OneDeriv Γ (deltaToLuk2 ψ) := by
  let σ : V ⊕ V → Luk2Formula V | .inl v => .var v | .inr v => .neg (.var v)
  have heq : ∀ α, substDeltaToLuk2 σ α = deltaToLuk2 α := fun α ↦ by
    induction α with
    | var x => cases x <;> rfl
    | imp _ _ ih₁ ih₂ => exact congrArg₂ Luk2Formula.imp ih₁ ih₂
    | neg _ ih => exact congrArg Luk2Formula.sim ih
    | delta _ ih => exact congrArg Luk2Formula.delta ih
  rw [← heq ψ]; exact h.subst_toLuk2One σ fun γ hγ ↦ by rw [heq]; exact hΓ γ hγ

/-- **Finite Strong Standard Completeness (FSSC) of `Ł²_{(1,1)^↑}(→, △)`**:
`Γ ⊢_{Ł²_{(1,1)^↑}} α ↔ Γ ⊨_{Ł²_{(1,1)^↑}} α`. -/
theorem luk2OneDeriv_finset_iff_semConseq {V : Type*} (Γ : Finset (Luk2Formula V))
    (α : Luk2Formula V) :
    Luk2OneDeriv (↑Γ : Set (Luk2Formula V)) α ↔
      Luk2OneSemConseq (↑Γ : Set (Luk2Formula V)) α := by
  classical
  refine ⟨fun h ↦ h.sound, fun hsem ↦ ?_⟩
  let Γ' : Finset (LukDeltaFormula (V ⊕ V)) := Γ.image (fun γ ↦ luk2ToDelta γ.nnfPos)
  let α' : LukDeltaFormula (V ⊕ V) := luk2ToDelta α.nnfPos
  have hsem' : LukDeltaSemConseq (↑Γ' : Set (LukDeltaFormula (V ⊕ V))) α' := by
    intro w hw
    let v : V → ProductBilattice unitInterval unitInterval := fun p ↦ ⟨w (.inl p), w (.inr p)⟩
    have hv : ∀ γ ∈ (↑Γ : Set (Luk2Formula V)), (evalLuk2 v γ).fst = 1 := fun γ hγ ↦ by
      rw [← (evalLukDelta_luk2ToDelta_nnf w γ).1]
      exact hw _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hγ)))
    rw [show evalLukDelta w α' = (evalLuk2 v α).fst from (evalLukDelta_luk2ToDelta_nnf w α).1]
    exact hsem v hv
  have hder' := (lukDeltaDeriv_finset_iff_semConseq Γ' α').mpr hsem'
  have hder2 : Luk2OneDeriv (↑Γ : Set (Luk2Formula V)) α.nnfPos := by
    rw [← (deltaToLuk2_luk2ToDelta_nnf α).1]
    refine lukDeltaDeriv_toLuk2One hder' fun δ hδ ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hδ) with ⟨γ, hγ, rfl⟩
    rw [(deltaToLuk2_luk2ToDelta_nnf γ).1]
    exact .mp (.hyp hγ) ((luk2OneDeriv_nnf_equiv γ).1.1.mono (Set.empty_subset _))
  exact .mp hder2 ((luk2OneDeriv_nnf_equiv α).1.2.mono (Set.empty_subset _))

private lemma lukDeltaDeriv_toLuk2 {V : Type*} {Γ₀ : Set (LukDeltaFormula (V ⊕ V))}
    {Γ : Set (Luk2Formula V)} {ψ : LukDeltaFormula (V ⊕ V)} (h : LukDeltaDeriv Γ₀ ψ)
    (hΓ : ∀ γ ∈ Γ₀, Luk2Deriv Γ (deltaToLuk2 γ)) : Luk2Deriv Γ (deltaToLuk2 ψ) := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | @ax φ hax =>
    let σ : V ⊕ V → Luk2Formula V | .inl v => .var v | .inr v => .neg (.var v)
    have heq : ∀ α, substDeltaToLuk2 σ α = deltaToLuk2 α := fun α ↦ by
      induction α with
      | var x => cases x <;> rfl
      | imp _ _ ih₁ ih₂ => exact congrArg₂ Luk2Formula.imp ih₁ ih₂
      | neg _ ih => exact congrArg Luk2Formula.sim ih
      | delta _ ih => exact congrArg Luk2Formula.delta ih
    rw [← heq φ]
    exact (LukDeltaDeriv.subst_toLuk2One σ
      (LukDeltaDeriv.ax (Γ := (∅ : Set (LukDeltaFormula (V ⊕ V)))) hax)
      fun _ hm ↦ False.elim (Set.notMem_empty _ hm)).toLuk2Deriv
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- **Finite Strong Standard Completeness (FSSC) of `Ł²`**:
`Γ ⊢_{Ł²} α ↔ Γ ⊨_{Ł²} α`. -/
theorem luk2Deriv_finset_iff_semConseq {V : Type*} (Γ : Finset (Luk2Formula V))
    (α : Luk2Formula V) :
    Luk2Deriv (↑Γ : Set (Luk2Formula V)) α ↔ Luk2SemConseq (↑Γ : Set (Luk2Formula V)) α := by
  classical
  refine ⟨fun h ↦ h.sound, fun hsem ↦ ?_⟩
  let Γ' : Finset (LukDeltaFormula (V ⊕ V)) :=
    Γ.image (fun γ ↦ luk2ToDelta γ.nnfPos) ∪ Γ.image (fun γ ↦ .neg (luk2ToDelta γ.nnfNeg))
  let α' : LukDeltaFormula (V ⊕ V) := luk2ToDelta α.nnfPos
  have hsem' : LukDeltaSemConseq (↑Γ' : Set (LukDeltaFormula (V ⊕ V))) α' := by
    intro w hw
    let v : V → ProductBilattice unitInterval unitInterval := fun p ↦ ⟨w (.inl p), w (.inr p)⟩
    have hv : ∀ γ ∈ (↑Γ : Set (Luk2Formula V)), evalLuk2 v γ = ⊤ := fun γ hγ ↦ by
      have h1 : evalLukDelta w (luk2ToDelta γ.nnfPos) = 1 :=
        hw _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hγ)))
      have h2 : evalLukDelta w (.neg (luk2ToDelta γ.nnfNeg)) = 1 :=
        hw _ (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ)))
      rw [(evalLukDelta_luk2ToDelta_nnf w γ).1] at h1
      rw [evalLukDelta_neg, (evalLukDelta_luk2ToDelta_nnf w γ).2] at h2
      exact ProductBilattice.ext h1 (mvNeg_eq_one_iff.mp h2)
    rw [(evalLukDelta_luk2ToDelta_nnf w α).1]
    exact congrArg ProductBilattice.fst (hsem v hv)
  have hder' := (lukDeltaDeriv_finset_iff_semConseq Γ' α').mpr hsem'
  have hder2 : Luk2Deriv (↑Γ : Set (Luk2Formula V)) α.nnfPos := by
    rw [← (deltaToLuk2_luk2ToDelta_nnf α).1]
    refine lukDeltaDeriv_toLuk2 hder' fun δ hδ ↦ ?_
    simp only [Γ', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hδ
    rcases hδ with ⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩
    · rw [(deltaToLuk2_luk2ToDelta_nnf γ).1]
      exact .mp (.hyp hγ) ((luk2OneDeriv_nnf_equiv γ).1.1.toLuk2Deriv.mono (Set.empty_subset _))
    · simp only [deltaToLuk2, (deltaToLuk2_luk2ToDelta_nnf γ).2]
      have hconf : Luk2Deriv (↑Γ : Set (Luk2Formula V)) γ.neg.sim := .conf (.hyp hγ)
      have hsim : Luk2OneDeriv ∅ (γ.neg.sim.imp γ.nnfNeg.sim) :=
        (luk2Equiv1_sim (luk2OneDeriv_nnf_equiv γ).2).1
      exact Luk2Deriv.mp hconf (hsim.toLuk2Deriv.mono (Set.empty_subset _))
  exact .mp hder2 ((luk2OneDeriv_nnf_equiv α).1.2.toLuk2Deriv.mono (Set.empty_subset _))

/-- Theorem equivalence: `Ł²` and `Ł²_{(1,1)^↑}(→, △)` have the exact same validities
from `∅` (by conflation automorphism invariance `evalLuk2_conflationMap`). -/
theorem luk2Deriv_empty_iff_luk2OneDeriv_empty {V : Type*} (α : Luk2Formula V) :
    Luk2Deriv ∅ α ↔ Luk2OneDeriv ∅ α := by
  have h0 : (∅ : Set (Luk2Formula V)) = (↑(∅ : Finset (Luk2Formula V)) : Set (Luk2Formula V)) :=
    Finset.coe_empty.symm
  rw [h0, luk2Deriv_finset_iff_semConseq, luk2OneDeriv_finset_iff_semConseq]
  refine ⟨fun h v _ ↦ congrArg ProductBilattice.fst
      (h v fun _ hm ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hm))),
    fun h v _ ↦ ?_⟩
  have h1 : (evalLuk2 v α).fst = 1 :=
    h v fun _ hm ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hm))
  have h2' : (evalLuk2 (conflationMap ∘ v) α).fst = 1 :=
    h (conflationMap ∘ v) fun _ hm ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hm))
  rw [evalLuk2_conflationMap, conflationMap_fst] at h2'
  exact ProductBilattice.ext h1 (mvNeg_eq_one_iff.mp h2')

/-- Separation witness: `{x} ⊢_{Ł²} ~¬x`, whereas `{x} ⊬_{Ł²_{(1,1)^↑}} ~¬x`. -/
theorem not_luk2OneDeriv_var_conflation (x : ℕ) :
    Luk2Deriv {Luk2Formula.var x} (Luk2Formula.var x).conflation ∧
      ¬ Luk2OneDeriv {Luk2Formula.var x} (Luk2Formula.var x).conflation := by
  refine ⟨.conf (.hyp (Set.mem_singleton _)), fun h ↦ ?_⟩
  have hs := h.sound (fun _ ↦ ⟨1, 1⟩) fun γ hγ ↦ by
    rcases Set.mem_singleton_iff.mp hγ with rfl; rfl
  simp only [evalLuk2_conflation, evalLuk2_var, mvNeg_one_unitInterval] at hs
  exact zero_ne_one (congrArg Subtype.val hs)

end Luk2Completeness

/-! ### Section 4: NNF and Finite Strong Standard Completeness of `NŁ` -/

section NLukCompleteness

namespace NLukFormula

mutual
/-- Positive normal form `φ⁺` of `φ : NLukFormula V` in the `{→△, ~}`-fragment over literals. -/
def nnfPos {V : Type*} : NLukFormula V → NLukFormula V
  | .var v => .var v
  | .and α β => ((nnfPos α).wimp (nnfPos β)).mul (nnfPos α)
  | .wimp α β => .wimp (nnfPos α) (nnfPos β)
  | .sim α => .sim (nnfPos α)
  | .neg α => nnfNeg α

/-- Negative normal form `φ⁻` of `φ : NLukFormula V` in `{→△, ~}` over literals. -/
def nnfNeg {V : Type*} : NLukFormula V → NLukFormula V
  | .var v => .neg (.var v)
  | .and α β => ((nnfNeg α).wimp (nnfNeg β)).wimp (nnfNeg β)
  | .wimp α β => (nnfPos α).mul (nnfNeg β)
  | .sim α => nnfPos α
  | .neg α => nnfPos α
end

end NLukFormula

private def NLukEquiv {V : Type*} (a b : NLukFormula V) : Prop :=
  NLukDeriv ∅ (a.wimp b) ∧ NLukDeriv ∅ (b.wimp a)

private lemma nlukDeriv_lift_luk {V : Type*} {k : ℕ} (σ : Fin k → NLukFormula V)
    {φ : LukFormula (Fin k)} (h : LukSemConseq ∅ φ) :
    NLukDeriv ∅ (substLukToNLuk σ φ) :=
  ((lukDeriv_finset_iff_semConseq ∅ φ).mpr (by simpa using h)).subst_toNLuk σ
    fun _ hm ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hm))

private lemma nlukEquiv_refl {V : Type*} (a : NLukFormula V) : NLukEquiv a a := by
  have h := nlukDeriv_lift_luk (fun _ : Fin 1 ↦ a) (φ := (LukFormula.var 0).imp (.var 0))
    fun v _ ↦ by simp only [evalLuk_imp, evalLuk_var, mvImp_eq_one_iff_le, le_refl]
  exact ⟨h, h⟩

private lemma nlukEquiv_trans {V : Type*} {a b c : NLukFormula V}
    (h₁ : NLukEquiv a b) (h₂ : NLukEquiv b c) : NLukEquiv a c :=
  ⟨.mp h₂.1 (.mp h₁.1 (.ax (.sf a b c))), .mp h₁.2 (.mp h₂.2 (.ax (.sf c b a)))⟩

private lemma nlukEquiv_wimp {V : Type*} {a₁ a₂ b₁ b₂ : NLukFormula V}
    (ha : NLukEquiv a₁ a₂) (hb : NLukEquiv b₁ b₂) : NLukEquiv (a₁.wimp b₁) (a₂.wimp b₂) := by
  have hstep : ∀ {x₁ x₂ y₁ y₂ : NLukFormula V}, NLukDeriv ∅ (x₂.wimp x₁) →
      NLukDeriv ∅ (y₁.wimp y₂) → NLukDeriv ∅ ((x₁.wimp y₁).wimp (x₂.wimp y₂)) := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hp := nlukDeriv_lift_luk
      (fun i : Fin 3 ↦ match i with | 0 => y₁ | 1 => y₂ | 2 => x₂)
      (φ := ((LukFormula.var 0).imp (.var 1)).imp
        (((LukFormula.var 2).imp (.var 0)).imp ((LukFormula.var 2).imp (.var 1))))
      fun v _ ↦ (LukDeriv.pref (.var 0) (.var 1) (.var 2)).sound v
        fun _ hm ↦ False.elim (Set.notMem_empty _ hm)
    exact .mp (.mp hy hp) (.mp (.mp hx (.ax (.sf x₂ x₁ y₁))) (.ax (.sf _ _ _)))
  exact ⟨hstep ha.2 hb.1, hstep ha.1 hb.2⟩

private lemma nlukEquiv_sim {V : Type*} {a b : NLukFormula V} (h : NLukEquiv a b) :
    NLukEquiv a.sim b.sim := by
  have hstep : ∀ {x y : NLukFormula V}, NLukDeriv ∅ (x.wimp y) →
      NLukDeriv ∅ (y.sim.wimp x.sim) := fun {x y} hxy ↦ by
    have hc := nlukDeriv_lift_luk (fun i : Fin 2 ↦ match i with | 0 => x | 1 => y)
      (φ := ((LukFormula.var 0).imp (.var 1)).imp
        ((LukFormula.var 1).neg.imp (LukFormula.var 0).neg))
      fun v _ ↦ by
        simp only [evalLuk_imp, evalLuk_neg, evalLuk_var, mvImp_eq_one_iff_le]
        rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvAdd_comm]
    exact .mp hxy hc
  exact ⟨hstep h.2, hstep h.1⟩

private lemma nlukEquiv_mul {V : Type*} {a₁ a₂ b₁ b₂ : NLukFormula V}
    (ha : NLukEquiv a₁ a₂) (hb : NLukEquiv b₁ b₂) : NLukEquiv (a₁.mul b₁) (a₂.mul b₂) :=
  nlukEquiv_sim (nlukEquiv_wimp ha (nlukEquiv_sim hb))

private lemma nlukDeriv_nnf_equiv {V : Type*} (φ : NLukFormula V) :
    NLukEquiv φ φ.nnfPos ∧ NLukEquiv φ.neg φ.nnfNeg := by
  induction φ with
  | var v => exact ⟨nlukEquiv_refl (.var v), nlukEquiv_refl (.neg (.var v))⟩
  | and α β ih₁ ih₂ =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg]
    refine ⟨nlukEquiv_trans ⟨.ax (.and_lr α β), .ax (.and_rl α β)⟩
      (nlukEquiv_mul (nlukEquiv_wimp ih₁.1 ih₂.1) ih₁.1), ?_⟩
    have hna : NLukEquiv (α.and β).neg (α.neg.or β.neg) :=
      ⟨.ax (.negAnd_lr α β), .ax (.negAnd_rl α β)⟩
    have hor : NLukEquiv (α.neg.or β.neg) ((α.neg.wimp β.neg).wimp β.neg) :=
      ⟨.ax (.or_rl α.neg β.neg), .ax (.or_lr α.neg β.neg)⟩
    exact nlukEquiv_trans hna
      (nlukEquiv_trans hor (nlukEquiv_wimp (nlukEquiv_wimp ih₁.2 ih₂.2) ih₂.2))
  | wimp α β ih₁ ih₂ =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg]
    exact ⟨nlukEquiv_wimp ih₁.1 ih₂.1,
      nlukEquiv_trans ⟨.ax (.negWimp_lr α β), .ax (.negWimp_rl α β)⟩ (nlukEquiv_mul ih₁.1 ih₂.2)⟩
  | sim α ih =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg]
    exact ⟨nlukEquiv_sim ih.1, nlukEquiv_trans ⟨.ax (.negSim_lr α), .ax (.negSim_rl α)⟩ ih.1⟩
  | neg α ih =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg]
    exact ⟨ih.2, nlukEquiv_trans ⟨.ax (.dnNeg_lr α), .ax (.dnNeg_rl α)⟩ ih.1⟩

private def nlukToLuk {V : Type*} : NLukFormula V → LukFormula (V ⊕ V)
  | .var v => .var (.inl v)
  | .neg (.var v) => .var (.inr v)
  | .wimp α β => .imp (nlukToLuk α) (nlukToLuk β)
  | .sim α => .neg (nlukToLuk α)
  | .and α _ => nlukToLuk α
  | .neg α => nlukToLuk α

private def lukToNLuk {V : Type*} : LukFormula (V ⊕ V) → NLukFormula V
  | .var (.inl v) => .var v
  | .var (.inr v) => .neg (.var v)
  | .imp α β => .wimp (lukToNLuk α) (lukToNLuk β)
  | .neg α => .sim (lukToNLuk α)

private lemma lukToNLuk_nlukToLuk_nnf {V : Type*} (φ : NLukFormula V) :
    lukToNLuk (nlukToLuk φ.nnfPos) = φ.nnfPos ∧ lukToNLuk (nlukToLuk φ.nnfNeg) = φ.nnfNeg := by
  induction φ with
  | var _ => exact ⟨rfl, rfl⟩
  | and _ _ ih₁ ih₂ =>
    exact ⟨by simp only [NLukFormula.nnfPos, NLukFormula.mul_def, nlukToLuk, lukToNLuk,
        ih₁.1, ih₂.1],
      by simp only [NLukFormula.nnfNeg, nlukToLuk, lukToNLuk, ih₁.2, ih₂.2]⟩
  | wimp _ _ ih₁ ih₂ =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg, NLukFormula.mul_def, nlukToLuk, lukToNLuk,
      ih₁.1, ih₂.1, ih₂.2, and_self]
  | sim _ ih =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg, nlukToLuk, lukToNLuk, ih.1, and_self]
  | neg _ ih =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg]; exact ⟨ih.2, ih.1⟩

private lemma evalLuk_nlukToLuk_nnf {V : Type*} (w : V ⊕ V → unitInterval) (φ : NLukFormula V) :
    let v : V → ProductBilattice unitInterval unitInterval := fun p ↦ ⟨w (.inl p), w (.inr p)⟩
    evalLuk w (nlukToLuk φ.nnfPos) = (evalNLuk v φ).fst ∧
      evalLuk w (nlukToLuk φ.nnfNeg) = (evalNLuk v φ).snd := by
  intro v
  induction φ with
  | var _ => exact ⟨rfl, rfl⟩
  | and α β ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [NLukFormula.nnfPos, NLukFormula.mul_def, nlukToLuk, evalLuk_neg, evalLuk_imp,
        ih₁.1, ih₂.1, evalNLuk_and, ProductBilattice.fst_inf]
      rw [MVAlgebra.mvImp_def, ← MVAlgebra.mvMul_def, MVAlgebra.mvMul_comm,
        ← MVAlgebra.mvInf_eq_mvMul_mvImp, mvInf_eq_inf_unitInterval]
    · simp only [NLukFormula.nnfNeg, nlukToLuk, evalLuk_imp, ih₁.2, ih₂.2, evalNLuk_and,
        ProductBilattice.snd_inf]
      rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, ← MVAlgebra.mvSup_def,
        mvSup_eq_sup_unitInterval]
  | wimp α β ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [NLukFormula.nnfPos, nlukToLuk, evalLuk_imp, ih₁.1, ih₂.1, evalNLuk_wimp]
    · simp only [NLukFormula.nnfNeg, NLukFormula.mul_def, nlukToLuk, evalLuk_neg, evalLuk_imp,
        ih₁.1, ih₂.2, evalNLuk_wimp]
      rw [MVAlgebra.mvImp_def, ← MVAlgebra.mvMul_def]
  | sim α ih =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg, nlukToLuk, evalLuk_neg, ih.1, evalNLuk_sim,
      and_self]
  | neg α ih =>
    simp only [NLukFormula.nnfPos, NLukFormula.nnfNeg, evalNLuk_neg]; exact ⟨ih.2, ih.1⟩

private lemma lukDeriv_toNLuk {V : Type*} {Γ₀ : Set (LukFormula (V ⊕ V))}
    {Γ : Set (NLukFormula V)} {ψ : LukFormula (V ⊕ V)} (h : LukDeriv Γ₀ ψ)
    (hΓ : ∀ γ ∈ Γ₀, NLukDeriv Γ (lukToNLuk γ)) : NLukDeriv Γ (lukToNLuk ψ) := by
  let σ : V ⊕ V → NLukFormula V | .inl v => .var v | .inr v => .neg (.var v)
  have heq : ∀ α, substLukToNLuk σ α = lukToNLuk α := fun α ↦ by
    induction α with
    | var x => cases x <;> rfl
    | imp _ _ ih₁ ih₂ => exact congrArg₂ NLukFormula.wimp ih₁ ih₂
    | neg _ ih => exact congrArg NLukFormula.sim ih
  rw [← heq ψ]; exact h.subst_toNLuk σ fun γ hγ ↦ by rw [heq]; exact hΓ γ hγ

/-- **Finite Strong Standard Completeness (FSSC) of `NŁ`**:
`Γ ⊢_{NŁ} α ↔ Γ ⊨_{NŁ} α`. -/
theorem nlukDeriv_finset_iff_semConseq {V : Type*} (Γ : Finset (NLukFormula V))
    (α : NLukFormula V) :
    NLukDeriv (↑Γ : Set (NLukFormula V)) α ↔ NLukSemConseq (↑Γ : Set (NLukFormula V)) α := by
  classical
  refine ⟨fun h ↦ h.sound, fun hsem ↦ ?_⟩
  let Γ' : Finset (LukFormula (V ⊕ V)) := Γ.image (fun γ ↦ nlukToLuk γ.nnfPos)
  let α' : LukFormula (V ⊕ V) := nlukToLuk α.nnfPos
  have hsem' : LukSemConseq (↑Γ' : Set (LukFormula (V ⊕ V))) α' := by
    intro w hw
    let v : V → ProductBilattice unitInterval unitInterval := fun p ↦ ⟨w (.inl p), w (.inr p)⟩
    have hv : ∀ γ ∈ (↑Γ : Set (NLukFormula V)), (evalNLuk v γ).fst = 1 := fun γ hγ ↦ by
      rw [← (evalLuk_nlukToLuk_nnf w γ).1]
      exact hw _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hγ)))
    rw [show evalLuk w α' = (evalNLuk v α).fst from (evalLuk_nlukToLuk_nnf w α).1]
    exact hsem v hv
  have hder' := (lukDeriv_finset_iff_semConseq Γ' α').mpr hsem'
  have hder2 : NLukDeriv (↑Γ : Set (NLukFormula V)) α.nnfPos := by
    rw [← (lukToNLuk_nlukToLuk_nnf α).1]
    refine lukDeriv_toNLuk hder' fun δ hδ ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hδ) with ⟨γ, hγ, rfl⟩
    rw [(lukToNLuk_nlukToLuk_nnf γ).1]
    exact .mp (.hyp hγ) ((nlukDeriv_nnf_equiv γ).1.1.mono (Set.empty_subset _))
  exact .mp hder2 ((nlukDeriv_nnf_equiv α).1.2.mono (Set.empty_subset _))

/-- Paraconsistency witness: `{x, ¬x} ⊬_{NŁ} y` when `x ≠ y`. -/
theorem not_nlukDeriv_paraconsistent :
    ¬ NLukDeriv ({NLukFormula.var (0 : ℕ), (NLukFormula.var 0).neg} : Set (NLukFormula ℕ))
      (NLukFormula.var 1) := by
  intro h
  have hs := h.sound (fun i ↦ if i = 0 then ⟨1, 1⟩ else ⟨0, 1⟩) fun γ hγ ↦ by
    rcases hγ with rfl | rfl <;> rfl
  exact zero_ne_one (congrArg Subtype.val hs)

/-- Failure of contraposition for weak implication in `NŁ`:
`{x →△ y} ⊬_{NŁ} ¬y →△ ¬x`. -/
theorem not_nlukDeriv_contrapose :
    ¬ NLukDeriv ({(NLukFormula.var (0 : ℕ)).wimp (.var 1)} : Set (NLukFormula ℕ))
      ((NLukFormula.var 1).neg.wimp (NLukFormula.var 0).neg) := by
  intro h
  have hs := h.sound (fun i ↦ if i = 0 then ⟨1, 0⟩ else ⟨1, 1⟩) fun γ hγ ↦ by
    rcases Set.mem_singleton_iff.mp hγ with rfl; simp [mvOne_eq_one_unitInterval]
  simp only [evalNLuk_wimp, evalNLuk_neg, evalNLuk_var, ite_true, one_ne_zero, ite_false] at hs
  rw [← mvOne_eq_one_unitInterval, ← mvZero_eq_zero_unitInterval, MVAlgebra.one_mvImp,
    mvZero_eq_zero_unitInterval, mvOne_eq_one_unitInterval] at hs
  exact zero_ne_one (congrArg Subtype.val hs)

end NLukCompleteness

end Lukasiewicz
