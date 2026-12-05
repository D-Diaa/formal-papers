module

public import PaperLib.Computability.Primrec.NormalForm
public import PaperLib.Logic.Arithmetic.ParsonsISigma1Ackermann.SystemT0Conservativity

import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.Logic.Arithmetic.ParsonsISigma1Ackermann.ArithmeticHierarchy
import PaperLib.Logic.Arithmetic.ParsonsISigma1Ackermann.DialecticaSystemT0
import PaperLib.ModelTheory.Decidability.ProofSystem
import PaperLib.ModelTheory.Arithmetic.GodelCoding
import PaperLib.ModelTheory.Arithmetic.PeanoTheory
import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring
import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
import PaperLib.ModelTheory.SequentialTheory.ExpCoding
import PaperLib.ModelTheory.SequentialTheory.Hierarchy
import PaperLib.ModelTheory.SequentialTheory.IDelta0Exp
import PaperLib.ModelTheory.SequentialTheory.ISigma1
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Semantics

/-!
# Parsons' Theorem for $\mathrm{I}\Sigma_1$ and Ackermann Separation from $\mathrm{I}\Sigma_2$

Combines the System $\mathsf{T}_0$ Dialectica interpretation (`DialecticaSystemT0`), Friedman's
$\Pi^0_2$-conservativity of $\mathrm{B}\Sigma_2$ (`SystemT0Conservativity`), and Ackermann–Péter
totality in $\mathrm{I}\Sigma_2$ (`ArithmeticHierarchy`) under standard Lean axioms to prove:
- `Logic.ParsonsGLDialectica.parsons_iSigma1_pi2_primitiveRecursive`: every $\Pi^0_2$ sentence
  provable in $\mathrm{I}\Sigma_1$ is witnessed by a primitive recursive System $\mathsf{T}_0$ term.
- `Logic.ParsonsGLDialectica.parsons_bSigma2_pi2_primitiveRecursive`: the corresponding primitive
  recursive witness extraction theorem for $\mathrm{B}\Sigma_2$.
- `Logic.ParsonsGLDialectica.ackermannFunction_outgrows_primrec_iSigma2`: the diagonal
  Ackermann–Péter function is provably total in $\mathrm{I}\Sigma_2$, eventually dominates every
  primitive recursive function, and is not provably total in $\mathrm{I}\Sigma_1$.
- `Logic.ParsonsGLDialectica.parsons_nonvacuity_succ_witness`: concrete non-vacuity witness.
-/

public section

namespace Logic.ParsonsGLDialectica

open FirstOrder Language Structure BoundedFormula FirstOrder.Arithmetic

private abbrev ATerm (k : ℕ) := Language.arithmetic.Term (Empty ⊕ Fin k)

private abbrev AForm (k : ℕ) := Language.arithmetic.BoundedFormula Empty k

private abbrev p2m {M : Type*} [Add M] [Mul M] (a b : M) : M := (a + b) * (a + b) + a

private abbrev p3m {M : Type*} [Add M] [Mul M] (a b v : M) : M := p2m a (p2m b v)

private lemma p3m_le {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] (a b v : M) : a ≤ p3m a b v ∧ b ≤ p3m a b v ∧ v ≤ p3m a b v := by
  have h1 := polyPairFormula_le ((realize_polyPairFormula_iff a (p2m b v) (p3m a b v)).mpr rfl)
  have h2 := polyPairFormula_le ((realize_polyPairFormula_iff b v (p2m b v)).mpr rfl)
  exact ⟨h1.1, h2.1.trans h1.2, h2.2.trans h1.2⟩

private lemma rsub {M : Type*} [Language.arithmetic.Structure M] {k m : ℕ} (φ : AForm k)
    (σ : Fin k → ATerm m) {xs : Fin m → M} {ys : Fin k → M}
    (h : ∀ i, (σ i).realize (Sum.elim Empty.elim xs) = ys i) :
    (φ.substBound σ).Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (funext h))

private lemma rvar {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (xs : Fin n → M)
    (i : Fin n) : Term.realize (Sum.elim Empty.elim xs) (&i : ATerm n) = xs i := rfl

private lemma rsub3 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (φ : AForm 3)
    (t₀ t₁ t₂ : ATerm n) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  rsub φ _ (fun k ↦ by fin_cases k <;> rfl)

private lemma d0_eq {k : ℕ} (a b : ATerm k) : (a =' b).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.equal a b).isOrderDelta0

private lemma d0_le {k : ℕ} (a b : ATerm k) : (a.le b).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.rel leSymb ![a, b]).isOrderDelta0

private lemma d0_lt {k : ℕ} (a b : ATerm k) : (a.lt b).IsOrderDelta0 :=
  (d0_le a b).inf (d0_le b a).not

private lemma realize_alls_iff {L : Language} {M : Type*} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), M ⊨ φ.alls ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    have he : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.alls, he]
    exact ⟨fun h xs ↦ by simpa [Subsingleton.elim xs default] using h, fun h ↦ h default⟩
  | k + 1, φ => by
    change M ⊨ (φ.all).alls ↔ _; rw [realize_alls_iff φ.all]
    exact ⟨fun h xs ↦ by simpa [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last k)),
      fun h xs a ↦ h (Fin.snoc xs a)⟩

section DialecticaParsons

private structure DDecWitness (k : ℕ) (θ : AForm k) where
  e : (Fin k → ℕ) → Bool
  p : (Fin k → ℕ) → (arithDialPos θ).eval
  nf : (Fin k → ℕ) → (dArrow (arithDialPos θ) (arithDialNeg θ)).eval
  he : IsT0Def (dFinCtx k) (.base .nat) (fun ρ ↦ b2n (e (dEnvToFin ρ)))
  hp : IsT0Def (dFinCtx k) (arithDialPos θ) (fun ρ ↦ p (dEnvToFin ρ))
  hn : IsT0Def (dFinCtx k) (dArrow (arithDialPos θ) (arithDialNeg θ)) (fun ρ ↦ nf (dEnvToFin ρ))
  hr : ∀ xs, e xs = true ↔ θ.Realize Empty.elim xs
  hm : ∀ xs, θ.Realize Empty.elim xs → ∀ y, arithDialMat θ xs (p xs) y = true
  hnm : ∀ xs, ¬ θ.Realize Empty.elim xs →
    ∀ x, arithDialMat θ xs x (dApply (arithDialPos θ) (arithDialNeg θ) (nf xs) x) = false

private noncomputable def dDec_falsum {k : ℕ} : DDecWitness k ⊥ :=
  ⟨fun _ ↦ false, fun _ ↦ (), fun _ ↦ dCurry .unit .unit fun _ ↦ (),
    isT0Def_const 0, trivial, trivial, fun _ ↦ ⟨Bool.noConfusion, False.elim⟩,
    fun _ h ↦ False.elim h, fun _ _ _ ↦ rfl⟩

private noncomputable def dDec_imp {k : ℕ} {φ ψ : AForm k} (h₁ : DDecWitness k φ)
    (h₂ : DDecWitness k ψ) : DDecWitness k (φ ⟹ ψ) :=
  ⟨fun xs ↦ !h₁.e xs || h₂.e xs,
    fun xs ↦ (dCurry _ _ fun _ ↦ h₂.p xs,
      dCurry (.prod (arithDialPos φ) (arithDialNeg ψ))
        (arithDialNeg φ) fun xw ↦ dApply (arithDialPos φ) (arithDialNeg φ) (h₁.nf xs) xw.1),
    fun xs ↦ dCurry (arithDialPos (φ ⟹ ψ)) (.prod (arithDialPos φ) (arithDialNeg ψ)) fun fn ↦
      (h₁.p xs, dApply (arithDialPos ψ) (arithDialNeg ψ) (h₂.nf xs) (dApply _ _ fn.1 (h₁.p xs))),
    isT0Def_bOr (isT0Def_bNot h₁.he) h₂.he,
    isT0Def_pair (isT0Def_dCurry (A := arithDialPos φ) (isT0Def_lift _ h₂.hp))
      (isT0Def_dCurry (A := .prod (arithDialPos φ) (arithDialNeg ψ)) (B := arithDialNeg φ)
        (isT0Def_dApply (isT0Def_lift _ h₁.hn)
          (isT0Def_fst (isT0Def_dVal (.prod (arithDialPos φ) (arithDialNeg ψ)) _)))),
    isT0Def_dCurry (A := arithDialPos (φ ⟹ ψ)) (B := .prod (arithDialPos φ) (arithDialNeg ψ))
      (isT0Def_pair (isT0Def_lift _ h₁.hp) (isT0Def_dApply (isT0Def_lift _ h₂.hn)
        (isT0Def_dApply (isT0Def_fst (isT0Def_dVal (arithDialPos (φ ⟹ ψ)) _))
          (isT0Def_lift _ h₁.hp)))),
    fun xs ↦ by simp [BoundedFormula.realize_imp, ← h₁.hr, ← h₂.hr, imp_iff_not_or],
    fun xs h ⟨x, w⟩ ↦ by
      simp only [arithDialMat_imp, dApply_dCurry, Bool.or_eq_true, Bool.not_eq_true']
      by_cases h1 : φ.Realize Empty.elim xs
      · exact Or.inr (h₂.hm xs (h h1) w)
      · exact Or.inl (h₁.hnm xs h1 x),
    fun xs h ⟨f, _⟩ ↦ by
      simp only [BoundedFormula.realize_imp, not_imp] at h
      simp only [arithDialMat_imp, dApply_dCurry, h₁.hm xs h.1, h₂.hnm xs h.2, Bool.not_true,
        Bool.false_or]⟩

private noncomputable def dDec_le {k : ℕ} (t₁ t₂ : ATerm k) : DDecWitness k (t₁.le t₂) :=
  ⟨fun xs ↦ decide (t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs)),
    fun _ ↦ (), fun _ ↦ dCurry .unit .unit fun _ ↦ (),
    isT0Def_le (isT0Def_term isT0Def_finVar t₁) (isT0Def_term isT0Def_finVar t₂),
    trivial, trivial,
    fun xs ↦ by rw [decide_eq_true_eq, Term.realize_le],
    fun xs h _ ↦ decide_eq_true (Term.realize_le.mp h),
    fun xs h _ ↦ decide_eq_false (fun hle ↦ h (Term.realize_le.mpr hle))⟩

private lemma mat_imp {k : ℕ} (φ ψ : AForm k) (xs : Fin k → ℕ) (p : (arithDialPos (φ ⟹ ψ)).eval)
    (a : (arithDialPos φ).eval) (b : (arithDialNeg ψ).eval) :
    arithDialMat (φ ⟹ ψ) xs p (a, b) =
      (!(arithDialMat φ xs a (dApply _ _ p.2 (a, b))) || arithDialMat ψ xs (dApply _ _ p.1 a) b) :=
        rfl

private lemma mat_all {k : ℕ} (φ : AForm (k + 1)) (xs : Fin k → ℕ) (p : (arithDialPos (∀' φ)).eval)
    (m : ℕ) (n : (arithDialNeg φ).eval) :
    arithDialMat (∀' φ) xs p (m, n) = arithDialMat φ (Fin.snoc xs m) (dApply _ _ p m) n := rfl

private theorem delta0_dialectica {k : ℕ} {θ : AForm k} (hθ : θ.IsOrderDelta0) :
    Nonempty (DDecWitness k θ) := by
  induction hθ with
  | falsum => exact ⟨dDec_falsum⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      exact ⟨⟨fun xs ↦ decide (t₁.realize (Sum.elim Empty.elim xs) =
        t₂.realize (Sum.elim Empty.elim xs)), fun _ ↦ (), fun _ ↦ dCurry .unit .unit fun _ ↦ (),
        isT0Def_eq (isT0Def_term isT0Def_finVar t₁) (isT0Def_term isT0Def_finVar t₂),
        trivial, trivial,
        fun xs ↦ by rw [decide_eq_true_eq, BoundedFormula.realize_bdEqual],
        fun xs h _ ↦ decide_eq_true ((BoundedFormula.realize_bdEqual ..).mp h),
        fun xs h _ ↦ decide_eq_false (fun heq ↦ h ((BoundedFormula.realize_bdEqual ..).mpr heq))⟩⟩
    | rel r ts =>
      rcases r with r | r
      · exact Empty.elim (nomatch r)
      · cases r
        have hts : ts = ![ts 0, ts 1] := by ext i; fin_cases i <;> rfl
        rw [hts]; exact ⟨dDec_le (ts 0) (ts 1)⟩
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨h₁⟩; rcases ih₂ with ⟨h₂⟩; exact ⟨dDec_imp h₁ h₂⟩
  | @bdAllLe n t ψ _ ih =>
    rcases ih with ⟨ih⟩
    let tv (xs : Fin n → ℕ) := t.realize (Sum.elim Empty.elim xs)
    let bad (xs : Fin n → ℕ) : ℕ → Bool := fun m ↦ !ih.e (Fin.snoc xs m)
    let m0 (xs : Fin n → ℕ) : ℕ := boundedMin (bad xs) (tv xs)
    have hm0 : IsT0Def (dFinCtx n) (.base .nat) (fun ρ ↦ m0 (dEnvToFin ρ)) :=
      isT0Def_boundedMin (isT0Def_bNot (p := fun ρ ↦ ih.e (Fin.snoc (dEnvToFin (envTl ρ))
        (envHd ρ))) (isT0Def_of_eq ih.he fun | .cons _ _ => rfl))
        (isT0Def_term isT0Def_finVar t)
    have htl : ∀ xs m, (t.relabel (Sum.map id Fin.castSucc)).realize
        (Sum.elim Empty.elim (Fin.snoc xs m)) = tv xs := fun xs m ↦ by
      simp only [tv, Term.realize_relabel]
      exact congrArg (fun f ↦ Term.realize f t)
        (funext fun v ↦ by cases v with | inl e => exact Empty.elim e | inr i => simp)
    let Lf : AForm (n + 1) :=
      (Term.var (Sum.inr (Fin.last n))).le (t.relabel (Sum.map id Fin.castSucc))
    let pW (xs : Fin n → ℕ) : (arithDialPos (bdAllLe t ψ)).eval :=
      dCurry (.base .nat) (arithDialPos (Lf ⟹ ψ)) fun m ↦
        (dCurry (arithDialPos Lf) (arithDialPos ψ) fun _ ↦ ih.p (Fin.snoc xs m),
         dCurry (.prod (arithDialPos Lf) (arithDialNeg ψ)) (arithDialNeg Lf) fun _ ↦ ())
    let nfW (xs : Fin n →
      ℕ) : (dArrow (arithDialPos (bdAllLe t ψ)) (arithDialNeg (bdAllLe t ψ))).eval :=
      dCurry (arithDialPos (∀' (Lf ⟹ ψ))) (arithDialNeg (∀' (Lf ⟹ ψ))) fun F ↦
        (m0 xs, ((), dApply (arithDialPos ψ) (arithDialNeg ψ) (ih.nf (Fin.snoc xs (m0 xs)))
          (dApply (arithDialPos Lf) (arithDialPos ψ)
            (dApply (.base .nat) (arithDialPos (Lf ⟹ ψ)) F (m0 xs)).1 ())))
    exact ⟨⟨fun xs ↦ ih.e (Fin.snoc xs (m0 xs)), pW, nfW,
      isT0Def_of_eq (isT0Def_dFinApp (f := fun xs ↦ b2n (ih.e xs)) ih.he
        (isT0Def_snoc isT0Def_finVar hm0)) fun _ ↦ rfl,
      isT0Def_dCurry (A := .base .nat) (isT0Def_pair (isT0Def_dCurry (A := arithDialPos Lf)
        (isT0Def_dFinApp ih.hp (isT0Def_snoc (fun i ↦ isT0Def_lift _ (isT0Def_lift _
          (isT0Def_finVar i))) (isT0Def_lift _ (isT0Def_dVal (.base .nat) _))))) trivial),
      isT0Def_dCurry (A := arithDialPos (∀' (Lf ⟹ ψ))) (B := arithDialNeg (∀' (Lf ⟹ ψ)))
        (isT0Def_pair (isT0Def_lift _ hm0) (isT0Def_pair trivial (isT0Def_dApply
          (isT0Def_dFinApp ih.hn (isT0Def_snoc (fun i ↦ isT0Def_lift _ (isT0Def_finVar i))
            (isT0Def_lift _ hm0)))
          (isT0Def_dApply (isT0Def_fst (isT0Def_dApply (isT0Def_dVal (arithDialPos (∀' (Lf ⟹ ψ))) _)
            (isT0Def_lift _ hm0))) trivial)))),
      fun xs ↦ by
        rw [realize_bdAllLe]; refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
        · by_contra hnm
          have hbad := (boundedMin_spec (bad xs) (tv xs) ⟨m, hm, by
            simp [bad, (ih.hr _).not.mpr hnm]⟩).1
          simp only [bad, Bool.not_eq_true'] at hbad
          exact Bool.false_ne_true (hbad.symm.trans h)
        · by_cases hlt : m0 xs ≤ tv xs
          · exact (ih.hr _).mpr (h (m0 xs) hlt)
          · exact absurd (boundedMin_le (bad xs) (tv xs)) hlt,
      fun xs h ⟨m, fst, w⟩ ↦ by
        have hm1 : arithDialMat (∀' (Lf ⟹ ψ)) xs (pW xs) (m, (fst, w)) =
            (!(arithDialMat Lf (Fin.snoc xs m) fst (dApply _ _ (dApply _ _ (pW xs) m).2 (fst,
              w))) ||
             arithDialMat ψ (Fin.snoc xs m) (dApply _ _ (dApply _ _ (pW xs) m).1 fst) w) :=
          (mat_all (Lf ⟹ ψ) xs (pW xs) m (fst, w)).trans
            (mat_imp Lf ψ (Fin.snoc xs m) (dApply _ _ (pW xs) m) fst w)
        change arithDialMat (∀' (Lf ⟹ ψ)) xs (pW xs) (m, (fst, w)) = true
        rw [hm1]
        have hp1 : dApply (.base .nat) (arithDialPos (Lf ⟹ ψ)) (pW xs) m =
            (dCurry (arithDialPos Lf) (arithDialPos ψ) fun _ ↦ ih.p (Fin.snoc xs m),
             dCurry (.prod (arithDialPos Lf) (arithDialNeg ψ)) (arithDialNeg Lf) fun _ ↦ ()) :=
          dApply_dCurry _ _ _ _
        rw [hp1, dApply_dCurry]
        simp only [Bool.or_eq_true, Bool.not_eq_true']
        by_cases hm : m ≤ tv xs
        · exact Or.inr (ih.hm (Fin.snoc xs m) (realize_bdAllLe.mp h m hm) w)
        · left; change decide ((Term.var (Sum.inr (Fin.last n))).realize
            (Sum.elim Empty.elim (Fin.snoc xs m)) ≤
            (t.relabel (Sum.map id Fin.castSucc)).realize
              (Sum.elim Empty.elim (Fin.snoc xs m))) = false
          rw [htl, show (Term.var (Sum.inr (Fin.last n)) : ATerm (n + 1)).realize
            (Sum.elim Empty.elim (Fin.snoc xs m)) = m from (by simp)]
          exact decide_eq_false hm,
      fun xs h F ↦ by
        rw [realize_bdAllLe] at h; push Not at h; obtain ⟨m, hm, hnm⟩ := h
        have hbad := (boundedMin_spec (bad xs) (tv xs) ⟨m, hm, by
          simp [bad, (ih.hr _).not.mpr hnm]⟩).1
        have hnm0 : ¬ ψ.Realize Empty.elim (Fin.snoc xs (m0 xs)) :=
          (ih.hr _).not.mp (by simpa [bad, m0] using hbad)
        have hle_true : arithDialMat Lf (Fin.snoc xs (m0 xs)) () () = true := by
          change decide ((Term.var (Sum.inr (Fin.last n))).realize
            (Sum.elim Empty.elim (Fin.snoc xs (m0 xs))) ≤
            (t.relabel (Sum.map id Fin.castSucc)).realize
              (Sum.elim Empty.elim (Fin.snoc xs (m0 xs)))) = true
          rw [htl, show (Term.var (Sum.inr (Fin.last n)) : ATerm (n + 1)).realize
            (Sum.elim Empty.elim (Fin.snoc xs (m0 xs))) = m0 xs from (by simp)]
          exact decide_eq_true (boundedMin_le _ _)
        let F' : (arithDialPos (∀' (Lf ⟹ ψ))).eval := F
        let Fm : (arithDialPos (Lf ⟹ ψ)).eval :=
          dApply (.base .nat) (arithDialPos (Lf ⟹ ψ)) F' (m0 xs)
        let w0 : (arithDialNeg ψ).eval :=
          dApply (arithDialPos ψ) (arithDialNeg ψ) (ih.nf (Fin.snoc xs (m0 xs)))
          (dApply (arithDialPos Lf) (arithDialPos ψ) Fm.1 ())
        have hnf : dApply (arithDialPos (∀' (Lf ⟹ ψ))) (arithDialNeg (∀' (Lf ⟹ ψ))) (nfW xs) F' =
            (m0 xs, ((), w0)) := dApply_dCurry _ _ _ _
        have hstep : arithDialMat (∀' (Lf ⟹ ψ)) xs F' (m0 xs, ((), w0)) =
            (!arithDialMat Lf (Fin.snoc xs (m0 xs)) () () ||
              arithDialMat ψ (Fin.snoc xs (m0 xs))
                (dApply (arithDialPos Lf) (arithDialPos ψ) Fm.1 ()) w0) :=
          (mat_all (Lf ⟹ ψ) xs F' (m0 xs) ((), w0)).trans
            (mat_imp Lf ψ (Fin.snoc xs (m0 xs)) Fm () w0)
        have hEq : arithDialMat (∀' (Lf ⟹ ψ)) xs F'
            (dApply (arithDialPos (∀' (Lf ⟹ ψ))) (arithDialNeg (∀' (Lf ⟹ ψ))) (nfW xs) F') =
            arithDialMat (∀' (Lf ⟹ ψ)) xs F' (m0 xs, ((), w0)) := congrArg _ hnf
        refine hEq.trans (hstep.trans ?_)
        rw [hle_true, Bool.not_true, Bool.false_or]
        exact ih.hnm (Fin.snoc xs (m0 xs)) hnm0 _⟩⟩
  | @bdExLe n t ψ _ ih =>
    rcases ih with ⟨ih⟩; rw [bdExLe_def]
    let Lf := (Term.var (Sum.inr (Fin.last n))).le (t.relabel (Sum.map id Fin.castSucc))
    let χ : AForm (n + 1) := Lf ⊓ ψ
    let dχ : DDecWitness (n + 1) χ :=
      dDec_imp (dDec_imp (dDec_le (Term.var (Sum.inr (Fin.last n)))
        (t.relabel (Sum.map id Fin.castSucc))) (dDec_imp ih dDec_falsum)) dDec_falsum
    let tv (xs : Fin n → ℕ) := t.realize (Sum.elim Empty.elim xs)
    let m0 (xs : Fin n → ℕ) : ℕ := boundedMin (fun m ↦ dχ.e (Fin.snoc xs m)) (tv xs)
    have hm0 : IsT0Def (dFinCtx n) (.base .nat) (fun ρ ↦ m0 (dEnvToFin ρ)) :=
      isT0Def_boundedMin (isT0Def_of_eq dχ.he fun | .cons _ _ => rfl)
        (isT0Def_term isT0Def_finVar t)
    have htl : ∀ xs m, (t.relabel (Sum.map id Fin.castSucc)).realize
        (Sum.elim Empty.elim (Fin.snoc xs m)) = tv xs := fun xs m ↦ by
      simp only [tv, Term.realize_relabel]
      exact congrArg (fun f ↦ Term.realize f t)
        (funext fun v ↦ by cases v with | inl e => exact Empty.elim e | inr i => simp)
    have hχ_le : ∀ xs m, χ.Realize Empty.elim (Fin.snoc xs m) → m ≤ tv xs := fun xs m hm ↦ by
      simp only [χ, Lf, BoundedFormula.realize_inf, Term.realize_le, htl] at hm
      simpa [Fin.snoc_last] using hm.1
    let hall : DDecWitness n (∀' ∼χ) :=
      ⟨fun xs ↦ !dχ.e (Fin.snoc xs (m0 xs)),
        fun xs ↦ dCurry (.base .nat)
          (arithDialPos (∼χ)) fun m ↦ (dCurry (arithDialPos χ) .unit fun _ ↦ (),
          dCurry (.prod (arithDialPos χ) .unit) (arithDialNeg χ) fun xw ↦
            dApply (arithDialPos χ) (arithDialNeg χ) (dχ.nf (Fin.snoc xs m)) xw.1),
        fun xs ↦ dCurry (arithDialPos (∀' ∼χ)) (arithDialNeg (∀' ∼χ)) fun _ ↦
          (m0 xs, (dχ.p (Fin.snoc xs (m0 xs)), ())),
        isT0Def_bNot (p := fun ρ ↦ dχ.e (Fin.snoc (dEnvToFin ρ) (m0 (dEnvToFin ρ))))
          (isT0Def_of_eq (isT0Def_dFinApp (f := fun xs ↦ b2n (dχ.e xs)) dχ.he
            (isT0Def_snoc isT0Def_finVar hm0)) fun _ ↦ rfl),
        isT0Def_dCurry (A := .base .nat) (isT0Def_pair trivial
          (isT0Def_dCurry (A := .prod (arithDialPos χ) .unit) (B := arithDialNeg χ)
            (isT0Def_dApply (isT0Def_dFinApp dχ.hn (isT0Def_snoc (fun i ↦ isT0Def_lift _
              (isT0Def_lift _ (isT0Def_finVar i))) (isT0Def_lift _ (isT0Def_dVal (.base .nat) _))))
              (isT0Def_fst (isT0Def_dVal (.prod (arithDialPos χ) .unit) _))))),
        isT0Def_dCurry (A := arithDialPos (∀' ∼χ)) (B := arithDialNeg (∀' ∼χ))
          (isT0Def_pair (isT0Def_lift _ hm0) (isT0Def_pair
            (isT0Def_dFinApp dχ.hp (isT0Def_snoc (fun i ↦ isT0Def_lift _ (isT0Def_finVar i))
              (isT0Def_lift _ hm0))) trivial)),
        fun xs ↦ by
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, Bool.not_eq_true']
          refine ⟨fun h m hm ↦ ?_,
            fun hall ↦ Bool.eq_false_iff.mpr ((dχ.hr _).not.mpr (hall (m0 xs)))⟩
          have hok := (boundedMin_spec (fun m ↦ dχ.e (Fin.snoc xs m)) (tv xs) ⟨m, hχ_le xs m hm,
            (dχ.hr _).mpr hm⟩).1
          exact Bool.false_ne_true (h.symm.trans hok),
        fun xs h ⟨m, x, _⟩ ↦ by
          simp only [arithDialMat_all, arithDialMat_not, dApply_dCurry,
            Bool.not_eq_true']
          exact dχ.hnm (Fin.snoc xs m) (BoundedFormula.realize_all.mp h m) x,
        fun xs h _ ↦ by
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, not_forall,
            not_not] at h
          obtain ⟨m, hm⟩ := h
          have hm0_ok : χ.Realize Empty.elim (Fin.snoc xs (m0 xs)) :=
            (dχ.hr _).mp (boundedMin_spec (fun m ↦ dχ.e (Fin.snoc xs m)) (tv xs)
              ⟨m, hχ_le xs m hm, (dχ.hr _).mpr hm⟩).1
          simp only [arithDialMat_all, arithDialMat_not, dApply_dCurry]
          rw [dχ.hm _ hm0_ok]; rfl⟩
    exact ⟨dDec_imp hall dDec_falsum⟩

private def truePi1Theory : Language.arithmetic.Theory :=
  { σ | ∃ (k : ℕ) (θ : AForm k), θ.IsOrderDelta0 ∧ σ = θ.alls ∧ ℕ ⊨ σ }

private def prenexIndSentence {k : ℕ} (θ : AForm (k + 2)) : Language.arithmetic.Sentence :=
  (substLastZero (∃' θ) ⟹ (∀' ((∃' θ) ⟹ substLastSucc (∃' θ))) ⟹ ∀' (∃' θ)).alls

private def prenexSigma1Ind : Language.arithmetic.Theory :=
  { σ | ∃ (k : ℕ) (θ : AForm (k + 2)), θ.IsOrderDelta0 ∧ σ = prenexIndSentence θ }

private lemma dValid_alls {k : ℕ} {φ : AForm k} (h : ArithDValid φ) : ArithDValid φ.alls := by
  induction k with | zero => exact h | succ _ ih => exact ih (arithDValid_gen h)

private lemma dValid_truePi1 {σ : Language.arithmetic.Sentence} (hσ : σ ∈ truePi1Theory)
    : ArithDValid σ := by
  obtain ⟨k, θ, hθ, rfl, hnat⟩ := hσ
  obtain ⟨dθ⟩ := delta0_dialectica hθ
  refine dValid_alls ⟨dθ.p, dθ.hp, fun xs y ↦ ?_⟩
  exact dθ.hm xs (by have hr := BoundedFormula.realize_alls.mp hnat xs; convert hr) y

private noncomputable def p1Fneg {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (x : ℕ) : (arithDialPos (∀' ∼θ)).eval :=
  dCurry (.base .nat) (arithDialPos (∼θ)) fun y ↦ (dCurry (arithDialPos θ) .unit fun _ ↦ (),
    dCurry (.prod (arithDialPos θ) .unit) (arithDialNeg θ) fun aw ↦
      dApply (arithDialPos θ) (arithDialNeg θ) (dθ.nf (Fin.snoc (Fin.snoc u x) y)) aw.1)

private noncomputable def p1MkW {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (x y : ℕ) : (arithDialPos (∃' θ)).eval :=
  (dCurry (arithDialPos (∀' ∼θ)) .unit fun _ ↦ (),
   dCurry (.prod (arithDialPos (∀' ∼θ)) .unit) (arithDialNeg (∀' ∼θ)) fun _ ↦
     (y, (dθ.p (Fin.snoc (Fin.snoc u x) y), ())))

private noncomputable def p1ExtN {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (x : ℕ) (p : (arithDialPos (∃' θ)).eval) : ℕ :=
  (dApply (.prod (arithDialPos (∀' ∼θ)) .unit) (arithDialNeg (∀' ∼θ)) p.2 (p1Fneg θ dθ u x, ())).1

private lemma isT0Def_p1Fneg {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    {Γ} {u : T0Env Γ → (Fin k → ℕ)} {x : T0Env Γ → ℕ}
    (hu : ∀ i, IsT0Def Γ (.base .nat) (fun ρ ↦ u ρ i)) (hx : IsT0Def Γ (.base .nat) x) :
    IsT0Def Γ (arithDialPos (∀' ∼θ)) (fun ρ ↦ p1Fneg θ dθ (u ρ) (x ρ)) := by
  refine isT0Def_dCurry (A := .base .nat) (isT0Def_pair trivial
    (isT0Def_dCurry (A := .prod (arithDialPos θ) .unit) (B := arithDialNeg θ) ?_))
  have hxs := isT0Def_snoc (isT0Def_snoc (fun i ↦ isT0Def_lift _ (isT0Def_lift _ (hu i)))
    (isT0Def_lift _ (isT0Def_lift _ hx)))
    (isT0Def_lift (.prod (arithDialPos θ) .unit) (isT0Def_dVal (.base .nat) Γ))
  exact isT0Def_of_eq (isT0Def_dApply (isT0Def_dFinApp dθ.hn hxs)
    (isT0Def_fst (isT0Def_dVal (.prod (arithDialPos θ) .unit) _))) fun ρ ↦ rfl

private lemma isT0Def_p1MkW {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    {Γ} {u : T0Env Γ → (Fin k → ℕ)} {x y : T0Env Γ → ℕ}
    (hu : ∀ i, IsT0Def Γ (.base .nat) (fun ρ ↦ u ρ i)) (hx : IsT0Def Γ (.base .nat) x)
    (hy : IsT0Def Γ (.base .nat) y) :
    IsT0Def Γ (arithDialPos (∃' θ)) (fun ρ ↦ p1MkW θ dθ (u ρ) (x ρ) (y ρ)) :=
  isT0Def_pair trivial (isT0Def_dCurry (A := .prod (arithDialPos (∀' ∼θ)) .unit) (B :=
    arithDialNeg (∀' ∼θ))
    (isT0Def_pair (isT0Def_lift _ hy) (isT0Def_pair
      (isT0Def_dFinApp dθ.hp (isT0Def_snoc (isT0Def_snoc
        (fun i ↦ isT0Def_lift _ (hu i)) (isT0Def_lift _ hx)) (isT0Def_lift _ hy))) trivial)))

private lemma isT0Def_p1ExtN {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    {Γ} {u : T0Env Γ → (Fin k → ℕ)} {x : T0Env Γ → ℕ} {p : T0Env Γ → (arithDialPos (∃' θ)).eval}
    (hu : ∀ i, IsT0Def Γ (.base .nat) (fun ρ ↦ u ρ i)) (hx : IsT0Def Γ (.base .nat) x)
    (hp : IsT0Def Γ (arithDialPos (∃' θ)) p) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ p1ExtN θ dθ (u ρ) (x ρ) (p ρ)) :=
  isT0Def_fst (isT0Def_dApply (isT0Def_snd hp) (isT0Def_pair (isT0Def_p1Fneg θ dθ hu hx) trivial))

private noncomputable def p1NextPos {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ)
    (S : (arithDialPos (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))))).eval) (x y : ℕ) :
    (arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1)))))).eval :=
  dApply _ _ (dApply _ _ S x).1 (p1MkW θ dθ u x y)

private noncomputable def p1YRec {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (p₀ : (arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &i)
      (0 : ATerm k)))).eval)
    (S : (arithDialPos (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))))).eval) : ℕ → ℕ :=
  let hps0 := arithDialPos_substBound (∃' θ) (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
  let hpsS := arithDialPos_substBound (∃' θ) (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))
  Nat.rec (p1ExtN θ dθ u 0 (cast (congrArg DType.eval hps0.1) p₀)) fun x ih ↦
    p1ExtN θ dθ u (x + 1) (cast (congrArg DType.eval hpsS.1) (p1NextPos θ dθ u S x ih))

private lemma p1YRec_succ {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (p₀ : (arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &i)
      (0 : ATerm k)))).eval)
    (S : (arithDialPos (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))))).eval) (x : ℕ) :
    p1YRec θ dθ u p₀ S (x + 1) = p1ExtN θ dθ u (x + 1)
      (cast (congrArg DType.eval (arithDialPos_substBound (∃' θ) (Fin.snoc (fun i : Fin k ↦
        &(Fin.castSucc i)) (&(Fin.last k) + (1 : ATerm (k + 1))))).1)
        (p1NextPos θ dθ u S x (p1YRec θ dθ u p₀ S x))) := rfl

private lemma isT0Def_p1YRec {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ) :
    let P₀ := arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)))
    let S_ty := arithDialPos (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc
      (fun i : Fin k ↦ &(Fin.castSucc i)) (&(Fin.last k) + (1 : ATerm (k + 1))))))
    IsT0Def (dCtxApp S_ty (dCtxApp P₀ (dFinCtx k))) (.base (.arrow .nat .nat))
      (fun ρ ↦ dCurry (.base .nat) (.base .nat) fun n ↦
        p1YRec θ dθ (dEnvToFin (dSplitRest P₀ (dSplitRest S_ty ρ)))
          (dSplitVal P₀ (dSplitRest S_ty ρ)) (dSplitVal S_ty ρ) n) := by
  intro P₀ S_ty
  have hps0 := arithDialPos_substBound (∃' θ) (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
  have hpsS := arithDialPos_substBound (∃' θ) (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))
  refine isT0Def_dCurry (A := .base .nat) (B := .base .nat)
    (isT0Def_rec0Nat ?_ ?_ (isT0Def_dVal (.base .nat) _))
  · exact isT0Def_p1ExtN θ dθ
      (fun i ↦ isT0Def_lift _ (isT0Def_lift _ (isT0Def_lift _ (isT0Def_finVar i))))
      (isT0Def_const 0)
      (isT0Def_cast hps0.1 (isT0Def_lift _ (isT0Def_lift _ (isT0Def_dVal P₀ _))))
  · let Γ₁ := dCtxApp S_ty (dCtxApp P₀ (dFinCtx k))
    have hΓu : ∀ i, IsT0Def (.nat :: .nat :: .nat :: Γ₁) (.base .nat)
        (fun ρ ↦ dEnvToFin (dSplitRest P₀ (dSplitRest S_ty (envTl (envTl (envTl ρ))))) i) :=
      fun i ↦ isT0Def_of_eq (isT0Def_weaken (σ := .nat) (isT0Def_weaken (σ := .nat)
        (isT0Def_weaken (σ := .nat) (isT0Def_lift S_ty (isT0Def_lift P₀ (isT0Def_finVar i))))))
        fun | .cons _ (.cons _ (.cons _ _)) => rfl
    have hkx : IsT0Def (.nat :: .nat :: .nat :: Γ₁) (.base .nat)
        (fun ρ ↦ envHd (envTl ρ) + 1) :=
      isT0Def_succ ⟨.var (.vs .vz), fun | .cons _ (.cons _ _) => rfl⟩
    have hS : IsT0Def (.nat :: .nat :: .nat :: Γ₁) S_ty
        (fun ρ ↦ dSplitVal S_ty (envTl (envTl (envTl ρ)))) :=
      isT0Def_of_eq (isT0Def_weaken (σ := .nat) (isT0Def_weaken (σ := .nat)
        (isT0Def_weaken (σ := .nat) (isT0Def_dVal S_ty (dCtxApp P₀ (dFinCtx k))))))
        fun | .cons _ (.cons _ (.cons _ _)) => rfl
    have hk : IsT0Def (.nat :: .nat :: .nat :: Γ₁) (.base .nat) (fun ρ ↦ envHd (envTl ρ)) :=
      ⟨.var (.vs .vz), fun | .cons _ (.cons _ _) => rfl⟩
    have hih : IsT0Def (.nat :: .nat :: .nat :: Γ₁) (.base .nat) (fun ρ ↦ envHd ρ) :=
      ⟨.var .vz, fun | .cons _ _ => rfl⟩
    exact isT0Def_p1ExtN θ dθ hΓu hkx (isT0Def_cast hpsS.1
      (isT0Def_dApply (isT0Def_fst (isT0Def_dApply hS hk)) (isT0Def_p1MkW θ dθ hΓu hk hih)))

private noncomputable def p1XBad {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ)
    (p₀ : (arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)))).eval)
    (S : (arithDialPos (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))))).eval)
    (n : ℕ) : ℕ :=
  boundedMin (fun x ↦ !dθ.e (Fin.snoc (Fin.snoc u (x + 1)) (p1YRec θ dθ u p₀ S (x + 1)))) n

private noncomputable def p1W {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) :
    (arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)) ⟹
      (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
        (&(Fin.last k) + (1 : ATerm (k + 1)))))) ⟹ ∀' (∃' θ))).eval :=
  let φ : AForm (k + 1) := ∃' θ
  let P₀ := arithDialPos (φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)))
  let S_ty := arithDialPos (∀' (φ ⟹ φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))))
  let hps0 := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
  let hpsS := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))
  (dCurry P₀ _ fun p₀ ↦
    (dCurry S_ty _ fun S ↦
        dCurry (.base .nat) (arithDialPos φ) fun n ↦ p1MkW θ dθ u n (p1YRec θ dθ u p₀ S n),
     dCurry (.prod S_ty (arithDialNeg (∀' φ))) _ fun q ↦
       let xb := p1XBad θ dθ u p₀ q.1 q.2.1
       (xb, (p1MkW θ dθ u xb (p1YRec θ dθ u p₀ q.1 xb),
         cast (congrArg DType.eval hpsS.2.symm) (p1Fneg θ dθ u (xb + 1), ())))),
    dCurry _ _ fun _ ↦ cast (congrArg DType.eval hps0.2.symm) (p1Fneg θ dθ u 0, ()))

private lemma isT0Def_p1W {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ) :
    IsT0Def (dFinCtx k) _ (fun ρ ↦ p1W θ dθ (dEnvToFin ρ)) := by
  let φ : AForm (k + 1) := ∃' θ
  let P₀ := arithDialPos (φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)))
  let S_ty := arithDialPos (∀' (φ ⟹ φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))))
  have hps0 := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
  have hpsS := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))
  have hyRec_def := isT0Def_p1YRec θ dθ
  refine isT0Def_pair (isT0Def_dCurry (A := P₀) (isT0Def_pair
    (isT0Def_dCurry (A := S_ty) (isT0Def_dCurry (A := .base .nat) ?_))
    (isT0Def_dCurry (A := .prod S_ty (arithDialNeg (∀' φ))) ?_)))
    (isT0Def_dCurry (A := .prod P₀ _) ?_)
  · refine isT0Def_p1MkW θ dθ
      (fun i ↦ isT0Def_lift _ (isT0Def_lift _ (isT0Def_lift _ (isT0Def_finVar i))))
      (isT0Def_dVal (.base .nat) _) ?_
    exact isT0Def_dApply (A := .base .nat) (B := .base .nat)
      (isT0Def_lift (.base .nat) hyRec_def) (isT0Def_dVal (.base .nat) _)
  · let Γp := dCtxApp (.prod S_ty (arithDialNeg (∀' φ))) (dCtxApp P₀ (dFinCtx k))
    have hΓu : ∀ i, IsT0Def Γp (.base .nat)
        (fun ρ ↦ dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) ρ)) i) :=
      fun i ↦ isT0Def_lift _ (isT0Def_lift _ (isT0Def_finVar i))
    have hv := isT0Def_dVal (.prod S_ty (arithDialNeg (∀' φ))) (dCtxApp P₀ (dFinCtx k))
    have hyRec' : IsT0Def (.nat :: Γp) (.base (.arrow .nat .nat))
        (fun ρ ↦ dCurry (.base .nat) (.base .nat) fun n ↦ p1YRec θ dθ
          (dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ))))
          (dSplitVal P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ)))
          (dSplitVal S_ty (dSplitRest (arithDialNeg (∀' φ)) (envTl ρ))) n) :=
      isT0Def_of_eq (isT0Def_weaken (isT0Def_lift (arithDialNeg (∀' φ)) hyRec_def))
        fun | .cons _ _ => rfl
    have hyx : IsT0Def (.nat :: Γp) (.base .nat) (fun ρ ↦ p1YRec θ dθ
          (dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ))))
          (dSplitVal P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ)))
          (dSplitVal S_ty (dSplitRest (arithDialNeg (∀' φ)) (envTl ρ))) (envHd ρ + 1)) :=
      isT0Def_dApplyBase (A := .base .nat) (τ := .nat) hyRec'
        (isT0Def_succ ⟨.var .vz, fun | .cons _ _ => rfl⟩)
    have he_xb := isT0Def_bNot
      (p := fun ρ ↦ dθ.e (Fin.snoc (Fin.snoc
        (dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ))))
        (envHd ρ + 1)) (p1YRec θ dθ
          (dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ))))
          (dSplitVal P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) (envTl ρ)))
          (dSplitVal S_ty (dSplitRest (arithDialNeg (∀' φ)) (envTl ρ))) (envHd ρ + 1))))
      (isT0Def_of_eq (isT0Def_dFinApp (Γ := .nat :: Γp)
        (f := fun xs ↦ b2n (dθ.e xs)) dθ.he
        (isT0Def_snoc (isT0Def_snoc (fun i ↦ isT0Def_weaken (hΓu i))
          (isT0Def_succ ⟨.var .vz, fun | .cons _ _ => rfl⟩)) hyx))
        fun | .cons _ _ => rfl)
    have hxb_def := isT0Def_boundedMin
      (p := fun ρ x ↦ !dθ.e (Fin.snoc (Fin.snoc
        (dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) ρ))) (x + 1))
        (p1YRec θ dθ (dEnvToFin (dSplitRest P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) ρ)))
          (dSplitVal P₀ (dSplitRest (.prod S_ty (arithDialNeg (∀' φ))) ρ))
          (dSplitVal S_ty (dSplitRest (arithDialNeg (∀' φ)) ρ)) (x + 1))))
      he_xb (isT0Def_fst (isT0Def_snd hv))
    have hy_xb := isT0Def_dApply (A := .base .nat) (B := .base .nat)
      (isT0Def_lift (arithDialNeg (∀' φ)) hyRec_def) hxb_def
    exact isT0Def_pair hxb_def (isT0Def_pair (isT0Def_p1MkW θ dθ hΓu hxb_def hy_xb)
      (isT0Def_cast hpsS.2.symm (isT0Def_pair (isT0Def_p1Fneg θ dθ hΓu (isT0Def_succ hxb_def))
        trivial)))
  · refine isT0Def_cast hps0.2.symm (isT0Def_pair (isT0Def_p1Fneg θ dθ ?_ (isT0Def_const 0))
      trivial)
    intro i; exact isT0Def_lift _ (isT0Def_finVar i)

private lemma mat_imp2 {k : ℕ} (A B C : AForm k) (xs : Fin k →
    ℕ) (p : (arithDialPos (A ⟹ B ⟹ C)).eval)
    (a : (arithDialPos A).eval) (b : (arithDialPos B).eval) (c : (arithDialNeg C).eval) :
    arithDialMat (A ⟹ B ⟹ C) xs p (a, (b, c)) =
      (!(arithDialMat A xs a (dApply _ _ p.2 (a, (b, c)))) ||
      (!(arithDialMat B xs b (dApply _ _ (dApply _ _ p.1 a).2 (b, c))) ||
        arithDialMat C xs (dApply _ _ (dApply _ _ p.1 a).1 b) c)) := rfl

private lemma p1W_snd {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ) (u : Fin k → ℕ)
    (q) :
    dApply _ _ (p1W θ dθ u).2 q =
      cast (congrArg DType.eval (arithDialPos_substBound (∃' θ)
        (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))).2.symm) (p1Fneg θ dθ u 0, ()) :=
  dApply_dCurry _ _ _ _

private lemma p1W_fst_fst {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (p₀) (S) :
    dApply _ _ (dApply _ _ (p1W θ dθ u).1 p₀).1 S =
      dCurry (.base .nat) (arithDialPos (∃' θ)) fun n ↦ p1MkW θ dθ u n (p1YRec θ dθ u p₀ S n) := by
  dsimp only [p1W]; rw [dApply_dCurry]; dsimp only; exact dApply_dCurry _ _ _ _

private lemma p1W_fst_snd {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (p₀) (S) (N) :
    dApply _ _ (dApply _ _ (p1W θ dθ u).1 p₀).2 (S, N) =
      let xb := p1XBad θ dθ u p₀ S N.1
      (xb, (p1MkW θ dθ u xb (p1YRec θ dθ u p₀ S xb),
        cast (congrArg DType.eval (arithDialPos_substBound (∃' θ)
          (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
            (&(Fin.last k) + (1 : ATerm (k + 1))))).2.symm)
          (p1Fneg θ dθ u (xb + 1), ()))) := by
  dsimp only [p1W]; rw [dApply_dCurry]; dsimp only; exact dApply_dCurry _ _ _ _


private lemma p1_hmkW_ok {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (x y : ℕ) (hθxy : θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y))
    (N : (arithDialNeg (∃' θ)).eval) : arithDialMat (∃' θ) (Fin.snoc u x) (p1MkW θ dθ u x y) N =
      true := by
  rcases N with ⟨_, _⟩
  simp only [p1MkW, arithDialMat_ex, dApply_dCurry]; exact dθ.hm _ hθxy _

private lemma p1_hextN_ok {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ) (x : ℕ) (p : (arithDialPos (∃' θ)).eval)
    (hm : arithDialMat (∃' θ) (Fin.snoc u x) p (p1Fneg θ dθ u x, ()) = true) :
    θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) (p1ExtN θ dθ u x p)) := by
  simp only [p1Fneg, arithDialMat_ex, dApply_dCurry] at hm
  by_contra hnot; exact Bool.false_ne_true ((dθ.hnm _ hnot _).symm.trans hm)

private lemma p1_h0_eq {k : ℕ} (φ : AForm (k + 1)) (u : Fin k → ℕ)
    (p₀ : (arithDialPos (φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)))).eval)
    (neg : (arithDialNeg φ).eval) :
    let hps0 := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
    arithDialMat (φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))) u p₀
        (cast (congrArg DType.eval hps0.2.symm) neg) =
      arithDialMat φ (Fin.snoc u 0) (cast (congrArg DType.eval hps0.1) p₀) neg := by
  intro hps0
  have hp0 : p₀ = cast (congrArg DType.eval hps0.1.symm)
      (cast (congrArg DType.eval hps0.1) p₀) := by simp
  conv_lhs => rw [hp0]
  rw [arithDialMat_substBound]
  have hfn : (fun i : Fin (k + 1) ↦
      Term.realize (Sum.elim Empty.elim u)
        (Fin.snoc (α := fun _ ↦ ATerm k) (fun i : Fin k ↦ &i) (0 : ATerm k) i)) =
      Fin.snoc u 0 := by ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  rw [hfn]

private lemma p1_hS_eq {k : ℕ} (φ : AForm (k + 1)) (u : Fin k → ℕ) (xb : ℕ)
    (q : (arithDialPos (φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1)))))).eval)
    (neg : (arithDialNeg φ).eval) :
    let hpsS := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))
    arithDialMat (φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))) (Fin.snoc u xb) q
        (cast (congrArg DType.eval hpsS.2.symm) neg) =
      arithDialMat φ (Fin.snoc u (xb + 1)) (cast (congrArg DType.eval hpsS.1) q) neg := by
  intro hpsS
  have hq : q = cast (congrArg DType.eval hpsS.1.symm)
      (cast (congrArg DType.eval hpsS.1) q) := by simp
  conv_lhs => rw [hq]
  rw [arithDialMat_substBound]
  have hfn : (fun i : Fin (k + 1) ↦
      Term.realize (Sum.elim Empty.elim (Fin.snoc u xb))
        (Fin.snoc (α := fun _ ↦ ATerm (k + 1)) (fun i : Fin k ↦ &(Fin.castSucc i))
          (&(Fin.last k) + (1 : ATerm (k + 1))) i)) = Fin.snoc u (xb + 1) := by
    ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  rw [hfn]

private lemma p1_step_false {k : ℕ} (θ : AForm (k + 2)) (dθ : DDecWitness (k + 2) θ)
    (u : Fin k → ℕ)
    (p₀ : (arithDialPos ((∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k)))).eval)
    (S : (arithDialPos (∀' ((∃' θ) ⟹ (∃' θ).substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))))).eval)
    (n : ℕ)
    (hθ0 : θ.Realize Empty.elim (Fin.snoc (Fin.snoc u 0) (p1YRec θ dθ u p₀ S 0)))
    (hθn : ¬ θ.Realize Empty.elim (Fin.snoc (Fin.snoc u n) (p1YRec θ dθ u p₀ S n))) :
    let φ : AForm (k + 1) := ∃' θ
    let φS := φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))
    let hpsS := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + (1 : ATerm (k + 1))))
    let xb := p1XBad θ dθ u p₀ S n
    arithDialMat (∀' (φ ⟹ φS)) u S (xb, (p1MkW θ dθ u xb (p1YRec θ dθ u p₀ S xb),
      cast (congrArg DType.eval hpsS.2.symm) (p1Fneg θ dθ u (xb + 1), ()))) = false := by
  intro φ φS hpsS xb
  let pred : ℕ → Bool :=
    fun x ↦ !dθ.e (Fin.snoc (Fin.snoc u (x + 1)) (p1YRec θ dθ u p₀ S (x + 1)))
  have hex : ∃ x ≤ n, pred x = true := by
    cases n with
    | zero => exact absurd hθ0 hθn
    | succ m => exact ⟨m, Nat.le_succ m, by simp [pred, (dθ.hr _).not.mpr hθn]⟩
  obtain ⟨hxb_bad, hxb_min⟩ := boundedMin_spec pred n hex
  have hxb_def : xb = boundedMin pred n := rfl
  have hθ_xb : θ.Realize Empty.elim (Fin.snoc (Fin.snoc u xb) (p1YRec θ dθ u p₀ S xb)) := by
    cases hxb : xb with
    | zero => exact hθ0
    | succ j =>
      have hlt : j < boundedMin pred n := by rw [← hxb_def, hxb]; exact Nat.lt_succ_self j
      have hfj := hxb_min j hlt
      simp only [pred, Bool.not_eq_false'] at hfj
      exact (dθ.hr _).mp hfj
  have hnθ_xb1 :
      ¬ θ.Realize Empty.elim (Fin.snoc (Fin.snoc u (xb + 1)) (p1YRec θ dθ u p₀ S (xb + 1))) := by
    have hbad' : pred xb = true := hxb_bad
    simp only [pred, Bool.not_eq_true'] at hbad'
    exact (dθ.hr _).not.mp (by rw [hbad']; exact Bool.false_ne_true)
  let yxb : ℕ := p1YRec θ dθ u p₀ S xb
  let wxb : (arithDialPos φ).eval := p1MkW θ dθ u xb yxb
  let neg1 : (arithDialNeg φ).eval := (p1Fneg θ dθ u (xb + 1), ())
  let qS : (arithDialPos φS).eval := p1NextPos θ dθ u S xb yxb
  have hS_eq := p1_hS_eq φ u xb qS neg1
  have hfalse : arithDialMat φ (Fin.snoc u (xb + 1)) (cast (congrArg DType.eval hpsS.1) qS) neg1 =
      false := by
    by_contra hne
    have hok := p1_hextN_ok θ dθ u (xb + 1) (cast (congrArg DType.eval hpsS.1) qS)
      (Bool.eq_true_of_not_eq_false hne)
    have hstep_val := p1YRec_succ θ dθ u p₀ S xb
    exact hnθ_xb1 (hstep_val.symm ▸ hok)
  rw [mat_all, mat_imp]
  change (!arithDialMat φ (Fin.snoc u xb) wxb _ ||
    arithDialMat φS (Fin.snoc u xb) qS (cast (congrArg DType.eval hpsS.2.symm) neg1)) = false
  rw [p1_hmkW_ok θ dθ u xb yxb hθ_xb, hS_eq, hfalse]; rfl

private lemma dValid_prenexSigma1Ind_step {k : ℕ} (θ : AForm (k + 2))
    (dθ : DDecWitness (k + 2) θ) :
    ArithDValid (substLastZero (∃' θ) ⟹ (∀' ((∃' θ) ⟹ substLastSucc (∃' θ))) ⟹ ∀' (∃' θ)) := by
  let φ : AForm (k + 1) := ∃' θ
  let A₀ := φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
  let φS := φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
    (&(Fin.last k) + (1 : ATerm (k + 1))))
  let B₀ := ∀' (φ ⟹ φS)
  have hps0 := arithDialPos_substBound φ (Fin.snoc (fun i : Fin k ↦ &i) (0 : ATerm k))
  let toP0 (p₀ : (arithDialPos A₀).eval) : (arithDialPos φ).eval :=
    cast (congrArg DType.eval hps0.1) p₀
  rw [substLastZero_def, substLastSucc_def]
  refine ⟨p1W θ dθ, isT0Def_p1W θ dθ, fun u ⟨p₀, S, n, N_out⟩ ↦ ?_⟩
  rw [mat_imp2 A₀ B₀ (∀' φ) u (p1W θ dθ u) p₀ S (n, N_out),
      p1W_snd, p1W_fst_fst, p1W_fst_snd, p1_h0_eq φ u p₀ (p1Fneg θ dθ u 0, ())]
  cases hbase : arithDialMat φ (Fin.snoc u 0) (toP0 p₀) (p1Fneg θ dθ u 0, ())
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    have hθ0 : θ.Realize Empty.elim (Fin.snoc (Fin.snoc u 0) (p1YRec θ dθ u p₀ S 0)) :=
      p1_hextN_ok θ dθ u 0 (toP0 p₀) hbase
    by_cases hθn : θ.Realize Empty.elim (Fin.snoc (Fin.snoc u n) (p1YRec θ dθ u p₀ S n))
    · have hC : arithDialMat (∀' φ) u (dCurry (.base .nat) (arithDialPos φ) fun n ↦
          p1MkW θ dθ u n (p1YRec θ dθ u p₀ S n)) (n, N_out) = true := by
        rw [mat_all, dApply_dCurry]; exact p1_hmkW_ok θ dθ u n (p1YRec θ dθ u p₀ S n) hθn N_out
      rw [hC, Bool.or_true]
    · rw [p1_step_false θ dθ u p₀ S n hθ0 hθn]; rfl

private lemma dValid_prenexSigma1Ind {σ : Language.arithmetic.Sentence}
    (hσ : σ ∈ prenexSigma1Ind) : ArithDValid σ := by
  obtain ⟨_, θ, hθ, rfl⟩ := hσ
  obtain ⟨dθ⟩ := delta0_dialectica hθ
  exact dValid_alls (dValid_prenexSigma1Ind_step θ dθ)

private lemma dValid_of_provable {k : ℕ} {φ : AForm k}
    (h : (truePi1Theory ∪ prenexSigma1Ind).Provable φ) : ArithDValid φ :=
  arithDValid_of_provable (fun _ hmem ↦ Or.elim hmem dValid_truePi1 dValid_prenexSigma1Ind) h

private lemma models_iSigma1_of_models_truePi1_prenex (M : Type*)
    [Language.arithmetic.Structure M] [hM : M ⊨ (truePi1Theory ∪ prenexSigma1Ind)] :
    M ⊨ iSigma1Theory := by
  have _ : M ⊨ truePi1Theory := (Language.Theory.model_union_iff.mp hM).1
  have _ : M ⊨ prenexSigma1Ind := (Language.Theory.model_union_iff.mp hM).2
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M
  let _ := compatibleArithmeticOfStructure M
  have hpi1 : ∀ {k : ℕ} (θ : AForm k), θ.IsOrderDelta0 →
      (∀ xs : Fin k → ℕ, θ.Realize Empty.elim xs) →
      ∀ xs : Fin k → M, θ.Realize Empty.elim xs := fun θ hθ hn xs ↦ by
    have hm := BoundedFormula.realize_alls.mp (Theory.realize_sentence_of_mem
      (T := truePi1Theory) (M := M)
      ⟨_, θ, hθ, rfl, BoundedFormula.realize_alls.mpr fun ys ↦ by convert hn ys⟩) xs
    convert hm
  have hpa_m : ∀ σ ∈ paMinusTheory, M ⊨ σ := fun σ hσ ↦ by
    have hnat : ℕ ⊨ σ := Theory.realize_sentence_of_mem paMinusTheory hσ
    have htp : ∀ {k : ℕ} (θ : AForm k), θ.IsOrderDelta0 → σ = θ.alls → M ⊨ σ :=
      fun θ hθ heq ↦ Theory.realize_sentence_of_mem truePi1Theory ⟨_, θ, hθ, heq, hnat⟩
    simp only [paMinusTheory_def, Language.linearOrderTheory, Language.partialOrderTheory,
      Language.preorderTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with (rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact htp ((&0 : ATerm 2).le &1 ⊔ (&1 : ATerm 2).le &0) ((d0_le _ _).sup (d0_le _ _)) rfl
    · exact htp ((&0 : ATerm 2).le &1 ⟹ (&1 : ATerm 2).le &0 ⟹ (&0 =' &1))
        ((d0_le _ _).imp ((d0_le _ _).imp (d0_eq _ _))) rfl
    · exact htp ((&0 : ATerm 1).le &0) (d0_le _ _) rfl
    · exact htp ((&0 : ATerm 3).le &1 ⟹ (&1 : ATerm 3).le &2 ⟹ (&0 : ATerm 3).le &2)
        ((d0_le _ _).imp ((d0_le _ _).imp (d0_le _ _))) rfl
    · exact htp (((&0 + &1 : ATerm 3) + &2) =' (&0 + (&1 + &2))) (d0_eq _ _)
        (by rw [addAssocSentence_def]; rfl)
    · exact htp ((&0 + &1 : ATerm 2) =' (&1 + &0)) (d0_eq _ _) addCommSentence_def
    · exact htp ((&0 + 0 : ATerm 1) =' &0) (d0_eq _ _) addZeroSentence_def
    · exact htp (((&0 * &1 : ATerm 3) * &2) =' (&0 * (&1 * &2))) (d0_eq _ _)
        (by rw [mulAssocSentence_def]; rfl)
    · exact htp ((&0 * &1 : ATerm 2) =' (&1 * &0)) (d0_eq _ _) mulCommSentence_def
    · exact htp ((&0 * 1 : ATerm 1) =' &0) (d0_eq _ _) mulOneSentence_def
    · exact htp ((&0 * 0 : ATerm 1) =' 0) (d0_eq _ _) mulZeroSentence_def
    · exact htp ((&0 * (&1 + &2) : ATerm 3) =' (&0 * &1 + &0 * &2)) (d0_eq _ _)
        leftDistribSentence_def
    · exact htp (∼((0 : ATerm 0) =' 1)) (d0_eq _ _).not zeroNeOneSentence_def
    · exact htp ((&0 : ATerm 3).lt &1 ⟹ (&0 + &2 : ATerm 3).lt (&1 + &2))
        ((d0_lt _ _).imp (d0_lt _ _)) addLtAddRightSentence_def
    · exact htp (((&0 : ATerm 3).lt &1 ⊓ (0 : ATerm 3).lt &2) ⟹
        (&0 * &2 : ATerm 3).lt (&1 * &2))
        (((d0_lt _ _).inf (d0_lt _ _)).imp (d0_lt _ _)) mulLtMulRightPosSentence_def
    · rw [leIffExistsAddSentence_def]
      change M ⊨ ((&0 : ATerm 2).le &1 ⇔ ∃' ((&0 + &2 : ATerm 3) =' &1)).alls
      rw [realize_alls_iff]; intro xs
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_ex, Term.realize_le,
        BoundedFormula.realize_bdEqual, realize_add, rvar]
      constructor
      · intro hxy
        have h1 := hpi1 (Term.le (&0) (&1) ⟹ bdExLe (&1) ((&0 + &2) =' &1))
          ((d0_le _ _).imp (.bdExLe _ (d0_eq _ _))) (fun ys ↦ by
            simp only [BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
              BoundedFormula.realize_bdEqual, realize_add, rvar]
            exact fun h ↦ ⟨ys 1 - ys 0, Nat.sub_le _ _, Nat.add_sub_of_le h⟩) ![xs 0, xs 1]
        simp only [BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
          BoundedFormula.realize_bdEqual, realize_add, rvar, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h1
        obtain ⟨z, _, hz⟩ := h1 hxy; exact ⟨z, hz⟩
      · rintro ⟨z, hz⟩
        have h1 := hpi1 (Term.le (&0) (&0 + &1)) (d0_le _ _)
          (fun ys ↦ Nat.le_add_right _ _) ![xs 0, z]
        simp only [Term.realize_le, realize_add, rvar, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h1
        change xs 0 ≤ xs 1
        rw [← (show xs 0 + z = xs 1 from hz)]
        exact h1
    · exact htp ((&0 : ATerm 2).lt &1 ⇔ (&0 + 1 : ATerm 2).le &1)
        ((d0_lt _ _).iff (d0_le _ _)) discreteArithSentence_def
  have hM_pa : M ⊨ paMinusTheory := ⟨hpa_m⟩
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  have hM_prenex : ∀ {k : ℕ} (θ : AForm (k + 2)), θ.IsOrderDelta0 →
      M ⊨ inductionSentence (∃' θ) := by
    intro k θ hθ
    have hp := BoundedFormula.realize_alls.mp (Theory.realize_sentence_of_mem
      (T := prenexSigma1Ind) (M := M) (⟨k, θ, hθ, rfl⟩ : prenexIndSentence θ ∈ prenexSigma1Ind))
    change (inductionSentence (∃' θ)).Realize M
    rw [Sentence.Realize, inductionSentence_def, BoundedFormula.realize_alls]; intro u
    have hpu := hp u
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hpu ⊢
    exact fun ⟨h0, hs⟩ ↦ hpu h0 hs
  have hM_d0 : M ⊨ iDelta0Theory := by
    rw [iDelta0Theory_def, Language.Theory.model_union_iff]
    refine ⟨hM_pa, ⟨fun σ ⟨k, δ, hδ, hσ⟩ ↦ ?_⟩⟩; subst hσ
    let θ : AForm (k + 2) := δ.substBound (fun i : Fin (k + 1) ↦ &(Fin.castSucc i))
    have hθ : θ.IsOrderDelta0 := hδ.substBound _
    have hpre := hM_prenex θ hθ
    change (inductionSentence (∃' θ)).Realize M at hpre
    change (inductionSentence δ).Realize M
    rw [Sentence.Realize, inductionSentence_def, BoundedFormula.realize_alls] at hpre ⊢; intro u
    have heqv : ∀ x : M,
        (∃' θ).Realize default (Fin.snoc u x) ↔ δ.Realize default (Fin.snoc u x) := fun x ↦ by
      rw [Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex]
      have hsub : ∀ y : M, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y) ↔
          δ.Realize Empty.elim (Fin.snoc u x) := fun y ↦
        rsub δ _ (fun i ↦ by simp [Fin.snoc_castSucc])
      simp only [hsub, exists_const]
    have hpreu := hpre u
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      realize_substLastZero, realize_substLastSucc, Fin.init_snoc, Fin.snoc_last, heqv] at hpreu ⊢
    exact hpreu
  rw [← iSigmaTheory_one, iSigmaTheory_def, Language.Theory.model_union_iff]
  refine ⟨hM_pa, ⟨fun σ hmem ↦ ?_⟩⟩
  rw [mem_sigmaInductionSchema_iff] at hmem; obtain ⟨k, φ, hφ, hσ⟩ := hmem; subst hσ
  obtain ⟨δ, hδ0, hnf⟩ := (exists_normalForm_of_iDelta0 (M := M) 0 φ).1 hφ
  have hpre := hM_prenex δ ((isArithPi_zero_iff (φ := δ)).mp hδ0)
  change (inductionSentence (∃' δ)).Realize M at hpre
  change (inductionSentence φ).Realize M
  rw [Sentence.Realize, inductionSentence_def, BoundedFormula.realize_alls] at hpre ⊢; intro u
  have heqv : ∀ x : M,
      (∃' δ).Realize default (Fin.snoc u x) ↔ φ.Realize default (Fin.snoc u x) := fun x ↦ by
    rw [Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex]
    exact (hnf (Fin.snoc u x)).symm
  have hpreu := hpre u
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    realize_substLastZero, realize_substLastSucc, Fin.init_snoc, Fin.snoc_last, heqv] at hpreu ⊢
  exact hpreu

/-- **Parsons' theorem (1970)** for $\mathrm{I}\Sigma_1$: every $\Pi_2$ sentence
`∀' ∃' φ` (`φ.IsOrderDelta0`) provable in $\mathrm{I}\Sigma_1$ is witnessed by a closed
System $T_0$ term `t : T0Term [] (.arrow .nat .nat)` whose evaluation is primitive recursive. -/
theorem parsons_iSigma1_pi2_primitiveRecursive
    (φ : Language.arithmetic.BoundedFormula Empty 2) (hφ : φ.IsOrderDelta0)
    (hprov : iSigma1Theory.Provable (∀' ∃' φ)) :
    ∃ t : T0Term [] (.arrow .nat .nat), _root_.Primrec (t.eval envEmpty) ∧
      ∀ x : ℕ, ∃ y ≤ t.eval envEmpty x, φ.Realize Empty.elim ![x, y] := by
  have hprov' : (truePi1Theory ∪ prenexSigma1Ind).Provable (∀' ∃' φ) := by
    rw [Theory.provable_iff_models] at hprov ⊢
    intro M v xs
    have _ : (M : Type) ⊨ iSigma1Theory := models_iSigma1_of_models_truePi1_prenex M
    exact hprov ⟨M⟩ v xs
  obtain ⟨w, hw, hmw⟩ := dValid_of_provable hprov'
  obtain ⟨dφ⟩ := delta0_dialectica hφ
  let Fneg (x : ℕ) : (arithDialPos (∀' ∼φ)).eval :=
    dCurry (.base .nat) (arithDialPos (∼φ)) fun y ↦ (dCurry (arithDialPos φ) .unit fun _ ↦ (),
      dCurry (.prod (arithDialPos φ) .unit) (arithDialNeg φ) fun aw ↦
        dApply (arithDialPos φ) (arithDialNeg φ) (dφ.nf ![x, y]) aw.1)
  let f (x : ℕ) : ℕ :=
    (dApply (.prod (arithDialPos (∀' ∼φ)) .unit) (arithDialNeg (∀' ∼φ))
      (dApply (.base .nat) (arithDialPos (∃' φ)) (w Fin.elim0) x).2 (Fneg x, ())).1
  have hF : IsT0Def [.nat] (arithDialPos (∀' ∼φ)) (fun ρ ↦ Fneg (envHd ρ)) := by
    refine isT0Def_dCurry (A := .base .nat) (isT0Def_pair trivial
      (isT0Def_dCurry (A := .prod (arithDialPos φ) .unit) (B := arithDialNeg φ) ?_))
    have hn := isT0Def_dFinApp2 dφ.hn
      (isT0Def_lift (.prod (arithDialPos φ) .unit) (isT0Def_lift (.base .nat)
        (⟨.var .vz, fun | .cons _ .nil => rfl⟩ : IsT0Def [.nat] (.base .nat) envHd)))
      (isT0Def_lift (.prod (arithDialPos φ) .unit) (isT0Def_dVal (.base .nat) [.nat]))
    exact isT0Def_of_eq (isT0Def_dApply hn
      (isT0Def_fst (isT0Def_dVal (.prod (arithDialPos φ) .unit) _)))
      fun _ ↦ rfl
  have hw0 : IsT0Def [.nat] (arithDialPos (∀' ∃' φ)) (fun _ ↦ w Fin.elim0) :=
    isT0Def_of_eq (isT0Def_weaken (σ := .nat) hw) fun | .cons _ .nil => rfl
  have hf : IsT0Def [] (.base (.arrow .nat .nat)) (fun _ ↦ f) :=
    isT0Def_dCurry (A := .base .nat) (B := .base .nat)
      (isT0Def_fst (isT0Def_dApply (isT0Def_snd (isT0Def_dApply hw0
        (⟨.var .vz, fun | .cons _ _ => rfl⟩ : IsT0Def [.nat] (.base .nat) envHd)))
        (isT0Def_pair hF trivial)))
  obtain ⟨t, ht⟩ := hf
  refine ⟨t, primrec_eval_of_t0Term t,
    fun x ↦ ⟨f x, le_of_eq (congrFun (ht .nil).symm x), ?_⟩⟩
  have hm := hmw Fin.elim0 (x, (Fneg x, ()))
  simp only [arithDialMat_all, arithDialMat_ex, Fneg, dApply_dCurry] at hm
  by_contra hnot
  have hsn : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) x) (f x) = ![x, f x] := by
    ext i; fin_cases i <;> rfl
  change arithDialMat φ (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) x) (f x)) _ _ = true at hm
  rw [hsn] at hm
  exact Bool.false_ne_true ((dφ.hnm ![x, f x] hnot _).symm.trans hm)

/-- **Parsons' theorem for $\mathrm{B}\Sigma_2$**: combining Friedman's $\Pi_2$-conservativity
with Parsons' theorem, every $\Pi_2$ sentence provable in $\mathrm{B}\Sigma_2$ is witnessed
by a primitive recursive System $T_0$ term. -/
theorem parsons_bSigma2_pi2_primitiveRecursive
    (φ : Language.arithmetic.BoundedFormula Empty 2) (hφ : φ.IsOrderDelta0)
    (hprov : (bSigmaTheory 2).Provable (∀' ∃' φ)) :
    ∃ t : T0Term [] (.arrow .nat .nat), _root_.Primrec (t.eval envEmpty) ∧
      ∀ x : ℕ, ∃ y ≤ t.eval envEmpty x, φ.Realize Empty.elim ![x, y] :=
  parsons_iSigma1_pi2_primitiveRecursive φ hφ
    ((friedman_bSigma2_equiv_iSigma1_pi2Conserv φ hφ).mp hprov)

/-- **Ackermann–Péter separation between $\mathrm{I}\Sigma_2$ and $\mathrm{I}\Sigma_1$**:
$\mathrm{I}\Sigma_2$ proves the totality of the diagonal Ackermann–Péter function, its
graph on $\mathbb{N}$ defines `n ↦ _root_.ack n n`, which eventually dominates every primitive
recursive function (hence is not primitive recursive), and therefore $\mathrm{I}\Sigma_1$
cannot prove `ackDiagTotalSentence`. -/
theorem ackermannFunction_outgrows_primrec_iSigma2 :
    (iSigmaTheory 2).Provable ackDiagTotalSentence ∧
    (∀ n y : ℕ, (ackGraphFormula.substBound ![&0, &0, &1]).Realize Empty.elim ![n, y] ↔
      y = _root_.ack n n) ∧
    Nat.EventuallyDominatesPrimrec (fun n ↦ _root_.ack n n) ∧
    ¬ _root_.Primrec (fun n ↦ _root_.ack n n) ∧
    ¬ iSigma1Theory.Provable ackDiagTotalSentence := by
  have hdiag_nat : ∀ n y : ℕ,
      (ackGraphFormula.substBound ![&0, &0, &1]).Realize Empty.elim ![n, y] ↔
        y = _root_.ack n n :=
    fun n y ↦ by rw [rsub3]; exact ackGraphFormula_nat_iff n n y
  refine ⟨hilbertProves_ackDiagTotalSentence_iSigma2, hdiag_nat,
    Nat.eventuallyDominatesPrimrec_ack_diag, Nat.eventuallyDominatesPrimrec_ack_diag.not_primrec,
    fun hprov ↦ ?_⟩
  let ψ : AForm 2 := bdExLe (&1) (bdExLe (&1) (bdExLe (&1)
    (ackTraceFormula.substBound ![&0, &0, &2, &3, &4])))
  have hψd : ψ.IsOrderDelta0 :=
    .bdExLe _ (.bdExLe _ (.bdExLe _ (isOrderDelta0_ackTraceFormula.substBound _)))
  have hprov_ψ : iSigma1Theory.Provable (∀' ∃' ψ) := by
    rw [Theory.provable_iff_models] at hprov ⊢
    intro M v xs; rw [Subsingleton.elim v default, Subsingleton.elim xs (![] : Fin 0 → M)]
    have hM := hprov M default ![]
    have hM_pa : (M : Type) ⊨ paMinusTheory := inferInstance
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hM_pa
    simp only [ackDiagTotalSentence_def, BoundedFormula.realize_all,
      BoundedFormula.realize_ex] at hM ⊢
    intro x
    obtain ⟨y, hy⟩ := hM x
    rw [Subsingleton.elim (default : Empty → M) Empty.elim,
      show Fin.snoc (Fin.snoc (![] : Fin 0 → M) x) y = ![x, y] from by ext i; fin_cases i <;> rfl,
      rsub3, ackGraphFormula_def] at hy
    simp only [BoundedFormula.realize_ex] at hy
    obtain ⟨len, c, htr⟩ := hy
    obtain ⟨hz1, hz2, hz3⟩ := p3m_le y len c
    refine ⟨p3m y len c, ?_⟩
    rw [Subsingleton.elim (default : Empty → M) Empty.elim]
    simp only [ψ, realize_bdExLe, rvar]
    refine ⟨y, hz1, len, hz2, c, hz3, ?_⟩
    refine (rsub ackTraceFormula (![&0, &0, &2, &3, &4] : Fin 5 → ATerm 5)
      (ys := ![x, x, y, len, c]) (fun i ↦ by fin_cases i <;> rfl)).mpr ?_
    have hsn : Fin.snoc (Fin.snoc ![x, x, y] len) c = ![x, x, y, len, c] := by
      ext i; fin_cases i <;> rfl
    have htr' : ackTraceFormula.Realize Empty.elim (Fin.snoc (Fin.snoc ![x, x, y] len) c) := by
      convert htr using 2; ext i; fin_cases i <;> simp
    exact hsn ▸ htr'
  obtain ⟨t, hprim, hwit⟩ := parsons_iSigma1_pi2_primitiveRecursive ψ hψd hprov_ψ
  obtain ⟨N, hN⟩ := (Nat.eventuallyDominatesPrimrec_iff.mp Nat.eventuallyDominatesPrimrec_ack_diag)
    (t.eval envEmpty) hprim
  obtain ⟨z, hz, hψz⟩ := hwit N
  simp only [ψ, realize_bdExLe, rvar] at hψz
  obtain ⟨y, hyz, len, _, c, _, htr⟩ := hψz
  have htr' : ackTraceFormula.Realize Empty.elim ![N, N, y, len, c] :=
    (rsub ackTraceFormula (![&0, &0, &2, &3, &4] : Fin 5 → ATerm 5)
      (ys := ![N, N, y, len, c]) (fun i ↦ by fin_cases i <;> rfl)).mp htr
  have hgy : ackGraphFormula.Realize Empty.elim ![N, N, y] := by
    rw [ackGraphFormula_def]; simp only [BoundedFormula.realize_ex]
    have hsn : Fin.snoc (Fin.snoc ![N, N, y] len) c = ![N, N, y, len, c] := by
      ext i; fin_cases i <;> rfl
    exact ⟨len, c, hsn.symm ▸ htr'⟩
  have hy_eq : y = _root_.ack N N := (ackGraphFormula_nat_iff N N y).mp hgy
  exact (hN N le_rfl).not_ge (hy_eq ▸ hyz.trans hz)

/-- Non-vacuity witness for Parsons' theorem: the $\Pi_2$ sentence `∀ x ∃ y, y = x + 1` is
provable in $\mathrm{I}\Sigma_1$ and explicitly witnessed by the closed System $T_0$ successor
term `λ x, x + 1`. -/
theorem parsons_nonvacuity_succ_witness :
    iSigma1Theory.Provable
      (∀' ∃' ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' (&0 + 1))) ∧
    ∃ t : T0Term [] (.arrow .nat .nat), _root_.Primrec (t.eval envEmpty) ∧
      ∀ x : ℕ, ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' (&0 + 1)).Realize
        Empty.elim ![x, t.eval envEmpty x] := by
  refine ⟨?_, .lam (.succ (.var .vz)), primrec_eval_of_t0Term _, fun x ↦ by
    simp only [T0Term.eval_lam, T0Term.eval_succ, T0Term.eval_var, T0Var.eval_vz,
      BoundedFormula.realize_bdEqual, realize_add, realize_one,
      rvar, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
  rw [Theory.provable_iff_models]
  intro M v xs; rw [Subsingleton.elim v default, Subsingleton.elim xs (![] : Fin 0 → M)]
  have hM_pa : (M : Type) ⊨ paMinusTheory := inferInstance
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual]
  intro x; refine ⟨x + 1, ?_⟩
  let vs : Empty ⊕ Fin 2 → M := Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc ![] x) (x + 1))
  have h1 := realize_add (R := M) (&0 : ATerm 2) (1 : ATerm 2) vs
  have h2 := realize_one (R := M) vs
  change Term.realize vs (&1 : ATerm 2) = Term.realize vs ((&0 : ATerm 2) + 1)
  rw [h1, h2]; rfl

end DialecticaParsons

end Logic.ParsonsGLDialectica
