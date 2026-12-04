module

public import PaperLib.ModelTheory.Buchi.IntArithmetic

/-!
# Difference-Pair Translation of Integer Büchi Arithmetic and Effective Variable Lifting

Interprets terms and bounded formulas of `FirstOrder.Language.intBuchi` over signed integers as
formulas of `FirstOrder.Language.buchi` over difference pairs `(x_{2i} - x_{2i+1}) : ℤ` in `ℕ`,
proves semantic equivalence (`realize_intTermToBuchiGraph`, `realize_intToBuchiFormula`,
`realize_intToBuchiSentence`), and formalizes primitive-recursive Gödel-code variable lifting
(`liftAtTermCode`, `liftAtCode`) agreeing exactly with `Term.liftAt` and `BoundedFormula.liftAt`
over any `ComputableLanguage L` under standard Lean axioms.

## Main declarations

- `FirstOrder.Buchi.intTermToBuchiGraph`: graph translation of an integer Büchi term into a
  `Language.buchi` formula in `2 * k + 2` variables.
- `FirstOrder.Buchi.intToBuchiFormula`, `FirstOrder.Buchi.intToBuchiSentence`,
  `FirstOrder.Buchi.intToBuchiSentence_def`: difference-pair translation of bounded formulas and
  sentences from `Language.intBuchi` into `Language.buchi`.
- `FirstOrder.Buchi.realize_intTermToBuchiGraph`, `FirstOrder.Buchi.realize_intToBuchiFormula`,
  `FirstOrder.Buchi.realize_intToBuchiSentence`: exact semantic preservation between
  `buchiStructureNat p` and `buchiStructureInt p`.
- `FirstOrder.Buchi.liftAtTermCode`, `FirstOrder.Buchi.liftAtCode`,
  `FirstOrder.Buchi.primrec_liftAtTermCode`, `FirstOrder.Buchi.computable_liftAtTermCode`,
  `FirstOrder.Buchi.primrec_liftAtCode`, `FirstOrder.Buchi.computable_liftAtCode`,
  `FirstOrder.Buchi.encodeTerm_liftAt`, `FirstOrder.Buchi.encodeBoundedFormula_liftAt`:
  primitive-recursive Gödel-code lifting for `Term.liftAt` and `BoundedFormula.liftAt`.
-/

public section

namespace FirstOrder.Buchi

open FirstOrder.Language BoundedFormula

/-! ### 1. Difference-Pair Translation from `Language.intBuchi` to `Language.buchi` -/

section Translation

/-- Translates an integer Büchi term `t` in `k` bound variables into a `Language.buchi`
formula in `2 * k + 2` variables recognizing
`x_{2k} - x_{2k+1} = t(x_0 - x_1, ..., x_{2k-2} - x_{2k-1})`. -/
def intTermToBuchiGraph {k : ℕ} :
    Language.intBuchi.Term (Empty ⊕ Fin k) → Language.buchi.BoundedFormula Empty (2 * k + 2)
  | .var (.inl e) => e.elim
  | .var (.inr i) =>
    (&⟨2 * k, by omega⟩ + &⟨2 * i.val + 1, by omega⟩) ='
      (&⟨2 * i.val, by omega⟩ + &⟨2 * k + 1, by omega⟩)
  | .func .zero _ => &⟨2 * k, by omega⟩ =' &⟨2 * k + 1, by omega⟩
  | .func .vp ts =>
    ((intTermToBuchiGraph (ts 0)).liftAt 3 (2 * k) ⊓
      ((&⟨2 * k + 3, by omega⟩ =' (&⟨2 * k + 4, by omega⟩ + &⟨2 * k + 2, by omega⟩)) ⊔
       (&⟨2 * k + 4, by omega⟩ =' (&⟨2 * k + 3, by omega⟩ + &⟨2 * k + 2, by omega⟩))) ⊓
      (&⟨2 * k, by omega⟩ ='
        (&⟨2 * k + 1, by omega⟩ + Buchi.vpTerm &⟨2 * k + 2, by omega⟩))).ex.ex.ex
  | .func .add ts =>
    (((intTermToBuchiGraph (ts 0)).liftAt 2 (2 * k)).liftAt 2 (2 * k + 4) ⊓
      (intTermToBuchiGraph (ts 1)).liftAt 4 (2 * k) ⊓
      ((&⟨2 * k, by omega⟩ + &⟨2 * k + 3, by omega⟩ + &⟨2 * k + 5, by omega⟩) ='
        (&⟨2 * k + 2, by omega⟩ + &⟨2 * k + 4, by omega⟩ + &⟨2 * k + 1, by omega⟩))).ex.ex.ex.ex

/-- Translates a bounded integer Büchi formula `φ` in `k` variables into an equivalent bounded
`Language.buchi` formula in `2 * k` variables over difference pairs `(x_{2i} - x_{2i+1})`. -/
def intToBuchiFormula : ∀ {k : ℕ},
    Language.intBuchi.BoundedFormula Empty k → Language.buchi.BoundedFormula Empty (2 * k)
  | _, .falsum => .falsum
  | k, .equal t₁ t₂ =>
    ((intTermToBuchiGraph t₁).liftAt 2 (2 * k + 2) ⊓
      (intTermToBuchiGraph t₂).liftAt 2 (2 * k) ⊓
      ((&⟨2 * k, by omega⟩ + &⟨2 * k + 3, by omega⟩) ='
        (&⟨2 * k + 2, by omega⟩ + &⟨2 * k + 1, by omega⟩))).ex.ex.ex.ex
  | k, .rel .ge ts =>
    ((intTermToBuchiGraph (ts 0)).liftAt 2 (2 * k + 2) ⊓
      (intTermToBuchiGraph (ts 1)).liftAt 2 (2 * k) ⊓
      Buchi.leFormula (&⟨2 * k + 2, by omega⟩ + &⟨2 * k + 1, by omega⟩)
        (&⟨2 * k, by omega⟩ + &⟨2 * k + 3, by omega⟩)).ex.ex.ex.ex
  | _, .imp φ ψ => (intToBuchiFormula φ).imp (intToBuchiFormula ψ)
  | _, .all φ => (intToBuchiFormula φ).all.all

/-- Translates a sentence of `Language.intBuchi` into a sentence of `Language.buchi`. -/
def intToBuchiSentence (σ : Language.intBuchi.Sentence) : Language.buchi.Sentence :=
  intToBuchiFormula σ

/-- Definitional unfolding of `intToBuchiSentence`. -/
theorem intToBuchiSentence_def (σ : Language.intBuchi.Sentence) :
    intToBuchiSentence σ = intToBuchiFormula σ := by rfl

/-- Equation lemma for `intTermToBuchiGraph` on bound variables. -/
@[simp] theorem intTermToBuchiGraph_var {k : ℕ} (i : Fin k) :
    intTermToBuchiGraph (.var (.inr i) : Language.intBuchi.Term (Empty ⊕ Fin k)) =
      (&⟨2 * k, by omega⟩ + &⟨2 * i.val + 1, by omega⟩) ='
        (&⟨2 * i.val, by omega⟩ + &⟨2 * k + 1, by omega⟩) := by rfl

/-- Equation lemma for `intTermToBuchiGraph` on `0`. -/
@[simp] theorem intTermToBuchiGraph_zero {k : ℕ}
    (ts : Fin 0 → Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intTermToBuchiGraph (.func (intBuchiFunc.zero : Language.intBuchi.Functions 0) ts) =
      (&⟨2 * k, by omega⟩ =' &⟨2 * k + 1, by omega⟩) := by rfl

/-- Equation lemma for `intTermToBuchiGraph` on `V_p`. -/
@[simp] theorem intTermToBuchiGraph_vp {k : ℕ}
    (ts : Fin 1 → Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intTermToBuchiGraph (.func (intBuchiFunc.vp : Language.intBuchi.Functions 1) ts) =
      ((intTermToBuchiGraph (ts 0)).liftAt 3 (2 * k) ⊓
        ((&⟨2 * k + 3, by omega⟩ =' (&⟨2 * k + 4, by omega⟩ + &⟨2 * k + 2, by omega⟩)) ⊔
         (&⟨2 * k + 4, by omega⟩ =' (&⟨2 * k + 3, by omega⟩ + &⟨2 * k + 2, by omega⟩))) ⊓
        (&⟨2 * k, by omega⟩ ='
          (&⟨2 * k + 1, by omega⟩ + Buchi.vpTerm &⟨2 * k + 2, by omega⟩))).ex.ex.ex := by rfl

/-- Equation lemma for `intTermToBuchiGraph` on `+`. -/
@[simp] theorem intTermToBuchiGraph_add {k : ℕ}
    (ts : Fin 2 → Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intTermToBuchiGraph (.func (intBuchiFunc.add : Language.intBuchi.Functions 2) ts) =
      (((intTermToBuchiGraph (ts 0)).liftAt 2 (2 * k)).liftAt 2 (2 * k + 4) ⊓
        (intTermToBuchiGraph (ts 1)).liftAt 4 (2 * k) ⊓
        ((&⟨2 * k, by omega⟩ + &⟨2 * k + 3, by omega⟩ + &⟨2 * k + 5, by omega⟩) ='
          (&⟨2 * k + 2, by omega⟩ + &⟨2 * k + 4, by omega⟩ +
            &⟨2 * k + 1, by omega⟩))).ex.ex.ex.ex := by rfl

/-- Equation lemma for `intToBuchiFormula` on `⊥`. -/
@[simp] theorem intToBuchiFormula_falsum {k : ℕ} :
    intToBuchiFormula (.falsum : Language.intBuchi.BoundedFormula Empty k) = .falsum := by rfl

/-- Equation lemma for `intToBuchiFormula` on `=`. -/
@[simp] theorem intToBuchiFormula_equal {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intToBuchiFormula (.equal t₁ t₂ : Language.intBuchi.BoundedFormula Empty k) =
      ((intTermToBuchiGraph t₁).liftAt 2 (2 * k + 2) ⊓
        (intTermToBuchiGraph t₂).liftAt 2 (2 * k) ⊓
        ((&⟨2 * k, by omega⟩ + &⟨2 * k + 3, by omega⟩) ='
          (&⟨2 * k + 2, by omega⟩ + &⟨2 * k + 1, by omega⟩))).ex.ex.ex.ex := by rfl

/-- Equation lemma for `intToBuchiFormula` on `≥`. -/
@[simp] theorem intToBuchiFormula_rel_ge {k : ℕ}
    (ts : Fin 2 → Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intToBuchiFormula (.rel (intBuchiRel.ge : Language.intBuchi.Relations 2) ts :
        Language.intBuchi.BoundedFormula Empty k) =
      ((intTermToBuchiGraph (ts 0)).liftAt 2 (2 * k + 2) ⊓
        (intTermToBuchiGraph (ts 1)).liftAt 2 (2 * k) ⊓
        Buchi.leFormula (&⟨2 * k + 2, by omega⟩ + &⟨2 * k + 1, by omega⟩)
          (&⟨2 * k, by omega⟩ + &⟨2 * k + 3, by omega⟩)).ex.ex.ex.ex := by rfl

/-- Equation lemma for `intToBuchiFormula` on `⟹`. -/
@[simp] theorem intToBuchiFormula_imp {k : ℕ}
    (φ ψ : Language.intBuchi.BoundedFormula Empty k) :
    intToBuchiFormula (φ.imp ψ) = (intToBuchiFormula φ).imp (intToBuchiFormula ψ) := by rfl

/-- Equation lemma for `intToBuchiFormula` on `∀'`. -/
@[simp] theorem intToBuchiFormula_all {k : ℕ}
    (φ : Language.intBuchi.BoundedFormula Empty (k + 1)) :
    intToBuchiFormula φ.all = (intToBuchiFormula φ).all.all := by rfl

private lemma snoc_val_eq {n : ℕ} (v : Fin n → ℕ) (x : ℕ) {i : ℕ} (hi : i = n)
    {hlt : i < n + 1} : (Fin.snoc v x : Fin (n + 1) → ℕ) ⟨i, hlt⟩ = x := by
  rw [show (⟨i, hlt⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hi]
  exact @Fin.snoc_last n (fun _ ↦ ℕ) x v

private lemma snoc_val_lt {n : ℕ} (v : Fin n → ℕ) (x : ℕ) {i : ℕ} (hi : i < n)
    {hlt : i < n + 1} : (Fin.snoc v x : Fin (n + 1) → ℕ) ⟨i, hlt⟩ = v ⟨i, hi⟩ := by
  conv_lhs => rw [show (⟨i, hlt⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc from Fin.ext rfl]
  exact @Fin.snoc_castSucc n (fun _ ↦ ℕ) x v ⟨i, hi⟩

private lemma snoc4_coords {n : ℕ} (ys : Fin n → ℕ) (a₁ b₁ a₂ b₂ : ℕ) :
    let w : Fin (n + 4) → ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₁) b₁) a₂) b₂
    w ⟨n, by omega⟩ = a₁ ∧ w ⟨n + 1, by omega⟩ = b₁ ∧
      w ⟨n + 2, by omega⟩ = a₂ ∧ w ⟨n + 3, by omega⟩ = b₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    repeat (first | exact snoc_val_eq _ _ (by omega) | rw [snoc_val_lt _ _ (by omega)])

private lemma snoc5_coords {n : ℕ} (ys : Fin n → ℕ) (a b d a₀ b₀ : ℕ) :
    let w : Fin (n + 5) → ℕ :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) d) a₀) b₀
    w ⟨n, by omega⟩ = a ∧ w ⟨n + 1, by omega⟩ = b ∧ w ⟨n + 2, by omega⟩ = d ∧
      w ⟨n + 3, by omega⟩ = a₀ ∧ w ⟨n + 4, by omega⟩ = b₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat (first | exact snoc_val_eq _ _ (by omega) | rw [snoc_val_lt _ _ (by omega)])

private lemma snoc6_coords {n : ℕ} (ys : Fin n → ℕ) (a b a₀ b₀ a₁ b₁ : ℕ) :
    let w : Fin (n + 6) → ℕ :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) a₀) b₀) a₁) b₁
    w ⟨n, by omega⟩ = a ∧ w ⟨n + 1, by omega⟩ = b ∧ w ⟨n + 2, by omega⟩ = a₀ ∧
      w ⟨n + 3, by omega⟩ = b₀ ∧ w ⟨n + 4, by omega⟩ = a₁ ∧ w ⟨n + 5, by omega⟩ = b₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat (first | exact snoc_val_eq _ _ (by omega) | rw [snoc_val_lt _ _ (by omega)])

private lemma realize_liftAt_ge_self {L : Language} {M : Type*} [L.Structure M]
    {m n : ℕ} (φ : L.BoundedFormula Empty m) (v : Empty → M) (xs : Fin (m + n) → M) :
    (φ.liftAt n m).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castAdd n) := by
  rw [BoundedFormula.realize_liftAt le_rfl,
    show (fun i : Fin m ↦ if i.val < m then Fin.castAdd n i else Fin.addNat i n) =
      Fin.castAdd n from (funext fun i ↦ by simp [i.isLt])]

private lemma lift_snoc_left2 {n : ℕ} (ys : Fin n → ℕ) (a₀ b₀ a₁ b₁ : ℕ) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₀) b₀) a₁) b₁ : Fin (n + 4) → ℕ) ∘
        Fin.castAdd 2 = Fin.snoc (Fin.snoc ys a₀) b₀ := by
  ext ⟨i, hi⟩; dsimp
  by_cases h1 : i = n + 1
  · subst h1
    have hl : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₀) b₀) a₁) b₁ : Fin (n + 4) → ℕ)
        ⟨n + 1, by omega⟩ = b₀ := by
      rw [snoc_val_lt _ _ (by omega), snoc_val_lt _ _ (by omega), snoc_val_eq _ _ rfl]
    have hr : (Fin.snoc (Fin.snoc ys a₀) b₀ : Fin (n + 2) → ℕ) ⟨n + 1, hi⟩ = b₀ :=
      snoc_val_eq _ _ rfl
    exact hl.trans hr.symm
  · rcases eq_or_ne i n with rfl | h0
    · have hl : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₀) b₀) a₁) b₁ : Fin (i + 4) → ℕ)
          ⟨i, by omega⟩ = a₀ := by
        rw [snoc_val_lt _ _ (by omega), snoc_val_lt _ _ (by omega),
          snoc_val_lt _ _ (by omega), snoc_val_eq _ _ rfl]
      have hr : (Fin.snoc (Fin.snoc ys a₀) b₀ : Fin (i + 2) → ℕ) ⟨i, hi⟩ = a₀ := by
        rw [snoc_val_lt _ _ (by omega), snoc_val_eq _ _ rfl]
      exact hl.trans hr.symm
    · have hlt : i < n := by omega
      have hl : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₀) b₀) a₁) b₁ : Fin (n + 4) → ℕ)
          ⟨i, by omega⟩ = ys ⟨i, hlt⟩ := by
        rw [snoc_val_lt _ _ (by omega), snoc_val_lt _ _ (by omega),
          snoc_val_lt _ _ (by omega), snoc_val_lt _ _ hlt]
      have hr : (Fin.snoc (Fin.snoc ys a₀) b₀ : Fin (n + 2) → ℕ) ⟨i, hi⟩ = ys ⟨i, hlt⟩ := by
        rw [snoc_val_lt _ _ (by omega), snoc_val_lt _ _ hlt]
      exact hl.trans hr.symm

private lemma lift_snoc_gen {n d : ℕ} {w : Fin (n + 2 + d) → ℕ} {ys : Fin n → ℕ} {x y : ℕ}
    (h0 : ∀ (j : ℕ) (hj : j < n) (hj' : j < n + 2 + d), w ⟨j, hj'⟩ = ys ⟨j, hj⟩)
    (h1 : w ⟨n + d, by omega⟩ = x) (h2 : w ⟨n + d + 1, by omega⟩ = y) :
    (w ∘ fun i : Fin (n + 2) ↦ if i.val < n then Fin.castAdd d i else Fin.addNat i d) =
      Fin.snoc (Fin.snoc ys x) y := by
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i
  · simp only [Function.comp_apply, Fin.val_last, show ¬ n + 1 < n by omega, ↓reduceIte,
      Fin.snoc_last]
    convert h2 using 2; ext; simp; omega
  · simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last,
      show ¬ n < n by omega, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last]
    convert h1 using 2; ext; simp
  · simp only [Function.comp_apply, Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.snoc_castSucc]
    exact h0 j.val j.isLt _

private lemma lift_snoc_right2 {n : ℕ} (ys : Fin n → ℕ) (a₁ b₁ a₂ b₂ : ℕ) :
    ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₁) b₁) a₂) b₂ : Fin (n + 4) → ℕ) ∘
        fun i : Fin (n + 2) ↦ if i.val < n then Fin.castAdd 2 i else Fin.addNat i 2) =
      Fin.snoc (Fin.snoc ys a₂) b₂ :=
  lift_snoc_gen (fun _ hj _ ↦ by repeat rw [snoc_val_lt _ _ (by omega)])
    (snoc4_coords ys a₁ b₁ a₂ b₂).2.2.1 (snoc4_coords ys a₁ b₁ a₂ b₂).2.2.2

private lemma lift_snoc_vp3 {n : ℕ} (ys : Fin n → ℕ) (a b d a₀ b₀ : ℕ) :
    ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) d) a₀) b₀ : Fin (n + 5) → ℕ) ∘
        fun i : Fin (n + 2) ↦ if i.val < n then Fin.castAdd 3 i else Fin.addNat i 3) =
      Fin.snoc (Fin.snoc ys a₀) b₀ :=
  lift_snoc_gen (fun _ hj _ ↦ by repeat rw [snoc_val_lt _ _ (by omega)])
    (snoc5_coords ys a b d a₀ b₀).2.2.2.1 (snoc5_coords ys a b d a₀ b₀).2.2.2.2

private lemma lift_snoc_add4 {n : ℕ} (ys : Fin n → ℕ) (a b a₀ b₀ a₁ b₁ : ℕ) :
    ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) a₀) b₀) a₁) b₁ :
        Fin (n + 6) → ℕ) ∘
        fun i : Fin (n + 2) ↦ if i.val < n then Fin.castAdd 4 i else Fin.addNat i 4) =
      Fin.snoc (Fin.snoc ys a₁) b₁ :=
  lift_snoc_gen (fun _ hj _ ↦ by repeat rw [snoc_val_lt _ _ (by omega)])
    (snoc6_coords ys a b a₀ b₀ a₁ b₁).2.2.2.2.1 (snoc6_coords ys a b a₀ b₀ a₁ b₁).2.2.2.2.2

private lemma toNat_sub_neg_toNat (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega

/-- `intTermToBuchiGraph t` realizes the exact difference-pair graph of `t` in `ℤ`. -/
theorem realize_intTermToBuchiGraph (p : ℕ) {k : ℕ}
    (t : Language.intBuchi.Term (Empty ⊕ Fin k)) (xs : Fin k → ℤ) (ys : Fin (2 * k) → ℕ)
    (hys : ∀ i : Fin k,
      (ys ⟨2 * i.val, by omega⟩ : ℤ) - (ys ⟨2 * i.val + 1, by omega⟩ : ℤ) = xs i)
    (a b : ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (2 * k + 2)
        (intTermToBuchiGraph t) Empty.elim (Fin.snoc (Fin.snoc ys a) b) ↔
      (a : ℤ) - (b : ℤ) = @Term.realize Language.intBuchi ℤ (buchiStructureInt p)
        (Empty ⊕ Fin k) (Sum.elim Empty.elim xs) t := by
  let _ := buchiStructureNat p; let _ := buchiStructureInt p
  induction t generalizing a b with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [intTermToBuchiGraph, realize_bdEqual, Buchi.realize_add,
        buchiAdd_buchiStructureNat, Function.comp_apply, Term.realize_var, Sum.elim_inr]
      rw [snoc_val_lt _ _ (by omega), snoc_val_eq _ _ rfl, snoc_val_eq _ _ rfl,
        snoc_val_lt _ _ (by omega), snoc_val_lt _ _ (by omega), snoc_val_lt _ _ (by omega),
        snoc_val_lt _ _ (by omega)]
      have := hys i
      change (a + ys ⟨2 * i.val + 1, _⟩ = ys ⟨2 * i.val, _⟩ + b) ↔ (a : ℤ) - b = xs i; omega
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [intTermToBuchiGraph, realize_bdEqual, Function.comp_apply, Term.realize_var,
        Sum.elim_inr]
      have h0 : (Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ) ⟨2 * k, by omega⟩ = a := by
        rw [snoc_val_lt _ _ (by omega), snoc_val_eq _ _ rfl]
      have h1 : (Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ) ⟨2 * k + 1, by omega⟩ = b :=
        snoc_val_eq _ _ rfl
      have hts0 : (Term.func intBuchiFunc.zero ts : Language.intBuchi.Term _) = 0 := by
        rw [IntBuchi.zero_def, IntBuchi.zeroTerm_def, Constants.term]
        exact congr rfl (Subsingleton.elim _ _)
      rw [h0, h1, hts0, IntBuchi.realize_zero, intBuchiZero_buchiStructureInt]
      omega
    | vp =>
      simp only [intTermToBuchiGraph, realize_ex, realize_inf, realize_sup, realize_bdEqual,
        Buchi.realize_add, Buchi.realize_vpTerm, buchiAdd_buchiStructureNat,
        buchiVp_buchiStructureNat, Function.comp_apply, Term.realize_var, Sum.elim_inr]
      have hreal (d a₀ b₀ : ℕ) :
          ((intTermToBuchiGraph (ts 0)).liftAt 3 (2 * k)).Realize Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) d) a₀) b₀) ↔
            (a₀ : ℤ) - b₀ = Term.realize (Sum.elim Empty.elim xs) (ts 0) := by
        rw [BoundedFormula.realize_liftAt (by omega), lift_snoc_vp3]; exact ih 0 a₀ b₀
      have hvp_eq : (Term.func intBuchiFunc.vp ts : Language.intBuchi.Term _) =
          IntBuchi.vpTerm (ts 0) := by
        rw [IntBuchi.vpTerm_def, Functions.apply₁]
        exact congr rfl (funext fun i ↦ by fin_cases i; rfl)
      rw [hvp_eq, IntBuchi.realize_vpTerm, intBuchiVp_buchiStructureInt]
      constructor
      · rintro ⟨d, a₀, b₀, ⟨⟨h0, hd⟩, hvp⟩⟩
        rw [hreal d a₀ b₀] at h0
        obtain ⟨ha, hb, hd', ha₀, hb₀⟩ := snoc5_coords ys a b d a₀ b₀
        rw [ha, hb, hd'] at hvp; rw [ha₀, hb₀, hd'] at hd
        have hd_eq : d = (Term.realize (Sum.elim Empty.elim xs) (ts 0)).natAbs := by omega
        rw [hd_eq, ← Int.powVal_def] at hvp; omega
      · intro heq
        set z := Term.realize (Sum.elim Empty.elim xs) (ts 0)
        refine ⟨z.natAbs, z.toNat, (-z).toNat,
          ⟨⟨(hreal _ _ _).mpr (toNat_sub_neg_toNat z), ?_⟩, ?_⟩⟩
        · obtain ⟨_, _, hd', ha₀, hb₀⟩ := snoc5_coords ys a b z.natAbs z.toNat (-z).toNat
          rw [ha₀, hb₀, hd']; omega
        · obtain ⟨ha, hb, hd', _, _⟩ := snoc5_coords ys a b z.natAbs z.toNat (-z).toNat
          rw [ha, hb, hd', ← Int.powVal_def]; omega
    | add =>
      simp only [intTermToBuchiGraph, realize_ex, realize_inf, realize_bdEqual, Buchi.realize_add,
        buchiAdd_buchiStructureNat, Function.comp_apply, Term.realize_var, Sum.elim_inr]
      have hreal0 (a₀ b₀ a₁ b₁ : ℕ) :
          (((intTermToBuchiGraph (ts 0)).liftAt 2 (2 * k)).liftAt 2 (2 * k + 4)).Realize Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) a₀) b₀)
                a₁) b₁) ↔
            (a₀ : ℤ) - b₀ = Term.realize (Sum.elim Empty.elim xs) (ts 0) := by
        rw [realize_liftAt_ge_self, lift_snoc_left2, BoundedFormula.realize_liftAt (by omega),
          lift_snoc_right2]; exact ih 0 a₀ b₀
      have hreal1 (a₀ b₀ a₁ b₁ : ℕ) :
          ((intTermToBuchiGraph (ts 1)).liftAt 4 (2 * k)).Realize Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a) b) a₀) b₀)
                a₁) b₁) ↔
            (a₁ : ℤ) - b₁ = Term.realize (Sum.elim Empty.elim xs) (ts 1) := by
        rw [BoundedFormula.realize_liftAt (by omega), lift_snoc_add4]; exact ih 1 a₁ b₁
      have hadd_eq : (Term.func intBuchiFunc.add ts : Language.intBuchi.Term _) =
          ts 0 + ts 1 := by
        rw [IntBuchi.add_def, IntBuchi.addTerm_def, Functions.apply₂]
        exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)
      rw [hadd_eq, IntBuchi.realize_add, intBuchiAdd_buchiStructureInt]
      constructor
      · rintro ⟨a₀, b₀, a₁, b₁, ⟨⟨h0, h1⟩, heq⟩⟩
        rw [hreal0 a₀ b₀ a₁ b₁] at h0; rw [hreal1 a₀ b₀ a₁ b₁] at h1
        obtain ⟨ha, hb, ha₀, hb₀, ha₁, hb₁⟩ := snoc6_coords ys a b a₀ b₀ a₁ b₁
        rw [ha, hb, ha₀, hb₀, ha₁, hb₁] at heq; omega
      · intro heq
        set z₀ := Term.realize (Sum.elim Empty.elim xs) (ts 0)
        set z₁ := Term.realize (Sum.elim Empty.elim xs) (ts 1)
        refine ⟨z₀.toNat, (-z₀).toNat, z₁.toNat, (-z₁).toNat,
          ⟨⟨(hreal0 _ _ _ _).mpr (toNat_sub_neg_toNat z₀),
            (hreal1 _ _ _ _).mpr (toNat_sub_neg_toNat z₁)⟩, ?_⟩⟩
        obtain ⟨ha, hb, ha₀, hb₀, ha₁, hb₁⟩ :=
          snoc6_coords ys a b z₀.toNat (-z₀).toNat z₁.toNat (-z₁).toNat
        rw [ha, hb, ha₀, hb₀, ha₁, hb₁]; omega

private lemma realize_pair_graph_cond (p : ℕ) {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) (xs : Fin k → ℤ) (ys : Fin (2 * k) → ℕ)
    (hys : ∀ i : Fin k,
      (ys ⟨2 * i.val, by omega⟩ : ℤ) - (ys ⟨2 * i.val + 1, by omega⟩ : ℤ) = xs i)
    (cond : Language.buchi.BoundedFormula Empty (2 * k + 4)) (P : ℤ → ℤ → Prop)
    (hcond : ∀ a₁ b₁ a₂ b₂ : ℕ,
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (2 * k + 4) cond
          Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₁) b₁) a₂) b₂) ↔
        P ((a₁ : ℤ) - b₁) ((a₂ : ℤ) - b₂)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (2 * k)
        ((((intTermToBuchiGraph t₁).liftAt 2 (2 * k + 2) ⊓
          (intTermToBuchiGraph t₂).liftAt 2 (2 * k)) ⊓ cond).ex.ex.ex.ex) Empty.elim ys ↔
      P (@Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim Empty.elim xs) t₁)
        (@Term.realize Language.intBuchi ℤ (buchiStructureInt p) _
          (Sum.elim Empty.elim xs) t₂) := by
  let _ := buchiStructureNat p; let _ := buchiStructureInt p
  simp only [realize_ex, realize_inf]
  have hg1 (a₁ b₁ a₂ b₂ : ℕ) :
      ((intTermToBuchiGraph t₁).liftAt 2 (2 * k + 2)).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₁) b₁) a₂) b₂) ↔
        (a₁ : ℤ) - b₁ = Term.realize (Sum.elim Empty.elim xs) t₁ := by
    rw [realize_liftAt_ge_self, lift_snoc_left2, realize_intTermToBuchiGraph p t₁ xs ys hys]
  have hg2 (a₁ b₁ a₂ b₂ : ℕ) :
      ((intTermToBuchiGraph t₂).liftAt 2 (2 * k)).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ys a₁) b₁) a₂) b₂) ↔
        (a₂ : ℤ) - b₂ = Term.realize (Sum.elim Empty.elim xs) t₂ := by
    rw [BoundedFormula.realize_liftAt (by omega), lift_snoc_right2,
      realize_intTermToBuchiGraph p t₂ xs ys hys]
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, ⟨⟨h1, h2⟩, hc⟩⟩
    rw [hg1] at h1; rw [hg2] at h2; rw [hcond] at hc; rwa [← h1, ← h2]
  · intro hP
    set z₁ := Term.realize (Sum.elim Empty.elim xs) t₁
    set z₂ := Term.realize (Sum.elim Empty.elim xs) t₂
    refine ⟨z₁.toNat, (-z₁).toNat, z₂.toNat, (-z₂).toNat,
      ⟨⟨(hg1 _ _ _ _).mpr (toNat_sub_neg_toNat z₁),
        (hg2 _ _ _ _).mpr (toNat_sub_neg_toNat z₂)⟩, (hcond _ _ _ _).mpr ?_⟩⟩
    rw [toNat_sub_neg_toNat, toNat_sub_neg_toNat]; exact hP

/-- `intToBuchiFormula φ` preserves truth between `buchiStructureNat p` (on difference pairs)
and `buchiStructureInt p` (on integers) for every `p : ℕ`. -/
theorem realize_intToBuchiFormula (p : ℕ) : ∀ {k : ℕ}
    (φ : Language.intBuchi.BoundedFormula Empty k) (xs : Fin k → ℤ) (ys : Fin (2 * k) → ℕ),
    (∀ i : Fin k,
      (ys ⟨2 * i.val, by omega⟩ : ℤ) - (ys ⟨2 * i.val + 1, by omega⟩ : ℤ) = xs i) →
    (@BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (2 * k)
        (intToBuchiFormula φ) Empty.elim ys ↔
      @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) Empty k
        φ Empty.elim xs)
  | _, .falsum, _, _, _ => Iff.rfl
  | k, .equal t₁ t₂, xs, ys, hys => by
    let _ := buchiStructureNat p; let _ := buchiStructureInt p
    refine realize_pair_graph_cond p t₁ t₂ xs ys hys _ Eq fun a₁ b₁ a₂ b₂ ↦ ?_
    simp only [realize_bdEqual, Buchi.realize_add, buchiAdd_buchiStructureNat,
      Function.comp_apply, Term.realize_var, Sum.elim_inr]
    obtain ⟨ha₁, hb₁, ha₂, hb₂⟩ := snoc4_coords ys a₁ b₁ a₂ b₂
    rw [ha₁, hb₁, ha₂, hb₂]; omega
  | k, .rel .ge ts, xs, ys, hys => by
    let _ := buchiStructureNat p; let _ := buchiStructureInt p
    have hge : (BoundedFormula.rel intBuchiRel.ge ts : Language.intBuchi.BoundedFormula Empty k) =
        IntBuchi.geFormula (ts 0) (ts 1) := by
      rw [IntBuchi.geFormula_def, Relations.boundedFormula₂, Relations.boundedFormula]
      exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)
    conv_rhs => rw [hge, realize_geFormula_buchiStructureInt]
    refine realize_pair_graph_cond p (ts 0) (ts 1) xs ys hys _ (fun z₁ z₂ ↦ z₂ ≤ z₁)
      fun a₁ b₁ a₂ b₂ ↦ ?_
    simp only [realize_leFormula_buchiStructureNat, Buchi.realize_add, buchiAdd_buchiStructureNat,
      Function.comp_apply, Term.realize_var, Sum.elim_inr]
    obtain ⟨ha₁, hb₁, ha₂, hb₂⟩ := snoc4_coords ys a₁ b₁ a₂ b₂
    rw [ha₁, hb₁, ha₂, hb₂]; omega
  | k, .imp φ ψ, xs, ys, hys => by
    let _ := buchiStructureNat p; let _ := buchiStructureInt p
    simp only [intToBuchiFormula, realize_imp,
      realize_intToBuchiFormula p φ xs ys hys, realize_intToBuchiFormula p ψ xs ys hys]
  | k, .all φ, xs, ys, hys => by
    let _ := buchiStructureNat p; let _ := buchiStructureInt p
    simp only [intToBuchiFormula, realize_all]
    have hsnoc (a b : ℕ) (i : Fin (k + 1)) :
        ((Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ) ⟨2 * i.val, by omega⟩ : ℤ) -
          ((Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ) ⟨2 * i.val + 1, by omega⟩ : ℤ) =
          (Fin.snoc xs ((a : ℤ) - (b : ℤ)) : Fin (k + 1) → ℤ) i := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have h0 : (Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ)
            ⟨2 * (Fin.last k : Fin (k + 1)).val, by omega⟩ = a := by
          rw [snoc_val_lt _ _ (by simp only [Fin.val_last]; omega),
            snoc_val_eq _ _ (by simp only [Fin.val_last])]
        have h1 : (Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ)
            ⟨2 * (Fin.last k : Fin (k + 1)).val + 1, by omega⟩ = b :=
          snoc_val_eq _ _ (by simp only [Fin.val_last])
        rw [Fin.snoc_last, h0, h1]
      · have hj := j.isLt
        have h0 : (Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ)
            ⟨2 * j.castSucc.val, by omega⟩ = ys ⟨2 * j.val, by omega⟩ := by
          rw [snoc_val_lt _ _ (by simp only [Fin.val_castSucc]; omega),
            snoc_val_lt _ _ (by simp only [Fin.val_castSucc]; omega)]; rfl
        have h1 : (Fin.snoc (Fin.snoc ys a) b : Fin (2 * k + 2) → ℕ)
            ⟨2 * j.castSucc.val + 1, by omega⟩ = ys ⟨2 * j.val + 1, by omega⟩ := by
          rw [snoc_val_lt _ _ (by simp only [Fin.val_castSucc]; omega),
            snoc_val_lt _ _ (by simp only [Fin.val_castSucc]; omega)]; rfl
        rw [Fin.snoc_castSucc, h0, h1]
        exact hys j
    constructor
    · intro h x
      refine (realize_intToBuchiFormula p φ (Fin.snoc xs x)
        (Fin.snoc (Fin.snoc ys x.toNat) (-x).toNat) (fun i ↦ ?_)).mp (h x.toNat (-x).toNat)
      have hi := hsnoc x.toNat (-x).toNat i; rwa [toNat_sub_neg_toNat] at hi
    · intro h a b
      exact (realize_intToBuchiFormula p φ (Fin.snoc xs ((a : ℤ) - (b : ℤ)))
        (Fin.snoc (Fin.snoc ys a) b) (hsnoc a b)).mpr (h ((a : ℤ) - (b : ℤ)))

/-- `intToBuchiSentence σ` holds in `buchiStructureNat p` if and only if `σ` holds in
`buchiStructureInt p`. -/
theorem realize_intToBuchiSentence (p : ℕ) (σ : Language.intBuchi.Sentence) :
    @Language.Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (intToBuchiSentence σ) ↔
      @Language.Sentence.Realize Language.intBuchi ℤ (buchiStructureInt p) σ := by
  let _ := buchiStructureNat p; let _ := buchiStructureInt p
  simp only [Language.Sentence.Realize, Language.Formula.Realize, intToBuchiSentence_def]
  convert realize_intToBuchiFormula p σ Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)

end Translation

/-! ### 2. Effective Variable Lifting on Gödel Codes -/

section EffectiveLiftAt

private lemma primrec_nat_strong_rec_param {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α → ℕ → σ) {step : α → List σ → Option σ} (hstep : Primrec₂ step)
    (H : ∀ a c, step a ((List.range c).map (f a)) = some (f a c)) : Primrec₂ f :=
  Primrec.nat_strong_rec f hstep H

private lemma list_getElem?_range_map {α : Type*} (f : ℕ → α) (c x : ℕ) :
    ((List.range c).map f)[x]? = if x < c then some (f x) else none := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega)]

private lemma primrec_list_getD0 {α : Type*} [Primcodable α] {l : α → List ℕ} {i : α → ℕ}
    (hl : Primrec l) (hi : Primrec i) : Primrec fun a ↦ ((l a)[i a]?).getD 0 :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp hl hi) (Primrec.const 0)

/-- Gödel-code counterpart of `Term.liftAt n' m` for terms with no free variables (`Empty`). -/
def liftAtTermCode (n' m c : ℕ) : ℕ :=
  let tag := c.unpair.1; let body := c.unpair.2
  if tag = 0 then
    if body % 2 = 1 then
      let v := body / 2; if v < m then c else Language.varCode (2 * (v + n') + 1)
    else c
  else if tag = 1 then
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    Language.funcCode body.unpair.1 body.unpair.2.unpair.1
      (Encodable.encode (args.map fun x ↦ if _ : x < c then liftAtTermCode n' m x else 0))
  else c
termination_by c

/-- Gödel-code counterpart of `BoundedFormula.liftAt n' m` for formulas with no free variables. -/
def liftAtCode (n' m c : ℕ) : ℕ :=
  let tag := c.unpair.1; let body := c.unpair.2
  if tag = 0 then c
  else if tag = 1 then
    Language.equalCode (liftAtTermCode n' m body.unpair.1) (liftAtTermCode n' m body.unpair.2)
  else if tag = 2 then
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    Language.relCode body.unpair.1 body.unpair.2.unpair.1
      (Encodable.encode (args.map (liftAtTermCode n' m)))
  else if tag = 3 then
    Language.impCode (if _ : body.unpair.1 < c then liftAtCode n' m body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then liftAtCode n' m body.unpair.2 else 0)
  else if tag = 4 then Language.allCode (if _ : body < c then liftAtCode n' m body else 0)
  else c
termination_by c

private def liftAtTermStep (p : ℕ × ℕ) (hist : List ℕ) : Option ℕ :=
  let c := hist.length; let tag := c.unpair.1; let body := c.unpair.2
  if tag = 0 then
    if body % 2 = 1 then
      let v := body / 2; some (if v < p.2 then c else Language.varCode (2 * (v + p.1) + 1))
    else some c
  else if tag = 1 then
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    some (Language.funcCode body.unpair.1 body.unpair.2.unpair.1
      (Encodable.encode (args.map fun x ↦ (hist[x]?).getD 0)))
  else some c

private lemma primrec₂_liftAtTermStep : Primrec₂ liftAtTermStep := by
  have hc : Primrec fun q : (ℕ × ℕ) × List ℕ ↦ q.2.length := Primrec.list_length.comp Primrec.snd
  have hp1 : Primrec fun q : (ℕ × ℕ) × List ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
  have hp2 : Primrec fun q : (ℕ × ℕ) × List ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvarNew := Language.primrec_varCode.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hv hp1)))
  have hvar := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 1))
    (Primrec.option_some.comp (Primrec.ite (Primrec.nat_lt.comp hv hp2) hc hvarNew))
    (Primrec.option_some.comp hc)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hargs := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hlookup : Primrec₂ fun (q : (ℕ × ℕ) × List ℕ) (x : ℕ) ↦ (q.2[x]?).getD 0 :=
    (primrec_list_getD0 (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfunc := Primrec.option_some.comp (Language.primrec_funcCode.comp
    (((Primrec.fst.comp (Primrec.unpair.comp hbody)).pair
      (Primrec.fst.comp (Primrec.unpair.comp hb2))).pair
      (Primrec.encode.comp (Primrec.list_map hargs hlookup))))
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc
      (Primrec.option_some.comp hc))).to₂

/-- `liftAtTermCode` is primitive recursive. -/
theorem primrec_liftAtTermCode :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ liftAtTermCode p.1.1 p.1.2 p.2 := by
  refine primrec_nat_strong_rec_param (fun (p : ℕ × ℕ) c ↦ liftAtTermCode p.1 p.2 c)
    primrec₂_liftAtTermStep fun ⟨n', m⟩ c ↦ ?_
  conv_rhs => rw [liftAtTermCode]
  simp only [liftAtTermStep, List.length_map, List.length_range, list_getElem?_range_map]
  by_cases h0 : c.unpair.1 = 0
  · simp only [h0, ↓reduceIte]; split_ifs <;> rfl
  · by_cases h1 : c.unpair.1 = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
      refine congrArg some (congrArg (Language.funcCode _ _) (congrArg Encodable.encode ?_))
      refine List.map_congr_left fun x hx ↦ ?_
      have hc_eq : c = Language.funcCode c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1
          (Encodable.encode (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)) := by
        simp only [Language.funcCode_def, Denumerable.encode_ofNat, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [h1])
      simp [lt_of_lt_of_eq (Language.lt_funcCode_of_mem hx) hc_eq.symm]
    · simp [h0, h1]

/-- `liftAtTermCode` is computable. -/
theorem computable_liftAtTermCode :
    Computable fun p : (ℕ × ℕ) × ℕ ↦ liftAtTermCode p.1.1 p.1.2 p.2 :=
  primrec_liftAtTermCode.to_comp

private def liftAtStep (p : ℕ × ℕ) (hist : List ℕ) : Option ℕ :=
  let c := hist.length; let tag := c.unpair.1; let body := c.unpair.2
  if tag = 0 then some c
  else if tag = 1 then
    some (Language.equalCode (liftAtTermCode p.1 p.2 body.unpair.1)
      (liftAtTermCode p.1 p.2 body.unpair.2))
  else if tag = 2 then
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    some (Language.relCode body.unpair.1 body.unpair.2.unpair.1
      (Encodable.encode (args.map (liftAtTermCode p.1 p.2))))
  else if tag = 3 then
    some (Language.impCode ((hist[body.unpair.1]?).getD 0) ((hist[body.unpair.2]?).getD 0))
  else if tag = 4 then some (Language.allCode ((hist[body]?).getD 0))
  else some c

private lemma primrec₂_liftAtStep : Primrec₂ liftAtStep := by
  have hc : Primrec fun q : (ℕ × ℕ) × List ℕ ↦ q.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heq := Primrec.option_some.comp (Language.primrec₂_equalCode.comp
    (primrec_liftAtTermCode.comp (Primrec.fst.pair hb1))
    (primrec_liftAtTermCode.comp (Primrec.fst.pair hb2)))
  have hargs := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hrel := Primrec.option_some.comp (Language.primrec_relCode.comp
    ((hb1.pair (Primrec.fst.comp (Primrec.unpair.comp hb2))).pair
      (Primrec.encode.comp (Primrec.list_map hargs
        (primrec_liftAtTermCode.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂))))
  have himp := Primrec.option_some.comp (Language.primrec₂_impCode.comp
    (primrec_list_getD0 Primrec.snd hb1) (primrec_list_getD0 Primrec.snd hb2))
  have hall := Primrec.option_some.comp (Language.primrec_allCode.comp
    (primrec_list_getD0 Primrec.snd hbody))
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.option_some.comp hc)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heq
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrel
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall
            (Primrec.option_some.comp hc)))))).to₂

/-- `liftAtCode` is primitive recursive. -/
theorem primrec_liftAtCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ liftAtCode p.1.1 p.1.2 p.2 := by
  refine primrec_nat_strong_rec_param (fun (p : ℕ × ℕ) c ↦ liftAtCode p.1 p.2 c)
    primrec₂_liftAtStep fun ⟨n', m⟩ c ↦ ?_
  conv_rhs => rw [liftAtCode]
  simp only [liftAtStep, List.length_map, List.length_range, list_getElem?_range_map]
  by_cases h0 : c.unpair.1 = 0
  · simp [h0]
  · by_cases h1 : c.unpair.1 = 1
    · simp [h1]
    · by_cases h2 : c.unpair.1 = 2
      · simp [h2]
      · by_cases h3 : c.unpair.1 = 3
        · have hce : c = Language.impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
            simp only [Language.impCode_def, Nat.pair_unpair]
            exact (Nat.pair_unpair c).symm.trans (by rw [h3])
          simp [h3, lt_of_lt_of_eq (Language.lt_impCode_left _ _) hce.symm,
            lt_of_lt_of_eq (Language.lt_impCode_right _ _) hce.symm]
        · by_cases h4 : c.unpair.1 = 4
          · have hce : c = Language.allCode c.unpair.2 := by
              simp only [Language.allCode_def]; exact (Nat.pair_unpair c).symm.trans (by rw [h4])
            simp [h4, lt_of_lt_of_eq (Language.lt_allCode _) hce.symm]
          · simp [h0, h1, h2, h3, h4]

/-- `liftAtCode` is computable. -/
theorem computable_liftAtCode : Computable fun p : (ℕ × ℕ) × ℕ ↦ liftAtCode p.1.1 p.1.2 p.2 :=
  primrec_liftAtCode.to_comp

/-- `liftAtTermCode` computes the exact Gödel code of `t.liftAt n' m`. -/
theorem encodeTerm_liftAt {L : Language.{0, 0}} [ComputableLanguage L] {k : ℕ}
    (n' m : ℕ) (t : L.Term (Empty ⊕ Fin k)) :
    Language.encodeTerm (t.liftAt n' m) = liftAtTermCode n' m (Language.encodeTerm t) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · conv_rhs => rw [liftAtTermCode]
      have hc : Language.encodeTerm (.var (.inr i) : L.Term (Empty ⊕ Fin k)) =
          Nat.pair 0 (2 * i.val + 1) := by rw [Language.encodeTerm_var, Language.varCode_def]; rfl
      rw [hc]
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      simp only [Nat.unpair_pair, ↓reduceIte, hmod, hdiv]
      by_cases hi : i.val < m <;>
        simp only [Term.liftAt, Term.relabel, Sum.map_inr, hi, ↓reduceIte,
          Language.encodeTerm_var, Language.varCode_def] <;> rfl
  | @func n f ts ih =>
    conv_rhs => rw [liftAtTermCode]
    have hc : Language.encodeTerm (.func f ts : L.Term (Empty ⊕ Fin k)) =
        Nat.pair 1 (Nat.pair n (Nat.pair (ComputableLanguage.encodeFunc f)
          (Encodable.encode (List.ofFn fun i ↦ Language.encodeTerm (ts i))))) := by
      rw [Language.encodeTerm_func, Language.funcCode_def]
    rw [hc]
    simp only [Nat.unpair_pair, one_ne_zero, ↓reduceIte, Denumerable.ofNat_encode,
      Term.liftAt, Term.relabel, Language.encodeTerm_func, List.map_ofFn]
    congr 1; congr 1
    exact List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      have hi_lt : i < n := by simpa using hi₁
      simp only [List.getElem_ofFn, Function.comp_apply]
      have hmem : Language.encodeTerm (ts ⟨i, hi_lt⟩) ∈
          List.ofFn fun j ↦ Language.encodeTerm (ts j) := List.mem_ofFn.mpr ⟨⟨i, hi_lt⟩, rfl⟩
      have hlt : Language.encodeTerm (ts ⟨i, hi_lt⟩) <
          Nat.pair 1 (Nat.pair n (Nat.pair (ComputableLanguage.encodeFunc f)
            (Encodable.encode (List.ofFn fun j ↦ Language.encodeTerm (ts j))))) :=
        Language.lt_funcCode_of_mem hmem
      simp only [hlt, ↓reduceDIte]; exact ih ⟨i, hi_lt⟩

/-- `liftAtCode` computes the exact Gödel code of `φ.liftAt n' m`. -/
theorem encodeBoundedFormula_liftAt {L : Language.{0, 0}} [ComputableLanguage L] {k : ℕ}
    (n' m : ℕ) (φ : L.BoundedFormula Empty k) :
    Language.encodeBoundedFormula (φ.liftAt n' m) =
      liftAtCode n' m (Language.encodeBoundedFormula φ) := by
  induction φ with
  | falsum =>
    rw [BoundedFormula.liftAt, BoundedFormula.mapTermRel, Language.encodeBoundedFormula_falsum]
    conv_rhs => rw [liftAtCode]
    simp [Language.falsumCode_def]
  | equal t₁ t₂ =>
    rw [BoundedFormula.liftAt, BoundedFormula.mapTermRel,
      show Language.BoundedFormula.equal (t₁.liftAt n' m) (t₂.liftAt n' m) =
        (t₁.liftAt n' m) =' (t₂.liftAt n' m) from rfl,
      Language.encodeBoundedFormula_bdEqual, encodeTerm_liftAt, encodeTerm_liftAt]
    conv_rhs => rw [liftAtCode]
    simp [Language.encodeBoundedFormula_equal, Language.equalCode_def]
  | rel R ts =>
    rw [BoundedFormula.liftAt, BoundedFormula.mapTermRel,
      Language.encodeBoundedFormula_rel, Language.encodeBoundedFormula_rel]
    conv_rhs => rw [liftAtCode]
    simp only [Language.relCode_def, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      ↓reduceIte, Denumerable.ofNat_encode, List.map_ofFn, id_eq]
    congr 1; congr 1; congr 1
    exact congrArg Encodable.encode
      (congrArg List.ofFn (funext fun i ↦ encodeTerm_liftAt n' m (ts i)))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hlt₁ := Language.lt_impCode_left (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    have hlt₂ := Language.lt_impCode_right (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    rw [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    change Language.encodeBoundedFormula ((φ₁.liftAt n' m).imp (φ₂.liftAt n' m)) = _
    rw [Language.encodeBoundedFormula_imp, ih₁, ih₂]
    conv_rhs => rw [liftAtCode]
    simp only [Language.encodeBoundedFormula_imp, Language.impCode_def, Nat.unpair_pair,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    simp only [Language.impCode_def] at hlt₁ hlt₂; simp [hlt₁, hlt₂]
  | all φ ih =>
    have hlt := Language.lt_allCode (Language.encodeBoundedFormula φ)
    rw [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    change Language.encodeBoundedFormula (((φ.liftAt n' m).castLE _).all) = _
    rw [Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_castLE, ih]
    conv_rhs => rw [liftAtCode]
    simp only [Language.encodeBoundedFormula_all, Language.allCode_def, Nat.unpair_pair,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    simp only [Language.allCode_def] at hlt; simp [hlt]

end EffectiveLiftAt

end FirstOrder.Buchi
