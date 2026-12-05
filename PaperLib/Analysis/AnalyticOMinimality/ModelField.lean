module

public import PaperLib.Analysis.AnalyticOMinimality.PuiseuxTerms
public import PaperLib.Analysis.AnalyticOMinimality.SubanalyticQE
public import PaperLib.ModelTheory.OMinimality.Basic

public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# Ordered Field and O-Minimal Structure on Models of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Develops first-order term/formula transfer, the canonical ordered field structure (with exact
term-definable multiplicative inverse `p_{-1}(x) + (-1) * p_{-1}((-1) * x)`), rational power
laws, substructure elementarity, and o-minimality for arbitrary models of
`Real.anPowerBotTheory := realExpansionTheory (anPowerFamily ⊥)`.

## Main declarations

- `Real.anPowerBotLang`, `Real.anPowerBotTheory`: language and complete theory of
  $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$.
- `Real.mConst`, `Real.mAdd`, `Real.mMul`, `Real.mNeg`, `Real.mSub`, `Real.mPow`, `Real.mInv`,
  `Real.mDiv`, `Real.mLe`, `Real.mLt`, `Real.mAbs`: semantic operations on any
  `anPowerBotLang`-structure.
- `Real.anPowerBotLinearOrder`, `Real.anPowerBotOrderedStructure`, `Real.anPowerBotField`,
  `Real.anPowerBotIsOrderedAddMonoid`, `Real.anPowerBotIsStrictOrderedRing`,
  `Real.anPowerBotDenselyOrdered`, `Real.anPowerBotIsOMinimal`: canonical ordered-field and
  o-minimal structures on any model of `Real.anPowerBotTheory`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set

/-! ### 1. Language, Operations, and First-Order Transfer for `anPowerFamily ⊥` -/

/-- The language of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$. -/
noncomputable abbrev anPowerBotLang : Language := realExpansion (anPowerFamily ⊥)

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$. -/
noncomputable abbrev anPowerBotTheory : anPowerBotLang.Theory :=
  realExpansionTheory (anPowerFamily ⊥)

/-- Every rational number belongs to the bottom subfield `⊥ : Subfield ℝ`. -/
lemma ratCast_mem_bot (q : ℚ) : (q : ℝ) ∈ (⊥ : Subfield ℝ) := by
  rw [Rat.cast_def]
  exact div_mem (intCast_mem (⊥ : Subfield ℝ) q.num) (natCast_mem (⊥ : Subfield ℝ) q.den)

/-- Every rational power function belongs to `anPowerFamily ⊥ 1`. -/
lemma powerUnaryFun_rat_mem_anPowerBot (q : ℚ) :
    powerUnaryFun (q : ℝ) ∈ anPowerFamily ⊥ 1 :=
  Or.inr (powerUnaryFun_mem_powerFunctionFamily (ratCast_mem_bot q))

/-- Term representing a real constant `r : ℝ` in `anPowerBotLang`. -/
noncomputable def anBotConstTerm {α : Type*} (r : ℝ) : anPowerBotLang.Term α :=
  Term.func (RealExpansionFunc.constSym r) Fin.elim0

/-- Term representing addition in `anPowerBotLang`. -/
noncomputable def anBotAddTerm {α : Type*} (t₁ t₂ : anPowerBotLang.Term α) :
    anPowerBotLang.Term α :=
  Term.func RealExpansionFunc.addSym ![t₁, t₂]

/-- Term representing multiplication in `anPowerBotLang`. -/
noncomputable def anBotMulTerm {α : Type*} (t₁ t₂ : anPowerBotLang.Term α) :
    anPowerBotLang.Term α :=
  Term.func RealExpansionFunc.mulSym ![t₁, t₂]

/-- Term representing negation `-t` in `anPowerBotLang`. -/
noncomputable def anBotNegTerm {α : Type*} (t : anPowerBotLang.Term α) :
    anPowerBotLang.Term α :=
  anBotMulTerm (anBotConstTerm (-1)) t

/-- Term representing subtraction `t₁ - t₂` in `anPowerBotLang`. -/
noncomputable def anBotSubTerm {α : Type*} (t₁ t₂ : anPowerBotLang.Term α) :
    anPowerBotLang.Term α :=
  anBotAddTerm t₁ (anBotNegTerm t₂)

/-- Term representing the totalized rational power `powerUnaryFun (q : ℝ)` in `anPowerBotLang`. -/
noncomputable def anBotPowTerm {α : Type*} (q : ℚ) (t : anPowerBotLang.Term α) :
    anPowerBotLang.Term α :=
  Term.func (RealExpansionFunc.familySym (powerUnaryFun (q : ℝ))
    (powerUnaryFun_rat_mem_anPowerBot q)) ![t]

/-- Exact `anPowerBotLang`-term representing multiplicative inverse `x⁻¹` on all of `ℝ`
(including `0⁻¹ = 0`): `p_{-1}(x) + (-1) * p_{-1}((-1) * x)`. -/
noncomputable def anBotInvTerm {α : Type*} (t : anPowerBotLang.Term α) :
    anPowerBotLang.Term α :=
  anBotAddTerm (anBotPowTerm (-1) t) (anBotNegTerm (anBotPowTerm (-1) (anBotNegTerm t)))

/-- Atomic formula `t₁ ≤ t₂` in `anPowerBotLang`. -/
noncomputable def anBotLeForm {α : Type*} (t₁ t₂ : anPowerBotLang.Term α) :
    anPowerBotLang.Formula α :=
  Relations.formula RealExpansionRel.leSym ![t₁, t₂]

/-- Formula `t₁ < t₂` in `anPowerBotLang`. -/
noncomputable def anBotLtForm {α : Type*} (t₁ t₂ : anPowerBotLang.Term α) :
    anPowerBotLang.Formula α :=
  anBotLeForm t₁ t₂ ⊓ (t₁.equal t₂).not

/-- Universal closure of a formula over a finite variable type `α` as a sentence. -/
noncomputable def anBotAlls {α : Type} [Finite α] (φ : anPowerBotLang.Formula α) :
    anPowerBotLang.Sentence :=
  (φ.relabel (Sum.inr : α → Empty ⊕ α)).iAlls α

/-- Realization characterization of `Real.anBotAlls`. -/
lemma realize_anBotAlls {N : Type*} [anPowerBotLang.Structure N] {α : Type} [Finite α]
    (φ : anPowerBotLang.Formula α) :
    N ⊨ anBotAlls φ ↔ ∀ v : α → N, φ.Realize v := by
  rw [Sentence.Realize]
  simp only [anBotAlls, Formula.realize_iAlls, Formula.realize_relabel]
  exact forall_congr' fun v ↦ Iff.rfl

/-- Transfer a universal formula from `ℝ` to any model `N ⊨ anPowerBotTheory`. -/
theorem anBot_transfer_forall {N : Type*} [anPowerBotLang.Structure N] [hN : N ⊨ anPowerBotTheory]
    {α : Type} [Finite α] (φ : anPowerBotLang.Formula α)
    (hR : ∀ v : α → ℝ, φ.Realize v) : ∀ v : α → N, φ.Realize v := by
  have hσR : ℝ ⊨ anBotAlls φ := (realize_anBotAlls φ).mpr hR
  exact (realize_anBotAlls φ).mp (hN.realize_of_mem (anBotAlls φ) hσR)

/-- Semantic real constant `r : ℝ` in any `anPowerBotLang`-structure `N`. -/
noncomputable def mConst {N : Type*} [anPowerBotLang.Structure N] (r : ℝ) : N :=
  Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.constSym r) Fin.elim0

/-- Semantic addition in any `anPowerBotLang`-structure `N`. -/
noncomputable def mAdd {N : Type*} [anPowerBotLang.Structure N] (x y : N) : N :=
  Structure.funMap (L := anPowerBotLang) RealExpansionFunc.addSym ![x, y]

/-- Semantic multiplication in any `anPowerBotLang`-structure `N`. -/
noncomputable def mMul {N : Type*} [anPowerBotLang.Structure N] (x y : N) : N :=
  Structure.funMap (L := anPowerBotLang) RealExpansionFunc.mulSym ![x, y]

/-- Semantic negation `-x = (-1) * x` in any `anPowerBotLang`-structure `N`. -/
noncomputable def mNeg {N : Type*} [anPowerBotLang.Structure N] (x : N) : N :=
  mMul (mConst (-1)) x

/-- Semantic subtraction `x + (-y)` in any `anPowerBotLang`-structure `N`. -/
noncomputable def mSub {N : Type*} [anPowerBotLang.Structure N] (x y : N) : N :=
  mAdd x (mNeg y)

/-- Semantic rational power `x ↦ p_q(x)` in any `anPowerBotLang`-structure `N`. -/
noncomputable def mPow {N : Type*} [anPowerBotLang.Structure N] (q : ℚ) (x : N) : N :=
  Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.familySym (powerUnaryFun (q : ℝ))
    (powerUnaryFun_rat_mem_anPowerBot q)) ![x]

/-- Semantic totalized inverse `p_{-1}(x) + (-1) * p_{-1}((-1) * x)` in `N`. -/
noncomputable def mInv {N : Type*} [anPowerBotLang.Structure N] (x : N) : N :=
  mAdd (mPow (-1) x) (mNeg (mPow (-1) (mNeg x)))

/-- Semantic division `x * y⁻¹` in any `anPowerBotLang`-structure `N`. -/
noncomputable def mDiv {N : Type*} [anPowerBotLang.Structure N] (x y : N) : N :=
  mMul x (mInv y)

/-- Semantic order relation `x ≤ y` in any `anPowerBotLang`-structure `N`. -/
def mLe {N : Type*} [anPowerBotLang.Structure N] (x y : N) : Prop :=
  Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym ![x, y]

/-- Semantic strict order `x < y` in any `anPowerBotLang`-structure `N`. -/
def mLt {N : Type*} [anPowerBotLang.Structure N] (x y : N) : Prop :=
  mLe x y ∧ x ≠ y

/-- Semantic absolute value in any `anPowerBotLang`-structure `N`. -/
noncomputable def mAbs {N : Type*} [anPowerBotLang.Structure N] (x : N) : N := by
  classical
  exact if mLe (mConst 0) x then x else mNeg x

@[simp] lemma realize_anBotConstTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (r : ℝ) (v : α → N) : (anBotConstTerm r).realize v = mConst r := by
  change Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.constSym r)
    (fun i ↦ Term.realize v (Fin.elim0 i)) = mConst r
  congr 1; ext i; exact i.elim0

@[simp] lemma realize_anBotAddTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t₁ t₂ : anPowerBotLang.Term α) (v : α → N) :
    (anBotAddTerm t₁ t₂).realize v = mAdd (t₁.realize v) (t₂.realize v) := by
  change Structure.funMap (L := anPowerBotLang) RealExpansionFunc.addSym
    (fun i ↦ (![t₁, t₂] i).realize v) = _
  congr 1; ext i; fin_cases i <;> rfl

@[simp] lemma realize_anBotMulTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t₁ t₂ : anPowerBotLang.Term α) (v : α → N) :
    (anBotMulTerm t₁ t₂).realize v = mMul (t₁.realize v) (t₂.realize v) := by
  change Structure.funMap (L := anPowerBotLang) RealExpansionFunc.mulSym
    (fun i ↦ (![t₁, t₂] i).realize v) = _
  congr 1; ext i; fin_cases i <;> rfl

@[simp] lemma realize_anBotNegTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t : anPowerBotLang.Term α) (v : α → N) :
    (anBotNegTerm t).realize v = mNeg (t.realize v) := by
  simp [anBotNegTerm, mNeg]

@[simp] lemma realize_anBotSubTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t₁ t₂ : anPowerBotLang.Term α) (v : α → N) :
    (anBotSubTerm t₁ t₂).realize v = mSub (t₁.realize v) (t₂.realize v) := by
  simp [anBotSubTerm, mSub]

@[simp] lemma realize_anBotPowTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (q : ℚ) (t : anPowerBotLang.Term α) (v : α → N) :
    (anBotPowTerm q t).realize v = mPow q (t.realize v) := by
  change Structure.funMap (L := anPowerBotLang) _ (fun i ↦ (![t] i).realize v) = _
  congr 1; ext i; fin_cases i; rfl

@[simp] lemma realize_anBotInvTerm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t : anPowerBotLang.Term α) (v : α → N) :
    (anBotInvTerm t).realize v = mInv (t.realize v) := by
  simp [anBotInvTerm, mInv]

@[simp] lemma realize_anBotLeForm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t₁ t₂ : anPowerBotLang.Term α) (v : α → N) :
    (anBotLeForm t₁ t₂).Realize v ↔ mLe (t₁.realize v) (t₂.realize v) := by
  simp only [anBotLeForm, Relations.formula, Formula.Realize]
  refine iff_of_eq (congrArg (Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym) ?_)
  ext i; fin_cases i <;> simp

@[simp] lemma realize_anBotLtForm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (t₁ t₂ : anPowerBotLang.Term α) (v : α → N) :
    (anBotLtForm t₁ t₂).Realize v ↔ mLt (t₁.realize v) (t₂.realize v) := by
  simp [anBotLtForm, mLt, Formula.realize_inf, Formula.realize_not, Formula.realize_equal]

@[simp] lemma mConst_real (r : ℝ) : mConst (N := ℝ) r = r := rfl

@[simp] lemma mAdd_real (x y : ℝ) : mAdd x y = x + y := rfl

@[simp] lemma mMul_real (x y : ℝ) : mMul x y = x * y := rfl

@[simp] lemma mNeg_real (x : ℝ) : mNeg x = -x := by simp [mNeg]

@[simp] lemma mSub_real (x y : ℝ) : mSub x y = x - y := by simp [mSub, sub_eq_add_neg]

@[simp] lemma mLe_real (x y : ℝ) : mLe x y ↔ x ≤ y := Iff.rfl

@[simp] lemma mLt_real (x y : ℝ) : mLt x y ↔ x < y := lt_iff_le_and_ne.symm

lemma mPow_real (q : ℚ) (x : ℝ) : mPow q x = if 0 < x then x ^ (q : ℝ) else 0 := by
  change powerUnaryFun (q : ℝ) ![x] = _
  simp [powerUnaryFun_apply]

@[simp] lemma mInv_real (x : ℝ) : mInv x = x⁻¹ := by
  simp only [mInv, mAdd_real, mNeg_real, mPow_real, Rat.cast_neg, Rat.cast_one]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have h1 : ¬ (0 < x) := not_lt.mpr hneg.le
    have h2 : 0 < -x := neg_pos.mpr hneg
    simp only [h1, ↓reduceIte, h2, zero_add, Real.rpow_neg_one, inv_neg, neg_neg]
  · simp
  · have h1 : ¬ (0 < -x) := by linarith
    simp only [hpos, ↓reduceIte, h1, neg_zero, add_zero, Real.rpow_neg_one]

@[simp] lemma mDiv_real (x y : ℝ) : mDiv x y = x / y := by
  simp [mDiv, div_eq_mul_inv]

section MapOps

variable {M N : Type*} [anPowerBotLang.Structure M] [anPowerBotLang.Structure N]

lemma map_mConst (f : M ↪[anPowerBotLang] N) (r : ℝ) : f (mConst r) = mConst r := by
  have hcomp : (f ∘ Fin.elim0) = Fin.elim0 := funext fun i ↦ i.elim0
  simpa [mConst, hcomp] using f.map_fun (RealExpansionFunc.constSym r) Fin.elim0

lemma map_mAdd (f : M ↪[anPowerBotLang] N) (x y : M) : f (mAdd x y) = mAdd (f x) (f y) := by
  have h := f.map_fun RealExpansionFunc.addSym ![x, y]
  have hcomp : (f ∘ ![x, y]) = ![f x, f y] := by ext i; fin_cases i <;> rfl
  simpa [mAdd, hcomp] using h

lemma map_mMul (f : M ↪[anPowerBotLang] N) (x y : M) : f (mMul x y) = mMul (f x) (f y) := by
  have h := f.map_fun RealExpansionFunc.mulSym ![x, y]
  have hcomp : (f ∘ ![x, y]) = ![f x, f y] := by ext i; fin_cases i <;> rfl
  simpa [mMul, hcomp] using h

lemma map_mNeg (f : M ↪[anPowerBotLang] N) (x : M) : f (mNeg x) = mNeg (f x) := by
  rw [mNeg, map_mMul, map_mConst, mNeg]

lemma map_mSub (f : M ↪[anPowerBotLang] N) (x y : M) : f (mSub x y) = mSub (f x) (f y) := by
  rw [mSub, map_mAdd, map_mNeg, mSub]

lemma map_mPow (f : M ↪[anPowerBotLang] N) (q : ℚ) (x : M) : f (mPow q x) = mPow q (f x) := by
  have h := f.map_fun (RealExpansionFunc.familySym (powerUnaryFun (q : ℝ))
    (powerUnaryFun_rat_mem_anPowerBot q)) ![x]
  have hcomp : (f ∘ ![x]) = ![f x] := by ext i; fin_cases i; rfl
  simpa [mPow, hcomp] using h

lemma map_mInv (f : M ↪[anPowerBotLang] N) (x : M) : f (mInv x) = mInv (f x) := by
  rw [mInv, map_mAdd, map_mPow, map_mNeg, map_mPow, map_mNeg, mInv]

lemma map_mDiv (f : M ↪[anPowerBotLang] N) (x y : M) : f (mDiv x y) = mDiv (f x) (f y) := by
  rw [mDiv, map_mMul, map_mInv, mDiv]

lemma map_mLe_iff (f : M ↪[anPowerBotLang] N) (x y : M) : mLe (f x) (f y) ↔ mLe x y := by
  have h := f.map_rel RealExpansionRel.leSym ![x, y]
  have hcomp : (f ∘ ![x, y]) = ![f x, f y] := by ext i; fin_cases i <;> rfl
  simpa [mLe, hcomp] using h

lemma map_mLt_iff (f : M ↪[anPowerBotLang] N) (x y : M) : mLt (f x) (f y) ↔ mLt x y := by
  simp [mLt, map_mLe_iff, f.injective.ne_iff]

lemma map_mAbs (f : M ↪[anPowerBotLang] N) (x : M) : f (mAbs x) = mAbs (f x) := by
  classical
  simp only [mAbs]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (by rw [← map_mConst f 0]; exact (map_mLe_iff f _ _).mpr h1)
  · exfalso; exact h1 ((map_mLe_iff f _ _).mp (by rwa [map_mConst f 0]))
  · exact map_mNeg f x

lemma substructure_mem_mConst (A : anPowerBotLang.Substructure N) (r : ℝ) : mConst r ∈ A :=
  A.fun_mem (RealExpansionFunc.constSym r) Fin.elim0 (fun i ↦ i.elim0)

lemma substructure_mem_mAdd (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mAdd x y ∈ A :=
  A.fun_mem RealExpansionFunc.addSym ![x, y] (fun i ↦ by fin_cases i <;> assumption)

lemma substructure_mem_mMul (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mMul x y ∈ A :=
  A.fun_mem RealExpansionFunc.mulSym ![x, y] (fun i ↦ by fin_cases i <;> assumption)

lemma substructure_mem_mNeg (A : anPowerBotLang.Substructure N) {x : N} (hx : x ∈ A) :
    mNeg x ∈ A :=
  substructure_mem_mMul A (substructure_mem_mConst A (-1)) hx

lemma substructure_mem_mSub (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mSub x y ∈ A :=
  substructure_mem_mAdd A hx (substructure_mem_mNeg A hy)

lemma substructure_mem_mPow (A : anPowerBotLang.Substructure N) (q : ℚ) {x : N} (hx : x ∈ A) :
    mPow q x ∈ A :=
  A.fun_mem (RealExpansionFunc.familySym (powerUnaryFun (q : ℝ))
    (powerUnaryFun_rat_mem_anPowerBot q)) ![x] (fun i ↦ by fin_cases i; exact hx)

lemma substructure_mem_mInv (A : anPowerBotLang.Substructure N) {x : N} (hx : x ∈ A) :
    mInv x ∈ A :=
  substructure_mem_mAdd A (substructure_mem_mPow A (-1) hx)
    (substructure_mem_mNeg A (substructure_mem_mPow A (-1) (substructure_mem_mNeg A hx)))

lemma substructure_mem_mDiv (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mDiv x y ∈ A :=
  substructure_mem_mMul A hx (substructure_mem_mInv A hy)

lemma substructure_mem_mAbs (A : anPowerBotLang.Substructure N) {x : N} (hx : x ∈ A) :
    mAbs x ∈ A := by
  classical
  simp only [mAbs]
  split_ifs
  · exact hx
  · exact substructure_mem_mNeg A hx

end MapOps

/-! ### 2. Ordered Field and O-Minimal Structure on Models of `anPowerBotTheory` -/

section ModelInstances

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

lemma mLe_refl (x : N) : mLe x x := by
  have h := anBot_transfer_forall (anBotLeForm (Term.var (0 : Fin 1)) (Term.var 0))
    (fun v ↦ by simp) ![x]
  simpa using h

lemma mLe_trans {x y z : N} (hxy : mLe x y) (hyz : mLe y z) : mLe x z := by
  have h := anBot_transfer_forall
    ((anBotLeForm (Term.var (0 : Fin 3)) (Term.var 1) ⊓
      anBotLeForm (Term.var 1) (Term.var 2)).imp (anBotLeForm (Term.var 0) (Term.var 2)))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm,
        Term.realize_var, mLe_real]
      exact fun h ↦ h.1.trans h.2) ![x, y, z]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm, Term.realize_var] at h
  exact h ⟨hxy, hyz⟩

lemma mLe_antisymm {x y : N} (hxy : mLe x y) (hyx : mLe y x) : x = y := by
  have h := anBot_transfer_forall
    ((anBotLeForm (Term.var (0 : Fin 2)) (Term.var 1) ⊓
      anBotLeForm (Term.var 1) (Term.var 0)).imp ((Term.var 0).equal (Term.var 1)))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm,
        Formula.realize_equal, Term.realize_var, mLe_real]
      exact fun h ↦ le_antisymm h.1 h.2) ![x, y]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm,
    Formula.realize_equal, Term.realize_var] at h
  exact h ⟨hxy, hyx⟩

lemma mLe_total (x y : N) : mLe x y ∨ mLe y x := by
  have h := anBot_transfer_forall
    (anBotLeForm (Term.var (0 : Fin 2)) (Term.var 1) ⊔
      anBotLeForm (Term.var 1) (Term.var 0))
    (fun v ↦ by
      simp only [Formula.realize_sup, realize_anBotLeForm, Term.realize_var, mLe_real]
      exact le_total _ _) ![x, y]
  simpa using h

end ModelInstances

/-- Canonical linear order on any model `N ⊨ anPowerBotTheory`, agreeing definitionally with
`Real.mLe` and `Real.mLt`. -/
@[instance_reducible]
noncomputable def anPowerBotLinearOrder (N : Type*) [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] : LinearOrder N := by
  classical
  exact
    { le := mLe
      lt := mLt
      le_refl := mLe_refl
      le_trans := fun _ _ _ ↦ mLe_trans
      le_antisymm := fun _ _ ↦ mLe_antisymm
      le_total := mLe_total
      lt_iff_le_not_ge := fun a b ↦
        ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, fun hba ↦ hne (mLe_antisymm hab hba)⟩,
         fun ⟨hab, hnba⟩ ↦ ⟨hab, fun heq ↦ hnba (heq ▸ mLe_refl a)⟩⟩
      toDecidableLE := Classical.decRel _ }

/-- `anPowerBotLinearOrder N` satisfies `anPowerBotLang.OrderedStructure N`. -/
lemma anPowerBotOrderedStructure (N : Type*) [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] :
    @FirstOrder.Language.OrderedStructure anPowerBotLang N _
      (anPowerBotLinearOrder N).toLE _ := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  exact ⟨fun x ↦ by
    change Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym x ↔
      Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym ![x 0, x 1]
    exact iff_of_eq (congrArg (Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym)
      (funext fun i ↦ by fin_cases i <;> rfl))⟩

section ModelFieldOps

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

lemma mAdd_assoc (x y z : N) : mAdd (mAdd x y) z = mAdd x (mAdd y z) := by
  have h := anBot_transfer_forall
    ((anBotAddTerm (anBotAddTerm (Term.var (0 : Fin 3)) (Term.var 1)) (Term.var 2)).equal
      (anBotAddTerm (Term.var 0) (anBotAddTerm (Term.var 1) (Term.var 2))))
    (fun v ↦ by simp [add_assoc]) ![x, y, z]
  simpa using h

lemma mAdd_comm (x y : N) : mAdd x y = mAdd y x := by
  have h := anBot_transfer_forall
    ((anBotAddTerm (Term.var (0 : Fin 2)) (Term.var 1)).equal
      (anBotAddTerm (Term.var 1) (Term.var 0)))
    (fun v ↦ by simp [add_comm]) ![x, y]
  simpa using h

lemma mZero_add (x : N) : mAdd (mConst 0) x = x := by
  have h := anBot_transfer_forall
    ((anBotAddTerm (anBotConstTerm 0) (Term.var (0 : Fin 1))).equal (Term.var 0))
    (fun v ↦ by simp) ![x]
  simpa using h

lemma mNeg_add_cancel (x : N) : mAdd (mNeg x) x = mConst 0 := by
  have h := anBot_transfer_forall
    ((anBotAddTerm (anBotNegTerm (Term.var (0 : Fin 1))) (Term.var 0)).equal (anBotConstTerm 0))
    (fun v ↦ by simp) ![x]
  simpa using h

lemma mMul_assoc (x y z : N) : mMul (mMul x y) z = mMul x (mMul y z) := by
  have h := anBot_transfer_forall
    ((anBotMulTerm (anBotMulTerm (Term.var (0 : Fin 3)) (Term.var 1)) (Term.var 2)).equal
      (anBotMulTerm (Term.var 0) (anBotMulTerm (Term.var 1) (Term.var 2))))
    (fun v ↦ by simp [mul_assoc]) ![x, y, z]
  simpa using h

lemma mMul_comm (x y : N) : mMul x y = mMul y x := by
  have h := anBot_transfer_forall
    ((anBotMulTerm (Term.var (0 : Fin 2)) (Term.var 1)).equal
      (anBotMulTerm (Term.var 1) (Term.var 0)))
    (fun v ↦ by simp [mul_comm]) ![x, y]
  simpa using h

lemma mOne_mul (x : N) : mMul (mConst 1) x = x := by
  have h := anBot_transfer_forall
    ((anBotMulTerm (anBotConstTerm 1) (Term.var (0 : Fin 1))).equal (Term.var 0))
    (fun v ↦ by simp) ![x]
  simpa using h

lemma mLeft_distrib (x y z : N) : mMul x (mAdd y z) = mAdd (mMul x y) (mMul x z) := by
  have h := anBot_transfer_forall
    ((anBotMulTerm (Term.var (0 : Fin 3)) (anBotAddTerm (Term.var 1) (Term.var 2))).equal
      (anBotAddTerm (anBotMulTerm (Term.var 0) (Term.var 1))
        (anBotMulTerm (Term.var 0) (Term.var 2))))
    (fun v ↦ by simp [mul_add]) ![x, y, z]
  simpa using h

lemma mMul_inv_cancel {x : N} (hx : x ≠ mConst 0) : mMul x (mInv x) = mConst 1 := by
  have h := anBot_transfer_forall
    (((Term.var (0 : Fin 1)).equal (anBotConstTerm 0)).not.imp
      ((anBotMulTerm (Term.var 0) (anBotInvTerm (Term.var 0))).equal (anBotConstTerm 1)))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
        realize_anBotMulTerm, realize_anBotInvTerm, realize_anBotConstTerm, Term.realize_var,
        mConst_real, mMul_real, mInv_real]
      exact mul_inv_cancel₀) ![x]
  simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
    realize_anBotMulTerm, realize_anBotInvTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mInv_zero : mInv (mConst (N := N) 0) = mConst 0 := by
  have h := anBot_transfer_forall (N := N)
    ((anBotInvTerm (anBotConstTerm (α := Fin 1) 0)).equal (anBotConstTerm 0))
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

lemma mZero_ne_one : mConst (N := N) 0 ≠ mConst 1 := by
  have h := anBot_transfer_forall (N := N)
    (((anBotConstTerm (α := Fin 1) 0).equal (anBotConstTerm 1)).not)
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

end ModelFieldOps

/-- Canonical `Field` structure on any model `N ⊨ anPowerBotTheory`, agreeing definitionally with
`mConst 0`, `mConst 1`, `mAdd`, `mMul`, `mNeg`, `mInv`. -/
@[instance_reducible]
noncomputable def anPowerBotField (N : Type*) [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] : Field N :=
  let _ : Add N := ⟨mAdd⟩
  let _ : Mul N := ⟨mMul⟩
  let _ : Neg N := ⟨mNeg⟩
  let _ : Zero N := ⟨mConst 0⟩
  let _ : One N := ⟨mConst 1⟩
  let _ : Inv N := ⟨mInv⟩
  Field.ofMinimalAxioms N
    mAdd_assoc mZero_add mNeg_add_cancel mMul_assoc mMul_comm mOne_mul
    (fun _ hx ↦ mMul_inv_cancel hx) mInv_zero mLeft_distrib ⟨mConst 0, mConst 1, mZero_ne_one⟩

/-- Every model `N ⊨ anPowerBotTheory` satisfies `IsOrderedAddMonoid N`. -/
lemma anPowerBotIsOrderedAddMonoid (N : Type*) [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] :
    @IsOrderedAddMonoid N (anPowerBotField N).toAddCommMonoid
      (anPowerBotLinearOrder N).toPreorder := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  refine
    { add_le_add_left := fun a b hab c ↦ by
        have h := anBot_transfer_forall
          ((anBotLeForm (Term.var (0 : Fin 3)) (Term.var 1)).imp
            (anBotLeForm (anBotAddTerm (Term.var 0) (Term.var 2))
              (anBotAddTerm (Term.var 1) (Term.var 2))))
          (fun v ↦ by
            simp only [Formula.realize_imp, realize_anBotLeForm, realize_anBotAddTerm,
              Term.realize_var, mLe_real, mAdd_real]
            intro h; linarith) ![a, b, c]
        simp only [Formula.realize_imp, realize_anBotLeForm, realize_anBotAddTerm,
          Term.realize_var] at h
        exact h hab }

/-- Every model `N ⊨ anPowerBotTheory` satisfies `IsStrictOrderedRing N`. -/
lemma anPowerBotIsStrictOrderedRing (N : Type*) [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] :
    @IsStrictOrderedRing N (anPowerBotField N).toSemiring
      (anPowerBotLinearOrder N).toPartialOrder := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : ZeroLEOneClass N :=
    ⟨by
      change mLe (mConst 0) (mConst 1)
      have h := anBot_transfer_forall (N := N)
        (anBotLeForm (anBotConstTerm (α := Fin 1) 0) (anBotConstTerm 1))
        (fun _ ↦ by simp) ![mConst 0]
      simpa using h⟩
  have hmul : ∀ a b : N, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := fun a b ha hb ↦ by
    have h := anBot_transfer_forall
      ((anBotLeForm (anBotConstTerm 0) (Term.var (0 : Fin 2)) ⊓
        anBotLeForm (anBotConstTerm 0) (Term.var 1)).imp
        (anBotLeForm (anBotConstTerm 0) (anBotMulTerm (Term.var 0) (Term.var 1))))
      (fun v ↦ by
        simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm,
          realize_anBotConstTerm, realize_anBotMulTerm, Term.realize_var, mLe_real,
          mConst_real, mMul_real]
        exact fun h ↦ mul_nonneg h.1 h.2) ![a, b]
    simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm,
      realize_anBotConstTerm, realize_anBotMulTerm, Term.realize_var] at h
    exact h ⟨ha, hb⟩
  have _ : IsOrderedRing N := IsOrderedRing.of_mul_nonneg hmul
  exact inferInstance

/-- Every model `N ⊨ anPowerBotTheory` is densely ordered. -/
lemma anPowerBotDenselyOrdered (N : Type*) [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory] :
    @DenselyOrdered N (anPowerBotLinearOrder N).toLT := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  exact ⟨fun a b hab ↦ ⟨(a + b) / 2, by
    have h2 : (0 : N) < 2 := by positivity
    rw [lt_div_iff₀ h2]; linarith, by
    have h2 : (0 : N) < 2 := by positivity
    rw [div_lt_iff₀ h2]; linarith⟩⟩

/-- Every model `N ⊨ anPowerBotTheory` has no minimum element. -/
lemma anPowerBotNoMinOrder (N : Type*) [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory] :
    @NoMinOrder N (anPowerBotLinearOrder N).toLT := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  exact ⟨fun a ↦ ⟨a - 1, sub_lt_self a zero_lt_one⟩⟩

/-- Every model `N ⊨ anPowerBotTheory` has no maximum element. -/
lemma anPowerBotNoMaxOrder (N : Type*) [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory] :
    @NoMaxOrder N (anPowerBotLinearOrder N).toLT := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  exact ⟨fun a ↦ ⟨a + 1, lt_add_one a⟩⟩

/-- Every model `N ⊨ anPowerBotTheory` is o-minimal in `anPowerBotLang`. -/
theorem anPowerBotIsOMinimal (N : Type*) [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory] :
    @FirstOrder.Language.IsOMinimal anPowerBotLang N (anPowerBotLinearOrder N) _ := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  have _ : anPowerBotLang.OrderedStructure N := anPowerBotOrderedStructure N
  have hee : ℝ ≅[anPowerBotLang] N := elementarilyEquivalent_iff.mpr fun σ ↦ by
    constructor
    · intro hR
      exact ‹N ⊨ anPowerBotTheory›.realize_of_mem σ hR
    · intro hN
      by_contra hR
      have hnotR : ℝ ⊨ σ.not := by simpa using hR
      have hnotN : N ⊨ σ.not := ‹N ⊨ anPowerBotTheory›.realize_of_mem σ.not hnotR
      exact (by simpa using hnotN : ¬ N ⊨ σ) hN
  exact isStronglyOMinimal_anPower_bot.isOMinimal_of_elementarilyEquivalent hee

section ModelInstances

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

/-- Every `anPowerBotLang`-substructure of a model `N ⊨ anPowerBotTheory` is itself a model of
`anPowerBotTheory`. -/
theorem anPowerBot_substructure_models (A : anPowerBotLang.Substructure N) :
    (A : Type _) ⊨ anPowerBotTheory := by
  let Ael : anPowerBotLang.ElementarySubstructure N :=
    ⟨A, isElementary_substructure_anPower_bot A⟩
  rw [Theory.model_iff]
  intro σ hσ
  exact (Ael.subtype.map_sentence σ).mpr (Theory.realize_sentence_of_mem anPowerBotTheory hσ)

omit [N ⊨ anPowerBotTheory] in
/-- Every `anPowerBotLang`-substructure of a structure `N` is nonempty (it contains `mConst 0`). -/
lemma anPowerBot_substructure_nonempty (A : anPowerBotLang.Substructure N) : Nonempty A :=
  ⟨⟨mConst 0, substructure_mem_mConst A 0⟩⟩

/-! #### Algebraic, Order, and Rational Power Laws in Models `N ⊨ anPowerBotTheory` -/

lemma mConst_add (r s : ℝ) : mConst (N := N) (r + s) = mAdd (mConst r) (mConst s) := by
  have h := anBot_transfer_forall (N := N)
    ((anBotConstTerm (α := Fin 1) (r + s)).equal
      (anBotAddTerm (anBotConstTerm r) (anBotConstTerm s)))
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

lemma mConst_mul (r s : ℝ) : mConst (N := N) (r * s) = mMul (mConst r) (mConst s) := by
  have h := anBot_transfer_forall (N := N)
    ((anBotConstTerm (α := Fin 1) (r * s)).equal
      (anBotMulTerm (anBotConstTerm r) (anBotConstTerm s)))
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

lemma mConst_neg (r : ℝ) : mConst (N := N) (-r) = mNeg (mConst r) := by
  have h := anBot_transfer_forall (N := N)
    ((anBotConstTerm (α := Fin 1) (-r)).equal (anBotNegTerm (anBotConstTerm r)))
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

lemma mConst_sub (r s : ℝ) : mConst (N := N) (r - s) = mSub (mConst r) (mConst s) := by
  have h := anBot_transfer_forall (N := N)
    ((anBotConstTerm (α := Fin 1) (r - s)).equal
      (anBotSubTerm (anBotConstTerm r) (anBotConstTerm s)))
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

lemma mConst_inv (r : ℝ) : mConst (N := N) r⁻¹ = mInv (mConst r) := by
  have h := anBot_transfer_forall (N := N)
    ((anBotConstTerm (α := Fin 1) r⁻¹).equal (anBotInvTerm (anBotConstTerm r)))
    (fun _ ↦ by simp) ![mConst 0]
  simpa using h

lemma mConst_div (r s : ℝ) : mConst (N := N) (r / s) = mDiv (mConst r) (mConst s) := by
  rw [div_eq_mul_inv, mConst_mul, mConst_inv, mDiv]

lemma mConst_le_iff (r s : ℝ) : mLe (mConst (N := N) r) (mConst s) ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hlt
    have hs : s < r := not_le.mp hlt
    have hltN : mLt (mConst (N := N) s) (mConst r) := by
      have h0 := anBot_transfer_forall (N := N)
        (anBotLtForm (anBotConstTerm (α := Fin 1) s) (anBotConstTerm r))
        (fun _ ↦ by simpa using hs) ![mConst 0]
      simpa using h0
    exact hltN.2 (mLe_antisymm hltN.1 h)
  · intro h
    have h0 := anBot_transfer_forall (N := N)
      (anBotLeForm (anBotConstTerm (α := Fin 1) r) (anBotConstTerm s))
      (fun _ ↦ by simpa using h) ![mConst 0]
    simpa using h0

lemma mConst_lt_iff (r s : ℝ) : mLt (mConst (N := N) r) (mConst s) ↔ r < s := by
  constructor
  · intro h
    by_contra hge
    exact h.2 (mLe_antisymm h.1 ((mConst_le_iff s r).mpr (not_lt.mp hge)))
  · intro h
    have h0 := anBot_transfer_forall (N := N)
      (anBotLtForm (anBotConstTerm (α := Fin 1) r) (anBotConstTerm s))
      (fun _ ↦ by simpa using h) ![mConst 0]
    simpa using h0

lemma mConst_injective : Function.Injective (mConst (N := N)) := fun r s h ↦
  le_antisymm
    ((mConst_le_iff (N := N) r s).mp (by rw [h]; exact mLe_refl _))
    ((mConst_le_iff (N := N) s r).mp (by rw [h]; exact mLe_refl _))

lemma mConst_abs (r : ℝ) : mConst (N := N) |r| = mAbs (mConst r) := by
  classical
  simp only [mAbs]
  split_ifs with h
  · have hr : 0 ≤ r := (mConst_le_iff 0 r).mp h
    rw [abs_of_nonneg hr]
  · have hr : r < 0 := not_le.mp (fun hle ↦ h ((mConst_le_iff 0 r).mpr hle))
    rw [abs_of_neg hr, mConst_neg]

lemma mAbs_eq_abs (x : N) :
    mAbs x = @abs N (anPowerBotLinearOrder N).toLattice (anPowerBotField N).toAddGroup x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  classical
  simp only [mAbs]
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

lemma mConst_natCast (n : ℕ) :
    mConst (N := N) (n : ℝ) = @Nat.cast N (anPowerBotField N).toNatCast n := by
  let _ : Field N := anPowerBotField N
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, mConst_add, ih]
    rfl

lemma mConst_intCast (k : ℤ) :
    mConst (N := N) (k : ℝ) = @Int.cast N (anPowerBotField N).toIntCast k := by
  let _ : Field N := anPowerBotField N
  cases k with
  | ofNat n => simpa using mConst_natCast (N := N) n
  | negSucc n =>
    simp only [Int.cast_negSucc, mConst_neg, mConst_natCast]
    rfl

lemma mConst_ratCast (q : ℚ) :
    mConst (N := N) (q : ℝ) = @Rat.cast N (anPowerBotField N).toRatCast q := by
  let _ : Field N := anPowerBotField N
  rw [Rat.cast_def, Rat.cast_def, mConst_div, mConst_intCast, mConst_natCast]
  rfl

lemma mPow_of_nonpos (q : ℚ) {x : N} (hx : mLe x (mConst 0)) : mPow q x = mConst 0 := by
  have h := anBot_transfer_forall
    ((anBotLeForm (Term.var (0 : Fin 1)) (anBotConstTerm 0)).imp
      ((anBotPowTerm q (Term.var 0)).equal (anBotConstTerm 0)))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anBotLeForm, Formula.realize_equal,
        realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var, mLe_real, mConst_real,
        mPow_real]
      intro hle; simp [not_lt.mpr hle]) ![x]
  simp only [Formula.realize_imp, realize_anBotLeForm, Formula.realize_equal,
    realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mPow_pos (q : ℚ) {x : N} (hx : mLt (mConst 0) x) : mLt (mConst 0) (mPow q x) := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 1))).imp
      (anBotLtForm (anBotConstTerm 0) (anBotPowTerm q (Term.var 0))))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anBotLtForm, realize_anBotPowTerm,
        realize_anBotConstTerm, Term.realize_var, mLt_real, mConst_real, mPow_real]
      intro hpos; simp only [hpos, ↓reduceIte]; exact Real.rpow_pos_of_pos hpos _) ![x]
  simp only [Formula.realize_imp, realize_anBotLtForm, realize_anBotPowTerm,
    realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mPow_zero {x : N} (hx : mLt (mConst 0) x) : mPow 0 x = mConst 1 := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 1))).imp
      ((anBotPowTerm 0 (Term.var 0)).equal (anBotConstTerm 1)))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
        realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var, mLt_real, mConst_real,
        mPow_real]
      intro hpos; simp [hpos]) ![x]
  simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
    realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mPow_one {x : N} (hx : mLt (mConst 0) x) : mPow 1 x = x := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 1))).imp
      ((anBotPowTerm 1 (Term.var 0)).equal (Term.var 0)))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
        realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var, mLt_real, mConst_real,
        mPow_real]
      intro hpos; simp [hpos]) ![x]
  simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
    realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mPow_mul (q : ℚ) {x y : N} (hx : mLt (mConst 0) x) (hy : mLt (mConst 0) y) :
    mPow q (mMul x y) = mMul (mPow q x) (mPow q y) := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 2)) ⊓
      anBotLtForm (anBotConstTerm 0) (Term.var 1)).imp
      ((anBotPowTerm q (anBotMulTerm (Term.var 0) (Term.var 1))).equal
        (anBotMulTerm (anBotPowTerm q (Term.var 0)) (anBotPowTerm q (Term.var 1)))))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm,
        Formula.realize_equal, realize_anBotPowTerm, realize_anBotMulTerm, realize_anBotConstTerm,
        Term.realize_var, mLt_real, mConst_real, mMul_real, mPow_real]
      rintro ⟨h0, h1⟩
      simp only [mul_pos h0 h1, h0, h1, ↓reduceIte]
      exact Real.mul_rpow h0.le h1.le) ![x, y]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm,
    Formula.realize_equal, realize_anBotPowTerm, realize_anBotMulTerm, realize_anBotConstTerm,
    Term.realize_var] at h
  exact h ⟨hx, hy⟩

lemma mPow_add_exp (q r : ℚ) {x : N} (hx : mLt (mConst 0) x) :
    mPow (q + r) x = mMul (mPow q x) (mPow r x) := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 1))).imp
      ((anBotPowTerm (q + r) (Term.var 0)).equal
        (anBotMulTerm (anBotPowTerm q (Term.var 0)) (anBotPowTerm r (Term.var 0)))))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
        realize_anBotPowTerm, realize_anBotMulTerm, realize_anBotConstTerm, Term.realize_var,
        mLt_real, mConst_real, mMul_real, mPow_real, Rat.cast_add]
      intro h0
      simp only [h0, ↓reduceIte]
      exact Real.rpow_add h0 _ _) ![x]
  simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
    realize_anBotPowTerm, realize_anBotMulTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mPow_mul_exp (q r : ℚ) {x : N} (hx : mLt (mConst 0) x) :
    mPow (q * r) x = mPow r (mPow q x) := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 1))).imp
      ((anBotPowTerm (q * r) (Term.var 0)).equal
        (anBotPowTerm r (anBotPowTerm q (Term.var 0)))))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
        realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var, mLt_real, mConst_real,
        mPow_real, Rat.cast_mul]
      intro h0
      simp only [h0, Real.rpow_pos_of_pos h0, ↓reduceIte]
      exact Real.rpow_mul h0.le _ _) ![x]
  simp only [Formula.realize_imp, realize_anBotLtForm, Formula.realize_equal,
    realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h hx

lemma mPow_neg_exp (q : ℚ) {x : N} (hx : mLt (mConst 0) x) :
    mPow (-q) x = mInv (mPow q x) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have hmul : mPow (-q) x * mPow q x = 1 := by
    change mMul (mPow (-q) x) (mPow q x) = mConst 1
    rw [← mPow_add_exp (-q) q hx, neg_add_cancel, mPow_zero hx]
  exact eq_inv_of_mul_eq_one_left hmul

lemma mPow_inv (q : ℚ) {x : N} (hx : mLt (mConst 0) x) :
    mPow q (mInv x) = mInv (mPow q x) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hinv_pos : mLt (mConst 0) (mInv x) := by
    have h0 : (0 : N) < x⁻¹ := inv_pos.mpr hx
    exact h0
  have hmul : mPow q x⁻¹ * mPow q x = 1 := by
    change mMul (mPow q (mInv x)) (mPow q x) = mConst 1
    rw [← mPow_mul q hinv_pos hx]
    have h1 : mMul (mInv x) x = mConst 1 := inv_mul_cancel₀ hx.2.symm
    rw [h1]
    have h2 := anBot_transfer_forall (N := N)
      ((anBotPowTerm q (anBotConstTerm (α := Fin 1) 1)).equal (anBotConstTerm 1))
      (fun _ ↦ by simp [mPow_real]) ![mConst 0]
    simpa using h2
  exact eq_inv_of_mul_eq_one_left hmul

lemma mPow_mConst (q : ℚ) {r : ℝ} (hr : 0 < r) :
    mPow q (mConst (N := N) r) = mConst (r ^ (q : ℝ)) := by
  have h := anBot_transfer_forall (N := N)
    ((anBotPowTerm q (anBotConstTerm (α := Fin 1) r)).equal (anBotConstTerm (r ^ (q : ℝ))))
    (fun _ ↦ by simp [mPow_real, hr]) ![mConst 0]
  simpa using h

lemma mPow_le_mPow_of_pos {q : ℚ} (hq : 0 < q) {x y : N} (hx : mLt (mConst 0) x) (hxy : mLe x y) :
    mLe (mPow q x) (mPow q y) := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 2)) ⊓
      anBotLeForm (Term.var 0) (Term.var 1)).imp
      (anBotLeForm (anBotPowTerm q (Term.var 0)) (anBotPowTerm q (Term.var 1))))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm, realize_anBotLeForm,
        realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var, mLt_real, mLe_real,
        mConst_real, mPow_real]
      rintro ⟨h0, hle⟩
      simp only [h0, lt_of_lt_of_le h0 hle, ↓reduceIte]
      exact Real.rpow_le_rpow h0.le hle (by exact_mod_cast hq.le)) ![x, y]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm, realize_anBotLeForm,
    realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h ⟨hx, hxy⟩

lemma mPow_lt_mPow_of_pos {q : ℚ} (hq : 0 < q) {x y : N} (hx : mLt (mConst 0) x) (hxy : mLt x y) :
    mLt (mPow q x) (mPow q y) := by
  have h := anBot_transfer_forall
    ((anBotLtForm (anBotConstTerm 0) (Term.var (0 : Fin 2)) ⊓
      anBotLtForm (Term.var 0) (Term.var 1)).imp
      (anBotLtForm (anBotPowTerm q (Term.var 0)) (anBotPowTerm q (Term.var 1))))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm,
        realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var, mLt_real,
        mConst_real, mPow_real]
      rintro ⟨h0, hlt⟩
      simp only [h0, h0.trans hlt, ↓reduceIte]
      exact Real.rpow_lt_rpow h0.le hlt (by exact_mod_cast hq)) ![x, y]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm,
    realize_anBotPowTerm, realize_anBotConstTerm, Term.realize_var] at h
  exact h ⟨hx, hxy⟩

lemma mPow_le_mPow_of_neg {q : ℚ} (hq : q < 0) {x y : N} (hx : mLt (mConst 0) x) (hxy : mLe x y) :
    mLe (mPow q y) (mPow q x) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hy : (0 : N) < y := lt_of_lt_of_le hx hxy
  have h1 : mPow (-q) x ≤ mPow (-q) y := mPow_le_mPow_of_pos (neg_pos.mpr hq) hx hxy
  have hpx : (0 : N) < mPow (-q) x := mPow_pos (-q) hx
  have h2 : (mPow (-q) y)⁻¹ ≤ (mPow (-q) x)⁻¹ := inv_anti₀ hpx h1
  have hq_eq : ∀ z : N, mLt (mConst 0) z → mPow q z = (mPow (-q) z)⁻¹ := fun z hz ↦ by
    change mPow q z = mInv (mPow (-q) z)
    have := mPow_neg_exp (-q) hz; simpa using this
  rwa [hq_eq y hy, hq_eq x hx]

lemma mPow_natCast (k : ℕ) {x : N} (hx : mLt (mConst 0) x) :
    mPow (k : ℚ) x =
      @HPow.hPow N ℕ N (@instHPow N ℕ (anPowerBotField N).toMonoid.toPow) x k := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  induction k with
  | zero =>
    change mPow 0 x = mConst 1
    exact mPow_zero hx
  | succ k ih =>
    rw [Nat.cast_succ, mPow_add_exp _ 1 hx, mPow_one hx, pow_succ]
    change mMul (mPow (k : ℚ) x) x = x ^ k * x
    rw [ih]; rfl

end ModelInstances

end Real

end
