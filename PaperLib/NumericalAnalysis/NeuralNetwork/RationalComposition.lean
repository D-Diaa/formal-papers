module

public import PaperLib.NumericalAnalysis.NeuralNetwork.RationalActivation

/-!
# Serial Composition, Depth Extension, and Arithmetic Gadgets for Rational Networks

Serial composition (`comp`), output identity depth padding (`extendDepth`), and exact scalar
arithmetic gadgets (`mulNet`, `divNet`) for `NeuralNetwork.RationalANNChain` and
`NeuralNetwork.RationalANN` under standard Lean axioms:

1. **Serial composition**: `RationalANNChain.prependComp`, `RationalANNChain.comp`,
   `RationalANN.comp` with realization, forward well-definedness, width/degree invariants, exact
   affine splice identity (`affineParamCount_comp`), additive splice bounds
   (`paramCount_comp_le_add`, `nonzeroParamCount_comp_le_dimAt`), and positive-dimension
   multiplicative bounds (`paramCount_comp_le`).
2. **Depth extension**: `RationalANNChain.extendOne`, `RationalANNChain.extendDepth`,
   `RationalANN.extendDepth` with realization/well-definedness invariance and exact sparse and
   dense parameter increments.
3. **Arithmetic gadgets**: `RationalANN.mulNet` and `RationalANN.divNet` realizing exact
   multiplication and division with sharp degree and well-definedness invariants.
-/

public section

namespace NeuralNetwork

/-! ### Serial Composition and Depth Extension -/
section CompositionAndDepthExtension

namespace RationalANNChain

/-- Splice an `AffineLayer m k` before the first layer of a `RationalANNChain k n`. -/
def prependComp : {m k n : ℕ} → RationalANNChain k n → AffineLayer m k → RationalANNChain m n
  | _, _, _, single L₁, L₂ => single (L₁.comp L₂)
  | _, _, _, cons head₁ tail₁, L₂ => cons (head₁.prependAffine L₂) tail₁

@[simp, grind =] lemma length_prependComp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) : (c₁.prependComp L₂).length = c₁.length := by
  cases c₁ <;> simp [prependComp]

@[simp, grind =] lemma dimAt_prependComp_succ {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) (i : ℕ) : (c₁.prependComp L₂).dimAt (i + 1) = c₁.dimAt (i + 1) := by
  cases c₁ with | single _ => cases i <;> simp [prependComp] | cons _ _ => simp [prependComp]

@[simp, grind =] lemma maxNumDeg_prependComp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) : (c₁.prependComp L₂).maxNumDeg = c₁.maxNumDeg := by
  cases c₁ <;> simp [prependComp]

@[simp, grind =] lemma maxDenDeg_prependComp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) : (c₁.prependComp L₂).maxDenDeg = c₁.maxDenDeg := by
  cases c₁ <;> simp [prependComp]

@[simp, grind =] lemma actParamCount_prependComp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) : (c₁.prependComp L₂).actParamCount = c₁.actParamCount := by
  cases c₁ <;> simp [prependComp]

@[simp, grind =] theorem realize_prependComp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) (x : Fin m → ℝ) :
    (c₁.prependComp L₂).realize x = c₁.realize (L₂.eval x) := by cases c₁ <;> simp [prependComp]

@[simp, grind =] theorem wellDefinedAt_prependComp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) (x : Fin m → ℝ) :
    (c₁.prependComp L₂).WellDefinedAt x ↔ c₁.WellDefinedAt (L₂.eval x) := by
  cases c₁ <;> simp [prependComp]

private lemma nonzeroAffineParamCount_prependComp_le {m k n : ℕ} (c₁ : RationalANNChain k n)
    (L₂ : AffineLayer m k) :
    (c₁.prependComp L₂).nonzeroAffineParamCount ≤
      c₁.nonzeroAffineParamCount + c₁.dimAt 1 * (m + 1) := by
  cases c₁ with
  | single L₁ =>
    simpa [prependComp] using le_trans (L₁.comp L₂).nonzeroParamCount_le_paramCount
      (by simp only [AffineLayer.paramCount_eq]; exact Nat.le_add_left _ _)
  | cons head₁ _ =>
    have hle := (head₁.affine.comp L₂).nonzeroParamCount_le_paramCount
    simp only [prependComp, nonzeroAffineParamCount_cons, AffineLayer.paramCount_eq,
      RationalLayer.nonzeroAffineParamCount_prependAffine, dimAt_cons_succ, dimAt_zero] at hle ⊢
    omega

/-- Serial composition `c₁.comp c₂` splicing the terminal affine layer of `c₂` into the first
affine layer of `c₁`. -/
def comp {m k n : ℕ} (c₁ : RationalANNChain k n) :
    RationalANNChain m k → RationalANNChain m n
  | single L₂ => c₁.prependComp L₂
  | cons head₂ tail₂ => cons head₂ (c₁.comp tail₂)

@[simp, grind =] lemma comp_single {m k n : ℕ} (c₁ : RationalANNChain k n) (L₂ : AffineLayer m k) :
    c₁.comp (single L₂) = c₁.prependComp L₂ := by simp [comp]

@[simp, grind =] lemma comp_cons {m r k n : ℕ} (c₁ : RationalANNChain k n)
    (h₂ : RationalLayer m r) (t₂ : RationalANNChain r k) :
    c₁.comp (cons h₂ t₂) = cons h₂ (c₁.comp t₂) := by simp [comp]

@[simp, grind =] theorem length_comp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (c₂ : RationalANNChain m k) : (c₁.comp c₂).length = c₁.length + c₂.length - 1 := by
  induction c₂ with
  | single _ => simp
  | cons _ tail₂ ih => have := c₁.one_le_length; have := tail₂.one_le_length; simp [ih]; omega

theorem dimAt_comp {m k n : ℕ} (c₁ : RationalANNChain k n) (c₂ : RationalANNChain m k) (i : ℕ) :
    (c₁.comp c₂).dimAt i =
      if i < c₂.length then c₂.dimAt i else c₁.dimAt (i + 1 - c₂.length) := by
  induction c₂ generalizing i with
  | single _ => cases i <;> simp
  | cons _ tail₂ ih =>
    cases i with | zero => simp | succ i' =>
      simp only [comp_cons, dimAt_cons_succ, length_cons, ih]
      by_cases h : i' < tail₂.length <;> simp [h]

@[simp, grind =] theorem maxNumDeg_comp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (c₂ : RationalANNChain m k) : (c₁.comp c₂).maxNumDeg = max c₁.maxNumDeg c₂.maxNumDeg := by
  induction c₂ with | single _ => simp | cons _ _ ih => simp [ih]; omega

@[simp, grind =] theorem maxDenDeg_comp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (c₂ : RationalANNChain m k) : (c₁.comp c₂).maxDenDeg = max c₁.maxDenDeg c₂.maxDenDeg := by
  induction c₂ with | single _ => simp | cons _ _ ih => simp [ih]; omega

@[simp, grind =] theorem actParamCount_comp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (c₂ : RationalANNChain m k) :
    (c₁.comp c₂).actParamCount = c₁.actParamCount + c₂.actParamCount := by
  induction c₂ with | single _ => simp | cons _ _ ih => simp [ih]; omega

@[simp, grind =] theorem realize_comp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (c₂ : RationalANNChain m k) (x : Fin m → ℝ) :
    (c₁.comp c₂).realize x = c₁.realize (c₂.realize x) := by
  induction c₂ with | single _ => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem wellDefinedAt_comp {m k n : ℕ} (c₁ : RationalANNChain k n)
    (c₂ : RationalANNChain m k) (x : Fin m → ℝ) :
    (c₁.comp c₂).WellDefinedAt x ↔ c₂.WellDefinedAt x ∧ c₁.WellDefinedAt (c₂.realize x) := by
  induction c₂ with | single _ => simp | cons _ _ ih => simp [ih, and_assoc]

private def lastInDim : {m n : ℕ} → RationalANNChain m n → ℕ
  | m, _, single _ => m | _, _, cons _ tail => lastInDim tail

private lemma lastInDim_eq_dimAt {m n : ℕ} (c : RationalANNChain m n) :
    lastInDim c = c.dimAt (c.length - 1) := by
  induction c with
  | single _ => simp [lastInDim]
  | cons _ tail ih =>
    have := tail.one_le_length
    rw [lastInDim, ih, length_cons, show tail.length + 1 - 1 = (tail.length - 1) + 1 by omega,
      dimAt_cons_succ]

private lemma affineParamCount_comp_chain :
    ∀ {m k n : ℕ} (c₁ : RationalANNChain k n) (c₂ : RationalANNChain m k),
      (c₁.comp c₂).affineParamCount + c₁.dimAt 1 * (k + 1) + k * (lastInDim c₂ + 1) =
        c₁.affineParamCount + c₂.affineParamCount + c₁.dimAt 1 * (lastInDim c₂ + 1)
  | m, k, _, c₁, single L₂ => by
    have hpre : (c₁.prependComp L₂).affineParamCount + c₁.dimAt 1 * (k + 1) =
        c₁.affineParamCount + c₁.dimAt 1 * (m + 1) := by
      cases c₁ with
      | single _ => simp [prependComp]; ring
      | cons _ _ => simp [prependComp]; ring
    simp only [comp_single, lastInDim, affineParamCount_single]; omega
  | _, _, _, c₁, cons _ tail₂ => by
    have ih := affineParamCount_comp_chain c₁ tail₂
    simp only [comp_cons, affineParamCount_cons, lastInDim] at ih ⊢; omega

private lemma nonzeroAffineParamCount_comp_le_chain :
    ∀ {m k n : ℕ} (c₁ : RationalANNChain k n) (c₂ : RationalANNChain m k),
      (c₁.comp c₂).nonzeroAffineParamCount ≤
        c₁.nonzeroAffineParamCount + c₂.nonzeroAffineParamCount +
          c₁.dimAt 1 * (lastInDim c₂ + 1)
  | _, _, _, c₁, single L₂ =>
    le_trans (nonzeroAffineParamCount_prependComp_le c₁ L₂) (by simp [lastInDim])
  | _, _, _, c₁, cons head₂ tail₂ => by
    have := Nat.add_le_add_left (nonzeroAffineParamCount_comp_le_chain c₁ tail₂)
      head₂.nonzeroAffineParamCount
    simp only [comp_cons, nonzeroAffineParamCount_cons, lastInDim]; omega

private lemma first_layer_params_le :
    ∀ {m n : ℕ} (c : RationalANNChain m n), c.dimAt 1 * (m + 1) ≤ c.affineParamCount
  | _, _, single _ | _, _, cons _ _ => by simp

private lemma last_layer_params_le :
    ∀ {m n : ℕ} (c : RationalANNChain m n), n * (lastInDim c + 1) ≤ c.affineParamCount
  | _, _, single _ => by simp [lastInDim]
  | _, _, cons _ tail => by
    have := last_layer_params_le tail; simp only [lastInDim, affineParamCount_cons]; omega

/-- Append one width-`n` identity rational layer `(I_n, 0)` with activation `idAct` at the
output of a `RationalANNChain m n`. -/
def extendOne : {m n : ℕ} → RationalANNChain m n → RationalANNChain m n
  | _, _, single L => cons (RationalLayer.shared L RationalActivation.idAct) (single ⟨1, 0⟩)
  | _, _, cons head tail => cons head (extendOne tail)

lemma length_extendOne {m n : ℕ} (c : RationalANNChain m n) :
    c.extendOne.length = c.length + 1 := by
  induction c with | single _ => simp [extendOne] | cons _ _ ih => simp [extendOne, ih]

lemma dimAt_extendOne_lt {m n : ℕ} (c : RationalANNChain m n) {k : ℕ}
    (hk : k ≤ c.length) : c.extendOne.dimAt k = c.dimAt k := by
  induction c generalizing k with
  | single _ => match k with | 0 | 1 => simp [extendOne] | _ + 2 => simp at hk
  | cons _ _ ih => cases k with
    | zero => simp [extendOne]
    | succ _ => simp only [extendOne, dimAt_cons_succ]; exact ih (by simp at hk; omega)

lemma maxNumDeg_extendOne_le {m n : ℕ} (c : RationalANNChain m n) :
    c.extendOne.maxNumDeg ≤ max 1 c.maxNumDeg := by
  induction c with
  | single L =>
    simpa [extendOne] using le_trans (RationalLayer.maxNumDeg_shared_le L _) (by simp)
  | cons _ _ ih => simp only [extendOne, maxNumDeg_cons] at ih ⊢; omega

lemma maxDenDeg_extendOne {m n : ℕ} (c : RationalANNChain m n) :
    c.extendOne.maxDenDeg = c.maxDenDeg := by
  induction c with
  | single L => simp [extendOne, RationalLayer.maxDenDeg_shared_zero L]
  | cons _ _ ih => simp [extendOne, ih]

lemma affineParamCount_extendOne {m n : ℕ} (c : RationalANNChain m n) :
    c.extendOne.affineParamCount = c.affineParamCount + n * (n + 1) := by
  induction c with | single _ => simp [extendOne] | cons _ _ ih => simp [extendOne, ih]; omega

lemma actParamCount_extendOne {m n : ℕ} (c : RationalANNChain m n) :
    c.extendOne.actParamCount = c.actParamCount + 3 * n := by
  induction c with
  | single _ => simp [extendOne, RationalActivation.paramCount_eq, mul_comm]
  | cons _ _ ih => simp [extendOne, ih]; omega

lemma nonzeroAffineParamCount_extendOne {m n : ℕ} (c : RationalANNChain m n) :
    c.extendOne.nonzeroAffineParamCount = c.nonzeroAffineParamCount + n := by
  induction c with | single _ => simp [extendOne] | cons _ _ ih => simp [extendOne, ih]; omega

theorem realize_extendOne {m n : ℕ} (c : RationalANNChain m n) (x : Fin m → ℝ) :
    c.extendOne.realize x = c.realize x := by
  induction c with
  | single _ => ext i; simp [extendOne, AffineLayer.eval_def]
  | cons _ _ ih => simp [extendOne, ih]

theorem wellDefinedAt_extendOne {m n : ℕ} (c : RationalANNChain m n) (x : Fin m → ℝ) :
    c.extendOne.WellDefinedAt x ↔ c.WellDefinedAt x := by
  induction c with
  | single _ =>
    simp only [extendOne, wellDefinedAt_cons, wellDefinedAt_single, and_true,
      RationalLayer.wellDefinedAt_shared, RationalActivation.eval_denPoly_idAct]
    exact ⟨fun _ ↦ trivial, fun _ _ ↦ one_ne_zero⟩
  | cons _ _ ih => simp [extendOne, ih]

/-- Extend the depth of a `RationalANNChain m n` by `d` output identity layers (`idAct`). -/
def extendDepth {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) : RationalANNChain m n :=
  Nat.rec c (fun _ acc ↦ acc.extendOne) d

@[simp, grind =] lemma extendDepth_zero {m n : ℕ} (c : RationalANNChain m n) :
    c.extendDepth 0 = c := by simp [extendDepth]

@[simp, grind =] lemma extendDepth_succ {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) :
    c.extendDepth (d + 1) = (c.extendDepth d).extendOne := by simp [extendDepth]

@[simp, grind =] lemma length_extendDepth {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) :
    (c.extendDepth d).length = c.length + d := by
  induction d with | zero => simp | succ _ ih => rw [extendDepth_succ, length_extendOne, ih]; omega

private lemma dimAt_extendDepth_le {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < (c.extendDepth d).length) :
    (c.extendDepth d).dimAt k ≤ max c.maxHiddenWidth n := by
  induction d with
  | zero => exact le_trans (c.dimAt_le_maxHiddenWidth hk₁ hk₂) (le_max_left _ _)
  | succ d' ih =>
    rw [extendDepth_succ, length_extendOne] at hk₂
    by_cases hle : k ≤ (c.extendDepth d').length
    · rw [extendDepth_succ, dimAt_extendOne_lt _ hle]
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · exact ih hlt
      · rw [dimAt_length]; exact le_max_right _ _
    · omega

private lemma hasPosDims_extendDepth {m n : ℕ} (d : ℕ) {c : RationalANNChain m n}
    (hc : c.HasPosDims) : (c.extendDepth d).HasPosDims := by
  induction d with
  | zero => exact hc
  | succ d' ih =>
    rw [hasPosDims_iff] at ih ⊢; intro k hk; rw [extendDepth_succ, length_extendOne] at hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact (dimAt_extendOne_lt _ (Nat.lt_succ_iff.mp hlt)).symm ▸ ih k (Nat.lt_succ_iff.mp hlt)
    · rw [extendDepth_succ, ← length_extendOne, dimAt_length]; exact outDim_pos_of_hasPosDims hc

@[simp, grind =] lemma maxDenDeg_extendDepth {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) :
    (c.extendDepth d).maxDenDeg = c.maxDenDeg := by
  induction d with | zero => simp | succ _ ih => simp [maxDenDeg_extendOne, ih]

lemma maxNumDeg_extendDepth_le {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) :
    (c.extendDepth d).maxNumDeg ≤ max 1 c.maxNumDeg := by
  induction d with
  | zero => exact le_max_right _ _
  | succ _ ih => exact le_trans (maxNumDeg_extendOne_le _) (max_le (le_max_left _ _) ih)

@[simp, grind =] lemma affineParamCount_extendDepth {m n : ℕ} (d : ℕ)
    (c : RationalANNChain m n) :
    (c.extendDepth d).affineParamCount = c.affineParamCount + d * (n * (n + 1)) := by
  induction d with | zero => simp | succ _ ih => simp [affineParamCount_extendOne, ih]; ring

@[simp, grind =] lemma actParamCount_extendDepth {m n : ℕ} (d : ℕ) (c : RationalANNChain m n) :
    (c.extendDepth d).actParamCount = c.actParamCount + 3 * d * n := by
  induction d with | zero => simp | succ _ ih => simp [actParamCount_extendOne, ih]; ring

@[simp, grind =] lemma nonzeroAffineParamCount_extendDepth {m n : ℕ} (d : ℕ)
    (c : RationalANNChain m n) :
    (c.extendDepth d).nonzeroAffineParamCount = c.nonzeroAffineParamCount + d * n := by
  induction d with
  | zero => simp
  | succ _ ih => simp [nonzeroAffineParamCount_extendOne, ih]; ring

@[simp, grind =] theorem realize_extendDepth {m n : ℕ} (d : ℕ) (c : RationalANNChain m n)
    (x : Fin m → ℝ) : (c.extendDepth d).realize x = c.realize x := by
  induction d with | zero => simp | succ _ ih => simp [realize_extendOne, ih]

@[simp, grind =] theorem wellDefinedAt_extendDepth {m n : ℕ} (d : ℕ) (c : RationalANNChain m n)
    (x : Fin m → ℝ) : (c.extendDepth d).WellDefinedAt x ↔ c.WellDefinedAt x := by
  induction d with | zero => simp | succ _ ih => simp [wellDefinedAt_extendOne, ih]

end RationalANNChain

namespace RationalANN

/-! #### Serial Composition (`comp`) -/

/-- Serial composition `Φ₁.comp Φ₂ h` of two compatible `RationalANN`s (`Φ₁.inDim = Φ₂.outDim`),
splicing the final affine layer of `Φ₂` into the first affine transformation of `Φ₁`. -/
@[expose] def comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) : RationalANN :=
  ⟨Φ₂.inDim, Φ₁.outDim, (Φ₁.chain.cast h rfl).comp Φ₂.chain⟩

@[simp, grind =] lemma inDim_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).inDim = Φ₂.inDim := rfl

@[simp, grind =] lemma outDim_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).outDim = Φ₁.outDim := rfl

@[simp, grind =] theorem length_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).length = Φ₁.length + Φ₂.length - 1 := by simp [comp, length_def]

@[simp, grind =] theorem hiddenLength_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).hiddenLength = Φ₁.hiddenLength + Φ₂.hiddenLength := by
  have := Φ₁.one_le_length; have := Φ₂.one_le_length
  rw [hiddenLength_def, Φ₁.hiddenLength_def, Φ₂.hiddenLength_def, length_comp]; omega

theorem dimAt_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) (k : ℕ) :
    (Φ₁.comp Φ₂ h).dimAt k =
      if k < Φ₂.length then Φ₂.dimAt k else Φ₁.dimAt (k + 1 - Φ₂.length) := by
  simp [comp, RationalANNChain.dimAt_comp, dimAt_def, length_def]

@[simp, grind =] theorem maxHiddenWidth_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).maxHiddenWidth = max Φ₁.maxHiddenWidth Φ₂.maxHiddenWidth := by
  have := Φ₁.one_le_length; have := Φ₂.one_le_length
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂; rw [length_comp] at hk₂; rw [dimAt_comp]
    split_ifs with hlt
    · exact le_trans (Φ₂.dimAt_le_maxHiddenWidth hk₁ hlt) (le_max_right _ _)
    · exact le_trans (Φ₁.dimAt_le_maxHiddenWidth (by omega) (by omega)) (le_max_left _ _)
  · rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
    have hd : (Φ₁.comp Φ₂ h).dimAt (k + Φ₂.length - 1) = Φ₁.dimAt k := by
      rw [dimAt_comp, ite_eq_right_iff.mpr (by omega)]; congr 1; omega
    exact hd ▸ (Φ₁.comp Φ₂ h).dimAt_le_maxHiddenWidth (by omega) (by rw [length_comp]; omega)
  · rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
    have hd : (Φ₁.comp Φ₂ h).dimAt k = Φ₂.dimAt k := by
      rw [dimAt_comp, ite_eq_left_iff.mpr (by omega)]
    exact hd ▸ (Φ₁.comp Φ₂ h).dimAt_le_maxHiddenWidth hk₁ (by rw [length_comp]; omega)

@[simp, grind =] theorem maxNumDeg_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).maxNumDeg = max Φ₁.maxNumDeg Φ₂.maxNumDeg := by simp [comp, maxNumDeg_def]

@[simp, grind =] theorem maxDenDeg_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).maxDenDeg = max Φ₁.maxDenDeg Φ₂.maxDenDeg := by simp [comp, maxDenDeg_def]

@[simp, grind =] theorem maxActDeg_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).maxActDeg = max Φ₁.maxActDeg Φ₂.maxActDeg := by
  rw [maxActDeg_eq_max, maxNumDeg_comp, maxDenDeg_comp, Φ₁.maxActDeg_eq_max, Φ₂.maxActDeg_eq_max]
  omega

theorem hasPosDims_comp {Φ₁ Φ₂ : RationalANN} (h : Φ₁.inDim = Φ₂.outDim)
    (h₁ : Φ₁.HasPosDims) (h₂ : Φ₂.HasPosDims) : (Φ₁.comp Φ₂ h).HasPosDims := by
  rw [hasPosDims_iff] at h₁ h₂ ⊢; intro k hk; rw [length_comp] at hk; rw [dimAt_comp]
  split_ifs with hlt
  · exact h₂ k hlt.le
  · have := Φ₂.one_le_length; exact h₁ (k + 1 - Φ₂.length) (by omega)

@[simp, grind =] theorem actParamCount_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).actParamCount = Φ₁.actParamCount + Φ₂.actParamCount := by
  simp [comp, actParamCount_def]

/-- Exact affine parameter count identity for serial composition of `RationalANN`s. -/
theorem affineParamCount_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).affineParamCount + Φ₁.dimAt 1 * (Φ₁.inDim + 1) +
        Φ₂.outDim * (Φ₂.dimAt (Φ₂.length - 1) + 1) =
      Φ₁.affineParamCount + Φ₂.affineParamCount +
        Φ₁.dimAt 1 * (Φ₂.dimAt (Φ₂.length - 1) + 1) := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩; rcases Φ₂ with ⟨m₂, n₂, c₂⟩; cases h
  have hex := RationalANNChain.affineParamCount_comp_chain c₁ c₂
  rw [RationalANNChain.lastInDim_eq_dimAt] at hex
  simpa [comp, affineParamCount_def, dimAt_def, length_def] using hex

/-- Unconditional additive splice bound for dense affine parameters under composition. -/
theorem affineParamCount_comp_le_add (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).affineParamCount ≤
      Φ₁.affineParamCount + Φ₂.affineParamCount +
        Φ₁.dimAt 1 * (Φ₂.dimAt (Φ₂.length - 1) + 1) := by
  have := affineParamCount_comp Φ₁ Φ₂ h; omega

/-- Unconditional additive splice bound for total dense parameters under composition. -/
theorem paramCount_comp_le_add (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).paramCount ≤
      Φ₁.paramCount + Φ₂.paramCount + Φ₁.dimAt 1 * (Φ₂.dimAt (Φ₂.length - 1) + 1) := by
  rw [paramCount_def, paramCount_def, paramCount_def, actParamCount_comp]
  have := affineParamCount_comp_le_add Φ₁ Φ₂ h; omega

/-- Unconditional additive splice bound for sparse affine parameters under composition. -/
theorem nonzeroAffineParamCount_comp_le_dimAt (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).nonzeroAffineParamCount ≤
      Φ₁.nonzeroAffineParamCount + Φ₂.nonzeroAffineParamCount +
        Φ₁.dimAt 1 * (Φ₂.dimAt (Φ₂.length - 1) + 1) := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩; rcases Φ₂ with ⟨m₂, n₂, c₂⟩; cases h
  have hle := RationalANNChain.nonzeroAffineParamCount_comp_le_chain c₁ c₂
  rw [RationalANNChain.lastInDim_eq_dimAt] at hle
  simpa [comp, nonzeroAffineParamCount_def, dimAt_def, length_def] using hle

/-- Unconditional additive splice bound for total sparse parameters under composition. -/
theorem nonzeroParamCount_comp_le_dimAt (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).nonzeroParamCount ≤
      Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount +
        Φ₁.dimAt 1 * (Φ₂.dimAt (Φ₂.length - 1) + 1) := by
  rw [nonzeroParamCount_def, nonzeroParamCount_def, nonzeroParamCount_def, actParamCount_comp]
  have := nonzeroAffineParamCount_comp_le_dimAt Φ₁ Φ₂ h; omega

/-- Multiplicative affine parameter bound for serial composition with positive dimensions. -/
theorem affineParamCount_comp_le {Φ₁ Φ₂ : RationalANN} (h : Φ₁.inDim = Φ₂.outDim)
    (h₁ : Φ₁.HasPosDims) (h₂ : Φ₂.HasPosDims) :
    (Φ₁.comp Φ₂ h).affineParamCount ≤ Φ₁.affineParamCount * Φ₂.affineParamCount := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩; rcases Φ₂ with ⟨m₂, n₂, c₂⟩; cases h
  have hex := RationalANNChain.affineParamCount_comp_chain c₁ c₂
  have hx1 := RationalANNChain.first_layer_params_le c₁
  have hx2 := RationalANNChain.last_layer_params_le c₂
  rw [hasPosDims_mk] at h₁ h₂
  have ha : 1 ≤ c₁.dimAt 1 := (c₁.hasPosDims_iff.mp h₁) 1 c₁.one_le_length
  have hk : 1 ≤ m₁ := RationalANNChain.inDim_pos_of_hasPosDims h₁
  set X₁ := c₁.dimAt 1 * (m₁ + 1); set X₂ := m₁ * (RationalANNChain.lastInDim c₂ + 1)
  have hcross : c₁.dimAt 1 * (RationalANNChain.lastInDim c₂ + 1) ≤ X₁ * X₂ :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos m₁)) (Nat.le_mul_of_pos_left _ hk)
  set R₁ := c₁.affineParamCount - X₁; set R₂ := c₂.affineParamCount - X₂
  have hp1 : c₁.affineParamCount = R₁ + X₁ := (Nat.sub_add_cancel hx1).symm
  have hp2 : c₂.affineParamCount = R₂ + X₂ := (Nat.sub_add_cancel hx2).symm
  have hcomp : (c₁.comp c₂).affineParamCount =
      R₁ + R₂ + c₁.dimAt 1 * (RationalANNChain.lastInDim c₂ + 1) := by omega
  have : R₁ ≤ R₁ * X₂ := Nat.le_mul_of_pos_right R₁ (Nat.mul_pos hk (Nat.succ_pos _))
  have : R₂ ≤ X₁ * R₂ := Nat.le_mul_of_pos_left R₂ (Nat.mul_pos ha (Nat.succ_pos m₁))
  simp only [comp, RationalANNChain.cast_rfl, affineParamCount_mk]
  rw [hcomp, hp1, hp2]; nlinarith

/-- Multiplicative dense parameter bound for serial composition with positive dimensions. -/
theorem paramCount_comp_le {Φ₁ Φ₂ : RationalANN} (h : Φ₁.inDim = Φ₂.outDim)
    (h₁ : Φ₁.HasPosDims) (h₂ : Φ₂.HasPosDims) :
    (Φ₁.comp Φ₂ h).paramCount ≤ Φ₁.paramCount * Φ₂.paramCount := by
  rw [paramCount_def, paramCount_def, paramCount_def, actParamCount_comp]
  have haff := affineParamCount_comp_le h h₁ h₂
  have hp1 : 1 ≤ Φ₁.affineParamCount := le_trans
    (Nat.mul_pos ((Φ₁.hasPosDims_iff.mp h₁) 1 Φ₁.one_le_length) (Nat.succ_pos _))
    (by rw [Φ₁.affineParamCount_def, Φ₁.dimAt_def]; exact RationalANNChain.first_layer_params_le _)
  have hp2 : 1 ≤ Φ₂.affineParamCount := le_trans
    (Nat.mul_pos ((Φ₂.hasPosDims_iff.mp h₂) 1 Φ₂.one_le_length) (Nat.succ_pos _))
    (by rw [Φ₂.affineParamCount_def, Φ₂.dimAt_def]; exact RationalANNChain.first_layer_params_le _)
  have : Φ₁.actParamCount ≤ Φ₁.actParamCount * Φ₂.affineParamCount := Nat.le_mul_of_pos_right _ hp2
  have : Φ₂.actParamCount ≤ Φ₁.affineParamCount * Φ₂.actParamCount := Nat.le_mul_of_pos_left _ hp1
  nlinarith

@[simp, grind =] theorem realize_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim)
    (x : Fin Φ₂.inDim → ℝ) :
    (Φ₁.comp Φ₂ h).realize x = Φ₁.realize (castVec h (Φ₂.realize x)) := by
  simp [comp, realize_def]

@[simp, grind =] theorem wellDefinedAt_comp (Φ₁ Φ₂ : RationalANN) (h : Φ₁.inDim = Φ₂.outDim)
    (x : Fin Φ₂.inDim → ℝ) :
    (Φ₁.comp Φ₂ h).WellDefinedAt x ↔
      Φ₂.WellDefinedAt x ∧ Φ₁.WellDefinedAt (castVec h (Φ₂.realize x)) := by
  simp [comp, wellDefinedAt_def, realize_def]

theorem wellDefinedOn_comp {Φ₁ Φ₂ : RationalANN} (h : Φ₁.inDim = Φ₂.outDim)
    {s₁ : Set (Fin Φ₁.inDim → ℝ)} {s₂ : Set (Fin Φ₂.inDim → ℝ)}
    (hw₁ : Φ₁.WellDefinedOn s₁) (hw₂ : Φ₂.WellDefinedOn s₂)
    (hmap : ∀ x ∈ s₂, castVec h (Φ₂.realize x) ∈ s₁) :
    (Φ₁.comp Φ₂ h).WellDefinedOn s₂ :=
  ((Φ₁.comp Φ₂ h).wellDefinedOn_def s₂).mpr fun x hx ↦
    (wellDefinedAt_comp Φ₁ Φ₂ h x).mpr
      ⟨(Φ₂.wellDefinedOn_def s₂).mp hw₂ x hx, (Φ₁.wellDefinedOn_def s₁).mp hw₁ _ (hmap x hx)⟩

/-! #### Depth Extension (`extendDepth`) -/

/-- Pad the depth of a `RationalANN` by appending `d` width-`Φ.outDim` identity rational
layers (`idAct`) at the output. -/
@[expose] def extendDepth (d : ℕ) (Φ : RationalANN) : RationalANN :=
  ⟨Φ.inDim, Φ.outDim, Φ.chain.extendDepth d⟩

@[simp, grind =] lemma inDim_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).inDim = Φ.inDim := rfl

@[simp, grind =] lemma outDim_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).outDim = Φ.outDim := rfl

@[simp, grind =] lemma length_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).length = Φ.length + d := by simp [extendDepth, length_def]

@[simp, grind =] lemma hiddenLength_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).hiddenLength = Φ.hiddenLength + d := by
  have := Φ.one_le_length; rw [hiddenLength_def, Φ.hiddenLength_def, length_extendDepth]; omega

lemma maxHiddenWidth_extendDepth_le (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).maxHiddenWidth ≤ max Φ.maxHiddenWidth Φ.outDim := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂; rw [length_extendDepth, Φ.length_def] at hk₂
  have hsub := RationalANNChain.dimAt_extendDepth_le d Φ.chain hk₁
    (by rw [RationalANNChain.length_extendDepth]; exact hk₂)
  simpa [extendDepth, dimAt_mk, Φ.maxHiddenWidth_def, Φ.length_def, Φ.dimAt_def,
    RationalANNChain.maxHiddenWidth_def, Finset.sup_congr rfl fun _ _ ↦ Φ.dimAt_def _] using hsub

lemma maxNumDeg_extendDepth_le (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).maxNumDeg ≤ max 1 Φ.maxNumDeg := by
  simpa [extendDepth, maxNumDeg_def] using RationalANNChain.maxNumDeg_extendDepth_le d Φ.chain

@[simp, grind =] lemma maxDenDeg_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).maxDenDeg = Φ.maxDenDeg := by simp [extendDepth, maxDenDeg_def]

@[simp, grind =] lemma affineParamCount_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).affineParamCount =
      Φ.affineParamCount + d * (Φ.outDim * (Φ.outDim + 1)) := by
  simp [extendDepth, affineParamCount_def]

@[simp, grind =] lemma actParamCount_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).actParamCount = Φ.actParamCount + 3 * d * Φ.outDim := by
  simp [extendDepth, actParamCount_def]

@[simp, grind =] lemma paramCount_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).paramCount = Φ.paramCount + d * (Φ.outDim * (Φ.outDim + 4)) := by
  rw [paramCount_def, Φ.paramCount_def, affineParamCount_extendDepth, actParamCount_extendDepth]
  ring

@[simp, grind =] lemma nonzeroAffineParamCount_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).nonzeroAffineParamCount = Φ.nonzeroAffineParamCount + d * Φ.outDim := by
  simp [extendDepth, nonzeroAffineParamCount_def]

@[simp, grind =] lemma nonzeroParamCount_extendDepth (d : ℕ) (Φ : RationalANN) :
    (Φ.extendDepth d).nonzeroParamCount = Φ.nonzeroParamCount + 4 * d * Φ.outDim := by
  rw [nonzeroParamCount_def, Φ.nonzeroParamCount_def, nonzeroAffineParamCount_extendDepth,
    actParamCount_extendDepth]; ring

@[simp, grind =] theorem realize_extendDepth (d : ℕ) (Φ : RationalANN) (x : Fin Φ.inDim → ℝ) :
    (Φ.extendDepth d).realize x = Φ.realize x := by simp [extendDepth, realize_def]

@[simp, grind =] theorem wellDefinedAt_extendDepth (d : ℕ) (Φ : RationalANN)
    (x : Fin Φ.inDim → ℝ) : (Φ.extendDepth d).WellDefinedAt x ↔ Φ.WellDefinedAt x := by
  simp [extendDepth, wellDefinedAt_def]

@[simp, grind =] theorem wellDefinedOn_extendDepth (d : ℕ) (Φ : RationalANN)
    (s : Set (Fin Φ.inDim → ℝ)) : (Φ.extendDepth d).WellDefinedOn s ↔ Φ.WellDefinedOn s :=
  ⟨fun h ↦ (Φ.wellDefinedOn_def s).mpr fun x hx ↦
      (wellDefinedAt_extendDepth d Φ x).mp (((Φ.extendDepth d).wellDefinedOn_def s).mp h x hx),
   fun h ↦ ((Φ.extendDepth d).wellDefinedOn_def s).mpr fun x hx ↦
      (wellDefinedAt_extendDepth d Φ x).mpr ((Φ.wellDefinedOn_def s).mp h x hx)⟩

theorem hasPosDims_extendDepth (d : ℕ) {Φ : RationalANN} (hΦ : Φ.HasPosDims) :
    (Φ.extendDepth d).HasPosDims := by
  rw [extendDepth, hasPosDims_mk]
  exact RationalANNChain.hasPosDims_extendDepth d ((Φ.hasPosDims_def).mp hΦ)

end RationalANN

end CompositionAndDepthExtension

/-! ### Exact Multiplication and Division Rational Gadgets -/
section ArithmeticGadgets

namespace RationalANN

private noncomputable def mulChain : RationalANNChain 2 1 :=
  RationalANNChain.cons
    (RationalLayer.shared
      ⟨Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1, 0⟩
      RationalActivation.sqAct)
    (RationalANNChain.single
      ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ),
        0⟩)

private lemma mulChain_wellDefined (x : Fin 2 → ℝ) : mulChain.WellDefinedAt x := by
  simp only [mulChain, RationalANNChain.wellDefinedAt_cons,
    RationalANNChain.wellDefinedAt_single, RationalLayer.wellDefinedAt_shared,
    RationalActivation.eval_denPoly_sqAct]
  simp

private lemma mulChain_realize (x : Fin 2 → ℝ) : mulChain.realize x 0 = x 0 * x 1 := by
  simp only [mulChain, RationalANNChain.realize_cons, RationalANNChain.realize_single,
    RationalLayer.eval_shared, multidimAct_apply, RationalActivation.eval_sqAct,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Pi.zero_apply, add_zero, Fin.isValue]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]; ring

/-- Exact depth-2 (`1` hidden layer of width `2`) rational multiplication network
`mulNet : ℝ² → ℝ¹` realizing `(x₀, x₁) ↦ x₀ * x₁` via polarization
`((x₀ + x₁)^2 - (x₀ - x₁)^2) / 4`. -/
@[expose] noncomputable def mulNet : RationalANN :=
  ⟨2, 1, RationalANNChain.cons
    (RationalLayer.shared
      ⟨Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1, 0⟩
      RationalActivation.sqAct)
    (RationalANNChain.single
      ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ),
        0⟩)⟩

private lemma mulNet_eq_mk : mulNet = ⟨2, 1, mulChain⟩ := rfl

@[simp, grind =] lemma inDim_mulNet : mulNet.inDim = 2 := rfl

@[simp, grind =] lemma outDim_mulNet : mulNet.outDim = 1 := rfl

@[simp, grind =] lemma length_mulNet : mulNet.length = 2 := by
  rw [mulNet_eq_mk, length_mk]; simp [mulChain]

@[simp, grind =] lemma hiddenLength_mulNet : mulNet.hiddenLength = 1 := by
  rw [hiddenLength_def, length_mulNet]

@[simp, grind =] lemma dimAt_mulNet_one : mulNet.dimAt 1 = 2 := by
  rw [mulNet_eq_mk, dimAt_mk]; simp [mulChain]

@[simp, grind =] lemma maxHiddenWidth_mulNet : mulNet.maxHiddenWidth = 2 := by
  rw [maxHiddenWidth_def, length_mulNet]; simp

@[simp, grind =] lemma maxNumDeg_mulNet : mulNet.maxNumDeg = 2 := by
  rw [mulNet_eq_mk, maxNumDeg_mk]
  simp [mulChain, RationalLayer.maxNumDeg_shared_of_pos (by decide : 0 < 2)]

@[simp, grind =] lemma maxDenDeg_mulNet : mulNet.maxDenDeg = 0 := by
  rw [mulNet_eq_mk, maxDenDeg_mk]
  simp [mulChain, RationalLayer.maxDenDeg_shared_zero _ RationalActivation.denDeg_sqAct]

@[simp, grind =] lemma maxActDeg_mulNet : mulNet.maxActDeg = 2 := by
  rw [maxActDeg_eq_max, maxNumDeg_mulNet, maxDenDeg_mulNet]; decide

theorem hasPosDims_mulNet : mulNet.HasPosDims := by
  rw [mulNet_eq_mk, hasPosDims_mk]; simp [mulChain]

/-- `mulNet` is well-defined on every subset `s ⊆ (Fin mulNet.inDim → ℝ)`. -/
@[simp] theorem wellDefinedOn_mulNet (s : Set (Fin mulNet.inDim → ℝ)) :
    mulNet.WellDefinedOn s :=
  (wellDefinedOn_def _ _).mpr fun x _ ↦
    (wellDefinedAt_mk 2 1 mulChain x).mpr (mulChain_wellDefined x)

/-- Exact realization `mulNet.realizeAt inDim_mulNet outDim_mulNet x 0 = x 0 * x 1` for all
`x : Fin 2 → ℝ`. -/
@[simp, grind =] theorem realize_mulNet (x : Fin 2 → ℝ) :
    mulNet.realizeAt inDim_mulNet outDim_mulNet x 0 = x 0 * x 1 := by
  have heq : mulNet.realizeAt inDim_mulNet outDim_mulNet x 0 = mulChain.realize x 0 := by
    rw [realizeAt_def, realize_def]; rfl
  rw [heq, mulChain_realize]

private noncomputable def divPreChain : RationalANNChain 2 2 :=
  RationalANNChain.cons
    ⟨⟨1, 0⟩, fun i ↦ if i = (0 : Fin 2) then RationalActivation.idAct
      else RationalActivation.recipAct⟩
    (RationalANNChain.single ⟨1, 0⟩)

/-- Exact depth-3 (`2` hidden layers of width `2`) rational division network
`divNet : ℝ² → ℝ¹` realizing `(x₀, x₁) ↦ x₀ / x₁` by composing `mulNet` with
`(idAct, recipAct)`. -/
@[expose] noncomputable def divNet : RationalANN :=
  mulNet.comp
    ⟨2, 2, RationalANNChain.cons
      ⟨⟨1, 0⟩, fun i ↦ if i = (0 : Fin 2) then RationalActivation.idAct
        else RationalActivation.recipAct⟩
      (RationalANNChain.single ⟨1, 0⟩)⟩ rfl

private lemma divNet_eq_mk : divNet = ⟨2, 1, mulChain.comp divPreChain⟩ := by
  simp only [divNet, comp, mulNet, RationalANNChain.cast_rfl]; rfl

@[simp, grind =] lemma inDim_divNet : divNet.inDim = 2 := rfl

@[simp, grind =] lemma outDim_divNet : divNet.outDim = 1 := rfl

@[simp, grind =] lemma length_divNet : divNet.length = 3 := by
  rw [divNet_eq_mk, length_mk]; simp [mulChain, divPreChain]

@[simp, grind =] lemma hiddenLength_divNet : divNet.hiddenLength = 2 := by
  rw [hiddenLength_def, length_divNet]

theorem maxHiddenWidth_divNet : divNet.maxHiddenWidth = 2 := by
  rw [divNet_eq_mk, maxHiddenWidth_mk, RationalANNChain.maxHiddenWidth_def]
  have hlen : (mulChain.comp divPreChain).length = 3 := by
    simpa [divNet_eq_mk] using length_divNet
  rw [hlen, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sup_insert, Finset.sup_singleton]
  have hd1 : (mulChain.comp divPreChain).dimAt 1 = 2 := by
    rw [RationalANNChain.dimAt_comp]; simp [divPreChain, RationalANNChain.length_cons]
  have hd2 : (mulChain.comp divPreChain).dimAt 2 = 2 := by
    rw [RationalANNChain.dimAt_comp]; simp [divPreChain, mulChain, RationalANNChain.length_cons]
  rw [hd1, hd2, max_self]

theorem maxNumDeg_divNet : divNet.maxNumDeg = 2 := by
  rw [divNet_eq_mk, maxNumDeg_mk, RationalANNChain.maxNumDeg_comp]
  have h1 : mulChain.maxNumDeg = 2 := by simpa [mulNet_eq_mk] using maxNumDeg_mulNet
  rw [h1]; apply max_eq_left
  simp only [divPreChain, RationalANNChain.maxNumDeg_cons, RationalANNChain.maxNumDeg_single,
    Nat.max_zero, RationalLayer.maxNumDeg_def, Finset.sup_le_iff]
  intro i _; fin_cases i <;> simp

theorem maxDenDeg_divNet : divNet.maxDenDeg = 1 := by
  rw [divNet_eq_mk, maxDenDeg_mk, RationalANNChain.maxDenDeg_comp]
  have h1 : mulChain.maxDenDeg = 0 := by simpa [mulNet_eq_mk] using maxDenDeg_mulNet
  rw [h1, Nat.zero_max]
  simp only [divPreChain, RationalANNChain.maxDenDeg_cons, RationalANNChain.maxDenDeg_single,
    Nat.max_zero]
  refine le_antisymm ?_ ?_
  · rw [RationalLayer.maxDenDeg_def]; exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp
  · simpa using RationalLayer.denDeg_act_le_maxDenDeg
      ⟨⟨1, 0⟩, fun i ↦ if i = (0 : Fin 2) then RationalActivation.idAct
        else RationalActivation.recipAct⟩ 1

theorem maxActDeg_divNet : divNet.maxActDeg = 2 := by
  rw [maxActDeg_eq_max, maxNumDeg_divNet, maxDenDeg_divNet]; decide

theorem hasPosDims_divNet : divNet.HasPosDims := by
  rw [divNet_eq_mk, hasPosDims_mk, RationalANNChain.hasPosDims_iff]
  intro k hk
  have hlen : (mulChain.comp divPreChain).length = 3 := by
    simpa [divNet_eq_mk] using length_divNet
  rw [hlen] at hk; rw [RationalANNChain.dimAt_comp]
  interval_cases k <;> simp [divPreChain, mulChain]

/-- `divNet` is well-defined at `castVec inDim_divNet x` if and only if `x 1 ≠ 0`. -/
@[grind =] theorem wellDefinedAt_divNet (x : Fin 2 → ℝ) :
    divNet.WellDefinedAt (castVec inDim_divNet x) ↔ x 1 ≠ 0 := by
  have heq : divNet.WellDefinedAt (castVec inDim_divNet x) ↔
      (mulChain.comp divPreChain).WellDefinedAt x := by
    rw [wellDefinedAt_def]; simp only [divNet, comp, mulNet, RationalANNChain.cast_rfl]; rfl
  rw [heq, RationalANNChain.wellDefinedAt_comp]
  simp only [mulChain_wellDefined, and_true, divPreChain, RationalANNChain.wellDefinedAt_cons,
    RationalANNChain.wellDefinedAt_single, RationalLayer.wellDefinedAt_def,
    AffineLayer.eval_apply, Matrix.one_mulVec, Pi.zero_apply, add_zero]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨fun h ↦ ?_, fun hx i ↦ ?_⟩
  · have h1 := h 1; simp only [h10, ↓reduceIte, RationalActivation.eval_denPoly_recipAct] at h1
    exact h1
  · fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, RationalActivation.eval_denPoly_idAct]
      exact one_ne_zero
    · simp only [Fin.mk_one, h10, ↓reduceIte, RationalActivation.eval_denPoly_recipAct]; exact hx

theorem wellDefinedOn_divNet :
    divNet.WellDefinedOn {x : Fin divNet.inDim → ℝ | x (Fin.cast inDim_divNet.symm 1) ≠ 0} :=
  (wellDefinedOn_def _ _).mpr fun x hx ↦ by
    have h := (wellDefinedAt_divNet (castVec inDim_divNet.symm x)).mpr
      (by rw [castVec_apply]; exact hx)
    rwa [castVec_castVec, castVec_rfl] at h

/-- Exact realization `divNet.realizeAt inDim_divNet outDim_divNet x 0 = x 0 / x 1` for all
`x : Fin 2 → ℝ` (well-defined for `x 1 ≠ 0`, and holding everywhere under Lean's total
division convention `x 0 / 0 = 0`). -/
@[simp, grind =] theorem realize_divNet (x : Fin 2 → ℝ) :
    divNet.realizeAt inDim_divNet outDim_divNet x 0 = x 0 / x 1 := by
  have hr : divNet.realizeAt inDim_divNet outDim_divNet x 0 =
      (mulChain.comp divPreChain).realize x 0 := by
    rw [realizeAt_def, realize_def]
    simp only [divNet, comp, mulNet, RationalANNChain.cast_rfl]; rfl
  rw [hr, RationalANNChain.realize_comp, mulChain_realize]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [divPreChain, RationalLayer.eval_def, h10, div_eq_mul_inv]

end RationalANN

end ArithmeticGadgets

end NeuralNetwork
