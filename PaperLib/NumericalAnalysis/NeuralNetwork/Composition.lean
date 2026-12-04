module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# Serial Composition of Artificial Neural Networks

This module defines the serial composition `Φ₁.comp Φ₂ h` (`Φ₁ • Φ₂`) of dimension-compatible
artificial neural networks (`Φ₁.inDim = Φ₂.outDim`) by merging the final affine layer of `Φ₂`
with the first affine layer of `Φ₁` via `(W₁ * W_L, W₁ *ᵥ B_L + B₁)`, and establishes its
structural invariants, associativity, continuity, and realization functoriality.

## Main declarations

- `NeuralNetwork.ANNChain.prependComp`: splice an affine layer before the first layer of a chain.
- `NeuralNetwork.ANNChain.comp`: serial composition of two compatible `ANNChain`s, with
  `length_comp`, `hiddenLength_comp`, `dims_comp`, `hiddenDim_comp`, `dimAt_comp`,
  `hasPosDims_comp`, `realize_comp`, and `comp_assoc`.
- `NeuralNetwork.ANN.comp`: serial composition of two compatible bundled `ANN`s, with
  `inDim_comp`, `outDim_comp`, `length_comp`, `hiddenLength_comp`, `hiddenDim_comp`,
  `dims_comp`, `dimAt_comp`, `dimAt_comp_of_lt`, `dimAt_comp_of_le`, `hasPosDims_comp`,
  `realize_comp`, `realizeAt_comp`, `comp_assoc`, and `continuous_realize_comp`.
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Chain-Level Serial Composition -/

namespace ANNChain

/-- Merge a preceding affine layer `L₂ : AffineLayer m k` into the first layer of a chain
`c₁ : ANNChain k n` without increasing depth. -/
def prependComp : {m k n : ℕ} → ANNChain k n → AffineLayer m k → ANNChain m n
  | _, _, _, single L₁, L₂ => single (L₁.comp L₂)
  | _, _, _, cons head₁ tail₁, L₂ => cons (head₁.comp L₂) tail₁

@[simp, grind =]
lemma prependComp_single {m k n : ℕ} (L₁ : AffineLayer k n) (L₂ : AffineLayer m k) :
    (single L₁).prependComp L₂ = single (L₁.comp L₂) := rfl

@[simp, grind =]
lemma prependComp_cons {m k r n : ℕ} (head₁ : AffineLayer k r) (tail₁ : ANNChain r n)
    (L₂ : AffineLayer m k) :
    (cons head₁ tail₁).prependComp L₂ = cons (head₁.comp L₂) tail₁ := rfl

@[simp, grind =]
lemma length_prependComp {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k) :
    (c₁.prependComp L₂).length = c₁.length := by
  cases c₁ <;> rfl

@[simp, grind =]
lemma hiddenLength_prependComp {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k) :
    (c₁.prependComp L₂).hiddenLength = c₁.hiddenLength := by
  cases c₁ <;> rfl

@[simp, grind =]
lemma dims_prependComp {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k) :
    (c₁.prependComp L₂).dims = m :: c₁.dims.tail := by
  cases c₁ <;> rfl

@[simp, grind =]
lemma hiddenDim_prependComp {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k) :
    (c₁.prependComp L₂).hiddenDim = c₁.hiddenDim := by
  cases c₁ <;> rfl

@[simp, grind =]
lemma dimAt_prependComp_succ {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k) (i : ℕ) :
    (c₁.prependComp L₂).dimAt (i + 1) = c₁.dimAt (i + 1) := by
  cases c₁ <;> rfl

lemma hasPosDims_prependComp {m k n : ℕ} {c₁ : ANNChain k n} {L₂ : AffineLayer m k}
    (hm : 0 < m) (hc₁ : c₁.HasPosDims) : (c₁.prependComp L₂).HasPosDims := by
  cases c₁ with
  | single _ =>
    rw [hasPosDims_single] at hc₁
    simp [hm, hc₁.2]
  | cons _ _ =>
    rw [hasPosDims_cons] at hc₁
    simp [hm, hc₁.2]

@[simp, grind =]
theorem realize_prependComp {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (c₁.prependComp L₂).realize a x = c₁.realize a (L₂.eval x) := by
  cases c₁ <;> simp

lemma prependComp_prependComp {l m k n : ℕ} (c : ANNChain k n)
    (L₂ : AffineLayer m k) (L₃ : AffineLayer l m) :
    (c.prependComp L₂).prependComp L₃ = c.prependComp (L₂.comp L₃) := by
  cases c <;> simp [AffineLayer.comp_assoc]

/-- Serial composition `c₁.comp c₂` (`c₁ • c₂`) of two compatible chains `c₁ : ANNChain k n`
and `c₂ : ANNChain m k`, splicing the last layer of `c₂` with the first layer of `c₁`. -/
def comp {m k n : ℕ} (c₁ : ANNChain k n) : ANNChain m k → ANNChain m n
  | single L₂ => c₁.prependComp L₂
  | cons head₂ tail₂ => cons head₂ (c₁.comp tail₂)

@[simp, grind =]
lemma comp_single {m k n : ℕ} (c₁ : ANNChain k n) (L₂ : AffineLayer m k) :
    c₁.comp (single L₂) = c₁.prependComp L₂ := rfl

@[simp, grind =]
lemma comp_cons {m r k n : ℕ} (c₁ : ANNChain k n) (head₂ : AffineLayer m r)
    (tail₂ : ANNChain r k) :
    c₁.comp (cons head₂ tail₂) = cons head₂ (c₁.comp tail₂) := rfl

/-- Depth of a serial composition of chains: `(c₁.comp c₂).length = c₁.length + c₂.length - 1`. -/
@[simp, grind =]
theorem length_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) :
    (c₁.comp c₂).length = c₁.length + c₂.length - 1 := by
  induction c₂ with
  | single L₂ => simp
  | cons head₂ tail₂ ih =>
    have h₁ := c₁.one_le_length
    have h₂ := tail₂.one_le_length
    simp only [comp_cons, length_cons, ih]
    omega

/-- Hidden-layer count of a serial composition of chains is additive. -/
@[simp, grind =]
theorem hiddenLength_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) :
    (c₁.comp c₂).hiddenLength = c₁.hiddenLength + c₂.hiddenLength := by
  have h₁ := c₁.one_le_length
  have h₂ := c₂.one_le_length
  simp only [hiddenLength_def, length_comp]
  omega

/-- Dimension tuple of a serial composition:
`(c₁.comp c₂).dims = c₂.dims.dropLast ++ c₁.dims.tail`. -/
@[simp, grind =]
theorem dims_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) :
    (c₁.comp c₂).dims = c₂.dims.dropLast ++ c₁.dims.tail := by
  induction c₂ with
  | single L₂ => simp
  | cons head₂ tail₂ ih =>
    simp [dims_cons, List.dropLast_cons_of_ne_nil tail₂.dims_ne_nil, ih]

/-- Hidden-layer dimensions of a serial composition concatenate in execution order:
`(c₁.comp c₂).hiddenDim = c₂.hiddenDim ++ c₁.hiddenDim`. -/
@[simp, grind =]
theorem hiddenDim_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) :
    (c₁.comp c₂).hiddenDim = c₂.hiddenDim ++ c₁.hiddenDim := by
  induction c₂ with
  | single L₂ => simp
  | cons head₂ tail₂ _ =>
    simp only [comp_cons, hiddenDim_cons, dims_comp]
    have htail : c₁.dims.tail ≠ [] := by
      cases c₁ with
      | single _ => simp
      | cons _ tail => simp [tail.dims_ne_nil]
    rw [List.dropLast_append_of_ne_nil htail, ← hiddenDim_def]

/-- Level-`i` dimension of a serial composition `c₁.comp c₂`. -/
theorem dimAt_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) (i : ℕ) :
    (c₁.comp c₂).dimAt i =
      if i < c₂.length then c₂.dimAt i else c₁.dimAt (i + 1 - c₂.length) := by
  induction c₂ generalizing i with
  | single L₂ =>
    cases i with
    | zero => simp
    | succ i' => simp
  | cons head₂ tail₂ ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [comp_cons, dimAt_cons_succ, length_cons, ih]
      by_cases h : i' < tail₂.length
      · simp [h]
      · simp only [h, ↓reduceIte, Nat.add_lt_add_iff_right]
        congr 1
        omega

/-- Serial composition preserves strictly positive layer dimensions. -/
theorem hasPosDims_comp {m k n : ℕ} {c₁ : ANNChain k n} {c₂ : ANNChain m k}
    (h₁ : c₁.HasPosDims) (h₂ : c₂.HasPosDims) : (c₁.comp c₂).HasPosDims := by
  induction c₂ with
  | single L₂ =>
    rw [hasPosDims_single] at h₂
    exact hasPosDims_prependComp h₂.1 h₁
  | cons head₂ tail₂ ih =>
    rw [hasPosDims_cons] at h₂
    simp [h₂.1, ih h₁ h₂.2]

/-- Realization of a serial composition of chains equals composition of realizations. -/
@[simp, grind =]
theorem realize_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (c₁.comp c₂).realize a x = c₁.realize a (c₂.realize a x) := by
  induction c₂ with
  | single L₂ => simp
  | cons head₂ tail₂ ih => simp [ih]

lemma comp_prependComp {l m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k)
    (L₃ : AffineLayer l m) :
    (c₁.comp c₂).prependComp L₃ = c₁.comp (c₂.prependComp L₃) := by
  cases c₂ with
  | single L₂ => exact prependComp_prependComp c₁ L₂ L₃
  | cons head₂ tail₂ => rfl

/-- Serial composition of chains is associative. -/
theorem comp_assoc {l m k n : ℕ}
    (c₁ : ANNChain k n) (c₂ : ANNChain m k) (c₃ : ANNChain l m) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₃ with
  | single L₃ => exact comp_prependComp c₁ c₂ L₃
  | cons head₃ tail₃ ih => simp [ih]

end ANNChain

/-! ### Bundled ANN Serial Composition -/

namespace ANN

/-- Serial composition `Φ₁.comp Φ₂ h` (`Φ₁ • Φ₂`) of two bundled artificial neural networks
satisfying `h : Φ₁.inDim = Φ₂.outDim`. -/
def comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) : ANN :=
  ⟨Φ₂.inDim, Φ₁.outDim, (Φ₁.chain.cast h rfl).comp Φ₂.chain⟩

@[simp, grind =]
lemma inDim_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).inDim = Φ₂.inDim := rfl

@[simp, grind =]
lemma outDim_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).outDim = Φ₁.outDim := rfl

/-- Depth of a serial composition: `(Φ₁.comp Φ₂ h).length = Φ₁.length + Φ₂.length - 1`. -/
@[simp, grind =]
theorem length_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).length = Φ₁.length + Φ₂.length - 1 := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.length_comp c₁ c₂

/-- Hidden-layer count of a serial composition is additive. -/
@[simp, grind =]
theorem hiddenLength_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).hiddenLength = Φ₁.hiddenLength + Φ₂.hiddenLength := by
  have h₁ := Φ₁.one_le_length
  have h₂ := Φ₂.one_le_length
  simp only [hiddenLength_def, length_comp]
  omega

/-- Dimension tuple of a serial composition:
`(Φ₁.comp Φ₂ h).dims = Φ₂.dims.dropLast ++ Φ₁.dims.tail`. -/
@[simp, grind =]
theorem dims_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).dims = Φ₂.dims.dropLast ++ Φ₁.dims.tail := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.dims_comp c₁ c₂

/-- Hidden-layer dimensions of a serial composition concatenate in execution order. -/
@[simp, grind =]
theorem hiddenDim_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).hiddenDim = Φ₂.hiddenDim ++ Φ₁.hiddenDim := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.hiddenDim_comp c₁ c₂

/-- Level-`k` dimension of a serial composition `Φ₁.comp Φ₂ h`. -/
theorem dimAt_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) (k : ℕ) :
    (Φ₁.comp Φ₂ h).dimAt k =
      if k < Φ₂.length then Φ₂.dimAt k else Φ₁.dimAt (k + 1 - Φ₂.length) := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.dimAt_comp c₁ c₂ k

lemma dimAt_comp_of_lt (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) {k : ℕ} (hk : k < Φ₂.length) :
    (Φ₁.comp Φ₂ h).dimAt k = Φ₂.dimAt k := by
  simp [dimAt_comp, hk]

lemma dimAt_comp_of_le (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) {k : ℕ} (hk : Φ₂.length ≤ k) :
    (Φ₁.comp Φ₂ h).dimAt k = Φ₁.dimAt (k + 1 - Φ₂.length) := by
  simp [dimAt_comp, not_lt.mpr hk]

/-- Serial composition preserves strictly positive layer dimensions. -/
theorem hasPosDims_comp {Φ₁ Φ₂ : ANN} (h : Φ₁.inDim = Φ₂.outDim)
    (h₁ : Φ₁.HasPosDims) (h₂ : Φ₂.HasPosDims) : (Φ₁.comp Φ₂ h).HasPosDims := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.hasPosDims_comp h₁ h₂

/-- Realization functoriality for serial composition:
`(Φ₁.comp Φ₂ h).realize a x = Φ₁.realize a (castVec h (Φ₂.realize a x))`. -/
@[simp, grind =]
theorem realize_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) (a : ℝ → ℝ)
    (x : Fin Φ₂.inDim → ℝ) :
    (Φ₁.comp Φ₂ h).realize a x = Φ₁.realize a (castVec h (Φ₂.realize a x)) := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.realize_comp c₁ c₂ a x

/-- Dimension-transported realization functoriality for serial composition. -/
theorem realizeAt_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) (a : ℝ → ℝ)
    {d₀ d₁ d₂ : ℕ} (hin₂ : Φ₂.inDim = d₀) (hout₂ : Φ₂.outDim = d₁)
    (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂) (x : Fin d₀ → ℝ) :
    (Φ₁.comp Φ₂ h).realizeAt a hin₂ hout₁ x =
      Φ₁.realizeAt a hin₁ hout₁ (Φ₂.realizeAt a hin₂ hout₂ x) :=
  congrArg (castVec hout₁.symm)
    (realize_comp Φ₁ Φ₂ h a (castVec hin₂ x))

/-- Serial composition of bundled ANNs is associative:
`(Φ₁.comp Φ₂ h₁₂).comp Φ₃ h₂₃ = Φ₁.comp (Φ₂.comp Φ₃ h₂₃) h₁₂`. -/
theorem comp_assoc (Φ₁ Φ₂ Φ₃ : ANN)
    (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    (Φ₁.comp Φ₂ h₁₂).comp Φ₃ h₂₃ = Φ₁.comp (Φ₂.comp Φ₃ h₂₃) h₁₂ := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  rcases Φ₃ with ⟨m₃, n₃, c₃⟩
  cases h₁₂
  cases h₂₃
  exact congrArg (ANN.mk m₃ n₁) (ANNChain.comp_assoc c₁ c₂ c₃)

/-- For every continuous activation `a : ℝ → ℝ`, the realization of `Φ₁.comp Φ₂ h` is
continuous. -/
theorem continuous_realize_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim)
    {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous ((Φ₁.comp Φ₂ h).realize a) :=
  (Φ₁.comp Φ₂ h).continuous_realize ha

end ANN

end NeuralNetwork
