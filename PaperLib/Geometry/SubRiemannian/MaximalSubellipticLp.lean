module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted Hörmander Vector Fields and Local $L^p$ Maximal Subelliptic Estimates

This module develops formal iterated Lie bracket words, Hörmander's bracket-generating condition on
subsets of Euclidean space, weighted polynomial differential operators, and base-case and
sharpness results for local $L^p$ maximal subelliptic estimates under standard Lean axioms:

1. **Iterated Lie bracket words and Hörmander's condition (`PaperLib.Manifold.BracketWord`,
   `PaperLib.Manifold.IsHormanderGeneratingOn`)**:
   - Formal commutator trees `PaperLib.Manifold.BracketWord r` evaluated via `fderiv ℝ` Lie
     brackets of vector fields `X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)`.
   - `PaperLib.Manifold.IsHormanderGeneratingOn Ω s X`: at every `x ∈ Ω`, iterated brackets of
     depth `≤ s` linearly span `Fin n → ℝ`.
2. **Weighted polynomial differential operators and local $L^p$ maximal subellipticity**:
   - `PaperLib.Manifold.vecFieldDeriv`, `PaperLib.Manifold.evalWordOp`,
     `PaperLib.Manifold.weightedWordDeg`, `PaperLib.Manifold.WeightedDiffPoly`, and
     `PaperLib.Manifold.HasLocalMaximalSubellipticEstimate`.
3. **Base cases, sharpness theorems, and 2D Cauchy–Riemann $L^2$ estimate**:
   - `PaperLib.Manifold.hasLocalMaximalSubellipticEstimate_deg_zero`: unconditional $L^p$ estimate
     for weighted degree `0` operators when all weights satisfy `1 ≤ d i`.
   - `PaperLib.Manifold.hasLocalMaximalSubellipticEstimate_two_of_forall_gt_one`: specialization
     from all `p > 1` to `p = 2`.
   - `PaperLib.Manifold.isHormanderGeneratingOn_coordVecField`: standard coordinate vector fields
     satisfy step-`1` Hörmander generation on every subset `Ω`.
   - `PaperLib.Manifold.not_isHormanderGeneratingOn_zero`: sharpness witness refuting Hörmander
     generation when the generating vector fields vanish identically.
   - An unnamed non-degenerate joint-hypothesis `example` (`n = 2`, `r = 2`, `Ω = Metric.ball 0 1`,
     `d = fun _ ↦ 2`, `P = ∂_x + i ∂_y` of degree `2`) verified via integration by parts.

## Main definitions

* `PaperLib.Manifold.BracketWord`, `PaperLib.Manifold.BracketWord.depth`,
  `PaperLib.Manifold.BracketWord.evalVec`, `PaperLib.Manifold.IsHormanderGeneratingOn`,
  `PaperLib.Manifold.coordVecField`.
* `PaperLib.Manifold.vecFieldDeriv`, `PaperLib.Manifold.evalWordOp`,
  `PaperLib.Manifold.weightedWordDeg`, `PaperLib.Manifold.WeightedDiffPoly`,
  `PaperLib.Manifold.WeightedDiffPoly.IsSmoothCoeff`, `PaperLib.Manifold.WeightedDiffPoly.eval`,
  `PaperLib.Manifold.HasLocalMaximalSubellipticEstimate`.

## Main results

* `PaperLib.Manifold.isHormanderGeneratingOn_coordVecField`,
  `PaperLib.Manifold.not_isHormanderGeneratingOn_zero`.
* `PaperLib.Manifold.hasLocalMaximalSubellipticEstimate_deg_zero`,
  `PaperLib.Manifold.hasLocalMaximalSubellipticEstimate_two_of_forall_gt_one`.

## References

* L. Hörmander, *Hypoelliptic second order differential equations*, Acta Math. **119** (1967),
  147–171, `doi:10.1007/bf02392081`.
* G. B. Folland, *Subelliptic estimates and function spaces on nilpotent Lie groups*, Ark. Mat.
  **13** (1975), 161–207, `doi:10.1007/bf02386204`.
* L. P. Rothschild and E. M. Stein, *Hypoelliptic differential operators and nilpotent groups*,
  Acta Math. **137** (1976), 247–320, `doi:10.1007/bf02392419`.
* B. Street, *Maximal Subellipticity*, De Gruyter Studies in Mathematics, Vol. 93, 2023,
  Definition 1.1.3, `doi:10.1515/9783111085647`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace PaperLib.Manifold

/-! ### 1. Iterated Lie bracket words and Hörmander's condition -/

/-- Formal commutator trees on `r` vector-field generators. -/
inductive BracketWord (r : ℕ) : Type
  | gen (i : Fin r) : BracketWord r
  | comm (w₁ w₂ : BracketWord r) : BracketWord r
  deriving DecidableEq, Repr

namespace BracketWord

/-- Iterated commutator depth (`gen i ↦ 1`, `comm w₁ w₂ ↦ w₁.depth + w₂.depth`). -/
def depth {r : ℕ} : BracketWord r → ℕ
  | gen _ => 1
  | comm w₁ w₂ => w₁.depth + w₂.depth

@[simp]
theorem depth_gen {r : ℕ} (i : Fin r) : (gen i).depth = 1 := by rfl

@[simp]
theorem depth_comm {r : ℕ} (w₁ w₂ : BracketWord r) :
    (comm w₁ w₂).depth = w₁.depth + w₂.depth := by rfl

/-- Every formal commutator word has depth at least `1`. -/
theorem depth_pos {r : ℕ} (w : BracketWord r) : 1 ≤ w.depth := by
  induction w with
  | gen _ => exact le_rfl
  | comm _ _ ih₁ _ => exact le_add_right ih₁

/-- Evaluate a formal commutator tree on `r` vector fields `X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)`
using the Fréchet Lie bracket `[V, W](x) = dW_x(V(x)) - dV_x(W(x))`. -/
def evalVec {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) :
    BracketWord r → (Fin n → ℝ) → (Fin n → ℝ)
  | gen i => X i
  | comm w₁ w₂ => fun x ↦
      fderiv ℝ (evalVec X w₂) x (evalVec X w₁ x) - fderiv ℝ (evalVec X w₁) x (evalVec X w₂ x)

@[simp]
theorem evalVec_gen {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin r) :
    (gen i).evalVec X = X i := by rfl

@[simp]
theorem evalVec_comm {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ))
    (w₁ w₂ : BracketWord r) (x : Fin n → ℝ) :
    (comm w₁ w₂).evalVec X x =
      fderiv ℝ (evalVec X w₂) x (evalVec X w₁ x) - fderiv ℝ (evalVec X w₁) x (evalVec X w₂ x) := by
  rfl

@[simp]
theorem evalVec_zero {n r : ℕ} (w : BracketWord r) :
    w.evalVec (0 : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) = 0 := by
  induction w with
  | gen _ => rfl
  | comm w₁ w₂ ih₁ ih₂ =>
    ext x j
    simp [evalVec, ih₁, ih₂]

end BracketWord

/-- **Hörmander's step-`s` bracket-generating condition** on `Ω ⊆ (Fin n → ℝ)`: at every `x ∈ Ω`,
iterated Lie brackets of `X₁, …, Xᵣ` of depth at most `s` span `Fin n → ℝ`. -/
def IsHormanderGeneratingOn {n r : ℕ} (Ω : Set (Fin n → ℝ)) (s : ℕ)
    (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x ∈ Ω,
    Submodule.span ℝ {v : Fin n → ℝ | ∃ w : BracketWord r, w.depth ≤ s ∧ w.evalVec X x = v} = ⊤

theorem isHormanderGeneratingOn_def {n r : ℕ} (Ω : Set (Fin n → ℝ)) (s : ℕ)
    (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsHormanderGeneratingOn Ω s X =
      (∀ x ∈ Ω, Submodule.span ℝ
        {v : Fin n → ℝ | ∃ w : BracketWord r, w.depth ≤ s ∧ w.evalVec X x = v} = ⊤) := by rfl

theorem isHormanderGeneratingOn_iff {n r : ℕ} {Ω : Set (Fin n → ℝ)} {s : ℕ}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsHormanderGeneratingOn Ω s X ↔
      ∀ x ∈ Ω, Submodule.span ℝ
        {v : Fin n → ℝ | ∃ w : BracketWord r, w.depth ≤ s ∧ w.evalVec X x = v} = ⊤ := by rfl

/-- Constant standard coordinate frame `e_i` on `Fin n → ℝ`. -/
def coordVecField (n : ℕ) (i : Fin n) (_ : Fin n → ℝ) : Fin n → ℝ :=
  Pi.single i 1

theorem coordVecField_apply (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    coordVecField n i x = Pi.single i 1 := by rfl

/-- The standard coordinate frame `coordVecField n` satisfies step-`1` Hörmander generation on
every subset `Ω ⊆ (Fin n → ℝ)`. -/
theorem isHormanderGeneratingOn_coordVecField (n : ℕ) (Ω : Set (Fin n → ℝ)) :
    IsHormanderGeneratingOn Ω 1 (coordVecField n) := by
  classical
  intro x _
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
  exact Submodule.subset_span ⟨BracketWord.gen i, le_rfl, rfl⟩

/-- **Sharpness of nondegeneracy:** identically zero vector fields fail Hörmander's condition at
every step `s` on `Fin (n + 1) → ℝ`. -/
theorem not_isHormanderGeneratingOn_zero (n r s : ℕ) :
    ¬ IsHormanderGeneratingOn (Set.univ : Set (Fin (n + 1) → ℝ)) s
      (0 : Fin r → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) := by
  intro h
  have htop := h 0 (mem_univ 0)
  have hbot : Submodule.span ℝ
      {v : Fin (n + 1) → ℝ | ∃ w : BracketWord r, w.depth ≤ s ∧
        w.evalVec (0 : Fin r → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) 0 = v} ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro v ⟨w, _, rfl⟩
    simp
  rw [htop, top_le_iff] at hbot
  have hmem : (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin (n + 1) → ℝ)) :=
    hbot ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 0)

/-! ### 2. Weighted differential polynomials and local $L^p$ maximal subelliptic estimates -/

/-- Directional derivative `(V u)(x) = du_x(V(x))` of `u : (Fin n → ℝ) → ℂ` along a real vector
field `V`. -/
def vecFieldDeriv {n : ℕ} (V : (Fin n → ℝ) → (Fin n → ℝ)) (u : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  fderiv ℝ u x (V x)

theorem vecFieldDeriv_apply {n : ℕ} (V : (Fin n → ℝ) → (Fin n → ℝ)) (u : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : vecFieldDeriv V u x = fderiv ℝ u x (V x) := by rfl

/-- Iterated vector-field operator $X_{i_1} \cdots X_{i_k} u$ associated to `word : List (Fin r)`.
-/
def evalWordOp {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) :
    List (Fin r) → ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)
  | [] => fun u ↦ u
  | i :: rest => fun u ↦ vecFieldDeriv (X i) (evalWordOp X rest u)

@[simp]
theorem evalWordOp_nil {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℂ) : evalWordOp X [] u = u := by rfl

@[simp]
theorem evalWordOp_cons {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin r) (rest : List (Fin r)) (u : (Fin n → ℝ) → ℂ) :
    evalWordOp X (i :: rest) u = vecFieldDeriv (X i) (evalWordOp X rest u) := by rfl

/-- Weighted formal degree $\sum_{j} d(i_j)$ of a generator word `word : List (Fin r)`. -/
def weightedWordDeg {r : ℕ} (d : Fin r → ℕ) (word : List (Fin r)) : ℕ :=
  (word.map d).sum

@[simp]
theorem weightedWordDeg_nil {r : ℕ} (d : Fin r → ℕ) : weightedWordDeg d [] = 0 := by rfl

@[simp]
theorem weightedWordDeg_cons {r : ℕ} (d : Fin r → ℕ) (i : Fin r) (rest : List (Fin r)) :
    weightedWordDeg d (i :: rest) = d i + weightedWordDeg d rest := by
  simp [weightedWordDeg]

/-- A formal polynomial differential operator in `r` vector fields on `Fin n → ℝ` of formal
weighted degree `deg`, represented as a finite list of `(word, coeff)` monomials. -/
@[ext]
structure WeightedDiffPoly (n r : ℕ) where
  /-- Formal weighted degree bound $m \in \mathbb{N}$. -/
  deg : ℕ
  /-- Finite list of monomials `(word, c_word)` representing
  $\sum c_{\mathrm{word}}(x) X^{\mathrm{word}}$. -/
  terms : List (List (Fin r) × ((Fin n → ℝ) → ℂ))

namespace WeightedDiffPoly

/-- Smoothness and weighted-degree validity of a `WeightedDiffPoly` with respect to weights `d`. -/
def IsSmoothCoeff {n r : ℕ} (d : Fin r → ℕ) (P : WeightedDiffPoly n r) : Prop :=
  ∀ term ∈ P.terms, weightedWordDeg d term.1 ≤ P.deg ∧ ContDiff ℝ ∞ term.2

theorem isSmoothCoeff_iff {n r : ℕ} {d : Fin r → ℕ} {P : WeightedDiffPoly n r} :
    P.IsSmoothCoeff d ↔
      ∀ term ∈ P.terms, weightedWordDeg d term.1 ≤ P.deg ∧ ContDiff ℝ ∞ term.2 := by rfl

/-- Evaluate a weighted differential polynomial `P` along vector fields `X` on `u`. -/
def eval {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) (P : WeightedDiffPoly n r)
    (u : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  (P.terms.map fun term ↦ term.2 x * evalWordOp X term.1 u x).sum

theorem eval_apply {n r : ℕ} (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) (P : WeightedDiffPoly n r)
    (u : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    P.eval X u x = (P.terms.map fun term ↦ term.2 x * evalWordOp X term.1 u x).sum := by rfl

end WeightedDiffPoly

/-- **Local $L^p$ maximal subelliptic estimate** of weighted degree `P.deg` on `Ω`: on every
compact subset `K ⊆ Ω` and for every word `word` with `weightedWordDeg d word ≤ P.deg`, there
exists `C > 0` bounding `‖X^{word} u‖_{L^p} ≤ C (‖P u‖_{L^p} + ‖u‖_{L^p})` for all `u ∈ C^∞_c(K)`.
-/
def HasLocalMaximalSubellipticEstimate {n r : ℕ} (Ω : Set (Fin n → ℝ)) (d : Fin r → ℕ)
    (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) (P : WeightedDiffPoly n r) (p : ℝ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Ω →
    ∀ word : List (Fin r), weightedWordDeg d word ≤ P.deg →
      ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin n → ℝ) → ℂ,
        ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ K →
        eLpNorm (evalWordOp X word u) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (eLpNorm (P.eval X u) (ENNReal.ofReal p) volume +
              eLpNorm u (ENNReal.ofReal p) volume)

theorem hasLocalMaximalSubellipticEstimate_iff {n r : ℕ} {Ω : Set (Fin n → ℝ)} {d : Fin r → ℕ}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)} {P : WeightedDiffPoly n r} {p : ℝ} :
    HasLocalMaximalSubellipticEstimate Ω d X P p ↔
      ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Ω →
        ∀ word : List (Fin r), weightedWordDeg d word ≤ P.deg →
          ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin n → ℝ) → ℂ,
            ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ K →
            eLpNorm (evalWordOp X word u) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal C *
                (eLpNorm (P.eval X u) (ENNReal.ofReal p) volume +
                  eLpNorm u (ENNReal.ofReal p) volume) := by rfl

/-! ### 3. Unmarked base cases under standard Lean axioms -/

/-- **Unconditional weighted-degree-`0` base case:** when `P.deg = 0` and all weights satisfy
`1 ≤ d i`, only the empty word `[]` has weighted degree `≤ 0`, so
`HasLocalMaximalSubellipticEstimate Ω d X P p` holds unconditionally for every `p : ℝ`. -/
theorem hasLocalMaximalSubellipticEstimate_deg_zero {n r : ℕ} (Ω : Set (Fin n → ℝ))
    {d : Fin r → ℕ} (hd : ∀ i : Fin r, 1 ≤ d i)
    (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) {P : WeightedDiffPoly n r} (hdeg : P.deg = 0)
    (p : ℝ) : HasLocalMaximalSubellipticEstimate Ω d X P p := by
  intro K _ _ word hword
  rw [hdeg] at hword
  cases word with
  | nil =>
    refine ⟨1, zero_lt_one, fun u _ _ _ ↦ ?_⟩
    simp only [evalWordOp_nil, ENNReal.ofReal_one, one_mul]
    exact le_add_self
  | cons i rest =>
    rw [weightedWordDeg_cons] at hword
    exact absurd (hd i) (by omega)

/-- **Specialization from all `p ∈ (1, ∞)` to `p = 2`:** if the local $L^p$ maximal subelliptic
estimate holds for every `p > 1`, then it holds in $L^2$. -/
theorem hasLocalMaximalSubellipticEstimate_two_of_forall_gt_one {n r : ℕ}
    {Ω : Set (Fin n → ℝ)} {d : Fin r → ℕ} {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    {P : WeightedDiffPoly n r}
    (h : ∀ p : ℝ, 1 < p → HasLocalMaximalSubellipticEstimate Ω d X P p) :
    HasLocalMaximalSubellipticEstimate Ω d X P 2 :=
  h 2 one_lt_two

section JointWitness

open Filter
open scoped Topology

private lemma contDiff_coordVecFieldDeriv {u : (Fin 2 → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (i : Fin 2) : ContDiff ℝ ∞ (vecFieldDeriv (coordVecField 2 i) u) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := ∞) (by simp)
  exact hf.clm_apply contDiff_const

private lemma hasCompactSupport_vecFieldDeriv {V : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (vecFieldDeriv V u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu ?_
  intro x hx
  simp only [Function.mem_support, vecFieldDeriv_apply] at hx
  by_contra hnot
  have hzero : fderiv ℝ u x = 0 := by
    have hev : u =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).mp hnot
    rw [hev.fderiv_eq]
    simp
  exact hx (by simp [hzero])

private lemma hasDerivAt_slice_zero {u : (Fin 2 → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u ![t, y]) (vecFieldDeriv (coordVecField 2 0) u ![x, y]) x := by
  have h1 : HasFDerivAt u (fderiv ℝ u ![x, y]) ![x, y] :=
    (hu.differentiable (by simp) ![x, y]).hasFDerivAt
  let e0 : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ t • e0 + ![0, y]) e0 x := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id x).smul_const e0).add_const ![0, y]
  have h2' : HasDerivAt (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ)) (coordVecField 2 0 ![x, y]) x := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    ext j
    fin_cases j <;> simp [e0]
  exact h1.comp_hasDerivAt x h2'

private lemma hasDerivAt_slice_one {u : (Fin 2 → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u ![x, s]) (vecFieldDeriv (coordVecField 2 1) u ![x, y]) y := by
  have h1 : HasFDerivAt u (fderiv ℝ u ![x, y]) ![x, y] :=
    (hu.differentiable (by simp) ![x, y]).hasFDerivAt
  let e1 : Fin 2 → ℝ := Pi.single 1 (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ s • e1 + ![x, 0]) e1 y := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id y).smul_const e1).add_const ![x, 0]
  have h2' : HasDerivAt (fun s : ℝ ↦ (![x, s] : Fin 2 → ℝ)) (coordVecField 2 1 ![x, y]) y := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    ext j
    fin_cases j <;> simp [e1]
  exact h1.comp_hasDerivAt y h2'

private lemma coordVecFieldDeriv_comm {u : (Fin 2 → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (p : Fin 2 → ℝ) :
    vecFieldDeriv (coordVecField 2 1) (vecFieldDeriv (coordVecField 2 0) u) p =
      vecFieldDeriv (coordVecField 2 0) (vecFieldDeriv (coordVecField 2 1) u) p := by
  have hsymm : IsSymmSndFDerivAt ℝ u p :=
    (hu.contDiffAt).isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have hclm : ∀ e : Fin 2 → ℝ,
      fderiv ℝ (fun q ↦ fderiv ℝ u q e) p =
        (ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ u) p) :=
    fun e ↦ ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp p hfd.hasFDerivAt).fderiv
  change fderiv ℝ (fun q ↦ fderiv ℝ u q (coordVecField 2 0 q)) p (coordVecField 2 1 p) =
    fderiv ℝ (fun q ↦ fderiv ℝ u q (coordVecField 2 1 q)) p (coordVecField 2 0 p)
  simp only [coordVecField, hclm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single 1 1) (Pi.single 0 1)

private lemma integral_eq_zero_of_hasDerivAt_compactSupport
    {f f' : ℝ → ℂ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hcs : HasCompactSupport f) :
    ∫ x : ℝ, f' x = 0 := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 1
  have hMpos : 0 < M := by positivity
  have hvan : ∀ x : ℝ, M ≤ |x| → x ∉ tsupport f := by
    intro x hx hmem
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    linarith [lt_of_le_of_lt (le_max_left R 0) (lt_add_one (max R 0))]
  have hfM : f M = 0 :=
    image_eq_zero_of_notMem_tsupport (hvan M (by rw [abs_of_pos hMpos]))
  have hfnegM : f (-M) = 0 :=
    image_eq_zero_of_notMem_tsupport (hvan (-M) (by rw [abs_neg, abs_of_pos hMpos]))
  have hf'zero : ∀ x ∉ Ioc (-M) M, f' x = 0 := by
    intro x hx
    have habs : M ≤ |x| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : f =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).mp (hvan x habs)
    exact (hderiv x).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf'zero,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hf'.intervalIntegrable _ _),
    hfM, hfnegM, sub_self]

private lemma integral_finTwo_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 2 → ℝ) → E} (hF : Integrable F volume) :
    ∫ p : Fin 2 → ℝ, F p = ∫ x : ℝ, ∫ y : ℝ, F ![x, y] := by
  have hmp := volume_preserving_finTwoArrow ℝ
  have h1 : ∫ p : Fin 2 → ℝ, F p = ∫ q : ℝ × ℝ, F ![q.1, q.2] := by
    simpa [MeasurableEquiv.finTwoArrow_symm_apply] using (hmp.symm.integral_comp' (g := F)).symm
  have hF' : Integrable (fun q : ℝ × ℝ ↦ F ![q.1, q.2]) volume :=
    (hmp.symm.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding
      (g := F)).mpr hF
  rw [h1]
  exact integral_prod _ hF'

private lemma integral_finTwo_eq_prod_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 2 → ℝ) → E} (hF : Integrable F volume) :
    ∫ p : Fin 2 → ℝ, F p = ∫ y : ℝ, ∫ x : ℝ, F ![x, y] := by
  have hmp := volume_preserving_finTwoArrow ℝ
  have h1 : ∫ p : Fin 2 → ℝ, F p = ∫ q : ℝ × ℝ, F ![q.1, q.2] := by
    simpa [MeasurableEquiv.finTwoArrow_symm_apply] using (hmp.symm.integral_comp' (g := F)).symm
  have hF' : Integrable (fun q : ℝ × ℝ ↦ F ![q.1, q.2]) volume :=
    (hmp.symm.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding
      (g := F)).mpr hF
  rw [h1]
  exact integral_prod_symm _ hF'

private def l2Inner (f g : (Fin 2 → ℝ) → ℂ) : ℂ :=
  ∫ p : Fin 2 → ℝ, f p * starRingEnd ℂ (g p)

private lemma l2Inner_conj_symm (f g : (Fin 2 → ℝ) → ℂ) :
    starRingEnd ℂ (l2Inner f g) = l2Inner g f := by
  simp only [l2Inner, ← integral_conj]
  congr 1
  ext p
  simp [mul_comm]

private lemma integrable_mul_conj {f g : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hcsf : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun p ↦ f p * starRingEnd ℂ (g p)) volume :=
  (hf.mul (Complex.continuous_conj.comp hg)).integrable_of_hasCompactSupport hcsf.mul_right

private lemma l2Inner_coord_ibp_zero {f g : (Fin 2 → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcsf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) :
    l2Inner (vecFieldDeriv (coordVecField 2 0) f) g =
      -l2Inner f (vecFieldDeriv (coordVecField 2 0) g) := by
  have hfc := contDiff_coordVecFieldDeriv hf 0
  have hgc := contDiff_coordVecFieldDeriv hg 0
  have hint1 := integrable_mul_conj hfc.continuous (hasCompactSupport_vecFieldDeriv hcsf)
    hg.continuous
  have hint2 := integrable_mul_conj hf.continuous hcsf hgc.continuous
  have hadd : Integrable (fun p ↦ vecFieldDeriv (coordVecField 2 0) f p *
      starRingEnd ℂ (g p) +
      f p * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 0) g p)) volume :=
    hint1.add hint2
  have hsum : l2Inner (vecFieldDeriv (coordVecField 2 0) f) g +
      l2Inner f (vecFieldDeriv (coordVecField 2 0) g) = 0 := by
    simp only [l2Inner]
    rw [← integral_add hint1 hint2]
    change ∫ p, (vecFieldDeriv (coordVecField 2 0) f p * starRingEnd ℂ (g p) +
        f p * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 0) g p)) = 0
    rw [integral_finTwo_eq_prod_symm hadd]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ f ![t, y] * starRingEnd ℂ (g ![t, y]))
        (vecFieldDeriv (coordVecField 2 0) f ![x, y] * starRingEnd ℂ (g ![x, y]) +
          f ![x, y] * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 0) g ![x, y])) x := by
      intro x
      exact (hasDerivAt_slice_zero hf x y).mul
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_slice_zero hg x y))
    have hcont : Continuous (fun x : ℝ ↦
        vecFieldDeriv (coordVecField 2 0) f ![x, y] * starRingEnd ℂ (g ![x, y]) +
          f ![x, y] * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 0) g ![x, y])) := by
      have hs : Continuous (fun x : ℝ ↦ (![x, y] : Fin 2 → ℝ)) :=
        continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_id; exact continuous_const]
      have h1 := (hfc.continuous.comp hs).mul (Complex.continuous_conj.comp (hg.continuous.comp hs))
      have h2 := (hf.continuous.comp hs).mul (Complex.continuous_conj.comp (hgc.continuous.comp hs))
      exact h1.add h2
    have hcs1 : HasCompactSupport (fun t : ℝ ↦ f ![t, y] * starRingEnd ℂ (g ![t, y])) := by
      obtain ⟨R, hR⟩ := hcsf.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
      intro t ht
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at ht
      have hmem : (![t, y] : Fin 2 → ℝ) ∈ Metric.closedBall 0 R := hR (subset_tsupport f ht.1)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      have hle : ‖t‖ ≤ ‖(![t, y] : Fin 2 → ℝ)‖ := by
        simpa using norm_le_pi_norm (![t, y] : Fin 2 → ℝ) 0
      exact hle.trans hmem
    exact integral_eq_zero_of_hasDerivAt_compactSupport hderiv hcont hcs1
  exact eq_neg_of_add_eq_zero_left hsum

private lemma l2Inner_coord_ibp_one {f g : (Fin 2 → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcsf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) :
    l2Inner (vecFieldDeriv (coordVecField 2 1) f) g =
      -l2Inner f (vecFieldDeriv (coordVecField 2 1) g) := by
  have hfc := contDiff_coordVecFieldDeriv hf 1
  have hgc := contDiff_coordVecFieldDeriv hg 1
  have hint1 := integrable_mul_conj hfc.continuous (hasCompactSupport_vecFieldDeriv hcsf)
    hg.continuous
  have hint2 := integrable_mul_conj hf.continuous hcsf hgc.continuous
  have hadd : Integrable (fun p ↦ vecFieldDeriv (coordVecField 2 1) f p *
      starRingEnd ℂ (g p) +
      f p * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 1) g p)) volume :=
    hint1.add hint2
  have hsum : l2Inner (vecFieldDeriv (coordVecField 2 1) f) g +
      l2Inner f (vecFieldDeriv (coordVecField 2 1) g) = 0 := by
    simp only [l2Inner]
    rw [← integral_add hint1 hint2]
    change ∫ p, (vecFieldDeriv (coordVecField 2 1) f p * starRingEnd ℂ (g p) +
        f p * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 1) g p)) = 0
    rw [integral_finTwo_eq_prod hadd]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    have hderiv : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ f ![x, s] * starRingEnd ℂ (g ![x, s]))
        (vecFieldDeriv (coordVecField 2 1) f ![x, y] * starRingEnd ℂ (g ![x, y]) +
          f ![x, y] * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 1) g ![x, y])) y := by
      intro y
      exact (hasDerivAt_slice_one hf x y).mul
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_slice_one hg x y))
    have hcont : Continuous (fun y : ℝ ↦
        vecFieldDeriv (coordVecField 2 1) f ![x, y] * starRingEnd ℂ (g ![x, y]) +
          f ![x, y] * starRingEnd ℂ (vecFieldDeriv (coordVecField 2 1) g ![x, y])) := by
      have hs : Continuous (fun y : ℝ ↦ (![x, y] : Fin 2 → ℝ)) :=
        continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_const; exact continuous_id]
      have h1 := (hfc.continuous.comp hs).mul (Complex.continuous_conj.comp (hg.continuous.comp hs))
      have h2 := (hf.continuous.comp hs).mul (Complex.continuous_conj.comp (hgc.continuous.comp hs))
      exact h1.add h2
    have hcs1 : HasCompactSupport (fun s : ℝ ↦ f ![x, s] * starRingEnd ℂ (g ![x, s])) := by
      obtain ⟨R, hR⟩ := hcsf.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
      intro s hs
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hs
      have hmem : (![x, s] : Fin 2 → ℝ) ∈ Metric.closedBall 0 R := hR (subset_tsupport f hs.1)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      have hle : ‖s‖ ≤ ‖(![x, s] : Fin 2 → ℝ)‖ := by
        simpa using norm_le_pi_norm (![x, s] : Fin 2 → ℝ) 1
      exact hle.trans hmem
    exact integral_eq_zero_of_hasDerivAt_compactSupport hderiv hcont hcs1
  exact eq_neg_of_add_eq_zero_left hsum

private lemma eLpNorm_two_eq_ofReal_sqrt {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hcs : HasCompactSupport f) :
    eLpNorm f (ENNReal.ofReal 2) volume = ENNReal.ofReal (Real.sqrt (∫ p, ‖f p‖ ^ 2)) := by
  have h2ne0 : ENNReal.ofReal 2 ≠ 0 := by simp
  have h2top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun p : Fin 2 → ℝ ↦ ‖f p‖ ^ (2 : ℝ)) volume :=
    (hf.norm.rpow_const fun _ ↦ Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ (2 : ℝ)) hcs (by norm_num))
  have hlint : ∫⁻ p : Fin 2 → ℝ, ‖f p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ p, ‖f p‖ ^ (2 : ℝ)) := by
    calc ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ)
        = ∫⁻ p, ENNReal.ofReal (‖f p‖ ^ (2 : ℝ)) := by
          refine lintegral_congr fun p ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      _ = ENNReal.ofReal (∫ p, ‖f p‖ ^ (2 : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun p ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  rw [eLpNorm_eq_eLpNorm' h2ne0 h2top, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal (by norm_num), hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ← Real.sqrt_eq_rpow]
  · simp only [Real.rpow_two]
  · exact hf.aestronglyMeasurable

private def crPoly : WeightedDiffPoly 2 2 :=
  ⟨2, [([0], fun _ ↦ 1), ([1], fun _ ↦ Complex.I)]⟩

private lemma crPoly_eval (v : (Fin 2 → ℝ) → ℂ) (p : Fin 2 → ℝ) :
    crPoly.eval (coordVecField 2) v p =
      vecFieldDeriv (coordVecField 2 0) v p +
        Complex.I * vecFieldDeriv (coordVecField 2 1) v p := by
  simp [crPoly, WeightedDiffPoly.eval_apply, evalWordOp]

private lemma crPoly_l2_identity (v : (Fin 2 → ℝ) → ℂ)
    (hv : ContDiff ℝ ∞ v) (hcsv : HasCompactSupport v) :
    ∫ p, ‖crPoly.eval (coordVecField 2) v p‖ ^ 2 =
      (∫ p, ‖vecFieldDeriv (coordVecField 2 0) v p‖ ^ 2) +
        ∫ p, ‖vecFieldDeriv (coordVecField 2 1) v p‖ ^ 2 := by
  set dx := vecFieldDeriv (coordVecField 2 0) v
  set dy := vecFieldDeriv (coordVecField 2 1) v
  have hdx_cd := contDiff_coordVecFieldDeriv hv 0
  have hdy_cd := contDiff_coordVecFieldDeriv hv 1
  have hdx_cs : HasCompactSupport dx := hasCompactSupport_vecFieldDeriv hcsv
  have hdy_cs : HasCompactSupport dy := hasCompactSupport_vecFieldDeriv hcsv
  have hi_dx : Integrable (fun p ↦ ‖dx p‖ ^ 2) volume :=
    ((continuous_pow 2).comp hdx_cd.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) hdx_cs (by simp))
  have hi_dy : Integrable (fun p ↦ ‖dy p‖ ^ 2) volume :=
    ((continuous_pow 2).comp hdy_cd.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) hdy_cs (by simp))
  have hi_cr := integrable_mul_conj hdx_cd.continuous hdx_cs hdy_cd.continuous
  have hip_real : starRingEnd ℂ (l2Inner dx dy) = l2Inner dx dy := by
    rw [l2Inner_conj_symm]
    change l2Inner (vecFieldDeriv (coordVecField 2 1) v) dx = l2Inner dx dy
    rw [l2Inner_coord_ibp_one hv hcsv hdx_cd]
    have hcomm : vecFieldDeriv (coordVecField 2 1) dx =
        vecFieldDeriv (coordVecField 2 0) dy := by
      ext p
      exact coordVecFieldDeriv_comm hv p
    rw [hcomm, ← l2Inner_coord_ibp_zero hv hcsv hdy_cd]
  have him_zero : (l2Inner dx dy).im = 0 := by
    have := congrArg Complex.im hip_real
    simp only [Complex.conj_im] at this
    linarith
  have hcross : ∫ p, (dx p * starRingEnd ℂ (Complex.I * dy p)).re = 0 := by
    have hfn : (fun p ↦ (dx p * starRingEnd ℂ (Complex.I * dy p)).re) =
        fun p ↦ Complex.reCLM (-Complex.I * (dx p * starRingEnd ℂ (dy p))) := by
      ext p
      simp only [map_mul, Complex.conj_I, Complex.reCLM_apply]
      ring_nf
    rw [hfn, ContinuousLinearMap.integral_comp_comm Complex.reCLM (hi_cr.const_mul (-Complex.I)),
      integral_const_mul]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
      zero_mul, Complex.neg_im, Complex.I_im, zero_sub]
    simp only [l2Inner] at him_zero
    change -(-1 * (∫ a, dx a * starRingEnd ℂ (dy a)).im) = 0
    linarith
  have hcross_int :
      Integrable (fun p ↦ 2 * (dx p * starRingEnd ℂ (Complex.I * dy p)).re) volume := by
    have hfn : (fun p ↦ 2 * (dx p * starRingEnd ℂ (Complex.I * dy p)).re) =
        fun p ↦ 2 * Complex.reCLM (-Complex.I * (dx p * starRingEnd ℂ (dy p))) := by
      ext p
      simp only [map_mul, Complex.conj_I, Complex.reCLM_apply]
      ring_nf
    rw [hfn]
    exact (Complex.reCLM.integrable_comp (hi_cr.const_mul (-Complex.I))).const_mul 2
  have hpt : ∀ p, ‖crPoly.eval (coordVecField 2) v p‖ ^ 2 =
      ‖dx p‖ ^ 2 + ‖dy p‖ ^ 2 + 2 * (dx p * starRingEnd ℂ (Complex.I * dy p)).re := by
    intro p
    rw [crPoly_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_I, one_mul]
  calc ∫ p, ‖crPoly.eval (coordVecField 2) v p‖ ^ 2
      = ∫ p, ((‖dx p‖ ^ 2 + ‖dy p‖ ^ 2) +
          2 * (dx p * starRingEnd ℂ (Complex.I * dy p)).re) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ p, ‖dx p‖ ^ 2 + ‖dy p‖ ^ 2) +
          ∫ p, 2 * (dx p * starRingEnd ℂ (Complex.I * dy p)).re :=
        integral_add (hi_dx.add hi_dy) hcross_int
    _ = (∫ p, ‖dx p‖ ^ 2) + (∫ p, ‖dy p‖ ^ 2) +
          2 * ∫ p, (dx p * starRingEnd ℂ (Complex.I * dy p)).re := by
        rw [integral_add hi_dx hi_dy, integral_const_mul]
    _ = (∫ p, ‖dx p‖ ^ 2) + ∫ p, ‖dy p‖ ^ 2 := by rw [hcross, mul_zero, add_zero]

/-- **Non-degenerate 2D Cauchy–Riemann witness (standard Lean axioms):**
on the open unit ball `Ω = Metric.ball 0 1 ⊆ (Fin 2 → ℝ)` (`n = 2`, `r = 2`, `s = 1`) with
weights `d = fun _ ↦ 2` (`1 ≤ d i` and `d i ∣ 2`), the coordinate frame `X = coordVecField 2` and
the Cauchy–Riemann operator `P u = X₀ u + i X₁ u` of formal degree `P.deg = 2` satisfy
Hörmander's step-`1` condition, smooth weighted coefficients, and the local $L^2$ maximal
subelliptic estimate, verified unconditionally via integration by parts.
-/
example :
    let Ω : Set (Fin 2 → ℝ) := Metric.ball (0 : Fin 2 → ℝ) 1
    let d : Fin 2 → ℕ := fun _ ↦ 2
    let X : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := coordVecField 2
    let P : WeightedDiffPoly 2 2 := crPoly
    Ω.Nonempty ∧ IsOpen Ω ∧ (1 : ℕ) ≤ 1 ∧ (∀ i : Fin 2, 1 ≤ d i) ∧
      (∀ i : Fin 2, ContDiff ℝ ∞ (X i)) ∧ IsHormanderGeneratingOn Ω 1 X ∧
      P.IsSmoothCoeff d ∧ (∀ i : Fin 2, d i ∣ P.deg) ∧
      HasLocalMaximalSubellipticEstimate Ω d X P 2 := by
  refine ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, Metric.isOpen_ball, le_rfl,
    fun _ ↦ Nat.le_succ 1, fun _ ↦ contDiff_const,
    isHormanderGeneratingOn_coordVecField 2 (Metric.ball 0 1), ?_, fun _ ↦ dvd_refl 2, ?_⟩
  · intro term hterm
    simp only [crPoly, List.mem_cons, List.not_mem_nil, or_false] at hterm
    rcases hterm with rfl | rfl <;> exact ⟨by simp [crPoly, weightedWordDeg], contDiff_const⟩
  · intro K _ _ word hword
    refine ⟨1, zero_lt_one, fun u hu hcsu _ ↦ ?_⟩
    simp only [ENNReal.ofReal_one, one_mul]
    have hP_cd : ContDiff ℝ ∞ (crPoly.eval (coordVecField 2) u) := by
      have hfn : crPoly.eval (coordVecField 2) u =
          fun p ↦ vecFieldDeriv (coordVecField 2 0) u p +
            Complex.I * vecFieldDeriv (coordVecField 2 1) u p := by
        ext p; exact crPoly_eval u p
      rw [hfn]
      exact (contDiff_coordVecFieldDeriv hu 0).add
        (contDiff_const.mul (contDiff_coordVecFieldDeriv hu 1))
    have hP_cs : HasCompactSupport (crPoly.eval (coordVecField 2) u) := by
      have hfn : crPoly.eval (coordVecField 2) u =
          fun p ↦ vecFieldDeriv (coordVecField 2 0) u p +
            Complex.I * vecFieldDeriv (coordVecField 2 1) u p := by
        ext p; exact crPoly_eval u p
      rw [hfn]
      exact (hasCompactSupport_vecFieldDeriv hcsu).add
        (hasCompactSupport_vecFieldDeriv hcsu).mul_left
    cases word with
    | nil =>
      simp only [evalWordOp_nil]
      exact le_add_self
    | cons i rest =>
      cases rest with
      | nil =>
        have hid := crPoly_l2_identity u hu hcsu
        fin_cases i
        · have hle : ∫ p, ‖vecFieldDeriv (coordVecField 2 0) u p‖ ^ 2 ≤
              ∫ p, ‖crPoly.eval (coordVecField 2) u p‖ ^ 2 := by
            rw [hid]
            exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
          have hnorm : eLpNorm (evalWordOp (coordVecField 2) [0] u) (ENNReal.ofReal 2) volume ≤
              eLpNorm (crPoly.eval (coordVecField 2) u) (ENNReal.ofReal 2) volume := by
            simp only [evalWordOp_cons, evalWordOp_nil]
            rw [eLpNorm_two_eq_ofReal_sqrt (contDiff_coordVecFieldDeriv hu 0).continuous
                (hasCompactSupport_vecFieldDeriv hcsu),
              eLpNorm_two_eq_ofReal_sqrt hP_cd.continuous hP_cs]
            exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)
          exact hnorm.trans le_self_add
        · have hle : ∫ p, ‖vecFieldDeriv (coordVecField 2 1) u p‖ ^ 2 ≤
              ∫ p, ‖crPoly.eval (coordVecField 2) u p‖ ^ 2 := by
            rw [hid]
            exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
          have hnorm : eLpNorm (evalWordOp (coordVecField 2) [1] u) (ENNReal.ofReal 2) volume ≤
              eLpNorm (crPoly.eval (coordVecField 2) u) (ENNReal.ofReal 2) volume := by
            simp only [evalWordOp_cons, evalWordOp_nil]
            rw [eLpNorm_two_eq_ofReal_sqrt (contDiff_coordVecFieldDeriv hu 1).continuous
                (hasCompactSupport_vecFieldDeriv hcsu),
              eLpNorm_two_eq_ofReal_sqrt hP_cd.continuous hP_cs]
            exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)
          exact hnorm.trans le_self_add
      | cons j rest' =>
        simp only [crPoly, weightedWordDeg_cons] at hword
        omega

end JointWitness

end PaperLib.Manifold
