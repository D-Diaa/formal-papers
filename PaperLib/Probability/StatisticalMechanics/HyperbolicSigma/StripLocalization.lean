module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Probability.StatisticalMechanics.HyperbolicSigma.SinglePinning
public import PaperLib.Probability.StatisticalMechanics.HyperbolicSigma.StripBounds

import Mathlib.MeasureTheory.Group.Integral

/-!
# Strip Localization and Walk Moment Bounds for the `H^{2|2}` Hyperbolic Sigma Model

This module establishes the core fluctuation estimates for the `H^{2|2}` hyperbolic sigma model on
finite graphs and quasi-one-dimensional bounded-width strips:

1. **Edge-Halving Walk Moment Bound**: Integrability and upper bound
   `E[exp (p * (t u - t v))] ≤ (√2 * exp (p ^ 2 / βMin)) ^ w.length` for any walk `w : G.Walk u v`,
   with graph-distance (`G.dist u v`) and connected-diameter (`Fintype.card V - 1`) corollaries.
2. **Exact Mermin–Wagner Hyperbolic-Cosine Shift Inequality**: Using Kirchhoff's Matrix-Tree
   Theorem (`SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree`), discrete Cauchy–Schwarz
   over spanning trees, and translation invariance of `gradientMarginalDensity`, bounds
   `E[exp ((t y - t x) / 2)]` under single-site pinning `singlePinning x ε₀` (`0 < ε₀`) for any
   shift `a : V → ℝ` with `a x = 0`.
3. **Sharp Exponential Decay on Bounded-Width Layered Graphs**: Specializing to `stripShift` yields
   prefactor-1 decay `E[exp ((t y - t x) / 2)] ≤ exp (-stripDecayRate W βMax * |ℓ y - ℓ x|)`.
4. **General Fractional Moments `s ∈ (0, 1)`**: Hölder interpolation (via weighted AM–GM)
   extends exponential decay to all `s ∈ Set.Ioo (0 : ℝ) 1` with rate
   `2 * min s (1 - s) * stripDecayRate W βMax` (with integrability established on
   `Set.Icc (0 : ℝ) 1`).

## Main declarations

- `integrable_exp_mul_sub_mul_horosphericalMarginalDensity_of_walk`,
  `integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_walk`,
  `integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_reachable`,
  `integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_connected`
- `integrable_exp_mul_sub_mul_horosphericalMarginalDensity_singlePinning_of_mem_Icc`,
  `integrable_exp_half_sub_mul_horosphericalMarginalDensity_singlePinning`,
  `integral_exp_half_sub_mul_horosphericalMarginalDensity_le_merminWagner`
- `integral_exp_half_sub_mul_horosphericalMarginalDensity_le_stripDecay`,
  `integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_stripDecay`
-/

public section

open MeasureTheory Real
open scoped Finset Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Edge-Halving Walk Moment Bound -/

section WalkMomentBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_le_walkExpMomentFactor {βMin : ℝ} (hβMin : 0 < βMin) (p : ℝ) :
    1 ≤ walkExpMomentFactor βMin p := by
  rw [walkExpMomentFactor_def]
  have h1 : (1 : ℝ) ≤ √2 := by rw [← sqrt_one]; exact sqrt_le_sqrt (by norm_num)
  have h2 : (1 : ℝ) ≤ exp (p ^ 2 / βMin) := one_le_exp (by positivity)
  nlinarith

omit [DecidableEq V] in
private lemma half_sum_cosh_sub_one_eq_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (t : V → ℝ) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (if G.Adj i j then β i j * (cosh (t i - t j) - 1) else 0) =
      ∑ e ∈ G.edgeFinset, SimpleGraph.sym2Weight β e * (cosh (edgeAbsDiff t e) - 1) := by
  have hsymm : ∀ i j : V, β i j * (cosh (t i - t j) - 1) = β j i * (cosh (t j - t i) - 1) :=
    fun i j ↦ by rw [hβsymm i j, show t j - t i = -(t i - t j) by ring, cosh_neg]
  rw [half_sum_adj_eq_sum_edgeFinset G _ hsymm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ i j =>
    rw [Sym2.lift_mk, SimpleGraph.sym2Weight_mk_of_symm hβsymm, edgeAbsDiff_mk, cosh_abs]

private lemma exp_mul_sub_mul_horosphericalMarginalDensity_le_of_trail
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) {u v : V} (w : G.Walk u v) (hw : w.IsTrail)
    (p : ℝ) (t : V → ℝ) :
    exp (p * (t u - t v)) * horosphericalMarginalDensity G β ε t ≤
      walkExpMomentFactor βMin p ^ w.length *
        horosphericalMarginalDensity G (halveEdgeSetWeight w.edges.toFinset β) ε t := by
  classical
  set S : Finset (Sym2 V) := w.edges.toFinset
  set β' : V → V → ℝ := halveEdgeSetWeight S β
  have hβpos : ∀ i j, G.Adj i j → 0 < β i j := fun i j h ↦ lt_of_lt_of_le hβMin (hβge i j h)
  have hβ'symm := halveEdgeSetWeight_symm S hβsymm
  have hcard : S.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges]
  have hsub : S ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hdet := sqrt_det_horosphericalMatrix_le_pow_sqrt_two_mul_halveEdgeSetWeight G S
    hβsymm hβpos hε t
  rw [hcard] at hdet
  have hwalk := walk_exp_telescoping_le_factor_pow hβsymm hβMin hβge p t w hw
  set Eβ : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if G.Adj i j then β i j * (cosh (t i - t j) - 1) else 0
  set Eβ' : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if G.Adj i j then β' i j * (cosh (t i - t j) - 1) else 0
  set ΔE : ℝ := ∑ e ∈ S, (SimpleGraph.sym2Weight β e / 2) * (cosh (edgeAbsDiff t e) - 1)
  have hboltz : Eβ - Eβ' = ΔE := by
    dsimp only [Eβ, Eβ', ΔE]
    rw [half_sum_cosh_sub_one_eq_edgeFinset G hβsymm t,
      half_sum_cosh_sub_one_eq_edgeFinset G hβ'symm t, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ i j =>
        rw [SimpleGraph.sym2Weight_mk_of_symm hβsymm, SimpleGraph.sym2Weight_mk_of_symm hβ'symm,
          halveEdgeSetWeight_apply_mem β he]; ring
    · intro e _ heS
      induction e using Sym2.ind with | _ i j =>
        rw [SimpleGraph.sym2Weight_mk_of_symm hβsymm, SimpleGraph.sym2Weight_mk_of_symm hβ'symm,
          halveEdgeSetWeight_apply_notMem β heS, sub_self]
  set P : ℝ := ∑ i : V, ε i * (cosh (t i) - 1)
  have hexp_eq : exp (-Eβ - P) = exp (-ΔE) * exp (-Eβ' - P) := by
    rw [← exp_add]; congr 1; linarith [hboltz]
  rw [horosphericalMarginalDensity_apply G β ε t, horosphericalMarginalDensity_apply G β' ε t,
    show -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
      if G.Adj i j then β i j * (cosh (t i - t j) - 1) else 0) = -Eβ by dsimp only [Eβ]; ring,
    show -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
      if G.Adj i j then β' i j * (cosh (t i - t j) - 1) else 0) = -Eβ' by dsimp only [Eβ']; ring]
  set C : ℝ := (√(2 * π) ^ Fintype.card V)⁻¹ * (∏ j : V, exp (-t j))
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ exp_nonneg _)
  calc exp (p * (t u - t v)) * (C * √(horosphericalMatrix G β ε t).det * exp (-Eβ - P))
      ≤ C * √(horosphericalMatrix G β' ε t).det *
          (√2 ^ w.length * exp (p * (t u - t v))) * exp (-Eβ - P) :=
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdet hC) (exp_nonneg (-Eβ - P)))
          (exp_nonneg (p * (t u - t v)))).trans_eq (by ring)
    _ ≤ C * √(horosphericalMatrix G β' ε t).det *
          (walkExpMomentFactor βMin p ^ w.length * exp ΔE) * exp (-Eβ - P) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwalk
            (mul_nonneg hC (sqrt_nonneg (horosphericalMatrix G β' ε t).det)))
          (exp_nonneg (-Eβ - P))
    _ = walkExpMomentFactor βMin p ^ w.length *
          (C * √(horosphericalMatrix G β' ε t).det * exp (-Eβ' - P)) *
          (exp ΔE * exp (-ΔE)) := by rw [hexp_eq]; ring
    _ = walkExpMomentFactor βMin p ^ w.length *
          (C * √(horosphericalMatrix G β' ε t).det * exp (-Eβ' - P)) := by
        rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **Integrability of exponential walk moments**: for any finite simple graph `G` with symmetric
edge weights `β i j ≥ βMin > 0`, component-pinned `ε`, walk `w : G.Walk u v`, and `p : ℝ`, the
weighted density `t ↦ exp (p * (t u - t v)) * horosphericalMarginalDensity G β ε t` is
integrable. -/
theorem integrable_exp_mul_sub_mul_horosphericalMarginalDensity_of_walk
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) {u v : V} (w : G.Walk u v) (p : ℝ) :
    Integrable (fun t : V → ℝ ↦ exp (p * (t u - t v)) *
      horosphericalMarginalDensity G β ε t) volume := by
  let w' := w.toPath
  let S := w'.1.edges.toFinset
  have hβpos : ∀ i j, G.Adj i j → 0 < β i j := fun i j h ↦ lt_of_lt_of_le hβMin (hβge i j h)
  have hdom := (integrable_horosphericalMarginalDensity G (halveEdgeSetWeight_symm S hβsymm)
    (fun _ _ h ↦ halveEdgeSetWeight_pos S hβpos h) hε).const_mul
      (walkExpMomentFactor βMin p ^ w'.1.length)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact ((continuous_exp.comp (continuous_const.mul
      ((continuous_apply u).sub (continuous_apply v)))).mul
      (continuous_horosphericalMarginalDensity G β ε)).aestronglyMeasurable
  · rw [norm_of_nonneg (mul_nonneg (exp_nonneg _) (horosphericalMarginalDensity_nonneg G β ε t))]
    exact exp_mul_sub_mul_horosphericalMarginalDensity_le_of_trail G hβsymm hβMin hβge hε
      w'.1 w'.2.isTrail p t

/-- **Edge-Halving Walk Moment Bound**: for any walk `w : G.Walk u v` on a finite simple graph `G`
with symmetric edge weights `β i j ≥ βMin > 0` and component-pinned `ε`,
`E[exp (p * (t u - t v))] ≤ (√2 * exp (p ^ 2 / βMin)) ^ w.length`. -/
theorem integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_walk
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) {u v : V} (w : G.Walk u v) (p : ℝ) :
    ∫ t : V → ℝ, exp (p * (t u - t v)) * horosphericalMarginalDensity G β ε t ≤
      walkExpMomentFactor βMin p ^ w.length := by
  let w' := w.toPath
  let S := w'.1.edges.toFinset
  have hβpos : ∀ i j, G.Adj i j → 0 < β i j := fun i j h ↦ lt_of_lt_of_le hβMin (hβge i j h)
  have hdom := (integrable_horosphericalMarginalDensity G (halveEdgeSetWeight_symm S hβsymm)
    (fun _ _ h ↦ halveEdgeSetWeight_pos S hβpos h) hε).const_mul
      (walkExpMomentFactor βMin p ^ w'.1.length)
  calc ∫ t : V → ℝ, exp (p * (t u - t v)) * horosphericalMarginalDensity G β ε t
      ≤ ∫ t : V → ℝ, walkExpMomentFactor βMin p ^ w'.1.length *
          horosphericalMarginalDensity G (halveEdgeSetWeight S β) ε t :=
        integral_mono (integrable_exp_mul_sub_mul_horosphericalMarginalDensity_of_walk
          G hβsymm hβMin hβge hε w p) hdom fun t ↦
          exp_mul_sub_mul_horosphericalMarginalDensity_le_of_trail G hβsymm hβMin hβge hε
            w'.1 w'.2.isTrail p t
    _ = walkExpMomentFactor βMin p ^ w'.1.length := by
        rw [integral_const_mul, integral_horosphericalMarginalDensity G
          (halveEdgeSetWeight_symm S hβsymm) (fun _ _ h ↦ halveEdgeSetWeight_pos S hβpos h) hε,
          mul_one]
    _ ≤ walkExpMomentFactor βMin p ^ w.length :=
        pow_le_pow_right₀ (one_le_walkExpMomentFactor hβMin p) w.length_bypass_le_length

/-- Graph-distance corollary of the edge-halving walk moment bound: whenever `u` and `v` are
reachable in `G`, `E[exp (p * (t u - t v))] ≤ walkExpMomentFactor βMin p ^ G.dist u v`. -/
theorem integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_reachable
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) {u v : V} (huv : G.Reachable u v) (p : ℝ) :
    ∫ t : V → ℝ, exp (p * (t u - t v)) * horosphericalMarginalDensity G β ε t ≤
      walkExpMomentFactor βMin p ^ G.dist u v := by
  obtain ⟨w, hw⟩ := huv.exists_walk_length_eq_dist
  rw [← hw]
  exact integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_walk
    G hβsymm hβMin hβge hε w p

/-- Connected-graph diameter corollary of the edge-halving walk moment bound: on any connected
finite graph `G`,
`E[exp (p * (t u - t v))] ≤ walkExpMomentFactor βMin p ^ (Fintype.card V - 1)`. -/
theorem integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_connected
    {G : SimpleGraph V} (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (u v : V) (p : ℝ) :
    ∫ t : V → ℝ, exp (p * (t u - t v)) * horosphericalMarginalDensity G β ε t ≤
      walkExpMomentFactor βMin p ^ (Fintype.card V - 1) := by
  obtain ⟨w⟩ := hG u v
  let w' := w.toPath
  have hlen : w'.1.length ≤ Fintype.card V - 1 := by have := w'.2.length_lt; omega
  exact (integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_of_walk
    G hβsymm hβMin hβge hε w'.1 p).trans
    (pow_le_pow_right₀ (one_le_walkExpMomentFactor hβMin p) hlen)

end WalkMomentBound

/-! ### 2. Exact Mermin–Wagner Hyperbolic-Cosine Shift Inequality -/

section MerminWagnerShift

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exp_mul_le_one_add_exp {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    exp (s * r) ≤ 1 + exp r := by
  rcases le_total r 0 with hr | hr
  · linarith [exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hr), exp_nonneg r]
  · linarith [exp_le_exp.mpr (show s * r ≤ r by nlinarith [hs.2])]

/-- For any `s ∈ [0, 1]` on a connected graph with single-site pinning at `x`, the fractional
exponential moment integrand `exp (s * (t y - t x)) * horosphericalMarginalDensity` is
integrable. -/
theorem integrable_exp_mul_sub_mul_horosphericalMarginalDensity_singlePinning_of_mem_Icc
    {G : SimpleGraph V} (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) (x y : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun t : V → ℝ ↦ exp (s * (t y - t x)) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t) volume := by
  have hdom := (integrable_horosphericalMarginalDensity G hβsymm hβpos
    (isComponentPinned_singlePinning hG x hε₀)).add
    (integrable_exp_sub_mul_horosphericalMarginalDensity_singlePinning hG hβsymm hβpos x y hε₀)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact ((continuous_exp.comp (continuous_const.mul
      ((continuous_apply y).sub (continuous_apply x)))).mul
      (continuous_horosphericalMarginalDensity G β (singlePinning x ε₀))).aestronglyMeasurable
  · have hnn := horosphericalMarginalDensity_nonneg G β (singlePinning x ε₀) t
    rw [norm_of_nonneg (mul_nonneg (exp_nonneg _) hnn)]
    have := mul_le_mul_of_nonneg_right (exp_mul_le_one_add_exp hs (t y - t x)) hnn
    simp only [Pi.add_apply]; linarith

/-- Integrability of the half-moment `exp ((t y - t x) / 2)` under single-site pinning. -/
theorem integrable_exp_half_sub_mul_horosphericalMarginalDensity_singlePinning
    {G : SimpleGraph V} (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) (x y : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Integrable (fun t : V → ℝ ↦ exp ((t y - t x) / 2) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t) volume :=
  (integrable_exp_mul_sub_mul_horosphericalMarginalDensity_singlePinning_of_mem_Icc
    hG hβsymm hβpos x y hε₀ (s := 1 / 2) (by constructor <;> norm_num)).congr
    (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [show (1 / 2 : ℝ) * (t y - t x) = (t y - t x) / 2 by ring])

private lemma det_submatrix_ne_eq_adjugate (M : Matrix V V ℝ) (x : V) :
    (M.submatrix (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det = M.adjugate x x := by
  rw [Matrix.adjugate_apply]
  let e : {v : V // v = x} ⊕ {v : V // v ≠ x} ≃ V := Equiv.sumCompl (· = x)
  have hblock : (M.updateRow x (Pi.single x 1)).submatrix e e =
      Matrix.fromBlocks (1 : Matrix {v : V // v = x} {v : V // v = x} ℝ) 0
        (Matrix.of fun (p : {v : V // v ≠ x}) (q : {v : V // v = x}) ↦ M p.1 q.1)
        (M.submatrix (Subtype.val : {v : V // v ≠ x} → V) Subtype.val) := by
    ext p q; rcases p with p | p <;> rcases q with q | q
    · have hpq : p = q := Subtype.ext (p.2.trans q.2.symm); subst hpq; simp [e, p.2]
    · simp [e, p.2, q.2]
    · simp [e, p.2]
    · simp [e, p.2]
  rw [← Matrix.det_submatrix_equiv_self e (M.updateRow x (Pi.single x 1)), hblock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma det_submatrix_unpinnedHorosphericalMatrix_eq_sum_spanningTree
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (x : V) (t : V → ℝ) :
    ((unpinnedHorosphericalMatrix G β t).submatrix
      (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det =
      ∑ T : G.SpanningTree, ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (fun i j ↦ β i j * exp (t i + t j)) e := by
  have hlap : unpinnedHorosphericalMatrix G β t =
      SimpleGraph.weightedLapMatrix G (fun i j ↦ β i j * exp (t i + t j)) := by
    classical
    ext i j; by_cases hij : i = j
    · subst hij
      rw [unpinnedHorosphericalMatrix_apply_diag, SimpleGraph.weightedLapMatrix_apply_same]
    · rw [unpinnedHorosphericalMatrix_apply_of_ne G β t hij,
        SimpleGraph.weightedLapMatrix_apply_of_ne G _ hij]
  rw [det_submatrix_ne_eq_adjugate, hlap]
  exact SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G
    (fun i j ↦ by rw [hβsymm i j, add_comm (t i) (t j)]) x x

omit [DecidableEq V] in
private lemma spanningTree_weight_nonneg {G : SimpleGraph V} {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβnn : ∀ i j, G.Adj i j → 0 ≤ β i j)
    (t₀ : V → ℝ) (T : G.SpanningTree) :
    0 ≤ ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
      SimpleGraph.sym2Weight (fun i j ↦ β i j * exp (t₀ i + t₀ j)) e :=
  Finset.prod_nonneg fun e he ↦ by
    induction e using Sym2.ind with | _ i j =>
      have hadj : G.Adj i j := T.le (T.toSimpleGraph.mem_edgeSet.mp
        ((SimpleGraph.mem_edgeFinsetClassical _ _).mp he))
      rw [SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ by rw [hβsymm u v, add_comm (t₀ u)])]
      exact mul_nonneg (hβnn i j hadj) (exp_nonneg _)

private lemma det_submatrix_unpinned_shift_geom_mean
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβnn : ∀ i j, G.Adj i j → 0 ≤ β i j) (x : V) (t₀ a : V → ℝ) :
    √((unpinnedHorosphericalMatrix G β t₀).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det ≤
      √(√((unpinnedHorosphericalMatrix G β (t₀ - a)).submatrix
          (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det *
        √((unpinnedHorosphericalMatrix G β (t₀ + a)).submatrix
          (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det) := by
  let wT (T : G.SpanningTree) : ℝ := ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
    SimpleGraph.sym2Weight (fun i j ↦ β i j * exp (t₀ i + t₀ j)) e
  let αT (T : G.SpanningTree) : ℝ :=
    ∑ e ∈ T.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight (fun i j ↦ a i + a j) e
  have hwT_nn : ∀ T, 0 ≤ wT T := spanningTree_weight_nonneg hβsymm hβnn t₀
  have hshift (s : ℝ) : ((unpinnedHorosphericalMatrix G β (t₀ + s • a)).submatrix
      (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det =
      ∑ T : G.SpanningTree, wT T * exp (s * αT T) := by
    rw [det_submatrix_unpinnedHorosphericalMatrix_eq_sum_spanningTree G hβsymm x (t₀ + s • a)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ i j =>
      rw [SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ by
          rw [hβsymm u v, add_comm ((t₀ + s • a) u)]),
        SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ by rw [hβsymm u v, add_comm (t₀ u)]),
        SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ add_comm (a u) (a v)), mul_assoc, ← exp_add]
      congr 2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G.SpanningTree)
    (fun T ↦ √(wT T) * exp (-αT T / 2)) (fun T ↦ √(wT T) * exp (αT T / 2))
  have hL : (∑ T : G.SpanningTree,
      (√(wT T) * exp (-αT T / 2)) * (√(wT T) * exp (αT T / 2))) = ∑ T, wT T :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [show (√(wT T) * exp (-αT T / 2)) * (√(wT T) * exp (αT T / 2)) =
        (√(wT T) * √(wT T)) * (exp (-αT T / 2) * exp (αT T / 2)) by ring,
        mul_self_sqrt (hwT_nn T), ← exp_add, show -αT T / 2 + αT T / 2 = 0 by ring,
        exp_zero, mul_one]
  have hsq (s : ℝ) : (∑ T : G.SpanningTree, (√(wT T) * exp (s * αT T / 2)) ^ 2) =
      ∑ T, wT T * exp (s * αT T) := Finset.sum_congr rfl fun T _ ↦ by
    rw [mul_pow, sq_sqrt (hwT_nn T), ← exp_nat_mul]; congr 2; ring
  rw [hL, show (∑ T, (√(wT T) * exp (-αT T / 2)) ^ 2) = ∑ T, wT T * exp (-αT T) by
      simpa [neg_div] using hsq (-1),
    show (∑ T, (√(wT T) * exp (αT T / 2)) ^ 2) = ∑ T, wT T * exp (αT T) by simpa using hsq 1] at hcs
  rw [det_submatrix_unpinnedHorosphericalMatrix_eq_sum_spanningTree G hβsymm x t₀,
    show ((unpinnedHorosphericalMatrix G β (t₀ - a)).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det = ∑ T, wT T * exp (-αT T) by
      simpa [sub_eq_add_neg] using hshift (-1),
    show ((unpinnedHorosphericalMatrix G β (t₀ + a)).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det = ∑ T, wT T * exp (αT T) by
      simpa using hshift 1]
  exact sqrt_le_sqrt <| by
    rw [← sqrt_mul (Finset.sum_nonneg fun T _ ↦ mul_nonneg (hwT_nn T) (exp_nonneg _)),
      ← sqrt_sq (Finset.sum_nonneg fun T _ ↦ hwT_nn T)]
    exact sqrt_le_sqrt hcs

private lemma det_submatrix_unpinned_cosh_lower
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβnn : ∀ i j, G.Adj i j → 0 ≤ β i j) (x : V) (t₀ a : V → ℝ) :
    let βHat : V → V → ℝ := fun i j ↦ β i j / cosh (a i - a j)
    exp (-(1 / 2 : ℝ) * ∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e))) *
        √((unpinnedHorosphericalMatrix G β t₀).submatrix
          (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det ≤
      √((unpinnedHorosphericalMatrix G βHat t₀).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det := by
  intro βHat
  have hβHat_symm : ∀ i j, βHat i j = βHat j i := fun i j ↦ by
    dsimp only [βHat]; rw [hβsymm i j, show a j - a i = -(a i - a j) by ring, cosh_neg]
  have hdet_le :
      exp (-∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e))) *
        ((unpinnedHorosphericalMatrix G β t₀).submatrix
          (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det ≤
      ((unpinnedHorosphericalMatrix G βHat t₀).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det := by
    rw [det_submatrix_unpinnedHorosphericalMatrix_eq_sum_spanningTree G hβsymm x t₀,
      det_submatrix_unpinnedHorosphericalMatrix_eq_sum_spanningTree G hβHat_symm x t₀,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hTsub : T.toSimpleGraph.edgeFinsetClassical ⊆ G.edgeFinsetClassical := fun e he ↦
      (SimpleGraph.mem_edgeFinsetClassical G e).mpr
        (SimpleGraph.edgeSet_mono T.le ((SimpleGraph.mem_edgeFinsetClassical _ e).mp he))
    have hprod_eq : ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
          SimpleGraph.sym2Weight (fun i j ↦ βHat i j * exp (t₀ i + t₀ j)) e =
        (∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, (cosh (edgeAbsDiff a e))⁻¹) *
          ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
            SimpleGraph.sym2Weight (fun i j ↦ β i j * exp (t₀ i + t₀ j)) e := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ i j =>
        rw [SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ by rw [hβHat_symm u v, add_comm (t₀ u)]),
          SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ by rw [hβsymm u v, add_comm (t₀ u)]),
          edgeAbsDiff_mk, cosh_abs]; dsimp only [βHat]; ring
    have hexp_prod : exp (-∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e))) =
        ∏ e ∈ G.edgeFinsetClassical, (cosh (edgeAbsDiff a e))⁻¹ := by
      rw [← Finset.sum_neg_distrib, exp_sum]
      exact Finset.prod_congr rfl fun e _ ↦ by rw [exp_neg, exp_log (cosh_pos _)]
    have hprod_le : ∏ e ∈ G.edgeFinsetClassical, (cosh (edgeAbsDiff a e))⁻¹ ≤
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, (cosh (edgeAbsDiff a e))⁻¹ := by
      rw [← Finset.prod_sdiff hTsub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (cosh_pos _).le)
        (Finset.prod_le_one₀ (fun _ _ ↦ inv_nonneg.mpr (cosh_pos _).le) fun e _ ↦
          inv_le_one_of_one_le₀ <| by
            linarith [half_sq_le_cosh_sub_one (edgeAbsDiff a e), sq_nonneg (edgeAbsDiff a e)])
    rw [hprod_eq, hexp_prod]
    exact mul_le_mul_of_nonneg_right hprod_le (spanningTree_weight_nonneg hβsymm hβnn t₀ T)
  have hsqrt := sqrt_le_sqrt hdet_le
  rw [sqrt_mul (exp_nonneg _), sqrt_eq_rpow, ← exp_mul] at hsqrt
  convert hsqrt using 3; ring

omit [Fintype V] [DecidableEq V] in
private lemma extendZeroAt_sub_restrict {x : V} {a : V → ℝ} (hax : a x = 0)
    (τ : {v : V // v ≠ x} → ℝ) :
    SimpleGraph.extendZeroAt x (τ - fun v : {v : V // v ≠ x} ↦ a v.1) =
      SimpleGraph.extendZeroAt x τ - a := by
  ext v; rcases eq_or_ne v x with rfl | hv
  · simp [hax]
  · simp [SimpleGraph.extendZeroAt_of_ne x _ hv]

omit [Fintype V] [DecidableEq V] in
private lemma extendZeroAt_add_restrict {x : V} {a : V → ℝ} (hax : a x = 0)
    (τ : {v : V // v ≠ x} → ℝ) :
    SimpleGraph.extendZeroAt x (τ + fun v : {v : V // v ≠ x} ↦ a v.1) =
      SimpleGraph.extendZeroAt x τ + a := by
  ext v; rcases eq_or_ne v x with rfl | hv
  · simp [hax]
  · simp [SimpleGraph.extendZeroAt_of_ne x _ hv]

private lemma gradientMarginalDensity_shift_pointwise
    (G : SimpleGraph V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβnn : ∀ i j, G.Adj i j → 0 ≤ β i j) (x : V) {a : V → ℝ} (hax : a x = 0)
    (τ : {v : V // v ≠ x} → ℝ) :
    let βHat : V → V → ℝ := fun i j ↦ β i j / cosh (a i - a j)
    let a' : {v : V // v ≠ x} → ℝ := fun v ↦ a v.1
    let E : ℝ := (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e)) +
      ∑ e ∈ G.edgeFinsetClassical, SimpleGraph.sym2Weight β e * (1 - (cosh (edgeAbsDiff a e))⁻¹)
    exp (-E) * gradientMarginalDensity G β x τ ≤
      √(gradientMarginalDensity G βHat x (τ - a') *
        gradientMarginalDensity G βHat x (τ + a')) := by
  classical
  intro βHat a' E
  set t₀ : V → ℝ := SimpleGraph.extendZeroAt x τ
  have hβHat_symm : ∀ i j, βHat i j = βHat j i := fun i j ↦ by
    dsimp only [βHat]; rw [hβsymm i j, show a j - a i = -(a i - a j) by ring, cosh_neg]
  have hβHat_nn : ∀ i j, G.Adj i j → 0 ≤ βHat i j := fun i j h ↦
    div_nonneg (hβnn i j h) (cosh_pos _).le
  set K : ℝ := (√(2 * π) ^ Fintype.card {v : V // v ≠ x})⁻¹
  set P0 : ℝ := ∏ v : {v : V // v ≠ x}, exp (-τ v)
  set Pm : ℝ := ∏ v : {v : V // v ≠ x}, exp (-(τ - a') v)
  set Pp : ℝ := ∏ v : {v : V // v ≠ x}, exp (-(τ + a') v)
  set D0 := ((unpinnedHorosphericalMatrix G β t₀).submatrix
    (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det
  set Dm := ((unpinnedHorosphericalMatrix G βHat (t₀ - a)).submatrix
    (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det
  set Dp := ((unpinnedHorosphericalMatrix G βHat (t₀ + a)).submatrix
    (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det
  set B0 : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if G.Adj i j then β i j * (cosh (t₀ i - t₀ j) - 1) else 0
  set Bm : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if G.Adj i j then βHat i j * (cosh ((t₀ - a) i - (t₀ - a) j) - 1) else 0
  set Bp : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if G.Adj i j then βHat i j * (cosh ((t₀ + a) i - (t₀ + a) j) - 1) else 0
  set E1 : ℝ := (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e))
  set E2 : ℝ := ∑ e ∈ G.edgeFinsetClassical,
    SimpleGraph.sym2Weight β e * (1 - (cosh (edgeAbsDiff a e))⁻¹)
  have hP_prod : √(Pm * Pp) = P0 := by
    rw [show Pm * Pp = P0 ^ 2 by
      rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ by
        rw [← exp_add, ← exp_add]; congr 1; simp only [Pi.sub_apply, Pi.add_apply]; ring,
      sqrt_sq (Finset.prod_nonneg fun _ _ ↦ exp_nonneg _)]
  have hB_avg : (Bm + Bp) / 2 = B0 + E2 := by
    have hE2 : E2 = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then β i j * (1 - (cosh (a i - a j))⁻¹) else 0 := by
      rw [half_sum_adj_eq_sum_edgeFinset G _ (fun i j ↦ by
          rw [hβsymm i j, show a j - a i = -(a i - a j) by ring, cosh_neg]),
        ← SimpleGraph.edgeFinsetClassical_eq_edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ i j =>
        rw [Sym2.lift_mk, SimpleGraph.sym2Weight_mk_of_symm hβsymm, edgeAbsDiff_mk, cosh_abs]
    rw [hE2, show (Bm + Bp) / 2 = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        ((if G.Adj i j then βHat i j * (cosh ((t₀ - a) i - (t₀ - a) j) - 1) else 0) +
          (if G.Adj i j then βHat i j * (cosh ((t₀ + a) i - (t₀ + a) j) - 1) else 0)) / 2 by
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib]; dsimp only [Bm, Bp]; ring,
      show B0 + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (if G.Adj i j then β i j * (1 - (cosh (a i - a j))⁻¹) else 0) =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          ((if G.Adj i j then β i j * (cosh (t₀ i - t₀ j) - 1) else 0) +
            (if G.Adj i j then β i j * (1 - (cosh (a i - a j))⁻¹) else 0)) by
        dsimp only [B0]; simp_rw [Finset.sum_add_distrib]; ring]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte, Pi.add_apply, Pi.sub_apply]
      rw [show t₀ i + a i - (t₀ j + a j) = (t₀ i - t₀ j) + (a i - a j) by ring,
        show t₀ i - a i - (t₀ j - a j) = (t₀ i - t₀ j) - (a i - a j) by ring]
      dsimp only [βHat]
      calc (β i j / cosh (a i - a j) * (cosh (t₀ i - t₀ j - (a i - a j)) - 1) +
            β i j / cosh (a i - a j) * (cosh (t₀ i - t₀ j + (a i - a j)) - 1)) / 2
          = β i j * (((cosh (t₀ i - t₀ j + (a i - a j)) - 1) +
              (cosh (t₀ i - t₀ j - (a i - a j)) - 1)) / (2 * cosh (a i - a j))) := by
            field_simp [(cosh_pos (a i - a j)).ne']; ring
        _ = β i j * (cosh (t₀ i - t₀ j) - 1) + β i j * (1 - (cosh (a i - a j))⁻¹) := by
            rw [cosh_sub_cosh_shift_identity]; ring
    · simp only [hij, ↓reduceIte]; ring
  have hB_exp : √(exp (-Bm) * exp (-Bp)) = exp (-E2) * exp (-B0) := by
    rw [← exp_add, sqrt_eq_rpow, ← exp_mul, ← exp_add]; congr 1; linarith [hB_avg]
  have hdet_chain : exp (-E1) * √D0 ≤ √(√Dm * √Dp) := by
    have hlow := det_submatrix_unpinned_cosh_lower G hβsymm hβnn x t₀ a
    rw [show -(1 / 2 : ℝ) * ∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e)) = -E1 by
      dsimp only [E1]; ring] at hlow
    exact hlow.trans (det_submatrix_unpinned_shift_geom_mean G hβHat_symm hβHat_nn x t₀ a)
  rw [gradientMarginalDensity_apply G β x τ, gradientMarginalDensity_apply G βHat x (τ - a'),
    gradientMarginalDensity_apply G βHat x (τ + a'),
    extendZeroAt_sub_restrict hax τ, extendZeroAt_add_restrict hax τ,
    show -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      (if G.Adj i j then β i j * (cosh (t₀ i - t₀ j) - 1) else 0) = -B0 by dsimp only [B0]; ring,
    show -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      (if G.Adj i j then βHat i j * (cosh ((t₀ - a) i - (t₀ - a) j) - 1) else 0) = -Bm by
        dsimp only [Bm]; ring,
    show -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      (if G.Adj i j then βHat i j * (cosh ((t₀ + a) i - (t₀ + a) j) - 1) else 0) = -Bp by
        dsimp only [Bp]; ring]
  have hK : 0 ≤ K := by positivity
  have hP0 : 0 ≤ P0 := Finset.prod_nonneg fun _ _ ↦ exp_nonneg _
  have hrhs : √((K * Pm * √Dm * exp (-Bm)) * (K * Pp * √Dp * exp (-Bp))) =
      K * P0 * √(√Dm * √Dp) * (exp (-E2) * exp (-B0)) := by
    rw [show (K * Pm * √Dm * exp (-Bm)) * (K * Pp * √Dp * exp (-Bp)) =
        (K ^ 2) * (Pm * Pp) * (√Dm * √Dp) * (exp (-Bm) * exp (-Bp)) by ring,
      sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity),
      sqrt_sq hK, hP_prod, hB_exp]
  rw [hrhs, show -E = -E1 + -E2 by dsimp only [E, E1, E2]; ring, exp_add]
  have hmul := mul_le_mul_of_nonneg_left hdet_chain
    (mul_nonneg (mul_nonneg hK hP0) (mul_nonneg (exp_nonneg (-E2)) (exp_nonneg (-B0))))
  linarith

/-- **Exact Mermin–Wagner Hyperbolic-Cosine Shift Inequality**: for any connected finite graph `G`
with positive symmetric weights `β`, single-site pinning `singlePinning x ε₀` (`0 < ε₀`), and any
shift `a : V → ℝ` with `a x = 0`, `E[exp ((t y - t x) / 2)]` is bounded above by
`exp (-a y / 2 + (1 / 2) ∑_e log cosh |Δ_e a| + ∑_e β_e (1 - (cosh |Δ_e a|)⁻¹))`. -/
theorem integral_exp_half_sub_mul_horosphericalMarginalDensity_le_merminWagner
    {G : SimpleGraph V} (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) (x y : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {a : V → ℝ} (hax : a x = 0) :
    ∫ t : V → ℝ, exp ((t y - t x) / 2) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t ≤
      exp (-(1 / 2 : ℝ) * a y +
        (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e)) +
        ∑ e ∈ G.edgeFinsetClassical, SimpleGraph.sym2Weight β e *
          (1 - (cosh (edgeAbsDiff a e))⁻¹)) := by
  let βHat : V → V → ℝ := fun i j ↦ β i j / cosh (a i - a j)
  let a' : {v : V // v ≠ x} → ℝ := fun v ↦ a v.1
  let E : ℝ := (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinsetClassical, log (cosh (edgeAbsDiff a e)) +
    ∑ e ∈ G.edgeFinsetClassical, SimpleGraph.sym2Weight β e * (1 - (cosh (edgeAbsDiff a e))⁻¹)
  have hβHat_symm : ∀ i j, βHat i j = βHat j i := fun i j ↦ by
    dsimp only [βHat]; rw [hβsymm i j, show a j - a i = -(a i - a j) by ring, cosh_neg]
  have hβHat_pos : ∀ i j, G.Adj i j → 0 < βHat i j := fun i j h ↦ div_pos (hβpos i j h) (cosh_pos _)
  rw [show ∫ t : V → ℝ, exp ((t y - t x) / 2) *
        horosphericalMarginalDensity G β (singlePinning x ε₀) t =
      ∫ τ : {v : V // v ≠ x} → ℝ, exp (SimpleGraph.extendZeroAt x τ y / 2) *
        gradientMarginalDensity G β x τ by
    simpa only [SimpleGraph.extendZeroAt_self, sub_zero] using
      integral_horosphericalMarginalDensity_singlePinning_eq_gradient G β x hε₀
        (f := fun t : V → ℝ ↦ exp ((t y - t x) / 2))
        (fun t c ↦ by simp only [add_sub_add_right_eq_sub])]
  have hpt : ∀ τ : {v : V // v ≠ x} → ℝ,
      exp (a y / 2 - E) *
        (exp (SimpleGraph.extendZeroAt x τ y / 2) * gradientMarginalDensity G β x τ) ≤
      (1 / 2 : ℝ) * (gradientMarginalDensity G βHat x (τ - a') +
        exp (SimpleGraph.extendZeroAt x (τ + a') y) *
          gradientMarginalDensity G βHat x (τ + a')) := fun τ ↦ by
    have hsh := gradientMarginalDensity_shift_pointwise G hβsymm
      (fun i j h ↦ (hβpos i j h).le) x hax τ
    set A := gradientMarginalDensity G βHat x (τ - a')
    set B := exp (SimpleGraph.extendZeroAt x (τ + a') y) * gradientMarginalDensity G βHat x (τ + a')
    have hA : 0 ≤ A := gradientMarginalDensity_nonneg G βHat x (τ - a')
    have hB : 0 ≤ B := mul_nonneg (exp_nonneg _) (gradientMarginalDensity_nonneg G βHat x (τ + a'))
    have hsqrt_exp : √(exp (SimpleGraph.extendZeroAt x (τ + a') y)) =
        exp (a y / 2) * exp (SimpleGraph.extendZeroAt x τ y / 2) := by
      rw [congrFun (extendZeroAt_add_restrict hax τ) y, sqrt_eq_rpow, ← exp_mul, ← exp_add]
      congr 1; simp only [Pi.add_apply]; ring
    calc exp (a y / 2 - E) *
          (exp (SimpleGraph.extendZeroAt x τ y / 2) * gradientMarginalDensity G β x τ)
        = (exp (a y / 2) * exp (SimpleGraph.extendZeroAt x τ y / 2)) *
            (exp (-E) * gradientMarginalDensity G β x τ) := by rw [sub_eq_add_neg, exp_add]; ring
      _ ≤ (exp (a y / 2) * exp (SimpleGraph.extendZeroAt x τ y / 2)) *
            √(A * gradientMarginalDensity G βHat x (τ + a')) :=
          mul_le_mul_of_nonneg_left hsh
            (mul_nonneg (exp_nonneg (a y / 2)) (exp_nonneg (SimpleGraph.extendZeroAt x τ y / 2)))
      _ = √A * √B := by
          rw [sqrt_mul hA, show √B = √(exp (SimpleGraph.extendZeroAt x (τ + a') y)) *
            √(gradientMarginalDensity G βHat x (τ + a')) from sqrt_mul (exp_nonneg _) _, hsqrt_exp]
          ring
      _ ≤ (1 / 2 : ℝ) * (A + B) := by nlinarith [sq_nonneg (√A - √B), sq_sqrt hA, sq_sqrt hB]
  have hint_m := (integrable_gradientMarginalDensity hG hβHat_symm hβHat_pos x).comp_sub_right a'
  have hint_p :=
    (integrable_exp_mul_gradientMarginalDensity hG hβHat_symm hβHat_pos x y).comp_add_right a'
  have hint_rhs := (hint_m.add hint_p).const_mul (1 / 2 : ℝ)
  have hint_lhs : Integrable (fun τ : {v : V // v ≠ x} → ℝ ↦ exp (a y / 2 - E) *
      (exp (SimpleGraph.extendZeroAt x τ y / 2) * gradientMarginalDensity G β x τ)) volume := by
    refine hint_rhs.mono' ?_ (Filter.Eventually.of_forall fun τ ↦ ?_)
    · have hcont_ext : Continuous (fun τ : {v : V // v ≠ x} → ℝ ↦
          SimpleGraph.extendZeroAt x τ y) := by
        rcases eq_or_ne y x with rfl | hy
        · simp_rw [SimpleGraph.extendZeroAt_self]; exact continuous_const
        · simp_rw [SimpleGraph.extendZeroAt_of_ne x _ hy]
          exact continuous_apply (⟨y, hy⟩ : {v : V // v ≠ x})
      exact (continuous_const.mul ((continuous_exp.comp (hcont_ext.div_const 2)).mul
        (continuous_gradientMarginalDensity G β x))).aestronglyMeasurable
    · rw [norm_of_nonneg (mul_nonneg (exp_nonneg _)
        (mul_nonneg (exp_nonneg _) (gradientMarginalDensity_nonneg G β x τ)))]
      exact hpt τ
  have hbound : exp (a y / 2 - E) * ∫ τ : {v : V // v ≠ x} → ℝ,
      exp (SimpleGraph.extendZeroAt x τ y / 2) * gradientMarginalDensity G β x τ ≤ 1 := by
    rw [← integral_const_mul]
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hint_m hint_p,
      integral_sub_right_eq_self (gradientMarginalDensity G βHat x) a',
      integral_gradientMarginalDensity hG hβHat_symm hβHat_pos x,
      integral_add_right_eq_self (fun τ ↦ exp (SimpleGraph.extendZeroAt x τ y) *
        gradientMarginalDensity G βHat x τ) a',
      integral_exp_mul_gradientMarginalDensity hG hβHat_symm hβHat_pos x y]; ring
  have hmul := mul_le_mul_of_nonneg_left hbound (exp_nonneg (-(1 / 2 : ℝ) * a y + E))
  rw [← mul_assoc, ← exp_add, show -(1 / 2 : ℝ) * a y + E + (a y / 2 - E) = 0 by ring,
    exp_zero, one_mul, mul_one] at hmul
  exact hmul.trans_eq (by congr 1; dsimp only [E]; ring)

end MerminWagnerShift

/-! ### 3. Sharp Exponential Decay on Bounded-Width Layered Graphs -/

section StripDecay

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sharp Exponential Decay on Bounded-Width Layered Graphs**: on any connected bounded-width
layered graph `(G, ℓ, W)` (`0 < W`) with symmetric edge weights `0 < β i j ≤ βMax` (`0 ≤ βMax`),
single-site pinning `singlePinning x ε₀` (`0 < ε₀`) yields prefactor-1 exponential decay
`E[exp ((t y - t x) / 2)] ≤ exp (-stripDecayRate W βMax * |ℓ y - ℓ x|)`. -/
theorem integral_exp_half_sub_mul_horosphericalMarginalDensity_le_stripDecay
    {G : SimpleGraph V} (hG : G.Connected) {ℓ : V → ℤ} {W : ℕ}
    (hL : IsBoundedWidthLayered G ℓ W) (hW : 0 < W)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {βMax : ℝ} (hβMax : 0 ≤ βMax) (hβle : ∀ i j, G.Adj i j → β i j ≤ βMax)
    (x y : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫ t : V → ℝ, exp ((t y - t x) / 2) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t ≤
      exp (-stripDecayRate W βMax * |(ℓ y : ℝ) - (ℓ x : ℝ)|) := by
  classical
  let δ : ℝ := 1 / ((W : ℝ) ^ 2 * (1 + 2 * βMax))
  have hmw := integral_exp_half_sub_mul_horosphericalMarginalDensity_le_merminWagner
    hG hβsymm hβpos x y hε₀ (a := stripShift ℓ x y δ) (stripShift_self ℓ x y δ)
  rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset G] at hmw
  exact hmw.trans (exp_le_exp.mpr (stripShift_exponent_bound hL hW hβMax hβle x y))

end StripDecay

/-! ### 4. General Fractional Moments `s ∈ (0, 1)` -/

section FractionalMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma integral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hIf : ∫ t, f t ∂μ ≤ A) (hIg : ∫ t, g t ∂μ ≤ B)
    (hfg_int : Integrable (fun t ↦ (f t) ^ θ * (g t) ^ (1 - θ)) μ) :
    ∫ t, (f t) ^ θ * (g t) ^ (1 - θ) ∂μ ≤ A ^ θ * B ^ (1 - θ) := by
  have hθ0 : 0 ≤ θ := hθ.1.le
  have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  have hAB_pos : 0 < A ^ θ * B ^ (1 - θ) := mul_pos (rpow_pos_of_pos hA θ)
    (rpow_pos_of_pos hB (1 - θ))
  have hpt : ∀ t : α, (f t) ^ θ * (g t) ^ (1 - θ) ≤
      (A ^ θ * B ^ (1 - θ)) * (θ * (f t / A) + (1 - θ) * (g t / B)) := fun t ↦ by
    have hmul := mul_le_mul_of_nonneg_left (geom_mean_le_arith_mean2_weighted hθ0 hθ1
      (div_nonneg (hf_nn t) hA.le) (div_nonneg (hg_nn t) hB.le) (by ring)) hAB_pos.le
    have hL : (A ^ θ * B ^ (1 - θ)) * ((f t / A) ^ θ * (g t / B) ^ (1 - θ)) =
        (f t) ^ θ * (g t) ^ (1 - θ) := by
      rw [div_rpow (hf_nn t) hA.le, div_rpow (hg_nn t) hB.le]
      field_simp [(rpow_pos_of_pos hA θ).ne', (rpow_pos_of_pos hB (1 - θ)).ne']
    linarith
  have hrhs_int := (((hf_int.div_const A).const_mul θ).add
    ((hg_int.div_const B).const_mul (1 - θ))).const_mul (A ^ θ * B ^ (1 - θ))
  calc ∫ t, (f t) ^ θ * (g t) ^ (1 - θ) ∂μ
      ≤ ∫ t, (A ^ θ * B ^ (1 - θ)) * (θ * (f t / A) + (1 - θ) * (g t / B)) ∂μ :=
        integral_mono hfg_int hrhs_int hpt
    _ = (A ^ θ * B ^ (1 - θ)) * (θ * ((∫ t, f t ∂μ) / A) + (1 - θ) * ((∫ t, g t ∂μ) / B)) := by
        rw [integral_const_mul, integral_add ((hf_int.div_const A).const_mul θ)
          ((hg_int.div_const B).const_mul (1 - θ)),
          integral_const_mul, integral_const_mul, integral_div, integral_div]
    _ ≤ (A ^ θ * B ^ (1 - θ)) * (θ * (A / A) + (1 - θ) * (B / B)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hIf hA.le) hθ0)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hIg hB.le) hθ1)) hAB_pos.le
    _ = A ^ θ * B ^ (1 - θ) := by rw [div_self hA.ne', div_self hB.ne']; ring

/-- **Exponential Decay for General Fractional Moments `s ∈ (0, 1)`**: on any connected
bounded-width layered graph `(G, ℓ, W)` (`0 < W`) with symmetric edge weights `0 < β i j ≤ βMax`
(`0 ≤ βMax`), single-site pinning `singlePinning x ε₀` (`0 < ε₀`) yields
`E[exp (s * (t y - t x))] ≤ exp (-2 * min s (1 - s) * stripDecayRate W βMax * |ℓ y - ℓ x|)`. -/
theorem integral_exp_mul_sub_mul_horosphericalMarginalDensity_le_stripDecay
    {G : SimpleGraph V} (hG : G.Connected) {ℓ : V → ℤ} {W : ℕ}
    (hL : IsBoundedWidthLayered G ℓ W) (hW : 0 < W)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {βMax : ℝ} (hβMax : 0 ≤ βMax) (hβle : ∀ i j, G.Adj i j → β i j ≤ βMax)
    (x y : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t : V → ℝ, exp (s * (t y - t x)) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t ≤
      exp (-2 * min s (1 - s) * stripDecayRate W βMax * |(ℓ y : ℝ) - (ℓ x : ℝ)|) := by
  set ρ := horosphericalMarginalDensity G β (singlePinning x ε₀)
  have hhalf := integral_exp_half_sub_mul_horosphericalMarginalDensity_le_stripDecay
    hG hL hW hβsymm hβpos hβMax hβle x y hε₀
  have hint_half := integrable_exp_half_sub_mul_horosphericalMarginalDensity_singlePinning
    hG hβsymm hβpos x y hε₀
  have hint_s := integrable_exp_mul_sub_mul_horosphericalMarginalDensity_singlePinning_of_mem_Icc
    hG hβsymm hβpos x y hε₀ ⟨hs.1.le, hs.2.le⟩
  have hρ_nn := horosphericalMarginalDensity_nonneg G β (singlePinning x ε₀)
  rcases lt_trichotomy s (1 / 2 : ℝ) with hlt | heq | hgt
  · have hfun : (fun t : V → ℝ ↦ (exp ((t y - t x) / 2) * ρ t) ^ (2 * s) *
        (ρ t) ^ (1 - 2 * s)) = fun t ↦ exp (s * (t y - t x)) * ρ t := funext fun t ↦ by
      rw [mul_rpow (exp_nonneg _) (hρ_nn t), ← exp_mul, mul_assoc,
        ← rpow_add' (hρ_nn t) (by norm_num : (2 * s) + (1 - 2 * s) ≠ 0),
        show 2 * s + (1 - 2 * s) = 1 by ring, rpow_one]; congr 2; ring
    have hbound := integral_rpow_mul_rpow_le hint_half
      (integrable_horosphericalMarginalDensity G hβsymm hβpos
        (isComponentPinned_singlePinning hG x hε₀))
      (fun t ↦ mul_nonneg (exp_nonneg _) (hρ_nn t)) hρ_nn (exp_pos _) one_pos
      ⟨by linarith [hs.1], by linarith⟩ hhalf
      (integral_horosphericalMarginalDensity G hβsymm hβpos
        (isComponentPinned_singlePinning hG x hε₀)).le (hfun.symm ▸ hint_s)
    rw [hfun, one_rpow, mul_one] at hbound
    exact hbound.trans_eq <| by
      rw [show min s (1 - s) = s from min_eq_left (by linarith), ← exp_mul]; congr 1; ring
  · subst heq
    rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num]
    convert hhalf using 2
    · ext t; rw [show (1 / 2 : ℝ) * (t y - t x) = (t y - t x) / 2 by ring]
    · ring
  · have hfun : (fun t : V → ℝ ↦ (exp ((t y - t x) / 2) * ρ t) ^ (2 * (1 - s)) *
        (exp (t y - t x) * ρ t) ^ (1 - 2 * (1 - s))) =
        fun t ↦ exp (s * (t y - t x)) * ρ t := funext fun t ↦ by
      rw [mul_rpow (exp_nonneg _) (hρ_nn t), mul_rpow (exp_nonneg _) (hρ_nn t),
        ← exp_mul, ← exp_mul, show exp ((t y - t x) / 2 * (2 * (1 - s))) * ρ t ^ (2 * (1 - s)) *
          (exp ((t y - t x) * (1 - 2 * (1 - s))) * ρ t ^ (1 - 2 * (1 - s))) =
          (exp ((t y - t x) / 2 * (2 * (1 - s))) * exp ((t y - t x) * (1 - 2 * (1 - s)))) *
          (ρ t ^ (2 * (1 - s)) * ρ t ^ (1 - 2 * (1 - s))) by ring,
        ← exp_add, ← rpow_add' (hρ_nn t) (by norm_num : 2 * (1 - s) + (1 - 2 * (1 - s)) ≠ 0),
        show 2 * (1 - s) + (1 - 2 * (1 - s)) = 1 by ring, rpow_one]; congr 2; ring
    have hbound := integral_rpow_mul_rpow_le hint_half
      (integrable_exp_sub_mul_horosphericalMarginalDensity_singlePinning hG hβsymm hβpos x y hε₀)
      (fun t ↦ mul_nonneg (exp_nonneg _) (hρ_nn t)) (fun t ↦ mul_nonneg (exp_nonneg _) (hρ_nn t))
      (exp_pos _) one_pos ⟨by linarith [hs.2], by linarith⟩ hhalf
      (integral_exp_sub_mul_horosphericalMarginalDensity_singlePinning hG hβsymm hβpos x y hε₀).le
      (hfun.symm ▸ hint_s)
    rw [hfun, one_rpow, mul_one] at hbound
    exact hbound.trans_eq <| by
      rw [show min s (1 - s) = 1 - s from min_eq_right (by linarith), ← exp_mul]; congr 1; ring

end FractionalMoments

end PaperLib.ProbabilityTheory
