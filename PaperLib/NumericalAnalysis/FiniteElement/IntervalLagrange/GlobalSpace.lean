/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.Shape

/-!
# Global One-Dimensional `P¹` and `P²` / `P²₀` Conforming Finite Element Spaces

Global conforming finite element bases, polynomial submodules, Sobolev `H¹` / `H₀¹` conformity,
and element-assembled real mass and stiffness matrices on an arbitrary strict interval subdivision
`y : Fin (N + 2) → ℝ` of `[a, b]` (`Order.IsStrictIntervalSubdivision y a b`) and arbitrary
interior node family `c : Fin (N + 1) → ℝ` (`IsInteriorNodeFamily y c`). All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (`namespace PaperLib.FiniteElement`)

* Nodes & cells: `IsInteriorNodeFamily`, `midpointNodes`, `elemCell`, `iUnion_elemCell`,
  `p1LocalToGlobal`, `quadLocalToGlobal`, `quadGlobalNode`, `quadInteriorNode`,
  `strictMono_quadGlobalNode`, `strictMono_quadInteriorNode`.
* Global `P¹` (using `FreeKnotSpline.hatBasis` directly): `hatBasis_eq_linearLagrangeShape`,
  `hasDerivAt_hatBasis_of_mem_Ioo`, `globalHatExpansion`, `p1Submodule`,
  `linearIndependent_hatBasis_complex`, `p1Basis`, `finrank_p1Submodule`,
  `mem_p1Submodule_iff_exists_expansion`, `mem_p1Submodule_iff_piecewise_poly`,
  `isInH1Interval_hatBasis`, `isInH1Interval_globalHatExpansion`,
  `p1Submodule_le_h1IntervalSubmodule`.
* Global `P²` / `P²₀`: `globalQuadBasis`, `globalQuadBasis_eq_quadLagrangeShape`,
  `globalQuadInteriorBasis`, `globalQuadInteriorExpansion`, `quadZeroPad`, `p2ZeroSubmodule`,
  `mem_p2ZeroSubmodule_iff_exists_expansion`, `mem_p2ZeroSubmodule_iff_piecewise_poly`,
  `p2ZeroSubmodule_eq_of_isInteriorNodeFamily`, `p2ZeroBasis`, `finrank_p2ZeroSubmodule`,
  `derivWithin_globalQuadBasis_left`, `derivWithin_derivWithin_globalQuadBasis_left`,
  `derivWithin_globalQuadBasis_right`, `derivWithin_derivWithin_globalQuadBasis_right`,
  `isInH1ZeroInterval_globalQuadInteriorBasis`, `isInH1ZeroInterval_globalQuadInteriorExpansion`,
  `p2ZeroSubmodule_le_h1ZeroIntervalSubmodule`.
* Matrices: `p1MassMatrix`, `posDef_p1MassMatrix`, `p1StiffnessMatrix`,
  `posSemidef_p1StiffnessMatrix`, `p1StiffnessMatrix_mulVec_one`, `p2ZeroMassMatrix`,
  `posDef_p2ZeroMassMatrix`, `p2ZeroStiffnessMatrix`, `posDef_p2ZeroStiffnessMatrix`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 2nd ed.,
  Texts in Applied Mathematics 15, Springer, 2002.
* P. G. Ciarlet, "Basic error estimates for elliptic problems", *Handbook of Numerical Analysis*,
  Vol. 2, North-Holland, 1991, pp. 17–351.
* P. G. Ciarlet and P.-A. Raviart, "General Lagrange and Hermite interpolation in ℝⁿ with
  applications to finite element methods", *Arch. Ration. Mech. Anal.* **46** (1972), 177–199.
* R. Courant, "Variational methods for the solution of problems of equilibrium and vibrations",
  *Bull. Amer. Math. Soc.* **49** (1943), 1–23.
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Texts in Applied Mathematics 72, Springer, 2021.
* A. Quarteroni and A. Valli, *Numerical Approximation of Partial Differential Equations*,
  Springer Series in Computational Mathematics 23, Springer, 1994.
* A. J. Wathen, "Realistic Eigenvalue Bounds for the Galerkin Mass Matrix",
  *IMA J. Numer. Anal.* **7** (1987), 449–457.
-/

public section

noncomputable section

open Matrix Polynomial Set MeasureTheory FiniteElement
open scoped BigOperators Topology

namespace PaperLib.FiniteElement

/-! ### Private Helpers -/

private lemma continuousOn_iUnion_fin_of_isClosed {n : ℕ} {S : Fin n → Set ℝ} {f : ℝ → ℝ}
    (hS : ∀ j, IsClosed (S j)) (hf : ∀ j, ContinuousOn f (S j)) :
    ContinuousOn f (⋃ j : Fin n, S j) := by
  classical
  have aux : ∀ s : Finset (Fin n), ContinuousOn f (⋃ j ∈ s, S j) ∧ IsClosed (⋃ j ∈ s, S j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hf j).union_of_isClosed ih.1 (hS j) ih.2, (hS j).union ih.2⟩
  simpa only [Finset.mem_univ, iUnion_true] using (aux Finset.univ).1

private lemma continuous_of_continuousOn_Icc_zero_outside {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (h0 : ∀ t ∉ Icc a b, f t = 0)
    (ha : f a = 0) (hb : f b = 0) : Continuous f := by
  rw [← continuousOn_univ]
  have hcov : (Iic a ∪ Icc a b) ∪ Ici b = (univ : Set ℝ) := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total t a with h | h; · exact Or.inl (Or.inl h)
    · rcases le_total t b with h' | h'; exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']
  have hL : ContinuousOn f (Iic a) := continuousOn_const.congr fun t ht ↦
    (lt_or_eq_of_le ht).elim (fun h ↦ h0 t fun hm ↦ not_le_of_gt h hm.1) (fun h ↦ h ▸ ha)
  have hR : ContinuousOn f (Ici b) := continuousOn_const.congr fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ hb) (fun h ↦ h0 t fun hm ↦ not_le_of_gt h hm.2)
  rw [← hcov]; exact (hL.union_of_isClosed hc isClosed_Iic isClosed_Icc).union_of_isClosed
    hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma isInH1Interval_of_piecewise_deriv {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ j : Fin (N + 1), ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ t ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt f (g t) t) :
    TauCeti.IsInH1Interval a b (fun t ↦ (f t : ℂ)) := by
  let g0 : ℝ → ℂ := fun t ↦ Complex.ofReal (deriv f t)
  refine TauCeti.isInH1Interval_of_subdivision (g := g0) hy
    (Complex.continuous_ofReal.comp_continuousOn hf) (fun j t ht ↦ ?_) (fun j ↦ ?_)
  · obtain ⟨_, _, hdg⟩ := hd j; have hdt := hdg t ht
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, g0, hdt.deriv] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdt
  · obtain ⟨g, hgc, hdg⟩ := hd j
    refine (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn
      (Complex.continuous_ofReal.comp hgc).continuousOn)).ae_eq (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun t ht ↦ by simp [g0, (hdg t ht).deriv])

private lemma integral_subdivision_eq_sum {N : ℕ} {y : Fin (N + 2) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ e : Fin (N + 1), IntervalIntegrable f volume (y e.castSucc) (y e.succ)) :
    (∫ t in y 0..y (Fin.last (N + 1)), f t) =
      ∑ e : Fin (N + 1), ∫ t in y e.castSucc..y e.succ, f t := by
  let a : ℕ → ℝ := fun k ↦ if h : k < N + 2 then y ⟨k, h⟩ else y (Fin.last (N + 1))
  have ha : ∀ k (hk : k < N + 2), a k = y ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := f) (n := N + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact hf ⟨k, hk⟩
  rw [ha 0 (by omega), ha (N + 1) (by omega)] at hsum
  change (∫ t in y ⟨0, by omega⟩..y ⟨N + 1, by omega⟩, f t) = _
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [ha e.val (by omega), ha (e.val + 1) (by omega)]; rfl

private lemma intervalIntegrable_and_integral_eq_of_eqOn_Ioo {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (hg : Continuous g) (heq : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  have hnull : ∀ᵐ t ∂volume, t ∈ uIoc a b → t ∈ Ioo a b := by
    rw [uIoc_of_le hab.le, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton b)
    simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at ht
    exact le_antisymm ht.1.2 (ht.2.resolve_left (not_le_of_gt ht.1.1))
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → f t = g t := by
    filter_upwards [hnull] with t ht hmem using heq t (ht hmem)
  exact ⟨(hg.intervalIntegrable a b).congr_ae (by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with t ht hmem using (ht hmem).symm),
    intervalIntegral.integral_congr_ae hae⟩

private lemma global_gram_assembly {N M G d : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (φ : Fin M → ℝ → ℝ) (embed : Fin M → Fin G) (loc : Fin (N + 1) → Fin d → Fin G)
    (hloc : ∀ e, Function.Injective (loc e)) (ψ : Fin (N + 1) → Fin d → ℝ → ℝ)
    (hcont : ∀ e r, Continuous (ψ e r)) (A : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ e r s, A e r s = ∫ t in y e.castSucc..y e.succ, ψ e r t * ψ e s t)
    (hmatch : ∀ (e : Fin (N + 1)) (i : Fin M) (r : Fin d), loc e r = embed i →
      ∀ t ∈ Ioo (y e.castSucc) (y e.succ), φ i t = ψ e r t)
    (hzero : ∀ (e : Fin (N + 1)) (i : Fin M), (∀ r : Fin d, loc e r ≠ embed i) →
      ∀ t ∈ Ioo (y e.castSucc) (y e.succ), φ i t = 0) (i j : Fin M) :
    (∫ t in y 0..y (Fin.last (N + 1)), φ i t * φ j t) =
      ∑ e : Fin (N + 1), ∑ r : Fin d, ∑ s : Fin d,
        if loc e r = embed i ∧ loc e s = embed j then A e r s else 0 := by
  classical
  have hcell (e : Fin (N + 1)) :
      IntervalIntegrable (fun t ↦ φ i t * φ j t) volume (y e.castSucc) (y e.succ) ∧
      (∫ t in y e.castSucc..y e.succ, φ i t * φ j t) = ∑ r, ∑ s,
        if loc e r = embed i ∧ loc e s = embed j then A e r s else 0 := by
    have hlt := hy e.castSucc_lt_succ
    have mkZ (hz : ∀ t ∈ Ioo (y e.castSucc) (y e.succ), φ i t * φ j t = 0)
        (hno : ∀ r s : Fin d, ¬ (loc e r = embed i ∧ loc e s = embed j)) :
        IntervalIntegrable (fun t ↦ φ i t * φ j t) volume (y e.castSucc) (y e.succ) ∧
        (∫ t in y e.castSucc..y e.succ, φ i t * φ j t) = ∑ r, ∑ s,
          if loc e r = embed i ∧ loc e s = embed j then A e r s else 0 := by
      obtain ⟨hI, hE⟩ := intervalIntegrable_and_integral_eq_of_eqOn_Ioo hlt
        (fun t ↦ φ i t * φ j t) (fun _ ↦ 0) continuous_const hz
      exact ⟨hI, by rw [hE, intervalIntegral.integral_zero]
                    exact (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
                      ite_eq_right (hno r s)).symm⟩
    by_cases hi : ∃ r : Fin d, loc e r = embed i
    · obtain ⟨r₀, hr₀⟩ := hi
      by_cases hj : ∃ s : Fin d, loc e s = embed j
      · obtain ⟨s₀, hs₀⟩ := hj
        obtain ⟨hI, hE⟩ := intervalIntegrable_and_integral_eq_of_eqOn_Ioo hlt
          (fun t ↦ φ i t * φ j t) (fun t ↦ ψ e r₀ t * ψ e s₀ t)
          ((hcont e r₀).mul (hcont e s₀)) fun t ht ↦ by
            rw [hmatch e i r₀ hr₀ t ht, hmatch e j s₀ hs₀ t ht]
        refine ⟨hI, hE.trans ?_⟩; rw [← hA e r₀ s₀]; symm
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single s₀]
          · simp [hr₀, hs₀]
          · exact fun s _ hne ↦ ite_eq_right fun h ↦ hne (hloc e (h.2.trans hs₀.symm))
          · exact fun h ↦ absurd (Finset.mem_univ s₀) h
        · exact fun r _ hne ↦ Finset.sum_eq_zero fun s _ ↦
            ite_eq_right fun h ↦ hne (hloc e (h.1.trans hr₀.symm))
        · exact fun h ↦ absurd (Finset.mem_univ r₀) h
      · push Not at hj
        exact mkZ (fun t ht ↦ by rw [hzero e j hj t ht, mul_zero]) fun _ s h ↦ hj s h.2
    · push Not at hi
      exact mkZ (fun t ht ↦ by rw [hzero e i hi t ht, zero_mul]) fun r _ h ↦ hi r h.1
  rw [integral_subdivision_eq_sum fun e ↦ (hcell e).1]
  exact Finset.sum_congr rfl fun e _ ↦ (hcell e).2

private lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma dotProduct_assembled_mulVec {N M G d : ℕ}
    {embed : Fin M → Fin G} (hembed : Function.Injective embed)
    {loc : Fin (N + 1) → Fin d → Fin G} {A : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ}
    {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : ∀ i j, K i j = ∑ e : Fin (N + 1), ∑ r : Fin d, ∑ s : Fin d,
      if loc e r = embed i ∧ loc e s = embed j then A e r s else 0)
    (pad : (Fin M → ℝ) → Fin G → ℝ) (hpad_in : ∀ v i, pad v (embed i) = v i)
    (hpad_out : ∀ v g, (∀ i, embed i ≠ g) → pad v g = 0) (v : Fin M → ℝ) :
    v ⬝ᵥ (K *ᵥ v) =
      ∑ e : Fin (N + 1), (fun r ↦ pad v (loc e r)) ⬝ᵥ (A e *ᵥ fun r ↦ pad v (loc e r)) := by
  classical
  have hpad (e : Fin (N + 1)) (r : Fin d) :
      (∑ i : Fin M, if loc e r = embed i then v i else 0) = pad v (loc e r) := by
    by_cases h : ∃ i : Fin M, loc e r = embed i
    · obtain ⟨i₀, hi₀⟩ := h; rw [Finset.sum_eq_single i₀]
      · simp [hi₀, hpad_in]
      · exact fun i _ hne ↦ ite_eq_right fun he ↦ hne (hembed (hi₀.symm.trans he)).symm
      · exact fun hm ↦ absurd (Finset.mem_univ i₀) hm
    · push Not at h
      rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (h i), hpad_out v _ fun i he ↦ h i he.symm]
  have hswap (f : Fin M → Fin M → Fin (N + 1) → Fin d → Fin d → ℝ) :
      (∑ i, ∑ j, ∑ e, ∑ r, ∑ s, f i j e r s) = ∑ e, ∑ r, ∑ s, ∑ i, ∑ j, f i j e r s := by
    rw [sum_swap3 (fun i j e ↦ ∑ r, ∑ s, f i j e r s)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sum_swap3 (fun i j r ↦ ∑ s, f i j e r s)]
    exact Finset.sum_congr rfl fun r _ ↦ sum_swap3 (fun i j s ↦ f i j e r s)
  calc v ⬝ᵥ (K *ᵥ v)
      = ∑ i, ∑ j, ∑ e, ∑ r, ∑ s, (if loc e r = embed i then v i else 0) * A e r s *
          (if loc e s = embed j then v j else 0) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, hK]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hr : loc e r = embed i <;> by_cases hs : loc e s = embed j <;> simp [hr, hs]; ring
    _ = ∑ e, ∑ r, ∑ s, (∑ i, if loc e r = embed i then v i else 0) * A e r s *
          (∑ j, if loc e s = embed j then v j else 0) := by
        rw [hswap]; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ e, (fun r ↦ pad v (loc e r)) ⬝ᵥ (A e *ᵥ fun r ↦ pad v (loc e r)) :=
        Finset.sum_congr rfl fun e _ ↦ by
          simp_rw [hpad, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma linearIndependent_of_kronecker_complex {n : ℕ} {nodes : Fin n → ℝ}
    {φ : Fin n → ℝ → ℝ} (hδ : ∀ i j, φ i (nodes j) = if i = j then 1 else 0) :
    LinearIndependent ℂ (fun i t ↦ (φ i t : ℂ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have he := congr_fun hc (nodes j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single j] at he
  · simpa [hδ j j] using he
  · exact fun i _ hij ↦ by simp [hδ i j, hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private def spanBasisOfKronecker {n : ℕ} {φ : Fin n → ℝ → ℝ} {nodes : Fin n → ℝ}
    (hδ : ∀ i j, φ i (nodes j) = if i = j then 1 else 0) :
    Module.Basis (Fin n) ℂ
      (Submodule.span ℂ (range fun i : Fin n ↦ fun t : ℝ ↦ (φ i t : ℂ))) :=
  Module.Basis.mk (v := fun i ↦ ⟨fun t ↦ (φ i t : ℂ), Submodule.subset_span ⟨i, rfl⟩⟩)
    (LinearIndependent.of_comp (Submodule.subtype _) (linearIndependent_of_kronecker_complex hδ))
    (by rintro ⟨v, hv⟩ _; have hv' := hv; rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨c, rfl⟩ := hv'
        rw [show (⟨∑ i : Fin n, c i • fun t : ℝ ↦ (φ i t : ℂ), hv⟩ :
            Submodule.span ℂ (range fun i : Fin n ↦ fun t : ℝ ↦ (φ i t : ℂ))) =
            ∑ i : Fin n, c i • ⟨fun t ↦ (φ i t : ℂ), Submodule.subset_span ⟨i, rfl⟩⟩ from
          Subtype.ext (by simp)]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private lemma spanBasisOfKronecker_apply {n : ℕ} {φ : Fin n → ℝ → ℝ} {nodes : Fin n → ℝ}
    (hδ : ∀ i j, φ i (nodes j) = if i = j then 1 else 0) (i : Fin n) (t : ℝ) :
    (spanBasisOfKronecker hδ i : ℝ → ℂ) t = (φ i t : ℂ) := by
  rw [spanBasisOfKronecker, Module.Basis.mk_apply]

private lemma fin_chain_const {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hstep : ∀ k : Fin n, f k.castSucc = f k.succ) (i : Fin (n + 1)) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => exact (hstep k).symm.trans ih

private lemma posDef_of_elem_posDef {N M G d : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    {A : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ} {loc : Fin (N + 1) → Fin d → Fin G}
    {pad : (Fin M → ℝ) → Fin G → ℝ} (hsym : K.IsSymm)
    (hquad : ∀ v, v ⬝ᵥ (K *ᵥ v) =
      ∑ e : Fin (N + 1), (fun r ↦ pad v (loc e r)) ⬝ᵥ (A e *ᵥ fun r ↦ pad v (loc e r)))
    (hpd : ∀ e, (A e).PosDef)
    (hcov : ∀ v : Fin M → ℝ, v ≠ 0 → ∃ e r, pad v (loc e r) ≠ 0) : K.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hsym, fun v hv ↦ ?_⟩
  rw [star_trivial, hquad v]; obtain ⟨e, r, her⟩ := hcov v hv
  refine Finset.sum_pos' (fun e _ ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpd e).posSemidef).2
      (fun r ↦ pad v (loc e r))) ⟨e, Finset.mem_univ e, ?_⟩
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (hpd e)).2
    (show (fun s ↦ pad v (loc e s)) ≠ 0 from fun h0 ↦ her (by simpa using congr_fun h0 r))

/-! ### 1. Interior Node Family, Element Cells, and Global Quadratic Nodes -/

section NodesAndCells

variable {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ} {c : Fin (N + 1) → ℝ}

/-- `c` is an interior node family for `y` if each `c j` lies in `(y j.castSucc, y j.succ)`. -/
def IsInteriorNodeFamily (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) : Prop :=
  ∀ j : Fin (N + 1), y j.castSucc < c j ∧ c j < y j.succ
@[grind =] theorem isInteriorNodeFamily_iff :
    IsInteriorNodeFamily y c ↔ ∀ j : Fin (N + 1), y j.castSucc < c j ∧ c j < y j.succ := by rfl

/-- Canonical midpoint interior node family `c j = (y j.castSucc + y j.succ) / 2`. -/
def midpointNodes (y : Fin (N + 2) → ℝ) (j : Fin (N + 1)) : ℝ := (y j.castSucc + y j.succ) / 2
@[simp, grind =] theorem midpointNodes_apply (y) (j : Fin (N + 1)) :
    midpointNodes y j = (y j.castSucc + y j.succ) / 2 := by rfl
theorem isInteriorNodeFamily_midpointNodes (hy : StrictMono y) :
    IsInteriorNodeFamily y (midpointNodes y) := fun j ↦ by
  have h := hy j.castSucc_lt_succ; simp only [midpointNodes_apply]; exact ⟨by linarith, by linarith⟩

/-- Closed `j`-th mesh element `K_j = [y j.castSucc, y j.succ]`. -/
def elemCell (y : Fin (N + 2) → ℝ) (j : Fin (N + 1)) : Set ℝ := Icc (y j.castSucc) (y j.succ)
theorem elemCell_def (y) (j : Fin (N + 1)) : elemCell y j = Icc (y j.castSucc) (y j.succ) := by rfl
@[simp, grind =] theorem mem_elemCell_iff {j : Fin (N + 1)} {t : ℝ} :
    t ∈ elemCell y j ↔ y j.castSucc ≤ t ∧ t ≤ y j.succ := by rfl
theorem elemCell_subset_Icc (hy : Monotone y) (j : Fin (N + 1)) :
    elemCell y j ⊆ Icc (y 0) (y (Fin.last (N + 1))) :=
  Icc_subset_Icc (hy (Fin.zero_le _)) (hy (Fin.le_last _))
theorem iUnion_elemCell (hy : Order.IsIntervalSubdivision y a b) :
    (⋃ j : Fin (N + 1), elemCell y j) = Icc a b := hy.iUnion_Icc_castSucc_succ (Nat.succ_pos N)

/-- Local-to-global vertex map for `P¹` elements: `0 ↦ e.castSucc`, `1 ↦ e.succ`. -/
def p1LocalToGlobal (e : Fin (N + 1)) (m : Fin 2) : Fin (N + 2) :=
  match m with | ⟨0, _⟩ => e.castSucc | ⟨1, _⟩ => e.succ
theorem p1LocalToGlobal_def (e : Fin (N + 1)) (m : Fin 2) :
    p1LocalToGlobal e m = match m with | ⟨0, _⟩ => e.castSucc | ⟨1, _⟩ => e.succ := by rfl
@[simp, grind =] theorem p1LocalToGlobal_zero (e : Fin (N + 1)) :
    p1LocalToGlobal e 0 = e.castSucc := by rfl
@[simp, grind =] theorem p1LocalToGlobal_one (e : Fin (N + 1)) :
    p1LocalToGlobal e 1 = e.succ := by rfl
theorem p1LocalToGlobal_injective (e : Fin (N + 1)) : Function.Injective (p1LocalToGlobal e) := by
  intro m₁ m₂ hm; fin_cases m₁ <;> fin_cases m₂
  exacts [rfl, absurd hm Fin.castSucc_lt_succ.ne, absurd hm.symm Fin.castSucc_lt_succ.ne, rfl]

/-- Local-to-global node map for `P²` elements: `(j, r) ↦ 2 * j + r`. -/
def quadLocalToGlobal (j : Fin (N + 1)) (r : Fin 3) : Fin (2 * N + 3) :=
  ⟨2 * j.val + r.val, by omega⟩
theorem quadLocalToGlobal_def (j : Fin (N + 1)) (r : Fin 3) :
    quadLocalToGlobal j r = ⟨2 * j.val + r.val, by omega⟩ := by rfl
@[simp, grind =] theorem quadLocalToGlobal_val (j : Fin (N + 1)) (r : Fin 3) :
    (quadLocalToGlobal j r).val = 2 * j.val + r.val := by rfl
theorem quadLocalToGlobal_injective (j : Fin (N + 1)) :
    Function.Injective (quadLocalToGlobal j) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [quadLocalToGlobal_val] at hv; omega)

/-- Ordered global `P²` interpolation nodes (`2 * i ↦ y i`, `2 * j + 1 ↦ c j`). -/
def quadGlobalNode (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) (k : Fin (2 * N + 3)) : ℝ :=
  if h : k.val % 2 = 0 then y ⟨k.val / 2, by omega⟩ else c ⟨k.val / 2, by omega⟩
theorem quadGlobalNode_def (y c) (k : Fin (2 * N + 3)) :
    quadGlobalNode y c k =
      if h : k.val % 2 = 0 then y ⟨k.val / 2, by omega⟩ else c ⟨k.val / 2, by omega⟩ := by rfl
@[simp, grind =] theorem quadGlobalNode_even (y c) (i : Fin (N + 2)) :
    quadGlobalNode y c ⟨2 * i.val, by omega⟩ = y i := by
  rw [quadGlobalNode_def, dite_eq_left (by omega : (2 * i.val) % 2 = 0)]
  exact congrArg y (Fin.ext (by dsimp; omega))
@[simp, grind =] theorem quadGlobalNode_odd (y c) (j : Fin (N + 1)) :
    quadGlobalNode y c ⟨2 * j.val + 1, by omega⟩ = c j := by
  rw [quadGlobalNode_def, dite_eq_right (by omega : (2 * j.val + 1) % 2 ≠ 0)]
  exact congrArg c (Fin.ext (by dsimp; omega))
@[simp] theorem quadGlobalNode_zero (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) :
    quadGlobalNode y c 0 = y 0 := quadGlobalNode_even y c 0
@[simp] theorem quadGlobalNode_last (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) :
    quadGlobalNode y c (Fin.last (2 * N + 2)) = y (Fin.last (N + 1)) := by
  convert quadGlobalNode_even y c (Fin.last (N + 1)) using 2; exact Fin.ext (by simp; omega)
theorem quadGlobalNode_quadLocalToGlobal (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) (r : Fin 3) :
    quadGlobalNode y c (quadLocalToGlobal j r) = quadNodes (y j.castSucc) (c j) (y j.succ) r := by
  fin_cases r
  · exact quadGlobalNode_even y c j.castSucc
  · exact quadGlobalNode_odd y c j
  · change quadGlobalNode y c ⟨2 * j.val + 2, _⟩ = y j.succ
    rw [show (⟨2 * j.val + 2, by omega⟩ : Fin (2 * N + 3)) = ⟨2 * j.succ.val, by omega⟩ from
      Fin.ext (by simp; omega), quadGlobalNode_even y c j.succ]
theorem strictMono_quadGlobalNode (hc : IsInteriorNodeFamily y c) :
    StrictMono (quadGlobalNode y c) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  let j : Fin (N + 1) := ⟨k.val / 2, by omega⟩
  by_cases hpar : k.val % 2 = 0
  · rw [show k.castSucc = ⟨2 * j.castSucc.val, by omega⟩ from Fin.ext (by simp [j]; omega),
      show k.succ = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by simp [j]; omega),
      quadGlobalNode_even, quadGlobalNode_odd]; exact (hc j).1
  · rw [show k.castSucc = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by simp [j]; omega),
      show k.succ = ⟨2 * j.succ.val, by omega⟩ from Fin.ext (by simp [j]; omega),
      quadGlobalNode_odd, quadGlobalNode_even]; exact (hc j).2
theorem isStrictIntervalSubdivision_quadGlobalNode (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) : Order.IsStrictIntervalSubdivision (quadGlobalNode y c) a b :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨strictMono_quadGlobalNode hc,
    (quadGlobalNode_zero y c).trans hy.isIntervalSubdivision.apply_zero,
    (quadGlobalNode_last y c).trans hy.isIntervalSubdivision.apply_last⟩

/-- The `2 * N + 1` interior global `P²` nodes, dropping endpoints `y 0` and `y (last)`. -/
def quadInteriorNode (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) (k : Fin (2 * N + 1)) : ℝ :=
  quadGlobalNode y c k.succ.castSucc
@[simp, grind =] theorem quadInteriorNode_apply (y c) (k : Fin (2 * N + 1)) :
    quadInteriorNode y c k = quadGlobalNode y c k.succ.castSucc := by rfl
theorem strictMono_quadInteriorNode (hc : IsInteriorNodeFamily y c) :
    StrictMono (quadInteriorNode y c) := fun _ _ h ↦
  strictMono_quadGlobalNode hc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h))
theorem quadInteriorNode_mem_Ioo (hc : IsInteriorNodeFamily y c) (k : Fin (2 * N + 1)) :
    quadInteriorNode y c k ∈ Ioo (y 0) (y (Fin.last (N + 1))) :=
  ⟨by rw [← quadGlobalNode_zero y c]; exact strictMono_quadGlobalNode hc (Fin.lt_def.mpr (by simp)),
   by rw [← quadGlobalNode_last y c]
      exact strictMono_quadGlobalNode hc (Fin.lt_def.mpr (by simp [Fin.val_last]; omega))⟩

end NodesAndCells

/-! ### 2. Global `P¹` Hat Basis and Conforming Space `p1Submodule` -/

section GlobalP1

variable {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ}

theorem hatBasis_eq_linearLagrangeShape (hy : StrictMono y) (j : Fin (N + 1)) (m : Fin 2)
    {t : ℝ} (ht : t ∈ elemCell y j) :
    FreeKnotSpline.hatBasis y (p1LocalToGlobal j m) t =
      linearLagrangeShape (y j.castSucc) (y j.succ) m t :=
  match m with
  | ⟨0, _⟩ => FreeKnotSpline.hatBasis_eq_left_of_mem_Icc hy j ht
  | ⟨1, _⟩ => FreeKnotSpline.hatBasis_eq_right_of_mem_Icc hy j ht

theorem hasDerivAt_hatBasis_of_mem_Ioo (hy : StrictMono y) (i : Fin (N + 2))
    {j : Fin (N + 1)} {t : ℝ} (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) :
    HasDerivAt (FreeKnotSpline.hatBasis y i)
      (if i = j.castSucc then linearLagrangeShapeDeriv (y j.castSucc) (y j.succ) 0
       else if i = j.succ then linearLagrangeShapeDeriv (y j.castSucc) (y j.succ) 1 else 0) t := by
  have hn := isOpen_Ioo.mem_nhds ht
  by_cases h1 : i = j.castSucc
  · subst h1; simp only [ite_true]
    exact (hasDerivAt_linearLagrangeShape (y j.castSucc) (y j.succ) 0 t).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem hn fun _ hs ↦
        hatBasis_eq_linearLagrangeShape hy j 0 (Ioo_subset_Icc_self hs)
  · by_cases h2 : i = j.succ
    · subst h2; simp only [h1, ite_false, ite_true]
      exact (hasDerivAt_linearLagrangeShape (y j.castSucc) (y j.succ) 1 t).congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem hn fun _ hs ↦
          hatBasis_eq_linearLagrangeShape hy j 1 (Ioo_subset_Icc_self hs)
    · simp only [h1, h2, ite_false]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem hn fun _ hs ↦
          FreeKnotSpline.hatBasis_eq_zero_of_mem_Icc_of_ne hy h1 h2 (Ioo_subset_Icc_self hs)

/-- Complex expansion in the global `P¹` hat basis:
`∑ i, p i * (FreeKnotSpline.hatBasis y i t : ℂ)`. -/
def globalHatExpansion (y : Fin (N + 2) → ℝ) (p : Fin (N + 2) → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin (N + 2), p i * (FreeKnotSpline.hatBasis y i t : ℂ)
@[simp, grind =] theorem globalHatExpansion_apply (y) (p : Fin (N + 2) → ℂ) (t : ℝ) :
    globalHatExpansion y p t = ∑ i : Fin (N + 2), p i * (FreeKnotSpline.hatBasis y i t : ℂ) := by
  rfl
theorem globalHatExpansion_knot (hy : StrictMono y) (p : Fin (N + 2) → ℂ) (j : Fin (N + 2)) :
    globalHatExpansion y p (y j) = p j := by
  rw [globalHatExpansion_apply, Finset.sum_eq_single j]
  · simp [FreeKnotSpline.hatBasis_knot hy j j]
  · exact fun i _ hij ↦ by simp [FreeKnotSpline.hatBasis_knot hy i j, hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
theorem globalHatExpansion_eq_zero_of_notMem (y) (p : Fin (N + 2) → ℂ) {t : ℝ}
    (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) : globalHatExpansion y p t = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [FreeKnotSpline.hatBasis_eq_zero_of_notMem y i ht]; simp
theorem globalHatExpansion_eq_on_elemCell (hy : StrictMono y) (p : Fin (N + 2) → ℂ)
    (j : Fin (N + 1)) {t : ℝ} (ht : t ∈ elemCell y j) :
    globalHatExpansion y p t =
      p j.castSucc * (linearLagrangeShape (y j.castSucc) (y j.succ) 0 t : ℂ) +
      p j.succ * (linearLagrangeShape (y j.castSucc) (y j.succ) 1 t : ℂ) := by
  rw [globalHatExpansion_apply,
    ← Finset.sum_subset (Finset.subset_univ ({j.castSucc, j.succ} : Finset (Fin (N + 2))))]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne,
      FreeKnotSpline.hatBasis_eq_left_of_mem_Icc hy j ht,
      FreeKnotSpline.hatBasis_eq_right_of_mem_Icc hy j ht,
      linearLagrangeShape_zero, linearLagrangeShape_one]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [FreeKnotSpline.hatBasis_eq_zero_of_mem_Icc_of_ne hy hi.1 hi.2 ht]; simp
theorem continuousOn_globalHatExpansion (hy : Order.IsStrictIntervalSubdivision y a b)
    (p : Fin (N + 2) → ℂ) : ContinuousOn (globalHatExpansion y p) (Icc a b) :=
  continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (by
      rw [← hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
      exact FreeKnotSpline.continuousOn_hatBasis hy.strictMono i))
theorem eqOn_globalHatExpansion_of_piecewise_poly (hy : Order.IsStrictIntervalSubdivision y a b)
    {v : ℝ → ℂ} (hpoly : ∀ j : Fin (N + 1), ∃ q : Polynomial ℂ, q.natDegree ≤ 1 ∧
      EqOn v (fun t ↦ q.eval (t : ℂ)) (elemCell y j)) :
    EqOn v (globalHatExpansion y (fun i ↦ v (y i))) (Icc a b) := fun t ht ↦ by
  rw [← iUnion_elemCell hy.isIntervalSubdivision, mem_iUnion] at ht
  obtain ⟨j, hj⟩ := ht; obtain ⟨q, hdeg, hq⟩ := hpoly j; have hlt := hy.apply_castSucc_lt_succ j
  have hq0 : v (y j.castSucc) = q.eval (y j.castSucc : ℂ) := hq ⟨le_rfl, hlt.le⟩
  have hq1 : v (y j.succ) = q.eval (y j.succ : ℂ) := hq ⟨hlt.le, le_rfl⟩
  rw [hq hj]; dsimp only
  rw [eval_complex_eq_linearLagrangeShape hlt.ne hdeg t, ← hq0, ← hq1,
    globalHatExpansion_eq_on_elemCell hy.strictMono _ j hj]

/-- Complex conforming `P¹` finite element space spanned by the global hat basis functions. -/
def p1Submodule (y : Fin (N + 2) → ℝ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (range fun i : Fin (N + 2) ↦ fun t : ℝ ↦ (FreeKnotSpline.hatBasis y i t : ℂ))
theorem p1Submodule_def (y) : p1Submodule y = Submodule.span ℂ
    (range fun i : Fin (N + 2) ↦ fun t : ℝ ↦ (FreeKnotSpline.hatBasis y i t : ℂ)) := by rfl
theorem mem_p1Submodule_iff_exists_expansion {v : ℝ → ℂ} :
    v ∈ p1Submodule y ↔ ∃ p : Fin (N + 2) → ℂ, v = globalHatExpansion y p := by
  rw [p1Submodule_def, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨p, rfl⟩ <;> exact ⟨p, by ext t; simp [globalHatExpansion_apply]⟩
theorem mem_p1Submodule_iff_piecewise_poly (hy : Order.IsStrictIntervalSubdivision y a b)
    {v : ℝ → ℂ} :
    v ∈ p1Submodule y ↔ (∀ t ∉ Icc a b, v t = 0) ∧ ContinuousOn v (Icc a b) ∧
      ∀ j : Fin (N + 1), ∃ q : Polynomial ℂ, q.natDegree ≤ 1 ∧
        EqOn v (fun t ↦ q.eval (t : ℂ)) (elemCell y j) := by
  constructor
  · intro hv; obtain ⟨p, rfl⟩ := mem_p1Submodule_iff_exists_expansion.mp hv
    refine ⟨fun t ht ↦ globalHatExpansion_eq_zero_of_notMem y p
      (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]),
      continuousOn_globalHatExpansion hy p, fun j ↦ ?_⟩
    have hlt := hy.apply_castSucc_lt_succ j
    let h : ℂ := ((y j.succ - y j.castSucc : ℝ) : ℂ)
    refine ⟨C ((p j.succ - p j.castSucc) / h) * X +
      C ((p j.castSucc * (y j.succ : ℂ) - p j.succ * (y j.castSucc : ℂ)) / h),
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)),
      fun t ht ↦ ?_⟩
    rw [globalHatExpansion_eq_on_elemCell hy.strictMono p j ht]
    have hh : (y j.succ : ℂ) - (y j.castSucc : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hlt.ne'
    simp only [h, eval_add, eval_mul, eval_C, eval_X, linearLagrangeShape_zero,
      linearLagrangeShape_one, Complex.ofReal_div, Complex.ofReal_sub]; field_simp [hh]; ring
  · rintro ⟨hout, -, hpoly⟩
    refine mem_p1Submodule_iff_exists_expansion.mpr ⟨fun i ↦ v (y i), ?_⟩
    ext t; by_cases ht : t ∈ Icc a b
    · exact eqOn_globalHatExpansion_of_piecewise_poly hy hpoly ht
    · rw [hout t ht, globalHatExpansion_eq_zero_of_notMem y _
        (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last])]

theorem linearIndependent_hatBasis_complex (hy : StrictMono y) :
    LinearIndependent ℂ (fun i : Fin (N + 2) ↦ fun t : ℝ ↦ (FreeKnotSpline.hatBasis y i t : ℂ)) :=
  linearIndependent_of_kronecker_complex (FreeKnotSpline.hatBasis_knot hy)
/-- Canonical `ℂ`-basis of `p1Submodule y` indexed by `Fin (N + 2)`. -/
def p1Basis (hy : StrictMono y) : Module.Basis (Fin (N + 2)) ℂ (p1Submodule y) :=
  spanBasisOfKronecker (FreeKnotSpline.hatBasis_knot hy)
@[simp, grind =] theorem p1Basis_apply (hy : StrictMono y) (i : Fin (N + 2)) (t : ℝ) :
    (p1Basis hy i : ℝ → ℂ) t = (FreeKnotSpline.hatBasis y i t : ℂ) :=
  spanBasisOfKronecker_apply (FreeKnotSpline.hatBasis_knot hy) i t
theorem finrank_p1Submodule (hy : StrictMono y) : Module.finrank ℂ (p1Submodule y) = N + 2 := by
  rw [Module.finrank_eq_card_basis (p1Basis hy), Fintype.card_fin]
theorem isInH1Interval_hatBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (i : Fin (N + 2)) :
    TauCeti.IsInH1Interval a b (fun t ↦ (FreeKnotSpline.hatBasis y i t : ℂ)) :=
  isInH1Interval_of_piecewise_deriv hy (by
      rw [← hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
      exact FreeKnotSpline.continuousOn_hatBasis hy.strictMono i) fun j ↦
    ⟨fun _ ↦ if i = j.castSucc then linearLagrangeShapeDeriv (y j.castSucc) (y j.succ) 0
      else if i = j.succ then linearLagrangeShapeDeriv (y j.castSucc) (y j.succ) 1 else 0,
      continuous_const, fun _ ht ↦ hasDerivAt_hatBasis_of_mem_Ioo hy.strictMono i ht⟩
theorem isInH1Interval_globalHatExpansion (hy : Order.IsStrictIntervalSubdivision y a b)
    (p : Fin (N + 2) → ℂ) : TauCeti.IsInH1Interval a b (globalHatExpansion y p) := by
  rw [show globalHatExpansion y p = ∑ i, p i • fun t ↦ (FreeKnotSpline.hatBasis y i t : ℂ) from
      funext fun t ↦ by simp [globalHatExpansion_apply], ← TauCeti.mem_h1IntervalSubmodule_iff]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (TauCeti.mem_h1IntervalSubmodule_iff.mpr (isInH1Interval_hatBasis hy i))
theorem p1Submodule_le_h1IntervalSubmodule (hy : Order.IsStrictIntervalSubdivision y a b) :
    p1Submodule y ≤ TauCeti.h1IntervalSubmodule a b := fun _ hv ↦ by
  obtain ⟨p, rfl⟩ := mem_p1Submodule_iff_exists_expansion.mp hv
  exact TauCeti.mem_h1IntervalSubmodule_iff.mpr (isInH1Interval_globalHatExpansion hy p)

end GlobalP1

/-! ### 3. Global `P²` and `P²₀` Quadratic Basis and Conforming Space `p2ZeroSubmodule` -/

section GlobalP2

variable {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ} {c : Fin (N + 1) → ℝ}

private lemma elemCell_overlap_left (hy : StrictMono y) {j₁ j₂ : Fin (N + 1)}
    (h : j₁.val + 1 ≤ j₂.val) {t : ℝ} (ht1 : t ∈ elemCell y j₁) (ht2 : t ∈ elemCell y j₂) :
    j₁.val + 1 = j₂.val ∧ t = y j₁.succ := by
  have heq : y j₁.succ = y j₂.castSucc := le_antisymm
    (hy.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))) (ht2.1.trans ht1.2)
  exact ⟨by have := congrArg Fin.val (hy.injective heq); simp at this; omega,
    le_antisymm ht1.2 (heq ▸ ht2.1)⟩

private lemma quadPiece_eq_zero_of_lt (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (j' : Fin (N + 1)) {j : Fin (N + 1)} (hlt : j'.val < j.val) (r : Fin 3) (hr : r ≠ 2) {t : ℝ}
    (ht : t ∈ elemCell y j) : (if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then
      quadLagrangeShape (y j'.castSucc) (c j') (y j'.succ) r t else 0) = 0 := by
  by_cases hm : y j'.castSucc ≤ t ∧ t ≤ y j'.succ
  · rw [ite_eq_left hm]; obtain ⟨_, rfl⟩ := elemCell_overlap_left hy (by omega) hm ht
    simpa [quadNodes_two, hr] using
      quadLagrangeShape_quadNodes (hc j').1.ne (hc j').2.ne (hy j'.castSucc_lt_succ).ne r 2
  · exact ite_eq_right hm

private lemma quadPiece_eq_zero_of_gt (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (j' : Fin (N + 1)) {j : Fin (N + 1)} (hgt : j.val < j'.val) (r : Fin 3) (hr : r ≠ 0) {t : ℝ}
    (ht : t ∈ elemCell y j) : (if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then
      quadLagrangeShape (y j'.castSucc) (c j') (y j'.succ) r t else 0) = 0 := by
  by_cases hm : y j'.castSucc ≤ t ∧ t ≤ y j'.succ
  · rw [ite_eq_left hm]; obtain ⟨heq, rfl⟩ := elemCell_overlap_left hy (by omega) ht hm
    have hs : y j.succ = y j'.castSucc := congrArg y (Fin.ext (by simp; omega))
    simpa [quadNodes_zero, hr, hs] using
      quadLagrangeShape_quadNodes (hc j').1.ne (hc j').2.ne (hy j'.castSucc_lt_succ).ne r 0
  · exact ite_eq_right hm

/-- Global `P²` Lagrange basis function for node `k : Fin (2 * N + 3)`, supported on the `1` or
`2` incident elements and vanishing outside `[y 0, y (Fin.last (N + 1))]`. -/
def globalQuadBasis (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ)
    (k : Fin (2 * N + 3)) (t : ℝ) : ℝ :=
  let p (j : Fin (N + 1)) (r : Fin 3) : ℝ :=
    if y j.castSucc ≤ t ∧ t ≤ y j.succ then
      quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r t else 0
  if hodd : k.val % 2 = 1 then p ⟨k.val / 2, by omega⟩ 1
  else if k.val / 2 = 0 then p 0 0
  else if hR : k.val / 2 < N + 1 then
    if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ 0 else p ⟨k.val / 2 - 1, by omega⟩ 2
  else p (Fin.last N) 2

theorem globalQuadBasis_def (y c) (k : Fin (2 * N + 3)) (t : ℝ) :
    globalQuadBasis y c k t =
      let p (j : Fin (N + 1)) (r : Fin 3) : ℝ :=
        if y j.castSucc ≤ t ∧ t ≤ y j.succ then
          quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r t else 0
      if hodd : k.val % 2 = 1 then p ⟨k.val / 2, by omega⟩ 1
      else if k.val / 2 = 0 then p 0 0
      else if hR : k.val / 2 < N + 1 then
        if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ 0 else p ⟨k.val / 2 - 1, by omega⟩ 2
      else p (Fin.last N) 2 := by rfl

theorem globalQuadBasis_eq_zero_of_notMem (hy : Monotone y) (k : Fin (2 * N + 3)) {t : ℝ}
    (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) : globalQuadBasis y c k t = 0 := by
  rw [globalQuadBasis_def]; dsimp only
  split_ifs <;> first | rfl | exact absurd (elemCell_subset_Icc hy _ ‹_›) ht

/-- On `elemCell y j`, `globalQuadBasis y c (quadLocalToGlobal j r)` equals `quadLagrangeShape`. -/
theorem globalQuadBasis_eq_quadLagrangeShape (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (j : Fin (N + 1)) (r : Fin 3) {t : ℝ} (ht : t ∈ elemCell y j) :
    globalQuadBasis y c (quadLocalToGlobal j r) t =
      quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r t := by
  fin_cases r
  · change globalQuadBasis y c (quadLocalToGlobal j 0) t = _
    rw [globalQuadBasis_def]; dsimp only
    have hdiv : (quadLocalToGlobal j 0).val / 2 = j.val := by simp
    rw [dite_eq_right (by simp : (quadLocalToGlobal j 0).val % 2 ≠ 1)]
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left (by omega : (quadLocalToGlobal j 0).val / 2 = 0),
        show (0 : Fin (N + 1)) = j from Fin.ext hj0.symm]; exact ite_eq_left ht
    · rw [ite_eq_right (by omega : (quadLocalToGlobal j 0).val / 2 ≠ 0),
        dite_eq_left (by omega : (quadLocalToGlobal j 0).val / 2 < N + 1),
        ite_eq_left (by convert ht.1 using 2; exact Fin.ext (by simp) :
          y ⟨(quadLocalToGlobal j 0).val / 2, by omega⟩ ≤ t),
        show (⟨(quadLocalToGlobal j 0).val / 2, by omega⟩ : Fin (N + 1)) = j from Fin.ext hdiv]
      exact ite_eq_left ht
  · change globalQuadBasis y c (quadLocalToGlobal j 1) t = _
    rw [globalQuadBasis_def]; dsimp only
    have hdiv : (quadLocalToGlobal j 1).val / 2 = j.val := by simp; omega
    rw [dite_eq_left (by simp : (quadLocalToGlobal j 1).val % 2 = 1),
      show (⟨(quadLocalToGlobal j 1).val / 2, by omega⟩ : Fin (N + 1)) = j from
        Fin.ext hdiv]; exact ite_eq_left ht
  · change globalQuadBasis y c (quadLocalToGlobal j 2) t =
      quadLagrangeShape (y j.castSucc) (c j) (y j.succ) 2 t
    rw [globalQuadBasis_def]; dsimp only
    have hdiv : (quadLocalToGlobal j 2).val / 2 = j.val + 1 := by simp
    rw [dite_eq_right (by simp : (quadLocalToGlobal j 2).val % 2 ≠ 1),
      ite_eq_right (by omega : (quadLocalToGlobal j 2).val / 2 ≠ 0)]
    by_cases hlt : j.val + 1 < N + 1
    · rw [dite_eq_left (by omega : (quadLocalToGlobal j 2).val / 2 < N + 1)]
      by_cases hge : y ⟨(quadLocalToGlobal j 2).val / 2, by omega⟩ ≤ t
      · rw [ite_eq_left hge]
        have hteq : t = y j.succ :=
          le_antisymm ht.2 (by convert hge using 2; exact Fin.ext (by simp))
        let jR : Fin (N + 1) := ⟨(quadLocalToGlobal j 2).val / 2, by omega⟩
        have hs : y jR.castSucc = y j.succ := congrArg y (Fin.ext (by simp [jR]))
        have hmR : y jR.castSucc ≤ t ∧ t ≤ y jR.succ := by
          rw [hteq, ← hs]; exact ⟨le_rfl, (hy jR.castSucc_lt_succ).le⟩
        rw [ite_eq_left hmR, hteq]
        have h0 := quadLagrangeShape_quadNodes (hc jR).1.ne (hc jR).2.ne
          (hy jR.castSucc_lt_succ).ne 0 0
        have h2 := quadLagrangeShape_quadNodes (hc j).1.ne (hc j).2.ne
          (hy j.castSucc_lt_succ).ne 2 2
        simp only [quadNodes_zero, quadNodes_two, ite_true] at h0 h2
        rw [← hs, h0, hs]; exact h2.symm
      · rw [ite_eq_right hge,
          show (⟨(quadLocalToGlobal j 2).val / 2 - 1, by omega⟩ : Fin (N + 1)) = j
            from Fin.ext (by simp)]
        exact ite_eq_left ht
    · rw [dite_eq_right (by omega : ¬ (quadLocalToGlobal j 2).val / 2 < N + 1),
        show Fin.last N = j from Fin.ext (by simp [Fin.val_last]; omega)]; exact ite_eq_left ht

/-- On `elemCell y j`, `globalQuadBasis y c k` vanishes if `k` is not `quadLocalToGlobal j r`. -/
theorem globalQuadBasis_eq_zero_of_ne_nodes (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    {k : Fin (2 * N + 3)} {j : Fin (N + 1)} (hk : ∀ r : Fin 3, quadLocalToGlobal j r ≠ k)
    {t : ℝ} (ht : t ∈ elemCell y j) : globalQuadBasis y c k t = 0 := by
  have hkval : k.val ≠ 2 * j.val ∧ k.val ≠ 2 * j.val + 1 ∧ k.val ≠ 2 * j.val + 2 :=
    ⟨fun h ↦ hk 0 (Fin.ext (by simp [h])), fun h ↦ hk 1 (Fin.ext (by simp [h])),
     fun h ↦ hk 2 (Fin.ext (by simp [h]))⟩
  rw [globalQuadBasis_def]; dsimp only
  by_cases hodd : k.val % 2 = 1
  · rw [dite_eq_left hodd]
    rcases lt_or_gt_of_ne (by omega : k.val / 2 ≠ j.val) with hlt | hgt
    · exact quadPiece_eq_zero_of_lt hy hc ⟨k.val / 2, by omega⟩ hlt 1 (by decide) ht
    · exact quadPiece_eq_zero_of_gt hy hc ⟨k.val / 2, by omega⟩ hgt 1 (by decide) ht
  · rw [dite_eq_right hodd]
    by_cases h0 : k.val / 2 = 0
    · rw [ite_eq_left h0]; exact quadPiece_eq_zero_of_lt hy hc 0 (by dsimp; omega) 0 (by decide) ht
    · rw [ite_eq_right h0]
      by_cases hR : k.val / 2 < N + 1
      · rw [dite_eq_left hR]
        rcases lt_or_gt_of_ne (by omega : k.val / 2 ≠ j.val) with hlt | hgt
        · rw [ite_eq_left ((hy (Fin.lt_def.mpr (by dsimp; omega) :
              (⟨k.val / 2, by omega⟩ : Fin (N + 2)) < j.castSucc)).le.trans ht.1)]
          exact quadPiece_eq_zero_of_lt hy hc ⟨k.val / 2, hR⟩ hlt 0 (by decide) ht
        · rw [ite_eq_right (not_le_of_gt (ht.2.trans_lt (hy (Fin.lt_def.mpr (by dsimp; omega) :
              j.succ < (⟨k.val / 2, by omega⟩ : Fin (N + 2))))))]
          exact quadPiece_eq_zero_of_gt hy hc ⟨k.val / 2 - 1, by omega⟩ (by dsimp; omega) 2
            (by decide) ht
      · rw [dite_eq_right hR]
        exact quadPiece_eq_zero_of_gt hy hc (Fin.last N) (by simp [Fin.val_last]; omega) 2
          (by decide) ht

theorem globalQuadBasis_quadGlobalNode (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (k l : Fin (2 * N + 3)) :
    globalQuadBasis y c k (quadGlobalNode y c l) = if k = l then 1 else 0 := by
  have hex : ∃ (j : Fin (N + 1)) (s : Fin 3), quadLocalToGlobal j s = l := by
    by_cases hlast : l.val = 2 * N + 2
    · exact ⟨Fin.last N, 2, Fin.ext (by simp [Fin.val_last]; omega)⟩
    · exact ⟨⟨l.val / 2, by omega⟩, ⟨l.val % 2, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨j, s, rfl⟩ := hex
  have hmem : quadGlobalNode y c (quadLocalToGlobal j s) ∈ elemCell y j := by
    rw [quadGlobalNode_quadLocalToGlobal]
    fin_cases s <;> simp [(hc j).1.le, (hc j).2.le, (hy j.castSucc_lt_succ).le]
  by_cases hk : ∃ r : Fin 3, quadLocalToGlobal j r = k
  · obtain ⟨r, rfl⟩ := hk
    rw [globalQuadBasis_eq_quadLagrangeShape hy hc j r hmem, quadGlobalNode_quadLocalToGlobal,
      quadLagrangeShape_quadNodes (hc j).1.ne (hc j).2.ne (hy j.castSucc_lt_succ).ne r s]
    by_cases hrs : r = s; · subst hrs; simp
    · simp [hrs, (quadLocalToGlobal_injective j).ne hrs]
  · push Not at hk
    rw [globalQuadBasis_eq_zero_of_ne_nodes hy hc hk hmem, ite_eq_right (Ne.symm (hk s))]

theorem sum_globalQuadBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ k : Fin (2 * N + 3), globalQuadBasis y c k t = 1 := by
  rw [← iUnion_elemCell hy.isIntervalSubdivision, mem_iUnion] at ht; obtain ⟨j, hj⟩ := ht
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (quadLocalToGlobal j)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ quadLocalToGlobal_injective j h),
      Finset.sum_congr rfl fun r _ ↦ globalQuadBasis_eq_quadLagrangeShape hy.strictMono hc j r hj]
    exact sum_quadLagrangeShape (hc j).1.ne (hc j).2.ne (hy.apply_castSucc_lt_succ j).ne t
  · intro k _ hk; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    exact globalQuadBasis_eq_zero_of_ne_nodes hy.strictMono hc hk hj

theorem continuousOn_globalQuadBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (k : Fin (2 * N + 3)) :
    ContinuousOn (globalQuadBasis y c k) (Icc a b) := by
  rw [← iUnion_elemCell hy.isIntervalSubdivision]
  refine continuousOn_iUnion_fin_of_isClosed (fun _ ↦ isClosed_Icc) fun j ↦ ?_
  by_cases hk : ∃ r : Fin 3, quadLocalToGlobal j r = k
  · obtain ⟨r, rfl⟩ := hk
    exact (continuous_quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r).continuousOn.congr
      fun _ ht ↦ globalQuadBasis_eq_quadLagrangeShape hy.strictMono hc j r ht
  · push Not at hk
    exact continuousOn_const.congr fun _ ht ↦
      globalQuadBasis_eq_zero_of_ne_nodes hy.strictMono hc hk ht

theorem hasDerivWithinAt_globalQuadBasis_elemCell (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (j : Fin (N + 1)) (r : Fin 3) {t : ℝ} (ht : t ∈ elemCell y j) :
    HasDerivWithinAt (globalQuadBasis y c (quadLocalToGlobal j r))
      (quadLagrangeShapeDeriv (y j.castSucc) (c j) (y j.succ) r t) (elemCell y j) t :=
  (hasDerivAt_quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r t).hasDerivWithinAt.congr
    (fun _ hs ↦ globalQuadBasis_eq_quadLagrangeShape hy hc j r hs)
    (globalQuadBasis_eq_quadLagrangeShape hy hc j r ht)
theorem derivWithin_globalQuadBasis_elemCell (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (j : Fin (N + 1)) (r : Fin 3) {t : ℝ} (ht : t ∈ elemCell y j) :
    derivWithin (globalQuadBasis y c (quadLocalToGlobal j r)) (elemCell y j) t =
      quadLagrangeShapeDeriv (y j.castSucc) (c j) (y j.succ) r t :=
  (hasDerivWithinAt_globalQuadBasis_elemCell hy hc j r ht).derivWithin
    (uniqueDiffOn_Icc (hy j.castSucc_lt_succ) t ht)
theorem derivWithin_derivWithin_globalQuadBasis_elemCell (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (j : Fin (N + 1)) (r : Fin 3) {t : ℝ} (ht : t ∈ elemCell y j) :
    derivWithin (derivWithin (globalQuadBasis y c (quadLocalToGlobal j r)) (elemCell y j))
      (elemCell y j) t = quadLagrangeShapeSecondDeriv (y j.castSucc) (c j) (y j.succ) r :=
  ((hasDerivAt_quadLagrangeShapeDeriv (y j.castSucc) (c j) (y j.succ) r t).hasDerivWithinAt.congr
    (fun _ hs ↦ derivWithin_globalQuadBasis_elemCell hy hc j r hs)
    (derivWithin_globalQuadBasis_elemCell hy hc j r ht)).derivWithin
    (uniqueDiffOn_Icc (hy j.castSucc_lt_succ) t ht)
theorem hasDerivAt_globalQuadBasis_of_mem_Ioo (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (j : Fin (N + 1)) (r : Fin 3) {t : ℝ} (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) :
    HasDerivAt (globalQuadBasis y c (quadLocalToGlobal j r))
      (quadLagrangeShapeDeriv (y j.castSucc) (c j) (y j.succ) r t) t :=
  (hasDerivAt_quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r t).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      globalQuadBasis_eq_quadLagrangeShape hy hc j r (Ioo_subset_Icc_self hs)
theorem hasDerivAt_globalQuadBasis_zero_of_mem_Ioo (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) {k : Fin (2 * N + 3)} {j : Fin (N + 1)}
    (hk : ∀ r : Fin 3, quadLocalToGlobal j r ≠ k) {t : ℝ}
    (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) : HasDerivAt (globalQuadBasis y c k) 0 t :=
  (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      globalQuadBasis_eq_zero_of_ne_nodes hy hc hk (Ioo_subset_Icc_self hs)
theorem deriv_deriv_globalQuadBasis_of_mem_Ioo (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (j : Fin (N + 1)) (r : Fin 3) {t : ℝ} (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) :
    deriv (deriv (globalQuadBasis y c (quadLocalToGlobal j r))) t =
      quadLagrangeShapeSecondDeriv (y j.castSucc) (c j) (y j.succ) r :=
  ((hasDerivAt_quadLagrangeShapeDeriv (y j.castSucc) (c j) (y j.succ) r t).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      (hasDerivAt_globalQuadBasis_of_mem_Ioo hy hc j r hs).deriv).deriv

theorem hasDerivWithinAt_globalQuadBasis_left (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (r : Fin 3) :
    HasDerivWithinAt (globalQuadBasis y c (quadLocalToGlobal 0 r))
      (quadLagrangeShapeDeriv a (c 0) (y 1) r a) (Icc a b) a := by
  have ha : y 0 = a := hy.isIntervalSubdivision.apply_zero
  have hlt : a < y 1 := ha ▸ hy.apply_castSucc_lt_succ 0
  have heq : ∀ s ∈ elemCell y 0,
      globalQuadBasis y c (quadLocalToGlobal 0 r) s = quadLagrangeShape a (c 0) (y 1) r s :=
    fun s hs ↦ by
      rw [globalQuadBasis_eq_quadLagrangeShape hy.strictMono hc 0 r hs, Fin.castSucc_zero, ha]; rfl
  have hnhds : elemCell y 0 ∈ 𝓝[Icc a b] a := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (y 1), Iio_mem_nhds hlt, fun _ ⟨h1, h2⟩ ↦ ⟨ha.symm ▸ h2.1, h1.le⟩⟩
  exact (hasDerivAt_quadLagrangeShape a (c 0) (y 1) r a).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hnhds heq) (heq a ⟨ha.le, hlt.le⟩)
theorem derivWithin_globalQuadBasis_left (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (r : Fin 3) :
    derivWithin (globalQuadBasis y c (quadLocalToGlobal 0 r)) (Icc a b) a =
      quadLagrangeShapeDeriv a (c 0) (y 1) r a :=
  (hasDerivWithinAt_globalQuadBasis_left hy hc r).derivWithin
    (uniqueDiffOn_Icc (hy.lt_of_pos (Nat.succ_pos N)) a
      ⟨le_rfl, (hy.lt_of_pos (Nat.succ_pos N)).le⟩)
theorem derivWithin_derivWithin_globalQuadBasis_left (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (r : Fin 3) :
    derivWithin (derivWithin (globalQuadBasis y c (quadLocalToGlobal 0 r)) (elemCell y 0))
      (elemCell y 0) a = quadLagrangeShapeSecondDeriv a (c 0) (y 1) r := by
  have ha : y 0 = a := hy.isIntervalSubdivision.apply_zero
  rw [derivWithin_derivWithin_globalQuadBasis_elemCell hy.strictMono hc 0 r
    ⟨ha.le, (ha ▸ hy.apply_castSucc_lt_succ 0).le⟩, Fin.castSucc_zero, ha]; rfl
theorem hasDerivWithinAt_globalQuadBasis_right (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (r : Fin 3) :
    HasDerivWithinAt (globalQuadBasis y c (quadLocalToGlobal (Fin.last N) r))
      (quadLagrangeShapeDeriv (y (Fin.last N).castSucc) (c (Fin.last N)) b r b) (Icc a b) b := by
  have hb : y (Fin.last N).succ = b := hy.isIntervalSubdivision.apply_last
  have hlt : y (Fin.last N).castSucc < b := hb ▸ hy.apply_castSucc_lt_succ (Fin.last N)
  have heq : ∀ s ∈ elemCell y (Fin.last N),
      globalQuadBasis y c (quadLocalToGlobal (Fin.last N) r) s =
        quadLagrangeShape (y (Fin.last N).castSucc) (c (Fin.last N)) b r s := fun s hs ↦ by
    rw [globalQuadBasis_eq_quadLagrangeShape hy.strictMono hc (Fin.last N) r hs, hb]
  have hnhds : elemCell y (Fin.last N) ∈ 𝓝[Icc a b] b :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (y (Fin.last N).castSucc), Ioi_mem_nhds hlt, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, hb.symm ▸ h2.2⟩⟩
  exact (hasDerivAt_quadLagrangeShape _ _ b r b).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hnhds heq) (heq b ⟨hlt.le, hb.ge⟩)
theorem derivWithin_globalQuadBasis_right (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (r : Fin 3) :
    derivWithin (globalQuadBasis y c (quadLocalToGlobal (Fin.last N) r)) (Icc a b) b =
      quadLagrangeShapeDeriv (y (Fin.last N).castSucc) (c (Fin.last N)) b r b :=
  (hasDerivWithinAt_globalQuadBasis_right hy hc r).derivWithin
    (uniqueDiffOn_Icc (hy.lt_of_pos (Nat.succ_pos N)) b
      ⟨(hy.lt_of_pos (Nat.succ_pos N)).le, le_rfl⟩)
theorem derivWithin_derivWithin_globalQuadBasis_right (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (r : Fin 3) :
    derivWithin (derivWithin (globalQuadBasis y c (quadLocalToGlobal (Fin.last N) r))
      (elemCell y (Fin.last N))) (elemCell y (Fin.last N)) b =
      quadLagrangeShapeSecondDeriv (y (Fin.last N).castSucc) (c (Fin.last N)) b r := by
  have hb : y (Fin.last N).succ = b := hy.isIntervalSubdivision.apply_last
  rw [derivWithin_derivWithin_globalQuadBasis_elemCell hy.strictMono hc (Fin.last N) r
    ⟨(hb ▸ hy.apply_castSucc_lt_succ (Fin.last N)).le, hb.ge⟩, hb]

/-- Global `P²₀` interior quadratic basis function, dropping boundary nodes `0` and `last`. -/
def globalQuadInteriorBasis (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ)
    (k : Fin (2 * N + 1)) (t : ℝ) : ℝ := globalQuadBasis y c k.succ.castSucc t
@[simp, grind =] theorem globalQuadInteriorBasis_apply (y c) (k : Fin (2 * N + 1)) (t : ℝ) :
    globalQuadInteriorBasis y c k t = globalQuadBasis y c k.succ.castSucc t := by rfl
theorem globalQuadInteriorBasis_quadInteriorNode (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (k l : Fin (2 * N + 1)) :
    globalQuadInteriorBasis y c k (quadInteriorNode y c l) = if k = l then 1 else 0 := by
  rw [globalQuadInteriorBasis_apply, quadInteriorNode_apply,
    globalQuadBasis_quadGlobalNode hy hc k.succ.castSucc l.succ.castSucc]; simp
theorem globalQuadInteriorBasis_left (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (k : Fin (2 * N + 1)) : globalQuadInteriorBasis y c k (y 0) = 0 := by
  rw [globalQuadInteriorBasis_apply, ← quadGlobalNode_zero y c,
    globalQuadBasis_quadGlobalNode hy hc]
  exact ite_eq_right fun h ↦ by have := congrArg Fin.val h; simp at this
theorem globalQuadInteriorBasis_right (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (k : Fin (2 * N + 1)) : globalQuadInteriorBasis y c k (y (Fin.last (N + 1))) = 0 := by
  rw [globalQuadInteriorBasis_apply, ← quadGlobalNode_last y c,
    globalQuadBasis_quadGlobalNode hy hc]
  exact ite_eq_right fun h ↦ by have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
theorem globalQuadInteriorBasis_eq_zero_of_notMem (hy : Monotone y) (k : Fin (2 * N + 1)) {t : ℝ}
    (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) : globalQuadInteriorBasis y c k t = 0 :=
  globalQuadBasis_eq_zero_of_notMem hy k.succ.castSucc ht
theorem continuousOn_globalQuadInteriorBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (k : Fin (2 * N + 1)) :
    ContinuousOn (globalQuadInteriorBasis y c k) (Icc a b) :=
  continuousOn_globalQuadBasis hy hc k.succ.castSucc
theorem continuous_globalQuadInteriorBasis (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (k : Fin (2 * N + 1)) : Continuous (globalQuadInteriorBasis y c k) :=
  continuous_of_continuousOn_Icc_zero_outside
    (continuousOn_globalQuadInteriorBasis (Order.isStrictIntervalSubdivision_iff.mpr ⟨hy, rfl, rfl⟩)
      hc k) (fun _ ht ↦ globalQuadInteriorBasis_eq_zero_of_notMem hy.monotone k ht)
    (globalQuadInteriorBasis_left hy hc k) (globalQuadInteriorBasis_right hy hc k)

/-- Complex expansion in the global `P²₀` interior basis. -/
def globalQuadInteriorExpansion (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ)
    (u : Fin (2 * N + 1) → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin (2 * N + 1), u k * (globalQuadInteriorBasis y c k t : ℂ)
@[simp, grind =] theorem globalQuadInteriorExpansion_apply (y c) (u : Fin (2 * N + 1) → ℂ)
    (t : ℝ) : globalQuadInteriorExpansion y c u t =
      ∑ k : Fin (2 * N + 1), u k * (globalQuadInteriorBasis y c k t : ℂ) := by rfl
theorem globalQuadInteriorExpansion_node (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (u : Fin (2 * N + 1) → ℂ) (l : Fin (2 * N + 1)) :
    globalQuadInteriorExpansion y c u (quadInteriorNode y c l) = u l := by
  rw [globalQuadInteriorExpansion_apply, Finset.sum_eq_single l]
  · rw [globalQuadInteriorBasis_quadInteriorNode hy hc l l]; simp
  · exact fun k _ hkl ↦ by
      rw [globalQuadInteriorBasis_quadInteriorNode hy hc k l, ite_eq_right hkl]; simp
  · exact fun hl ↦ absurd (Finset.mem_univ l) hl
theorem globalQuadInteriorExpansion_left (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (u : Fin (2 * N + 1) → ℂ) : globalQuadInteriorExpansion y c u (y 0) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by rw [globalQuadInteriorBasis_left hy hc k]; simp
theorem globalQuadInteriorExpansion_right (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (u : Fin (2 * N + 1) → ℂ) : globalQuadInteriorExpansion y c u (y (Fin.last (N + 1))) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by rw [globalQuadInteriorBasis_right hy hc k]; simp
theorem globalQuadInteriorExpansion_eq_zero_of_notMem (hy : Monotone y) (u : Fin (2 * N + 1) → ℂ)
    {t : ℝ} (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) :
    globalQuadInteriorExpansion y c u t = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by rw [globalQuadInteriorBasis_eq_zero_of_notMem hy k ht]; simp
theorem continuous_globalQuadInteriorExpansion (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (u : Fin (2 * N + 1) → ℂ) : Continuous (globalQuadInteriorExpansion y c u) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_globalQuadInteriorBasis hy hc k))

/-- Zero-padding extension `Fin (2 * N + 1) → α` to `Fin (2 * N + 3) → α` (zero at endpoints). -/
def quadZeroPad {α : Type*} [Zero α] (u : Fin (2 * N + 1) → α) (g : Fin (2 * N + 3)) : α :=
  if h : 1 ≤ g.val ∧ g.val ≤ 2 * N + 1 then u ⟨g.val - 1, by omega⟩ else 0
theorem quadZeroPad_def {α : Type*} [Zero α] (u : Fin (2 * N + 1) → α) (g : Fin (2 * N + 3)) :
    quadZeroPad u g =
      if h : 1 ≤ g.val ∧ g.val ≤ 2 * N + 1 then u ⟨g.val - 1, by omega⟩ else 0 := by rfl
@[simp, grind =] theorem quadZeroPad_zero {α : Type*} [Zero α] (u : Fin (2 * N + 1) → α) :
    quadZeroPad u 0 = 0 := by rw [quadZeroPad_def]; simp
@[simp, grind =] theorem quadZeroPad_last {α : Type*} [Zero α] (u : Fin (2 * N + 1) → α) :
    quadZeroPad u (Fin.last (2 * N + 2)) = 0 := by rw [quadZeroPad_def]; simp [Fin.val_last]
@[simp, grind =] theorem quadZeroPad_interior {α : Type*} [Zero α] (u : Fin (2 * N + 1) → α)
    (k : Fin (2 * N + 1)) : quadZeroPad u k.castSucc.succ = u k := by
  have hk : 1 ≤ k.castSucc.succ.val ∧ k.castSucc.succ.val ≤ 2 * N + 1 := by simp; omega
  rw [quadZeroPad_def, dite_eq_left hk]
  exact congrArg u (Fin.ext (by simp))

theorem globalQuadInteriorExpansion_eq_on_elemCell (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (u : Fin (2 * N + 1) → ℂ) (j : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ elemCell y j) :
    globalQuadInteriorExpansion y c u t = ∑ r : Fin 3, quadZeroPad u (quadLocalToGlobal j r) *
      (quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r t : ℂ) := by
  have hsum : ∑ g : Fin (2 * N + 3), quadZeroPad u g * (globalQuadBasis y c g t : ℂ) =
      ∑ k : Fin (2 * N + 1), u k * (globalQuadInteriorBasis y c k t : ℂ) := by
    rw [Fin.sum_univ_succ, quadZeroPad_zero, zero_mul, zero_add, Fin.sum_univ_castSucc,
      show (Fin.last (2 * N + 1)).succ = Fin.last (2 * N + 2) by rfl,
      quadZeroPad_last, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [quadZeroPad_interior, globalQuadInteriorBasis_apply, Fin.succ_castSucc]
  rw [globalQuadInteriorExpansion_apply, ← hsum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (quadLocalToGlobal j)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ quadLocalToGlobal_injective j h)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [globalQuadBasis_eq_quadLagrangeShape hy hc j r ht]
  · intro g _ hg; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hg
    rw [globalQuadBasis_eq_zero_of_ne_nodes hy hc hg ht]; simp

theorem eqOn_globalQuadInteriorExpansion_of_piecewise_poly
    (hy : Order.IsStrictIntervalSubdivision y a b) (hc : IsInteriorNodeFamily y c)
    {v : ℝ → ℂ} (hva : v a = 0) (hvb : v b = 0)
    (hpoly : ∀ j : Fin (N + 1), ∃ q : Polynomial ℂ, q.natDegree ≤ 2 ∧
      EqOn v (fun t ↦ q.eval (t : ℂ)) (elemCell y j)) :
    EqOn v (globalQuadInteriorExpansion y c (fun k ↦ v (quadInteriorNode y c k))) (Icc a b) :=
  fun t ht ↦ by
  rw [← iUnion_elemCell hy.isIntervalSubdivision, mem_iUnion] at ht
  obtain ⟨j, hj⟩ := ht; obtain ⟨q, hdeg, hq⟩ := hpoly j; have hlt := hy.apply_castSucc_lt_succ j
  have hnode : ∀ r : Fin 3, quadNodes (y j.castSucc) (c j) (y j.succ) r ∈ elemCell y j := fun r ↦ by
    fin_cases r <;> simp [(hc j).1.le, (hc j).2.le, hlt.le]
  rw [hq hj]; dsimp only
  rw [eval_complex_eq_sum_quadLagrangeShape (hc j).1.ne (hc j).2.ne hlt.ne hdeg t,
    globalQuadInteriorExpansion_eq_on_elemCell hy.strictMono hc _ j hj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hqr : q.eval (quadNodes (y j.castSucc) (c j) (y j.succ) r : ℂ) =
      v (quadNodes (y j.castSucc) (c j) (y j.succ) r) := (hq (hnode r)).symm
  rw [hqr, ← quadGlobalNode_quadLocalToGlobal y c j r]; congr 1
  set g := quadLocalToGlobal j r
  by_cases hg0 : g = 0
  · rw [hg0, quadGlobalNode_zero, hy.isIntervalSubdivision.apply_zero, hva, quadZeroPad_zero]
  · by_cases hgl : g = Fin.last (2 * N + 2)
    · rw [hgl, quadGlobalNode_last, hy.isIntervalSubdivision.apply_last, hvb, quadZeroPad_last]
    · have h1 : 1 ≤ g.val := Nat.pos_of_ne_zero fun hz ↦ hg0 (Fin.ext hz)
      have h2 : g.val ≤ 2 * N + 1 := by
        have := g.isLt; have : g.val ≠ 2 * N + 2 := fun h ↦ hgl (Fin.ext h); omega
      let k : Fin (2 * N + 1) := ⟨g.val - 1, by omega⟩
      rw [show g = k.castSucc.succ from Fin.ext (by simp [k]; omega), quadZeroPad_interior,
        Fin.succ_castSucc, quadInteriorNode_apply]

/-- Complex conforming `P²₀` finite element space spanned by `globalQuadInteriorBasis y c`. -/
def p2ZeroSubmodule (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ
    (range fun k : Fin (2 * N + 1) ↦ fun t : ℝ ↦ (globalQuadInteriorBasis y c k t : ℂ))
theorem p2ZeroSubmodule_def (y c) : p2ZeroSubmodule y c = Submodule.span ℂ
    (range fun k : Fin (2 * N + 1) ↦ fun t : ℝ ↦ (globalQuadInteriorBasis y c k t : ℂ)) := by rfl
theorem mem_p2ZeroSubmodule_iff_exists_expansion {v : ℝ → ℂ} :
    v ∈ p2ZeroSubmodule y c ↔ ∃ u : Fin (2 * N + 1) → ℂ, v = globalQuadInteriorExpansion y c u := by
  rw [p2ZeroSubmodule_def, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨u, rfl⟩ <;> exact ⟨u, by ext t; simp [globalQuadInteriorExpansion_apply]⟩

private lemma exists_poly_quadLagrangeShape (α β γ : ℝ) (r : Fin 3) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ 2 ∧
      ∀ t : ℝ, q.eval (t : ℂ) = (quadLagrangeShape α β γ r t : ℂ) := by
  have mk (p₁ p₂ d : ℝ) : ∃ q : Polynomial ℂ, q.natDegree ≤ 2 ∧
      ∀ t : ℝ, q.eval (t : ℂ) = ((((t - p₁) * (t - p₂)) / d : ℝ) : ℂ) :=
    ⟨C ((d⁻¹ : ℝ) : ℂ) * ((X - C (p₁ : ℂ)) * (X - C (p₂ : ℂ))),
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by
        have : (X - C (p₁ : ℂ)).natDegree ≤ 1 := by simp
        have : (X - C (p₂ : ℂ)).natDegree ≤ 1 := by simp
        omega)), fun t ↦ by
      simp only [eval_mul, eval_sub, eval_C, eval_X, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_inv]; ring⟩
  fin_cases r
  exacts [mk β γ ((α - β) * (α - γ)), mk α γ ((β - α) * (β - γ)), mk α β ((γ - α) * (γ - β))]

theorem mem_p2ZeroSubmodule_iff_piecewise_poly (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) {v : ℝ → ℂ} :
    v ∈ p2ZeroSubmodule y c ↔
      (∀ t ∉ Icc a b, v t = 0) ∧ ContinuousOn v (Icc a b) ∧ v a = 0 ∧ v b = 0 ∧
        ∀ j : Fin (N + 1), ∃ q : Polynomial ℂ, q.natDegree ≤ 2 ∧
          EqOn v (fun t ↦ q.eval (t : ℂ)) (elemCell y j) := by
  constructor
  · intro hv; obtain ⟨u, rfl⟩ := mem_p2ZeroSubmodule_iff_exists_expansion.mp hv
    refine ⟨fun t ht ↦ globalQuadInteriorExpansion_eq_zero_of_notMem hy.strictMono.monotone u
      (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]),
      (continuous_globalQuadInteriorExpansion hy.strictMono hc u).continuousOn,
      (by rw [← hy.isIntervalSubdivision.apply_zero]
          exact globalQuadInteriorExpansion_left hy.strictMono hc u),
      (by rw [← hy.isIntervalSubdivision.apply_last]
          exact globalQuadInteriorExpansion_right hy.strictMono hc u),
      fun j ↦ ?_⟩
    choose qs hdeg hqe using fun r : Fin 3 ↦
      exists_poly_quadLagrangeShape (y j.castSucc) (c j) (y j.succ) r
    refine ⟨∑ r : Fin 3, C (quadZeroPad u (quadLocalToGlobal j r)) * qs r,
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hdeg r), fun t ht ↦ ?_⟩
    rw [globalQuadInteriorExpansion_eq_on_elemCell hy.strictMono hc u j ht]
    dsimp only; rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom, hqe]
  · rintro ⟨hout, -, hva, hvb, hpoly⟩
    refine mem_p2ZeroSubmodule_iff_exists_expansion.mpr ⟨fun k ↦ v (quadInteriorNode y c k), ?_⟩
    ext t; by_cases ht : t ∈ Icc a b
    · exact eqOn_globalQuadInteriorExpansion_of_piecewise_poly hy hc hva hvb hpoly ht
    · rw [hout t ht, globalQuadInteriorExpansion_eq_zero_of_notMem hy.strictMono.monotone _
        (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last])]

theorem p2ZeroSubmodule_eq_of_isInteriorNodeFamily {c₁ c₂ : Fin (N + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc₁ : IsInteriorNodeFamily y c₁) (hc₂ : IsInteriorNodeFamily y c₂) :
    p2ZeroSubmodule y c₁ = p2ZeroSubmodule y c₂ := by
  ext v
  rw [mem_p2ZeroSubmodule_iff_piecewise_poly hy hc₁, mem_p2ZeroSubmodule_iff_piecewise_poly hy hc₂]

theorem linearIndependent_globalQuadInteriorBasis_complex (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) :
    LinearIndependent ℂ
      (fun k : Fin (2 * N + 1) ↦ fun t : ℝ ↦ (globalQuadInteriorBasis y c k t : ℂ)) :=
  linearIndependent_of_kronecker_complex (globalQuadInteriorBasis_quadInteriorNode hy hc)
/-- Canonical `ℂ`-basis of `p2ZeroSubmodule y c` indexed by `Fin (2 * N + 1)`. -/
def p2ZeroBasis (hy : StrictMono y) (hc : IsInteriorNodeFamily y c) :
    Module.Basis (Fin (2 * N + 1)) ℂ (p2ZeroSubmodule y c) :=
  spanBasisOfKronecker (globalQuadInteriorBasis_quadInteriorNode hy hc)
@[simp, grind =] theorem p2ZeroBasis_apply (hy : StrictMono y) (hc : IsInteriorNodeFamily y c)
    (k : Fin (2 * N + 1)) (t : ℝ) :
    (p2ZeroBasis hy hc k : ℝ → ℂ) t = (globalQuadInteriorBasis y c k t : ℂ) :=
  spanBasisOfKronecker_apply (globalQuadInteriorBasis_quadInteriorNode hy hc) k t
theorem finrank_p2ZeroSubmodule (hy : StrictMono y) (hc : IsInteriorNodeFamily y c) :
    Module.finrank ℂ (p2ZeroSubmodule y c) = 2 * N + 1 := by
  rw [Module.finrank_eq_card_basis (p2ZeroBasis hy hc), Fintype.card_fin]

theorem isInH1ZeroInterval_globalQuadInteriorBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) (k : Fin (2 * N + 1)) :
    TauCeti.IsInH1ZeroInterval a b (fun t ↦ (globalQuadInteriorBasis y c k t : ℂ)) := by
  rw [TauCeti.isInH1ZeroInterval_iff]
  refine ⟨isInH1Interval_of_piecewise_deriv hy (continuousOn_globalQuadInteriorBasis hy hc k)
    fun j ↦ ?_, (by rw [← hy.isIntervalSubdivision.apply_zero,
      globalQuadInteriorBasis_left hy.strictMono hc k]; rfl),
    (by rw [← hy.isIntervalSubdivision.apply_last,
      globalQuadInteriorBasis_right hy.strictMono hc k]; rfl)⟩
  by_cases hk : ∃ r : Fin 3, quadLocalToGlobal j r = k.succ.castSucc
  · obtain ⟨r, hr⟩ := hk
    exact ⟨quadLagrangeShapeDeriv (y j.castSucc) (c j) (y j.succ) r,
      continuous_quadLagrangeShapeDeriv _ _ _ r, fun t ht ↦ by
        have hd := hasDerivAt_globalQuadBasis_of_mem_Ioo hy.strictMono hc j r ht
        rw [hr] at hd; exact hd⟩
  · push Not at hk
    exact ⟨fun _ ↦ 0, continuous_const, fun _ ht ↦
      hasDerivAt_globalQuadBasis_zero_of_mem_Ioo hy.strictMono hc hk ht⟩
theorem isInH1ZeroInterval_globalQuadInteriorExpansion
    (hy : Order.IsStrictIntervalSubdivision y a b) (hc : IsInteriorNodeFamily y c)
    (u : Fin (2 * N + 1) → ℂ) :
    TauCeti.IsInH1ZeroInterval a b (globalQuadInteriorExpansion y c u) := by
  rw [show globalQuadInteriorExpansion y c u =
      ∑ k, u k • fun t ↦ (globalQuadInteriorBasis y c k t : ℂ) from
      funext fun t ↦ by simp [globalQuadInteriorExpansion_apply],
    ← TauCeti.mem_h1ZeroIntervalSubmodule_iff]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (TauCeti.mem_h1ZeroIntervalSubmodule_iff.mpr
      (isInH1ZeroInterval_globalQuadInteriorBasis hy hc k))
theorem p2ZeroSubmodule_le_h1ZeroIntervalSubmodule (hy : Order.IsStrictIntervalSubdivision y a b)
    (hc : IsInteriorNodeFamily y c) :
    p2ZeroSubmodule y c ≤ TauCeti.h1ZeroIntervalSubmodule a b := fun _ hv ↦ by
  obtain ⟨u, rfl⟩ := mem_p2ZeroSubmodule_iff_exists_expansion.mp hv
  exact TauCeti.mem_h1ZeroIntervalSubmodule_iff.mpr
    (isInH1ZeroInterval_globalQuadInteriorExpansion hy hc u)

end GlobalP2

/-! ### 4. Global Real Mass and Stiffness Matrices -/

section GlobalMatrices

variable {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ} {c : Fin (N + 1) → ℝ}

private lemma interior_embed_injective :
    Function.Injective (fun k : Fin (2 * N + 1) ↦ k.succ.castSucc) :=
  fun _ _ h ↦ Fin.succ_injective _ (Fin.castSucc_injective _ h)

private lemma quadZeroPad_out (u : Fin (2 * N + 1) → ℝ) (g : Fin (2 * N + 3))
    (hg : ∀ k : Fin (2 * N + 1), k.succ.castSucc ≠ g) : quadZeroPad u g = 0 := by
  by_cases h0 : g = 0; · subst h0; exact quadZeroPad_zero u
  · by_cases hl : g = Fin.last (2 * N + 2); · subst hl; exact quadZeroPad_last u
    · exfalso; have h1 : 1 ≤ g.val := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have h2 : g.val ≤ 2 * N + 1 := by
        have := g.isLt; have : g.val ≠ 2 * N + 2 := fun h ↦ hl (Fin.ext h); omega
      exact hg ⟨g.val - 1, by omega⟩ (Fin.ext (by simp; omega))

/-- Global real `P¹` mass matrix `M_{i, j} = ∫_{y₀}^{y_{N+1}} φ_i(t) φ_j(t) dt`. -/
def p1MassMatrix (y : Fin (N + 2) → ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in y 0..y (Fin.last (N + 1)), FreeKnotSpline.hatBasis y i t * FreeKnotSpline.hatBasis y j t
theorem p1MassMatrix_def (y) : p1MassMatrix y = Matrix.of fun i j ↦
    ∫ t in y 0..y (Fin.last (N + 1)),
      FreeKnotSpline.hatBasis y i t * FreeKnotSpline.hatBasis y j t := by rfl
@[simp, grind =] theorem p1MassMatrix_apply (y) (i j : Fin (N + 2)) : p1MassMatrix y i j =
    ∫ t in y 0..y (Fin.last (N + 1)),
      FreeKnotSpline.hatBasis y i t * FreeKnotSpline.hatBasis y j t := by rfl
theorem p1MassMatrix_apply_eq_integral (hy : Order.IsStrictIntervalSubdivision y a b) (i j) :
    p1MassMatrix y i j =
      ∫ t in a..b, FreeKnotSpline.hatBasis y i t * FreeKnotSpline.hatBasis y j t := by
  rw [p1MassMatrix_apply, hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]
theorem p1MassMatrix_eq_sum_elem (hy : StrictMono y) (i j : Fin (N + 2)) :
    p1MassMatrix y i j = ∑ e : Fin (N + 1), ∑ r : Fin 2, ∑ s : Fin 2,
      if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
        elementP1MassMatrix (y e.castSucc) (y e.succ) r s else 0 :=
  global_gram_assembly hy (FreeKnotSpline.hatBasis y) id p1LocalToGlobal p1LocalToGlobal_injective
    (fun e r ↦ linearLagrangeShape (y e.castSucc) (y e.succ) r)
    (fun e r ↦ continuous_linearLagrangeShape (y e.castSucc) (y e.succ) r)
    (fun e ↦ elementP1MassMatrix (y e.castSucc) (y e.succ))
    (fun e r s ↦ elementP1MassMatrix_apply (y e.castSucc) (y e.succ) r s)
    (fun e _ r hr _ ht ↦ by
      dsimp [id] at hr; rw [← hr]
      exact hatBasis_eq_linearLagrangeShape hy e r (Ioo_subset_Icc_self ht))
    (fun e _ hne _ ht ↦ FreeKnotSpline.hatBasis_eq_zero_of_mem_Icc_of_ne hy
      (Ne.symm (hne 0)) (Ne.symm (hne 1)) (Ioo_subset_Icc_self ht)) i j
theorem p1MassMatrix_isSymm (y : Fin (N + 2) → ℝ) : (p1MassMatrix y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, p1MassMatrix_apply, mul_comm]
theorem dotProduct_p1MassMatrix_mulVec_eq_sum_elem (hy : StrictMono y) (v : Fin (N + 2) → ℝ) :
    v ⬝ᵥ (p1MassMatrix y *ᵥ v) = ∑ e : Fin (N + 1), (fun m : Fin 2 ↦ v (p1LocalToGlobal e m)) ⬝ᵥ
      (elementP1MassMatrix (y e.castSucc) (y e.succ) *ᵥ fun m : Fin 2 ↦ v (p1LocalToGlobal e m)) :=
  dotProduct_assembled_mulVec Function.injective_id (p1MassMatrix_eq_sum_elem hy)
    id (fun _ _ ↦ rfl) (fun _ g h ↦ absurd rfl (h g)) v
theorem posDef_p1MassMatrix (hy : StrictMono y) : (p1MassMatrix y).PosDef :=
  posDef_of_elem_posDef (p1MassMatrix_isSymm y) (dotProduct_p1MassMatrix_mulVec_eq_sum_elem hy)
    (fun e ↦ posDef_elementP1MassMatrix (hy e.castSucc_lt_succ)) fun v hv ↦ by
      have hex : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i, hi⟩ := hex; by_cases hl : i = Fin.last (N + 1)
      · exact ⟨Fin.last N, 1, by simpa [hl] using hi⟩
      · have : i.val ≠ N + 1 := fun h ↦ hl (Fin.ext h)
        exact ⟨⟨i.val, by omega⟩, 0, by simpa [Fin.ext rfl] using hi⟩

/-- Global real `P¹` stiffness matrix `K_{i, j} = ∫_{y₀}^{y_{N+1}} φ'_i(t) φ'_j(t) dt`. -/
def p1StiffnessMatrix (y : Fin (N + 2) → ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of fun i j ↦ ∫ t in y 0..y (Fin.last (N + 1)),
    deriv (FreeKnotSpline.hatBasis y i) t * deriv (FreeKnotSpline.hatBasis y j) t
theorem p1StiffnessMatrix_def (y) : p1StiffnessMatrix y = Matrix.of fun i j ↦
    ∫ t in y 0..y (Fin.last (N + 1)),
      deriv (FreeKnotSpline.hatBasis y i) t * deriv (FreeKnotSpline.hatBasis y j) t := by rfl
@[simp, grind =] theorem p1StiffnessMatrix_apply (y) (i j : Fin (N + 2)) :
    p1StiffnessMatrix y i j = ∫ t in y 0..y (Fin.last (N + 1)),
      deriv (FreeKnotSpline.hatBasis y i) t * deriv (FreeKnotSpline.hatBasis y j) t := by rfl
theorem p1StiffnessMatrix_apply_eq_integral (hy : Order.IsStrictIntervalSubdivision y a b) (i j) :
    p1StiffnessMatrix y i j = ∫ t in a..b,
      deriv (FreeKnotSpline.hatBasis y i) t * deriv (FreeKnotSpline.hatBasis y j) t := by
  rw [p1StiffnessMatrix_apply, hy.isIntervalSubdivision.apply_zero,
    hy.isIntervalSubdivision.apply_last]
theorem p1StiffnessMatrix_eq_sum_elem (hy : StrictMono y) (i j : Fin (N + 2)) :
    p1StiffnessMatrix y i j = ∑ e : Fin (N + 1), ∑ r : Fin 2, ∑ s : Fin 2,
      if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
        elementP1StiffnessMatrix (y e.castSucc) (y e.succ) r s else 0 :=
  global_gram_assembly hy (fun idx ↦ deriv (FreeKnotSpline.hatBasis y idx)) id p1LocalToGlobal
    p1LocalToGlobal_injective (fun e r _ ↦ linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) r)
    (fun _ _ ↦ continuous_const) (fun e ↦ elementP1StiffnessMatrix (y e.castSucc) (y e.succ))
    (fun e r s ↦ elementP1StiffnessMatrix_apply (y e.castSucc) (y e.succ) r s)
    (fun e _ r hr _ ht ↦ by
      dsimp [id] at hr; rw [← hr]
      have hd := (hasDerivAt_hatBasis_of_mem_Ioo hy (p1LocalToGlobal e r) ht).deriv
      fin_cases r; · simpa [p1LocalToGlobal_zero] using hd
      · simpa [p1LocalToGlobal_one, Fin.castSucc_lt_succ.ne'] using hd)
    (fun e idx hne _ ht ↦ by
      have h0 : idx ≠ e.castSucc := Ne.symm (hne 0); have h1 : idx ≠ e.succ := Ne.symm (hne 1)
      simpa [h0, h1] using (hasDerivAt_hatBasis_of_mem_Ioo hy idx ht).deriv) i j
theorem p1StiffnessMatrix_isSymm (y : Fin (N + 2) → ℝ) : (p1StiffnessMatrix y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, p1StiffnessMatrix_apply, mul_comm]
theorem dotProduct_p1StiffnessMatrix_mulVec_eq_sum_elem (hy : StrictMono y) (v : Fin (N + 2) → ℝ) :
    v ⬝ᵥ (p1StiffnessMatrix y *ᵥ v) = ∑ e : Fin (N + 1),
      (fun m : Fin 2 ↦ v (p1LocalToGlobal e m)) ⬝ᵥ
        (elementP1StiffnessMatrix (y e.castSucc) (y e.succ) *ᵥ
          fun m : Fin 2 ↦ v (p1LocalToGlobal e m)) :=
  dotProduct_assembled_mulVec Function.injective_id (p1StiffnessMatrix_eq_sum_elem hy)
    id (fun _ _ ↦ rfl) (fun _ g h ↦ absurd rfl (h g)) v
theorem posSemidef_p1StiffnessMatrix (hy : StrictMono y) : (p1StiffnessMatrix y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨p1StiffnessMatrix_isSymm y, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_p1StiffnessMatrix_mulVec_eq_sum_elem hy v]
  exact Finset.sum_nonneg fun e _ ↦ by
    rw [dotProduct_elementP1StiffnessMatrix_mulVec (hy e.castSucc_lt_succ).ne]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (hy e.castSucc_lt_succ)).le) (sq_nonneg _)
theorem p1StiffnessMatrix_mulVec_one (hy : StrictMono y) :
    p1StiffnessMatrix y *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, p1StiffnessMatrix_eq_sum_elem hy]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : p1LocalToGlobal e r = i
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ ↦ show (∑ j,
        if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
          elementP1StiffnessMatrix (y e.castSucc) (y e.succ) r s else 0) =
        elementP1StiffnessMatrix (y e.castSucc) (y e.succ) r s from by
      rw [Finset.sum_eq_single (p1LocalToGlobal e s)]
      · simp [hr]
      · exact fun j _ hne ↦ ite_eq_right fun h ↦ hne h.2.symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h]
    have h0 := congr_fun (elementP1StiffnessMatrix_mulVec_one (y e.castSucc) (y e.succ)) r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, Pi.zero_apply] at h0
    rw [Fin.sum_univ_two]; exact h0
  · exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr]
theorem dotProduct_p1StiffnessMatrix_mulVec_eq_zero_iff (hy : StrictMono y) (v : Fin (N + 2) → ℝ) :
    v ⬝ᵥ (p1StiffnessMatrix y *ᵥ v) = 0 ↔ ∀ i : Fin (N + 2), v i = v 0 := by
  rw [dotProduct_p1StiffnessMatrix_mulVec_eq_sum_elem hy v]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
    rw [dotProduct_elementP1StiffnessMatrix_mulVec (hy e.castSucc_lt_succ).ne]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (hy e.castSucc_lt_succ)).le) (sq_nonneg _)]
  refine ⟨fun h ↦ fin_chain_const fun e ↦ ?_, fun h e _ ↦ ?_⟩
  · have he := h e (Finset.mem_univ e)
    rw [dotProduct_elementP1StiffnessMatrix_mulVec (hy e.castSucc_lt_succ).ne] at he
    have hsub := sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left
      (inv_ne_zero (sub_ne_zero.mpr (hy e.castSucc_lt_succ).ne')))
    simp only [p1LocalToGlobal_zero, p1LocalToGlobal_one] at hsub; linarith
  · rw [dotProduct_elementP1StiffnessMatrix_mulVec (hy e.castSucc_lt_succ).ne]
    simp [h e.castSucc, h e.succ]

/-- Global real `P²₀` mass matrix `M_{k, l} = ∫_{y₀}^{y_{N+1}} ψ_k(t) ψ_l(t) dt`. -/
def p2ZeroMassMatrix (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun k l ↦ ∫ t in y 0..y (Fin.last (N + 1)),
    globalQuadInteriorBasis y c k t * globalQuadInteriorBasis y c l t
theorem p2ZeroMassMatrix_def (y c) : p2ZeroMassMatrix y c = Matrix.of fun k l ↦
    ∫ t in y 0..y (Fin.last (N + 1)),
      globalQuadInteriorBasis y c k t * globalQuadInteriorBasis y c l t := by rfl
@[simp, grind =] theorem p2ZeroMassMatrix_apply (y c) (k l : Fin (2 * N + 1)) :
    p2ZeroMassMatrix y c k l = ∫ t in y 0..y (Fin.last (N + 1)),
      globalQuadInteriorBasis y c k t * globalQuadInteriorBasis y c l t := by rfl
theorem p2ZeroMassMatrix_apply_eq_integral (hy : Order.IsStrictIntervalSubdivision y a b) (k l) :
    p2ZeroMassMatrix y c k l =
      ∫ t in a..b, globalQuadInteriorBasis y c k t * globalQuadInteriorBasis y c l t := by
  rw [p2ZeroMassMatrix_apply, hy.isIntervalSubdivision.apply_zero,
    hy.isIntervalSubdivision.apply_last]
theorem p2ZeroMassMatrix_eq_sum_elem (hy : StrictMono y) (hc : IsInteriorNodeFamily y c) (k l) :
    p2ZeroMassMatrix y c k l = ∑ e : Fin (N + 1), ∑ r : Fin 3, ∑ s : Fin 3,
      if quadLocalToGlobal e r = k.succ.castSucc ∧ quadLocalToGlobal e s = l.succ.castSucc then
        elementP2MassMatrix (y e.castSucc) (c e) (y e.succ) r s else 0 :=
  global_gram_assembly hy (globalQuadInteriorBasis y c) (fun k : Fin (2 * N + 1) ↦ k.succ.castSucc)
    quadLocalToGlobal quadLocalToGlobal_injective
    (fun e r ↦ quadLagrangeShape (y e.castSucc) (c e) (y e.succ) r)
    (fun e r ↦ continuous_quadLagrangeShape (y e.castSucc) (c e) (y e.succ) r)
    (fun e ↦ elementP2MassMatrix (y e.castSucc) (c e) (y e.succ))
    (fun e r s ↦ elementP2MassMatrix_apply (y e.castSucc) (c e) (y e.succ) r s)
    (fun e _ r hr _ ht ↦ by
      rw [globalQuadInteriorBasis_apply, ← hr]
      exact globalQuadBasis_eq_quadLagrangeShape hy hc e r (Ioo_subset_Icc_self ht))
    (fun e _ hne _ ht ↦ by
      rw [globalQuadInteriorBasis_apply]
      exact globalQuadBasis_eq_zero_of_ne_nodes hy hc hne (Ioo_subset_Icc_self ht)) k l
theorem p2ZeroMassMatrix_isSymm (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) :
    (p2ZeroMassMatrix y c).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, p2ZeroMassMatrix_apply, mul_comm]
theorem dotProduct_p2ZeroMassMatrix_mulVec_eq_sum_elem (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (u : Fin (2 * N + 1) → ℝ) :
    u ⬝ᵥ (p2ZeroMassMatrix y c *ᵥ u) = ∑ e : Fin (N + 1),
      (fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r)) ⬝ᵥ
        (elementP2MassMatrix (y e.castSucc) (c e) (y e.succ) *ᵥ
          fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r)) :=
  dotProduct_assembled_mulVec interior_embed_injective (p2ZeroMassMatrix_eq_sum_elem hy hc)
    quadZeroPad (fun v k ↦ by rw [Fin.castSucc_succ, quadZeroPad_interior]) quadZeroPad_out u
theorem posDef_p2ZeroMassMatrix (hy : StrictMono y) (hc : IsInteriorNodeFamily y c) :
    (p2ZeroMassMatrix y c).PosDef :=
  posDef_of_elem_posDef (p2ZeroMassMatrix_isSymm y c)
    (dotProduct_p2ZeroMassMatrix_mulVec_eq_sum_elem hy hc)
    (fun e ↦ posDef_elementP2MassMatrix (hc e).1 (hc e).2) fun u hu ↦ by
      have hex : ∃ k, u k ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨k, hk⟩ := hex
      let e : Fin (N + 1) := ⟨(k.val + 1) / 2, by omega⟩
      let r : Fin 3 := ⟨(k.val + 1) % 2, by omega⟩
      have hl : quadLocalToGlobal e r = k.castSucc.succ := Fin.ext (by simp [e, r]; omega)
      exact ⟨e, r, by rw [hl, quadZeroPad_interior]; exact hk⟩

/-- Global real `P²₀` stiffness matrix `K_{k, l} = ∫_{y₀}^{y_{N+1}} ψ'_k(t) ψ'_l(t) dt`. -/
def p2ZeroStiffnessMatrix (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun k l ↦ ∫ t in y 0..y (Fin.last (N + 1)),
    deriv (globalQuadInteriorBasis y c k) t * deriv (globalQuadInteriorBasis y c l) t
theorem p2ZeroStiffnessMatrix_def (y c) : p2ZeroStiffnessMatrix y c = Matrix.of fun k l ↦
    ∫ t in y 0..y (Fin.last (N + 1)),
      deriv (globalQuadInteriorBasis y c k) t * deriv (globalQuadInteriorBasis y c l) t := by rfl
@[simp, grind =] theorem p2ZeroStiffnessMatrix_apply (y c) (k l : Fin (2 * N + 1)) :
    p2ZeroStiffnessMatrix y c k l = ∫ t in y 0..y (Fin.last (N + 1)),
      deriv (globalQuadInteriorBasis y c k) t * deriv (globalQuadInteriorBasis y c l) t := by rfl
theorem p2ZeroStiffnessMatrix_apply_eq_integral
    (hy : Order.IsStrictIntervalSubdivision y a b) (k l) :
    p2ZeroStiffnessMatrix y c k l = ∫ t in a..b,
      deriv (globalQuadInteriorBasis y c k) t * deriv (globalQuadInteriorBasis y c l) t := by
  rw [p2ZeroStiffnessMatrix_apply, hy.isIntervalSubdivision.apply_zero,
    hy.isIntervalSubdivision.apply_last]
theorem p2ZeroStiffnessMatrix_eq_sum_elem (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (k l) :
    p2ZeroStiffnessMatrix y c k l = ∑ e : Fin (N + 1), ∑ r : Fin 3, ∑ s : Fin 3,
      if quadLocalToGlobal e r = k.succ.castSucc ∧ quadLocalToGlobal e s = l.succ.castSucc then
        elementP2StiffnessMatrix (y e.castSucc) (c e) (y e.succ) r s else 0 :=
  global_gram_assembly hy (fun k ↦ deriv (globalQuadInteriorBasis y c k))
    (fun k : Fin (2 * N + 1) ↦ k.succ.castSucc) quadLocalToGlobal quadLocalToGlobal_injective
    (fun e r ↦ quadLagrangeShapeDeriv (y e.castSucc) (c e) (y e.succ) r)
    (fun e r ↦ continuous_quadLagrangeShapeDeriv (y e.castSucc) (c e) (y e.succ) r)
    (fun e ↦ elementP2StiffnessMatrix (y e.castSucc) (c e) (y e.succ))
    (fun e r s ↦ elementP2StiffnessMatrix_apply (y e.castSucc) (c e) (y e.succ) r s)
    (fun e idx r hr t ht ↦ by
      have hd := (hasDerivAt_globalQuadBasis_of_mem_Ioo hy hc e r ht).deriv
      change deriv (globalQuadBasis y c idx.succ.castSucc) t = _; rw [← hr]; exact hd)
    (fun e idx hne t ht ↦ by
      change deriv (globalQuadBasis y c idx.succ.castSucc) t = 0
      exact (hasDerivAt_globalQuadBasis_zero_of_mem_Ioo hy hc hne ht).deriv) k l
theorem p2ZeroStiffnessMatrix_isSymm (y : Fin (N + 2) → ℝ) (c : Fin (N + 1) → ℝ) :
    (p2ZeroStiffnessMatrix y c).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, p2ZeroStiffnessMatrix_apply, mul_comm]
theorem dotProduct_p2ZeroStiffnessMatrix_mulVec_eq_sum_elem (hy : StrictMono y)
    (hc : IsInteriorNodeFamily y c) (u : Fin (2 * N + 1) → ℝ) :
    u ⬝ᵥ (p2ZeroStiffnessMatrix y c *ᵥ u) = ∑ e : Fin (N + 1),
      (fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r)) ⬝ᵥ
        (elementP2StiffnessMatrix (y e.castSucc) (c e) (y e.succ) *ᵥ
          fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r)) :=
  dotProduct_assembled_mulVec interior_embed_injective (p2ZeroStiffnessMatrix_eq_sum_elem hy hc)
    quadZeroPad (fun v k ↦ by rw [Fin.castSucc_succ, quadZeroPad_interior]) quadZeroPad_out u
theorem posDef_p2ZeroStiffnessMatrix (hy : StrictMono y) (hc : IsInteriorNodeFamily y c) :
    (p2ZeroStiffnessMatrix y c).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨p2ZeroStiffnessMatrix_isSymm y c, fun u hu ↦ ?_⟩
  rw [star_trivial, dotProduct_p2ZeroStiffnessMatrix_mulVec_eq_sum_elem hy hc u]
  have hnn : ∀ e ∈ (Finset.univ : Finset (Fin (N + 1))),
      0 ≤ (fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r)) ⬝ᵥ
        (elementP2StiffnessMatrix (y e.castSucc) (c e) (y e.succ) *ᵥ
          fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r)) := fun e _ ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_elementP2StiffnessMatrix (hc e).1 (hc e).2)).2
        (fun r : Fin 3 ↦ quadZeroPad u (quadLocalToGlobal e r))
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun hzero ↦ hu ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero.symm
  have hstep : ∀ m : Fin (2 * N + 2), quadZeroPad u m.castSucc = quadZeroPad u m.succ := fun m ↦ by
    let e : Fin (N + 1) := ⟨m.val / 2, by omega⟩
    have he := (dotProduct_elementP2StiffnessMatrix_mulVec_eq_zero_iff (hc e).1 (hc e).2
      (fun r ↦ quadZeroPad u (quadLocalToGlobal e r))).mp (hall e (Finset.mem_univ e))
    by_cases hpar : m.val % 2 = 0
    · simpa [show quadLocalToGlobal e 0 = m.castSucc from Fin.ext (by simp [e]; omega),
        show quadLocalToGlobal e 1 = m.succ from Fin.ext (by simp [e]; omega)] using he.1
    · simpa [show quadLocalToGlobal e 1 = m.castSucc from Fin.ext (by simp [e]; omega),
        show quadLocalToGlobal e 2 = m.succ from Fin.ext (by simp [e]; omega)] using he.2
  ext k; rw [Pi.zero_apply, ← quadZeroPad_interior u k, fin_chain_const hstep k.castSucc.succ,
    quadZeroPad_zero]

end GlobalMatrices

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

private lemma isStrictIntervalSubdivision_unitP1 :
    Order.IsStrictIntervalSubdivision (![(0 : ℝ), 1]) 0 1 := by
  rw [show (![(0 : ℝ), 1]) = fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1 from
    funext fun i ↦ by fin_cases i <;> rfl]
  exact Order.isStrictIntervalSubdivision_two_iff.mpr zero_lt_one

private lemma isInteriorNodeFamily_unitMidpoint :
    IsInteriorNodeFamily (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)]) := fun j ↦ by fin_cases j; norm_num

-- Endpoint node fails `IsInteriorNodeFamily`.
example : ¬ IsInteriorNodeFamily (![(0 : ℝ), 1]) (![(0 : ℝ)]) := fun h ↦ by
  have h0 := (h 0).1; norm_num at h0

-- Single-element `[0, 1]` `P¹` mass matrix.
example : p1MassMatrix (![(0 : ℝ), 1]) = Matrix.of ![![1 / 3, 1 / 6], ![1 / 6, 1 / 3]] := by
  ext i j
  rw [p1MassMatrix_eq_sum_elem isStrictIntervalSubdivision_unitP1.strictMono i j, Fin.sum_univ_one]
  change (∑ r : Fin 2, ∑ s : Fin 2,
    if p1LocalToGlobal (0 : Fin 1) r = i ∧ p1LocalToGlobal (0 : Fin 1) s = j then
      elementP1MassMatrix (0 : ℝ) 1 r s else 0) = _
  rw [elementP1MassMatrix_eq (zero_ne_one' ℝ)]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

-- Single-element `[0, 1]` `P¹` stiffness matrix.
example : p1StiffnessMatrix (![(0 : ℝ), 1]) = Matrix.of ![![1, -1], ![-1, 1]] := by
  ext i j
  rw [p1StiffnessMatrix_eq_sum_elem isStrictIntervalSubdivision_unitP1.strictMono i j,
    Fin.sum_univ_one]
  change (∑ r : Fin 2, ∑ s : Fin 2,
    if p1LocalToGlobal (0 : Fin 1) r = i ∧ p1LocalToGlobal (0 : Fin 1) s = j then
      elementP1StiffnessMatrix (0 : ℝ) 1 r s else 0) = _
  rw [elementP1StiffnessMatrix_eq (zero_ne_one' ℝ)]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

-- Single-element `[0, 1]` `P²₀` mass matrix at midpoint `c = 1 / 2`.
example : p2ZeroMassMatrix (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)]) = Matrix.of ![![(8 / 15 : ℝ)]] := by
  ext k l; fin_cases k; fin_cases l
  change p2ZeroMassMatrix (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)]) 0 0 = 8 / 15
  rw [p2ZeroMassMatrix_eq_sum_elem isStrictIntervalSubdivision_unitP1.strictMono
    isInteriorNodeFamily_unitMidpoint 0 0, Fin.sum_univ_one]
  change (∑ r : Fin 3, ∑ s : Fin 3,
    if quadLocalToGlobal (0 : Fin 1) r = (0 : Fin 1).succ.castSucc ∧
      quadLocalToGlobal (0 : Fin 1) s = (0 : Fin 1).succ.castSucc then
      elementP2MassMatrix (0 : ℝ) (1 / 2) 1 r s else 0) = 8 / 15
  have hM := elementP2MassMatrix_midpoint_eq (zero_ne_one' ℝ)
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num] at hM
  rw [hM]; simp [Fin.sum_univ_three, quadLocalToGlobal_def]; norm_num

-- Single-element `[0, 1]` `P²₀` stiffness matrix at midpoint `c = 1 / 2`.
example :
    p2ZeroStiffnessMatrix (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)]) = Matrix.of ![![(16 / 3 : ℝ)]] := by
  ext k l; fin_cases k; fin_cases l
  change p2ZeroStiffnessMatrix (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)]) 0 0 = 16 / 3
  rw [p2ZeroStiffnessMatrix_eq_sum_elem isStrictIntervalSubdivision_unitP1.strictMono
    isInteriorNodeFamily_unitMidpoint 0 0, Fin.sum_univ_one]
  change (∑ r : Fin 3, ∑ s : Fin 3,
    if quadLocalToGlobal (0 : Fin 1) r = (0 : Fin 1).succ.castSucc ∧
      quadLocalToGlobal (0 : Fin 1) s = (0 : Fin 1).succ.castSucc then
      elementP2StiffnessMatrix (0 : ℝ) (1 / 2) 1 r s else 0) = 16 / 3
  have hK := elementP2StiffnessMatrix_midpoint_eq (zero_ne_one' ℝ)
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num] at hK
  rw [hK]; simp [Fin.sum_univ_three, quadLocalToGlobal_def]; norm_num

-- Combined single-element `[0, 1]` non-vacuity and sharpness witness.
example :
    (p1MassMatrix (![(0 : ℝ), 1])).PosDef ∧ (p1StiffnessMatrix (![(0 : ℝ), 1])).PosSemidef ∧
      p1StiffnessMatrix (![(0 : ℝ), 1]) *ᵥ ![1, 1] = 0 ∧
      ¬ (p1StiffnessMatrix (![(0 : ℝ), 1])).PosDef ∧
      (p2ZeroMassMatrix (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)])).PosDef ∧
      (p2ZeroStiffnessMatrix (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)])).PosDef ∧
      p2ZeroSubmodule (![(0 : ℝ), 1]) (![(1 / 2 : ℝ)]) =
        p2ZeroSubmodule (![(0 : ℝ), 1]) (![(1 / 3 : ℝ)]) := by
  have hy := isStrictIntervalSubdivision_unitP1; have hc := isInteriorNodeFamily_unitMidpoint
  have hc3 : IsInteriorNodeFamily (![(0 : ℝ), 1]) (![(1 / 3 : ℝ)]) := fun j ↦ by
    fin_cases j; norm_num
  have h1 : (![(1 : ℝ), 1]) = fun _ ↦ (1 : ℝ) := by ext i; fin_cases i <;> rfl
  refine ⟨posDef_p1MassMatrix hy.strictMono, posSemidef_p1StiffnessMatrix hy.strictMono,
    by rw [h1]; exact p1StiffnessMatrix_mulVec_one hy.strictMono, fun hpd ↦ ?_,
    posDef_p2ZeroMassMatrix hy.strictMono hc, posDef_p2ZeroStiffnessMatrix hy.strictMono hc,
    p2ZeroSubmodule_eq_of_isInteriorNodeFamily hy hc hc3⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2
    (show (![(1 : ℝ), 1]) ≠ 0 from fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
  rw [h1, p1StiffnessMatrix_mulVec_one hy.strictMono, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end PaperLib.FiniteElement

end
