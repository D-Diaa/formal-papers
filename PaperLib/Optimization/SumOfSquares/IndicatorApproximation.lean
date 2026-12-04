module

public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.SumOfSquares.GramMatrix
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Polynomial and Sum-of-Squares Upper-Indicator Approximation

Multivariate polynomial and Putinar sum-of-squares (SOS) upper-indicator approximation over compact
subsets of `Fin n → ℝ`: upper-indicator feasible sets and convexity, semialgebraic frontier nullity,
existence and unconditional $L^1(B, \mathrm{vol})$ convergence of degree-$d$ optimal approximants,
bounded-density expectation convergence, the Putinar SOS hierarchy on `[-1, 1]^n`, and affine
pushforward bounded-density transfer lemmas.

## Main declarations

- `IsUpperIndicatorPoly`, `upperIndicatorPolySet`, `convex_upperIndicatorPolySet`.
- `volume_frontier_basicClosedSet_of_finite`, `volume_frontier_basicClosedSet_eq_zero`,
  `volume_frontier_slabSet_eq_zero`, `volume_frontier_diff_eq_zero`.
- `exists_isLeast_setIntegral_upperIndicatorPolySet`,
  `exists_strict_upperIndicatorPoly_integral_lt`, `tendsto_l1_of_isLeast_upperIndicatorPolySet`,
  `tendsto_integral_of_isLeast_upperIndicatorPolySet_of_le_smul_volume`,
  `tendsto_one_sub_integral_of_isLeast_upperIndicatorPolySet_diff`.
- `hypercubeGenerators`, `basicClosedSet_hypercubeGenerators`, `IsPutinarSOSUpperIndicator`,
  `sosUpperIndicatorMinExpectation`, `measureReal_le_sosUpperIndicatorMinExpectation`,
  `tendsto_sosUpperIndicatorMinExpectation`.
- `pushforward_add_linear_le_smul_volume`, `pushforward_pi_add_linear_le_smul_volume`,
  `pushforward_pi_eval_add_C_mul_X_last_le_smul_volume` (all in `Optimization.SumOfSquares`).
-/

public section

open MeasureTheory MvPolynomial Set Filter
open scoped Topology

namespace Optimization.SumOfSquares

/-! ### Upper-indicator polynomials and convex feasible sets -/

section UpperIndicatorPoly

variable {n : ℕ}

/-- A polynomial `p` is an *upper-indicator polynomial* for `K` on `B` if `1 ≤ eval x p` on `K`
and `0 ≤ eval x p` on `B`. -/
@[expose] def IsUpperIndicatorPoly (K B : Set (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  (∀ x ∈ K, 1 ≤ eval x p) ∧ (∀ x ∈ B, 0 ≤ eval x p)

/-- Explicit definitional formula for `IsUpperIndicatorPoly`. -/
theorem isUpperIndicatorPoly_def (K B : Set (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    IsUpperIndicatorPoly K B p = ((∀ x ∈ K, 1 ≤ eval x p) ∧ (∀ x ∈ B, 0 ≤ eval x p)) := rfl

/-- Characterization of `IsUpperIndicatorPoly`. -/
theorem isUpperIndicatorPoly_iff {K B : Set (Fin n → ℝ)}
    {p : MvPolynomial (Fin n) ℝ} :
    IsUpperIndicatorPoly K B p ↔ (∀ x ∈ K, 1 ≤ eval x p) ∧ (∀ x ∈ B, 0 ≤ eval x p) := Iff.rfl

/-- An upper-indicator polynomial for `K` on `B` evaluates to at least `1` on `K`. -/
theorem IsUpperIndicatorPoly.one_le {K B : Set (Fin n → ℝ)} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsUpperIndicatorPoly K B p) {x : Fin n → ℝ} (hx : x ∈ K) : 1 ≤ eval x p := hp.1 x hx

/-- An upper-indicator polynomial for `K` on `B` is nonnegative on `B`. -/
theorem IsUpperIndicatorPoly.nonneg {K B : Set (Fin n → ℝ)} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsUpperIndicatorPoly K B p) {x : Fin n → ℝ} (hx : x ∈ B) : 0 ≤ eval x p := hp.2 x hx

/-- The constant polynomial `1` is an upper-indicator polynomial for any `K` and `B`. -/
theorem isUpperIndicatorPoly_one (K B : Set (Fin n → ℝ)) :
    IsUpperIndicatorPoly K B (1 : MvPolynomial (Fin n) ℝ) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Every upper-indicator polynomial for `K` on `B` dominates `1_K` on `B`. -/
theorem IsUpperIndicatorPoly.indicator_le {K B : Set (Fin n → ℝ)} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsUpperIndicatorPoly K B p) {x : Fin n → ℝ} (hx : x ∈ B) :
    K.indicator (fun _ ↦ (1 : ℝ)) x ≤ eval x p := by
  by_cases hxK : x ∈ K
  · simp [indicator_of_mem hxK, hp.one_le hxK]
  · simp [indicator_of_notMem hxK, hp.nonneg hx]

/-- The set of upper-indicator polynomials for `K` on `B` of total degree at most `d`. -/
@[expose] def upperIndicatorPolySet (K B : Set (Fin n → ℝ)) (d : ℕ) :
    Set (MvPolynomial (Fin n) ℝ) :=
  {p | p.totalDegree ≤ d ∧ IsUpperIndicatorPoly K B p}

/-- Explicit definitional formula for `upperIndicatorPolySet`. -/
theorem upperIndicatorPolySet_def (K B : Set (Fin n → ℝ)) (d : ℕ) :
    upperIndicatorPolySet K B d = {p | p.totalDegree ≤ d ∧ IsUpperIndicatorPoly K B p} := rfl

@[simp, grind =] theorem mem_upperIndicatorPolySet_iff {K B : Set (Fin n → ℝ)} {d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ upperIndicatorPolySet K B d ↔ p.totalDegree ≤ d ∧ IsUpperIndicatorPoly K B p := Iff.rfl

/-- `upperIndicatorPolySet K B d` is monotone in the degree bound `d`. -/
theorem upperIndicatorPolySet_mono (K B : Set (Fin n → ℝ)) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    upperIndicatorPolySet K B d₁ ⊆ upperIndicatorPolySet K B d₂ :=
  fun _ hp ↦ ⟨hp.1.trans h, hp.2⟩

/-- The constant polynomial `1` belongs to `upperIndicatorPolySet K B d` for every `d : ℕ`. -/
theorem one_mem_upperIndicatorPolySet (K B : Set (Fin n → ℝ)) (d : ℕ) :
    (1 : MvPolynomial (Fin n) ℝ) ∈ upperIndicatorPolySet K B d :=
  ⟨by simp, isUpperIndicatorPoly_one K B⟩

/-- For every `K`, `B`, and `d`, `upperIndicatorPolySet K B d` is convex over `ℝ`. -/
theorem convex_upperIndicatorPolySet (K B : Set (Fin n → ℝ)) (d : ℕ) :
    Convex ℝ (upperIndicatorPolySet K B d) := by
  intro p hp q hq a b ha hb hab
  refine ⟨(totalDegree_add _ _).trans ((max_le_max (totalDegree_smul_le a p)
      (totalDegree_smul_le b q)).trans (max_le hp.1 hq.1)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [map_add, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, eval_C, eval_C]
    nlinarith [hp.2.one_le hx, hq.2.one_le hx]
  · rw [map_add, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, eval_C, eval_C]
    exact add_nonneg (mul_nonneg ha (hp.2.nonneg hx)) (mul_nonneg hb (hq.2.nonneg hx))

end UpperIndicatorPoly

/-! ### Semialgebraic frontier nullity -/

section FrontierNullity

variable {n ℓ : ℕ}

/-- Every basic closed semialgebraic set cut out by a finite set of polynomials in
`MvPolynomial (Fin n) ℝ` has Lebesgue-null topological frontier. -/
theorem volume_frontier_basicClosedSet_of_finite {S : Set (MvPolynomial (Fin n) ℝ)}
    (hS : S.Finite) : volume (frontier (basicClosedSet S)) = 0 := by
  set K := basicClosedSet S
  let S₀ : Set (MvPolynomial (Fin n) ℝ) := {f ∈ S | f ≠ 0}
  have hS₀_fin : S₀.Finite := hS.subset (sep_subset S _)
  have hsub : frontier K ⊆ ⋃ f ∈ S₀, {x : Fin n → ℝ | eval x f = 0} := by
    intro x hx
    rw [frontier, (isClosed_basicClosedSet S).closure_eq] at hx
    rcases hx with ⟨hxK, hxnotInt⟩
    by_contra hnone
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and] at hnone
    let U : Set (Fin n → ℝ) := ⋂ f ∈ S₀, {y : Fin n → ℝ | 0 < eval y f}
    have hU_open : IsOpen U := hS₀_fin.isOpen_biInter fun f _ ↦
      isOpen_lt continuous_const (continuous_eval f)
    have hxU : x ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq]
      exact fun f hf ↦ lt_of_le_of_ne (hxK f hf.1) (Ne.symm (hnone f hf))
    have hUK : U ⊆ K := fun y hy f hf ↦ by
      by_cases hf0 : f = 0
      · simp [hf0]
      · simp only [U, mem_iInter, mem_ofPred_eq] at hy; exact (hy f ⟨hf, hf0⟩).le
    exact hxnotInt (mem_interior.mpr ⟨U, hUK, hU_open, hxU⟩)
  exact measure_mono_null hsub <| (measure_biUnion_null_iff hS₀_fin.countable).mpr
    fun f hf ↦ volume_setOfPred_eval_eq_zero f hf.2

/-- **Semialgebraic Frontier Nullity**: for any finite family `g : Fin ℓ → MvPolynomial (Fin n) ℝ`,
`basicClosedSet (range g)` has Lebesgue-null frontier. -/
theorem volume_frontier_basicClosedSet_eq_zero (g : Fin ℓ → MvPolynomial (Fin n) ℝ) :
    volume (frontier (basicClosedSet (range g))) = 0 :=
  volume_frontier_basicClosedSet_of_finite (finite_range g)

/-- **Polynomial Slab Frontier Nullity**: for any `P : Fin ℓ → MvPolynomial (Fin n) ℝ` and bounds
`l u : Fin ℓ → ℝ`, the slab `{x | ∀ j, l j ≤ eval x (P j) ∧ eval x (P j) ≤ u j}` has Lebesgue-null
frontier. -/
theorem volume_frontier_slabSet_eq_zero (P : Fin ℓ → MvPolynomial (Fin n) ℝ) (l u : Fin ℓ → ℝ) :
    volume (frontier {x : Fin n → ℝ | ∀ j, l j ≤ eval x (P j) ∧ eval x (P j) ≤ u j}) = 0 := by
  have hEq : {x : Fin n → ℝ | ∀ j, l j ≤ eval x (P j) ∧ eval x (P j) ≤ u j} =
      basicClosedSet (range (fun j ↦ P j - C (l j)) ∪ range (fun j ↦ C (u j) - P j)) := by
    ext x
    simp only [mem_ofPred_eq, basicClosedSet_union, mem_inter_iff, mem_basicClosedSet_iff,
      mem_range, forall_exists_index, forall_apply_eq_imp_iff, map_sub, eval_C, sub_nonneg,
      ← forall_and]
  rw [hEq]
  exact volume_frontier_basicClosedSet_of_finite ((finite_range _).union (finite_range _))

/-- If both `B` and `K` have Lebesgue-null frontiers, then so does `B \ K`. -/
theorem volume_frontier_diff_eq_zero {B K : Set (Fin n → ℝ)}
    (hB : volume (frontier B) = 0) (hK : volume (frontier K) = 0) :
    volume (frontier (B \ K)) = 0 :=
  measure_mono_null (by
      rw [sdiff_eq, ← frontier_compl (s := K)]
      exact (frontier_inter_subset B Kᶜ).trans
        (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null hB hK)

end FrontierNullity

/-! ### Existence of $L^1(B, \mathrm{vol})$-optimal degree-$d$ upper-indicator polynomials -/

section ExistenceOfOptimal

variable {n : ℕ}

private noncomputable def boundedDegreePoly (d : ℕ) :
    (BoundedDegreeIndex (Fin n) d → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun c := ∑ α : BoundedDegreeIndex (Fin n) d, C (c α) * monomial α.1 1
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]

private lemma boundedDegreePoly_totalDegree_le (d : ℕ) (c : BoundedDegreeIndex (Fin n) d → ℝ) :
    (boundedDegreePoly d c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun α _ ↦ (totalDegree_mul _ _).trans <| by
    rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le α.1 1).trans α.2

private lemma boundedDegreePoly_coeff (d : ℕ) (c : BoundedDegreeIndex (Fin n) d → ℝ)
    (α : BoundedDegreeIndex (Fin n) d) : (boundedDegreePoly d c).coeff α.1 = c α := by
  classical
  simp only [boundedDegreePoly, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_C_mul,
    coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; simp only [ite_eq_right_iff]; exact fun h ↦ absurd (Subtype.ext h) hβα
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma boundedDegreePoly_surj (d : ℕ) {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ d) :
    ∃ c : BoundedDegreeIndex (Fin n) d → ℝ, boundedDegreePoly d c = p := by
  classical
  refine ⟨fun α ↦ p.coeff α.1, ?_⟩
  have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex (Fin n) d)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  symm
  calc p = ∑ s ∈ p.support, monomial s (p.coeff s) := p.as_sum
    _ = ∑ α : BoundedDegreeIndex (Fin n) d, monomial α.1 (p.coeff α.1) := by
        rw [Finset.sum_subset hsub fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero],
          Finset.sum_map]; rfl
    _ = boundedDegreePoly d (fun α ↦ p.coeff α.1) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [C_mul_monomial, mul_one]

private lemma continuous_l1Norm_boundedDegreePoly {B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (d : ℕ) :
    Continuous fun c : BoundedDegreeIndex (Fin n) d → ℝ ↦
      ∫ x in B, |eval x (boundedDegreePoly d c)| := by
  classical
  have hint : ∀ p : MvPolynomial (Fin n) ℝ, IntegrableOn (fun x ↦ eval x p) B volume := fun p ↦
    (continuous_eval p).continuousOn.integrableOn_compact hB_comp
  have hmon : ∀ α : BoundedDegreeIndex (Fin n) d,
      ∃ Mα : ℝ, 0 ≤ Mα ∧ ∀ x ∈ B, |eval x (monomial α.1 (1 : ℝ))| ≤ Mα := fun α ↦ by
    obtain ⟨Mα, hMα⟩ := (hB_comp.image ((continuous_eval (monomial α.1 (1 : ℝ))).abs)).bddAbove
    exact ⟨max Mα 0, le_max_right _ _, fun x hx ↦ (hMα ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  choose Mα hMα_nonneg hMα using hmon
  let M : ℝ := ∑ α, Mα α
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun α _ ↦ hMα_nonneg α
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal ((volume B).toReal * M))
    fun c₁ c₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (mul_nonneg ENNReal.toReal_nonneg hM_nn), Real.dist_eq, dist_eq_norm]
  have hsub : |(∫ x in B, |eval x (boundedDegreePoly d c₁)|) -
      (∫ x in B, |eval x (boundedDegreePoly d c₂)|)| ≤
      ∫ x in B, |eval x (boundedDegreePoly d (c₁ - c₂))| := by
    rw [← integral_sub (hint _).abs (hint _).abs]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      ((hint _).abs.sub (hint _).abs).abs (hint _).abs hB_comp.isClosed.measurableSet fun _ _ ↦ ?_)
    rw [map_sub, map_sub]; exact abs_abs_sub_abs_le_abs_sub _ _
  have hpt : ∀ x ∈ B, |eval x (boundedDegreePoly d (c₁ - c₂))| ≤ M * ‖c₁ - c₂‖ := fun x hx ↦ by
    rw [show eval x (boundedDegreePoly d (c₁ - c₂)) =
        ∑ α, (c₁ - c₂) α * eval x (monomial α.1 (1 : ℝ)) by simp [boundedDegreePoly],
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [abs_mul, mul_comm (Mα α)]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c₁ - c₂) α)
      (hMα α x hx) (abs_nonneg _) (norm_nonneg _)
  exact hsub.trans <| by
    simpa [setIntegral_const, smul_eq_mul, Measure.real, mul_assoc, mul_comm, mul_left_comm] using
      setIntegral_mono_on (hint _).abs (integrableOn_const hB_comp.measure_lt_top.ne)
        hB_comp.isClosed.measurableSet hpt

private lemma l1Norm_boundedDegreePoly_pos {B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hB_int : (interior B).Nonempty) (d : ℕ)
    {c : BoundedDegreeIndex (Fin n) d → ℝ} (hc : c ≠ 0) :
    0 < ∫ x in B, |eval x (boundedDegreePoly d c)| := by
  have hint : IntegrableOn (fun x ↦ |eval x (boundedDegreePoly d c)|) B volume :=
    ((continuous_eval _).continuousOn.integrableOn_compact hB_comp).abs
  refine lt_of_le_of_ne (setIntegral_nonneg hB_comp.isClosed.measurableSet fun _ _ ↦ abs_nonneg _)
    fun hzero ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint).mp hzero.symm
  have hpoly_ne : boundedDegreePoly d c ≠ 0 := fun h0 ↦ hc <| funext fun α ↦ by
    have h := boundedDegreePoly_coeff d c α; simp [h0] at h; exact h.symm
  have hnull_nz : volume (B ∩ {x : Fin n → ℝ | eval x (boundedDegreePoly d c) ≠ 0}) = 0 := by
    have hae' : volume.restrict B {x | eval x (boundedDegreePoly d c) ≠ 0} = 0 := by
      rw [EventuallyEq, ae_iff] at hae; simpa [abs_eq_zero] using hae
    have hmeas : MeasurableSet {x : Fin n → ℝ | eval x (boundedDegreePoly d c) ≠ 0} :=
      (measurableSet_setOfPred_eval_eq_zero _).compl
    rwa [Measure.restrict_apply hmeas, inter_comm] at hae'
  exact (isOpen_interior.measure_pos volume hB_int).ne' (measure_mono_null
    (fun _ hx ↦ by_cases (fun h0 ↦ Or.inl h0) (fun hne ↦ Or.inr ⟨interior_subset hx, hne⟩))
    (measure_union_null (volume_setOfPred_eval_eq_zero _ hpoly_ne) hnull_nz))

/-- **Existence of $L^1(B, \mathrm{vol})$-Optimal Degree-$d$ Upper-Indicator Polynomials**:
for any compact `B ⊆ Fin n → ℝ` with nonempty interior, any `K ⊆ Fin n → ℝ`, and any `d : ℕ`,
`q ↦ ∫ x in B, eval x q` attains its minimum on `upperIndicatorPolySet K B d`. -/
theorem exists_isLeast_setIntegral_upperIndicatorPolySet {K B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hB_int : (interior B).Nonempty) (d : ℕ) :
    ∃ p ∈ upperIndicatorPolySet K B d,
      IsLeast ((fun q ↦ ∫ x in B, eval x q) '' upperIndicatorPolySet K B d)
        (∫ x in B, eval x p) := by
  classical
  let E := BoundedDegreeIndex (Fin n) d → ℝ
  have hint : ∀ p : MvPolynomial (Fin n) ℝ, IntegrableOn (fun x ↦ eval x p) B volume := fun p ↦
    (continuous_eval p).continuousOn.integrableOn_compact hB_comp
  let I : E →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∫ x in B, eval x (boundedDegreePoly d c)
      map_add' := fun _ _ ↦ by simp only [map_add]; exact integral_add (hint _) (hint _)
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply, smul_eq_mul,
          integral_const_mul] }
  let N : E → ℝ := fun c ↦ ∫ x in B, |eval x (boundedDegreePoly d c)|
  have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨Pi.single (⟨(0 : Fin n →₀ ℕ), by simp⟩ : BoundedDegreeIndex (Fin n) d) (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right]; dsimp [E]; simp [Pi.norm_single]⟩
  obtain ⟨c_min, hc_min_mem, hc_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS_ne
    (continuous_l1Norm_boundedDegreePoly hB_comp d).continuousOn
  have hm_pos : 0 < N c_min := l1Norm_boundedDegreePoly_pos hB_comp hB_int d fun h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hc_min_mem; norm_num at hc_min_mem
  have hcoerc : ∀ c : E, N c_min * ‖c‖ ≤ N c := fun c ↦ by
    by_cases hc : c = 0
    · simp [hc, N]
    · have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hu : (‖c‖⁻¹) • c ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      have hNu : N ((‖c‖⁻¹) • c) = ‖c‖⁻¹ * N c := by
        dsimp [N]; simp only [map_smul, smul_eq_C_mul, map_mul, eval_C, abs_mul,
          abs_of_pos (inv_pos.mpr hp), integral_const_mul]
      have hle : N c_min ≤ ‖c‖⁻¹ * N c := hNu ▸ (hc_min hu)
      have := mul_le_mul_of_nonneg_left hle hp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_comm] at this
  obtain ⟨c₁, hc₁⟩ := boundedDegreePoly_surj d (p := (1 : MvPolynomial (Fin n) ℝ)) (by simp)
  let F : Set E := {c : E | IsUpperIndicatorPoly K B (boundedDegreePoly d c) ∧ I c ≤ I c₁}
  have hev : ∀ x : Fin n → ℝ, Continuous fun c : E ↦ eval x (boundedDegreePoly d c) := fun x ↦
    ((aeval x).toLinearMap.comp (boundedDegreePoly d)).continuous_of_finiteDimensional
  have hF_closed : IsClosed F := by
    have hEq : {c : E | IsUpperIndicatorPoly K B (boundedDegreePoly d c)} =
        (⋂ x ∈ K, {c : E | 1 ≤ eval x (boundedDegreePoly d c)}) ∩
          (⋂ x ∈ B, {c : E | 0 ≤ eval x (boundedDegreePoly d c)}) := by
      ext c; simp [IsUpperIndicatorPoly]
    exact (hEq ▸ (isClosed_biInter fun x _ ↦ isClosed_le continuous_const (hev x)).inter
      (isClosed_biInter fun x _ ↦ isClosed_le continuous_const (hev x))).inter
      (isClosed_le I.continuous_of_finiteDimensional continuous_const)
  have hF_sub : F ⊆ Metric.closedBall (0 : E) (I c₁ / N c_min) := fun c ⟨hcup, hcI⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hm_pos, mul_comm]
    have hNI : N c = I c := setIntegral_congr_fun hB_comp.isClosed.measurableSet fun _ hx ↦
      abs_of_nonneg (hcup.nonneg hx)
    exact (hcoerc c).trans (hNI ▸ hcI)
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) _) hF_closed hF_sub).exists_isMinOn
      ⟨c₁, hc₁.symm ▸ isUpperIndicatorPoly_one K B, le_rfl⟩
      I.continuous_of_finiteDimensional.continuousOn
  refine ⟨boundedDegreePoly d c₀, ⟨boundedDegreePoly_totalDegree_le d c₀, hc₀_mem.1⟩,
    ⟨boundedDegreePoly d c₀, ⟨boundedDegreePoly_totalDegree_le d c₀, hc₀_mem.1⟩, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨cq, rfl⟩ := boundedDegreePoly_surj d hq.1
  exact by_cases (fun hcq : I cq ≤ I c₁ ↦ hc₀_min ⟨hq.2, hcq⟩)
    (fun hcq ↦ hc₀_mem.2.trans (le_of_not_ge hcq))

end ExistenceOfOptimal

/-! ### Unconditional $L^1$ approximation and bounded-density expectation convergence -/

section Convergence

variable {n : ℕ}

/-- **Strict Polynomial Upper-Indicator Approximation**: for any compact `B ⊆ Fin n → ℝ`,
`K ⊆ B` with `volume (frontier K) = 0`, and `ε > 0`, there exists `p` with `1 < eval x p` on
`closure K`, `0 < eval x p` on `B`, and `∫ x in B, eval x p < (volume K).toReal + ε`. -/
theorem exists_strict_upperIndicatorPoly_integral_lt {K B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hKB : K ⊆ B) (hfr : volume (frontier K) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ closure K, 1 < eval x p) ∧ (∀ x ∈ B, 0 < eval x p) ∧
      ∫ x in B, eval x p < (volume K).toReal + ε := by
  have hcl_sub_B : closure K ⊆ B := closure_minimal hKB hB_comp.isClosed
  have hvol_cl : volume (closure K) = volume K :=
    le_antisymm ((measure_mono fun x hx ↦ by_cases
      (fun hxi : x ∈ interior K ↦ Or.inl (interior_subset hxi)) (fun hxi ↦ Or.inr ⟨hx, hxi⟩)).trans
      ((measure_union_le K (frontier K)).trans (by rw [hfr, add_zero])))
      (measure_mono subset_closure)
  have hvolB_lt : volume B < ⊤ := hB_comp.measure_lt_top
  have hvolK_lt : volume K < ⊤ := (measure_mono hKB).trans_lt hvolB_lt
  have hε3 : (0 : ℝ) < ε / 3 := by positivity
  obtain ⟨U, hclU, hU_open, hvolU_lt⟩ := exists_isOpen_lt_add (closure K)
    (by rw [hvol_cl]; exact hvolK_lt.ne) (ENNReal.ofReal_pos.mpr hε3).ne'
  rw [hvol_cl] at hvolU_lt
  have hvolU_top : volume U < ⊤ :=
    hvolU_lt.trans (ENNReal.add_lt_top.mpr ⟨hvolK_lt, ENNReal.ofReal_lt_top⟩)
  have hvolU_real : (volume U).toReal < (volume K).toReal + ε / 3 := by
    have h := ENNReal.toReal_strict_mono
      (ENNReal.add_lt_top.mpr ⟨hvolK_lt, ENNReal.ofReal_lt_top⟩).ne hvolU_lt
    rwa [ENNReal.toReal_add hvolK_lt.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε3.le] at h
  obtain ⟨f, hf_zero, hf_one, hf_mem⟩ := exists_continuous_zero_one_of_isClosed
    hU_open.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.mpr hclU)
  have hint_f : IntegrableOn (fun x ↦ f x) B volume :=
    f.continuous.continuousOn.integrableOn_compact hB_comp
  have hf_int_le : ∫ x in B, f x ≤ (volume U).toReal := by
    calc ∫ x in B, f x ≤ ∫ x in B, U.indicator (fun _ ↦ (1 : ℝ)) x :=
          setIntegral_mono_on hint_f
            ((integrableOn_const hvolB_lt.ne).indicator hU_open.measurableSet)
            hB_comp.isClosed.measurableSet fun x _ ↦ by
              by_cases hxU : x ∈ U
              · rw [indicator_of_mem hxU]; exact (hf_mem x).2
              · rw [indicator_of_notMem hxU]; exact le_of_eq (hf_zero hxU)
      _ = (volume (B ∩ U)).toReal := by
          rw [setIntegral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real]
      _ ≤ (volume U).toReal := ENNReal.toReal_mono hvolU_top.ne (measure_mono inter_subset_right)
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
  let evalAlgHom : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(B, ℝ) :=
    { toFun := fun q ↦ ⟨fun x : B ↦ eval x.1 q, (continuous_eval q).comp continuous_subtype_val⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
  have hsep : evalAlgHom.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
    exact ⟨fun z : B ↦ z.1 i, ⟨evalAlgHom (X i), ⟨X i, rfl⟩, by ext z; simp [evalAlgHom]⟩, hi⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    evalAlgHom.range hsep
  let fB : C(B, ℝ) := ⟨fun x : B ↦ f x.1, f.continuous.comp continuous_subtype_val⟩
  have hfB_mem : fB ∈ closure (evalAlgHom.range : Set C(B, ℝ)) :=
    show fB ∈ evalAlgHom.range.topologicalClosure by rw [hdense]; trivial
  let δ : ℝ := ε / (6 * ((volume B).toReal + 1))
  have hden : (0 : ℝ) < (volume B).toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := volume B)]
  obtain ⟨_, ⟨q, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp hfB_mem δ (by dsimp [δ]; positivity)
  have hq_approx : ∀ x ∈ B, |eval x q - f x| < δ := fun x hx ↦ by
    have hlt : dist (evalAlgHom q (⟨x, hx⟩ : B)) (fB (⟨x, hx⟩ : B)) < δ :=
      (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : B)).trans_lt (by simpa [dist_comm] using hg_dist)
    simpa [evalAlgHom, fB, Real.dist_eq] using hlt
  refine ⟨q + C (2 * δ), fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have := abs_lt.mp (hq_approx x (hcl_sub_B hx)); have hfx : f x = 1 := hf_one hx
    simp only [map_add, eval_C]; linarith
  · have := abs_lt.mp (hq_approx x hx); have hfx : 0 ≤ f x := (hf_mem x).1
    simp only [map_add, eval_C]; linarith
  · have hint_c : IntegrableOn (fun _ : Fin n → ℝ ↦ 3 * δ) B volume :=
      integrableOn_const hvolB_lt.ne
    have h3δ : 3 * δ * (volume B).toReal < ε / 2 := by
      have hmul : 3 * δ * (volume B).toReal =
          (ε / 2) * ((volume B).toReal / ((volume B).toReal + 1)) := by
        dsimp [δ]; field_simp [hden.ne']; ring
      have hfrac : (volume B).toReal / ((volume B).toReal + 1) < 1 := by
        rw [div_lt_one hden]; linarith
      nlinarith
    calc ∫ x in B, eval x (q + C (2 * δ))
        ≤ ∫ x in B, (f x + 3 * δ) := setIntegral_mono_on
            ((continuous_eval _).continuousOn.integrableOn_compact hB_comp)
            (hint_f.add hint_c) hB_comp.isClosed.measurableSet fun x hx ↦ by
              have := (abs_lt.mp (hq_approx x hx)).2; simp only [map_add, eval_C]; linarith
      _ = (∫ x in B, f x) + 3 * δ * (volume B).toReal := by
          rw [integral_add hint_f hint_c, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ < (volume K).toReal + ε := by linarith

/-- For an upper-indicator polynomial `p` of `K ⊆ B` on compact measurable `B`, the $L^1(B)$
distance to `1_K` equals `(∫ x in B, eval x p) - (volume K).toReal`. -/
theorem setIntegral_abs_sub_indicator_eq_of_isUpperIndicatorPoly {K B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hB_meas : MeasurableSet B) (hK_meas : MeasurableSet K) (hKB : K ⊆ B)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsUpperIndicatorPoly K B p) :
    ∫ x in B, |eval x p - K.indicator (fun _ ↦ (1 : ℝ)) x| =
      (∫ x in B, eval x p) - (volume K).toReal := by
  have hcongr : ∫ x in B, |eval x p - K.indicator (fun _ ↦ (1 : ℝ)) x| =
      ∫ x in B, (eval x p - K.indicator (fun _ ↦ (1 : ℝ)) x) :=
    setIntegral_congr_fun hB_meas fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr (hp.indicator_le hx))
  rw [hcongr, integral_sub ((continuous_eval p).continuousOn.integrableOn_compact hB_comp)
      ((integrableOn_const hB_comp.measure_lt_top.ne).indicator hK_meas),
    setIntegral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    inter_eq_right.mpr hKB]

private lemma integrable_eval_of_support_compact {B : Set (Fin n → ℝ)} (hB_comp : IsCompact B)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμB : μ Bᶜ = 0) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x ↦ eval x p) μ := by
  obtain ⟨M, hM⟩ := (hB_comp.image (continuous_eval p).norm).bddAbove
  refine Integrable.of_bound (continuous_eval p).aestronglyMeasurable M ?_
  filter_upwards [mem_ae_iff.mpr hμB] with x hx; exact hM ⟨x, hx, rfl⟩

/-- **Soundness of Upper-Indicator Polynomials**: for any finite measure `μ` supported on compact
`B` (`μ Bᶜ = 0`) and any upper-indicator polynomial `p` for measurable `K` on `B`,
`μ.real K ≤ ∫ x, eval x p ∂μ`. -/
theorem measureReal_le_integral_of_isUpperIndicatorPoly {K B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hK_meas : MeasurableSet K)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμB : μ Bᶜ = 0)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsUpperIndicatorPoly K B p) :
    μ.real K ≤ ∫ x, eval x p ∂μ := by
  have hle : (K.indicator (fun _ ↦ (1 : ℝ))) ≤ᵐ[μ] fun x ↦ eval x p := by
    filter_upwards [mem_ae_iff.mpr hμB] with x hx; exact hp.indicator_le hx
  calc μ.real K = ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x, eval x p ∂μ := integral_mono_ae ((integrable_const (1 : ℝ)).indicator hK_meas)
        (integrable_eval_of_support_compact hB_comp hμB p) hle

/-- **Quantitative Bounded-Density Expectation Error**: if `μ` is a finite measure supported on
compact `B` with `μ ≤ ENNReal.ofReal C • volume.restrict B` (`0 ≤ C`), then for every
upper-indicator polynomial `p` of measurable `K` on `B`, the excess expectation over `μ.real K` is
bounded by `C` times the $L^1(B, \mathrm{vol})$ error. -/
theorem integral_sub_measureReal_le_of_le_smul_volume {K B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hK_meas : MeasurableSet K)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμB : μ Bᶜ = 0)
    {C : ℝ} (hC : 0 ≤ C) (hμ_le : μ ≤ ENNReal.ofReal C • volume.restrict B)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsUpperIndicatorPoly K B p) :
    (∫ x, eval x p ∂μ) - μ.real K ≤
      C * ∫ x in B, |eval x p - K.indicator (fun _ ↦ (1 : ℝ)) x| := by
  let g : (Fin n → ℝ) → ℝ := fun x ↦ |eval x p - K.indicator (fun _ ↦ (1 : ℝ)) x|
  have hsub_eq : (∫ x, eval x p ∂μ) - μ.real K = ∫ x, g x ∂μ := by
    rw [show μ.real K = ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂μ by
          rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_one],
      ← integral_sub (integrable_eval_of_support_compact hB_comp hμB p)
        ((integrable_const (1 : ℝ)).indicator hK_meas)]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hμB] with x hx
    exact (abs_of_nonneg (sub_nonneg.mpr (hp.indicator_le hx))).symm
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp ((measurable_eval p).sub (measurable_const.indicator hK_meas))
  have hg_int : IntegrableOn g B volume :=
    (((continuous_eval p).continuousOn.integrableOn_compact hB_comp).sub
      ((integrableOn_const hB_comp.measure_lt_top.ne).indicator hK_meas)).abs
  have hlint_fin : ∫⁻ x in B, ENNReal.ofReal (g x) ≠ ⊤ := by
    have hlt := hg_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hlt
    exact hlt.ne
  rw [hsub_eq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hg_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hg_meas.aestronglyMeasurable]
  calc (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal
      ≤ (ENNReal.ofReal C * ∫⁻ x in B, ENNReal.ofReal (g x)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlint_fin)
          ((lintegral_mono' hμ_le le_rfl).trans_eq (lintegral_smul_measure _ _))
    _ = C * (∫⁻ x in B, ENNReal.ofReal (g x)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- **Unconditional $L^1(B, \mathrm{vol})$ Convergence of Optimal Upper-Indicator Polynomials**:
for compact measurable `B`, measurable `K ⊆ B` with `volume (frontier K) = 0`, any sequence of
degree-`d` $L^1(B)$-optimal upper-indicator polynomials converges to `1_K` in $L^1(B)$. -/
theorem tendsto_l1_of_isLeast_upperIndicatorPolySet {K B : Set (Fin n → ℝ)}
    (hB_comp : IsCompact B) (hB_meas : MeasurableSet B) (hK_meas : MeasurableSet K)
    (hKB : K ⊆ B) (hfr : volume (frontier K) = 0) {pSeq : ℕ → MvPolynomial (Fin n) ℝ}
    (hp : ∀ d, pSeq d ∈ upperIndicatorPolySet K B d ∧
      IsLeast ((fun q ↦ ∫ x in B, eval x q) '' upperIndicatorPolySet K B d)
        (∫ x in B, eval x (pSeq d))) :
    Tendsto (fun d ↦ ∫ x in B, |eval x (pSeq d) - K.indicator (fun _ ↦ (1 : ℝ)) x|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p₀, hp₀_K, hp₀_B, hp₀_int⟩ :=
    exists_strict_upperIndicatorPoly_integral_lt hB_comp hKB hfr hε
  refine ⟨p₀.totalDegree, fun d hd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg hB_meas fun _ _ ↦ abs_nonneg _),
    setIntegral_abs_sub_indicator_eq_of_isUpperIndicatorPoly hB_comp hB_meas hK_meas hKB
      (hp d).1.2]
  have hmin : ∫ x in B, eval x (pSeq d) ≤ ∫ x in B, eval x p₀ := (hp d).2.2
    ⟨p₀, ⟨hd, fun x hx ↦ (hp₀_K x (subset_closure hx)).le, fun x hx ↦ (hp₀_B x hx).le⟩, rfl⟩
  linarith

/-- **Bounded-Density Expectation Convergence**: if `μ` is a finite measure supported on compact
measurable `B` with `μ ≤ ENNReal.ofReal C • volume.restrict B` (`0 ≤ C`), then the expectations of
any sequence of $L^1(B)$-optimal degree-`d` upper-indicator polynomials converge to `μ.real K`. -/
theorem tendsto_integral_of_isLeast_upperIndicatorPolySet_of_le_smul_volume
    {K B : Set (Fin n → ℝ)} (hB_comp : IsCompact B) (hB_meas : MeasurableSet B)
    (hK_meas : MeasurableSet K) (hKB : K ⊆ B) (hfr : volume (frontier K) = 0)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμB : μ Bᶜ = 0)
    {C : ℝ} (hC : 0 ≤ C) (hμ_le : μ ≤ ENNReal.ofReal C • volume.restrict B)
    {pSeq : ℕ → MvPolynomial (Fin n) ℝ}
    (hp : ∀ d, pSeq d ∈ upperIndicatorPolySet K B d ∧
      IsLeast ((fun q ↦ ∫ x in B, eval x q) '' upperIndicatorPolySet K B d)
        (∫ x in B, eval x (pSeq d))) :
    Tendsto (fun d ↦ ∫ x, eval x (pSeq d) ∂μ) atTop (𝓝 (μ.real K)) := by
  have hupper : Tendsto
      (fun d ↦ μ.real K + C * ∫ x in B, |eval x (pSeq d) - K.indicator (fun _ ↦ (1 : ℝ)) x|)
      atTop (𝓝 (μ.real K)) := by
    simpa [mul_zero, add_zero] using ((tendsto_l1_of_isLeast_upperIndicatorPolySet hB_comp hB_meas
      hK_meas hKB hfr hp).const_mul C).const_add (μ.real K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun d ↦ measureReal_le_integral_of_isUpperIndicatorPoly hB_comp hK_meas hμB (hp d).1.2)
    (fun d ↦ by
      linarith [integral_sub_measureReal_le_of_le_smul_volume hB_comp hK_meas hμB hC hμ_le
        (hp d).1.2])

/-- **Complementary Lower-Bound Convergence**: for a probability measure `μ` supported on compact
measurable `B` with bounded Lebesgue density, applying $L^1(B)$-optimal degree-`d` upper-indicator
polynomials `qSeq d` to `B \ K` yields lower bounds `1 - ∫ eval x (qSeq d) ∂μ` converging to
`μ.real K`. -/
theorem tendsto_one_sub_integral_of_isLeast_upperIndicatorPolySet_diff
    {K B : Set (Fin n → ℝ)} (hB_comp : IsCompact B) (hB_meas : MeasurableSet B)
    (hK_meas : MeasurableSet K) (hKB : K ⊆ B) (hfr : volume (frontier (B \ K)) = 0)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hμB : μ Bᶜ = 0)
    {C : ℝ} (hC : 0 ≤ C) (hμ_le : μ ≤ ENNReal.ofReal C • volume.restrict B)
    {qSeq : ℕ → MvPolynomial (Fin n) ℝ}
    (hq : ∀ d, qSeq d ∈ upperIndicatorPolySet (B \ K) B d ∧
      IsLeast ((fun q ↦ ∫ x in B, eval x q) '' upperIndicatorPolySet (B \ K) B d)
        (∫ x in B, eval x (qSeq d))) :
    Tendsto (fun d ↦ 1 - ∫ x, eval x (qSeq d) ∂μ) atTop (𝓝 (μ.real K)) := by
  have ht := tendsto_integral_of_isLeast_upperIndicatorPolySet_of_le_smul_volume
    hB_comp hB_meas (hB_meas.diff hK_meas) sdiff_subset hfr hμB hC hμ_le hq
  have hμB_one : μ.real B = 1 := by
    rw [Measure.real, show μ B = μ univ by rw [← measure_add_measure_compl hB_meas, hμB, add_zero],
      measure_univ, ENNReal.toReal_one]
  rw [measureReal_sdiff hKB hK_meas, hμB_one] at ht
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

end Convergence

/-! ### Putinar SOS upper-indicator hierarchy on the unit hypercube `[-1, 1]^n` -/

section PutinarSOSHierarchy

/-- The canonical polynomial generators `1 - X i ^ 2` cutting out the unit hypercube `[-1, 1]^n`. -/
@[expose] noncomputable def hypercubeGenerators (n : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  range (fun i : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ) - X i ^ 2)

/-- Explicit definitional formula for `hypercubeGenerators`. -/
theorem hypercubeGenerators_def (n : ℕ) :
    hypercubeGenerators n = range (fun i : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ) - X i ^ 2) := rfl

@[simp, grind =] theorem mem_hypercubeGenerators_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    p ∈ hypercubeGenerators n ↔ ∃ i : Fin n, (1 : MvPolynomial (Fin n) ℝ) - X i ^ 2 = p := Iff.rfl

/-- The basic closed locus of `hypercubeGenerators n` is the closed unit hypercube `[-1, 1]^n`. -/
theorem basicClosedSet_hypercubeGenerators (n : ℕ) :
    basicClosedSet (hypercubeGenerators n) = pi univ (fun _ : Fin n ↦ Icc (-1 : ℝ) 1) := by
  ext x
  simp only [mem_basicClosedSet_iff, mem_hypercubeGenerators_iff, forall_exists_index,
    forall_apply_eq_imp_iff, map_sub, map_one, map_pow, eval_X, sub_nonneg, mem_univ_pi, mem_Icc]
  exact forall_congr' fun _ ↦ by rw [sq_le_one_iff_abs_le_one, abs_le]

/-- The basic closed locus of `hypercubeGenerators n` is compact. -/
theorem isCompact_basicClosedSet_hypercubeGenerators (n : ℕ) :
    IsCompact (basicClosedSet (hypercubeGenerators n)) := by
  rw [basicClosedSet_hypercubeGenerators]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The basic closed locus of `hypercubeGenerators n` has nonempty interior (containing `0`). -/
theorem interior_basicClosedSet_hypercubeGenerators_nonempty (n : ℕ) :
    (interior (basicClosedSet (hypercubeGenerators n))).Nonempty :=
  ⟨0, mem_interior.mpr ⟨pi univ (fun _ : Fin n ↦ Ioo (-1 : ℝ) 1),
    by rw [basicClosedSet_hypercubeGenerators]; exact pi_mono fun _ _ ↦ Ioo_subset_Icc_self,
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo, by simp⟩⟩

/-- The frontier of `basicClosedSet (hypercubeGenerators n)` is Lebesgue-null. -/
theorem volume_frontier_basicClosedSet_hypercubeGenerators (n : ℕ) :
    volume (frontier (basicClosedSet (hypercubeGenerators n))) = 0 :=
  volume_frontier_basicClosedSet_eq_zero (fun i : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ) - X i ^ 2)

/-- For any generator set `gK`, `quadraticModuleClosure (gK ∪ hypercubeGenerators n)` is
Archimedean. -/
theorem isArchimedeanQuadraticModule_union_hypercubeGenerators {n : ℕ}
    (gK : Set (MvPolynomial (Fin n) ℝ)) :
    (AddSubmonoid.quadraticModuleClosure
      (gK ∪ hypercubeGenerators n)).IsArchimedeanQuadraticModule :=
  AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, fun i ↦
      ⟨1, by
        simpa using AddSubmonoid.subset_quadraticModuleClosure
          (gK ∪ hypercubeGenerators n) (Or.inr ⟨i, rfl⟩)⟩⟩

/-- The quadratic module generated by `hypercubeGenerators n` is Archimedean. -/
theorem isArchimedeanQuadraticModule_hypercubeGenerators (n : ℕ) :
    (AddSubmonoid.quadraticModuleClosure (hypercubeGenerators n)).IsArchimedeanQuadraticModule := by
  simpa using isArchimedeanQuadraticModule_union_hypercubeGenerators (n := n) ∅

variable {n : ℕ}

/-- A polynomial `p` is a *Putinar SOS upper indicator* for `gK` on `[-1, 1]^n` if `p - 1` lies in
`quadraticModuleClosure (gK ∪ hypercubeGenerators n)` and `p` lies in
`quadraticModuleClosure (hypercubeGenerators n)`. -/
@[expose] def IsPutinarSOSUpperIndicator (gK : Set (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p - 1 ∈ AddSubmonoid.quadraticModuleClosure (gK ∪ hypercubeGenerators n) ∧
    p ∈ AddSubmonoid.quadraticModuleClosure (hypercubeGenerators n)

/-- Explicit definitional formula for `IsPutinarSOSUpperIndicator`. -/
theorem isPutinarSOSUpperIndicator_def (gK : Set (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) :
    IsPutinarSOSUpperIndicator gK p =
      (p - 1 ∈ AddSubmonoid.quadraticModuleClosure (gK ∪ hypercubeGenerators n) ∧
        p ∈ AddSubmonoid.quadraticModuleClosure (hypercubeGenerators n)) := rfl

@[simp, grind =] theorem isPutinarSOSUpperIndicator_iff {gK : Set (MvPolynomial (Fin n) ℝ)}
    {p : MvPolynomial (Fin n) ℝ} :
    IsPutinarSOSUpperIndicator gK p ↔
      p - 1 ∈ AddSubmonoid.quadraticModuleClosure (gK ∪ hypercubeGenerators n) ∧
        p ∈ AddSubmonoid.quadraticModuleClosure (hypercubeGenerators n) := Iff.rfl

/-- The constant polynomial `1` is a Putinar SOS upper indicator for any generator set `gK`. -/
theorem isPutinarSOSUpperIndicator_one (gK : Set (MvPolynomial (Fin n) ℝ)) :
    IsPutinarSOSUpperIndicator gK (1 : MvPolynomial (Fin n) ℝ) :=
  ⟨by simp, (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem⟩

/-- Every Putinar SOS upper indicator `p` for `gK` is an upper-indicator polynomial for
`basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n)` on the unit hypercube. -/
theorem IsPutinarSOSUpperIndicator.isUpperIndicatorPoly {gK : Set (MvPolynomial (Fin n) ℝ)}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsPutinarSOSUpperIndicator gK p) :
    IsUpperIndicatorPoly (basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n))
      (basicClosedSet (hypercubeGenerators n)) p :=
  ⟨fun x hx ↦ by
    have hge := (basicClosedSet_quadraticModuleClosure (gK ∪ hypercubeGenerators n) ▸
      basicClosedSet_union gK (hypercubeGenerators n) ▸ hx) (p - 1) hp.1
    rwa [map_sub, map_one, sub_nonneg] at hge,
   fun x hx ↦ (basicClosedSet_quadraticModuleClosure (hypercubeGenerators n) ▸ hx) p hp.2⟩

/-- **Putinar Sufficient Condition**: any polynomial strictly exceeding `1` on
`basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n)` and strictly positive on the unit
hypercube is a Putinar SOS upper indicator for `gK`. -/
theorem IsPutinarSOSUpperIndicator.of_forall_eval_pos {gK : Set (MvPolynomial (Fin n) ℝ)}
    {p : MvPolynomial (Fin n) ℝ}
    (hpK : ∀ x ∈ basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n), 1 < eval x p)
    (hpB : ∀ x ∈ basicClosedSet (hypercubeGenerators n), 0 < eval x p) :
    IsPutinarSOSUpperIndicator gK p :=
  ⟨mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      (isArchimedeanQuadraticModule_union_hypercubeGenerators gK) fun x hx ↦ by
        rw [basicClosedSet_quadraticModuleClosure, basicClosedSet_union] at hx
        rw [map_sub, map_one, sub_pos]; exact hpK x hx,
   mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      (isArchimedeanQuadraticModule_hypercubeGenerators n) fun x hx ↦ by
        rw [basicClosedSet_quadraticModuleClosure] at hx; exact hpB x hx⟩

/-- The degree-`d` Putinar SOS upper-indicator relaxation value: the infimum of `∫ eval x p ∂μ`
over all Putinar SOS upper indicators `p` for `gK` of total degree at most `d`. -/
@[expose] noncomputable def sosUpperIndicatorMinExpectation (μ : Measure (Fin n → ℝ))
    (gK : Set (MvPolynomial (Fin n) ℝ)) (d : ℕ) : ℝ :=
  sInf ((fun p ↦ ∫ x, eval x p ∂μ) '' {p | p.totalDegree ≤ d ∧ IsPutinarSOSUpperIndicator gK p})

/-- Explicit definitional formula for `sosUpperIndicatorMinExpectation`. -/
theorem sosUpperIndicatorMinExpectation_def (μ : Measure (Fin n → ℝ))
    (gK : Set (MvPolynomial (Fin n) ℝ)) (d : ℕ) : sosUpperIndicatorMinExpectation μ gK d =
      sInf ((fun p ↦ ∫ x, eval x p ∂μ) ''
        {p | p.totalDegree ≤ d ∧ IsPutinarSOSUpperIndicator gK p}) := rfl

private lemma sosUpperIndicator_image_nonempty (μ : Measure (Fin n → ℝ))
    (gK : Set (MvPolynomial (Fin n) ℝ)) (d : ℕ) : ((fun p ↦ ∫ x, eval x p ∂μ) ''
      {p | p.totalDegree ≤ d ∧ IsPutinarSOSUpperIndicator gK p}).Nonempty :=
  ⟨_, 1, ⟨by simp, isPutinarSOSUpperIndicator_one gK⟩, rfl⟩

private lemma measureReal_le_integral_of_isPutinarSOS {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμB : μ (basicClosedSet (hypercubeGenerators n))ᶜ = 0)
    {gK : Set (MvPolynomial (Fin n) ℝ)} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsPutinarSOSUpperIndicator gK p) :
    μ.real (basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n)) ≤ ∫ x, eval x p ∂μ :=
  measureReal_le_integral_of_isUpperIndicatorPoly (isCompact_basicClosedSet_hypercubeGenerators n)
    ((isClosed_basicClosedSet gK).inter (isClosed_basicClosedSet _)).measurableSet
    hμB hp.isUpperIndicatorPoly

private lemma sosUpperIndicator_image_bddBelow {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμB : μ (basicClosedSet (hypercubeGenerators n))ᶜ = 0)
    (gK : Set (MvPolynomial (Fin n) ℝ)) (d : ℕ) :
    BddBelow ((fun p ↦ ∫ x, eval x p ∂μ) ''
      {p | p.totalDegree ≤ d ∧ IsPutinarSOSUpperIndicator gK p}) :=
  ⟨_, by rintro _ ⟨_, ⟨_, hp⟩, rfl⟩; exact measureReal_le_integral_of_isPutinarSOS hμB hp⟩

/-- **Soundness of the Putinar SOS Upper-Indicator Hierarchy**: for any finite measure `μ`
supported on `[-1, 1]^n`, any `gK`, and any `d : ℕ`,
`μ.real (basicClosedSet gK ∩ [-1, 1]^n) ≤ sosUpperIndicatorMinExpectation μ gK d`. -/
theorem measureReal_le_sosUpperIndicatorMinExpectation {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμB : μ (basicClosedSet (hypercubeGenerators n))ᶜ = 0)
    (gK : Set (MvPolynomial (Fin n) ℝ)) (d : ℕ) :
    μ.real (basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n)) ≤
      sosUpperIndicatorMinExpectation μ gK d :=
  le_csInf (sosUpperIndicator_image_nonempty μ gK d) <| by
    rintro _ ⟨_, ⟨_, hp⟩, rfl⟩; exact measureReal_le_integral_of_isPutinarSOS hμB hp

/-- Every degree-`d` Putinar SOS upper indicator `p` upper-bounds
`sosUpperIndicatorMinExpectation μ gK d`. -/
theorem sosUpperIndicatorMinExpectation_le_of_mem {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμB : μ (basicClosedSet (hypercubeGenerators n))ᶜ = 0)
    {gK : Set (MvPolynomial (Fin n) ℝ)} {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.totalDegree ≤ d) (hp : IsPutinarSOSUpperIndicator gK p) :
    sosUpperIndicatorMinExpectation μ gK d ≤ ∫ x, eval x p ∂μ :=
  csInf_le (sosUpperIndicator_image_bddBelow hμB gK d) ⟨p, ⟨hdeg, hp⟩, rfl⟩

/-- The Putinar SOS upper-indicator hierarchy values are antitone in the degree bound `d`. -/
theorem sosUpperIndicatorMinExpectation_antitone {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμB : μ (basicClosedSet (hypercubeGenerators n))ᶜ = 0)
    (gK : Set (MvPolynomial (Fin n) ℝ)) :
    Antitone (sosUpperIndicatorMinExpectation μ gK) := fun _ _ hle ↦
  csInf_le_csInf (sosUpperIndicator_image_bddBelow hμB gK _)
    (sosUpperIndicator_image_nonempty μ gK _) <| by
      rintro _ ⟨p, ⟨hdeg, hp⟩, rfl⟩; exact ⟨p, ⟨hdeg.trans hle, hp⟩, rfl⟩

/-- **Asymptotic Exactness of the Putinar SOS Upper-Indicator Hierarchy**: for any finite measure
`μ` supported on `B = [-1, 1]^n` with `μ ≤ ENNReal.ofReal C • volume.restrict B` (`0 ≤ C`), and
any generator set `gK` whose locus `K = basicClosedSet gK ∩ B` has Lebesgue-null frontier,
`sosUpperIndicatorMinExpectation μ gK d` converges to `μ.real K` as `d → ∞`. -/
theorem tendsto_sosUpperIndicatorMinExpectation {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμB : μ (basicClosedSet (hypercubeGenerators n))ᶜ = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ_le : μ ≤ ENNReal.ofReal C • volume.restrict (basicClosedSet (hypercubeGenerators n)))
    {gK : Set (MvPolynomial (Fin n) ℝ)}
    (hfr : volume (frontier (basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n))) = 0) :
    Tendsto (sosUpperIndicatorMinExpectation μ gK) atTop
      (𝓝 (μ.real (basicClosedSet gK ∩ basicClosedSet (hypercubeGenerators n)))) := by
  set B := basicClosedSet (hypercubeGenerators n)
  set K := basicClosedSet gK ∩ B
  have hB_comp : IsCompact B := isCompact_basicClosedSet_hypercubeGenerators n
  have hK_closed : IsClosed K := (isClosed_basicClosedSet gK).inter (isClosed_basicClosedSet _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hpK, hpB, hp_int⟩ := exists_strict_upperIndicatorPoly_integral_lt hB_comp
    inter_subset_right hfr (div_pos hε (by linarith : (0 : ℝ) < C + 1))
  rw [hK_closed.closure_eq] at hpK
  have hp_sos : IsPutinarSOSUpperIndicator gK p :=
    IsPutinarSOSUpperIndicator.of_forall_eval_pos hpK hpB
  have herr : (∫ x, eval x p ∂μ) - μ.real K < ε := by
    have hbd := integral_sub_measureReal_le_of_le_smul_volume hB_comp hK_closed.measurableSet
      hμB hC hμ_le hp_sos.isUpperIndicatorPoly
    rw [setIntegral_abs_sub_indicator_eq_of_isUpperIndicatorPoly hB_comp
      hB_comp.isClosed.measurableSet hK_closed.measurableSet inter_subset_right
      hp_sos.isUpperIndicatorPoly] at hbd
    have hCε : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < C + 1)]; nlinarith
    have := mul_le_mul_of_nonneg_left (show (∫ x in B, eval x p) - (volume K).toReal ≤
      ε / (C + 1) by linarith) hC
    linarith
  refine ⟨p.totalDegree, fun d hd ↦ ?_⟩
  have hlow := measureReal_le_sosUpperIndicatorMinExpectation hμB gK d
  have hhi := sosUpperIndicatorMinExpectation_le_of_mem hμB hd hp_sos
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

end PutinarSOSHierarchy

/-! ### Pushforward bounded-density transfer lemmas -/

section PushforwardDensity

variable {n : ℕ}

/-- **Pushforward Bounded-Density Transfer Lemma**: let `μx` be a probability measure on
`Fin n → ℝ`, `μq` a finite measure on `ℝ` bounded by `ENNReal.ofReal C • volume`, `f` measurable,
and `c ≠ 0`. Then the pushforward of `μx.prod μq` along `(x, q) ↦ f x + c * q` is bounded by
`ENNReal.ofReal (C / |c|) • volume`. -/
theorem pushforward_add_linear_le_smul_volume
    {μx : Measure (Fin n → ℝ)} [IsProbabilityMeasure μx] {μq : Measure ℝ} [IsFiniteMeasure μq]
    {C : ℝ} (hμq : μq ≤ ENNReal.ofReal C • volume)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {c : ℝ} (hc : c ≠ 0) :
    (μx.prod μq).map (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 + c * p.2) ≤
      ENNReal.ofReal (C / |c|) • volume := by
  let φ : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ f p.1 + c * p.2
  have hφ : Measurable φ := (hf.comp measurable_fst).add (measurable_const.mul measurable_snd)
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hφ hs)]
  have hslice : ∀ x : Fin n → ℝ,
      μq (Prod.mk x ⁻¹' (φ ⁻¹' s)) ≤ ENNReal.ofReal (C / |c|) * volume s := fun x ↦ by
    change μq ((fun q : ℝ ↦ c * q) ⁻¹' ((fun y : ℝ ↦ f x + y) ⁻¹' s)) ≤ _
    calc μq ((fun q : ℝ ↦ c * q) ⁻¹' ((fun y : ℝ ↦ f x + y) ⁻¹' s))
        ≤ ENNReal.ofReal C *
            volume ((fun q : ℝ ↦ c * q) ⁻¹' ((fun y : ℝ ↦ f x + y) ⁻¹' s)) := hμq _
      _ = ENNReal.ofReal C * (ENNReal.ofReal |c|⁻¹ * volume s) := by
          rw [Real.volume_preimage_mul_left hc, abs_inv, measure_preimage_add volume (f x) s]
      _ = ENNReal.ofReal (C / |c|) * volume s := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal C),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg c)), ← div_eq_inv_mul]
  calc ∫⁻ x, μq (Prod.mk x ⁻¹' (φ ⁻¹' s)) ∂μx
      ≤ ∫⁻ _x, ENNReal.ofReal (C / |c|) * volume s ∂μx := lintegral_mono hslice
    _ = (ENNReal.ofReal (C / |c|) • volume) s := by rw [lintegral_const, measure_univ, mul_one]; rfl

/-- **Product-Measure Coordinate-Linear Pushforward Density**: for `Measure.pi μ` on
`Fin (n + 1) → ℝ` whose coordinates other than `k` are probability measures and whose `k`-th
marginal satisfies `μ k ≤ ENNReal.ofReal C • volume`, the pushforward along
`x ↦ f (x ∘ k.succAbove) + c * x k` (`c ≠ 0`) is bounded by `ENNReal.ofReal (C / |c|) • volume`. -/
theorem pushforward_pi_add_linear_le_smul_volume
    (μ : Fin (n + 1) → Measure ℝ) (k : Fin (n + 1))
    [∀ j : Fin n, IsProbabilityMeasure (μ (k.succAbove j))] [IsFiniteMeasure (μ k)]
    {C : ℝ} (hμk : μ k ≤ ENNReal.ofReal C • volume)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {c : ℝ} (hc : c ≠ 0) :
    (Measure.pi μ).map (fun x : Fin (n + 1) → ℝ ↦ f (x ∘ k.succAbove) + c * x k) ≤
      ENNReal.ofReal (C / |c|) • volume := by
  have : ∀ i : Fin (n + 1), SigmaFinite (μ i) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; infer_instance
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; infer_instance
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).trans
    (MeasurableEquiv.prodComm (α := ℝ) (β := Fin n → ℝ))
  have he_mp : MeasurePreserving e (Measure.pi μ)
      ((Measure.pi fun j : Fin n ↦ μ (k.succAbove j)).prod (μ k)) :=
    (Measure.measurePreserving_swap (μ := μ k)
      (ν := Measure.pi fun j : Fin n ↦ μ (k.succAbove j))).comp
      (measurePreserving_piFinSuccAbove μ k)
  let φ : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ f p.1 + c * p.2
  have hφ : Measurable φ := (hf.comp measurable_fst).add (measurable_const.mul measurable_snd)
  rw [show (fun x : Fin (n + 1) → ℝ ↦ f (x ∘ k.succAbove) + c * x k) = φ ∘ e from rfl,
    ← Measure.map_map hφ e.measurable, he_mp.map_eq]
  exact pushforward_add_linear_le_smul_volume hμk hf hc

/-- **Polynomial Last-Coordinate Linear Pushforward Density**: for `Measure.pi μ` on
`Fin (n + 1) → ℝ` whose first `n` marginals are probability measures and whose last marginal
satisfies `μ (Fin.last n) ≤ ENNReal.ofReal C • volume`, the pushforward along
`P = rename Fin.castSucc Q + C c * X (Fin.last n)` (`c ≠ 0`) is bounded by
`ENNReal.ofReal (C / |c|) • volume`. -/
theorem pushforward_pi_eval_add_C_mul_X_last_le_smul_volume
    (μ : Fin (n + 1) → Measure ℝ)
    [∀ j : Fin n, IsProbabilityMeasure (μ j.castSucc)] [IsFiniteMeasure (μ (Fin.last n))]
    {C : ℝ} (hμlast : μ (Fin.last n) ≤ ENNReal.ofReal C • volume)
    (Q : MvPolynomial (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (Measure.pi μ).map (fun x : Fin (n + 1) → ℝ ↦
      eval x (rename Fin.castSucc Q + MvPolynomial.C c * X (Fin.last n))) ≤
      ENNReal.ofReal (C / |c|) • volume := by
  have : ∀ j : Fin n, IsProbabilityMeasure (μ ((Fin.last n).succAbove j)) := fun j ↦ by
    simpa [Fin.succAbove_last] using ‹∀ j : Fin n, IsProbabilityMeasure (μ j.castSucc)› j
  have hfun : (fun x : Fin (n + 1) → ℝ ↦
      eval x (rename Fin.castSucc Q + MvPolynomial.C c * X (Fin.last n))) =
      fun x ↦ eval (x ∘ (Fin.last n).succAbove) Q + c * x (Fin.last n) := by
    ext x; simp [eval_rename, Fin.succAbove_last]
  rw [hfun]
  exact pushforward_pi_add_linear_le_smul_volume μ (Fin.last n) hμlast (measurable_eval Q) hc

end PushforwardDensity

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: `1 + X 0 ^ 2 + X 1 ^ 2` is an upper-indicator polynomial for the
unit disk on `[-1, 1]^2`. -/
theorem isUpperIndicatorPoly_one_add_sq_sum :
    IsUpperIndicatorPoly (basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2})
      (basicClosedSet (hypercubeGenerators 2)) (1 + X 0 ^ 2 + X 1 ^ 2) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [map_add, map_one, map_pow, eval_X]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · simp only [map_add, map_one, map_pow, eval_X]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Negative witness on `Fin 2`: `0` is not an upper-indicator polynomial for the unit disk on
`[-1, 1]^2`. -/
theorem not_isUpperIndicatorPoly_zero :
    ¬ IsUpperIndicatorPoly (basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2})
      (basicClosedSet (hypercubeGenerators 2)) 0 := by
  intro h; have h1 := h.one_le (x := (0 : Fin 2 → ℝ)) (by simp); simp at h1; linarith

/-- Negative witness on `Fin 2`: `X 0` is not an upper-indicator polynomial on `[-1, 1]^2`. -/
theorem not_isUpperIndicatorPoly_X_zero :
    ¬ IsUpperIndicatorPoly (basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2})
      (basicClosedSet (hypercubeGenerators 2)) (X 0) := by
  intro h
  have hpt : (![-1, 0] : Fin 2 → ℝ) ∈ basicClosedSet (hypercubeGenerators 2) := by
    rw [basicClosedSet_hypercubeGenerators]; intro i _; fin_cases i <;> simp
  have h0 := h.nonneg hpt; simp at h0; linarith

/-- Positive witness on `Fin 2`: `1 + X 0 ^ 2` is a Putinar SOS upper indicator for the unit disk
inside `[-1, 1]^2`. -/
theorem isPutinarSOSUpperIndicator_one_add_X_zero_sq :
    IsPutinarSOSUpperIndicator {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2}
      (1 + X 0 ^ 2) := by
  refine ⟨?_, (AddSubmonoid.quadraticModuleClosure _).add_mem
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).sq_mem _)⟩
  have hrew : (1 + X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) - 1 = X 0 ^ 2 := by ring
  rw [hrew]; exact (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).sq_mem _

/-- Negative witness on `Fin 2`: `0` is not a Putinar SOS upper indicator for the unit disk inside
`[-1, 1]^2`. -/
theorem not_isPutinarSOSUpperIndicator_zero :
    ¬ IsPutinarSOSUpperIndicator {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2} 0 := by
  intro h
  have h0 : (0 : Fin 2 → ℝ) ∈
      basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2} ∩
        basicClosedSet (hypercubeGenerators 2) :=
    ⟨by simp, by rw [basicClosedSet_hypercubeGenerators]; intro i _; simp⟩
  have h1 := h.isUpperIndicatorPoly.one_le h0; simp at h1; linarith

end Witnesses

end Optimization.SumOfSquares
