module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.ReferenceBrezziFortin

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference-Triangle Brezzi–Fortin $\mathrm{RT}_k$ Interpolant

This module constructs and analyzes the reference-triangle Brezzi–Fortin Raviart–Thomas
interpolant `FiniteElement.SimplicialSobolev.refRTInterpL k` mapping coordinate
`Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2` pairs into `FiniteElement.physicalRTSpace k`:

1. **Canonical polynomial embedding (`rtToCoordW1pLM`)**: embeds `physicalRTSpace k` into
   `Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2` with almost-everywhere coordinate agreement
   `value_rtToCoordW1pLM_ae`.
2. **Brezzi–Fortin interpolant (`refRTInterpL`)**: continuous linear operator defined via the
   finite-dimensional moment isomorphism on `physicalRTSpace k`, preserving edge normal-trace
   moments against `Module.polyFunSubmodule Vec2 k` (`setIntegral_refFacet_refRTInterpL_mul`),
   preserving interior $L^2$ moments against `physicalBDMSpace (k - 1)` when `1 ≤ k`
   (`setIntegral_refOpenPolyhedron_refRTInterpL_inner`), uniquely characterized by its moments
   (`eq_refRTInterpL`), reproducing `physicalRTSpace k` (`refRTInterpL_rtToCoordW1pLM`), and
   commuting weak divergence against `Module.polyFunSubmodule Vec2 k`
   (`setIntegral_divVec2_refRTInterpL_mul`).
3. **Stability and optimal $W^{m, 2}$ approximation**: reference $H^1 \to L^2$ stability
   (`exists_ref_rtInterp_l2_bound`) and optimal $W^{m, 2}$ $L^2$ approximation for `1 ≤ m ≤ k + 1`
   (`exists_ref_rtInterp_approx_bound`).

## Main declarations

* `FiniteElement.SimplicialSobolev.rtToCoordW1pLM`,
  `FiniteElement.SimplicialSobolev.value_rtToCoordW1pLM_ae`.
* `FiniteElement.SimplicialSobolev.refRTInterpL`,
  `FiniteElement.SimplicialSobolev.setIntegral_refFacet_refRTInterpL_mul`,
  `FiniteElement.SimplicialSobolev.setIntegral_refOpenPolyhedron_refRTInterpL_inner`,
  `FiniteElement.SimplicialSobolev.eq_refRTInterpL`,
  `FiniteElement.SimplicialSobolev.refRTInterpL_eq_of_value_ae_eq`,
  `FiniteElement.SimplicialSobolev.refRTInterpL_rtToCoordW1pLM`,
  `FiniteElement.SimplicialSobolev.setIntegral_divVec2_refRTInterpL_mul`.
* `FiniteElement.SimplicialSobolev.exists_ref_rtInterp_l2_bound`,
  `FiniteElement.SimplicialSobolev.exists_ref_rtInterp_approx_bound`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement PaperLib.FiniteElement.TaylorHood
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Local Measure, Trace, and Edge-Basis Helpers -/

section Helpers

private instance instIsFiniteMeasureRefOpenPolyhedron :
    IsFiniteMeasure (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure)
        isBounded_refOpenPolyhedron.isCompact_closure.measure_lt_top⟩

private instance instIsFiniteMeasureRefFacet (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩

private instance instIsFiniteMeasurePolyhedronFacetRef (i : Fin 3) :
    IsFiniteMeasure ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top norm_refNormal refOffset
        isBounded_refOpenPolyhedron i⟩

private lemma ae_refFacet_of_polyhedronFacet {i : Fin 3} {P : Vec2 → Prop}
    (h : ∀ᵐ y ∂(μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i), P y) :
    ∀ᵐ y ∂(μHE[1] : Measure Vec2).restrict (refFacet i), P y := by
  rwa [← measure_polyhedronFacet_eq_refFacet i]

private lemma inner_vec2_left (a₀ a₁ : ℝ) (u : Vec2) :
    ⟪vec2 a₀ a₁, u⟫_ℝ = a₀ * u 0 + a₁ * u 1 := by
  conv_lhs => rw [← vec2_eta u, inner_vec2]

private lemma memLp_of_continuous {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Vec2) {S : Set Vec2} (hS_meas : MeasurableSet S) (hS_bdd : IsBounded S)
    [IsFiniteMeasure (μ.restrict S)] (p : ℝ≥0∞) {f : Vec2 → E} (hf : Continuous f) :
    MemLp f p (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hS_bdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma memLp_refOpen {E : Type*} [NormedAddCommGroup E] {f : Vec2 → E}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  memLp_of_continuous volume refOpenPolyhedron.isOpen.measurableSet isBounded_refOpenPolyhedron 2 hf

private abbrev polyFacetMeas (i : Fin 3) : Measure Vec2 :=
  (μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
    (TauCeti.polyhedronFacet refNormal refOffset i)

private lemma memLp_polyFacet (i : Fin 3) {f : Vec2 → ℝ} (hf : Continuous f) :
    MemLp f 2 (polyFacetMeas i) :=
  memLp_of_continuous (μHE[finrank ℝ Vec2 - 1] : Measure Vec2)
    (TauCeti.measurableSet_polyhedronFacet refNormal refOffset i)
    (refFacet_def i ▸ isBounded_refFacet i) 2 hf

private lemma memLp_polyFacet_coeFn_toLp (i : Fin 3) {q : Vec2 → ℝ} (hq : Continuous q) :
    ∀ᵐ y ∂polyFacetMeas i, (memLp_polyFacet i hq).toLp q y = q y :=
  (memLp_polyFacet i hq).coeFn_toLp

private lemma integrable_mul_polyFacet (i : Fin 3) {p : Vec2 → ℝ} (hp : Continuous p)
    (f : Lp ℝ 2 (polyFacetMeas i)) :
    Integrable (fun y ↦ p y * f y) (polyFacetMeas i) :=
  (memLp_polyFacet i hp).integrable_mul (Lp.memLp f)

private lemma integrableOn_refOpenPolyhedron {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refOpenPolyhedron : Set Vec2) volume :=
  memLp_one_iff_integrable.mp
    (memLp_of_continuous volume refOpenPolyhedron.isOpen.measurableSet
      isBounded_refOpenPolyhedron 1 hf)

private lemma integrableOn_refFacet (i : Fin 3) {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refFacet i) (μHE[1] : Measure Vec2) :=
  memLp_one_iff_integrable.mp
    (memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i)
      (isBounded_refFacet i) 1 hf)

private lemma integrable_mul_memLp_two {μ : Measure Vec2} {f g : Vec2 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ f x * g x) μ :=
  hf.integrable_mul hg

private lemma integrable_sq_lp_real {μ : Measure Vec2} (f : Lp ℝ 2 μ) :
    Integrable (fun x ↦ (f x) ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq

private lemma norm_l2_real_sq {μ : Measure Vec2} (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private lemma norm_l2_vec2_sq {μ : Measure Vec2} (f : Lp Vec2 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private def refTr (i : Fin 3) :
    TauCeti.W1p volume refOpenPolyhedron 2 →L[ℝ] Lp ℝ 2 (polyFacetMeas i) :=
  TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top isBounded_refOpenPolyhedron i

private lemma refTr_eq (i : Fin 3) :
    refTr i = (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      isBounded_refOpenPolyhedron i :
      TauCeti.W1p volume refOpenPolyhedron 2 →L[ℝ] _) := rfl

attribute [irreducible] refTr

private lemma integrable_refTr (i : Fin 3) (w : TauCeti.W1p volume refOpenPolyhedron 2) :
    Integrable (refTr i w) (polyFacetMeas i) :=
  (Lp.memLp (refTr i w)).integrable one_le_two

private def rtToL2LM (k : ℕ) :
    physicalRTSpace k →ₗ[ℝ] Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) where
  toFun v := (memLp_refOpen (contDiff_of_mem_physicalRTSpace v.2).continuous).toLp v.1
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

private lemma rtToL2LM_ae (k : ℕ) (v : physicalRTSpace k) :
    (rtToL2LM k v : Vec2 → Vec2) =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)] v.1 :=
  (memLp_refOpen (contDiff_of_mem_physicalRTSpace v.2).continuous).coeFn_toLp

private lemma norm_rtToL2LM_sq (k : ℕ) (v : physicalRTSpace k) :
    ‖rtToL2LM k v‖ ^ 2 = ∫ x in (refOpenPolyhedron : Set Vec2), ‖v.1 x‖ ^ 2 := by
  rw [norm_l2_vec2_sq]; refine integral_congr_ae ?_
  filter_upwards [rtToL2LM_ae k v] with x hx; rw [hx]

private def edgeTestPoly (i : Fin 3) (m : ℕ) : Vec2 → ℝ :=
  match i with | 0 => monomialFun ![m, 0] | 1 => monomialFun ![0, m] | 2 => monomialFun ![m, 0]

private lemma edgeTestPoly_mem_polyFunSubmodule {k : ℕ} (i : Fin 3) (j : Fin (k + 1)) :
    edgeTestPoly i j.1 ∈ Module.polyFunSubmodule Vec2 k := by
  rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
  fin_cases i <;>
    exact monomialFun_mem_totalDegreePolySubmodule (by simp [Fin.sum_univ_two]; omega)

private lemma exists_eqOn_refFacet_span_edgeTestPoly (k : ℕ) (i : Fin 3)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∃ r ∈ Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ edgeTestPoly i j.1),
      Set.EqOn q r (refFacet i) := by
  let S := Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ edgeTestPoly i j.1)
  rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule, totalDegreePolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩
    have hsum : α 0 + α 1 ≤ k := by simpa [Fin.sum_univ_two] using hα
    fin_cases i
    · have h0 : ∀ (b a : ℕ), a + b ≤ k →
          ∃ r ∈ S, ∀ x : Vec2, x 0 + x 1 = 1 → (x 0) ^ a * (x 1) ^ b = r x := by
        intro b; induction b with
        | zero =>
          intro a ha; refine ⟨edgeTestPoly 0 a, Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩, ?_⟩
          intro x _; simp [edgeTestPoly, monomialFun_def, Fin.prod_univ_two]
        | succ b ih =>
          intro a hab
          obtain ⟨r₁, hr₁, h₁⟩ := ih a (by omega)
          obtain ⟨r₂, hr₂, h₂⟩ := ih (a + 1) (by omega)
          refine ⟨r₁ - r₂, Submodule.sub_mem S hr₁ hr₂, fun x hx ↦ ?_⟩
          rw [pow_succ, show x 1 = 1 - x 0 by linarith,
            show (x 0) ^ a * ((1 - x 0) ^ b * (1 - x 0)) =
              (x 0) ^ a * (1 - x 0) ^ b - (x 0) ^ (a + 1) * (1 - x 0) ^ b by rw [pow_succ]; ring,
            ← show x 1 = 1 - x 0 by linarith, Pi.sub_apply, h₁ x hx, h₂ x hx]
      obtain ⟨r, hr, heq⟩ := h0 (α 1) (α 0) hsum
      exact ⟨r, hr, fun x hx ↦ by
        rw [monomialFun_def, Fin.prod_univ_two]; exact heq x ((mem_refFacet_zero_iff x).mp hx).2.2⟩
    · by_cases hα0 : α 0 = 0
      · refine ⟨edgeTestPoly 1 (α 1), Submodule.subset_span ⟨⟨α 1, by omega⟩, rfl⟩, fun x _ ↦ ?_⟩
        simp [edgeTestPoly, monomialFun_def, Fin.prod_univ_two, hα0]
      · exact ⟨0, S.zero_mem, fun x hx ↦ by
          simp [monomialFun_def, Fin.prod_univ_two, ((mem_refFacet_one_iff x).mp hx).1,
            zero_pow hα0]⟩
    · by_cases hα1 : α 1 = 0
      · refine ⟨edgeTestPoly 2 (α 0), Submodule.subset_span ⟨⟨α 0, by omega⟩, rfl⟩, fun x _ ↦ ?_⟩
        simp [edgeTestPoly, monomialFun_def, Fin.prod_univ_two, hα1]
      · exact ⟨0, S.zero_mem, fun x hx ↦ by
          simp [monomialFun_def, Fin.prod_univ_two, ((mem_refFacet_two_iff x).mp hx).2,
            zero_pow hα1]⟩
  · exact ⟨0, S.zero_mem, fun _ _ ↦ rfl⟩
  · rintro _ _ _ _ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
    exact ⟨r₁ + r₂, S.add_mem hr₁ hr₂, fun x hx ↦ by simp [h₁ hx, h₂ hx]⟩
  · rintro c _ _ ⟨r₁, hr₁, h₁⟩
    exact ⟨c • r₁, S.smul_mem c hr₁, fun x hx ↦ by simp [h₁ hx]⟩

private lemma setIntegral_refFacet_mul_eq_of_mem_span (k : ℕ) (i : Fin 3)
    {F₁ F₂ : Vec2 → ℝ} (hF₁ : IntegrableOn F₁ (refFacet i) (μHE[1] : Measure Vec2))
    (hF₂ : IntegrableOn F₂ (refFacet i) (μHE[1] : Measure Vec2))
    (hgen : ∀ j : Fin (k + 1),
      ∫ y in refFacet i, F₁ y * edgeTestPoly i j.1 y ∂(μHE[1] : Measure Vec2) =
        ∫ y in refFacet i, F₂ y * edgeTestPoly i j.1 y ∂(μHE[1] : Measure Vec2))
    {r : Vec2 → ℝ}
    (hr : r ∈ Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ edgeTestPoly i j.1)) :
    ∫ y in refFacet i, F₁ y * r y ∂(μHE[1] : Measure Vec2) =
      ∫ y in refFacet i, F₂ y * r y ∂(μHE[1] : Measure Vec2) := by
  have hint_mul : ∀ {F : Vec2 → ℝ}, IntegrableOn F (refFacet i) (μHE[1] : Measure Vec2) →
      ∀ {g : Vec2 → ℝ}, Continuous g →
        IntegrableOn (fun y ↦ F y * g y) (refFacet i) (μHE[1] : Measure Vec2) :=
    fun {F} hF {g} hg ↦ (memLp_one_iff_integrable.mpr hF).integrable_mul
      (memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i)
        (isBounded_refFacet i) ⊤ hg)
  suffices h : Continuous r ∧ ∫ y in refFacet i, F₁ y * r y ∂(μHE[1] : Measure Vec2) =
      ∫ y in refFacet i, F₂ y * r y ∂(μHE[1] : Measure Vec2) from h.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨j, rfl⟩
    exact ⟨(contDiff_of_mem_polyFunSubmodule (edgeTestPoly_mem_polyFunSubmodule i j)).continuous,
      hgen j⟩
  · exact ⟨continuous_const, by simp⟩
  · intro g₁ g₂ _ _ ih₁ ih₂; refine ⟨ih₁.1.add ih₂.1, ?_⟩
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add (hint_mul hF₁ ih₁.1) (hint_mul hF₁ ih₂.1),
      integral_add (hint_mul hF₂ ih₁.1) (hint_mul hF₂ ih₂.1), ih₁.2, ih₂.2]
  · intro c g₁ _ ih₁; refine ⟨continuous_const.mul ih₁.1, ?_⟩
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    rw [integral_const_mul, integral_const_mul, ih₁.2]

end Helpers

/-! ### 2. Reference Brezzi–Fortin Interpolant `refRTInterpL` -/

section ReferenceBrezziFortinInterpolant

private def rtCoordPolyLM (k : ℕ) (j : Fin 2) :
    physicalRTSpace k →ₗ[ℝ] Module.polyFunSubmodule Vec2 (k + 1) where
  toFun v := ⟨fun x ↦ v.1 x j, by
    have hbdm := mem_physicalBDMSpace_iff.mp (physicalRTSpace_le_physicalBDMSpace_succ k v.2)
    fin_cases j
    · exact hbdm.1
    · exact hbdm.2⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Canonical linear embedding of `physicalRTSpace k` into
`Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2`. -/
def rtToCoordW1pLM (k : ℕ) :
    physicalRTSpace k →ₗ[ℝ] (Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) :=
  LinearMap.pi fun j : Fin 2 ↦
    (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 1 (k + 1)).comp
      (rtCoordPolyLM k j)

/-- Almost-everywhere agreement of `TauCeti.W1p.value (rtToCoordW1pLM k v j)` with `x ↦ v.1 x j`. -/
theorem value_rtToCoordW1pLM_ae (k : ℕ) (v : physicalRTSpace k) (j : Fin 2) :
    (TauCeti.W1p.value (rtToCoordW1pLM k v j) : Vec2 → ℝ) =ᵐ[
      volume.restrict (refOpenPolyhedron : Set Vec2)] fun x ↦ v.1 x j := by
  have hj : rtToCoordW1pLM k v j =
      polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 1 (k + 1)
        (rtCoordPolyLM k j v) := rfl
  rw [(TauCeti.Wkp.value_one (rtToCoordW1pLM k v j)).symm, hj]
  exact value_polyFunToWkpLM_ae refOpenPolyhedron isBounded_refOpenPolyhedron 1 (k + 1)
    (rtCoordPolyLM k j v)

private abbrev RefRTMomentSpace (k : ℕ) : Type :=
  (Fin 3 → Fin (k + 1) → ℝ) ×
    ((Fin (finrank ℝ (physicalBDMSpace (k - 1))) × PLift (1 ≤ k)) → ℝ)

private lemma finrank_refRTMomentSpace (k : ℕ) :
    finrank ℝ (RefRTMomentSpace k) = finrank ℝ (physicalRTSpace k) := by
  classical
  rw [finrank_physicalRTSpace, Module.finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  by_cases hk : 1 ≤ k
  · have : Unique (PLift (1 ≤ k)) := ⟨⟨⟨hk⟩⟩, fun _ ↦ rfl⟩
    rw [Fintype.card_unique, mul_one, finrank_physicalBDMSpace,
      show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]; ring
  · have : IsEmpty (PLift (1 ≤ k)) := ⟨fun h ↦ hk h.down⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [Fintype.card_eq_zero, mul_zero]; norm_num

private abbrev W1pPair := Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2

private def w1pEdgeMomentCLM (i : Fin 3) {q : Vec2 → ℝ} (hq : Continuous q) : W1pPair →L[ℝ] ℝ :=
  let qLp := (memLp_polyFacet i hq).toLp q
  let p0 : W1pPair →L[ℝ] TauCeti.W1p volume refOpenPolyhedron 2 :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : W1pPair →L[ℝ] TauCeti.W1p volume refOpenPolyhedron 2 :=
    ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  refNormal i 0 • ((innerSL ℝ qLp).comp ((refTr i).comp p0)) +
    refNormal i 1 • ((innerSL ℝ qLp).comp ((refTr i).comp p1))

private lemma mul_inner_vec2_eq (a₀ a₁ n₀ n₁ q : ℝ) :
    n₀ * (a₀ * q) + n₁ * (a₁ * q) = (a₀ * n₀ + a₁ * n₁) * q := by ring

private lemma w1pEdgeMomentCLM_apply (i : Fin 3) {q : Vec2 → ℝ} (hq : Continuous q) (τ : W1pPair) :
    w1pEdgeMomentCLM i hq τ = ∫ y in refFacet i,
      ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) := by
  let qLp := (memLp_polyFacet i hq).toLp q
  change refNormal i 0 * inner (𝕜 := ℝ) qLp (refTr i (τ 0)) +
      refNormal i 1 * inner (𝕜 := ℝ) qLp (refTr i (τ 1)) = _
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((L2.integrable_inner qLp (refTr i (τ 0))).const_mul _)
      ((L2.integrable_inner qLp (refTr i (τ 1))).const_mul _)]
  have h1 : ∫ y, (refNormal i 0 * inner (𝕜 := ℝ) (qLp y) (refTr i (τ 0) y) +
        refNormal i 1 * inner (𝕜 := ℝ) (qLp y) (refTr i (τ 1) y)) ∂polyFacetMeas i =
      ∫ y in TauCeti.polyhedronFacet refNormal refOffset i,
        ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * q y
          ∂μHE[finrank ℝ Vec2 - 1] := by
    refine integral_congr_ae ?_
    filter_upwards [memLp_polyFacet_coeFn_toLp i hq] with y hy
    have hhy : (qLp : Vec2 → ℝ) y = q y := hy
    rw [hhy]; simp only [RCLike.inner_apply, conj_trivial]
    exact (mul_inner_vec2_eq (refTr i (τ 0) y) (refTr i (τ 1) y)
      (refNormal i 0) (refNormal i 1) (q y)).trans
      (congrArg (· * q y) (inner_vec2_left (refTr i (τ 0) y) (refTr i (τ 1) y) (refNormal i))).symm
  exact h1.trans (setIntegral_polyhedronFacet_eq_refFacet i _)

attribute [irreducible] w1pEdgeMomentCLM

private def w1pIntMomentCLM {r : Vec2 → Vec2} (hr : Continuous r) : W1pPair →L[ℝ] ℝ :=
  let r0Lp := (memLp_refOpen (f := fun x ↦ r x 0)
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hr)).toLp (fun x ↦ r x 0)
  let r1Lp := (memLp_refOpen (f := fun x ↦ r x 1)
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hr)).toLp (fun x ↦ r x 1)
  let p0 : W1pPair →L[ℝ] TauCeti.W1p volume refOpenPolyhedron 2 :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : W1pPair →L[ℝ] TauCeti.W1p volume refOpenPolyhedron 2 :=
    ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  (innerSL ℝ r0Lp).comp (TauCeti.W1p.valueL.comp p0) +
    (innerSL ℝ r1Lp).comp (TauCeti.W1p.valueL.comp p1)

private lemma w1pIntMomentCLM_apply {r : Vec2 → Vec2} (hr : Continuous r) (τ : W1pPair) :
    w1pIntMomentCLM hr τ = ∫ x in (refOpenPolyhedron : Set Vec2),
      ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), r x⟫_ℝ := by
  have hm0 := memLp_refOpen (f := fun x ↦ r x 0)
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hr)
  have hm1 := memLp_refOpen (f := fun x ↦ r x 1)
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hr)
  change inner (𝕜 := ℝ) (hm0.toLp (fun x ↦ r x 0)) (TauCeti.W1p.valueL (τ 0)) +
      inner (𝕜 := ℝ) (hm1.toLp (fun x ↦ r x 1)) (TauCeti.W1p.valueL (τ 1)) = _
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hm0.coeFn_toLp, hm1.coeFn_toLp] with x hx0 hx1
  rw [hx0, hx1, inner_vec2_left]; simp only [RCLike.inner_apply, conj_trivial]

attribute [irreducible] w1pIntMomentCLM

private def refW1pMomentCLM (k : ℕ) : W1pPair →L[ℝ] RefRTMomentSpace k :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ ContinuousLinearMap.pi fun j : Fin (k + 1) ↦
      w1pEdgeMomentCLM i
        (contDiff_of_mem_polyFunSubmodule (edgeTestPoly_mem_polyFunSubmodule i j)).continuous)
    (ContinuousLinearMap.pi fun m ↦ w1pIntMomentCLM
      (contDiff_of_mem_physicalBDMSpace
        ((Module.finBasis ℝ (physicalBDMSpace (k - 1))) m.1).2).continuous)

private lemma refW1pMomentCLM_fst_apply (k : ℕ) (τ : W1pPair) (i : Fin 3) (j : Fin (k + 1)) :
    (refW1pMomentCLM k τ).1 i j = w1pEdgeMomentCLM i
      (contDiff_of_mem_polyFunSubmodule
        (edgeTestPoly_mem_polyFunSubmodule i j)).continuous τ := rfl

private lemma refW1pMomentCLM_snd_apply (k : ℕ) (τ : W1pPair)
    (m : Fin (finrank ℝ (physicalBDMSpace (k - 1))) × PLift (1 ≤ k)) :
    (refW1pMomentCLM k τ).2 m = w1pIntMomentCLM
      (contDiff_of_mem_physicalBDMSpace
        ((Module.finBasis ℝ (physicalBDMSpace (k - 1))) m.1).2).continuous τ := rfl

attribute [irreducible] refW1pMomentCLM

private def refRTMomentLM (k : ℕ) : physicalRTSpace k →ₗ[ℝ] RefRTMomentSpace k :=
  (refW1pMomentCLM k).toLinearMap.comp (rtToCoordW1pLM k)

private lemma refRTMomentLM_fst_eq (k : ℕ) (v : physicalRTSpace k) (i : Fin 3) (j : Fin (k + 1)) :
    (refRTMomentLM k v).1 i j =
      ∫ y in refFacet i,
        ⟪v.1 y, refNormal i⟫_ℝ * edgeTestPoly i j.1 y ∂(μHE[1] : Measure Vec2) := by
  change (refW1pMomentCLM k (rtToCoordW1pLM k v)).1 i j = _
  rw [refW1pMomentCLM_fst_apply, w1pEdgeMomentCLM_apply]
  have hv_cont := (contDiff_of_mem_physicalRTSpace v.2).continuous
  have htr0 := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp)
    isBounded_refOpenPolyhedron i
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hv_cont).continuousOn)
    (value_rtToCoordW1pLM_ae k v 0)
  have htr1 := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp)
    isBounded_refOpenPolyhedron i
    (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hv_cont).continuousOn)
    (value_rtToCoordW1pLM_ae k v 1)
  rw [← refTr_eq i] at htr0 htr1
  refine integral_congr_ae ?_
  filter_upwards [ae_refFacet_of_polyhedronFacet htr0, ae_refFacet_of_polyhedronFacet htr1]
    with y hy0 hy1
  rw [hy0, hy1]; dsimp only [Function.comp_apply]
  change ⟪vec2 (v.1 y 0) (v.1 y 1), refNormal i⟫_ℝ * _ = _; rw [vec2_eta]

private lemma refRTMomentLM_snd_eq (k : ℕ) (v : physicalRTSpace k)
    (m : Fin (finrank ℝ (physicalBDMSpace (k - 1))) × PLift (1 ≤ k)) :
    (refRTMomentLM k v).2 m = ∫ x in (refOpenPolyhedron : Set Vec2),
      ⟪v.1 x, ((Module.finBasis ℝ (physicalBDMSpace (k - 1))) m.1).1 x⟫_ℝ := by
  change (refW1pMomentCLM k (rtToCoordW1pLM k v)).2 m = _
  rw [refW1pMomentCLM_snd_apply, w1pIntMomentCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [value_rtToCoordW1pLM_ae k v 0, value_rtToCoordW1pLM_ae k v 1] with x hx0 hx1
  rw [hx0, hx1, vec2_eta]

private lemma refRTMomentLM_injective (k : ℕ) : Function.Injective (refRTMomentLM k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv_ker; have hv0 : refRTMomentLM k v = 0 := LinearMap.mem_ker.mp hv_ker
  have hedge : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) = 0 := by
    intro i q hq; obtain ⟨r, hr, heqOn⟩ := exists_eqOn_refFacet_span_edgeTestPoly k i hq
    rw [setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [heqOn hy]]
    have hzero := setIntegral_refFacet_mul_eq_of_mem_span k i
      (F₁ := fun y ↦ ⟪v.1 y, refNormal i⟫_ℝ) (F₂ := 0)
      (integrableOn_refFacet i (Continuous.inner (𝕜 := ℝ)
        (contDiff_of_mem_physicalRTSpace v.2).continuous (continuous_const (y := refNormal i))))
      (integrableOn_refFacet i continuous_const)
      (fun j ↦ by
        have hj : (refRTMomentLM k v).1 i j = 0 := by rw [hv0]; rfl
        rw [refRTMomentLM_fst_eq] at hj; simpa using hj) hr
    simpa using hzero
  have hint : ∀ r : Vec2 → Vec2, (1 ≤ k → r ∈ physicalBDMSpace (k - 1)) → (k = 0 → r = 0) →
      ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v.1 x, r x⟫_ℝ = 0 := by
    intro r hr1 hr0; rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hr0 hk0]; simp
    · let b := Module.finBasis ℝ (physicalBDMSpace (k - 1))
      let rs : physicalBDMSpace (k - 1) := ⟨r, hr1 hk_pos⟩
      have hr_val : ∀ x : Vec2, r x =
          ∑ l : Fin (finrank ℝ (physicalBDMSpace (k - 1))), b.repr rs l • (b l).1 x := fun x ↦ by
        conv_lhs => change rs.1 x; rw [← b.sum_repr rs]
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply]
      simp_rw [hr_val, inner_sum]; rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hm0 : (refRTMomentLM k v).2 (l, ⟨hk_pos⟩) = 0 := by rw [hv0]; rfl
        rw [refRTMomentLM_snd_eq] at hm0
        simp_rw [inner_smul_right]; rw [integral_const_mul, hm0, mul_zero]
      · intro l _; simp_rw [inner_smul_right]
        exact (integrableOn_refOpenPolyhedron (Continuous.inner (𝕜 := ℝ)
          (contDiff_of_mem_physicalRTSpace v.2).continuous
          (contDiff_of_mem_physicalBDMSpace (b l).2).continuous)).const_mul _
  exact Subtype.ext (eq_zero_of_ref_rt_moments_eq_zero v.2 hedge hint)

private def refRTMomentEquiv (k : ℕ) : physicalRTSpace k ≃ₗ[ℝ] RefRTMomentSpace k :=
  LinearEquiv.ofBijective (refRTMomentLM k) ⟨refRTMomentLM_injective k,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_refRTMomentSpace k).symm).mp (refRTMomentLM_injective k)⟩

private def refRTMomentSymmCLM (k : ℕ) : RefRTMomentSpace k →L[ℝ] physicalRTSpace k :=
  ⟨(refRTMomentEquiv k).symm.toLinearMap,
    (refRTMomentEquiv k).symm.toLinearMap.continuous_of_finiteDimensional⟩

/-- **Reference Brezzi–Fortin Raviart–Thomas interpolant** (`\label{def:ss-ref-rt-interp}`). -/
def refRTInterpL (k : ℕ) :
    (Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) →L[ℝ] physicalRTSpace k :=
  (refRTMomentSymmCLM k).comp (refW1pMomentCLM k)

private lemma refRTMomentLM_refRTInterpL (k : ℕ) (τ : W1pPair) :
    refRTMomentLM k (refRTInterpL k τ) = refW1pMomentCLM k τ :=
  (refRTMomentEquiv k).apply_symm_apply (refW1pMomentCLM k τ)

private def refRTInterpLpL (k : ℕ) :
    W1pPair →L[ℝ] Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  ((rtToL2LM k).comp (refRTMomentEquiv k).symm.toLinearMap).toContinuousLinearMap.comp
    (refW1pMomentCLM k)

private lemma refRTInterpLpL_eq_rtToL2LM (k : ℕ) (τ : W1pPair) :
    refRTInterpLpL k τ = rtToL2LM k (refRTInterpL k τ) := by
  change ((rtToL2LM k).comp (refRTMomentEquiv k).symm.toLinearMap).toContinuousLinearMap
    (refW1pMomentCLM k τ) = _
  rw [LinearMap.coe_toContinuousLinearMap']; rfl

attribute [irreducible] refRTInterpL refRTInterpLpL

private lemma integrableOn_refFacet_inner_refTr (i : Fin 3)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) :
    IntegrableOn (fun y ↦ ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ)
      (refFacet i) (μHE[1] : Measure Vec2) := by
  rw [IntegrableOn, ← measure_polyhedronFacet_eq_refFacet i]
  have heq : (fun y ↦ ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ) =
      fun y ↦ refTr i (τ 0) y * refNormal i 0 + refTr i (τ 1) y * refNormal i 1 :=
    funext fun y ↦ inner_vec2_left (refTr i (τ 0) y) (refTr i (τ 1) y) (refNormal i)
  rw [heq]
  exact ((integrable_refTr i (τ 0)).mul_const _).add ((integrable_refTr i (τ 1)).mul_const _)

private lemma setIntegral_refFacet_refRTInterpL_mul_refTr (k : ℕ)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) (i : Fin 3)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ y in refFacet i, ⟪(refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ * q y
        ∂(μHE[1] : Measure Vec2) =
      ∫ y in refFacet i,
        ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * q y
          ∂(μHE[1] : Measure Vec2) := by
  obtain ⟨r, hr, heqOn⟩ := exists_eqOn_refFacet_span_edgeTestPoly k i hq
  have hlhs_r : ∫ y in refFacet i, ⟪(refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ * q y
        ∂(μHE[1] : Measure Vec2) =
      ∫ y in refFacet i, ⟪(refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ * r y
        ∂(μHE[1] : Measure Vec2) :=
    setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [heqOn hy]
  have hrhs_r : ∫ y in refFacet i,
        ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) =
      ∫ y in refFacet i,
        ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * r y ∂(μHE[1] : Measure Vec2) :=
    setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [heqOn hy]
  rw [hlhs_r, hrhs_r]
  refine setIntegral_refFacet_mul_eq_of_mem_span k i
    (F₁ := fun y ↦ ⟪(refRTInterpL k τ).1 y, refNormal i⟫_ℝ)
    (F₂ := fun y ↦ ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ)
    (integrableOn_refFacet i (Continuous.inner (𝕜 := ℝ)
      (contDiff_of_mem_physicalRTSpace (refRTInterpL k τ).2).continuous
      (continuous_const (y := refNormal i))))
    (integrableOn_refFacet_inner_refTr i τ) (fun j ↦ ?_) hr
  have hm := congrFun (congrFun (congrArg Prod.fst (refRTMomentLM_refRTInterpL k τ)) i) j
  rwa [refRTMomentLM_fst_eq, refW1pMomentCLM_fst_apply, w1pEdgeMomentCLM_apply] at hm

/-- **Edge normal-trace moment preservation of `refRTInterpL`**
(`\label{thm:ss-ref-rt-interp-props}` (i)). -/
theorem setIntegral_refFacet_refRTInterpL_mul (k : ℕ)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2) (i : Fin 3)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ y in refFacet i, ⟪(refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ * q y
        ∂(μHE[1] : Measure Vec2) =
      ∫ y in refFacet i,
        ⟪vec2 (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (τ 0) y)
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            isBounded_refOpenPolyhedron i (τ 1) y), refNormal i⟫_ℝ * q y
          ∂(μHE[1] : Measure Vec2) := by
  rw [← refTr_eq i]
  exact setIntegral_refFacet_refRTInterpL_mul_refTr k τ i hq

/-- **Interior $L^2$ moment preservation of `refRTInterpL`**
(`\label{thm:ss-ref-rt-interp-props}` (i)). -/
theorem setIntegral_refOpenPolyhedron_refRTInterpL_inner {k : ℕ} (hk : 1 ≤ k)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2)
    {r : Vec2 → Vec2} (hr : r ∈ physicalBDMSpace (k - 1)) :
    ∫ x in (refOpenPolyhedron : Set Vec2), ⟪(refRTInterpL k τ : Vec2 → Vec2) x, r x⟫_ℝ =
      ∫ x in (refOpenPolyhedron : Set Vec2),
        ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), r x⟫_ℝ := by
  let b := Module.finBasis ℝ (physicalBDMSpace (k - 1))
  let rs : physicalBDMSpace (k - 1) := ⟨r, hr⟩
  have hr_val : ∀ x : Vec2, r x =
      ∑ l : Fin (finrank ℝ (physicalBDMSpace (k - 1))), b.repr rs l • (b l).1 x := fun x ↦ by
    conv_lhs => change rs.1 x; rw [← b.sum_repr rs]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply]
  simp_rw [hr_val, inner_sum]; rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [inner_smul_right]; rw [integral_const_mul, integral_const_mul]; congr 1
    have hm := congrFun (congrArg Prod.snd (refRTMomentLM_refRTInterpL k τ)) (l, ⟨hk⟩)
    rwa [refRTMomentLM_snd_eq, refW1pMomentCLM_snd_apply, w1pIntMomentCLM_apply] at hm
  · intro l _; simp_rw [inner_smul_right]
    have hbl := (contDiff_of_mem_physicalBDMSpace (b l).2).continuous
    have hm0 := memLp_refOpen (f := fun x ↦ (b l).1 x 0)
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hbl)
    have hm1 := memLp_refOpen (f := fun x ↦ (b l).1 x 1)
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hbl)
    have heq : (fun x ↦ b.repr rs l *
        ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), (b l).1 x⟫_ℝ) =
      fun x ↦ b.repr rs l * ((b l).1 x 0 * TauCeti.W1p.value (τ 0) x +
        (b l).1 x 1 * TauCeti.W1p.value (τ 1) x) := by
      ext x; rw [inner_vec2_left]; simp only [mul_comm]
    rw [heq]
    exact ((integrable_mul_memLp_two hm0 (Lp.memLp _)).add
      (integrable_mul_memLp_two hm1 (Lp.memLp _))).const_mul _
  · intro l _; simp_rw [inner_smul_right]
    exact (integrableOn_refOpenPolyhedron (Continuous.inner (𝕜 := ℝ)
      (contDiff_of_mem_physicalRTSpace (refRTInterpL k τ).2).continuous
      (contDiff_of_mem_physicalBDMSpace (b l).2).continuous)).const_mul _

/-- **Uniqueness of `refRTInterpL`** (`\label{thm:ss-ref-rt-interp-props}` (ii)). -/
theorem eq_refRTInterpL {k : ℕ} {τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2}
    {v : physicalRTSpace k}
    (hedge : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) =
        ∫ y in refFacet i,
          ⟪vec2 (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) isBounded_refOpenPolyhedron i
              (τ 0) y)
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) isBounded_refOpenPolyhedron i
              (τ 1) y), refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2))
    (hint : 1 ≤ k → ∀ (r : Vec2 → Vec2), r ∈ physicalBDMSpace (k - 1) →
      ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v.1 x, r x⟫_ℝ =
        ∫ x in (refOpenPolyhedron : Set Vec2),
          ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), r x⟫_ℝ) :
    v = refRTInterpL k τ := by
  suffices hdiff : (v - refRTInterpL k τ).1 = 0 from sub_eq_zero.mp (Subtype.ext hdiff)
  refine eq_zero_of_ref_rt_moments_eq_zero (v - refRTInterpL k τ).2 (fun i q hq ↦ ?_)
    (fun r hr1 hr0 ↦ ?_)
  · have h1 : IntegrableOn (fun y ↦ ⟪v.1 y, refNormal i⟫_ℝ * q y)
        (refFacet i) (μHE[1] : Measure Vec2) := integrableOn_refFacet i
      ((Continuous.inner (𝕜 := ℝ) (contDiff_of_mem_physicalRTSpace v.2).continuous
        (continuous_const (y := refNormal i))).mul (contDiff_of_mem_polyFunSubmodule hq).continuous)
    have h2 : IntegrableOn (fun y ↦ ⟪(refRTInterpL k τ).1 y, refNormal i⟫_ℝ * q y)
        (refFacet i) (μHE[1] : Measure Vec2) := integrableOn_refFacet i
      ((Continuous.inner (𝕜 := ℝ)
        (contDiff_of_mem_physicalRTSpace (refRTInterpL k τ).2).continuous
        (continuous_const (y := refNormal i))).mul (contDiff_of_mem_polyFunSubmodule hq).continuous)
    simp_rw [show ∀ y : Vec2, ⟪(v - refRTInterpL k τ).1 y, refNormal i⟫_ℝ * q y =
        ⟪v.1 y, refNormal i⟫_ℝ * q y - ⟪(refRTInterpL k τ).1 y, refNormal i⟫_ℝ * q y from fun y ↦ by
      change ⟪v.1 y - (refRTInterpL k τ).1 y, refNormal i⟫_ℝ * q y = _
      rw [inner_sub_left, sub_mul]]
    rw [integral_sub h1 h2, hedge i q hq, setIntegral_refFacet_refRTInterpL_mul k τ i hq, sub_self]
  · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hr0 hk0]; simp
    · have hr := hr1 hk_pos
      have h1 := integrableOn_refOpenPolyhedron (Continuous.inner (𝕜 := ℝ)
        (contDiff_of_mem_physicalRTSpace v.2).continuous
        (contDiff_of_mem_physicalBDMSpace hr).continuous)
      have h2 := integrableOn_refOpenPolyhedron (Continuous.inner (𝕜 := ℝ)
        (contDiff_of_mem_physicalRTSpace (refRTInterpL k τ).2).continuous
        (contDiff_of_mem_physicalBDMSpace hr).continuous)
      simp_rw [show ∀ x : Vec2, ⟪(v - refRTInterpL k τ).1 x, r x⟫_ℝ =
          ⟪v.1 x, r x⟫_ℝ - ⟪(refRTInterpL k τ).1 x, r x⟫_ℝ from fun x ↦ by
        change ⟪v.1 x - (refRTInterpL k τ).1 x, r x⟫_ℝ = _; rw [inner_sub_left]]
      rw [integral_sub h1 h2, hint hk_pos r hr,
        setIntegral_refOpenPolyhedron_refRTInterpL_inner hk_pos τ hr, sub_self]

/-- Almost-everywhere polynomial reproduction for `refRTInterpL`. -/
theorem refRTInterpL_eq_of_value_ae_eq {k : ℕ}
    {τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2} {v : physicalRTSpace k}
    (h0 : (TauCeti.W1p.value (τ 0) : Vec2 → ℝ) =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)]
      fun x ↦ v.1 x 0)
    (h1 : (TauCeti.W1p.value (τ 1) : Vec2 → ℝ) =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)]
      fun x ↦ v.1 x 1) : refRTInterpL k τ = v := by
  symm; refine eq_refRTInterpL (fun i q _ ↦ ?_) (fun _ r _ ↦ ?_)
  · have hv_cont := (contDiff_of_mem_physicalRTSpace v.2).continuous
    have htr0 := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp)
      isBounded_refOpenPolyhedron i
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hv_cont).continuousOn) h0
    have htr1 := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp)
      isBounded_refOpenPolyhedron i
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hv_cont).continuousOn) h1
    refine integral_congr_ae ?_
    filter_upwards [ae_refFacet_of_polyhedronFacet htr0, ae_refFacet_of_polyhedronFacet htr1]
      with y hy0 hy1
    rw [hy0, hy1]; dsimp only [Function.comp_apply]
    change _ = ⟪vec2 (v.1 y 0) (v.1 y 1), refNormal i⟫_ℝ * _; rw [vec2_eta]
  · refine integral_congr_ae ?_
    filter_upwards [h0, h1] with x hx0 hx1; rw [hx0, hx1, vec2_eta]

/-- **Exact reproduction of `physicalRTSpace k` under `refRTInterpL`**
(`\label{thm:ss-ref-rt-interp-props}` (iii)). -/
@[simp, grind =]
theorem refRTInterpL_rtToCoordW1pLM (k : ℕ) (v : physicalRTSpace k) :
    refRTInterpL k (rtToCoordW1pLM k v) = v :=
  refRTInterpL_eq_of_value_ae_eq (value_rtToCoordW1pLM_ae k v 0) (value_rtToCoordW1pLM_ae k v 1)

private lemma setIntegral_refOpenPolyhedron_coord_ibp (j : Fin 2)
    (w : TauCeti.W1p volume refOpenPolyhedron 2) {p : Vec2 → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    ∫ x in (refOpenPolyhedron : Set Vec2),
        (∇ p x j * TauCeti.W1p.value w x +
          p x * ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient w x⟫_ℝ) =
      ∑ i : Fin 3, refNormal i j *
        ∫ y in refFacet i, p y * refTr i w y ∂(μHE[1] : Measure Vec2) := by
  have hibp := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) (by simp) norm_refNormal pairwise_ne_refNormal isBounded_refOpenPolyhedron w
    (hp.of_le (by simp)) (EuclideanSpace.single j (1 : ℝ))
  simp_rw [← gradient_coord_eq_fderiv (hp.differentiable (by simp)) _ j, ← refTr_eq] at hibp
  change ∫ x in (refOpenPolyhedron : Set Vec2), _ = _ at hibp; rw [hibp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
    setIntegral_polyhedronFacet_eq_refFacet i]

private lemma setIntegral_polyhedronFacet_refRTInterpL_smul (k : ℕ)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2)
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    (∑ i : Fin 3, ∫ y in TauCeti.polyhedronFacet refNormal refOffset i,
        ⟪p y • (refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ ∂μHE[finrank ℝ Vec2 - 1]) =
      (∑ i : Fin 3, refNormal i 0 * ∫ y in refFacet i, p y * refTr i (τ 0) y
        ∂(μHE[1] : Measure Vec2)) +
      (∑ i : Fin 3, refNormal i 1 * ∫ y in refFacet i, p y * refTr i (τ 1) y
        ∂(μHE[1] : Measure Vec2)) := by
  have hp_cd := contDiff_of_mem_polyFunSubmodule hp
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_f (j : Fin 2) : IntegrableOn (fun y ↦ p y * refTr i (τ j) y)
      (refFacet i) (μHE[1] : Measure Vec2) := by
    rw [IntegrableOn, ← measure_polyhedronFacet_eq_refFacet i]
    exact integrable_mul_polyFacet i hp_cd.continuous (refTr i (τ j))
  have h1 : ∫ y in TauCeti.polyhedronFacet refNormal refOffset i,
        ⟪p y • (refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ ∂μHE[finrank ℝ Vec2 - 1] =
      ∫ y in refFacet i, ⟪(refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ * p y
        ∂(μHE[1] : Measure Vec2) := by
    have hmeas_i : ∫ y in TauCeti.polyhedronFacet refNormal refOffset i,
          ⟪p y • (refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ ∂μHE[finrank ℝ Vec2 - 1] =
        ∫ y in refFacet i, ⟪p y • (refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ
          ∂(μHE[1] : Measure Vec2) :=
      congrArg (fun μ : Measure Vec2 ↦
        ∫ y, ⟪p y • (refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ ∂μ)
        (measure_polyhedronFacet_eq_refFacet i)
    have hfun : (fun y ↦ ⟪p y • (refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ) =
        fun y ↦ ⟪(refRTInterpL k τ : Vec2 → Vec2) y, refNormal i⟫_ℝ * p y :=
      funext fun y ↦ (real_inner_smul_left _ _ _).trans (mul_comm _ _)
    exact hmeas_i.trans (congrArg (fun f : Vec2 → ℝ ↦
      ∫ y in refFacet i, f y ∂(μHE[1] : Measure Vec2)) hfun)
  have h2 := setIntegral_refFacet_refRTInterpL_mul_refTr k τ i hp
  have h3 : ∫ y in refFacet i,
        ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * p y
          ∂(μHE[1] : Measure Vec2) =
      refNormal i 0 * ∫ y in refFacet i, p y * refTr i (τ 0) y ∂(μHE[1] : Measure Vec2) +
        refNormal i 1 * ∫ y in refFacet i, p y * refTr i (τ 1) y ∂(μHE[1] : Measure Vec2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_f 0).const_mul _) ((hint_f 1).const_mul _)]
    have hfun3 : (fun y ↦ ⟪vec2 (refTr i (τ 0) y) (refTr i (τ 1) y), refNormal i⟫_ℝ * p y) =
        fun y ↦ refNormal i 0 * (p y * refTr i (τ 0) y) +
          refNormal i 1 * (p y * refTr i (τ 1) y) := by
      ext y
      exact (congrArg (· * p y) (inner_vec2_left _ _ _)).trans
        (show (refTr i (τ 0) y * refNormal i 0 + refTr i (τ 1) y * refNormal i 1) * p y =
          refNormal i 0 * (p y * refTr i (τ 0) y) +
            refNormal i 1 * (p y * refTr i (τ 1) y) by ring)
    exact congrArg (fun f : Vec2 → ℝ ↦
      ∫ y in refFacet i, f y ∂(μHE[1] : Measure Vec2)) hfun3
  exact h1.trans (h2.trans h3)

private lemma setIntegral_refOpenPolyhedron_coord_ibp_sum (k : ℕ)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2)
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    (∫ x in (refOpenPolyhedron : Set Vec2),
        (∇ p x 0 * TauCeti.W1p.value (τ 0) x +
          p x * ⟪EuclideanSpace.single 0 (1 : ℝ), TauCeti.W1p.gradient (τ 0) x⟫_ℝ)) +
      (∫ x in (refOpenPolyhedron : Set Vec2),
        (∇ p x 1 * TauCeti.W1p.value (τ 1) x +
          p x * ⟪EuclideanSpace.single 1 (1 : ℝ), TauCeti.W1p.gradient (τ 1) x⟫_ℝ)) =
      (∫ x in (refOpenPolyhedron : Set Vec2), HDiv2D.div (ofCoordW1p (τ 0) (τ 1)) x * p x) +
      (∫ x in (refOpenPolyhedron : Set Vec2),
        ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), ∇ p x⟫_ℝ) := by
  have hp_cd := contDiff_of_mem_polyFunSubmodule hp
  have hgrad_cont : Continuous (∇ p) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero hp]; exact continuous_const
    · exact (contDiff_of_mem_physicalBDMSpace
        (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk_pos hp)).continuous
  have hmem_p := memLp_refOpen hp_cd.continuous
  have hmem_gp (j : Fin 2) := memLp_refOpen (f := fun x ↦ ∇ p x j)
    ((EuclideanSpace.proj j).continuous.comp hgrad_cont)
  have hint_lhs (j : Fin 2) : IntegrableOn
      (fun x ↦ ∇ p x j * TauCeti.W1p.value (τ j) x +
        p x * ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (τ j) x⟫_ℝ)
      (refOpenPolyhedron : Set Vec2) volume :=
    (integrable_mul_memLp_two (hmem_gp j) (Lp.memLp _)).add
      (integrable_mul_memLp_two hmem_p
        ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp (TauCeti.W1p.gradient (τ j))))
  have hint_grad_τ : IntegrableOn
      (fun x ↦ ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), ∇ p x⟫_ℝ)
      (refOpenPolyhedron : Set Vec2) volume := by
    have heq : (fun x ↦ ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), ∇ p x⟫_ℝ) =
        fun x ↦ ∇ p x 0 * TauCeti.W1p.value (τ 0) x + ∇ p x 1 * TauCeti.W1p.value (τ 1) x := by
      ext x; rw [inner_vec2_left]; simp only [mul_comm]
    rw [heq]
    exact (integrable_mul_memLp_two (hmem_gp 0) (Lp.memLp _)).add
      (integrable_mul_memLp_two (hmem_gp 1) (Lp.memLp _))
  have hint_div_τ : IntegrableOn (fun x ↦ HDiv2D.div (ofCoordW1p (τ 0) (τ 1)) x * p x)
      (refOpenPolyhedron : Set Vec2) volume :=
    integrable_mul_memLp_two (Lp.memLp (HDiv2D.div (ofCoordW1p (τ 0) (τ 1)))) hmem_p
  rw [← integral_add (hint_lhs 0) (hint_lhs 1), ← integral_add hint_div_τ hint_grad_τ]
  refine integral_congr_ae ?_
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 1 0 := by
    ext j; fin_cases j <;> simp
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = vec2 0 1 := by
    ext j; fin_cases j <;> simp
  filter_upwards [div_ofCoordW1p_ae (τ 0) (τ 1)] with x hdiv
  rw [hdiv, he0, he1, real_inner_comm (TauCeti.W1p.gradient (τ 0) x) (vec2 1 0),
    real_inner_comm (TauCeti.W1p.gradient (τ 1) x) (vec2 0 1),
    inner_vec2_left (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x) (∇ p x)]
  generalize ∇ p x 0 = gp0, ∇ p x 1 = gp1, p x = px,
    TauCeti.W1p.value (τ 0) x = v0, TauCeti.W1p.value (τ 1) x = v1,
    ⟪TauCeti.W1p.gradient (τ 0) x, vec2 1 0⟫_ℝ = g0,
    ⟪TauCeti.W1p.gradient (τ 1) x, vec2 0 1⟫_ℝ = g1
  ring

/-- **Commuting divergence identity for `refRTInterpL`**
(`\label{thm:ss-ref-rt-interp-props}` (iv)). -/
theorem setIntegral_divVec2_refRTInterpL_mul (k : ℕ)
    (τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2)
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ x in (refOpenPolyhedron : Set Vec2),
        divVec2 (refRTInterpL k τ : Vec2 → Vec2) x * p x =
      ∫ x in (refOpenPolyhedron : Set Vec2), HDiv2D.div (ofCoordW1p (τ 0) (τ 1)) x * p x := by
  have hv_mem : (refRTInterpL k τ : Vec2 → Vec2) ∈ physicalRTSpace k := (refRTInterpL k τ).2
  have hv_cd := contDiff_of_mem_physicalRTSpace hv_mem
  have hp_cd := contDiff_of_mem_polyFunSubmodule hp
  have hgg_v := TauCeti.setIntegral_openPolyhedron_trace_fderiv norm_refNormal pairwise_ne_refNormal
    refOffset isBounded_refOpenPolyhedron (Φ := fun x ↦ p x • (refRTInterpL k τ : Vec2 → Vec2) x)
    ((hp_cd.of_le (by simp)).smul (hv_cd.of_le (by simp)))
  simp_rw [show ∀ x : Vec2, LinearMap.trace ℝ Vec2
      (fderiv ℝ (fun y ↦ p y • (refRTInterpL k τ : Vec2 → Vec2) y) x : Vec2 →ₗ[ℝ] Vec2) =
        divVec2 (refRTInterpL k τ : Vec2 → Vec2) x * p x +
          ⟪(refRTInterpL k τ : Vec2 → Vec2) x, ∇ p x⟫_ℝ from
    fun x ↦ by rw [trace_fderiv_smul (hp_cd.of_le (by simp)) (hv_cd.of_le (by simp)) x, mul_comm]]
    at hgg_v
  have hgrad_cont : Continuous (∇ p) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero hp]; exact continuous_const
    · exact (contDiff_of_mem_physicalBDMSpace
        (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk_pos hp)).continuous
  have hint_div_v : IntegrableOn (fun x ↦ divVec2 (refRTInterpL k τ : Vec2 → Vec2) x * p x)
      (refOpenPolyhedron : Set Vec2) volume := integrableOn_refOpenPolyhedron
    ((contDiff_of_mem_polyFunSubmodule
      (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace hv_mem)).continuous.mul hp_cd.continuous)
  have hint_grad_v : IntegrableOn (fun x ↦ ⟪(refRTInterpL k τ : Vec2 → Vec2) x, ∇ p x⟫_ℝ)
      (refOpenPolyhedron : Set Vec2) volume := integrableOn_refOpenPolyhedron
    (Continuous.inner (𝕜 := ℝ) hv_cd.continuous hgrad_cont)
  change ∫ x in (refOpenPolyhedron : Set Vec2),
      (divVec2 (refRTInterpL k τ : Vec2 → Vec2) x * p x +
        ⟪(refRTInterpL k τ : Vec2 → Vec2) x, ∇ p x⟫_ℝ) = _ at hgg_v
  rw [integral_add hint_div_v hint_grad_v] at hgg_v
  have hibp0 := setIntegral_refOpenPolyhedron_coord_ibp 0 (τ 0) hp_cd
  have hibp1 := setIntegral_refOpenPolyhedron_coord_ibp 1 (τ 1) hp_cd
  have hibp_lhs := setIntegral_refOpenPolyhedron_coord_ibp_sum k τ hp
  have hbnd_eq := setIntegral_polyhedronFacet_refRTInterpL_smul k τ hp
  have hint_eq : ∫ x in (refOpenPolyhedron : Set Vec2),
        ⟪(refRTInterpL k τ : Vec2 → Vec2) x, ∇ p x⟫_ℝ =
      ∫ x in (refOpenPolyhedron : Set Vec2),
        ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), ∇ p x⟫_ℝ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero hp]; simp
    · exact setIntegral_refOpenPolyhedron_refRTInterpL_inner hk_pos τ
        (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk_pos hp)
  have h1 : (∫ x in (refOpenPolyhedron : Set Vec2),
        divVec2 (refRTInterpL k τ : Vec2 → Vec2) x * p x) +
      (∫ x in (refOpenPolyhedron : Set Vec2),
        ⟪(refRTInterpL k τ : Vec2 → Vec2) x, ∇ p x⟫_ℝ) =
      (∫ x in (refOpenPolyhedron : Set Vec2), HDiv2D.div (ofCoordW1p (τ 0) (τ 1)) x * p x) +
        (∫ x in (refOpenPolyhedron : Set Vec2),
          ⟪vec2 (TauCeti.W1p.value (τ 0) x) (TauCeti.W1p.value (τ 1) x), ∇ p x⟫_ℝ) :=
    hgg_v.trans (hbnd_eq.trans ((congrArg₂ (· + ·) hibp0 hibp1).symm.trans hibp_lhs))
  rw [hint_eq] at h1
  exact add_right_cancel h1

/-- **Reference $H^1 \to L^2$ stability of `refRTInterpL`**
(`\label{thm:ss-ref-rt-interp-bounds}` (i)). -/
theorem exists_ref_rtInterp_l2_bound (k : ℕ) :
    ∃ C > 0, ∀ τ : Fin 2 → TauCeti.W1p volume refOpenPolyhedron 2,
      Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2),
        ‖(refRTInterpL k τ : Vec2 → Vec2) x‖ ^ 2) ≤
        C * Real.sqrt ((‖TauCeti.W1p.value (τ 0)‖ ^ 2 + ‖TauCeti.W1p.value (τ 1)‖ ^ 2) +
          (‖TauCeti.W1p.gradient (τ 0)‖ ^ 2 + ‖TauCeti.W1p.gradient (τ 1)‖ ^ 2)) := by
  let C : ℝ := ‖refRTInterpLpL k‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨C, hC, fun τ ↦ ?_⟩
  have hlhs : Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2),
        ‖(refRTInterpL k τ : Vec2 → Vec2) x‖ ^ 2) = ‖refRTInterpLpL k τ‖ := by
    rw [refRTInterpLpL_eq_rtToL2LM, ← norm_rtToL2LM_sq, Real.sqrt_sq (norm_nonneg _)]
  have hpi_le : ‖τ‖ ≤ Real.sqrt (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (τ j))]; refine Real.sqrt_le_sqrt ?_
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hrhs : ‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 =
      (‖TauCeti.W1p.value (τ 0)‖ ^ 2 + ‖TauCeti.W1p.value (τ 1)‖ ^ 2) +
        (‖TauCeti.W1p.gradient (τ 0)‖ ^ 2 + ‖TauCeti.W1p.gradient (τ 1)‖ ^ 2) := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (τ 0),
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (τ 1)]; ring
  rw [hlhs, ← hrhs]
  exact ((refRTInterpLpL k).le_opNorm τ).trans <|
    (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one) (norm_nonneg τ)).trans
      (mul_le_mul_of_nonneg_left hpi_le hC.le)

private lemma norm_val_ofCoordW1p_le (w : W1pPair) :
    ‖HDiv2D.val (ofCoordW1p (w 0) (w 1))‖ ≤ 2 * ‖w‖ := by
  have hsq : ‖HDiv2D.val (ofCoordW1p (w 0) (w 1))‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
    rw [norm_l2_vec2_sq]
    have hae : (fun x ↦ ‖HDiv2D.val (ofCoordW1p (w 0) (w 1)) x‖ ^ 2) =ᵐ[
        volume.restrict (refOpenPolyhedron : Set Vec2)]
      fun x ↦ ((TauCeti.W1p.value (w 0) : Vec2 → ℝ) x) ^ 2 +
        ((TauCeti.W1p.value (w 1) : Vec2 → ℝ) x) ^ 2 := by
      filter_upwards [val_ofCoordW1p_ae (w 0) (w 1)] with x hx
      rw [hx, norm_vec2_sq]
    rw [integral_congr_ae hae,
      integral_add (integrable_sq_lp_real _) (integrable_sq_lp_real _),
      ← norm_l2_real_sq, ← norm_l2_real_sq]
    have h0 : ‖TauCeti.W1p.value (w 0)‖ ≤ ‖w‖ :=
      (TauCeti.W1p.norm_value_le (w 0)).trans (norm_le_pi_norm w 0)
    have h1 : ‖TauCeti.W1p.value (w 1)‖ ≤ ‖w‖ :=
      (TauCeti.W1p.norm_value_le (w 1)).trans (norm_le_pi_norm w 1)
    nlinarith [norm_nonneg (TauCeti.W1p.value (w 0)), norm_nonneg (TauCeti.W1p.value (w 1)),
      norm_nonneg w]
  nlinarith [norm_nonneg (HDiv2D.val (ofCoordW1p (w 0) (w 1))), norm_nonneg w]

private lemma ref_rtInterp_approx_errLp_ae (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    (τ : Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m)
    (q₀ q₁ : Module.polyFunSubmodule Vec2 (m - 1)) :
    let p_wkp : Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m :=
      ![polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₀,
        polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₁]
    let ew : W1pPair := fun j ↦ lowerOrderN refOpenPolyhedron hm ((τ - p_wkp) j)
    ∀ᵐ x ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      (HDiv2D.val (ofCoordW1p (ew 0) (ew 1)) - rtToL2LM k (refRTInterpL k ew)) x =
        vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
          (refRTInterpL k (fun j ↦ lowerOrderN refOpenPolyhedron hm (τ j)) : Vec2 → Vec2) x := by
  intro p_wkp ew
  let vp : physicalRTSpace k := ⟨fun x ↦ vec2 (q₀.1 x) (q₁.1 x),
    physicalBDMSpace_le_physicalRTSpace k
      (physicalBDMSpace_mono (by omega : m - 1 ≤ k) (mem_physicalBDMSpace_iff.mpr ⟨q₀.2, q₁.2⟩))⟩
  let lτ : W1pPair := fun j ↦ lowerOrderN refOpenPolyhedron hm (τ j)
  let lp : W1pPair := fun j ↦ lowerOrderN refOpenPolyhedron hm (p_wkp j)
  have hrep : refRTInterpL k lp = vp := refRTInterpL_eq_of_value_ae_eq
    (by rw [(TauCeti.Wkp.value_one (lp 0)).symm.trans (value_lowerOrderN refOpenPolyhedron hm _)]
        exact value_polyFunToWkpLM_ae refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₀)
    (by rw [(TauCeti.Wkp.value_one (lp 1)).symm.trans (value_lowerOrderN refOpenPolyhedron hm _)]
        exact value_polyFunToWkpLM_ae refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₁)
  have hew_sub : lτ - lp = ew := funext fun j ↦
    (lowerOrderN_sub refOpenPolyhedron hm (τ j) (p_wkp j)).symm
  have hval_sub : ∀ j : Fin 2, TauCeti.W1p.value (ew j) =
      TauCeti.Wkp.value m (τ j) - TauCeti.Wkp.value m (p_wkp j) := fun j ↦ by
    rw [(TauCeti.Wkp.value_one (ew j)).symm, value_lowerOrderN, ← TauCeti.Wkp.valueL_apply]
    change (TauCeti.Wkp.valueL m) (τ j - p_wkp j) = _
    rw [(TauCeti.Wkp.valueL m).map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
  have hrt_sub : refRTInterpL k ew = refRTInterpL k lτ - vp := by rw [← hew_sub, map_sub, hrep]
  filter_upwards [Lp.coeFn_sub (HDiv2D.val (ofCoordW1p (ew 0) (ew 1)))
      (rtToL2LM k (refRTInterpL k ew)),
    val_ofCoordW1p_ae (ew 0) (ew 1), rtToL2LM_ae k (refRTInterpL k ew),
    Lp.coeFn_sub (TauCeti.Wkp.value m (τ 0)) (TauCeti.Wkp.value m (p_wkp 0)),
    Lp.coeFn_sub (TauCeti.Wkp.value m (τ 1)) (TauCeti.Wkp.value m (p_wkp 1)),
    value_polyFunToWkpLM_ae refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₀,
    value_polyFunToWkpLM_ae refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₁]
    with x hsub hval hrt hs0 hs1 hp0 hp1
  have hp0' : (TauCeti.Wkp.value m (p_wkp 0) : Vec2 → ℝ) x = q₀.1 x := hp0
  have hp1' : (TauCeti.Wkp.value m (p_wkp 1) : Vec2 → ℝ) x = q₁.1 x := hp1
  have hv0x : (TauCeti.W1p.value (ew 0) : Vec2 → ℝ) x =
      (TauCeti.Wkp.value m (τ 0) : Vec2 → ℝ) x - q₀.1 x :=
    (congrArg (fun f : Lp ℝ 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) ↦
        (f : Vec2 → ℝ) x) (hval_sub 0)).trans
      ((hs0.trans (Pi.sub_apply _ _ x)).trans (by rw [hp0']))
  have hv1x : (TauCeti.W1p.value (ew 1) : Vec2 → ℝ) x =
      (TauCeti.Wkp.value m (τ 1) : Vec2 → ℝ) x - q₁.1 x :=
    (congrArg (fun f : Lp ℝ 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) ↦
        (f : Vec2 → ℝ) x) (hval_sub 1)).trans
      ((hs1.trans (Pi.sub_apply _ _ x)).trans (by rw [hp1']))
  have hrtx : (refRTInterpL k ew : Vec2 → Vec2) x =
      (refRTInterpL k lτ : Vec2 → Vec2) x - vec2 (q₀.1 x) (q₁.1 x) :=
    congrArg (fun u : physicalRTSpace k ↦ u.1 x) hrt_sub
  have herrx : (HDiv2D.val (ofCoordW1p (ew 0) (ew 1)) - rtToL2LM k (refRTInterpL k ew)) x =
      (HDiv2D.val (ofCoordW1p (ew 0) (ew 1)) : Vec2 → Vec2) x -
        (rtToL2LM k (refRTInterpL k ew) : Vec2 → Vec2) x :=
    hsub.trans (Pi.sub_apply _ _ x)
  have h1 : (HDiv2D.val (ofCoordW1p (ew 0) (ew 1)) : Vec2 → Vec2) x =
      vec2 ((TauCeti.Wkp.value m (τ 0) : Vec2 → ℝ) x - q₀.1 x)
        ((TauCeti.Wkp.value m (τ 1) : Vec2 → ℝ) x - q₁.1 x) := by
    rw [hval, hv0x, hv1x]
  have h2 : (rtToL2LM k (refRTInterpL k ew) : Vec2 → Vec2) x =
      (refRTInterpL k lτ : Vec2 → Vec2) x - vec2 (q₀.1 x) (q₁.1 x) :=
    hrt.trans hrtx
  refine (herrx.trans (congrArg₂ (· - ·) h1 h2)).trans ?_
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, vec2_zero, vec2_one]
  · ring
  · ring

/-- **Reference $W^{m, 2}$ $L^2$ approximation bound for `refRTInterpL`**
(`\label{thm:ss-ref-rt-interp-bounds}` (ii)). -/
theorem exists_ref_rtInterp_approx_bound (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ τ : Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m,
      Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2),
        ‖vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
          (refRTInterpL k (fun j ↦ lowerOrderN refOpenPolyhedron hm (τ j)) : Vec2 → Vec2) x‖ ^ 2) ≤
        C * Real.sqrt (sobolevSeminorm refOpenPolyhedron m m le_rfl (τ 0) ^ 2 +
          sobolevSeminorm refOpenPolyhedron m m le_rfl (τ 1) ^ 2) := by
  obtain ⟨C_DL, hC_DL, hDL⟩ := exists_ref_denyLions_const m hm
  let L_ord := lowerOrderNL refOpenPolyhedron hm
  let C : ℝ := ((2 + ‖refRTInterpLpL k‖) * ‖L_ord‖ + 1) * C_DL
  refine ⟨C, by positivity, fun τ ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := hDL (τ 0)
  obtain ⟨q₁, hq₁⟩ := hDL (τ 1)
  let p_wkp : Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m :=
    ![polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₀,
      polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q₁]
  let e : Fin 2 → TauCeti.Wkp volume refOpenPolyhedron 2 m := τ - p_wkp
  let ew : W1pPair := fun j ↦ lowerOrderN refOpenPolyhedron hm (e j)
  let errLp : Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
    HDiv2D.val (ofCoordW1p (ew 0) (ew 1)) - rtToL2LM k (refRTInterpL k ew)
  have hlhs : Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2),
      ‖vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
        (refRTInterpL k (fun j ↦ lowerOrderN refOpenPolyhedron hm (τ j)) : Vec2 → Vec2) x‖ ^ 2) =
      ‖errLp‖ := by
    have hsq : ‖errLp‖ ^ 2 = ∫ x in (refOpenPolyhedron : Set Vec2),
        ‖vec2 (TauCeti.Wkp.value m (τ 0) x) (TauCeti.Wkp.value m (τ 1) x) -
          (refRTInterpL k (fun j ↦ lowerOrderN refOpenPolyhedron hm (τ j)) : Vec2 → Vec2)
            x‖ ^ 2 := by
      rw [norm_l2_vec2_sq]; refine integral_congr_ae ?_
      filter_upwards [ref_rtInterp_approx_errLp_ae k m hm hmk τ q₀ q₁] with x hx; rw [hx]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hew_le : ‖ew‖ ≤ ‖L_ord‖ * ‖e‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
    change ‖lowerOrderN refOpenPolyhedron hm (e j)‖ ≤ ‖L_ord‖ * ‖e‖
    rw [lowerOrderN_def]
    exact (L_ord.le_opNorm (e j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm e j) (norm_nonneg _))
  set s0 := sobolevSeminorm refOpenPolyhedron m m le_rfl (τ 0)
  set s1 := sobolevSeminorm refOpenPolyhedron m m le_rfl (τ 1)
  have hs0_nn : 0 ≤ s0 := sobolevSeminorm_nonneg _ _ _ _ _
  have hs1_nn : 0 ≤ s1 := sobolevSeminorm_nonneg _ _ _ _ _
  have he_le : ‖e‖ ≤ C_DL * Real.sqrt (s0 ^ 2 + s1 ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    fin_cases j
    · refine hq₀.trans (mul_le_mul_of_nonneg_left ?_ hC_DL.le)
      calc s0 = Real.sqrt (s0 ^ 2) := (Real.sqrt_sq hs0_nn).symm
        _ ≤ Real.sqrt (s0 ^ 2 + s1 ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg s1))
    · refine hq₁.trans (mul_le_mul_of_nonneg_left ?_ hC_DL.le)
      calc s1 = Real.sqrt (s1 ^ 2) := (Real.sqrt_sq hs1_nn).symm
        _ ≤ Real.sqrt (s0 ^ 2 + s1 ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg s0))
  have herr_le : ‖errLp‖ ≤ (2 + ‖refRTInterpLpL k‖) * ‖ew‖ := by
    have hrt : ‖rtToL2LM k (refRTInterpL k ew)‖ ≤ ‖refRTInterpLpL k‖ * ‖ew‖ := by
      rw [← refRTInterpLpL_eq_rtToL2LM]; exact (refRTInterpLpL k).le_opNorm ew
    calc ‖errLp‖ ≤ ‖HDiv2D.val (ofCoordW1p (ew 0) (ew 1))‖ + ‖rtToL2LM k (refRTInterpL k ew)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ‖ew‖ + ‖refRTInterpLpL k‖ * ‖ew‖ := add_le_add (norm_val_ofCoordW1p_le ew) hrt
      _ = (2 + ‖refRTInterpLpL k‖) * ‖ew‖ := (add_mul _ _ _).symm
  rw [hlhs]
  calc ‖errLp‖ ≤ (2 + ‖refRTInterpLpL k‖) * (‖L_ord‖ * ‖e‖) :=
        herr_le.trans (mul_le_mul_of_nonneg_left hew_le (by positivity))
    _ = ((2 + ‖refRTInterpLpL k‖) * ‖L_ord‖) * ‖e‖ := (mul_assoc _ _ _).symm
    _ ≤ ((2 + ‖refRTInterpLpL k‖) * ‖L_ord‖ + 1) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one) (norm_nonneg e)
    _ ≤ ((2 + ‖refRTInterpLpL k‖) * ‖L_ord‖ + 1) * (C_DL * Real.sqrt (s0 ^ 2 + s1 ^ 2)) :=
        mul_le_mul_of_nonneg_left he_le (by positivity)
    _ = C * Real.sqrt (s0 ^ 2 + s1 ^ 2) := (mul_assoc _ _ _).symm

end ReferenceBrezziFortinInterpolant

end FiniteElement.SimplicialSobolev

end
