module

public import PaperLib.Geometry.Convex.PlanarStieltjes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Planar Stieltjes Boundary Curves, Reconstruction, and Polytope Jumps

This module defines the forward weighted-Stieltjes arc-length transform `Convex.arcLengthFun` on
`Convex.RecessionConvexSet (Convex.wedgeCone θ)` ($0 < \theta \le \pi / 2$), the midpoint-regular
Stieltjes boundary curve `Convex.stieltjesCurve`, and the inverse convex-set reconstruction
`Convex.reconstructConvexSet`, proving they form mutually inverse $\mathbb{R}_{\ge 0}$-semimodule
homomorphisms modulo translation together with the supporting-face diameter jump formula and the
atomic characterization of $V_\theta$-polytopes. All declarations remain strictly under standard
Lean axioms.

## Main declarations

- `Convex.RecessionConvexSet.instVAdd`, `Convex.RecessionConvexSet.instAddAction`:
  translation action of vectors on `Convex.RecessionConvexSet V`.
- `Convex.arcLengthFun`, `Convex.stieltjesCurve`, `Convex.reconstructConvexSet`: forward
  arc-length transform, Stieltjes boundary curve, inverse convex reconstruction, and mutual
  inverse and $\mathbb{R}_{\ge 0}$-semimodule homomorphism theorems
  (`Convex.arcLengthFun_reconstructConvexSet`, `Convex.reconstructConvexSet_arcLengthFun`).
- `Convex.jump_arcLengthFun_eq_diam_supportFaceSet`,
  `Convex.finite_nonSubsingleton_supportFaceSet_of_isVPolytope`,
  `Convex.measure_arcLengthFun_eq_sum_of_isVPolytope`,
  `Convex.precedes_arcLengthFun_iff_forall_diam_le_of_isVPolytope`,
  `Convex.precedes_arcLengthFun_iff_forall_exists_vadd_subset_of_isVPolytope`: supporting-face
  diameter jump formula, finite atomic measure representation for $V_\theta$-polytopes, and
  face-diameter / face-translate precedence criteria.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal ENNReal Pointwise RealInnerProductSpace

namespace Convex

private lemma bddBelow_Ioo_right {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) : BddBelow (g '' Set.Ioo t θ) :=
  ⟨g t, fun _ ⟨_, hs, h⟩ ↦ h ▸ hg ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le⟩

private lemma bddAbove_Ioo_left {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) : BddAbove (g '' Set.Ioo (-θ) t) :=
  ⟨g t, fun _ ⟨_, hs, h⟩ ↦ h ▸ hg ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le⟩

private lemma tendsto_nhdsGT_sInf_of_monotoneOn {θ : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ioo (-θ) θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto g (𝓝[>] t) (𝓝 (sInf (g '' Set.Ioo t θ))) :=
  (hg.mono (Set.Ioo_subset_Ioo_left ht.1.le)).tendsto_nhdsWithin_Ioo_right
    (Set.nonempty_Ioo.mpr ht.2) (bddBelow_Ioo_right hg ht)

private lemma tendsto_nhdsLT_sSup_of_monotoneOn {θ : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ioo (-θ) θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto g (𝓝[<] t) (𝓝 (sSup (g '' Set.Ioo (-θ) t))) :=
  (hg.mono (Set.Ioo_subset_Ioo_right ht.2.le)).tendsto_nhdsWithin_Ioo_left
    (Set.nonempty_Ioo.mpr ht.1) (bddAbove_Ioo_left hg ht)

private lemma sInf_Ioo_eq_of_tendsto {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t L : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) (h : Tendsto g (𝓝[>] t) (𝓝 L)) :
    sInf (g '' Set.Ioo t θ) = L :=
  tendsto_nhds_unique (tendsto_nhdsGT_sInf_of_monotoneOn hg ht) h

private lemma sSup_Ioo_eq_of_tendsto {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t L : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) (h : Tendsto g (𝓝[<] t) (𝓝 L)) :
    sSup (g '' Set.Ioo (-θ) t) = L :=
  tendsto_nhds_unique (tendsto_nhdsLT_sSup_of_monotoneOn hg ht) h

/-- Midpoint-regular monotone functions on `Set.Ioo (-θ) θ` vanishing at `0` and extended by `0`
outside `Set.Ioo (-θ) θ`. -/
private lemma tendsto_measure_iInter_zero_Ioc {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (fun s ↦ μ.real (Set.Ioc t s)) (𝓝[>] t) (𝓝 0) := by
  let b := (t + θ) / 2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  let seq : ℕ → Set ℝ := fun n ↦ Set.Ioc t (t + (b - t) / ((n : ℝ) + 1))
  have hemp : (⋂ n : ℕ, seq n) = ∅ := by
    ext x; simp only [seq, Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
      not_forall]
    by_cases hxt : t < x
    · obtain ⟨n, hn⟩ := exists_nat_gt ((b - t) / (x - t))
      exact ⟨n, fun h ↦ by
        have h1 := (div_lt_iff₀ (sub_pos.mpr hxt)).mp hn
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by nlinarith [sub_pos.mpr hxt] : b - t < (x - t) * ((n : ℝ) + 1))
        linarith [h.2]⟩
    · exact ⟨0, fun h ↦ hxt h.1⟩
  have hm := tendsto_measure_iInter_atTop (μ := μ) (s := seq) (fun _ ↦ nullMeasurableSet_Ioc)
    (fun m n hmn ↦ Set.Ioc_subset_Ioc_right (add_le_add_right
      (div_le_div_of_nonneg_left (sub_pos.mpr htb).le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) t))
    ⟨0, ne_top_of_le_ne_top (hfin t b ht.1 (by dsimp [b]; linarith [ht.2])) (measure_mono
      fun x hx ↦ ⟨hx.1.le, by
        have hx2 : x ≤ t + (b - t) / ((0 : ℕ) + 1 : ℝ) := hx.2
        norm_num at hx2; linarith⟩)⟩
  rw [hemp, measure_empty] at hm
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_nhds_zero.mpr ?_)
  intro ε hε; obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hm ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t
    (div_pos (sub_pos.mpr htb) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))] with s hs
  exact (measure_mono (Set.Ioc_subset_Ioc_right hs.2.le)).trans hN

private lemma tendsto_measure_iInter_zero_Ico {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (fun s ↦ μ.real (Set.Ico s t)) (𝓝[<] t) (𝓝 0) := by
  let a := (-θ + t) / 2
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  let seq : ℕ → Set ℝ := fun n ↦ Set.Ico (t - (t - a) / ((n : ℝ) + 1)) t
  have hemp : (⋂ n : ℕ, seq n) = ∅ := by
    ext x; simp only [seq, Set.mem_iInter, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
      not_forall]
    by_cases hxt : x < t
    · obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / (t - x))
      exact ⟨n, fun h ↦ by
        have h1 := (div_lt_iff₀ (sub_pos.mpr hxt)).mp hn
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by nlinarith [sub_pos.mpr hxt] : t - a < (t - x) * ((n : ℝ) + 1))
        linarith [h.1]⟩
    · exact ⟨0, fun h ↦ hxt h.2⟩
  have hm := tendsto_measure_iInter_atTop (μ := μ) (s := seq) (fun _ ↦ nullMeasurableSet_Ico)
    (fun m n hmn ↦ Set.Ico_subset_Ico_left (sub_le_sub_left
      (div_le_div_of_nonneg_left (sub_pos.mpr hat).le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) t))
    ⟨0, ne_top_of_le_ne_top (hfin a t (by dsimp [a]; linarith [ht.1]) ht.2) (measure_mono fun x hx ↦
      ⟨by have hx1 : t - (t - a) / ((0 : ℕ) + 1 : ℝ) ≤ x := hx.1; norm_num at hx1; linarith,
        hx.2.le⟩)⟩
  rw [hemp, measure_empty] at hm
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_nhds_zero.mpr ?_)
  intro ε hε; obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hm ε hε).exists
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self t
    (div_pos (sub_pos.mpr hat) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))] with s hs
  exact (measure_mono (Set.Ico_subset_Ico_left hs.1.le)).trans hN

private lemma measureReal_union_dom {μ : Measure ℝ} {A B C : Set ℝ} (hAB : Disjoint A B)
    (hB : MeasurableSet B) (hC : μ C ≠ ⊤) (hAC : A ⊆ C) (hBC : B ⊆ C) :
    μ.real (A ∪ B) = μ.real A + μ.real B :=
  measureReal_union hAB hB (ne_top_of_le_ne_top hC (measure_mono hAC))
    (ne_top_of_le_ne_top hC (measure_mono hBC))

private lemma measureReal_Ioo_add_half_le_Ioc {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤)
    {t s : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) (hs : s ∈ Set.Ioo (-θ) θ) (hts : t < s) :
    μ.real (Set.Ioo t s) + (1 / 2 : ℝ) * μ.real {s} ≤ μ.real (Set.Ioc t s) := by
  rw [← Set.Ioo_union_right hts, measureReal_union_dom (by simp) (measurableSet_singleton s)
    (hfin t s ht.1 hs.2) Set.Ioo_subset_Icc_self (Set.singleton_subset_iff.mpr ⟨hts.le, le_rfl⟩)]
  linarith [measureReal_nonneg (μ := μ) (s := {s})]

private lemma measureReal_half_add_Ioo_le_Ico {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Set.Ioo (-θ) θ) (ht : t ∈ Set.Ioo (-θ) θ) (hst : s < t) :
    (1 / 2 : ℝ) * μ.real {s} + μ.real (Set.Ioo s t) ≤ μ.real (Set.Ico s t) := by
  rw [← Set.Ioo_union_left hst, measureReal_union_dom (by simp) (measurableSet_singleton s)
    (hfin s t hs.1 ht.2) Set.Ioo_subset_Icc_self (Set.singleton_subset_iff.mpr ⟨le_rfl, hst.le⟩)]
  linarith [measureReal_nonneg (μ := μ) (s := {s})]


/-! ### 3. Forward arc-length transform, Stieltjes curve, and convex reconstruction -/

section TransformsAndDuality

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Translation action of `E` on `Convex.RecessionConvexSet V`. -/
instance RecessionConvexSet.instVAdd {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {V : PointedCone ℝ E} :
    VAdd E (RecessionConvexSet V) where
  vadd v A := {
    carrier := v +ᵥ (A : Set E)
    nonempty' := A.nonempty.vadd_set
    isClosed' := A.isClosed.vadd v
    convex' := A.convex.vadd v
    recessionCone_eq' := by
      conv_rhs => rw [← A.recessionCone_eq]
      ext w; simp only [Set.mem_recessionCone, Set.mem_vadd_set, vadd_eq_add]
      refine ⟨fun hw x hx r hr ↦ ?_, fun hw z ⟨x, hx, hzx⟩ r hr ↦ ?_⟩
      · obtain ⟨y, hy, hvy⟩ := hw (v + x) ⟨x, hx, rfl⟩ r hr
        rw [add_assoc] at hvy
        have hxy : y = x + r • w := add_left_cancel hvy
        rwa [← hxy]
      · refine ⟨x + r • w, hw x hx r hr, ?_⟩
        rw [← hzx, add_assoc]
  }

@[simp] theorem RecessionConvexSet.coe_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {V : PointedCone ℝ E}
    (v : E) (A : RecessionConvexSet V) :
    ((v +ᵥ A : RecessionConvexSet V) : Set E) = v +ᵥ (A : Set E) := by rfl

instance RecessionConvexSet.instAddAction {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {V : PointedCone ℝ E} :
    AddAction E (RecessionConvexSet V) where
  zero_vadd _ := RecessionConvexSet.ext (by simp)
  add_vadd _ _ _ := RecessionConvexSet.ext (by simp [add_vadd])

private lemma cos_pos_Ioo {θ s : ℝ} (hθpi : θ ≤ Real.pi / 2) (hs : s ∈ Set.Ioo (-θ) θ) :
    0 < Real.cos s :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma inner_e2_eq (x : E2) : ⟪x, !₂[0, 1]⟫ = x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

private noncomputable def secondCoordArcLength (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) : PlanarArcLength θ where
  toFun t := by
    classical
    exact if t ∈ Set.Ioo (-θ) θ then boundaryMidpoint θ A t 1 - boundaryMidpoint θ A 0 1 else 0
  monotoneOn' _ ht₁ _ ht₂ hle := by
    classical
    simp only [ht₁, ht₂, ↓reduceIte]
    have hm := monotoneOn_boundaryMidpoint_second hθ0 hθpi A ht₁ ht₂ hle
    simp only [inner_e2_eq] at hm; linarith
  map_zero' := by classical simp [neg_lt_zero.mpr hθ0, hθ0]
  midpoint_reg' t ht := by
    classical
    let g : ℝ → ℝ := fun s ↦
      if s ∈ Set.Ioo (-θ) θ then boundaryMidpoint θ A s 1 - boundaryMidpoint θ A 0 1 else 0
    have hm : MonotoneOn g (Set.Ioo (-θ) θ) := fun _ hs₁ _ hs₂ hle ↦ by
      dsimp only [g]; simp only [hs₁, hs₂, ↓reduceIte]
      have h := monotoneOn_boundaryMidpoint_second hθ0 hθpi A hs₁ hs₂ hle
      simp only [inner_e2_eq] at h; linarith
    have hp : Continuous (fun x : E2 ↦ x 1 - boundaryMidpoint θ A 0 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const
    have hgt : Tendsto g (𝓝[>] t) _ :=
      ((hp.tendsto _).comp (tendsto_boundaryMidpoint_nhdsGT hθ0 hθpi A ht)).congr'
        (by filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
            simp [g, Set.mem_Ioo, ht.1.trans hs.1, hs.2])
    have hlt : Tendsto g (𝓝[<] t) _ :=
      ((hp.tendsto _).comp (tendsto_boundaryMidpoint_nhdsLT hθ0 hθpi A ht)).congr'
        (by filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
            simp [g, Set.mem_Ioo, hs.1, hs.2.trans ht.2])
    change g t = (sInf (g '' Set.Ioo t θ) + sSup (g '' Set.Ioo (-θ) t)) / 2
    rw [sInf_Ioo_eq_of_tendsto hm ht hgt, sSup_Ioo_eq_of_tendsto hm ht hlt]
    simp only [g, ht, ↓reduceIte, boundaryMidpoint_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  eq_zero_of_notMem' t ht := by classical simp [ht]

private lemma secondCoord_tendsto_nhdsGT {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (secondCoordArcLength θ hθ0 hθpi A : ℝ → ℝ) (𝓝[>] t)
      (𝓝 ((sSup ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set E2) (unitDir t)) • unitNormal t +
        sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set E2)) • unitDir t) 1 -
        boundaryMidpoint θ A 0 1)) := by
  classical
  have hp : Continuous (fun x : E2 ↦ x 1 - boundaryMidpoint θ A 0 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const
  refine ((hp.tendsto _).comp (tendsto_boundaryMidpoint_nhdsGT hθ0 hθpi A ht)).congr'
    (Eventually.mono (Ioo_mem_nhdsGT ht.2) fun _ hs ↦ ?_)
  change _ = if _ ∈ Set.Ioo (-θ) θ then _ else _
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨ht.1.trans hs.1, hs.2⟩).elim]; rfl

private lemma secondCoord_tendsto_nhdsLT {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (secondCoordArcLength θ hθ0 hθpi A : ℝ → ℝ) (𝓝[<] t)
      (𝓝 ((sInf ((fun x ↦ ⟪x, unitNormal t⟫) ''
          supportFaceSet (A : Set E2) (unitDir t)) • unitNormal t +
        sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A : Set E2)) • unitDir t) 1 -
        boundaryMidpoint θ A 0 1)) := by
  classical
  have hp : Continuous (fun x : E2 ↦ x 1 - boundaryMidpoint θ A 0 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const
  refine ((hp.tendsto _).comp (tendsto_boundaryMidpoint_nhdsLT hθ0 hθpi A ht)).congr'
    (Eventually.mono (Ioo_mem_nhdsLT ht.1) fun _ hs ↦ ?_)
  change _ = if _ ∈ Set.Ioo (-θ) θ then _ else _
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hs.1, hs.2.trans ht.2⟩).elim]; rfl

private lemma secondCoordArcLength_apply_of_mem {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    secondCoordArcLength θ hθ0 hθpi A t =
      boundaryMidpoint θ A t 1 - boundaryMidpoint θ A 0 1 := by
  change (if t ∈ Set.Ioo (-θ) θ then _ else _) = _; split_ifs; rfl

private lemma withDensity_inv_cos_props {θ : ℝ} (hθpi : θ ≤ Real.pi / 2) {ν : Measure ℝ}
    (hsupp : ν (Set.Ioo (-θ) θ)ᶜ = 0)
    (hfin : ∀ a b, -θ < a → b < θ → ν (Set.Icc a b) ≠ ⊤) :
    let α := ν.withDensity (fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹)
    α (Set.Ioo (-θ) θ)ᶜ = 0 ∧ ∀ a b, -θ < a → b < θ → α (Set.Icc a b) ≠ ⊤ := by
  refine ⟨by rw [withDensity_apply _ isOpen_Ioo.measurableSet.compl,
    Measure.restrict_eq_zero.mpr hsupp, lintegral_zero_measure], fun a b ha hb ↦ ?_⟩
  rcases lt_or_ge b a with hba | hab
  · simp [Set.Icc_eq_empty (not_le.mpr hba)]
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ContinuousOn.inv₀ Real.continuous_cos.continuousOn fun s (hs : s ∈ Set.Icc a b) ↦
        (cos_pos_Ioo hθpi ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩).ne')
    rw [withDensity_apply _ measurableSet_Icc]
    have hle : ∫⁻ s in Set.Icc a b, ENNReal.ofReal (Real.cos s)⁻¹ ∂ν ≤
        ∫⁻ _ in Set.Icc a b, ENNReal.ofReal C ∂ν :=
      setLIntegral_mono measurable_const fun s hs ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hC s hs))
    rw [setLIntegral_const] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin a b ha hb)) hle

/-- Forward planar arc-length function `f_A ∈ PlanarArcLength θ` of
`A : RecessionConvexSet (wedgeCone θ)` (`0 < θ ≤ π / 2`), defined by weighting the Stieltjes
measure of `t ↦ boundaryMidpoint θ A t 1 - boundaryMidpoint θ A 0 1` by `(Real.cos s)⁻¹`. -/
noncomputable def arcLengthFun (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) : PlanarArcLength θ :=
  PlanarArcLength.ofMeasure hθ0
    ((secondCoordArcLength θ hθ0 hθpi A).measure.withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹))

private lemma measure_arcLengthFun (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) :
    (arcLengthFun θ hθ0 hθpi A).measure =
      (secondCoordArcLength θ hθ0 hθpi A).measure.withDensity
        (fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹) := by
  have hp := withDensity_inv_cos_props hθpi
    (secondCoordArcLength θ hθ0 hθpi A).measure_compl_Ioo
    (fun _ _ ha hb ↦ (secondCoordArcLength θ hθ0 hθpi A).measure_Icc_ne_top ha hb)
  exact PlanarArcLength.measure_ofMeasure hθ0 hp.1 hp.2

@[simp] theorem arcLengthFun_zero (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    arcLengthFun θ hθ0 hθpi 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  have hy : secondCoordArcLength θ hθ0 hθpi 0 = 0 := PlanarArcLength.ext_on_Ioo fun _ ht ↦ by
    rw [secondCoordArcLength_apply_of_mem hθ0 hθpi 0 ht, boundaryMidpoint_zero hθ0 hθpi ht,
      boundaryMidpoint_zero hθ0 hθpi h0]; simp
  rw [arcLengthFun, hy, PlanarArcLength.measure_zero,
    show (0 : Measure ℝ).withDensity (fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹) = 0 from by simp,
    ← PlanarArcLength.measure_zero (θ := θ), PlanarArcLength.ofMeasure_measure]

theorem arcLengthFun_add (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A B : RecessionConvexSet (wedgeCone θ)) :
    arcLengthFun θ hθ0 hθpi (A + B) = arcLengthFun θ hθ0 hθpi A + arcLengthFun θ hθ0 hθpi B := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  have hy : secondCoordArcLength θ hθ0 hθpi (A + B) =
      secondCoordArcLength θ hθ0 hθpi A + secondCoordArcLength θ hθ0 hθpi B :=
    PlanarArcLength.ext_on_Ioo fun t ht ↦ by
      simp only [PlanarArcLength.add_apply, secondCoordArcLength_apply_of_mem hθ0 hθpi _ ht,
        boundaryMidpoint_add hθ0 hθpi A B ht, boundaryMidpoint_add hθ0 hθpi A B h0,
        PiLp.add_apply]; ring
  rw [← PlanarArcLength.ofMeasure_measure hθ0 (arcLengthFun θ hθ0 hθpi (A + B)),
    ← PlanarArcLength.ofMeasure_measure hθ0
      (arcLengthFun θ hθ0 hθpi A + arcLengthFun θ hθ0 hθpi B),
    measure_arcLengthFun, hy, PlanarArcLength.measure_add, withDensity_add_measure,
    PlanarArcLength.measure_add, measure_arcLengthFun, measure_arcLengthFun]

theorem arcLengthFun_smul (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (c : ℝ≥0) (A : RecessionConvexSet (wedgeCone θ)) :
    arcLengthFun θ hθ0 hθpi (c • A) = c • arcLengthFun θ hθ0 hθpi A := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  have hy : secondCoordArcLength θ hθ0 hθpi (c • A) = c • secondCoordArcLength θ hθ0 hθpi A :=
    PlanarArcLength.ext_on_Ioo fun t ht ↦ by
      simp only [PlanarArcLength.smul_apply, secondCoordArcLength_apply_of_mem hθ0 hθpi _ ht,
        boundaryMidpoint_smul hθ0 hθpi c A ht, boundaryMidpoint_smul hθ0 hθpi c A h0,
        PiLp.smul_apply, smul_eq_mul]; ring
  rw [← PlanarArcLength.ofMeasure_measure hθ0 (arcLengthFun θ hθ0 hθpi (c • A)),
    ← PlanarArcLength.ofMeasure_measure hθ0 (c • arcLengthFun θ hθ0 hθpi A),
    measure_arcLengthFun, hy, PlanarArcLength.measure_smul, PlanarArcLength.measure_smul,
    measure_arcLengthFun]
  congr 1; exact withDensity_smul_measure (c : ℝ≥0∞) _

theorem arcLengthFun_vadd (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (v : EuclideanSpace ℝ (Fin 2)) (A : RecessionConvexSet (wedgeCone θ)) :
    arcLengthFun θ hθ0 hθpi (v +ᵥ A) = arcLengthFun θ hθ0 hθpi A := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  have hy : secondCoordArcLength θ hθ0 hθpi (v +ᵥ A) = secondCoordArcLength θ hθ0 hθpi A :=
    PlanarArcLength.ext_on_Ioo fun t ht ↦ by
      simp only [secondCoordArcLength_apply_of_mem hθ0 hθpi _ ht,
        boundaryMidpoint_vadd hθ0 hθpi A (v +ᵥ A) v (RecessionConvexSet.coe_vadd v A) ht,
        boundaryMidpoint_vadd hθ0 hθpi A (v +ᵥ A) v (RecessionConvexSet.coe_vadd v A) h0,
        PiLp.add_apply]; ring
  simp [arcLengthFun, hy]

/-- Midpoint-regular Stieltjes boundary curve `S_f : ℝ → EuclideanSpace ℝ (Fin 2)` associated to
`f : PlanarArcLength θ` (vanishing at `0` and outside `Set.Ioo (-θ) θ`). -/
noncomputable def stieltjesCurve (θ : ℝ) (f : PlanarArcLength θ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if t ∈ Set.Ioo (-θ) θ then
    if 0 < t then
      ((1 / 2 : ℝ) * f.measure.real {0}) • unitNormal 0 +
        (∫ s in Set.Ioo 0 t, unitNormal s ∂f.measure) +
        ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t
    else if t < 0 then
      -(((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t +
        (∫ s in Set.Ioo t 0, unitNormal s ∂f.measure) +
        ((1 / 2 : ℝ) * f.measure.real {0}) • unitNormal 0)
    else 0
  else 0

@[simp] theorem stieltjesCurve_zero_arg (θ : ℝ) (f : PlanarArcLength θ) :
    stieltjesCurve θ f 0 = 0 := by classical simp [stieltjesCurve]

@[simp] theorem stieltjesCurve_zero (θ : ℝ) (t : ℝ) :
    stieltjesCurve θ 0 t = 0 := by classical simp [stieltjesCurve, Measure.real]

private lemma integrableOn_Ioo_of_continuousOn {a b : ℝ} {μ : Measure ℝ}
    (hfin : μ (Set.Icc a b) ≠ ⊤) {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopologyEither ℝ F] {g : ℝ → F} (hg : ContinuousOn g (Set.Icc a b)) :
    IntegrableOn g (Set.Ioo a b) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact IntegrableOn.of_bound
    (lt_of_le_of_lt (measure_mono Set.Ioo_subset_Icc_self) hfin.lt_top)
    ((hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet) C
    (ae_restrict_of_forall_mem isOpen_Ioo.measurableSet fun s hs ↦ hC s ⟨hs.1.le, hs.2.le⟩)

private lemma setIntegral_Ioo_unitNormal_split {θ a b c : ℝ} (f : PlanarArcLength θ)
    (ha : -θ < a) (hab : a < b) (hbc : b < c) (hc : c < θ) :
    ∫ s in Set.Ioo a c, unitNormal s ∂f.measure =
      (∫ s in Set.Ioo a b, unitNormal s ∂f.measure) +
        f.measure.real {b} • unitNormal b +
        (∫ s in Set.Ioo b c, unitNormal s ∂f.measure) := by
  have hun : Set.Ioo a c = (Set.Ioo a b ∪ {b}) ∪ Set.Ioo b c := by
    rw [Set.Ioo_union_right hab, Set.Ioc_union_Ioo_eq_Ioo hab.le hbc]
  have hd1 : Disjoint (Set.Ioo a b) {b} :=
    Set.disjoint_singleton_right.mpr fun (h : b ∈ Set.Ioo a b) ↦ lt_irrefl b h.2
  have hd2 : Disjoint (Set.Ioo a b ∪ {b}) (Set.Ioo b c) := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl _ (h1.2.trans h2.1),
      Set.disjoint_singleton_left.mpr fun (h : b ∈ Set.Ioo b c) ↦ lt_irrefl b h.1⟩
  have hint_ab := integrableOn_Ioo_of_continuousOn (f.measure_Icc_ne_top ha (hbc.trans hc))
    continuous_unitNormal.continuousOn
  have hint_bc := integrableOn_Ioo_of_continuousOn (f.measure_Icc_ne_top (ha.trans hab) hc)
    continuous_unitNormal.continuousOn
  have hb_lt : f.measure {b} < ∞ := lt_of_le_of_lt
    (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Icc.mpr ⟨hab.le, hbc.le⟩)))
    (f.measure_Icc_ne_top ha hc).lt_top
  have hint_b : IntegrableOn unitNormal {b} f.measure := integrableOn_singleton
  have hpt : ∫ s in ({b} : Set ℝ), unitNormal s ∂f.measure = f.measure.real {b} • unitNormal b :=
    integral_singleton unitNormal b
  rw [hun, setIntegral_union hd2 isOpen_Ioo.measurableSet (hint_ab.union hint_b) hint_bc,
    setIntegral_union hd1 (measurableSet_singleton b) hint_ab hint_b, hpt]

/-- Increment formula for `Convex.stieltjesCurve` on `-θ < t₁ < t₂ < θ`. -/
theorem stieltjesCurve_sub {θ : ℝ} (f : PlanarArcLength θ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-θ) θ) (ht₂ : t₂ ∈ Set.Ioo (-θ) θ) (hlt : t₁ < t₂) :
    stieltjesCurve θ f t₂ - stieltjesCurve θ f t₁ =
      ((1 / 2 : ℝ) * f.measure.real {t₁}) • unitNormal t₁ +
        (∫ s in Set.Ioo t₁ t₂, unitNormal s ∂f.measure) +
        ((1 / 2 : ℝ) * f.measure.real {t₂}) • unitNormal t₂ := by
  classical
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨by linarith [ht₁.1, ht₁.2], by linarith [ht₁.1, ht₁.2]⟩
  simp only [stieltjesCurve, ht₁, ht₂, ↓reduceIte]
  rcases lt_trichotomy 0 t₁ with h01 | rfl | h10
  · simp only [h01, h01.trans hlt, ↓reduceIte,
      setIntegral_Ioo_unitNormal_split f h0.1 h01 hlt ht₂.2]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [hlt]
  · rcases lt_trichotomy 0 t₂ with h02 | rfl | h20
    · simp only [h02, not_lt.mpr h10.le, h10, ↓reduceIte,
        setIntegral_Ioo_unitNormal_split f ht₁.1 h10 h02 ht₂.2]
      ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    · simp [not_lt.mpr hlt.le, hlt]
    · simp only [not_lt.mpr h20.le, h20, not_lt.mpr h10.le, h10, ↓reduceIte,
        setIntegral_Ioo_unitNormal_split f ht₁.1 hlt h20 h0.2]
      ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring

private lemma norm_integral_unitNormal_le {θ a b : ℝ} (f : PlanarArcLength θ) :
    ‖∫ u in Set.Ioo a b, unitNormal u ∂f.measure‖ ≤ f.measure.real (Set.Ioo a b) :=
  (norm_integral_le_integral_norm _).trans_eq (by simp [norm_unitNormal])

private lemma tendsto_stieltjesCurve_nhdsGT {θ : ℝ} (f : PlanarArcLength θ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (stieltjesCurve θ f) (𝓝[>] t)
      (𝓝 (stieltjesCurve θ f t + ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t)) := by
  have hfin : ∀ a b, -θ < a → b < θ → f.measure (Set.Icc a b) ≠ ⊤ :=
    fun _ _ ha hb ↦ f.measure_Icc_ne_top ha hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_iInter_zero_Ioc hfin ht) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  have hs_oo : s ∈ Set.Ioo (-θ) θ := ⟨ht.1.trans hs.1, hs.2⟩
  have hdiff : stieltjesCurve θ f s -
      (stieltjesCurve θ f t + ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t) =
      (∫ u in Set.Ioo t s, unitNormal u ∂f.measure) +
        ((1 / 2 : ℝ) * f.measure.real {s}) • unitNormal s := by
    have hi := fun i ↦ congr_arg (fun z : E2 ↦ z i) (stieltjesCurve_sub f ht hs_oo hs.1)
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith [hi i]
  rw [hdiff]
  refine (norm_add_le _ _).trans ((add_le_add (norm_integral_unitNormal_le f) ?_).trans
    (measureReal_Ioo_add_half_le_Ioc hfin ht hs_oo hs.1))
  rw [norm_smul, norm_unitNormal, mul_one, Real.norm_of_nonneg (by positivity)]

private lemma tendsto_stieltjesCurve_nhdsLT {θ : ℝ} (f : PlanarArcLength θ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (stieltjesCurve θ f) (𝓝[<] t)
      (𝓝 (stieltjesCurve θ f t - ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t)) := by
  have hfin : ∀ a b, -θ < a → b < θ → f.measure (Set.Icc a b) ≠ ⊤ :=
    fun _ _ ha hb ↦ f.measure_Icc_ne_top ha hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_iInter_zero_Ico hfin ht) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  have hs_oo : s ∈ Set.Ioo (-θ) θ := ⟨hs.1, hs.2.trans ht.2⟩
  have hdiff : stieltjesCurve θ f s -
      (stieltjesCurve θ f t - ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t) =
      -(((1 / 2 : ℝ) * f.measure.real {s}) • unitNormal s +
        (∫ u in Set.Ioo s t, unitNormal u ∂f.measure)) := by
    have hi := fun i ↦ congr_arg (fun z : E2 ↦ z i) (stieltjesCurve_sub f hs_oo ht hs.2)
    ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hi ⊢; linarith [hi i]
  rw [hdiff, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add ?_ (norm_integral_unitNormal_le f)).trans
    (measureReal_half_add_Ioo_le_Ico hfin hs_oo ht hs.2))
  rw [norm_smul, norm_unitNormal, mul_one, Real.norm_of_nonneg (by positivity)]

private lemma stieltjesCurve_arcLengthFun_step {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (-θ) θ)
    (hs₂ : s₂ ∈ Set.Ioo (-θ) θ) (hle : s₁ ≤ s₂) :
    let yA := secondCoordArcLength θ hθ0 hθpi A
    let fA := arcLengthFun θ hθ0 hθpi A
    (stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁) 1 =
        (boundaryMidpoint θ A s₂ - boundaryMidpoint θ A s₁) 1 ∧
      |((boundaryMidpoint θ A s₂ - boundaryMidpoint θ A s₁) 0) -
        ((stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁) 0)| ≤
        (Real.tan s₂ - Real.tan s₁) * (yA s₂ - yA s₁) := by
  intro yA fA
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hfin_y : ∀ a b, -θ < a → b < θ → yA.measure (Set.Icc a b) ≠ ⊤ :=
      fun _ _ ha hb ↦ yA.measure_Icc_ne_top ha hb
    have hpt {r : ℝ} (hr : r ∈ Set.Ioo (-θ) θ) :
        fA.measure.real {r} = (Real.cos r)⁻¹ * yA.measure.real {r} := by
      rw [Measure.real, show fA = arcLengthFun θ hθ0 hθpi A from rfl,
        measure_arcLengthFun, withDensity_apply _ (measurableSet_singleton r),
        lintegral_singleton, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (cos_pos_Ioo hθpi hr).le)]; rfl
    have hint : ∫ s in Set.Ioo s₁ s₂, unitNormal s ∂fA.measure =
        ∫ s in Set.Ioo s₁ s₂, (Real.cos s)⁻¹ • unitNormal s ∂yA.measure := by
      have hwd := setIntegral_withDensity_eq_setIntegral_toReal_smul
        (μ := yA.measure) (s := Set.Ioo s₁ s₂) (f := fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹)
        (ENNReal.measurable_ofReal.comp Real.continuous_cos.measurable.inv)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) unitNormal isOpen_Ioo.measurableSet
      rw [show fA = arcLengthFun θ hθ0 hθpi A from rfl, measure_arcLengthFun, hwd]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs ↦ by
        simp [ENNReal.toReal_ofReal
          (inv_nonneg.mpr (cos_pos_Ioo hθpi ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩).le)]
    have hdecomp : stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁ =
        ((1 / 2 : ℝ) * yA.measure.real {s₁} * (Real.cos s₁)⁻¹) • unitNormal s₁ +
          (∫ s in Set.Ioo s₁ s₂, (Real.cos s)⁻¹ • unitNormal s ∂yA.measure) +
          ((1 / 2 : ℝ) * yA.measure.real {s₂} * (Real.cos s₂)⁻¹) • unitNormal s₂ := by
      rw [stieltjesCurve_sub _ hs₁ hs₂ hlt, hpt hs₁, hpt hs₂, hint]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hy_sub : (1 / 2 : ℝ) * yA.measure.real {s₁} + yA.measure.real (Set.Ioo s₁ s₂) +
        (1 / 2 : ℝ) * yA.measure.real {s₂} = yA s₂ - yA s₁ :=
      (yA.sub_eq_measureReal hs₁ hs₂ hlt).symm
    have hint_w := integrableOn_Ioo_of_continuousOn (hfin_y s₁ s₂ hs₁.1 hs₂.2)
      ((ContinuousOn.inv₀ Real.continuous_cos.continuousOn fun s (hs : s ∈ Set.Icc s₁ s₂) ↦
        (cos_pos_Ioo hθpi ⟨hs₁.1.trans_le hs.1, hs.2.trans_lt hs₂.2⟩).ne').smul
        continuous_unitNormal.continuousOn)
    have h1 : (stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁) 1 =
        (boundaryMidpoint θ A s₂ - boundaryMidpoint θ A s₁) 1 := by
      have hp1 := (EuclideanSpace.proj (1 : Fin 2)).integral_comp_comm hint_w
      change (∫ s in Set.Ioo s₁ s₂, ((Real.cos s)⁻¹ • unitNormal s) 1 ∂yA.measure) =
        (∫ s in Set.Ioo s₁ s₂, (Real.cos s)⁻¹ • unitNormal s ∂yA.measure) 1 at hp1
      have h1_int : (∫ s in Set.Ioo s₁ s₂, ((Real.cos s)⁻¹ • unitNormal s) 1 ∂yA.measure) =
          yA.measure.real (Set.Ioo s₁ s₂) := by
        rw [setIntegral_congr_fun (g := fun _ : ℝ ↦ (1 : ℝ)) isOpen_Ioo.measurableSet
          fun s hs ↦ by simp [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀
            (cos_pos_Ioo hθpi ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩).ne']]
        simp
      rw [hdecomp]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        unitNormal_apply_one]
      rw [← hp1, h1_int, mul_assoc _ (Real.cos s₁)⁻¹, mul_assoc _ (Real.cos s₂)⁻¹,
        inv_mul_cancel₀ (cos_pos_Ioo hθpi hs₁).ne', inv_mul_cancel₀ (cos_pos_Ioo hθpi hs₂).ne',
        mul_one, mul_one, hy_sub, secondCoordArcLength_apply_of_mem hθ0 hθpi A hs₁,
        secondCoordArcLength_apply_of_mem hθ0 hθpi A hs₂]; ring
    refine ⟨h1, ?_⟩
    have hp0 := (EuclideanSpace.proj (0 : Fin 2)).integral_comp_comm hint_w
    change (∫ s in Set.Ioo s₁ s₂, ((Real.cos s)⁻¹ • unitNormal s) 0 ∂yA.measure) =
      (∫ s in Set.Ioo s₁ s₂, (Real.cos s)⁻¹ • unitNormal s ∂yA.measure) 0 at hp0
    have htan_eq {s : ℝ} : (Real.cos s)⁻¹ * (-Real.sin s) = -Real.tan s := by
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]; ring
    have h0_int : (∫ s in Set.Ioo s₁ s₂, ((Real.cos s)⁻¹ • unitNormal s) 0 ∂yA.measure) =
        ∫ s in Set.Ioo s₁ s₂, -Real.tan s ∂yA.measure :=
      setIntegral_congr_fun isOpen_Ioo.measurableSet fun s _ ↦ by
        simp [PiLp.smul_apply, smul_eq_mul, htan_eq]
    have hint_ntan := integrableOn_Ioo_of_continuousOn (hfin_y s₁ s₂ hs₁.1 hs₂.2)
      ((Real.continuousOn_tan_Ioo.mono fun s hs ↦
        ⟨by linarith [hs₁.1, hs.1, hθpi], by linarith [hs₂.2, hs.2, hθpi]⟩).neg)
    have htan_mono {u v : ℝ} (hu : -(Real.pi / 2) < u) (hv : v < Real.pi / 2) (huv : u ≤ v) :
        Real.tan u ≤ Real.tan v :=
      Real.strictMonoOn_tan.monotoneOn ⟨hu, huv.trans_lt hv⟩ ⟨hu.trans_le huv, hv⟩ huv
    have hlo_int : -Real.tan s₂ * yA.measure.real (Set.Ioo s₁ s₂) ≤
        ∫ s in Set.Ioo s₁ s₂, -Real.tan s ∂yA.measure := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        setIntegral_mono_on (integrableOn_Ioo_of_continuousOn (hfin_y s₁ s₂ hs₁.1 hs₂.2)
          continuousOn_const) hint_ntan isOpen_Ioo.measurableSet fun s hs ↦
          neg_le_neg (htan_mono (by linarith [hs₁.1, hs.1, hθpi])
            (by linarith [hs₂.2, hθpi]) hs.2.le)
    have hhi_int : ∫ s in Set.Ioo s₁ s₂, -Real.tan s ∂yA.measure ≤
        -Real.tan s₁ * yA.measure.real (Set.Ioo s₁ s₂) := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        setIntegral_mono_on hint_ntan (integrableOn_Ioo_of_continuousOn
          (hfin_y s₁ s₂ hs₁.1 hs₂.2) continuousOn_const) isOpen_Ioo.measurableSet fun s hs ↦
          neg_le_neg (htan_mono (by linarith [hs₁.1, hθpi])
            (by linarith [hs₂.2, hs.2, hθpi]) hs.1.le)
    have hs0_eq : (stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁) 0 =
        (1 / 2 : ℝ) * yA.measure.real {s₁} * (-Real.tan s₁) +
          (∫ s in Set.Ioo s₁ s₂, -Real.tan s ∂yA.measure) +
          (1 / 2 : ℝ) * yA.measure.real {s₂} * (-Real.tan s₂) := by
      rw [hdecomp]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitNormal_apply_zero]
      rw [← hp0, h0_int, mul_assoc _ (Real.cos s₁)⁻¹, mul_assoc _ (Real.cos s₂)⁻¹,
        htan_eq, htan_eq]
    have htan12 := htan_mono (by linarith [hs₁.1, hθpi]) (by linarith [hs₂.2, hθpi]) hlt.le
    have hs_lo : -Real.tan s₂ * (yA s₂ - yA s₁) ≤
        (stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁) 0 := by
      rw [← hy_sub, hs0_eq]; nlinarith [measureReal_nonneg (μ := yA.measure) (s := {s₁})]
    have hs_hi : (stieltjesCurve θ fA s₂ - stieltjesCurve θ fA s₁) 0 ≤
        -Real.tan s₁ * (yA s₂ - yA s₁) := by
      rw [← hy_sub, hs0_eq]; nlinarith [measureReal_nonneg (μ := yA.measure) (s := {s₂})]
    obtain ⟨hb_lo, hb_hi⟩ := first_coord_sub_bounds_of_mem_supportFaceSet hθpi A hs₁ hs₂
      (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A hs₁)
      (boundaryMidpoint_mem_supportFaceSet hθ0 hθpi A hs₂)
    have hy_diff : boundaryMidpoint θ A s₂ 1 - boundaryMidpoint θ A s₁ 1 = yA s₂ - yA s₁ := by
      simp only [yA, secondCoordArcLength_apply_of_mem hθ0 hθpi A hs₁,
        secondCoordArcLength_apply_of_mem hθ0 hθpi A hs₂]; ring
    rw [hy_diff] at hb_lo hb_hi; simp only [PiLp.sub_apply] at hs_lo hs_hi ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reconstructing the boundary midpoint curve from `Convex.arcLengthFun`:
`boundaryMidpoint θ A t - boundaryMidpoint θ A 0 = stieltjesCurve θ (arcLengthFun θ hθ0 hθpi A) t`
for every `t ∈ Set.Ioo (-θ) θ`. -/
theorem stieltjesCurve_arcLengthFun {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ A t - boundaryMidpoint θ A 0 =
      stieltjesCurve θ (arcLengthFun θ hθ0 hθpi A) t := by
  set yA := secondCoordArcLength θ hθ0 hθpi A
  set fA := arcLengthFun θ hθ0 hθpi A
  have hfull {a b : ℝ} (ha : a ∈ Set.Ioo (-θ) θ) (hb : b ∈ Set.Ioo (-θ) θ) (hab : a ≤ b) :
      boundaryMidpoint θ A b - boundaryMidpoint θ A a =
        stieltjesCurve θ fA b - stieltjesCurve θ fA a := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply]
      suffices habs : |((boundaryMidpoint θ A b - boundaryMidpoint θ A a) 0) -
          ((stieltjesCurve θ fA b - stieltjesCurve θ fA a) 0)| ≤ 0 by
        have h0 := abs_nonpos_iff.mp habs; simp only [PiLp.sub_apply] at h0; linarith
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp [hε.le]
      · set M := yA b - yA a + 1
        have hM_pos : 0 < M := by dsimp [M]; linarith [yA.monotoneOn ha hb hab]
        obtain ⟨δ, hδ, htan_δ⟩ := Metric.uniformContinuousOn_iff.mp
          ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
            (Real.continuousOn_tan_Ioo.mono fun s (hs : s ∈ Set.Icc a b) ↦
              ⟨by linarith [ha.1, hs.1, hθpi], by linarith [hb.2, hs.2, hθpi]⟩))
          (ε / M) (div_pos hε hM_pos)
        obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
        have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; simp at hN; linarith [div_pos (sub_pos.mpr hab_lt) hδ])
        let p : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / N)
        have hp_le {k : ℕ} (hk : k ≤ N) : a ≤ p k ∧ p k ≤ b := by
          have := mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_nonneg.mpr hab) hN_r.le)
          have := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
            (div_nonneg (sub_nonneg.mpr hab) hN_r.le)).trans_eq (mul_div_cancel₀ _ hN_r.ne')
          dsimp [p]; exact ⟨by linarith, by linarith⟩
        have hp_oo {k : ℕ} (hk : k ≤ N) : p k ∈ Set.Ioo (-θ) θ :=
          ⟨ha.1.trans_le (hp_le hk).1, (hp_le hk).2.trans_lt hb.2⟩
        have hp_mono {k : ℕ} : p k ≤ p (k + 1) := by
          dsimp [p]; push_cast; linarith [div_nonneg (sub_nonneg.mpr hab) hN_r.le]
        let g : ℝ → ℝ := fun s ↦ boundaryMidpoint θ A s 0 - stieltjesCurve θ fA s 0
        have hp0 : p 0 = a := by simp [p]
        have hpN : p N = b := by dsimp [p]; rw [mul_div_cancel₀ _ hN_r.ne']; ring
        rw [show ((boundaryMidpoint θ A b - boundaryMidpoint θ A a) 0) -
              ((stieltjesCurve θ fA b - stieltjesCurve θ fA a) 0) =
              ∑ k ∈ Finset.range N, (g (p (k + 1)) - g (p k)) by
            rw [Finset.sum_range_sub (fun k ↦ g (p k)) N]
            simp only [hp0, hpN, g, PiLp.sub_apply]; ring]
        calc |∑ k ∈ Finset.range N, (g (p (k + 1)) - g (p k))|
            ≤ ∑ k ∈ Finset.range N, |g (p (k + 1)) - g (p k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, (ε / M) * (yA (p (k + 1)) - yA (p k)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
              have hst := (stieltjesCurve_arcLengthFun_step hθ0 hθpi A
                (hp_oo (Nat.le_of_succ_le hkN)) (hp_oo hkN) hp_mono).2
              rw [show g (p (k + 1)) - g (p k) =
                ((boundaryMidpoint θ A (p (k + 1)) - boundaryMidpoint θ A (p k)) 0) -
                  ((stieltjesCurve θ fA (p (k + 1)) - stieltjesCurve θ fA (p k)) 0) from by
                simp only [g, PiLp.sub_apply]; ring]
              have hd := htan_δ (p (k + 1)) (hp_le hkN) (p k)
                (hp_le (Nat.le_of_succ_le hkN)) (by
                rw [Real.dist_eq, show p (k + 1) - p k = (b - a) / N by dsimp [p]; push_cast; ring,
                  abs_of_pos (div_pos (sub_pos.mpr hab_lt) hN_r)]
                exact (div_lt_iff₀ hN_r).mpr ((div_lt_iff₀ hδ).mp hN |> fun h ↦ by linarith))
              rw [Real.dist_eq] at hd
              exact hst.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd.le)
                (sub_nonneg.mpr (yA.monotoneOn (hp_oo (Nat.le_of_succ_le hkN)) (hp_oo hkN)
                  hp_mono)))
          _ = (ε / M) * (yA b - yA a) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ yA (p k)) N, hp0, hpN]
          _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; dsimp [M]; linarith
    · exact (stieltjesCurve_arcLengthFun_step hθ0 hθpi A ha hb hab).1.symm
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  rcases le_total 0 t with ht0 | ht0
  · simpa [stieltjesCurve_zero_arg] using hfull h0 ht ht0
  · have hi := fun i ↦ congr_arg (fun z : E2 ↦ z i) (hfull ht h0 ht0)
    ext i; simp only [stieltjesCurve_zero_arg, zero_sub, PiLp.sub_apply, PiLp.neg_apply] at hi ⊢
    linarith [hi i]

private lemma inner_stieltjesCurve_sub_eq {θ : ℝ} (f : PlanarArcLength θ) {a b : ℝ}
    (ha : a ∈ Set.Ioo (-θ) θ) (hb : b ∈ Set.Ioo (-θ) θ) (hab : a < b) (t : ℝ) :
    ⟪stieltjesCurve θ f b - stieltjesCurve θ f a, unitDir t⟫ =
      (1 / 2 : ℝ) * f.measure.real {a} * Real.sin (t - a) +
        (∫ u in Set.Ioo a b, Real.sin (t - u) ∂f.measure) +
        (1 / 2 : ℝ) * f.measure.real {b} * Real.sin (t - b) := by
  have hp := (innerSL ℝ (unitDir t)).integral_comp_comm (integrableOn_Ioo_of_continuousOn
    (f.measure_Icc_ne_top ha.1 hb.2) continuous_unitNormal.continuousOn)
  change (∫ u in Set.Ioo a b, ⟪unitDir t, unitNormal u⟫ ∂f.measure) =
    ⟪unitDir t, ∫ u in Set.Ioo a b, unitNormal u ∂f.measure⟫ at hp
  simp only [inner_unitDir_unitNormal] at hp; rw [real_inner_comm] at hp
  rw [stieltjesCurve_sub f ha hb hab, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_unitNormal_unitDir, inner_unitNormal_unitDir, ← hp]

private lemma inner_stieltjesCurve_sub_unitDir_nonpos {θ : ℝ} (hθpi : θ ≤ Real.pi / 2)
    (f : PlanarArcLength θ) {s t : ℝ} (hs : s ∈ Set.Ioo (-θ) θ) (ht : t ∈ Set.Ioo (-θ) θ) :
    ⟪stieltjesCurve θ f s - stieltjesCurve θ f t, unitDir t⟫ ≤ 0 := by
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [inner_stieltjesCurve_sub_eq f ht hs hts t, sub_self, Real.sin_zero, mul_zero, zero_add]
    have h1 : ∫ u in Set.Ioo t s, Real.sin (t - u) ∂f.measure ≤ 0 :=
      setIntegral_nonpos isOpen_Ioo.measurableSet fun u hu ↦ by
        rw [show t - u = -(u - t) by ring, Real.sin_neg]
        exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.1)
          (by linarith [ht.1, hs.2, hu.2, hθpi])).le
    have h2 : Real.sin (t - s) ≤ 0 := by
      rw [show t - s = -(s - t) by ring, Real.sin_neg]
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hts)
        (by linarith [ht.1, hs.2, hθpi])).le
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
        (measureReal_nonneg (μ := f.measure) (s := {s}))) h2]
  · simp
  · rw [show stieltjesCurve θ f s - stieltjesCurve θ f t =
        -(stieltjesCurve θ f t - stieltjesCurve θ f s) by abel, inner_neg_left,
      inner_stieltjesCurve_sub_eq f hs ht hst t, sub_self, Real.sin_zero, mul_zero, add_zero]
    have h1 : 0 ≤ ∫ u in Set.Ioo s t, Real.sin (t - u) ∂f.measure :=
      setIntegral_nonneg isOpen_Ioo.measurableSet fun u hu ↦
        (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.2)
          (by linarith [hs.1, ht.2, hu.1, hθpi])).le
    have h2 : 0 ≤ Real.sin (t - s) :=
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hst) (by linarith [hs.1, ht.2, hθpi])).le
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (measureReal_nonneg (μ := f.measure) (s := {s}))) h2]

private lemma inner_le_on_reconstructCarrier {θ : ℝ} (hθpi : θ ≤ Real.pi / 2)
    (f : PlanarArcLength θ) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    ∀ x ∈ closure (convexHull ℝ (stieltjesCurve θ f '' Set.Ioo (-θ) θ) + (wedgeCone θ : Set E2)),
      ⟪x, unitDir t⟫ ≤ ⟪stieltjesCurve θ f t, unitDir t⟫ := by
  refine closure_minimal ?_
    (isClosed_le ((continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const) continuous_const)
  rintro _ ⟨y, hy, v, hv, rfl⟩
  have hy_le : y ∈ {z : E2 | ⟪z, unitDir t⟫ ≤ ⟪stieltjesCurve θ f t, unitDir t⟫} := by
    refine convexHull_min ?_ (fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_) hy
    · rintro _ ⟨s, hs, rfl⟩
      have h := inner_stieltjesCurve_sub_unitDir_nonpos hθpi f hs ht
      rw [inner_sub_left] at h; change ⟪_, _⟫ ≤ _; linarith
    · change ⟪_, _⟫ ≤ _ at hz₁ hz₂ ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc a * ⟪z₁, unitDir t⟫ + b * ⟪z₂, unitDir t⟫
          ≤ a * ⟪stieltjesCurve θ f t, unitDir t⟫ + b * ⟪stieltjesCurve θ f t, unitDir t⟫ :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
        _ = ⟪stieltjesCurve θ f t, unitDir t⟫ := by rw [← add_mul, hab, one_mul]
  have hv_le := (mem_wedgeCone_iff_forall.mp hv) t ⟨ht.1.le, ht.2.le⟩
  change ⟪y + v, unitDir t⟫ ≤ _; rw [inner_add_left]
  change ⟪y, unitDir t⟫ ≤ _ at hy_le; linarith

/-- Inverse convex-set reconstruction `R_θ(f) : RecessionConvexSet (wedgeCone θ)` of a planar
arc-length function `f : PlanarArcLength θ` (`0 < θ ≤ π / 2`), defined as the closed convex
hull of `stieltjesCurve θ f '' Set.Ioo (-θ) θ + wedgeCone θ`. -/
noncomputable def reconstructConvexSet (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (f : PlanarArcLength θ) : RecessionConvexSet (wedgeCone θ) where
  carrier := closure (convexHull ℝ (stieltjesCurve θ f '' Set.Ioo (-θ) θ) +
    (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2))))
  nonempty' := ⟨0, subset_closure ⟨0, subset_convexHull ℝ _
    ⟨0, ⟨neg_lt_zero.mpr hθ0, hθ0⟩, stieltjesCurve_zero_arg θ f⟩, 0, (wedgeCone θ).zero_mem,
    add_zero 0⟩⟩
  isClosed' := isClosed_closure
  convex' := ((convex_convexHull ℝ _).add (wedgeCone θ).convex).closure
  recessionCone_eq' := by
    ext w; simp only [Set.mem_recessionCone]
    constructor
    · intro hw
      have h0 : (0 : E2) ∈ closure (convexHull ℝ (stieltjesCurve θ f '' Set.Ioo (-θ) θ) +
          (wedgeCone θ : Set E2)) :=
        subset_closure ⟨0, subset_convexHull ℝ _
          ⟨0, ⟨neg_lt_zero.mpr hθ0, hθ0⟩, stieltjesCurve_zero_arg θ f⟩, 0,
          (wedgeCone θ).zero_mem, add_zero 0⟩
      have h_ioo : Set.Ioo (-θ) θ ⊆ {t : ℝ | ⟪w, unitDir t⟫ ≤ 0} := fun t ht ↦ by
        by_contra hpos; change ¬ ⟪w, unitDir t⟫ ≤ 0 at hpos; push Not at hpos
        set C := |⟪stieltjesCurve θ f t, unitDir t⟫| + 1
        have hmem := hw 0 h0 (C / ⟪w, unitDir t⟫) (div_nonneg (by dsimp [C]; positivity) hpos.le)
        rw [zero_add] at hmem
        have hle := inner_le_on_reconstructCarrier hθpi f ht _ hmem
        rw [real_inner_smul_left, div_mul_cancel₀ _ hpos.ne'] at hle
        dsimp [C] at hle; linarith [le_abs_self ⟪stieltjesCurve θ f t, unitDir t⟫]
      have h_icc : Set.Icc (-θ) θ ⊆ {t : ℝ | ⟪w, unitDir t⟫ ≤ 0} := by
        rw [← closure_Ioo (by linarith : (-θ : ℝ) ≠ θ)]
        exact closure_minimal h_ioo
          (isClosed_le (continuous_const.inner (𝕜 := ℝ) continuous_unitDir) continuous_const)
      exact mem_wedgeCone_iff_forall.mpr fun t ht ↦ h_icc ht
    · intro hw x hx r hr
      let S := convexHull ℝ (stieltjesCurve θ f '' Set.Ioo (-θ) θ) + (wedgeCone θ : Set E2)
      refine closure_mono (s := (fun z : E2 ↦ z + r • w) '' S) ?_
        (image_closure_subset_closure_image (continuous_id.add continuous_const) ⟨x, hx, rfl⟩)
      rintro _ ⟨z, ⟨y, hy, v, hv, rfl⟩, rfl⟩
      exact ⟨y, hy, v + r • w, (wedgeCone θ).add_mem hv ((wedgeCone θ).smul_mem hr hw),
        (add_assoc y v (r • w)).symm⟩

theorem coe_reconstructConvexSet (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (f : PlanarArcLength θ) :
    (reconstructConvexSet θ hθ0 hθpi f : Set (EuclideanSpace ℝ (Fin 2))) =
      closure (convexHull ℝ (stieltjesCurve θ f '' Set.Ioo (-θ) θ) +
        (wedgeCone θ : Set (EuclideanSpace ℝ (Fin 2)))) := by rfl

theorem stieltjesCurve_mem_supportFaceSet_reconstructConvexSet {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (f : PlanarArcLength θ) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    stieltjesCurve θ f t ∈
      supportFaceSet (reconstructConvexSet θ hθ0 hθpi f : Set (EuclideanSpace ℝ (Fin 2)))
        (unitDir t) :=
  ⟨subset_closure ⟨stieltjesCurve θ f t, subset_convexHull ℝ _ ⟨t, ht, rfl⟩, 0,
    (wedgeCone θ).zero_mem, add_zero _⟩,
    fun y hy ↦ inner_le_on_reconstructCarrier hθpi f ht y hy⟩

/-- The boundary midpoint curve of `Convex.reconstructConvexSet θ hθ0 hθpi f` coincides with
`Convex.stieltjesCurve θ f` on `Set.Ioo (-θ) θ`. -/
theorem boundaryMidpoint_reconstructConvexSet {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (f : PlanarArcLength θ) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    boundaryMidpoint θ (reconstructConvexSet θ hθ0 hθpi f) t = stieltjesCurve θ f t := by
  set R := reconstructConvexSet θ hθ0 hθpi f
  have hsSup_dir := (inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi R ht
    (stieltjesCurve_mem_supportFaceSet_reconstructConvexSet hθ0 hθpi f ht)).symm
  set pPos := stieltjesCurve θ f t + ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t
  set pNeg := stieltjesCurve θ f t - ((1 / 2 : ℝ) * f.measure.real {t}) • unitNormal t
  have hpPos_face : pPos ∈ supportFaceSet (R : Set E2) (unitDir t) :=
    ⟨R.isClosed.mem_of_tendsto (tendsto_stieltjesCurve_nhdsGT f ht)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT ht.2) fun _ hs ↦
        (stieltjesCurve_mem_supportFaceSet_reconstructConvexSet hθ0 hθpi f
          ⟨ht.1.trans hs.1, hs.2⟩).1), fun y hy ↦ by
      dsimp [pPos]; rw [inner_add_left, real_inner_smul_left, inner_unitNormal_unitDir,
        sub_self, Real.sin_zero, mul_zero, add_zero]
      exact inner_le_on_reconstructCarrier hθpi f ht y hy⟩
  have hpNeg_face : pNeg ∈ supportFaceSet (R : Set E2) (unitDir t) :=
    ⟨R.isClosed.mem_of_tendsto (tendsto_stieltjesCurve_nhdsLT f ht)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT ht.1) fun _ hs ↦
        (stieltjesCurve_mem_supportFaceSet_reconstructConvexSet hθ0 hθpi f
          ⟨hs.1, hs.2.trans ht.2⟩).1), fun y hy ↦ by
      dsimp [pNeg]; rw [inner_sub_left, real_inner_smul_left, inner_unitNormal_unitDir,
        sub_self, Real.sin_zero, mul_zero, sub_zero]
      exact inner_le_on_reconstructCarrier hθpi f ht y hy⟩
  have hcont_n : Continuous (fun z : E2 ↦ ⟪z, unitNormal t⟫) :=
    (continuous_id (X := E2)).inner (𝕜 := ℝ) continuous_const
  have hcpt := (isCompact_supportFaceSet_unitDir hθ0 hθpi R ht).image hcont_n
  have hbasis {x : E2} (hx : x ∈ supportFaceSet (R : Set E2) (unitDir t)) {s : ℝ}
      (hs : s ∈ Set.Ioo (-θ) θ) (hcos : 0 ≤ Real.cos (s - t)) :
      ⟪x - stieltjesCurve θ f s, unitNormal t⟫ * Real.sin (s - t) ≤ 0 := by
    have hxs : ⟪x - stieltjesCurve θ f s, unitDir s⟫ ≤ 0 := by
      rw [inner_sub_left]; linarith [inner_le_on_reconstructCarrier hθpi f hs x hx.1]
    have hxt : 0 ≤ ⟪x - stieltjesCurve θ f s, unitDir t⟫ := by
      have hxt_eq := inner_unitDir_eq_sSup_of_mem_supportFaceSet hθ0 hθpi R ht hx
      rw [hsSup_dir] at hxt_eq
      have hst_le := inner_stieltjesCurve_sub_unitDir_nonpos hθpi f hs ht
      rw [inner_sub_left] at hst_le ⊢; linarith
    have hid : ⟪x - stieltjesCurve θ f s, unitDir s⟫ =
        ⟪x - stieltjesCurve θ f s, unitDir t⟫ * Real.cos (s - t) +
          ⟪x - stieltjesCurve θ f s, unitNormal t⟫ * Real.sin (s - t) := by
      conv_lhs =>
        rw [eq_inner_unitDir_smul_add_inner_unitNormal_smul (x - stieltjesCurve θ f s) t]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_unitDir_unitDir, inner_unitNormal_unitDir]
    linarith [mul_nonneg hxt hcos]
  have hsSup_n : sSup ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (R : Set E2) (unitDir t)) =
      ⟪pPos, unitNormal t⟫ := by
    refine le_antisymm (csSup_le ⟨_, pPos, hpPos_face, rfl⟩ ?_)
      (le_csSup hcpt.bddAbove ⟨pPos, hpPos_face, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    refine ge_of_tendsto ((hcont_n.tendsto pPos).comp (tendsto_stieltjesCurve_nhdsGT f ht)) ?_
    filter_upwards [Ioo_mem_nhdsGT
      (lt_min ht.2 (by linarith [Real.pi_pos] : t < t + Real.pi / 2))] with s hs
    have hnp := nonpos_of_mul_nonpos_left
      (hbasis hx ⟨ht.1.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos],
          by linarith [hs.2.trans_le (min_le_right _ _)]⟩))
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.1)
        (by
          have h1 : s < t + Real.pi / 2 := hs.2.trans_le (min_le_right _ _)
          linarith [Real.pi_pos]))
    change ⟪x, unitNormal t⟫ ≤ ⟪stieltjesCurve θ f s, unitNormal t⟫
    rw [inner_sub_left] at hnp; linarith
  have hsInf_n : sInf ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (R : Set E2) (unitDir t)) =
      ⟪pNeg, unitNormal t⟫ := by
    refine le_antisymm (csInf_le hcpt.bddBelow ⟨pNeg, hpNeg_face, rfl⟩)
      (le_csInf ⟨_, pNeg, hpNeg_face, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine le_of_tendsto ((hcont_n.tendsto pNeg).comp (tendsto_stieltjesCurve_nhdsLT f ht)) ?_
    filter_upwards [Ioo_mem_nhdsLT
      (max_lt ht.1 (by linarith [Real.pi_pos] : t - Real.pi / 2 < t))] with s hs
    have hb := hbasis hx ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans ht.2⟩ (by
      rw [show s - t = -(t - s) by ring, Real.cos_neg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.2, Real.pi_pos],
        by linarith [(le_max_right _ _).trans_lt hs.1]⟩)
    rw [show s - t = -(t - s) by ring, Real.sin_neg, mul_neg] at hb
    have hnn := nonneg_of_mul_nonneg_left (neg_nonpos.mp hb)
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2)
        (by
          have h1 : t - Real.pi / 2 < s := (le_max_right _ _).trans_lt hs.1
          linarith [Real.pi_pos]))
    change ⟪stieltjesCurve θ f s, unitNormal t⟫ ≤ ⟪x, unitNormal t⟫
    rw [inner_sub_left] at hnn; linarith
  have hmid_n : (⟪pNeg, unitNormal t⟫ + ⟪pPos, unitNormal t⟫) / 2 =
      ⟪stieltjesCurve θ f t, unitNormal t⟫ := by
    dsimp [pNeg, pPos]; rw [inner_sub_left, inner_add_left]; ring
  rw [boundaryMidpoint_def, hsInf_n, hsSup_n, hmid_n, hsSup_dir, add_comm,
    ← eq_inner_unitDir_smul_add_inner_unitNormal_smul]

/-- Left-inverse identity: `arcLengthFun θ hθ0 hθpi (reconstructConvexSet θ hθ0 hθpi f) = f`. -/
@[simp] theorem arcLengthFun_reconstructConvexSet {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (f : PlanarArcLength θ) :
    arcLengthFun θ hθ0 hθpi (reconstructConvexSet θ hθ0 hθpi f) = f := by
  set R := reconstructConvexSet θ hθ0 hθpi f
  let hc_meas : Measurable (fun s ↦ ENNReal.ofReal (Real.cos s)) :=
    ENNReal.measurable_ofReal.comp Real.continuous_cos.measurable
  let hci_meas : Measurable (fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹) :=
    ENNReal.measurable_ofReal.comp Real.continuous_cos.measurable.inv
  let νf := f.measure.withDensity (fun s ↦ ENNReal.ofReal (Real.cos s))
  have hν_supp : νf (Set.Ioo (-θ) θ)ᶜ = 0 := by
    rw [withDensity_apply _ isOpen_Ioo.measurableSet.compl,
      Measure.restrict_eq_zero.mpr f.measure_compl_Ioo, lintegral_zero_measure]
  have hν_fin : ∀ a b, -θ < a → b < θ → νf (Set.Icc a b) ≠ ⊤ := fun a b ha hb ↦ by
    rw [withDensity_apply _ measurableSet_Icc]
    have hle : ∫⁻ s in Set.Icc a b, ENNReal.ofReal (Real.cos s) ∂f.measure ≤
        ∫⁻ _ in Set.Icc a b, (1 : ℝ≥0∞) ∂f.measure :=
      setLIntegral_mono measurable_const fun s _ ↦ ENNReal.ofReal_le_one.mpr (Real.cos_le_one s)
    rw [setLIntegral_const, one_mul] at hle
    exact ne_top_of_le_ne_top (f.measure_Icc_ne_top ha hb) hle
  have hy_eq : secondCoordArcLength θ hθ0 hθpi R = PlanarArcLength.ofMeasure hθ0 νf := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
    have hpt {r : ℝ} (hr : r ∈ Set.Ioo (-θ) θ) :
        νf.real {r} = f.measure.real {r} * Real.cos r := by
      rw [Measure.real, Measure.real, withDensity_apply _ (measurableSet_singleton r),
        lintegral_singleton, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (cos_pos_Ioo hθpi hr).le, mul_comm]
    have hint {a b : ℝ} (ha : -θ < a) (hb : b < θ) :
        νf.real (Set.Ioo a b) = (∫ s in Set.Ioo a b, unitNormal s ∂f.measure) 1 := by
      have hp1 := (EuclideanSpace.proj (1 : Fin 2)).integral_comp_comm
        (integrableOn_Ioo_of_continuousOn (f.measure_Icc_ne_top ha hb)
          continuous_unitNormal.continuousOn)
      change (∫ s in Set.Ioo a b, unitNormal s 1 ∂f.measure) =
        (∫ s in Set.Ioo a b, unitNormal s ∂f.measure) 1 at hp1
      have hwd := setIntegral_withDensity_eq_setIntegral_toReal_smul
        (μ := f.measure) (s := Set.Ioo a b) (f := fun s ↦ ENNReal.ofReal (Real.cos s))
        hc_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
        (fun _ : ℝ ↦ (1 : ℝ)) isOpen_Ioo.measurableSet
      rw [← (by simp : (∫ s in Set.Ioo a b, (1 : ℝ) ∂νf) = νf.real (Set.Ioo a b)), hwd, ← hp1]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs ↦ by
        simp [ENNReal.toReal_ofReal (cos_pos_Ioo hθpi ⟨ha.trans hs.1, hs.2.trans hb⟩).le]
    refine PlanarArcLength.ext_on_Ioo fun t ht ↦ ?_
    rw [secondCoordArcLength_apply_of_mem hθ0 hθpi R ht,
      boundaryMidpoint_reconstructConvexSet hθ0 hθpi f ht,
      boundaryMidpoint_reconstructConvexSet hθ0 hθpi f h0, stieltjesCurve_zero_arg,
      PiLp.zero_apply, sub_zero]
    rcases lt_trichotomy 0 t with ht_pos | rfl | ht_neg
    · rw [PlanarArcLength.ofMeasure_apply_of_pos hθ0 hν_fin ht_pos ht.2, hpt h0, hpt ht,
        hint h0.1 ht.2]
      classical
      simp only [stieltjesCurve, ht, ht_pos, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitNormal_apply_one]; ring
    · simp
    · rw [PlanarArcLength.ofMeasure_apply_of_neg hθ0 hν_fin ht.1 ht_neg, hpt ht, hpt h0,
        hint ht.1 h0.2]
      classical
      simp only [stieltjesCurve, ht, not_lt.mpr ht_neg.le, ht_neg, ↓reduceIte, PiLp.neg_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitNormal_apply_one]; ring
  have hm_eq : (arcLengthFun θ hθ0 hθpi R).measure = f.measure := by
    rw [measure_arcLengthFun, hy_eq, PlanarArcLength.measure_ofMeasure hθ0 hν_supp hν_fin,
      ← withDensity_mul f.measure hc_meas hci_meas]
    have hae : ((fun s ↦ ENNReal.ofReal (Real.cos s)) *
        (fun s ↦ ENNReal.ofReal (Real.cos s)⁻¹)) =ᵐ[f.measure] (1 : ℝ → ℝ≥0∞) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) f.measure_compl_Ioo
      by_contra hs_in
      have hpos := cos_pos_Ioo hθpi (Set.notMem_compl_iff.mp hs_in)
      exact hs (by simp [Pi.mul_apply, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne'])
    rw [withDensity_congr_ae hae, withDensity_one]
  rw [← PlanarArcLength.ofMeasure_measure hθ0 (arcLengthFun θ hθ0 hθpi R), hm_eq,
    PlanarArcLength.ofMeasure_measure]

/-- Right-inverse identity modulo translation:
`reconstructConvexSet θ hθ0 hθpi (arcLengthFun θ hθ0 hθpi A) = (-boundaryMidpoint θ A 0) +ᵥ A`. -/
theorem reconstructConvexSet_arcLengthFun {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) :
    reconstructConvexSet θ hθ0 hθpi (arcLengthFun θ hθ0 hθpi A) =
      (-boundaryMidpoint θ A 0) +ᵥ A := by
  set R := reconstructConvexSet θ hθ0 hθpi (arcLengthFun θ hθ0 hθpi A)
  set A₀ := (-boundaryMidpoint θ A 0) +ᵥ A
  have hsup (t : ℝ) (ht : t ∈ Set.Ioo (-θ) θ) :
      sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (R : Set E2)) =
        sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (A₀ : Set E2)) := by
    rw [← inner_boundaryMidpoint_unitDir hθ0 hθpi R ht,
      ← inner_boundaryMidpoint_unitDir hθ0 hθpi A₀ ht,
      boundaryMidpoint_reconstructConvexSet hθ0 hθpi _ ht,
      ← stieltjesCurve_arcLengthFun hθ0 hθpi A ht,
      boundaryMidpoint_vadd hθ0 hθpi A A₀ (-boundaryMidpoint θ A 0)
        (RecessionConvexSet.coe_vadd _ A) ht, sub_eq_neg_add]
  exact le_antisymm ((le_iff_forall_sSup_unitDir hθ0 hθpi R A₀).mpr fun t ht ↦ (hsup t ht).le)
    ((le_iff_forall_sSup_unitDir hθ0 hθpi A₀ R).mpr fun t ht ↦ (hsup t ht).ge)

@[simp] theorem reconstructConvexSet_zero (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    reconstructConvexSet θ hθ0 hθpi 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  rw [← arcLengthFun_zero θ hθ0 hθpi, reconstructConvexSet_arcLengthFun hθ0 hθpi 0,
    boundaryMidpoint_zero hθ0 hθpi h0, neg_zero, zero_vadd]

theorem reconstructConvexSet_add (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (f g : PlanarArcLength θ) :
    reconstructConvexSet θ hθ0 hθpi (f + g) =
      reconstructConvexSet θ hθ0 hθpi f + reconstructConvexSet θ hθ0 hθpi g := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  set Rf := reconstructConvexSet θ hθ0 hθpi f
  set Rg := reconstructConvexSet θ hθ0 hθpi g
  have hf_add : f + g = arcLengthFun θ hθ0 hθpi (Rf + Rg) := by
    rw [arcLengthFun_add, arcLengthFun_reconstructConvexSet, arcLengthFun_reconstructConvexSet]
  rw [hf_add, reconstructConvexSet_arcLengthFun hθ0 hθpi (Rf + Rg),
    boundaryMidpoint_add hθ0 hθpi Rf Rg h0, boundaryMidpoint_reconstructConvexSet hθ0 hθpi f h0,
    boundaryMidpoint_reconstructConvexSet hθ0 hθpi g h0, stieltjesCurve_zero_arg,
    stieltjesCurve_zero_arg, add_zero, neg_zero, zero_vadd]

theorem reconstructConvexSet_smul (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (c : ℝ≥0) (f : PlanarArcLength θ) :
    reconstructConvexSet θ hθ0 hθpi (c • f) = c • reconstructConvexSet θ hθ0 hθpi f := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  set Rf := reconstructConvexSet θ hθ0 hθpi f
  have hf_smul : c • f = arcLengthFun θ hθ0 hθpi (c • Rf) := by
    rw [arcLengthFun_smul, arcLengthFun_reconstructConvexSet]
  rw [hf_smul, reconstructConvexSet_arcLengthFun hθ0 hθpi (c • Rf),
    boundaryMidpoint_smul hθ0 hθpi c Rf h0, boundaryMidpoint_reconstructConvexSet hθ0 hθpi f h0,
    stieltjesCurve_zero_arg, smul_zero, neg_zero, zero_vadd]

/-- Two elements of `RecessionConvexSet (wedgeCone θ)` have the same `arcLengthFun` if and only if
they are translates of one another. -/
theorem arcLengthFun_eq_iff_exists_vadd {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A B : RecessionConvexSet (wedgeCone θ)) :
    arcLengthFun θ hθ0 hθpi A = arcLengthFun θ hθ0 hθpi B ↔
      ∃ v : EuclideanSpace ℝ (Fin 2), B = v +ᵥ A := by
  refine ⟨fun heq ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ (arcLengthFun_vadd θ hθ0 hθpi v A).symm⟩
  have hrec := congr_arg (reconstructConvexSet θ hθ0 hθpi) heq
  rw [reconstructConvexSet_arcLengthFun hθ0 hθpi A,
    reconstructConvexSet_arcLengthFun hθ0 hθpi B] at hrec
  refine ⟨boundaryMidpoint θ B 0 - boundaryMidpoint θ A 0, ?_⟩
  have hv := congr_arg (boundaryMidpoint θ B 0 +ᵥ ·) hrec.symm
  rwa [vadd_vadd, vadd_vadd, add_neg_cancel, zero_vadd, ← sub_eq_add_neg] at hv

end TransformsAndDuality

/-! ### 4. Supporting-face jumps and V_theta-polytope characterization -/

section PolytopeJumps

/-- The atomic mass of `(arcLengthFun θ hθ0 hθpi A).measure` at `t ∈ Set.Ioo (-θ) θ` equals
the Euclidean diameter of the supporting face `supportFaceSet A (unitDir t)`. -/
theorem jump_arcLengthFun_eq_diam_supportFaceSet {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (A : RecessionConvexSet (wedgeCone θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    (arcLengthFun θ hθ0 hθpi A).measure.real {t} =
      Metric.diam (supportFaceSet (A : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) := by
  set yA := secondCoordArcLength θ hθ0 hθpi A
  have hcos := cos_pos_Ioo hθpi ht
  have hpt : (arcLengthFun θ hθ0 hθpi A).measure.real {t} =
      (Real.cos t)⁻¹ * yA.measure.real {t} := by
    rw [Measure.real, measure_arcLengthFun, withDensity_apply _ (measurableSet_singleton t),
      lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hcos.le)]
    rfl
  have hle : sSup ((yA : ℝ → ℝ) '' Set.Ioo (-θ) t) ≤ sInf ((yA : ℝ → ℝ) '' Set.Ioo t θ) :=
    (csSup_le ((Set.nonempty_Ioo.mpr ht.1).image _) fun _ ⟨_, hu, h⟩ ↦
      h ▸ yA.monotoneOn ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2.le).trans
      (le_csInf ((Set.nonempty_Ioo.mpr ht.2).image _) fun _ ⟨_, hv, h⟩ ↦
        h ▸ yA.monotoneOn ht ⟨ht.1.trans hv.1, hv.2⟩ hv.1.le)
  have hy_pt : yA.measure.real {t} =
      sInf ((yA : ℝ → ℝ) '' Set.Ioo t θ) - sSup ((yA : ℝ → ℝ) '' Set.Ioo (-θ) t) := by
    rw [Measure.real, yA.measure_singleton ht, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  rw [hpt, hy_pt,
    sInf_Ioo_eq_of_tendsto yA.monotoneOn ht (secondCoord_tendsto_nhdsGT hθ0 hθpi A ht),
    sSup_Ioo_eq_of_tendsto yA.monotoneOn ht (secondCoord_tendsto_nhdsLT hθ0 hθpi A ht),
    diam_supportFaceSet_unitDir hθ0 hθpi A ht]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitNormal_apply_one,
    unitDir_apply_one]
  change (Real.cos t)⁻¹ * (_ - _) = _; field_simp [hcos.ne']; ring

private lemma subsingleton_Ioo_inner_eq_zero {θ : ℝ} (hθpi : θ ≤ Real.pi / 2)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    {t ∈ Set.Ioo (-θ) θ | ⟪v, unitDir t⟫ = 0}.Subsingleton := by
  intro t₁ ht₁ t₂ ht₂; by_contra hne
  have hdet : Real.sin (t₂ - t₁) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
        (by linarith [ht₁.1.1, ht₂.1.2, hθpi])).ne'
    · rw [show t₂ - t₁ = -(t₁ - t₂) by ring, Real.sin_neg, neg_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
        (by linarith [ht₂.1.1, ht₁.1.2, hθpi])).ne'
  have he1 : v 0 * Real.cos t₁ + v 1 * Real.sin t₁ = 0 := by simpa [inner_unitDir] using ht₁.2
  have he2 : v 0 * Real.cos t₂ + v 1 * Real.sin t₂ = 0 := by simpa [inner_unitDir] using ht₂.2
  have hlin0 : v 0 * Real.sin (t₂ - t₁) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.sin t₂ * he1 - Real.sin t₁ * he2
  have hlin1 : v 1 * Real.sin (t₂ - t₁) = 0 := by
    rw [Real.sin_sub]; linear_combination -(Real.cos t₂ * he1) + Real.cos t₁ * he2
  exact hv (by ext i; fin_cases i <;> simp [(mul_eq_zero.mp hlin0).resolve_right hdet,
    (mul_eq_zero.mp hlin1).resolve_right hdet])

private lemma finset_nonempty_of_isVPolytope {θ : ℝ} (P : RecessionConvexSet (wedgeCone θ))
    {S : Finset E2} (hPS : (P : Set E2) = convexHull ℝ (S : Set E2) + (wedgeCone θ : Set E2)) :
    S.Nonempty := by
  by_contra hSe
  rw [Finset.not_nonempty_iff_eq_empty.mp hSe, Finset.coe_empty, convexHull_empty,
    Set.empty_add] at hPS
  obtain ⟨x, hx⟩ := P.nonempty; rw [hPS] at hx; exact hx

private lemma supportFaceSet_vPolytope_eq {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (P : RecessionConvexSet (wedgeCone θ)) {S : Finset E2} (hS : S.Nonempty)
    (hPS : (P : Set E2) = convexHull ℝ (S : Set E2) + (wedgeCone θ : Set E2))
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    supportFaceSet (P : Set E2) (unitDir t) =
      supportFaceSet (convexHull ℝ (S : Set E2)) (unitDir t) := by
  have hc_ne := supportFaceSet_nonempty (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hS)) (unitDir t)
  have hv_ne : (supportFaceSet (wedgeCone θ : Set E2) (unitDir t)).Nonempty :=
    ⟨0, by rw [supportFaceSet_wedgeCone_unitDir hθ0 hθpi ht]; rfl⟩
  rw [hPS, supportFaceSet_add_of_nonempty hc_ne hv_ne,
    supportFaceSet_wedgeCone_unitDir hθ0 hθpi ht]
  ext x; simp

private lemma mem_supportFaceSet_convexHull_finset_of_max
    {S : Finset E2} {m u : E2} (hm : m ∈ S) (hmax : ∀ s ∈ S, ⟪s, u⟫ ≤ ⟪m, u⟫) :
    m ∈ supportFaceSet (convexHull ℝ (S : Set E2)) u := by
  refine ⟨subset_convexHull ℝ _ hm, fun y hy ↦ ?_⟩
  change y ∈ {z : E2 | ⟪z, u⟫ ≤ ⟪m, u⟫}
  refine convexHull_min (fun s hs ↦ hmax s hs) ?_ hy
  intro x (hx : ⟪x, u⟫ ≤ ⟪m, u⟫) y (hy : ⟪y, u⟫ ≤ ⟪m, u⟫) a b ha hb hab
  change ⟪a • x + b • y, u⟫ ≤ ⟪m, u⟫
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, u⟫ + b * ⟪y, u⟫
      ≤ a * ⟪m, u⟫ + b * ⟪m, u⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ⟪m, u⟫ := by rw [← add_mul, hab, one_mul]

private lemma weights_zero_of_convexHull_supportFaceSet
    {S : Finset E2} {m u x : E2} (hm : m ∈ S) (hmax : ∀ s ∈ S, ⟪s, u⟫ ≤ ⟪m, u⟫)
    (hx : x ∈ supportFaceSet (convexHull ℝ (S : Set E2)) u)
    {w : E2 → ℝ} (hw0 : ∀ y ∈ S, 0 ≤ w y) (hw1 : ∑ y ∈ S, w y = 1) (hcm : ∑ i ∈ S, w i • i = x) :
    ∀ s ∈ S, ⟪s, u⟫ < ⟪m, u⟫ → w s = 0 := by
  have hm_face := mem_supportFaceSet_convexHull_finset_of_max hm hmax
  have hsum_inner : ∑ s ∈ S, w s * ⟪s, u⟫ = ⟪m, u⟫ := by
    calc ∑ s ∈ S, w s * ⟪s, u⟫ = ⟪∑ s ∈ S, w s • s, u⟫ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun s _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪x, u⟫ := by rw [hcm]
      _ = ⟪m, u⟫ := le_antisymm (hm_face.2 x hx.1) (hx.2 m hm_face.1)
  have hge0 : ∑ s ∈ S, w s * (⟪m, u⟫ - ⟪s, u⟫) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hsum_inner,
      sub_self]
  intro s hs hlt
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun s' hs' ↦
    mul_nonneg (hw0 s' hs') (sub_nonneg.mpr (hmax s' hs'))).mp hge0 s hs)).resolve_right
    (sub_pos.mpr hlt).ne'

/-- For any `V_θ`-polytope `P : RecessionConvexSet (wedgeCone θ)`, the set of angles
`t ∈ Set.Ioo (-θ) θ` where `supportFaceSet P (unitDir t)` is not a subsingleton is finite. -/
theorem finite_nonSubsingleton_supportFaceSet_of_isVPolytope {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (P : RecessionConvexSet (wedgeCone θ))
    (hP : IsVPolytope (wedgeCone θ) (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    {t ∈ Set.Ioo (-θ) θ | ¬ (supportFaceSet (P : Set (EuclideanSpace ℝ (Fin 2)))
      (unitDir t)).Subsingleton}.Finite := by
  obtain ⟨S, hPS⟩ := (isVPolytope_iff_exists_finset (wedgeCone θ) (P : Set E2)).mp hP
  have hS_ne := finset_nonempty_of_isVPolytope P hPS
  have hsub : {t ∈ Set.Ioo (-θ) θ | ¬ (supportFaceSet (P : Set E2) (unitDir t)).Subsingleton} ⊆
      ⋃ p ∈ S, ⋃ q ∈ S, ⋃ (_ : p ≠ q), {t ∈ Set.Ioo (-θ) θ | ⟪p - q, unitDir t⟫ = 0} := by
    intro t ⟨ht_oo, hnsub⟩
    rw [supportFaceSet_vPolytope_eq hθ0 hθpi P hS_ne hPS ht_oo] at hnsub
    obtain ⟨M, hMS, hM_max⟩ := S.exists_max_image (fun s ↦ ⟪s, unitDir t⟫) hS_ne
    have hne_M : ∃ x ∈ supportFaceSet (convexHull ℝ (S : Set E2)) (unitDir t), x ≠ M := by
      by_contra hall; push Not at hall
      exact hnsub fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm
    obtain ⟨x, hx_face, hxM⟩ := hne_M
    have hx_hull := hx_face.1; rw [S.convexHull_eq] at hx_hull
    obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
    rw [S.centerMass_eq_of_sum_1 _ hw1] at hcm; dsimp only [id_eq] at hcm
    have hq_ex : ∃ q ∈ S, q ≠ M ∧ w q ≠ 0 := by
      by_contra hq; push Not at hq
      have hwM : w M = 1 := by
        have := Finset.sum_eq_single M (fun s hs hne ↦ hq s hs hne) (fun h ↦ (h hMS).elim)
        linarith
      exact hxM (hcm ▸ (by rw [Finset.sum_eq_single M
        (fun s hs hne ↦ by rw [hq s hs hne, zero_smul]) (fun h ↦ (h hMS).elim), hwM, one_smul]))
    obtain ⟨q, hqS, hqM, hwq⟩ := hq_ex
    have h_inner_eq : ⟪M, unitDir t⟫ = ⟪q, unitDir t⟫ := le_antisymm (not_lt.mp fun hlt ↦
      hwq (weights_zero_of_convexHull_supportFaceSet hMS hM_max hx_face hw0 hw1 hcm q hqS hlt))
      (hM_max q hqS)
    refine Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion.mpr ⟨hMS, Set.mem_iUnion.mpr ⟨q,
      Set.mem_iUnion.mpr ⟨hqS, Set.mem_iUnion.mpr ⟨hqM.symm, ht_oo, ?_⟩⟩⟩⟩⟩
    rw [inner_sub_left, h_inner_eq, sub_self]
  exact ((S.finite_toSet.biUnion fun _ _ ↦ S.finite_toSet.biUnion fun _ _ ↦
    Set.finite_iUnion fun hpq ↦
      (subsingleton_Ioo_inner_eq_zero hθpi (sub_ne_zero.mpr hpq)).finite).subset hsub)

private lemma measure_restrict_finset_eq_sum (μ : Measure ℝ) (J : Finset ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (μ.restrict (J : Set ℝ)) S = ∑ t ∈ J, μ {t} * (Measure.dirac t) S := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.coe_insert, Finset.sum_insert ha, ← ih, Measure.restrict_apply hS,
      Measure.restrict_apply hS]
    have hd : Disjoint (S ∩ {a}) (S ∩ (J : Set ℝ)) :=
      Set.disjoint_left.mpr fun _ ⟨_, hxa⟩ ⟨_, hxJ⟩ ↦ ha (Set.mem_singleton_iff.mp hxa ▸ hxJ)
    rw [show S ∩ insert a (J : Set ℝ) = (S ∩ {a}) ∪ (S ∩ (J : Set ℝ)) by
        ext x; simp [and_or_left],
      measure_union hd (hS.inter J.measurableSet), Measure.dirac_apply' _ hS]
    by_cases haS : a ∈ S
    · rw [show S ∩ {a} = {a} by ext x; simp [haS], Set.indicator_of_mem haS]; simp
    · rw [show S ∩ {a} = ∅ by ext x; simp [haS], Set.indicator_of_notMem haS]; simp

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (J : Finset ι) (m : ι → Measure α) (S : Set α) : (∑ t ∈ J, m t) S = ∑ t ∈ J, m t S := by
  classical induction J using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Purely atomic representation of `(arcLengthFun θ hθ0 hθpi P).measure` for a `V_θ`-polytope
`P : RecessionConvexSet (wedgeCone θ)`. -/
theorem measure_arcLengthFun_eq_sum_of_isVPolytope {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (P : RecessionConvexSet (wedgeCone θ))
    (hP : IsVPolytope (wedgeCone θ) (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    (arcLengthFun θ hθ0 hθpi P).measure =
      ∑ t ∈ (finite_nonSubsingleton_supportFaceSet_of_isVPolytope hθ0 hθpi P hP).toFinset,
        ENNReal.ofReal
          (Metric.diam (supportFaceSet (P : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t))) •
          Measure.dirac t := by
  classical
  set fP := arcLengthFun θ hθ0 hθpi P
  set Jfin := (finite_nonSubsingleton_supportFaceSet_of_isVPolytope hθ0 hθpi P hP).toFinset
  let J : Set ℝ := (Jfin : Set ℝ)
  have hJ_eq : J = {t ∈ Set.Ioo (-θ) θ |
      ¬ (supportFaceSet (P : Set E2) (unitDir t)).Subsingleton} := by ext t; simp [J, Jfin]
  obtain ⟨S, hPS⟩ := (isVPolytope_iff_exists_finset (wedgeCone θ) (P : Set E2)).mp hP
  have hS_ne := finset_nonempty_of_isVPolytope P hPS
  have hnull_compl : fP.measure (Set.Ioo (-θ) θ \ J) = 0 := by
    refine measure_null_of_locally_null _ fun t ⟨ht_oo, ht_nJ⟩ ↦ ?_
    rw [hJ_eq] at ht_nJ; simp only [Set.mem_ofPred_eq, ht_oo, true_and, not_not] at ht_nJ
    obtain ⟨s₀, hs₀S, hs₀_max⟩ := S.exists_max_image (fun s ↦ ⟪s, unitDir t⟫) hS_ne
    have hstrict : ∀ s ∈ S, s ≠ s₀ → ⟪s, unitDir t⟫ < ⟪s₀, unitDir t⟫ := fun s hs hne ↦
      lt_of_le_of_ne (hs₀_max s hs) fun heq ↦ hne (ht_nJ (by
        rw [supportFaceSet_vPolytope_eq hθ0 hθpi P hS_ne hPS ht_oo]
        exact ⟨subset_convexHull ℝ _ hs, fun y hy ↦ by
          rw [heq]; exact (mem_supportFaceSet_convexHull_finset_of_max hs₀S hs₀_max).2 y hy⟩)
        (by rw [supportFaceSet_vPolytope_eq hθ0 hθpi P hS_ne hPS ht_oo]
            exact mem_supportFaceSet_convexHull_finset_of_max hs₀S hs₀_max))
    have hnbhd : {u : ℝ | u ∈ Set.Ioo (-θ) θ ∧
        ∀ s ∈ S, s ≠ s₀ → ⟪s, unitDir u⟫ < ⟪s₀, unitDir u⟫} ∈ 𝓝 t :=
      (Filter.inter_mem (IsOpen.mem_nhds isOpen_Ioo ht_oo)
        ((Filter.eventually_all_finset S).mpr fun s hs ↦
          if h : s = s₀ then Eventually.of_forall fun _ hne ↦ (hne h).elim
          else Eventually.mono ((isOpen_lt (continuous_const.inner (𝕜 := ℝ) continuous_unitDir)
            (continuous_const.inner (𝕜 := ℝ) continuous_unitDir)).mem_nhds
            (hstrict s hs h)) fun _ hu _ ↦ hu))
    obtain ⟨δ, hδ, hsub_nbhd⟩ := Metric.mem_nhds_iff.mp hnbhd
    let a := t - δ / 2; let b := t + δ / 2
    have hmem_ab : ∀ u ∈ Set.Icc a b, u ∈ Set.Ioo (-θ) θ ∧
        ∀ s ∈ S, s ≠ s₀ → ⟪s, unitDir u⟫ < ⟪s₀, unitDir u⟫ := fun u hu ↦
      hsub_nbhd (Metric.mem_ball.mpr (by
        dsimp only [a, b] at hu; rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1, hδ], by linarith [hu.2, hδ]⟩))
    have hmid_const : ∀ u ∈ Set.Icc a b, boundaryMidpoint θ P u = s₀ := fun u hu ↦ by
      have hu_oo := (hmem_ab u hu).1
      have hmax_u : ∀ s ∈ S, ⟪s, unitDir u⟫ ≤ ⟪s₀, unitDir u⟫ := fun s hs ↦
        if h : s = s₀ then h ▸ le_rfl else ((hmem_ab u hu).2 s hs h).le
      have hx_mem := boundaryMidpoint_mem_supportFaceSet hθ0 hθpi P hu_oo
      rw [supportFaceSet_vPolytope_eq hθ0 hθpi P hS_ne hPS hu_oo] at hx_mem
      have hx_hull := hx_mem.1; rw [S.convexHull_eq] at hx_hull
      obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
      rw [S.centerMass_eq_of_sum_1 _ hw1] at hcm; dsimp only [id_eq] at hcm
      have hzero : ∀ s ∈ S, s ≠ s₀ → w s = 0 := fun s hs hne ↦
        weights_zero_of_convexHull_supportFaceSet hs₀S hmax_u hx_mem hw0 hw1 hcm s hs
          ((hmem_ab u hu).2 s hs hne)
      have hw0_s : w s₀ = 1 := by
        have := Finset.sum_eq_single s₀ hzero (fun h ↦ (h hs₀S).elim); linarith
      rw [← hcm, Finset.sum_eq_single s₀ (fun s hs hne ↦ by rw [hzero s hs hne, zero_smul])
        (fun h ↦ (h hs₀S).elim), hw0_s, one_smul]
    set yP := secondCoordArcLength θ hθ0 hθpi P
    have ha_oo := (hmem_ab a ⟨le_rfl, by dsimp [a, b]; linarith⟩).1
    have hb_oo := (hmem_ab b ⟨by dsimp [a, b]; linarith, le_rfl⟩).1
    have hy_ab : yP.measure (Set.Ioo a b) = 0 := by
      rw [yP.measure_Ioo ha_oo hb_oo, ENNReal.ofReal_eq_zero]
      have ht_ab : t ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
      have hL_le : sSup ((yP : ℝ → ℝ) '' Set.Ioo (-θ) b) ≤ s₀ 1 - boundaryMidpoint θ P 0 1 := by
        refine csSup_le ((Set.nonempty_Ioo.mpr hb_oo.1).image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_
        rcases le_or_gt u t with hut | htu
        · have hm := yP.monotoneOn ⟨hu.1, hu.2.trans hb_oo.2⟩ (hmem_ab t ht_ab).1 hut
          rwa [secondCoordArcLength_apply_of_mem hθ0 hθpi P (hmem_ab t ht_ab).1,
            hmid_const t ht_ab] at hm
        · rw [secondCoordArcLength_apply_of_mem hθ0 hθpi P ⟨hu.1, hu.2.trans hb_oo.2⟩,
            hmid_const u ⟨by dsimp [a]; linarith, hu.2.le⟩]
      have hR_ge : s₀ 1 - boundaryMidpoint θ P 0 1 ≤ sInf ((yP : ℝ → ℝ) '' Set.Ioo a θ) := by
        refine le_csInf ((Set.nonempty_Ioo.mpr ha_oo.2).image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_
        rcases le_or_gt t u with htu | hut
        · have hm := yP.monotoneOn (hmem_ab t ht_ab).1 ⟨ha_oo.1.trans hu.1, hu.2⟩ htu
          rwa [secondCoordArcLength_apply_of_mem hθ0 hθpi P (hmem_ab t ht_ab).1,
            hmid_const t ht_ab] at hm
        · rw [secondCoordArcLength_apply_of_mem hθ0 hθpi P ⟨ha_oo.1.trans hu.1, hu.2⟩,
            hmid_const u ⟨hu.1.le, by dsimp [b]; linarith⟩]
      linarith
    have hf_ab : fP.measure (Set.Ioo a b) = 0 := by
      rw [measure_arcLengthFun, withDensity_apply _ isOpen_Ioo.measurableSet,
        Measure.restrict_eq_zero.mpr hy_ab, lintegral_zero_measure]
    refine ⟨Set.Ioo a b ∩ (Set.Ioo (-θ) θ \ J), ?_, measure_mono_null Set.inter_subset_left hf_ab⟩
    rw [Set.inter_comm]
    exact inter_mem_nhdsWithin (Set.Ioo (-θ) θ \ J)
      (IsOpen.mem_nhds isOpen_Ioo
        ⟨sub_lt_self t (half_pos hδ), lt_add_of_pos_right t (half_pos hδ)⟩)
  have hf_res : fP.measure = fP.measure.restrict J := by
    have hsplit := Measure.restrict_add_restrict_compl (μ := fP.measure) Jfin.measurableSet
    have hJc : fP.measure.restrict Jᶜ = 0 := by
      rw [Measure.restrict_eq_zero]
      exact measure_mono_null (fun t ht ↦ if h : t ∈ Set.Ioo (-θ) θ then Or.inr ⟨h, ht⟩
        else Or.inl h) (measure_union_null fP.measure_compl_Ioo hnull_compl)
    rw [hJc, add_zero] at hsplit; exact hsplit.symm
  ext S hS
  rw [hf_res, measure_restrict_finset_eq_sum fP.measure Jfin hS, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_oo : t ∈ Set.Ioo (-θ) θ := by have : t ∈ J := ht; rw [hJ_eq] at this; exact this.1
  have hne_top := ne_top_of_le_ne_top (fP.measure_Icc_ne_top ht_oo.1 ht_oo.2)
    (measure_mono (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩))
  rw [smul_apply, smul_eq_mul, ← jump_arcLengthFun_eq_diam_supportFaceSet hθ0 hθpi P ht_oo,
    Measure.real, ENNReal.ofReal_toReal hne_top]

/-- For a `V_θ`-polytope `P` and any `K : RecessionConvexSet (wedgeCone θ)`,
`Precedes (arcLengthFun ... P) (arcLengthFun ... K)` holds iff the supporting-face diameter of `P`
is at most that of `K` at every angle in `Set.Ioo (-θ) θ`. -/
theorem precedes_arcLengthFun_iff_forall_diam_le_of_isVPolytope {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (P K : RecessionConvexSet (wedgeCone θ))
    (hP : IsVPolytope (wedgeCone θ) (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    Precedes (arcLengthFun θ hθ0 hθpi P) (arcLengthFun θ hθ0 hθpi K) ↔
      ∀ t ∈ Set.Ioo (-θ) θ,
        Metric.diam (supportFaceSet (P : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) ≤
          Metric.diam (supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t)) := by
  rw [precedes_iff_measure_le]; constructor
  · intro hle t ht
    rw [← jump_arcLengthFun_eq_diam_supportFaceSet hθ0 hθpi P ht,
      ← jump_arcLengthFun_eq_diam_supportFaceSet hθ0 hθpi K ht]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ((arcLengthFun θ hθ0 hθpi K).measure_Icc_ne_top
      ht.1 ht.2) (measure_mono (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩))) (hle {t})
  · intro hdiam; rw [measure_arcLengthFun_eq_sum_of_isVPolytope hθ0 hθpi P hP, Measure.le_iff]
    intro S hS; rw [measure_finset_sum_apply]
    set Jfin := (finite_nonSubsingleton_supportFaceSet_of_isVPolytope hθ0 hθpi P hP).toFinset
    have hle_sum : ∑ t ∈ Jfin,
        (ENNReal.ofReal (Metric.diam (supportFaceSet (P : Set E2) (unitDir t))) •
          Measure.dirac t) S ≤
        ∑ t ∈ Jfin, (arcLengthFun θ hθ0 hθpi K).measure {t} * (Measure.dirac t) S := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      have ht_oo : t ∈ Set.Ioo (-θ) θ := by
        have : t ∈ Jfin := ht
        simp only [Jfin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this; exact this.1
      have hne := ne_top_of_le_ne_top
        ((arcLengthFun θ hθ0 hθpi K).measure_Icc_ne_top ht_oo.1 ht_oo.2)
        (measure_mono (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩))
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal ((hdiam t ht_oo).trans_eq
        (jump_arcLengthFun_eq_diam_supportFaceSet hθ0 hθpi K ht_oo).symm)
    refine hle_sum.trans ?_
    rw [← measure_restrict_finset_eq_sum (arcLengthFun θ hθ0 hθpi K).measure Jfin hS]
    exact Measure.restrict_le_self S

/-- Translate-containment characterization of `Precedes` for a `V_θ`-polytope `P`. -/
theorem precedes_arcLengthFun_iff_forall_exists_vadd_subset_of_isVPolytope {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (P K : RecessionConvexSet (wedgeCone θ))
    (hP : IsVPolytope (wedgeCone θ) (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    Precedes (arcLengthFun θ hθ0 hθpi P) (arcLengthFun θ hθ0 hθpi K) ↔
      ∀ t ∈ Set.Ioo (-θ) θ, ∃ v : EuclideanSpace ℝ (Fin 2),
        v +ᵥ supportFaceSet (P : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t) ⊆
          supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (unitDir t) := by
  rw [precedes_arcLengthFun_iff_forall_diam_le_of_isVPolytope hθ0 hθpi P K hP]
  refine ⟨fun hdiam t ht ↦ ?_, fun hv t ht ↦ ?_⟩
  · set aP := sInf ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (P : Set E2) (unitDir t))
    set dP := sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (P : Set E2))
    set aK := sInf ((fun x ↦ ⟪x, unitNormal t⟫) '' supportFaceSet (K : Set E2) (unitDir t))
    set dK := sSup ((fun x ↦ ⟪x, unitDir t⟫) '' (K : Set E2))
    have hle := hdiam t ht
    rw [diam_supportFaceSet_unitDir hθ0 hθpi P ht, diam_supportFaceSet_unitDir hθ0 hθpi K ht]
      at hle
    refine ⟨(aK - aP) • unitNormal t + (dK - dP) • unitDir t, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [supportFaceSet_unitDir_eq_image_Icc hθ0 hθpi P ht] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [supportFaceSet_unitDir_eq_image_Icc hθ0 hθpi K ht]
    refine ⟨r + (aK - aP), ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    dsimp only; rw [vadd_eq_add]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · obtain ⟨v, hvsub⟩ := hv t ht
    rw [← (isometry_vadd E2 v).diam_image (supportFaceSet (P : Set E2) (unitDir t))]
    exact Metric.diam_mono hvsub (isCompact_supportFaceSet_unitDir hθ0 hθpi K ht).isBounded

end PolytopeJumps

end Convex
