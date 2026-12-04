module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeGreenComparison.TruncRealWigner
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeGreenComparison.RealCumulantEngine
public import PaperLib.Probability.RandomMatrixUniversality.EdgeWindowAsymptotics

import PaperLib.Probability.RandomMatrixUniversality.StrongLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.SpectralEdgeBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# GOE Interpolation Bridge, Edge Semicircle Tail Bounds, and Soft-Edge Transfer

Under standard Lean axioms, bridge from `IsNormalizedTruncRealWigner` to
`IsInterpolatedRealWigner`, local semicircle
edge sandwich and resolvent good-event tail bounds for interpolated Wigner--GOE ensembles, and
truncation-to-original soft-edge universality transfer for real symmetric (`β = 1`) standard Wigner
ensembles.

## Main declarations

* `ProbabilityTheory.truncRealMomentSeq`, `ProbabilityTheory.truncRealMomentSeq_def`,
  `ProbabilityTheory.truncRealMomentSeq_zero`, `ProbabilityTheory.truncRealMomentSeq_succ`.
* `ProbabilityTheory.IsNormalizedTruncRealWigner.isInterpolatedRealWigner`,
  `ProbabilityTheory.exists_interpolatedRealWigner_of_standard_wigner`.
* `ProbabilityTheory.exists_isInterpolatedRealWigner_gaussianEnsemble_one`,
  `ProbabilityTheory.not_isInterpolatedRealWigner_zero`.
* `ProbabilityTheory.eventually_prob_not_mem_edgeResolventGood_interp_goe`,
  `ProbabilityTheory.tendsto_edgeSandwichGoodEvent_compl_trunc_goe`,
  `ProbabilityTheory.tendsto_edgeSandwichGoodEvent_compl_goe`.
* `ProbabilityTheory.tendsto_edgeEigGapProb_sub_of_trunc_goe`,
  `ProbabilityTheory.tendsto_edgeEigGapProb_of_trunc_goe`.
-/

public section
noncomputable section

open Complex Finset Filter Function MeasureTheory ProbabilityTheory Set Topology
  TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Part 1: Bridge from `IsNormalizedTruncRealWigner` to `IsInterpolatedRealWigner` -/
section InterpBridge

/-- Moment sequence bounding all `r ≥ 0` real-entry moments of `truncRealWignerMatrix`. -/
def truncRealMomentSeq (μ : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else (8 / 3 : ℝ) ^ r * (μ r + (μ 1) ^ r)

/-- Definitional expansion of `ProbabilityTheory.truncRealMomentSeq`. -/
theorem truncRealMomentSeq_def (μ : ℕ → ℝ) (r : ℕ) :
    truncRealMomentSeq μ r =
      if r = 0 then 1 else (8 / 3 : ℝ) ^ r * (μ r + (μ 1) ^ r) := (rfl)

@[simp, grind =]
theorem truncRealMomentSeq_zero (μ : ℕ → ℝ) : truncRealMomentSeq μ 0 = 1 := by
  simp [truncRealMomentSeq]

@[simp, grind =]
theorem truncRealMomentSeq_succ (μ : ℕ → ℝ) (m : ℕ) :
    truncRealMomentSeq μ (m + 1) =
      (8 / 3 : ℝ) ^ (m + 1) * (μ (m + 1) + (μ 1) ^ (m + 1)) := by
  simp [truncRealMomentSeq]

private def upperCoordIdx {N : ℕ} (a k : Fin N) : {p : Fin N × Fin N // p.1 ≤ p.2} :=
  if h : a ≤ k then ⟨(a, k), h⟩ else ⟨(k, a), le_of_not_ge h⟩

private def realSymmOfUpper {N : ℕ} (u : {p : Fin N × Fin N // p.1 ≤ p.2} → ℝ) :
    Matrix (Fin N) (Fin N) ℂ := fun i j ↦ (u (upperCoordIdx i j) : ℂ)

private lemma measurable_realSymmOfUpper {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f : α → {p : Fin N × Fin N // p.1 ≤ p.2} → ℝ} (hf : ∀ q, Measurable fun x ↦ f x q)
    (i j : Fin N) : Measurable fun x ↦ realSymmOfUpper (f x) i j :=
  Complex.measurable_ofReal.comp (hf (upperCoordIdx i j))

private lemma re_eq_upperCoordIdx {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsHermitian) (a k : Fin N) :
    (Y a k).re = (Y (upperCoordIdx a k).1.1 (upperCoordIdx a k).1.2).re := by
  dsimp only [upperCoordIdx]; split_ifs with h
  · rfl
  · rw [show Y a k = star (Y k a) by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hY.eq a) k).symm]; rfl

private lemma sub_re_symmElementary_eq_realSymmOfUpper {N : ℕ}
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) (hreal : ∀ i j, (Y i j).im = 0)
    (a k : Fin N) :
    Y - (Y a k).re • Matrix.symmElementary a k =
      realSymmOfUpper (Function.update
        (fun q : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ (Y q.1.1 q.1.2).re)
        (upperCoordIdx a k) 0) := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, realSymmOfUpper]
  have hYij : Y i j = ((Y (upperCoordIdx i j).1.1 (upperCoordIdx i j).1.2).re : ℂ) :=
    Complex.ext (by simpa using re_eq_upperCoordIdx hY i j) (by simpa using hreal i j)
  have hidx : upperCoordIdx i j = upperCoordIdx a k ↔ (i = a ∧ j = k) ∨ (i = k ∧ j = a) := by
    have h1 : upperCoordIdx i j = upperCoordIdx a k ↔
        (if i ≤ j then (i, j) else (j, i)) = (if a ≤ k then (a, k) else (k, a)) := by
      dsimp only [upperCoordIdx]; split_ifs <;> simp
    rw [h1]; split_ifs <;> simp only [Prod.mk.injEq] <;>
      constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  have hS : Matrix.symmElementary a k i j =
      if upperCoordIdx i j = upperCoordIdx a k then 1 else 0 := by
    simp only [hidx]; by_cases hak : a = k
    · subst hak; simp only [Matrix.symmElementary_self, Matrix.single_apply, or_self]
      by_cases h : i = a ∧ j = a
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h, show ¬(a = i ∧ a = j) from fun ⟨u, v⟩ ↦ h ⟨u.symm, v.symm⟩]
    · simp only [Matrix.symmElementary_of_ne hak, Matrix.add_apply, Matrix.single_apply]
      by_cases h1 : i = a ∧ j = k
      · rcases h1 with ⟨rfl, rfl⟩; simp [hak, Ne.symm hak]
      · by_cases h2 : i = k ∧ j = a
        · rcases h2 with ⟨rfl, rfl⟩; simp [hak, Ne.symm hak]
        · simp [h1, h2, show ¬(a = i ∧ k = j) from fun ⟨u, v⟩ ↦ h1 ⟨u.symm, v.symm⟩,
            show ¬(k = i ∧ a = j) from fun ⟨u, v⟩ ↦ h2 ⟨u.symm, v.symm⟩]
  rw [hYij, hS]; by_cases hq : upperCoordIdx i j = upperCoordIdx a k
  · rw [hq, ite_eq_left rfl, Function.update_self, ← re_eq_upperCoordIdx hY a k]; simp
  · rw [ite_eq_right hq, Function.update_of_ne hq]; simp

private lemma indepFun_fst_prod_of_indepFun_gib
    {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {f : Ω₁ → α} {g : Ω₁ → β} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) (P.prod Q) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    ((hg.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr ?_
  have h1 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ f p.1) = P.map f := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ f p.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = (P.map g).prod Q := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = Prod.map g id from rfl,
      ← Measure.map_prod_map P Q hg measurable_id, Measure.map_id]
  have h3 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
      (P.map f).prod ((P.map g).prod Q) := by
    let e := MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := Ω₂)
    rw [show (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
        e ∘ Prod.map (fun ω ↦ (f ω, g ω)) id from rfl,
      ← Measure.map_map e.measurable ((hf.prodMk hg).prodMap measurable_id),
      ← Measure.map_prod_map P Q (hf.prodMk hg) measurable_id, Measure.map_id,
      (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hfg]
    exact (MeasureTheory.measurePreserving_prodAssoc (P.map f) (P.map g) Q).map_eq
  change (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
    ((P.prod Q).map (fun p ↦ f p.1)).prod ((P.prod Q).map (fun p ↦ (g p.1, p.2)))
  rw [h1, h2, h3]

private lemma indepFun_snd_prod_of_indepFun_gib
    {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {f : Ω₂ → α} {g : Ω₂ → β} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g Q) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.2) (fun p : Ω₁ × Ω₂ ↦ (p.1, g p.2)) (P.prod Q) := by
  have hfst : IndepFun (fun p : Ω₂ × Ω₁ ↦ f p.1) (fun p : Ω₂ × Ω₁ ↦ (p.2, g p.1)) (Q.prod P) :=
    ((indepFun_fst_prod_of_indepFun_gib (Q := P) hf hg hfg).comp
      measurable_id MeasurableEquiv.prodComm.measurable).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  have hmp : MeasurePreserving Prod.swap (P.prod Q) (Q.prod P) := Measure.measurePreserving_swap
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
  have hm1 : MeasurableSet ((fun p : Ω₂ × Ω₁ ↦ f p.1) ⁻¹' s) := (hf.comp measurable_fst) hs
  have hm2 : MeasurableSet ((fun p : Ω₂ × Ω₁ ↦ (p.2, g p.1)) ⁻¹' t) :=
    (measurable_snd.prodMk (hg.comp measurable_fst)) ht
  exact (hmp.measure_preimage (hm1.inter hm2).nullMeasurableSet).trans <|
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hfst s t hs ht).trans <| by
      rw [← hmp.measure_preimage hm1.nullMeasurableSet,
        ← hmp.measure_preimage hm2.nullMeasurableSet]; rfl

private lemma indepFun_upper_update_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {X : {p : Fin N × Fin N // p.1 ≤ p.2} → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (i₀ : {p : Fin N × Fin N // p.1 ≤ p.2}) :
    IndepFun (X i₀) (fun ω ↦ Function.update (fun i ↦ X i ω) i₀ 0) P := by
  let S : Finset {p : Fin N × Fin N // p.1 ≤ p.2} := {i₀}
  let T : Finset {p : Fin N × Fin N // p.1 ≤ p.2} := Finset.univ.erase i₀
  have hind := hX_ind.indepFun_finset S T
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)) hX_meas
  let φ₁ : (S → ℝ) → ℝ := fun u ↦ u ⟨i₀, Finset.mem_singleton_self i₀⟩
  let φ₂ : (T → ℝ) → ({p : Fin N × Fin N // p.1 ≤ p.2} → ℝ) := fun v i ↦
    if h : i = i₀ then 0 else v ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = i₀
    · simp only [φ₂, dite_eq_left h]; exact measurable_const
    · simp only [φ₂, dite_eq_right h]; exact measurable_pi_apply _
  refine (hind.comp hφ₁ hφ₂).congr
    (.of_forall fun _ ↦ rfl) (.of_forall fun ω ↦ funext fun i ↦ ?_)
  by_cases h : i = i₀
  · subst h; simp [φ₂]
  · simp [φ₂, h]

private lemma measurable_gaussianEnsemble_one_apply_gib (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_eq_one _ rfl hji]; fun_prop

private lemma map_const_mul_eval_gaussianMatrixMeasure_gib {N : ℕ} (q : Fin N × Fin N) (c : ℝ) :
    (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ c * g q) =
      gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
  have hcm : Measurable (fun x : ℝ ↦ c * x) := measurable_id.const_mul c
  rw [show (fun g : Fin N × Fin N → ℝ ↦ c * g q) = (fun x : ℝ ↦ c * x) ∘ (fun g ↦ g q) from rfl,
    ← Measure.map_map hcm (measurable_pi_apply q), (hasLaw_eval_gaussianMatrixMeasure N q).map_eq,
    gaussianReal_map_const_mul c, mul_zero, mul_one]; rfl

private lemma gaussianEnsemble_one_re_eq {N : ℕ} (g : Fin N × Fin N → ℝ) (a k : Fin N) :
    (gaussianEnsemble 1 N g a k).re =
      (if a = k then (Real.sqrt N)⁻¹ * Real.sqrt 2 else (Real.sqrt N)⁻¹) *
        g (upperCoordIdx a k).1 := by
  have hge : gaussianEnsemble 1 N g a k =
      (((if a = k then (Real.sqrt N)⁻¹ * Real.sqrt 2 else (Real.sqrt N)⁻¹) *
        g (upperCoordIdx a k).1 : ℝ) : ℂ) := by
    dsimp only [upperCoordIdx]; rcases lt_trichotomy a k with h | rfl | h
    · rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl h, dite_eq_left h.le, ite_eq_right h.ne]
      push_cast; ring
    · rw [gaussianEnsemble_apply_self_of_eq_one g rfl a, dite_eq_left le_rfl, ite_eq_left rfl]
      push_cast; ring
    · rw [gaussianEnsemble_apply_of_gt_of_eq_one g rfl h, dite_eq_right h.not_ge,
        ite_eq_right h.ne']; push_cast; ring
  rw [hge, Complex.ofReal_re]

/-- Build `IsInterpolatedRealWigner` on the product probability space `Ω × (Fin N × Fin N → ℝ)`
from `IsNormalizedTruncRealWigner A P c₂ τ` together with uniform `√N`-scaled real-entry moment
bounds `μ`. -/
theorem IsNormalizedTruncRealWigner.isInterpolatedRealWigner
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₂ τ : ℝ} (hA : IsNormalizedTruncRealWigner A P c₂ τ)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hmom : ∀ r (i j : Fin N), ∫ ω, |Real.sqrt N * (A ω i j).re| ^ r ∂P ≤ μ r) (θ : ℝ) :
    IsInterpolatedRealWigner (P.prod (gaussianMatrixMeasure N))
      (fun p ↦ A p.1) (fun p ↦ gaussianEnsemble 1 N p.2)
      θ c₂ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) μ := by
  set P_prod := P.prod (gaussianMatrixMeasure N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ :=
    (div_nonneg_iff.mp ((integral_nonneg fun _ ↦ sq_nonneg _).trans
      (hA.integral_sq_diag_le ⟨0, hN⟩))).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  let Idx := {p : Fin N × Fin N // p.1 ≤ p.2}
  have hA_umeas : ∀ q : Idx, Measurable (fun ω ↦ (A ω q.1.1 q.1.2).re) :=
    fun q ↦ Complex.measurable_re.comp (hA.measurable_entry q.1.1 q.1.2)
  have hA_ind_q (q₀ : Idx) :
      IndepFun (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (A p.1 q₀.1.1 q₀.1.2).re)
        (fun p : Ω × (Fin N × Fin N → ℝ) ↦ Real.cos θ • realSymmOfUpper
          (Function.update (fun q : Idx ↦ (A p.1 q.1.1 q.1.2).re) q₀ 0) +
          Real.sin θ • gaussianEnsemble 1 N p.2) P_prod := by
    have hupd_m : Measurable (fun ω ↦ Function.update (fun q : Idx ↦ (A ω q.1.1 q.1.2).re) q₀ 0) :=
      measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q = q₀
        · subst hq; simp only [Function.update_self]; exact measurable_const
        · simp only [Function.update_of_ne hq]; exact hA_umeas q
    exact (indepFun_fst_prod_of_indepFun_gib (Q := gaussianMatrixMeasure N)
      (hA_umeas q₀) hupd_m (indepFun_upper_update_zero hA_umeas hA.indep_upper q₀)).comp
      measurable_id (Matrix.measurable_iff.mpr fun i j ↦
        ((measurable_realSymmOfUpper (fun q ↦ (measurable_pi_apply q).comp measurable_fst) i j
          ).const_smul (Real.cos θ)).add
          (((measurable_gaussianEnsemble_one_apply_gib N i j).comp measurable_snd).const_smul
            (Real.sin θ)))
  have hG_ind_q (q₀ : Idx) :
      IndepFun (fun p : Ω × (Fin N × Fin N → ℝ) ↦ p.2 q₀.1)
        (fun p : Ω × (Fin N × Fin N → ℝ) ↦ Real.cos θ • A p.1 + Real.sin θ • realSymmOfUpper
          (Function.update (fun q : Idx ↦ (gaussianEnsemble 1 N p.2 q.1.1 q.1.2).re) q₀ 0))
        P_prod := by
    have hG_uind := (iIndepFun_eval_gaussianMatrixMeasure N).precomp
      (Subtype.val_injective (p := fun p : Fin N × Fin N ↦ p.1 ≤ p.2))
    have hupd_m : Measurable (fun g : Fin N × Fin N → ℝ ↦
        Function.update (fun q : Idx ↦ g q.1) q₀ 0) :=
      measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q = q₀
        · subst hq; simp only [Function.update_self]; exact measurable_const
        · simp only [Function.update_of_ne hq]; exact measurable_pi_apply q.1
    let σ : Idx → ℝ := fun q ↦
      if q.1.1 = q.1.2 then (Real.sqrt N)⁻¹ * Real.sqrt 2 else (Real.sqrt N)⁻¹
    let ψ : Ω × (Idx → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
      fun u ↦ Real.cos θ • A u.1 + Real.sin θ • realSymmOfUpper (fun q ↦ σ q * u.2 q)
    have hψ_m : Measurable ψ := Matrix.measurable_iff.mpr fun i j ↦
      (((hA.measurable_entry i j).comp measurable_fst).const_smul (Real.cos θ)).add
        ((measurable_realSymmOfUpper
          (fun q ↦ ((measurable_pi_apply q).comp measurable_snd).const_mul (σ q)) i j
          ).const_smul (Real.sin θ))
    refine ((indepFun_snd_prod_of_indepFun_gib (P := P) (measurable_pi_apply q₀.1) hupd_m
      (indepFun_upper_update_zero (fun q : Idx ↦ measurable_pi_apply q.1) hG_uind q₀)).comp
      measurable_id hψ_m).congr (.of_forall fun _ ↦ rfl) (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, ψ]; congr 2; congr 1; funext q
    by_cases hq : q = q₀
    · subst hq; simp [σ]
    · simp only [Function.update_of_ne hq, gaussianEnsemble_one_re_eq, σ]
      rw [show (upperCoordIdx q.1.1 q.1.2).1 = q.1 by simp [upperCoordIdx, q.2]]
  have hG_law (a k : Fin N) (c : ℝ)
      (hc : ∀ g : Fin N × Fin N → ℝ, (gaussianEnsemble 1 N g a k).re =
        c * g (upperCoordIdx a k).1) :
      P_prod.map (fun p ↦ (gaussianEnsemble 1 N p.2 a k).re) =
        gaussianReal 0 (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) := by
    have hfn : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 1 N p.2 a k).re) =
        (fun g : Fin N × Fin N → ℝ ↦ c * g (upperCoordIdx a k).1) ∘ Prod.snd :=
      funext fun p ↦ hc p.2
    have hcm : Measurable (fun g : Fin N × Fin N → ℝ ↦ c * g (upperCoordIdx a k).1) :=
      (measurable_pi_apply (upperCoordIdx a k).1 :
        Measurable fun g : Fin N × Fin N → ℝ ↦ g (upperCoordIdx a k).1).const_mul c
    rw [hfn, ← Measure.map_map hcm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      map_const_mul_eval_gaussianMatrixMeasure_gib]
  have hA_smul_sub (a k : Fin N) (p : Ω × (Fin N × Fin N → ℝ)) :
      (Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 1 N p.2) -
        (Real.cos θ * (A p.1 a k).re) • Matrix.symmElementary a k =
      Real.cos θ • realSymmOfUpper
        (Function.update (fun q : Idx ↦ (A p.1 q.1.1 q.1.2).re) (upperCoordIdx a k) 0) +
      Real.sin θ • gaussianEnsemble 1 N p.2 := by
    rw [← sub_re_symmElementary_eq_realSymmOfUpper (hA.isHermitian p.1)
      ((isRealSymmetricEnsemble_def A).mp hA.isRealSymmetric p.1) a k, smul_sub, mul_smul]; abel
  have hG_smul_sub (a k : Fin N) (p : Ω × (Fin N × Fin N → ℝ)) :
      (Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 1 N p.2) -
        (Real.sin θ * (gaussianEnsemble 1 N p.2 a k).re) • Matrix.symmElementary a k =
      Real.cos θ • A p.1 + Real.sin θ • realSymmOfUpper
        (Function.update (fun q : Idx ↦ (gaussianEnsemble 1 N p.2 q.1.1 q.1.2).re)
          (upperCoordIdx a k) 0) := by
    rw [← sub_re_symmElementary_eq_realSymmOfUpper (isHermitian_gaussianEnsemble 1 N p.2)
      ((isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussianEnsemble_one N) p.2)
      a k, smul_sub, mul_smul]; abel
  have hfst_int {f : Ω → ℝ} : ∫ p : Ω × (Fin N × Fin N → ℝ), f p.1 ∂P_prod = ∫ ω, f ω ∂P := by
    rw [integral_fun_fst f, probReal_univ, one_smul]
  refine
    { hA_herm := fun p ↦ hA.isHermitian p.1
      hG_herm := fun p ↦ isHermitian_gaussianEnsemble 1 N p.2
      hA_real := (isRealSymmetricEnsemble_def _).mpr fun p ↦
        (isRealSymmetricEnsemble_def A).mp hA.isRealSymmetric p.1
      hG_real := (isRealSymmetricEnsemble_def _).mpr fun p ↦
        (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussianEnsemble_one N) p.2
      hA_meas := fun i j ↦ (hA.measurable_entry i j).comp measurable_fst
      hG_meas := fun i j ↦ (measurable_gaussianEnsemble_one_apply_gib N i j).comp measurable_snd
      hR_nonneg := by positivity
      hc₂_nonneg := hc₂_nn
      hμ_nonneg := hμ
      hA_re_indep := fun a k ↦ (hA_ind_q (upperCoordIdx a k)).congr
        (.of_forall fun p ↦ (re_eq_upperCoordIdx (hA.isHermitian p.1) a k).symm)
        (.of_forall fun p ↦ (hA_smul_sub a k p).symm)
      hG_re_indep := fun a k ↦
        ((hG_ind_q (upperCoordIdx a k)).comp (measurable_id.const_mul _) measurable_id).congr
          (.of_forall fun p ↦ (gaussianEnsemble_one_re_eq p.2 a k).symm)
          (.of_forall fun p ↦ (hG_smul_sub a k p).symm)
      hA_re_mean := fun a k ↦ hfst_int.trans (hA.integral_re_eq_zero a k)
      hA_re_var_off := fun a k hak ↦ hfst_int.trans (hA.integral_sq_offDiag a k hak)
      hA_re_var_diag := fun a ↦ hfst_int.trans_le (hA.integral_sq_diag_le a)
      hA_re_bound := fun p a k ↦ by simpa [neg_div] using hA.abs_re_le p.1 a k
      hA_re_mom := fun r a k ↦ hfst_int.trans_le (hmom r a k)
      hG_re_law_diag := fun a ↦ by
        rw [hG_law a a ((Real.sqrt N)⁻¹ * Real.sqrt 2) fun g ↦ by
          simpa using gaussianEnsemble_one_re_eq g a a]
        congr 1; apply NNReal.eq
        change (((Real.sqrt N)⁻¹ * Real.sqrt 2) ^ 2 : ℝ) = 2 * (N : ℝ)⁻¹
        rw [mul_pow, inv_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt zero_le_two, mul_comm]
      hG_re_law_off := fun a k hak ↦ by
        rw [hG_law a k (Real.sqrt N)⁻¹ fun g ↦ by
          simpa [hak] using gaussianEnsemble_one_re_eq g a k]
        congr 1; apply NNReal.eq; simp [inv_pow, Real.sq_sqrt hNpos.le] }

/-- Convenience wrapper: for any real symmetric standard Wigner ensemble with uniform moments
and any `τ > 0`, for all sufficiently large `N ≥ N₀`, `truncRealWignerMatrix` satisfies both
`IsNormalizedTruncRealWigner` and `IsInterpolatedRealWigner` (uniformly in `θ : ℝ`). -/
theorem exists_interpolatedRealWigner_of_standard_wigner
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (∀ r, 0 ≤ truncRealMomentSeq μ r) ∧
      (∀ N, N₀ ≤ N →
        IsNormalizedTruncRealWigner (truncRealWignerMatrix (H N) (P N) τ) (P N) c₂ τ) ∧
      (∀ N, N₀ ≤ N → ∀ θ : ℝ,
        IsInterpolatedRealWigner ((P N).prod (gaussianMatrixMeasure N))
          (fun p ↦ truncRealWignerMatrix (H N) (P N) τ p.1)
          (fun p ↦ gaussianEnsemble 1 N p.2)
          θ c₂ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) (truncRealMomentSeq μ)) := by
  obtain ⟨N₀, hN₀1, hnorm, hcm⟩ := exists_isNormalizedTruncRealWigner hW hsym hmom hτ
  have hμ1 : 0 < μ 1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
  have hμ_nn : ∀ r, 0 ≤ truncRealMomentSeq μ r := fun r ↦ by
    cases r with
    | zero => simp
    | succ m =>
      have hm := ((hasUniformMoments_def H P μ).mp hmom (m + 1) (Nat.succ_pos m)).1
      rw [truncRealMomentSeq_succ]; positivity
  refine ⟨N₀, hN₀1, hμ_nn, hnorm, fun N hN θ ↦
    (hnorm N hN).isInterpolatedRealWigner (hN₀1.trans hN) hμ_nn (fun r i j ↦ ?_) θ⟩
  cases r with
  | zero => simp [probReal_univ]
  | succ m => rw [truncRealMomentSeq_succ]; exact hcm (m + 1) (Nat.succ_pos m) N hN i j

/-- Active witness: for all sufficiently large `N ≥ 2` and all `θ : ℝ`, the truncated GOE matrix
interpolated against an independent GOE satisfies `IsInterpolatedRealWigner`. -/
theorem exists_isInterpolatedRealWigner_gaussianEnsemble_one :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N, N₀ ≤ N → ∀ θ : ℝ,
      IsInterpolatedRealWigner ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N))
        (fun p ↦ truncRealWignerMatrix (gaussianEnsemble 1 N) (gaussianMatrixMeasure N)
          (1 / 200) p.1)
        (fun p ↦ gaussianEnsemble 1 N p.2) θ 2 (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200))
        (truncRealMomentSeq (fun q ↦ 2 * Real.exp 1 * Real.Gamma ((q : ℝ) + 1))) := by
  obtain ⟨N₀, _, _, _, hinterp⟩ := exists_interpolatedRealWigner_of_standard_wigner
    (fun N hN ↦ isStandardWignerMatrix_gaussianEnsemble_one N hN)
    (fun N _ ↦ isRealSymmetricEnsemble_gaussianEnsemble_one N)
    hasUniformMoments_gaussianEnsemble_one (by norm_num : (0 : ℝ) < 1 / 200)
  exact ⟨max 2 N₀, le_max_left _ _, fun N hN θ ↦ hinterp N ((le_max_right 2 N₀).trans hN) θ⟩

/-- Negative witness: for `2 ≤ N`, the identically zero ensemble fails `IsInterpolatedRealWigner`
for all `(θ, c₂, R, μ)` due to vanishing off-diagonal variance. -/
theorem not_isInterpolatedRealWigner_zero {N : ℕ} (hN : 2 ≤ N) (θ c₂ R : ℝ) (μ : ℕ → ℝ) :
    ¬ IsInterpolatedRealWigner ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N))
      (fun _ ↦ (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun p ↦ gaussianEnsemble 1 N p.2) θ c₂ R μ := by
  intro h
  have hoff := h.hA_re_var_off ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  simp only [Matrix.zero_apply, zero_re, zero_pow two_ne_zero, integral_zero] at hoff
  exact (inv_pos.mpr (Nat.cast_pos.mpr (by omega))).ne hoff

end InterpBridge

/-! ### Part 2: standard Lean axioms GOE Edge Resolvent and Sandwich Good-Event Bounds -/
section EdgeLocalLawGoe

private lemma exists_nat_rpow_ge_gib {C α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ α := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C)
  exact ⟨max 1 N₁, le_max_left _ _, fun N hN ↦ hN₁ N ((le_max_right _ _).trans hN)⟩

private lemma exists_nat_const_mul_rpow_le_gib {C c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ (-α) ≤ c := by
  obtain ⟨N₀, hN₀, hbd⟩ := exists_nat_rpow_ge_gib (C := max C 0 / c) hα
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀.trans hN)
  have hpow : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hdiv : max C 0 ≤ c * (N : ℝ) ^ α := by have := (div_le_iff₀ hc).mp (hbd N hN); linarith
  rw [Real.rpow_neg hNpos.le]
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hdiv) (by positivity)).trans_eq
    (by field_simp [hpow.ne'])

private lemma sqrt_rpow_nat_gib {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    Real.sqrt ((N : ℝ) ^ α) = (N : ℝ) ^ (α / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_pos.mpr hN).le]; congr 1; ring

private lemma edgeWindow_abs_sub_two_le_gib {k : ℕ} (t : Fin k → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
    (∀ r : Fin k,
      |(2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r) - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) ∧
    |edgeWindowCutoff N - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
  intro C_E
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCE1 : 1 ≤ C_E := by
    have : 0 ≤ ∑ r : Fin k, |t r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C_E]; linarith
  refine ⟨fun r ↦ ?_, ?_⟩
  · have htr : |t r| ≤ C_E := by
      have := Finset.single_le_sum (fun q _ ↦ abs_nonneg (t q)) (Finset.mem_univ r)
      dsimp only [C_E]; linarith
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _), mul_comm C_E]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) htr
      (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)
  · rw [edgeWindowCutoff_def, add_sub_cancel_left, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hCE1

private lemma edge_window_domain_and_semicircle (C_E : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ {E η : ℝ},
      0 < η → (N : ℝ) ^ (-1 + (1 / 8 : ℝ)) ≤ η → η ≤ edgeUpperEta N →
      |E - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
        let w : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
        w ∈ localLawDomain N (1 / 8) (1 / 8 : ℝ)⁻¹ (1 / 8 : ℝ)⁻¹ ∧
        (resolventTransform (semicircleReal 0 1) w).im ≤
          4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ∧
        ‖resolventTransform (semicircleReal 0 1) w + 1‖ ≤
          4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
  obtain ⟨N1, hN1_ge1, h1⟩ := exists_nat_rpow_ge_gib (C := C_E) (α := 1 / 300) (by norm_num)
  obtain ⟨N2, _, h2⟩ := exists_nat_const_mul_rpow_le_gib (C := 1) (c := 1 / 2)
    (α := 2 / 3 - 1 / 120) (by norm_num) (by norm_num)
  refine ⟨max N1 N2, hN1_ge1.trans (le_max_left _ _),
    fun N hN {E η} hη_pos hη_lb hη_le hE ↦ ?_⟩; intro w
  have hNge1 : 1 ≤ N := hN1_ge1.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN_one : (1 : ℝ) ≤ N := by exact_mod_cast hNge1
  have hηu_half : edgeUpperEta N ≤ 1 / 2 := by
    have := h2 N ((le_max_right _ _).trans hN)
    rw [one_mul] at this; rw [edgeUpperEta_def]; convert this using 2; ring
  have hE_ηu : |E - 2| ≤ edgeUpperEta N := by
    have hmul := mul_le_mul_of_nonneg_right (h1 N ((le_max_left _ _).trans hN))
      (Real.rpow_nonneg hNpos.le (-(2 : ℝ) / 3 + 1 / 200))
    rw [← Real.rpow_add hNpos] at hmul; rw [edgeUpperEta_def]
    exact hE.trans (hmul.trans (Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num)))
  have hE1 : |E - 2| ≤ 1 := hE_ηu.trans (by linarith)
  have hw_dom : w ∈ localLawDomain N (1 / 8) (1 / 8 : ℝ)⁻¹ (1 / 8 : ℝ)⁻¹ := by
    rw [mem_localLawDomain_iff, show w.re = E by simp [w], show w.im = η by simp [w]]
    refine ⟨?_, hη_lb, by norm_num; linarith⟩
    have := abs_le.mp hE1; rw [abs_le]; norm_num; constructor <;> linarith
  have hsq : Real.sqrt (|E - 2| + η) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
    (Real.sqrt_le_sqrt (by linarith : |E - 2| + η ≤ 2 * edgeUpperEta N)).trans <|
      (by rw [Real.sqrt_mul zero_le_two, edgeUpperEta_def, sqrt_rpow_nat_gib hNge1]; congr 2; ring :
        Real.sqrt (2 * edgeUpperEta N) = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)).trans_le
        (mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq
            (Real.sqrt_sq zero_le_two)) (by positivity))
  exact ⟨hw_dom, (im_semicircle_le_two_sqrt_edge hE1 hη_pos (by linarith)).trans (by linarith),
    (norm_semicircle_add_one_le_two_sqrt_edge hE1 hη_pos (by linarith)).trans (by linarith)⟩

private lemma localLawControl_le_three_rpow_gib {N : ℕ} (hN : 1 ≤ N) {w : ℂ} {a b : ℝ}
    (hNw : (N : ℝ) * w.im = (N : ℝ) ^ a) (hab : -a ≤ b) (hba : -(1 : ℝ) / 3 + 1 / 240 - a ≤ 2 * b)
    (him : (resolventTransform (semicircleReal 0 1) w).im ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)) :
    localLawControl N w ≤ 3 * (N : ℝ) ^ b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : ((N : ℝ) * w.im)⁻¹ ≤ (N : ℝ) ^ b := by
    rw [hNw, ← Real.rpow_neg hNpos.le]; exact Real.rpow_le_rpow_of_exponent_le hN_one hab
  have hdiv : (resolventTransform (semicircleReal 0 1) w).im / ((N : ℝ) * w.im) ≤
      4 * (N : ℝ) ^ (2 * b) := by
    rw [hNw]; refine (div_le_div_of_nonneg_right him (by positivity)).trans ?_
    rw [mul_div_assoc, ← Real.rpow_sub hNpos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_one hba) (by norm_num)
  have hsq : Real.sqrt ((resolventTransform (semicircleReal 0 1) w).im / ((N : ℝ) * w.im)) ≤
      2 * (N : ℝ) ^ b :=
    (Real.sqrt_le_sqrt hdiv).trans_eq <| by
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        sqrt_rpow_nat_gib hN]
      congr 2; ring
  rw [localLawControl_def]; linarith

private lemma edgeCmp_localLaw_scales (C_E : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ w : ℂ,
      w.im = edgeCmpEta N → |w.re - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
        w ∈ localLawDomain N (1 / 8) (1 / 8 : ℝ)⁻¹ (1 / 8 : ℝ)⁻¹ ∧
        (N : ℝ) ^ (1 / 200 : ℝ) * localLawControl N w +
          ‖resolventTransform (semicircleReal 0 1) w + 1‖ ≤ edgeDeltaG N := by
  obtain ⟨N₀, hN₀, hdom⟩ := edge_window_domain_and_semicircle C_E
  refine ⟨N₀, hN₀, fun N hN w hw_im hw_re ↦ ?_⟩
  have hNge1 : 1 ≤ N := hN₀.trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN_one : (1 : ℝ) ≤ N := by exact_mod_cast hNge1
  have hw_eq : w = (w.re : ℂ) + Complex.I * (edgeCmpEta N : ℂ) :=
    Complex.ext (by simp) (by simp [hw_im])
  obtain ⟨hw_dom', him_le', hm1_le'⟩ := hdom N hN (edgeCmpEta_pos hNge1)
    (by rw [edgeCmpEta_def]; exact Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num))
    (by rw [edgeCmpEta_def, edgeUpperEta_def]
        exact Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num)) hw_re
  have him_le : (resolventTransform (semicircleReal 0 1) w).im ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := hw_eq ▸ him_le'
  have hm1_init : ‖resolventTransform (semicircleReal 0 1) w + 1‖ ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := hw_eq ▸ hm1_le'
  have hm1_le : ‖resolventTransform (semicircleReal 0 1) w + 1‖ ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) :=
    hm1_init.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num)) (by norm_num))
  have hNηc : (N : ℝ) * w.im = (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 40) := by
    rw [hw_im, edgeCmpEta_def]
    simpa only [Real.rpow_one] using
      (Real.rpow_add hNpos 1 (-(2 : ℝ) / 3 - 1 / 40)).symm.trans (by congr 1; ring)
  have hctrl := localLawControl_le_three_rpow_gib hNge1 hNηc (b := -(1 : ℝ) / 3 + 1 / 40)
    (by norm_num) (by norm_num) him_le
  have ht1 : (N : ℝ) ^ (1 / 200 : ℝ) * localLawControl N w ≤
      3 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) :=
    (mul_le_mul_of_nonneg_left hctrl (by positivity)).trans <|
      (by rw [mul_left_comm, ← Real.rpow_add hNpos]; congr 2; ring :
        (N : ℝ) ^ (1 / 200 : ℝ) * (3 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 40)) =
          3 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 100)).trans_le <|
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num)) (by norm_num)
  rw [edgeDeltaG_def]
  exact ⟨hw_eq ▸ hw_dom', by linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + 3 / 80)]⟩

/-- **Eventual interpolated GOE edge resolvent good-event tail**: for all sufficiently large
`N = n + 1` and all `θ ∈ [0, π / 2]`, the interpolated truncated real Wigner--GOE matrix lies
outside `edgeResolventGood N pts (edgeDeltaG N)` with probability at most `(2 * k) * N^(-20)`. -/
theorem eventually_prob_not_mem_edgeResolventGood_interp_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (t : Fin k → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let N := n + 1
      let E₁ : Fin k → ℝ := fun r ↦ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r
      let E₂ : Fin k → ℝ := fun _ ↦ edgeWindowCutoff N
      let pts : Finset ℂ :=
        Finset.univ.image (fun r : Fin k ↦ (E₁ r : ℂ) + Complex.I * (edgeCmpEta N : ℂ)) ∪
        Finset.univ.image (fun r : Fin k ↦ (E₂ r : ℂ) + Complex.I * (edgeCmpEta N : ℂ))
      ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ((P N).prod (gaussianMatrixMeasure N)).real
          {p | interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) θ p ∉
            edgeResolventGood N pts (edgeDeltaG N)} ≤
          (2 * (k : ℝ)) * (N : ℝ) ^ (-(20 : ℝ)) := by
  by_contra hnot; rw [Filter.not_eventually] at hnot; classical
  let ptsOf (N : ℕ) : Finset ℂ :=
    Finset.univ.image (fun r : Fin k ↦
      ((2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r : ℝ) : ℂ) + Complex.I * (edgeCmpEta N : ℂ)) ∪
    Finset.univ.image (fun _ : Fin k ↦ (edgeWindowCutoff N : ℂ) + Complex.I * (edgeCmpEta N : ℂ))
  let badPred (N : ℕ) (θ : ℝ) : Prop :=
    θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∧ (2 * (k : ℝ)) * (N : ℝ) ^ (-(20 : ℝ)) <
      ((P N).prod (gaussianMatrixMeasure N)).real
        {p | interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) θ p ∉
          edgeResolventGood N (ptsOf N) (edgeDeltaG N)}
  let θ_seq : ℕ → ℝ := fun N ↦ if h : ∃ θ, badPred N θ then Classical.choose h else 0
  obtain ⟨N_tr, _, hnorm, hcm⟩ :=
    exists_isNormalizedTruncRealWigner hW hsym hmom (by norm_num : (0 : ℝ) < 1 / 200)
  obtain ⟨hM_asymp, hM_mom⟩ := hasUniformMoments_interpRealWignerGoe_seq hmom hnorm hcm θ_seq
  obtain ⟨N_ll, hll⟩ := exists_N0_strong_local_law_event hM_asymp hM_mom
    (τ := 1 / 8) ⟨by norm_num, by norm_num⟩ (ε := 1 / 200) (D := 20) (by norm_num) (by norm_num)
  let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
  obtain ⟨N_sc, _, hsc⟩ := edgeCmp_localLaw_scales C_E
  obtain ⟨n, hn_bad, hn_ge⟩ :=
    (hnot.and_eventually (Filter.eventually_ge_atTop (max N_tr (max N_ll N_sc)))).exists
  set N := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_tr : N_tr ≤ N := ((le_max_left _ _).trans hn_ge).trans (Nat.le_succ n)
  have hN_ll : N_ll ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge).trans (Nat.le_succ n)
  have hN_sc : N_sc ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge).trans (Nat.le_succ n)
  have hn_bad' : ¬ ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ((P N).prod (gaussianMatrixMeasure N)).real
        {p | interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) θ p ∉
          edgeResolventGood N (ptsOf N) (edgeDeltaG N)} ≤
        (2 * (k : ℝ)) * (N : ℝ) ^ (-(20 : ℝ)) := hn_bad
  push Not at hn_bad'
  obtain ⟨θ₀, hθ₀_mem, hθ₀_gt⟩ := hn_bad'
  have hex : ∃ θ, badPred N θ := ⟨θ₀, hθ₀_mem, hθ₀_gt⟩
  have hθ_spec : badPred N (θ_seq N) := by
    dsimp only [θ_seq]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  let M_seq_N : Ω N × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    if N_tr ≤ N then interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) (θ_seq N)
    else fun p ↦ gaussianEnsemble 1 N p.2
  obtain ⟨hE1_win, hE2_win⟩ := edgeWindow_abs_sub_two_le_gib t hN1
  have hpts_info : ∀ w ∈ ptsOf N, w.im = edgeCmpEta N ∧
      |w.re - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := fun w hw ↦ by
    simp only [ptsOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨r, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨by simp, by simpa [C_E] using hE1_win r⟩
    · exact ⟨by simp, by simpa [C_E] using hE2_win⟩
  let badW (w : ℂ) : Set (Ω N × (Fin N × Fin N → ℝ)) :=
    {p | (∃ i : Fin N, (N : ℝ) ^ (1 / 200 : ℝ) * localLawControl N w <
        ‖minorResolvent (M_seq_N p) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ (1 / 200 : ℝ) * localLawControl N w <
        ‖minorResolvent (M_seq_N p) ∅ w i j‖)}
  have hbadW_prob : ∀ w ∈ ptsOf N,
      ((P N).prod (gaussianMatrixMeasure N)).real (badW w) ≤ (N : ℝ) ^ (-(20 : ℝ)) := fun w hw ↦ by
    obtain ⟨hw_im, hw_re⟩ := hpts_info w hw
    refine (measureReal_mono (fun _ hp ↦ ?_) (measure_ne_top _ _)).trans
      (hll N hN_ll w (hsc N hN_sc w hw_im hw_re).1)
    rcases hp with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2)]
  have hsub : {p | interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) (θ_seq N) p ∉
        edgeResolventGood N (ptsOf N) (edgeDeltaG N)} ⊆ ⋃ w ∈ ptsOf N, badW w := by
    intro p hp; by_contra hgood_all; simp only [Set.mem_iUnion, not_exists] at hgood_all
    have hM_herm : (M_seq_N p).IsHermitian := (hM_asymp N hN1).isHermitian p
    have hmem : M_seq_N p ∈ edgeResolventGood N (ptsOf N) (edgeDeltaG N) := by
      rw [mem_edgeResolventGood_of_isHermitian hM_herm]; intro w hw
      obtain ⟨hw_im, hw_re⟩ := hpts_info w hw
      have hw_bd := (hsc N hN_sc w hw_im hw_re).2
      have hmin_eq := minorResolvent_empty hM_herm (by rw [hw_im]; exact (edgeCmpEta_pos hN1).ne')
      have hnw : p ∉ badW w := hgood_all w hw
      simp only [badW, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnw
      refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
      · have h1 := hnw.1 u; rw [hmin_eq] at h1
        have htri : ‖(M_seq_N p - w • 1)⁻¹ u u + 1‖ ≤
            ‖(M_seq_N p - w • 1)⁻¹ u u - resolventTransform (semicircleReal 0 1) w‖ +
              ‖resolventTransform (semicircleReal 0 1) w + 1‖ := by
          rw [show (M_seq_N p - w • 1)⁻¹ u u + 1 =
            ((M_seq_N p - w • 1)⁻¹ u u - resolventTransform (semicircleReal 0 1) w) +
              (resolventTransform (semicircleReal 0 1) w + 1) by ring]
          exact norm_add_le _ _
        linarith
      · have h2 := hnw.2 u v huv; rw [hmin_eq] at h2
        linarith [norm_nonneg (resolventTransform (semicircleReal 0 1) w + 1)]
    rw [show M_seq_N = _ from ite_eq_left hN_tr] at hmem; exact hp hmem
  have hcard : ((ptsOf N).card : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul]))
  refine not_lt.mpr ?_ hθ_spec.2
  calc ((P N).prod (gaussianMatrixMeasure N)).real
        {p | interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) (θ_seq N) p ∉
          edgeResolventGood N (ptsOf N) (edgeDeltaG N)}
      ≤ ∑ w ∈ ptsOf N, ((P N).prod (gaussianMatrixMeasure N)).real (badW w) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans
          (ProbabilityTheory.measureReal_biUnion_finset_le (ptsOf N) badW)
    _ ≤ ∑ _w ∈ ptsOf N, (N : ℝ) ^ (-(20 : ℝ)) := Finset.sum_le_sum hbadW_prob
    _ = ((ptsOf N).card : ℝ) * (N : ℝ) ^ (-(20 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (k : ℝ)) * (N : ℝ) ^ (-(20 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hNpos.le _)

private lemma tendsto_edgeSandwichGoodEvent_compl_of_asymptoticWigner
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (Q : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (Q N)] (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hM_herm : ∀ N, 1 ≤ N → ∀ ω, (M N ω).IsHermitian) {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (M N) (Q N) c₁ c₂ c₃)
    (hmom : HasUniformMoments M Q μ) {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (Q (n + 1)).real
      {ω | EdgeSandwichGoodEvent
        (M (n + 1) ω) (hM_herm (n + 1) (Nat.succ_pos n) ω) (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) := by
  let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
  obtain ⟨N_sp, hsp⟩ := exists_N0_spectral_edge_bound hW hmom
    (ε := 1 / 400) (D := 1) (by norm_num) zero_lt_one
  obtain ⟨N_ll, hll⟩ := exists_N0_strong_local_law_event hW hmom
    (τ := 1 / 8) ⟨by norm_num, by norm_num⟩ (ε := 1 / 400) (D := 1) (by norm_num) zero_lt_one
  obtain ⟨N_dom, _, hdom⟩ := edge_window_domain_and_semicircle C_E
  obtain ⟨N_c1, _, hc1⟩ := exists_nat_rpow_ge_gib (C := 2) (α := 1 / 400) (by norm_num)
  obtain ⟨N_c4, _, hc4⟩ := exists_nat_const_mul_rpow_le_gib (C := 15) (c := 6)
    (α := 1 / 240 - 1 / 800) (by norm_num) (by norm_num)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Q (n + 1)).real {ω | EdgeSandwichGoodEvent
        (M (n + 1) ω) (hM_herm (n + 1) (Nat.succ_pos n) ω) (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ ≤
        ((k + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max (max N_sp N_c1) (max N_ll (max N_dom N_c4))),
      eventually_edgeSandwichParams t hδ, eventually_edgeSandwich_htail t hδ] with n hn hpar htail
    set N := n + 1
    have hN1 : 1 ≤ N := Nat.succ_pos n
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN_one : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hcast : (n + 1 : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; ring
    have hrig_n : (Q N).real {ω | rigidityCutoff N <
        (hM_herm N hN1 ω).eigenvalues₀ ⟨0, by simp; omega⟩} ≤ (N : ℝ) ^ (-1 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right
        (hc1 N ((((le_max_right _ _).trans (le_max_left _ _)).trans hn).trans (Nat.le_succ n)))
        (Real.rpow_nonneg hNpos.le (-(2 : ℝ) / 3 + 1 / 400))
      rw [← Real.rpow_add hNpos, show (1 / 400 : ℝ) + (-(2 : ℝ) / 3 + 1 / 400) =
        -(2 : ℝ) / 3 + 1 / 200 by ring] at hmul
      have hcut : 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 400) ≤ rigidityCutoff N := by
        rw [rigidityCutoff_def]; linarith
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
        (hsp N ((((le_max_left _ _).trans (le_max_left _ _)).trans hn).trans (Nat.le_succ n)) hN1)
      exact ⟨⟨0, by simp; omega⟩, (hcut.trans_lt hω).trans_le (le_abs_self _)⟩
    have hIm_n (E : ℝ) (hE : |E - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) :
        (Q N).real {ω | 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
          (normTrace (M N ω) ((E : ℂ) + Complex.I * (edgeUpperEta N : ℂ))).im} ≤
          (N : ℝ) ^ (-1 : ℝ) := by
      have hN_dom : N_dom ≤ N := ((((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
      have hN_c4 : N_c4 ≤ N := ((((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
      obtain ⟨hz_dom, him_msc, _⟩ := hdom N hN_dom (edgeUpperEta_pos hN1)
        (by rw [edgeUpperEta_def]; exact Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num))
        le_rfl hE
      set z : ℂ := (E : ℂ) + Complex.I * (edgeUpperEta N : ℂ)
      have hNz : (N : ℝ) * z.im = (N : ℝ) ^ ((1 : ℝ) / 3 + 1 / 120) := by
        rw [show z.im = edgeUpperEta N by simp [z], edgeUpperEta_def]
        simpa only [Real.rpow_one] using
          (Real.rpow_add hNpos 1 (-(2 : ℝ) / 3 + 1 / 120)).symm.trans (by congr 1; ring)
      have hllc := localLawControl_le_three_rpow_gib hN1 hNz (b := -(1 : ℝ) / 3)
        (by norm_num) (by norm_num) him_msc
      have hc4' := mul_le_mul_of_nonneg_right (hc4 N hN_c4)
        (Real.rpow_nonneg hNpos.le (-(1 : ℝ) / 3 + 1 / 240))
      rw [mul_assoc, ← Real.rpow_add hNpos, show -(1 / 240 - 1 / 800 : ℝ) +
        (-(1 : ℝ) / 3 + 1 / 240) = -(1 : ℝ) / 3 + 1 / 800 by ring] at hc4'
      have hctrl_z : 5 * (N : ℝ) ^ ((1 / 400 : ℝ) / 2) * localLawControl N z ≤
          6 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
        refine (mul_le_mul_of_nonneg_left hllc (by positivity)).trans (le_trans ?_ hc4')
        rw [show 5 * (N : ℝ) ^ ((1 / 400 : ℝ) / 2) * (3 * (N : ℝ) ^ (-(1 : ℝ) / 3)) =
          15 * ((N : ℝ) ^ ((1 / 400 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3)) by ring,
          ← Real.rpow_add hNpos]
        exact le_of_eq (by congr 2; ring)
      refine (measureReal_mono (fun ω hω ↦ Or.inr (Or.inr (Or.inl ?_))) (measure_ne_top _ _)).trans
        (hll N ((((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n))
          z hz_dom)
      rw [← normTrace_def]
      have him_sub : (normTrace (M N ω) z).im - (resolventTransform (semicircleReal 0 1) z).im ≤
          ‖normTrace (M N ω) z - resolventTransform (semicircleReal 0 1) z‖ := by
        simpa using (le_abs_self _).trans
          (Complex.abs_im_le_norm (normTrace (M N ω) z - resolventTransform (semicircleReal 0 1) z))
      have hω' : 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) < (normTrace (M N ω) z).im := hω
      linarith
    obtain ⟨⟨hηc_pos, _⟩, hl_le, _, hrig_le, _, _, _⟩ := hpar
    obtain ⟨hE1_win, hE2_win⟩ := edgeWindow_abs_sub_two_le_gib t hN1
    let E₁ : Fin k → ℝ := fun r ↦ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r
    let I₀ : ℝ := 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)
    let S_rig : Set (Ω N) :=
      {ω | rigidityCutoff N < (hM_herm N hN1 ω).eigenvalues₀ ⟨0, by simp; omega⟩}
    let S_E2 : Set (Ω N) :=
      {ω | I₀ < (normTrace (M N ω) ((edgeWindowCutoff N : ℂ) +
        Complex.I * (edgeUpperEta N : ℂ))).im}
    let S_E1 : Fin k → Set (Ω N) := fun r ↦
      {ω | I₀ < (normTrace (M N ω) ((E₁ r : ℂ) + Complex.I * (edgeUpperEta N : ℂ))).im}
    have hsub : {ω | EdgeSandwichGoodEvent (M N ω) (hM_herm N hN1 ω) hN1
          (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
          (edgeWindowCutoff N) (edgeCmpEta N) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ ⊆
        S_rig ∪ (S_E2 ∪ ⋃ r ∈ (Finset.univ : Finset (Fin k)), S_E1 r) := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists, S_rig, S_E2,
        S_E1, Set.mem_ofPred_eq, not_lt, forall_const] at hnot
      obtain ⟨hlam, hIm2, hIm1⟩ := hnot
      have hgood := edgeSandwichGoodEvent_of_upper_eta hN1 (hM_herm N hN1 ω) hηc_pos
        (mul_pos (Real.rpow_pos_of_pos hNpos _) hδ) hl_le (by positivity)
        (hlam.trans hrig_le) hIm1 hIm2 htail
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hcast] at hω; exact hω hgood
    have h1u := (measureReal_mono (μ := Q N) hsub (measure_ne_top _ _)).trans <|
      (measureReal_union_le S_rig _).trans <| add_le_add le_rfl <|
        (measureReal_union_le S_E2 _).trans <| add_le_add le_rfl <|
          ProbabilityTheory.measureReal_biUnion_finset_le (Finset.univ : Finset (Fin k)) S_E1
    have hE2_bd := hIm_n (edgeWindowCutoff N) hE2_win
    have hE1_sum : ∑ r ∈ (Finset.univ : Finset (Fin k)), (Q N).real (S_E1 r) ≤
        (k : ℝ) * (N : ℝ) ^ (-1 : ℝ) :=
      (Finset.sum_le_sum fun r _ ↦ hIm_n (E₁ r) (hE1_win r)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact h1u.trans <|
      (add_le_add hrig_n (add_le_add hE2_bd hE1_sum)).trans_eq (by
        rw [← hcast]; push_cast; ring)
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (by simpa only [mul_zero] using h1.const_mul ((k + 2 : ℕ) : ℝ))

/-- **Vanishing edge sandwich bad-event probability for truncated real Wigner matrices**:
for every real symmetric standard Wigner ensemble with uniform moments, threshold vector `t`,
and `δ > 0`, the complement of `EdgeSandwichGoodEvent` for `truncRealWignerMatrix` at scales
`(edgeWindowCutoff, edgeCmpEta, (n + 1)^(-2/3) * δ)` has probability tending to `0`. -/
theorem tendsto_edgeSandwichGoodEvent_compl_trunc_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (P (n + 1)).real
      {ω | EdgeSandwichGoodEvent
        (truncRealWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) ω)
        (isHermitian_truncRealWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) ω)
        (Nat.succ_pos n) (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) := by
  obtain ⟨N₀, _, hnorm, hcm⟩ :=
    exists_isNormalizedTruncRealWigner hW hsym hmom (by norm_num : (0 : ℝ) < 1 / 200)
  obtain ⟨hM_asymp, hM_mom⟩ :=
    hasUniformMoments_interpRealWignerGoe_seq hmom hnorm hcm (fun _ ↦ 0)
  let Q : ∀ N, Measure (Ω N × (Fin N × Fin N → ℝ)) :=
    fun N ↦ (P N).prod (gaussianMatrixMeasure N)
  let M_seq : ∀ N, Ω N × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun N ↦
    if N₀ ≤ N then interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) (1 / 200)) 0
    else fun p ↦ gaussianEnsemble 1 N p.2
  refine (tendsto_edgeSandwichGoodEvent_compl_of_asymptoticWigner Q M_seq
    (fun N hN ↦ (hM_asymp N hN).isHermitian) hM_asymp hM_mom t hδ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  set N := n + 1
  have hN₀ : N₀ ≤ N := hn.trans (Nat.le_succ n)
  let S : Set (Ω N) :=
    {ω | EdgeSandwichGoodEvent (truncRealWignerMatrix (H N) (P N) (1 / 200) ω)
      (isHermitian_truncRealWignerMatrix (H N) (P N) (1 / 200) ω) (Nat.succ_pos n)
      (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
      (edgeWindowCutoff N) (edgeCmpEta N) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ
  have hcong : ∀ (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → (EdgeSandwichGoodEvent A hA (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff N) (edgeCmpEta N) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ) ↔
      EdgeSandwichGoodEvent B hB (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff N) (edgeCmpEta N) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)) := by
    rintro A _ hA hB rfl; rfl
  have hset : {p : Ω N × (Fin N × Fin N → ℝ) | EdgeSandwichGoodEvent
        (M_seq N p) ((hM_asymp N (Nat.succ_pos n)).isHermitian p) (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff N) (edgeCmpEta N) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ =
      S ×ˢ (Set.univ : Set (Fin N × Fin N → ℝ)) := by
    ext p
    have hMeq : M_seq N p = truncRealWignerMatrix (H N) (P N) (1 / 200) p.1 := by
      dsimp only [M_seq]; rw [ite_eq_left hN₀, interpRealWignerGoe_zero]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, S]
    exact not_congr (hcong _ _ _ _ hMeq)
  rw [hset]; dsimp only [Q]
  rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    measure_univ, ENNReal.toReal_one, mul_one]

/-- **Vanishing edge sandwich bad-event probability for GOE (`β = 1`)**:
at scales `(edgeWindowCutoff, edgeCmpEta, (n + 1)^(-2/3) * δ)`, the complement of
`EdgeSandwichGoodEvent` for `gaussianEnsemble 1` has probability tending to `0`. -/
theorem tendsto_edgeSandwichGoodEvent_compl_goe
    {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (gaussianMatrixMeasure (n + 1)).real
      {g | EdgeSandwichGoodEvent
        (gaussianEnsemble 1 (n + 1) g) (isHermitian_gaussianEnsemble 1 (n + 1) g) (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) :=
  tendsto_edgeSandwichGoodEvent_compl_of_asymptoticWigner gaussianMatrixMeasure
    (gaussianEnsemble 1) (fun N _ ↦ isHermitian_gaussianEnsemble 1 N)
    (fun N hN ↦ isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)
    hasUniformMoments_gaussianEnsemble_one t hδ

end EdgeLocalLawGoe

/-! ### Part 3: Truncation-to-Original Soft-Edge Transfer (`β = 1`) -/
section TruncationTransferGoe

private lemma edgeEigGapProb_eq_eigenvalues₀_gib {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian) {k : ℕ} (s : Fin k → ℝ) {n : ℕ}
    (hn : k ≤ n + 1) :
    edgeEigGapProb P H hH s n = (P (n + 1)).real {ω | ∀ r : Fin k,
      (hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤
        2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * s r} := by
  rw [edgeEigGapProb_def]
  refine congrArg (P (n + 1)).real (Set.ext fun ω ↦ forall_congr' fun r ↦ ?_)
  have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hinv : ((n + 1 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  have hr : r.val < Fintype.card (Fin (n + 1)) := by simp; omega
  refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (h hr) (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hinv] at h1; linarith
  · have h2 := mul_le_mul_of_nonneg_left (by linarith :
      (hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, hr⟩ - 2 ≤
        (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * s r) hpos.le
    rwa [← mul_assoc, ← hinv, mul_inv_cancel₀ hpos.ne', one_mul] at h2

/-- **Real-symmetric truncation-to-original soft-edge transfer (difference form)**: if the
`edgeEigGapProb` differences between `truncRealWignerMatrix (H N) (P N) τ` and `gaussianEnsemble 1`
converge to `0` at all threshold vectors `t : Fin k → ℝ`, and `gaussianEnsemble 1` satisfies
soft-edge anti-concentration at `s`, then the `edgeEigGapProb` difference between `H` and
`gaussianEnsemble 1` at `s` converges to `0`. -/
theorem tendsto_edgeEigGapProb_sub_of_trunc_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ τ : ℝ} {μ : ℕ → ℝ} (hτ : 0 < τ)
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ}
    (htrunc_sub : ∀ t : Fin k → ℝ,
      Tendsto (fun n ↦
        edgeEigGapProb P (fun N ↦ truncRealWignerMatrix (H N) (P N) τ)
          (fun N _ ↦ isHermitian_truncRealWignerMatrix (H N) (P N) τ) t n -
        edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
          (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) t n) atTop (𝓝 0))
    (s : Fin k → ℝ)
    (hgoe_anti : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ s r + 2 * δ) n -
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ s r - 2 * δ) n ≤ ε) :
    Tendsto (fun n ↦
      edgeEigGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s n -
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s n) atTop (𝓝 0) := by
  let H_tr : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ := fun N ↦ truncRealWignerMatrix (H N) (P N) τ
  let hH_tr : ∀ N, 1 ≤ N → ∀ ω, (H_tr N ω).IsHermitian :=
    fun N _ ↦ isHermitian_truncRealWignerMatrix (H N) (P N) τ
  let hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian := fun N hN ↦ (hW N hN).isHermitian
  let hG : ∀ N, 1 ≤ N → ∀ g, (gaussianEnsemble 1 N g).IsHermitian :=
    fun N _ ↦ isHermitian_gaussianEnsemble 1 N
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hanti⟩ := hgoe_anti (ε / 3) (by linarith)
  let t_p : Fin k → ℝ := fun r ↦ s r + 2 * δ
  let t_m : Fin k → ℝ := fun r ↦ s r - 2 * δ
  obtain ⟨N₁, hN₁⟩ :=
    truncRealWignerMatrix_l2_opNorm_sub_tail hW hsym hmom hτ (D := 1) zero_lt_one
  obtain ⟨N_δ, _, hNδ⟩ := exists_nat_rpow_ge_gib (C := (2 * δ)⁻¹) (α := 1 / 3) (by norm_num)
  obtain ⟨N_ε, _, hNε⟩ :=
    exists_nat_const_mul_rpow_le_gib (C := 1) (c := ε / 4) (α := 1) (by linarith) zero_lt_one
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    hanti.and <| (Metric.tendsto_nhds.mp (htrunc_sub t_p) (ε / 3) (by linarith)).and <|
      (Metric.tendsto_nhds.mp (htrunc_sub t_m) (ε / 3) (by linarith)).and <|
        Filter.eventually_ge_atTop (max (max k N₁) (max N_δ N_ε))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hgap_n, hdp, hdm, hn_ge⟩ := hN₀ n hn
  set N : ℕ := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hkn : k ≤ N := ((le_max_left k N₁).trans ((le_max_left _ _).trans hn_ge)).trans
    (Nat.le_succ n)
  have hN1_le : N₁ ≤ N := ((le_max_right k N₁).trans ((le_max_left _ _).trans hn_ge)).trans
    (Nat.le_succ n)
  have hNδ_le : N_δ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)).trans
    (Nat.le_succ n)
  have hNε_le : N_ε ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)).trans
    (Nat.le_succ n)
  set cN : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  let idx : Fin k → Fin (Fintype.card (Fin N)) := fun r ↦ ⟨r.val, by simp [N]; omega⟩
  have hsand := weyl_eigenvalues₀_prob_sandwich (P := P N)
    (hH N hN1) (hH_tr N hN1) idx (fun r ↦ 2 + cN * s r) (cN * (2 * δ))
  have hcN : (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) = cN := by simp only [cN, N, Nat.cast_succ]
  have heq_H : edgeEigGapProb P H hH s n =
      (P N).real {ω | ∀ r : Fin k, (hH N hN1 ω).eigenvalues₀ (idx r) ≤ 2 + cN * s r} := by
    rw [edgeEigGapProb_eq_eigenvalues₀_gib P H hH s hkn]; simp only [hcN]; rfl
  have heq_shift (sgn : ℝ) : edgeEigGapProb P H_tr hH_tr (fun r ↦ s r + sgn * (2 * δ)) n =
      (P N).real {ω | ∀ r : Fin k,
        (hH_tr N hN1 ω).eigenvalues₀ (idx r) ≤ (2 + cN * s r) + sgn * (cN * (2 * δ))} := by
    rw [edgeEigGapProb_eq_eigenvalues₀_gib P H_tr hH_tr _ hkn]
    refine congrArg (P N).real (Set.ext fun ω ↦ forall_congr' fun r ↦ ?_)
    simp only [hcN]; rw [show 2 + cN * (s r + sgn * (2 * δ)) =
      (2 + cN * s r) + sgn * (cN * (2 * δ)) by ring]
  have hδ_cmp : (N : ℝ) ^ (-1 : ℝ) ≤ cN * (2 * δ) := by
    have h1 := mul_le_mul_of_nonneg_right (hNδ N hNδ_le) (by linarith : 0 ≤ 2 * δ)
    rw [inv_mul_cancel₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hNpos (-1 : ℝ)).le
    rw [mul_one, ← mul_assoc, ← Real.rpow_add hNpos] at h2
    exact h2.trans_eq (by dsimp only [cN]; congr 2; norm_num)
  have htail : (P N).real {ω | cN * (2 * δ) < ‖H N ω - H_tr N ω‖} ≤ (N : ℝ)⁻¹ :=
    ((measureReal_mono (fun _ hω ↦ lt_of_le_of_lt hδ_cmp hω)
      (measure_ne_top _ _)).trans (hN₁ N hN1_le)).trans_eq (Real.rpow_neg_one _)
  have hinv_lt : (N : ℝ)⁻¹ < ε / 3 := by
    have := hNε N hNε_le; rw [one_mul, Real.rpow_neg_one] at this; linarith
  have hG_mono {u v : Fin k → ℝ} (huv : ∀ r, u r ≤ v r) :
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1) hG u n ≤
        edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1) hG v n := by
    rw [edgeEigGapProb_def, edgeEigGapProb_def]
    exact measureReal_mono (fun _ hω r hr ↦ (hω r hr).trans (huv r)) (measure_ne_top _ _)
  have hG_mono_m := hG_mono (u := t_m) (v := s) fun r ↦ by dsimp [t_m]; linarith
  have hG_mono_p := hG_mono (u := s) (v := t_p) fun r ↦ by dsimp [t_p]; linarith
  simp only [Real.dist_eq, sub_zero, abs_lt] at hdp hdm ⊢
  have heq_m : edgeEigGapProb P H_tr hH_tr t_m n =
      (P N).real {ω | ∀ r : Fin k,
        (hH_tr N hN1 ω).eigenvalues₀ (idx r) ≤ (2 + cN * s r) - cN * (2 * δ)} := by
    simpa [t_m, sub_eq_add_neg, neg_one_mul] using heq_shift (-1)
  have heq_p : edgeEigGapProb P H_tr hH_tr t_p n =
      (P N).real {ω | ∀ r : Fin k,
        (hH_tr N hN1 ω).eigenvalues₀ (idx r) ≤ (2 + cN * s r) + cN * (2 * δ)} := by
    simpa [t_p, one_mul] using heq_shift 1
  rw [← heq_H, ← heq_m, ← heq_p] at hsand
  exact ⟨by linarith [hsand.1, htail, hinv_lt, hdm.1, hG_mono_p, hgap_n],
    by linarith [hsand.2, htail, hinv_lt, hdp.2, hG_mono_m, hgap_n]⟩

/-- **Real-symmetric truncation-to-original soft-edge transfer (common-limit form)**: if for every
`t : Fin k → ℝ`, `truncRealWignerMatrix (H N) (P N) τ` and `gaussianEnsemble 1` converge to a
common `k`-point soft-edge limit, and `gaussianEnsemble 1` satisfies soft-edge anti-concentration
at `s`, then `H` and `gaussianEnsemble 1` converge to a common `k`-point soft-edge limit at `s`. -/
theorem tendsto_edgeEigGapProb_of_trunc_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ τ : ℝ} {μ : ℕ → ℝ} (hτ : 0 < τ)
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ}
    (htrunc : ∀ t : Fin k → ℝ, ∃ L : ℝ,
      Tendsto (edgeEigGapProb P (fun N ↦ truncRealWignerMatrix (H N) (P N) τ)
        (fun N _ ↦ isHermitian_truncRealWignerMatrix (H N) (P N) τ) t) atTop (𝓝 L) ∧
      Tendsto (edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) t) atTop (𝓝 L))
    (s : Fin k → ℝ)
    (hgoe_anti : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ s r + 2 * δ) n -
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ s r - 2 * δ) n ≤ ε) :
    ∃ L : ℝ,
      Tendsto (edgeEigGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s) atTop (𝓝 L) ∧
      Tendsto (edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s) atTop (𝓝 L) := by
  obtain ⟨L, _, hG_lim⟩ := htrunc s
  have hsub := tendsto_edgeEigGapProb_sub_of_trunc_goe P H hτ hW hsym hmom
    (fun t ↦ by
      obtain ⟨Lt, h1, h2⟩ := htrunc t
      simpa only [sub_self] using h1.sub h2) s hgoe_anti
  exact ⟨L, by simpa using hsub.add hG_lim, hG_lim⟩

end TruncationTransferGoe

end ProbabilityTheory

end
