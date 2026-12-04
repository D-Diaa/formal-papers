module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceReflection
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceSymbols

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Boundary-Layer Operator API and Master Lemmas on `halfSpace3`

Provides the transported boundary-layer Hardy--Mihlin operator `blOp3` on `halfSpace3` with full
linearity, $L^q$ bounds, $L^q$--$L^r$ compatibility, duality, weak derivatives, and the four
master lemmas used by `HalfSpaceBoundary`:
1. `blOp3_hasWeakDeriv_tang_of_mem_w1q` & `blOp3_tang_ibp`: tangential weak derivatives and
   tangential symbol-derivative exchange for $W^{1,q}(\mathbb{R}^3_+)$ inputs.
2. `blOp3_hasWeakDeriv_norm_split`: normal weak derivatives when $\partial_x m$ splits into
   $m_0 + \tau_0 m_1 + \tau_1 m_2$.
3. `blOp3_div_elim_weakDeriv`: elimination of the divergence potential $G$ in
   $\partial_k \sum_m \mathrm{blOp3}(d_m M)(U_m - G_m)$.
4. `blOp3_curlFree_of_symbols`: curl-free criterion for boundary-layer pressure gradients.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap
open scoped FourierTransform

/-- Lebesgue measure restricted to the upper half-space `halfSpace3`. -/
abbrev μHs3 : Measure Euclid3 := volume.restrict halfSpace3
/-- Extended-nonnegative $L^q$ exponent `ENNReal.ofReal q`. -/
abbrev pQ3 (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private lemma lpNorm_nonneg_bt {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (f : α → E) (p : ℝ≥0∞) (μ : Measure α) : 0 ≤ lpNorm f p μ := ENNReal.toReal_nonneg

lemma pQ3_two : pQ3 2 = 2 := by simp [pQ3]

lemma halfSpace3_eq_set : halfSpace3 = {x : Euclid3 | 0 < x 2} :=
  Set.ext fun x ↦ mem_halfSpace3_iff x

lemma measurePreserving_prodToHalf3_hs :
    MeasurePreserving prodToHalf3 (μHalf Euc2) μHs3 := by
  change MeasurePreserving prodToHalf3 (μHalf Euc2) (volume.restrict halfSpace3)
  rw [halfSpace3_eq_set]; exact measurePreserving_prodToHalf3

lemma measurePreserving_half3ToProd_hs :
    MeasurePreserving half3ToProd μHs3 (μHalf Euc2) := by
  change MeasurePreserving half3ToProd (volume.restrict halfSpace3) (μHalf Euc2)
  rw [halfSpace3_eq_set]; exact measurePreserving_half3ToProd

private lemma ofReal_q_gt_one_bt {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ3 q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma fact_one_le_ofReal_bt {q : ℝ} (hq : 1 < q) : Fact (1 ≤ pQ3 q) :=
  ⟨(ofReal_q_gt_one_bt hq).le⟩

private lemma lpNorm_congr_ae_bt {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae h]

private lemma norm_integral_mul_hs_le_bt {q : ℝ} (hq : 1 < q) {u g : Euclid3 → ℂ}
    (hu : MemLp u (pQ3 q) μHs3) (hg : MemLp g (pQ3 (q / (q - 1))) μHs3) :
    ‖∫ x in halfSpace3, u x * g x‖ ≤
      lpNorm u (pQ3 q) μHs3 * lpNorm g (pQ3 (q / (q - 1))) μHs3 := by
  have hi := (norm_integral_mul_le_lpNorm_mul hq
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hu)
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hg)).2
  have heq : (∫ x : Euclid3, halfSpace3.indicator u x * halfSpace3.indicator g x) =
      ∫ x in halfSpace3, u x * g x := by
    rw [show (fun x ↦ halfSpace3.indicator u x * halfSpace3.indicator g x) =
        halfSpace3.indicator (fun x ↦ u x * g x) by
          ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx],
      integral_indicator measurableSet_halfSpace3]
  have hlu : lpNorm (halfSpace3.indicator u) (pQ3 q) volume = lpNorm u (pQ3 q) μHs3 := by
    rw [lpNorm, lpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet]
  have hlg : lpNorm (halfSpace3.indicator g) (pQ3 (q / (q - 1))) volume =
      lpNorm g (pQ3 (q / (q - 1))) μHs3 := by
    rw [lpNorm, lpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet]
  rwa [heq, hlu, hlg] at hi

/-- Continuous linear equivalence identifying `Euclid3` with `ℝ × Euc2` via `half3ToProd`. -/
def half3ToProdEquiv : Euclid3 ≃L[ℝ] (ℝ × Euc2) :=
  tsEuc3ToProd.toContinuousLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (ℝ × Euc2)).toContinuousLinearEquiv

lemma half3ToProdEquiv_apply (x : Euclid3) :
    half3ToProdEquiv x = half3ToProd x := by
  refine Prod.ext ?_ ?_
  · rw [half3ToProd_fst]
    exact (euclid3ToProd_fst x).trans (verticalCoord_apply_of_pos (by omega : 0 < 3) x)
  · ext k
    rw [half3ToProd_snd_apply]
    change (tsEuc3ToProd x).snd k = x k.castSucc
    rw [euclid3ToProd_snd, tangentialCoord_apply]; rfl

lemma half3ToProdEquiv_symm_apply (z : ℝ × Euc2) :
    half3ToProdEquiv.symm z = prodToHalf3 z := by
  apply half3ToProdEquiv.injective
  rw [half3ToProdEquiv.apply_symm_apply, half3ToProdEquiv_apply, half3ToProd_prodToHalf3]

lemma prodToHalf3_eq_symm_bt : prodToHalf3 = ⇑half3ToProdEquiv.symm :=
  funext fun z ↦ (half3ToProdEquiv_symm_apply z).symm

lemma prodToHalf3_tang_single_bt (k : Fin 2) :
    prodToHalf3 (0, EuclideanSpace.single k (1 : ℝ)) = EuclideanSpace.single k.castSucc 1 := by
  apply half3ToProdEquiv.injective
  rw [half3ToProdEquiv_apply, half3ToProdEquiv_apply, half3ToProd_prodToHalf3]
  refine Prod.ext ?_ ?_
  · rw [half3ToProd_fst, PiLp.single_apply]; fin_cases k <;> simp
  · ext i
    rw [half3ToProd_snd_apply, PiLp.single_apply, PiLp.single_apply]
    fin_cases k <;> fin_cases i <;> simp

lemma prodToHalf3_norm_unit_bt :
    prodToHalf3 (1, (0 : Euc2)) = EuclideanSpace.single (2 : Fin 3) 1 := by
  apply half3ToProdEquiv.injective
  rw [half3ToProdEquiv_apply, half3ToProdEquiv_apply, half3ToProd_prodToHalf3]
  refine Prod.ext ?_ ?_
  · rw [half3ToProd_fst, PiLp.single_apply]; simp
  · ext i
    rw [half3ToProd_snd_apply, PiLp.single_apply]
    fin_cases i <;> simp

/-! ### Section 1: Transported Boundary-Layer Operator `blOp3` Core API -/

section BlOp3Core

private lemma memLp_comp_prodToHalf3 {q : ℝ} {f : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) : MemLp (fun z ↦ f (prodToHalf3 z)) (pQ3 q) (μHalf Euc2) :=
  hf.comp_measurePreserving measurePreserving_prodToHalf3_hs

private lemma ae_half3ToProd_of_ae_muHalf {p : ℝ × Euc2 → Prop}
    (h : ∀ᵐ z ∂(μHalf Euc2), p z) : ∀ᵐ x ∂μHs3, p (half3ToProd x) :=
  measurePreserving_half3ToProd_hs.quasiMeasurePreserving.ae h

/-- Boundary-layer Hardy--Mihlin operator transported to `halfSpace3` on plain `MemLp`
functions. -/
def blOp3 {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    Euclid3 → ℂ :=
  fun x ↦ @blOp q hq (fact_one_le_ofReal_bt hq) m A hm
    ((memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))) (half3ToProd x)

lemma blOp3_memLp {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    MemLp (blOp3 hq hm hf) (pQ3 q) μHs3 :=
  (Lp.memLp _).comp_measurePreserving measurePreserving_half3ToProd_hs

/-- Uniform $L^q(\mathbb{R}^3_+)$ bound for `blOp3`, with constant depending only on $q$. -/
theorem exists_blOp3_lpNorm_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
      (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq hm hf) (pQ3 q) μHs3 ≤ C * (A : ℝ) * lpNorm f (pQ3 q) μHs3 := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  obtain ⟨C, hC, hbd⟩ := exists_blOp_opNorm_le hq
  refine ⟨C, hC, fun {m} {A} hm {f} hf ↦ ?_⟩
  let gLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  have h1 : lpNorm (blOp3 hq hm hf) (pQ3 q) μHs3 = ‖blOp hq hm gLp‖ := by
    rw [lpNorm, show blOp3 hq hm hf = (blOp hq hm gLp : ℝ × Euc2 → ℂ) ∘ half3ToProd from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _)
        measurePreserving_half3ToProd_hs, ← Lp.norm_def]
  have h2 : ‖gLp‖ = lpNorm f (pQ3 q) μHs3 := by
    rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf)),
      show (fun z ↦ f (prodToHalf3 z)) = f ∘ prodToHalf3 from rfl,
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_prodToHalf3_hs]
  rw [h1, ← h2]; exact ((blOp hq hm).le_opNorm gLp).trans
    (mul_le_mul_of_nonneg_right (hbd hm) (norm_nonneg gLp))

lemma blOp3_zero_sym {q : ℝ} (hq : 1 < q) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq isHardyMihlinSymbol_zero hf =ᵐ[μHs3] 0 := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let gLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  have h0 : blOp hq isHardyMihlinSymbol_zero gLp = 0 := by rw [blOp_zero hq]; simp
  refine ae_half3ToProd_of_ae_muHalf (p := fun z ↦ blOp hq isHardyMihlinSymbol_zero gLp z = 0) ?_
  filter_upwards [Lp.coeFn_zero ℂ (pQ3 q) (μHalf Euc2)] with z hz
  rw [h0]; exact hz

lemma blOp3_add_sym {q : ℝ} (hq : 1 < q) {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (hm₁ : IsHardyMihlinSymbol m₁ A₁) (hm₂ : IsHardyMihlinSymbol m₂ A₂)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq (hm₁.add hm₂) hf =ᵐ[μHs3] fun x ↦ blOp3 hq hm₁ hf x + blOp3 hq hm₂ hf x := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let gLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  have hadd : blOp hq (hm₁.add hm₂) gLp = blOp hq hm₁ gLp + blOp hq hm₂ gLp := by
    rw [blOp_add hq hm₁ hm₂]; rfl
  refine ae_half3ToProd_of_ae_muHalf
    (p := fun z ↦ blOp hq (hm₁.add hm₂) gLp z = blOp hq hm₁ gLp z + blOp hq hm₂ gLp z) ?_
  filter_upwards [Lp.coeFn_add (blOp hq hm₁ gLp) (blOp hq hm₂ gLp)] with z hz
  rw [hadd]; exact hz

lemma blOp3_smul_sym {q : ℝ} (hq : 1 < q) (c : ℂ) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq (hm.smul c) hf =ᵐ[μHs3] fun x ↦ c * blOp3 hq hm hf x := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let gLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  have hsm : blOp hq (hm.smul c) gLp = c • blOp hq hm gLp := by
    rw [blOp_smul hq c hm]; rfl
  refine ae_half3ToProd_of_ae_muHalf
    (p := fun z ↦ blOp hq (hm.smul c) gLp z = c * blOp hq hm gLp z) ?_
  filter_upwards [Lp.coeFn_smul c (blOp hq hm gLp)] with z hz
  rw [hsm]; simpa [smul_eq_mul] using hz

lemma blOp3_congr_sym {q : ℝ} (hq : 1 < q) {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (hm₁ : IsHardyMihlinSymbol m₁ A₁) (hm₂ : IsHardyMihlinSymbol m₂ A₂)
    (heq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → m₁ x y ξ' = m₂ x y ξ')
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq hm₁ hf =ᵐ[μHs3] blOp3 hq hm₂ hf := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  have h := blOp_congr hq hm₁ hm₂ heq
  exact Eventually.of_forall fun x ↦ by
    change blOp hq hm₁ _ (half3ToProd x) = blOp hq hm₂ _ (half3ToProd x); rw [h]

lemma blOp3_neg_sym {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq hm.neg hf =ᵐ[μHs3] fun x ↦ -blOp3 hq hm hf x := by
  have hc := blOp3_congr_sym hq hm.neg (hm.smul (-1)) (fun _ _ _ _ _ _ ↦ by ring) hf
  filter_upwards [hc, blOp3_smul_sym hq (-1) hm hf] with x hx1 hx2
  rw [hx1, hx2]; ring

lemma blOp3_sub_sym {q : ℝ} (hq : 1 < q) {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (hm₁ : IsHardyMihlinSymbol m₁ A₁) (hm₂ : IsHardyMihlinSymbol m₂ A₂)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq (hm₁.sub hm₂) hf =ᵐ[μHs3] fun x ↦ blOp3 hq hm₁ hf x - blOp3 hq hm₂ hf x := by
  have hc := blOp3_congr_sym hq (hm₁.sub hm₂) (hm₁.add hm₂.neg)
    (fun _ _ _ _ _ _ ↦ by ring) hf
  filter_upwards [hc, blOp3_add_sym hq hm₁ hm₂.neg hf, blOp3_neg_sym hq hm₂ hf] with x h1 h2 h3
  rw [h1, h2, h3]; ring

lemma blOp3_zero_fun {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) :
    blOp3 hq hm (MemLp.zero (p := pQ3 q) (μ := μHs3)) =ᵐ[μHs3] 0 := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let zLp := (memLp_comp_prodToHalf3 (MemLp.zero (p := pQ3 q) (μ := μHs3))).toLp
    (fun z ↦ (0 : Euclid3 → ℂ) (prodToHalf3 z))
  have hto : zLp = 0 := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 (MemLp.zero (p := pQ3 q) (μ := μHs3))),
      Lp.coeFn_zero ℂ (pQ3 q) (μHalf Euc2)] with z h1 h2
    rw [h1, h2]; rfl
  refine ae_half3ToProd_of_ae_muHalf (p := fun z ↦ blOp hq hm zLp z = 0) ?_
  filter_upwards [Lp.coeFn_zero ℂ (pQ3 q) (μHalf Euc2)] with z hz
  rw [hto, map_zero]; exact hz

lemma blOp3_add_fun {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3) :
    blOp3 hq hm (hf.add hg) =ᵐ[μHs3] fun x ↦ blOp3 hq hm hf x + blOp3 hq hm hg x := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let fLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  let gLp := (memLp_comp_prodToHalf3 hg).toLp (fun z ↦ g (prodToHalf3 z))
  let fgLp := (memLp_comp_prodToHalf3 (hf.add hg)).toLp (fun z ↦ (f + g) (prodToHalf3 z))
  have hto : fgLp = fLp + gLp := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 (hf.add hg)),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hg), Lp.coeFn_add fLp gLp] with z h1 h2 h3 h4
    rw [h1, h4]; dsimp only [Pi.add_apply, fLp, gLp]; rw [h2, h3]
  refine ae_half3ToProd_of_ae_muHalf
    (p := fun z ↦ blOp hq hm fgLp z = blOp hq hm fLp z + blOp hq hm gLp z) ?_
  filter_upwards [Lp.coeFn_add (blOp hq hm fLp) (blOp hq hm gLp)] with z hz
  rw [hto, map_add]; exact hz

lemma blOp3_smul_fun {q : ℝ} (hq : 1 < q) (c : ℂ) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq hm (hf.const_mul c) =ᵐ[μHs3] fun x ↦ c * blOp3 hq hm hf x := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let fLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  let cfLp := (memLp_comp_prodToHalf3 (hf.const_mul c)).toLp (fun z ↦ c * f (prodToHalf3 z))
  have hto : cfLp = c • fLp := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 (hf.const_mul c)),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf), Lp.coeFn_smul c fLp] with z h1 h2 h3
    rw [h1, h3]; dsimp only [Pi.smul_apply, fLp]; rw [h2]; rfl
  refine ae_half3ToProd_of_ae_muHalf
    (p := fun z ↦ blOp hq hm cfLp z = c * blOp hq hm fLp z) ?_
  filter_upwards [Lp.coeFn_smul c (blOp hq hm fLp)] with z hz
  rw [hto, map_smul]; simpa [smul_eq_mul] using hz

lemma blOp3_neg_fun {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    blOp3 hq hm hf.neg =ᵐ[μHs3] fun x ↦ -blOp3 hq hm hf x := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let fLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  let nfLp := (memLp_comp_prodToHalf3 hf.neg).toLp (fun z ↦ (-f) (prodToHalf3 z))
  have hto : nfLp = -fLp := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf.neg),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf), Lp.coeFn_neg fLp] with z h1 h2 h3
    rw [h1, h3]; dsimp only [Pi.neg_apply, fLp]; rw [h2]
  refine ae_half3ToProd_of_ae_muHalf (p := fun z ↦ blOp hq hm nfLp z = -blOp hq hm fLp z) ?_
  filter_upwards [Lp.coeFn_neg (blOp hq hm fLp)] with z hz
  rw [hto, map_neg]; exact hz

lemma blOp3_sub_fun {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3) :
    blOp3 hq hm (hf.sub hg) =ᵐ[μHs3] fun x ↦ blOp3 hq hm hf x - blOp3 hq hm hg x := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let fLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  let gLp := (memLp_comp_prodToHalf3 hg).toLp (fun z ↦ g (prodToHalf3 z))
  let fgLp := (memLp_comp_prodToHalf3 (hf.sub hg)).toLp (fun z ↦ (f - g) (prodToHalf3 z))
  have hto : fgLp = fLp - gLp := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 (hf.sub hg)),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hg), Lp.coeFn_sub fLp gLp] with z h1 h2 h3 h4
    rw [h1, h4]; dsimp only [Pi.sub_apply, fLp, gLp]; rw [h2, h3]
  refine ae_half3ToProd_of_ae_muHalf
    (p := fun z ↦ blOp hq hm fgLp z = blOp hq hm fLp z - blOp hq hm gLp z) ?_
  filter_upwards [Lp.coeFn_sub (blOp hq hm fLp) (blOp hq hm gLp)] with z hz
  rw [hto, map_sub]; exact hz

lemma blOp3_congr_fun {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3) (heq : f =ᵐ[μHs3] g) :
    blOp3 hq hm hf =ᵐ[μHs3] blOp3 hq hm hg := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  have hto : (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z)) =
      (memLp_comp_prodToHalf3 hg).toLp (fun z ↦ g (prodToHalf3 z)) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf),
      MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hg),
      measurePreserving_prodToHalf3_hs.quasiMeasurePreserving.ae heq] with z h1 h2 h3
    rw [h1, h2]; exact h3
  exact Eventually.of_forall fun x ↦ by
    change blOp hq hm _ (half3ToProd x) = blOp hq hm _ (half3ToProd x); rw [hto]

/-- $L^q$--$L^r$ compatibility of `blOp3` on `halfSpace3`. -/
theorem blOp3_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ}
    (hfq : MemLp f (pQ3 q) μHs3) (hfr : MemLp f (pQ3 r) μHs3) :
    blOp3 hq hm hfq =ᵐ[μHs3] blOp3 hr hm hfr := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  have : Fact (1 ≤ pQ3 r) := fact_one_le_ofReal_bt hr
  exact ae_half3ToProd_of_ae_muHalf
    (blOp_compat hq hr hm (memLp_comp_prodToHalf3 hfq) (memLp_comp_prodToHalf3 hfr))

/-- Transport a real test function $\varphi \in C_c^\infty(\mathbb{R}^3_+; \mathbb{R})$ to
$\mathcal{D}(\mathrm{halfProdOpen}\ \mathrm{Euc2}, \mathbb{C})$. -/
def testOfReal3 {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn halfSpace3 φ) :
    𝓓(halfProdOpen Euc2, ℂ) where
  toFun z := (φ (prodToHalf3 z) : ℂ)
  contDiff' := by
    have hcd : ContDiff ℝ ∞ (fun z ↦ φ (prodToHalf3 z)) := by
      rw [show (fun z ↦ φ (prodToHalf3 z)) = φ ∘ ⇑half3ToProdEquiv.symm by
        ext z; simp [prodToHalf3_eq_symm_bt]]
      exact hφ.2.1.comp half3ToProdEquiv.symm.contDiff
    exact Complex.ofRealCLM.contDiff.comp hcd
  hasCompactSupport' := by
    have hcs : HasCompactSupport (fun z ↦ φ (prodToHalf3 z)) := by
      rw [show (fun z ↦ φ (prodToHalf3 z)) = φ ∘ ⇑half3ToProdEquiv.symm by
        ext z; simp [prodToHalf3_eq_symm_bt]]
      exact hφ.1.comp_homeomorph half3ToProdEquiv.symm.toHomeomorph
    exact hcs.comp_left Complex.ofReal_zero
  tsupport_subset' := by
    refine (tsupport_comp_subset Complex.ofReal_zero (fun z ↦ φ (prodToHalf3 z))).trans ?_
    rw [show (fun z ↦ φ (prodToHalf3 z)) = φ ∘ ⇑half3ToProdEquiv.symm.toHomeomorph by
      ext z; simp [prodToHalf3_eq_symm_bt]]
    rw [tsupport_comp_eq_preimage φ half3ToProdEquiv.symm.toHomeomorph]
    intro z hz
    have hmem : 0 < (prodToHalf3 z) 2 := by
      simpa [prodToHalf3_eq_symm_bt] using hφ.2.2 hz
    rw [SetLike.mem_coe, mem_halfProdOpen_iff, ← half3ToProd_fst, half3ToProd_prodToHalf3] at *
    exact hmem

@[simp]
lemma testOfReal3_apply {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn halfSpace3 φ)
    (z : ℝ × Euc2) : testOfReal3 hφ z = (φ (prodToHalf3 z) : ℂ) := by rfl

lemma partialTestTang_testOfReal3 {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn halfSpace3 φ)
    (k : Fin 2) (z : ℝ × Euc2) :
    partialTestTang k (testOfReal3 hφ) z =
      (partialDerivReal k.castSucc φ (prodToHalf3 z) : ℂ) := by
  rw [partialTestTang_apply]
  have h1 : HasFDerivAt (fun w : ℝ × Euc2 ↦ prodToHalf3 w)
      (half3ToProdEquiv.symm : (ℝ × Euc2) →L[ℝ] Euclid3) z := by
    simpa [prodToHalf3_eq_symm_bt] using half3ToProdEquiv.symm.hasFDerivAt (x := z)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (prodToHalf3 z)) (prodToHalf3 z) :=
    (hφ.2.1.differentiable (by simp) (prodToHalf3 z)).hasFDerivAt
  have h3 : HasFDerivAt (Complex.ofReal : ℝ → ℂ) Complex.ofRealCLM (φ (prodToHalf3 z)) :=
    Complex.ofRealCLM.hasFDerivAt
  have hcomp := (h3.comp z (h2.comp z h1)).fderiv
  change fderiv ℝ (Complex.ofReal ∘ φ ∘ prodToHalf3) z (0, EuclideanSpace.single k 1) = _
  rw [hcomp]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearEquiv.coe_coe, half3ToProdEquiv_symm_apply, prodToHalf3_tang_single_bt k]
  rfl

lemma partialTestNorm_testOfReal3 {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn halfSpace3 φ)
    (z : ℝ × Euc2) :
    partialTestNorm (testOfReal3 hφ) z = (partialDerivReal 2 φ (prodToHalf3 z) : ℂ) := by
  rw [partialTestNorm_apply]
  have h1 : HasFDerivAt (fun w : ℝ × Euc2 ↦ prodToHalf3 w)
      (half3ToProdEquiv.symm : (ℝ × Euc2) →L[ℝ] Euclid3) z := by
    simpa [prodToHalf3_eq_symm_bt] using half3ToProdEquiv.symm.hasFDerivAt (x := z)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (prodToHalf3 z)) (prodToHalf3 z) :=
    (hφ.2.1.differentiable (by simp) (prodToHalf3 z)).hasFDerivAt
  have h3 : HasFDerivAt (Complex.ofReal : ℝ → ℂ) Complex.ofRealCLM (φ (prodToHalf3 z)) :=
    Complex.ofRealCLM.hasFDerivAt
  have hcomp := (h3.comp z (h2.comp z h1)).fderiv
  change fderiv ℝ (Complex.ofReal ∘ φ ∘ prodToHalf3) z (1, 0) = _
  rw [hcomp]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearEquiv.coe_coe, half3ToProdEquiv_symm_apply, prodToHalf3_norm_unit_bt]
  rfl

/-- Duality pairing for `blOp3` against any real test function on `halfSpace3`. -/
theorem blOp3_duality {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn halfSpace3 φ) :
    ∫ x in halfSpace3, blOp3 hq hm hf x * (φ x : ℂ) =
      ∫ x in halfSpace3, f x * blTest (blTranspose m) (testOfReal3 hφ) (half3ToProd x) := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let fLp := (memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z))
  have hemb : MeasurableEmbedding prodToHalf3 := by
    rw [prodToHalf3_eq_symm_bt]; exact half3ToProdEquiv.symm.toHomeomorph.measurableEmbedding
  have hL : ∫ x in halfSpace3, blOp3 hq hm hf x * (φ x : ℂ) =
      ∫ z, blOp hq hm fLp z * testOfReal3 hφ z ∂(μHalf Euc2) := by
    rw [← measurePreserving_prodToHalf3_hs.integral_comp hemb]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [blOp3, fLp]
  have hR : ∫ x in halfSpace3, f x * blTest (blTranspose m) (testOfReal3 hφ) (half3ToProd x) =
      ∫ z, fLp z * blTest (blTranspose m) (testOfReal3 hφ) z ∂(μHalf Euc2) := by
    rw [← measurePreserving_prodToHalf3_hs.integral_comp hemb]
    refine integral_congr_ae ((MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hf)).mono fun z hz ↦ ?_)
    dsimp only [fLp]; rw [hz, half3ToProd_prodToHalf3]
  rw [hL, hR]; exact blOp_duality hq hm fLp (testOfReal3 hφ)

/-- Direct tangential weak derivative of `blOp3` when `m_k = blTau k * m` is Hardy--Mihlin. -/
theorem blOp3_hasWeakDeriv_tang {q : ℝ} (hq : 1 < q) (k : Fin 2)
    {m m_k : ℝ → ℝ → Euc2 → ℂ} {A A_k : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_k : IsHardyMihlinSymbol m_k A_k)
    (hmk : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → m_k x y ξ' = blTau k ξ' * m x y ξ')
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k.castSucc)
      (blOp3 hq hm hf) (blOp3 hq hm_k hf) := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  rw [halfSpace3_eq_set]; exact blOp_hasWeakDeriv_tang hq k hm hm_k
    (fun x hx y hy ξ' hξ' ↦ by rw [← blTau_apply]; exact hmk x hx y hy ξ' hξ')
    ((memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z)))

/-- Direct normal weak derivative of `blOp3` when $\partial_x m = m_x$ is Hardy--Mihlin. -/
theorem blOp3_hasWeakDeriv_norm {q : ℝ} (hq : 1 < q)
    {m m_x : ℝ → ℝ → Euc2 → ℂ} {A A_x : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_x : IsHardyMihlinSymbol m_x A_x)
    (hderiv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m t y ξ') (m_x x y ξ') x)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
      (blOp3 hq hm hf) (blOp3 hq hm_x hf) := by
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  rw [halfSpace3_eq_set]; exact blOp_hasWeakDeriv_norm hq hm hm_x hderiv
    ((memLp_comp_prodToHalf3 hf).toLp (fun z ↦ f (prodToHalf3 z)))

end BlOp3Core

/-! ### Section 2: Master Lemmas for `blOp3` -/

section BlOp3MasterLemmas

private lemma norm_exp_two_pi_I_inner_bt (x' ξ' : Euc2) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma q_conj_gt_one_bt {q : ℝ} (hq : 1 < q) : 1 < q / (q - 1) := by
  have h1 : 0 < q - 1 := by linarith
  rw [one_lt_div h1]; linarith

lemma blTest_transpose_memLp_hs3 {q : ℝ} (hq : 1 < q)
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    MemLp (fun x : Euclid3 ↦ blTest (blTranspose m) ψ (half3ToProd x))
      (pQ3 (q / (q - 1))) μHs3 := by
  have hq' : 1 < q / (q - 1) := q_conj_gt_one_bt hq
  obtain ⟨_, _, hbd⟩ := blTest_memLp_and_lpNorm_le (V := Euc2) (N := 2)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hq'
  exact (hbd hm.transpose.1 hm.transpose.2.1 hm.transpose.2.2 ψ).1.comp_measurePreserving
    measurePreserving_half3ToProd_hs

lemma blOp3_eq_blTest_of_test {q : ℝ} (hq : 1 < q)
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    have hψ : MemLp (fun x : Euclid3 ↦ ψ (half3ToProd x)) (pQ3 q) μHs3 :=
      (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).comp_measurePreserving
        measurePreserving_half3ToProd_hs
    blOp3 hq hm hψ =ᵐ[μHs3] fun x ↦ blTest m ψ (half3ToProd x) := by
  intro hψ
  have : Fact (1 ≤ pQ3 q) := fact_one_le_ofReal_bt hq
  let ψLp := (memLp_comp_prodToHalf3 hψ).toLp (fun z ↦ ψ (half3ToProd (prodToHalf3 z)))
  have hto : ψLp = TestFunction.ambientToLp (pQ3 q) (μHalf Euc2) ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_prodToHalf3 hψ),
      TestFunction.coeFn_ambientToLp (p := pQ3 q) (ν := μHalf Euc2) ψ] with z h1 h2
    rw [h1, h2, half3ToProd_prodToHalf3]
  refine ae_half3ToProd_of_ae_muHalf (p := fun z ↦ blOp hq hm ψLp z = blTest m ψ z) ?_
  filter_upwards [blOp_ambientToLp hq hm ψ] with z hz
  rw [hto]; exact hz

private lemma integrable_mul_muHalf {q : ℝ} (hq : 1 < q) {u g : ℝ × Euc2 → ℂ}
    (hu : MemLp u (pQ3 q) (μHalf Euc2)) (hg : MemLp g (pQ3 (q / (q - 1))) (μHalf Euc2)) :
    Integrable (fun z ↦ u z * g z) (μHalf Euc2) := by
  have h : Integrable (fun x ↦ u (half3ToProd x) * g (half3ToProd x)) μHs3 :=
    integrableOn_mul_halfSpace3_ht hq
      (hu.comp_measurePreserving measurePreserving_half3ToProd_hs)
      (hg.comp_measurePreserving measurePreserving_half3ToProd_hs)
  simpa [Function.comp_def, half3ToProd_prodToHalf3] using
    measurePreserving_prodToHalf3_hs.integrable_comp_of_integrable h

private lemma norm_integral_mul_muHalf_le {q : ℝ} (hq : 1 < q) {u g : ℝ × Euc2 → ℂ}
    (hu : MemLp u (pQ3 q) (μHalf Euc2)) (hg : MemLp g (pQ3 (q / (q - 1))) (μHalf Euc2)) :
    ‖∫ z, u z * g z ∂(μHalf Euc2)‖ ≤
      lpNorm u (pQ3 q) (μHalf Euc2) * lpNorm g (pQ3 (q / (q - 1))) (μHalf Euc2) := by
  have hemb : MeasurableEmbedding prodToHalf3 := by
    rw [prodToHalf3_eq_symm_bt]; exact half3ToProdEquiv.symm.toHomeomorph.measurableEmbedding
  have h1 := norm_integral_mul_hs_le_bt hq
    (hu.comp_measurePreserving measurePreserving_half3ToProd_hs)
    (hg.comp_measurePreserving measurePreserving_half3ToProd_hs)
  have hint : ∫ x in halfSpace3, (u ∘ half3ToProd) x * (g ∘ half3ToProd) x =
      ∫ z, u z * g z ∂(μHalf Euc2) := by
    rw [← measurePreserving_prodToHalf3_hs.integral_comp hemb]
    simp [half3ToProd_prodToHalf3]
  have hlu : lpNorm (u ∘ half3ToProd) (pQ3 q) μHs3 = lpNorm u (pQ3 q) (μHalf Euc2) := by
    rw [lpNorm, lpNorm, eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
      measurePreserving_half3ToProd_hs]
  have hlg : lpNorm (g ∘ half3ToProd) (pQ3 (q / (q - 1))) μHs3 =
      lpNorm g (pQ3 (q / (q - 1))) (μHalf Euc2) := by
    rw [lpNorm, lpNorm, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      measurePreserving_half3ToProd_hs]
  rwa [hint, hlu, hlg] at h1

private lemma lpNorm_le_of_indicator_bound {r : ℝ} (hr : 0 < r) {K : Set (ℝ × Euc2)}
    (hK_meas : MeasurableSet K) (hK_fin : (μHalf Euc2) K ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    {g : ℝ × Euc2 → ℂ} (hg : AEStronglyMeasurable g (μHalf Euc2))
    (hpt : ∀ z ∈ K, ‖g z‖ ≤ c) (hzero : ∀ z ∉ K, g z = 0) :
    lpNorm g (pQ3 r) (μHalf Euc2) ≤ c * ((μHalf Euc2) K).toReal ^ (1 / r) := by
  have hind_mem : MemLp (K.indicator fun _ : ℝ × Euc2 ↦ c) (pQ3 r) (μHalf Euc2) :=
    memLp_indicator_const (pQ3 r) hK_meas.nullMeasurableSet c (Or.inr hK_fin)
  have heLp : eLpNorm g (pQ3 r) (μHalf Euc2) ≤
      eLpNorm (K.indicator fun _ : ℝ × Euc2 ↦ c) (pQ3 r) (μHalf Euc2) :=
    eLpNorm_mono_eNorm hg fun z ↦ by
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, eNorm_le_iff_norm_le, Real.norm_of_nonneg hc]; exact hpt z hz
      · rw [indicator_of_notMem hz, hzero z hz, eNorm_zero]; exact bot_le
  rw [lpNorm]
  refine (ENNReal.toReal_mono hind_mem.eLpNorm_ne_top heLp).trans ?_
  rw [eLpNorm_indicator_const hK_meas.nullMeasurableSet (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    Real.norm_of_nonneg hc, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr.le]

/-- Tangential translate $z = (x, x') \mapsto \psi(x, x' + h)$ on `halfProdOpen Euc2`. -/
private def translateTangTest (h : Euc2) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    𝓓(halfProdOpen Euc2, ℂ) where
  toFun z := ψ (z.1, z.2 + h)
  contDiff' := ψ.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  hasCompactSupport' := by
    let e : (ℝ × Euc2) ≃ₜ (ℝ × Euc2) :=
      (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight h)
    exact ψ.hasCompactSupport.comp_homeomorph e
  tsupport_subset' := by
    let e : (ℝ × Euc2) ≃ₜ (ℝ × Euc2) :=
      (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight h)
    change tsupport ((ψ : ℝ × Euc2 → ℂ) ∘ e) ⊆ halfProdOpen Euc2
    rw [tsupport_comp_eq_preimage (ψ : ℝ × Euc2 → ℂ) e]
    intro z hz
    have hmem : e z ∈ (halfProdOpen Euc2 : Set (ℝ × Euc2)) := ψ.tsupport_subset hz
    simpa [e, mem_halfProdOpen_iff] using hmem

private lemma fourier_sliceTest_translateTangTest (h : Euc2) (ψ : 𝓓(halfProdOpen Euc2, ℂ))
    (x : ℝ) (ξ' : Euc2) :
    𝓕 (sliceTest (translateTangTest h ψ) x) ξ' =
      Complex.exp (2 * Real.pi * Complex.I * (⟪h, ξ'⟫_ℝ : ℂ)) * 𝓕 (sliceTest ψ x) ξ' := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  simp_rw [smul_eq_mul]
  have hsub : (∫ x' : Euc2,
      Complex.exp (↑(-2 * Real.pi * ⟪x', ξ'⟫_ℝ) * Complex.I) *
        sliceTest (translateTangTest h ψ) x x') =
      ∫ u : Euc2, Complex.exp (↑(-2 * Real.pi * ⟪u - h, ξ'⟫_ℝ) * Complex.I) *
        sliceTest ψ x u := by
    rw [← MeasureTheory.integral_sub_right_eq_self _ h]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; congr 1
    rw [sliceTest_apply, sliceTest_apply]
    change ψ (x, u - h + h) = ψ (x, u); simp
  rw [hsub, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [← mul_assoc, ← Complex.exp_add]
  congr 2; rw [inner_sub_left]; push_cast; ring

private lemma blTest_translateTangTest (m : ℝ → ℝ → Euc2 → ℂ) (h : Euc2)
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    blTest m (translateTangTest h ψ) z = blTest m ψ (z.1, z.2 + h) := by
  simp only [blTest_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  rw [fourier_sliceTest_translateTangTest, inner_add_left]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((⟪z.2, ξ'⟫_ℝ + ⟪h, ξ'⟫_ℝ : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪h, ξ'⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma blTest_sub_test {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (φ ψ : 𝓓(halfProdOpen Euc2, ℂ))
    {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest m (φ - ψ) z = blTest m φ z - blTest m ψ z := by
  have hsub : φ - ψ = φ + (-1 : ℝ) • ψ := by ext w; simp [sub_eq_add_neg]
  rw [hsub, blTest_add hm _ _ hz, blTest_smul_real hm]
  simp [sub_eq_add_neg]

private lemma norm_diffQuot_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {M : ℝ} (hf : ContDiff ℝ ∞ f)
    (hM : ∀ x : E, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (x v : E) {t : ℝ} (ht : 0 < t) :
    ‖t⁻¹ • (f (x + t • v) - f x) - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 * t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hgd : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ ↦ f (x + τ • v) - τ • fderiv ℝ f x v)
        (fderiv ℝ f (x + s • v) v - fderiv ℝ f x v) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
      simpa using (hasDerivAt_id s |>.smul_const v).const_add x
    have h2 : HasFDerivAt f (fderiv ℝ f (x + s • v)) (x + s • v) :=
      (hf.differentiable (by simp) (x + s • v)).hasFDerivAt
    have h3 : HasDerivAt (fun τ : ℝ ↦ τ • fderiv ℝ f x v) (fderiv ℝ f x v) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ f x v)
    exact (h2.comp_hasDerivAt s h1).sub h3
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖fderiv ℝ f (x + s • v) v - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 * t := fun s hs ↦ by
    have hmv : ‖fderiv ℝ f (x + s • v) - fderiv ℝ f x‖ ≤ M * ‖(x + s • v) - x‖ := by
      have hdf_diff : Differentiable ℝ (fderiv ℝ f) :=
        (hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiable
          one_ne_zero
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hdf_diff y) (fun y _ ↦ ?_)
        convex_univ (mem_univ _) (mem_univ _)
      rw [← norm_iteratedFDeriv_one (f := fderiv ℝ f), norm_iteratedFDeriv_fderiv]; exact hM y
    calc ‖(fderiv ℝ f (x + s • v) - fderiv ℝ f x) v‖
        ≤ ‖fderiv ℝ f (x + s • v) - fderiv ℝ f x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (M * ‖(x + s • v) - x‖) * ‖v‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 * |s| := by
          simp [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; ring
      _ ≤ M * ‖v‖ ^ 2 * t := by
          rw [abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hbm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hgd s hs).hasDerivWithinAt) (fun s hs ↦ hlip s hs) (convex_Icc 0 t)
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  have hsub : (f (x + t • v) - t • fderiv ℝ f x v) -
      (f (x + (0 : ℝ) • v) - (0 : ℝ) • fderiv ℝ f x v) =
      t • (t⁻¹ • (f (x + t • v) - f x) - fderiv ℝ f x v) := by
    simp only [zero_smul, add_zero, sub_zero, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (sub_nonneg.mpr ht.le),
    sub_zero] at hbm
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using hbm) ht

/-- Tangential integration by parts pairing between $f \in W^{1,q}(\mathbb{R}^3_+)$ and
$\mathrm{blTest}(m^T, \partial_k \psi)$ for any
$\psi \in \mathcal{D}(\mathrm{halfProdOpen}\ \mathrm{Euc2}, \mathbb{C})$. -/
theorem blOp3_tang_ibp_test {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (k : Fin 2)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (pQ3 q) μHs3) (hDf : MemLp Df (pQ3 q) μHs3)
    (hweak : HasWeakGradScalarOn halfSpace3 f Df) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    ∫ x in halfSpace3, f x * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x) =
      -∫ x in halfSpace3, Df x k.castSucc * blTest (blTranspose m) ψ (half3ToProd x) := by
  have hq' : 1 < q / (q - 1) := q_conj_gt_one_bt hq
  have hbl_mem : ∀ χ : 𝓓(halfProdOpen Euc2, ℂ),
      MemLp (blTest (blTranspose m) χ) (pQ3 (q / (q - 1))) (μHalf Euc2) := fun χ ↦
    let ⟨_, _, hbd⟩ := blTest_memLp_and_lpNorm_le (V := Euc2) (N := 2)
      (by rw [finrank_euclideanSpace_fin]; norm_num) hq'
    (hbd hm.transpose.1 hm.transpose.2.1 hm.transpose.2.2 χ).1
  have hsmooth : ∀ φ : Euclid3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in halfSpace3, φ x * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x) =
        -∫ x in halfSpace3, classicalGradScalar3C φ x k.castSucc *
          blTest (blTranspose m) ψ (half3ToProd x) := fun φ hφ_cd hφ_cs ↦ by
    have hemb : MeasurableEmbedding prodToHalf3 := by
      rw [prodToHalf3_eq_symm_bt]; exact half3ToProdEquiv.symm.toHomeomorph.measurableEmbedding
    let φP : ℝ × Euc2 → ℂ := fun z ↦ φ (prodToHalf3 z)
    have hφP_eq : φP = φ ∘ ⇑half3ToProdEquiv.symm :=
      funext fun z ↦ by simp [φP, prodToHalf3_eq_symm_bt]
    have hφP_cd : ContDiff ℝ ∞ φP := hφP_eq ▸ hφ_cd.comp half3ToProdEquiv.symm.contDiff
    have hφP_cs : HasCompactSupport φP :=
      hφP_eq ▸ hφ_cs.comp_homeomorph half3ToProdEquiv.symm.toHomeomorph
    have hφP_mem : MemLp φP (pQ3 q) (μHalf Euc2) :=
      hφP_cd.continuous.memLp_of_hasCompactSupport hφP_cs
    have hae_pos : ∀ᵐ z : ℝ × Euc2 ∂(μHalf Euc2), 0 < z.1 := by
      rw [μHalf_eq_restrict Euc2]
      exact (ae_restrict_mem (halfProdOpen Euc2).isOpen.measurableSet).mono fun z hz ↦
        (mem_halfProdOpen_iff z).mp hz
    let ek : Euc2 := EuclideanSpace.single k (1 : ℝ)
    let v0 : ℝ × Euc2 := (0, ek)
    have hv0_norm : ‖v0‖ = 1 := by simp [v0, ek, Prod.norm_def]
    let tseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have htpos : ∀ n : ℕ, 0 < tseq n := fun n ↦ by positivity
    have ht_le1 : ∀ n : ℕ, tseq n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
    have ht_tendsto : Tendsto tseq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let Δψ : ℕ → 𝓓(halfProdOpen Euc2, ℂ) := fun n ↦
      (tseq n)⁻¹ • (translateTangTest (tseq n • ek) ψ - ψ)
    obtain ⟨Mψ, hMψ⟩ := (ψ.hasCompactSupport.iteratedFDeriv 2).exists_bound_of_continuous
      (ψ.contDiff.continuous_iteratedFDeriv (by simp))
    obtain ⟨Mφ, hMφ⟩ := (hφP_cs.iteratedFDeriv 2).exists_bound_of_continuous
      (hφP_cd.continuous_iteratedFDeriv (by simp))
    have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ (0, 0))
    have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ (0, 0))
    obtain ⟨δψ, Rψ, hδψ, _, hsub_ψ⟩ := exists_support_cylinder_halfProd ψ
    let Kψ : Set (ℝ × Euc2) := Icc δψ Rψ ×ˢ closedBall (0 : Euc2) (Rψ + 1)
    have hKψ_meas : MeasurableSet Kψ := measurableSet_Icc.prod measurableSet_closedBall
    have hKψ_fin : (μHalf Euc2) Kψ ≠ ⊤ := by
      rw [μHalf, Measure.prod_prod]; exact ENNReal.mul_ne_top
        ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne
        measure_closedBall_lt_top.ne
    have hΔψ_zero : ∀ (n : ℕ) (z : ℝ × Euc2), z ∉ Kψ →
        (Δψ n - partialTestTang k ψ) z = 0 := fun n z hz ↦ by
      have hnot1 : z ∉ tsupport (ψ : ℝ × Euc2 → ℂ) := fun h ↦
        hz ⟨(hsub_ψ h).1, closedBall_subset_closedBall (by linarith) (hsub_ψ h).2⟩
      have hnot2 : (z.1, z.2 + tseq n • ek) ∉ tsupport (ψ : ℝ × Euc2 → ℂ) := fun h ↦ by
        apply hz; refine ⟨(hsub_ψ h).1, mem_closedBall_zero_iff.mpr ?_⟩
        have h1 : ‖z.2 + tseq n • ek‖ ≤ Rψ := mem_closedBall_zero_iff.mp (hsub_ψ h).2
        have h2 : ‖tseq n • ek‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (htpos n).le]; simp [ek, ht_le1 n]
        calc ‖z.2‖ = ‖(z.2 + tseq n • ek) - tseq n • ek‖ := by abel_nf
          _ ≤ ‖z.2 + tseq n • ek‖ + ‖tseq n • ek‖ := norm_sub_le _ _
          _ ≤ Rψ + 1 := add_le_add h1 h2
      have hψ1 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot1
      have hψ2 : ψ (z.1, z.2 + tseq n • ek) = 0 := image_eq_zero_of_notMem_tsupport hnot2
      have hdψ : partialTestTang k ψ z = 0 := by
        rw [partialTestTang_apply]; simp [fderiv_of_notMem_tsupport ℝ hnot1]
      change (tseq n)⁻¹ • (ψ (z.1, z.2 + tseq n • ek) - ψ z) - partialTestTang k ψ z = 0
      rw [hψ1, hψ2, hdψ]; simp
    have hΔψ_tendsto : Tendsto (fun n ↦
        lpNorm (fun z ↦ blTest (blTranspose m) (Δψ n) z -
          blTest (blTranspose m) (partialTestTang k ψ) z) (pQ3 (q / (q - 1))) (μHalf Euc2))
        atTop (𝓝 0) := by
      obtain ⟨Cbl, _, hbl⟩ := blTest_memLp_and_lpNorm_le (V := Euc2) (N := 2)
        (by rw [finrank_euclideanSpace_fin]; norm_num) hq'
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by
        simpa using (((ht_tendsto.const_mul Mψ).mul_const
          (((μHalf Euc2) Kψ).toReal ^ (1 / (q / (q - 1))))).const_mul (Cbl * (A : ℝ))))
      have hsub_ae : (fun z ↦ blTest (blTranspose m) (Δψ n) z -
          blTest (blTranspose m) (partialTestTang k ψ) z) =ᵐ[μHalf Euc2]
          blTest (blTranspose m) (Δψ n - partialTestTang k ψ) :=
        hae_pos.mono fun z hz ↦ (blTest_sub_test hm.transpose (Δψ n) (partialTestTang k ψ) hz).symm
      rw [lpNorm, eLpNorm_congr_ae hsub_ae, ← lpNorm]
      refine (hbl hm.transpose.1 hm.transpose.2.1 hm.transpose.2.2 _).2.trans
        (mul_le_mul_of_nonneg_left ((lpNorm_le_of_indicator_bound (r := q / (q - 1)) (by linarith)
          hKψ_meas hKψ_fin (c := Mψ * tseq n) (by positivity)
          (Δψ n - partialTestTang k ψ).continuous.aestronglyMeasurable (fun z _ ↦ by
            have h := norm_diffQuot_sub_fderiv_le ψ.contDiff hMψ z v0 (htpos n)
            have hpt : z + tseq n • v0 = (z.1, z.2 + tseq n • ek) := by ext <;> simp [v0]
            rw [hpt, hv0_norm, one_pow, mul_one] at h
            have hval : (Δψ n - partialTestTang k ψ) z =
                (tseq n)⁻¹ • (ψ (z.1, z.2 + tseq n • ek) - ψ z) - fderiv ℝ (⇑ψ) z v0 := by
              change (tseq n)⁻¹ • (ψ (z.1, z.2 + tseq n • ek) - ψ z) - partialTestTang k ψ z = _
              rw [partialTestTang_apply]
            rw [hval]; exact h)
          (hΔψ_zero n)).trans_eq (by rw [one_div_div])) (by positivity))
    have hLHS_lim : Tendsto (fun n ↦ ∫ z, φP z * blTest (blTranspose m) (Δψ n) z ∂(μHalf Euc2))
        atTop (𝓝 (∫ z, φP z * blTest (blTranspose m) (partialTestTang k ψ) z ∂(μHalf Euc2))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hmul : Tendsto (fun n ↦ lpNorm φP (pQ3 q) (μHalf Euc2) *
          lpNorm (fun z ↦ blTest (blTranspose m) (Δψ n) z -
            blTest (blTranspose m) (partialTestTang k ψ) z)
            (pQ3 (q / (q - 1))) (μHalf Euc2))
          atTop (𝓝 0) := by simpa using hΔψ_tendsto.const_mul _
      filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (lpNorm_nonneg_bt _ _ _)
        (lpNorm_nonneg_bt _ _ _))] at hn
      rw [dist_eq_norm, ← integral_sub (integrable_mul_muHalf hq hφP_mem (hbl_mem (Δψ n)))
        (integrable_mul_muHalf hq hφP_mem (hbl_mem (partialTestTang k ψ)))]
      have heq : (fun z ↦ φP z * blTest (blTranspose m) (Δψ n) z -
          φP z * blTest (blTranspose m) (partialTestTang k ψ) z) =
          fun z ↦ φP z * (blTest (blTranspose m) (Δψ n) z -
            blTest (blTranspose m) (partialTestTang k ψ) z) := funext fun z ↦ by ring
      rw [heq]
      exact (norm_integral_mul_muHalf_le hq hφP_mem
        ((hbl_mem (Δψ n)).sub (hbl_mem (partialTestTang k ψ)))).trans_lt hn
    let dφP : ℕ → ℝ × Euc2 → ℂ := fun n z ↦
      ((tseq n)⁻¹ : ℝ) • (φP z - φP (z.1, z.2 - tseq n • ek))
    have hstep_eq : ∀ n : ℕ, ∫ z, φP z * blTest (blTranspose m) (Δψ n) z ∂(μHalf Euc2) =
        -∫ z, dφP n z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) := fun n ↦ by
      have h1 : ∀ z : ℝ × Euc2, 0 < z.1 → blTest (blTranspose m) (Δψ n) z =
          ((tseq n)⁻¹ : ℝ) • (blTest (blTranspose m) ψ (z.1, z.2 + tseq n • ek) -
            blTest (blTranspose m) ψ z) := fun z hz ↦ by
        rw [show Δψ n = (tseq n)⁻¹ • (translateTangTest (tseq n • ek) ψ - ψ) from rfl,
          blTest_smul_real hm.transpose, blTest_sub_test hm.transpose _ _ hz,
          blTest_translateTangTest]
      have hrew : ∫ z, φP z * blTest (blTranspose m) (Δψ n) z ∂(μHalf Euc2) =
          ∫ z, ((tseq n)⁻¹ : ℂ) * (φP z * blTest (blTranspose m) ψ (z.1, z.2 + tseq n • ek) -
            φP z * blTest (blTranspose m) ψ z) ∂(μHalf Euc2) :=
        integral_congr_ae (hae_pos.mono fun z hz ↦ by
          dsimp only; rw [h1 z hz, Complex.real_smul]; push_cast; ring)
      rw [hrew, integral_const_mul]
      have hmp_tr : MeasurePreserving (fun z : ℝ × Euc2 ↦ (z.1, z.2 + tseq n • ek))
          (μHalf Euc2) (μHalf Euc2) := by
        rw [μHalf]
        exact (MeasurePreserving.id _).prod (measurePreserving_add_right volume (tseq n • ek))
      have hmp_sub : MeasurePreserving (fun z : ℝ × Euc2 ↦ (z.1, z.2 - tseq n • ek))
          (μHalf Euc2) (μHalf Euc2) := by
        rw [μHalf]
        exact (MeasurePreserving.id _).prod (measurePreserving_sub_right volume (tseq n • ek))
      have hint2 := integrable_mul_muHalf hq hφP_mem (hbl_mem ψ)
      have hint1 : Integrable (fun z ↦ φP z * blTest (blTranspose m) ψ (z.1, z.2 + tseq n • ek))
          (μHalf Euc2) :=
        integrable_mul_muHalf hq hφP_mem ((hbl_mem ψ).comp_measurePreserving hmp_tr)
      have hint1' : Integrable (fun z ↦ φP (z.1, z.2 - tseq n • ek) * blTest (blTranspose m) ψ z)
          (μHalf Euc2) :=
        integrable_mul_muHalf hq (hφP_mem.comp_measurePreserving hmp_sub) (hbl_mem ψ)
      rw [integral_sub hint1 hint2]
      have hshift_int :
          ∫ z, φP z * blTest (blTranspose m) ψ (z.1, z.2 + tseq n • ek) ∂(μHalf Euc2) =
          ∫ z, φP (z.1, z.2 - tseq n • ek) * blTest (blTranspose m) ψ z ∂(μHalf Euc2) := by
        have hemb_tr : MeasurableEmbedding (fun z : ℝ × Euc2 ↦ (z.1, z.2 + tseq n • ek)) :=
          ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (tseq n • ek))).measurableEmbedding
        rw [← hmp_tr.integral_comp hemb_tr
          (fun w ↦ φP (w.1, w.2 - tseq n • ek) * blTest (blTranspose m) ψ w)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ by simp)
      rw [hshift_int, ← integral_sub hint1' hint2, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [dφP, Complex.real_smul]; push_cast; ring
    have hgrad_eq : ∀ z : ℝ × Euc2,
        fderiv ℝ φP z v0 = classicalGradScalar3C φ (prodToHalf3 z) k.castSucc := fun z ↦ by
      have h1 : HasFDerivAt (fun w : ℝ × Euc2 ↦ prodToHalf3 w)
          (half3ToProdEquiv.symm : (ℝ × Euc2) →L[ℝ] Euclid3) z := by
        simpa [prodToHalf3_eq_symm_bt] using half3ToProdEquiv.symm.hasFDerivAt (x := z)
      have h2 : HasFDerivAt φ (fderiv ℝ φ (prodToHalf3 z)) (prodToHalf3 z) :=
        (hφ_cd.differentiable (by simp) (prodToHalf3 z)).hasFDerivAt
      have hf1 : fderiv ℝ φP z v0 = fderiv ℝ φ (prodToHalf3 z) (prodToHalf3 v0) := by
        change fderiv ℝ (φ ∘ prodToHalf3) z v0 = _
        rw [(h2.comp z h1).fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, half3ToProdEquiv_symm_apply]
      rw [hf1, show prodToHalf3 v0 = EuclideanSpace.single k.castSucc 1 from
        prodToHalf3_tang_single_bt k, classicalGradScalar3C_apply, partialDerivComplex_apply]
    obtain ⟨Rφ, hRφ⟩ := hφP_cs.isBounded.subset_closedBall (0 : ℝ × Euc2)
    let Kφ : Set (ℝ × Euc2) := closedBall (0 : ℝ × Euc2) (max Rφ 0 + 1)
    have hKφ_meas : MeasurableSet Kφ := measurableSet_closedBall
    have hKφ_fin : (μHalf Euc2) Kφ ≠ ⊤ := by
      have hsub : Kφ ⊆ Icc (-(max Rφ 0 + 1)) (max Rφ 0 + 1) ×ˢ
          closedBall (0 : Euc2) (max Rφ 0 + 1) := fun z hz ↦ by
        rw [mem_closedBall_zero_iff, Prod.norm_def] at hz
        have h1 : ‖z.1‖ ≤ max Rφ 0 + 1 := (le_max_left _ _).trans hz
        rw [Real.norm_eq_abs, abs_le] at h1
        exact ⟨h1, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hz)⟩
      refine ne_of_lt ((measure_mono hsub).trans_lt ?_)
      rw [μHalf, Measure.prod_prod]
      exact ENNReal.mul_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top) measure_closedBall_lt_top
    have hdφ_zero : ∀ (n : ℕ) (z : ℝ × Euc2), z ∉ Kφ →
        dφP n z - fderiv ℝ φP z v0 = 0 := fun n z hz ↦ by
      have hnot1 : z ∉ tsupport φP := fun h ↦
        hz (closedBall_subset_closedBall (by linarith [le_max_left Rφ 0]) (hRφ h))
      have hnot2 : (z.1, z.2 - tseq n • ek) ∉ tsupport φP := fun h ↦ by
        apply hz; rw [mem_closedBall_zero_iff]
        have h1 : ‖(z.1, z.2 - tseq n • ek)‖ ≤ max Rφ 0 :=
          (mem_closedBall_zero_iff.mp (hRφ h)).trans (le_max_left _ _)
        have h2 : ‖((0 : ℝ), tseq n • ek)‖ ≤ 1 := by
          simp [Prod.norm_def, norm_smul, Real.norm_of_nonneg (htpos n).le, ek, ht_le1 n]
        calc ‖z‖ = ‖(z.1, z.2 - tseq n • ek) + (0, tseq n • ek)‖ := by
              congr 1; exact Prod.ext (by simp) (by simp)
          _ ≤ ‖(z.1, z.2 - tseq n • ek)‖ + ‖((0 : ℝ), tseq n • ek)‖ := norm_add_le _ _
          _ ≤ max Rφ 0 + 1 := add_le_add h1 h2
      have h1 : φP z = 0 := image_eq_zero_of_notMem_tsupport hnot1
      have h2 : φP (z.1, z.2 - tseq n • ek) = 0 := image_eq_zero_of_notMem_tsupport hnot2
      have h3 : fderiv ℝ φP z v0 = 0 := by simp [fderiv_of_notMem_tsupport ℝ hnot1]
      simp [dφP, h1, h2, h3]
    have hdφ_pt : ∀ (n : ℕ) (z : ℝ × Euc2),
        ‖dφP n z - fderiv ℝ φP z v0‖ ≤ Mφ * tseq n := fun n z ↦ by
      have h := norm_diffQuot_sub_fderiv_le hφP_cd hMφ z (-v0) (htpos n)
      have heq1 : (tseq n)⁻¹ • (φP (z + tseq n • (-v0)) - φP z) - fderiv ℝ φP z (-v0) =
          -(dφP n z - fderiv ℝ φP z v0) := by
        have hpt : z + tseq n • (-v0) = (z.1, z.2 - tseq n • ek) :=
          Prod.ext (by simp [v0]) (by simp [v0, sub_eq_add_neg])
        rw [hpt, map_neg]; simp only [dφP, smul_sub]; abel
      rw [heq1, norm_neg, norm_neg, hv0_norm, one_pow, mul_one] at h; exact h
    have hRHS_lim : Tendsto (fun n ↦ -∫ z, dφP n z * blTest (blTranspose m) ψ z ∂(μHalf Euc2))
        atTop (𝓝 (-∫ z, fderiv ℝ φP z v0 * blTest (blTranspose m) ψ z ∂(μHalf Euc2))) := by
      apply Tendsto.neg; rw [Metric.tendsto_nhds]; intro ε hε
      have hdφ_mem : ∀ n, MemLp (dφP n) (pQ3 q) (μHalf Euc2) := fun n ↦ by
        have hmp_sub : MeasurePreserving (fun z : ℝ × Euc2 ↦ (z.1, z.2 - tseq n • ek))
            (μHalf Euc2) (μHalf Euc2) := by
          rw [μHalf]
          exact (MeasurePreserving.id _).prod (measurePreserving_sub_right volume (tseq n • ek))
        change MemLp (((tseq n)⁻¹ : ℝ) • (φP - φP ∘ fun z ↦ (z.1, z.2 - tseq n • ek)))
          (pQ3 q) (μHalf Euc2)
        exact (hφP_mem.sub (hφP_mem.comp_measurePreserving hmp_sub)).const_smul ((tseq n)⁻¹ : ℝ)
      have hdf_mem : MemLp (fun z ↦ fderiv ℝ φP z v0) (pQ3 q) (μHalf Euc2) := by
        have hc : Continuous (fun z ↦ fderiv ℝ φP z v0) :=
          ((hφP_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        have hcs : HasCompactSupport (fun z ↦ fderiv ℝ φP z v0) :=
          HasCompactSupport.of_support_subset_isCompact hφP_cs fun z hz ↦ by
            by_contra hnot; exact hz (by simp [fderiv_of_notMem_tsupport ℝ hnot])
        exact hc.memLp_of_hasCompactSupport hcs
      have hdφ_lp : Tendsto (fun n ↦
          lpNorm (fun z ↦ dφP n z - fderiv ℝ φP z v0) (pQ3 q) (μHalf Euc2)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
          (fun n ↦ lpNorm_le_of_indicator_bound (by linarith) hKφ_meas hKφ_fin (by positivity)
            ((hdφ_mem n).sub hdf_mem).aestronglyMeasurable
            (fun z _ ↦ hdφ_pt n z) (hdφ_zero n))
          (by
            simpa using
              (ht_tendsto.const_mul Mφ).mul_const (((μHalf Euc2) Kφ).toReal ^ (1 / q)))
      have hmul : Tendsto (fun n ↦
          lpNorm (fun z ↦ dφP n z - fderiv ℝ φP z v0) (pQ3 q) (μHalf Euc2) *
            lpNorm (blTest (blTranspose m) ψ) (pQ3 (q / (q - 1))) (μHalf Euc2))
          atTop (𝓝 0) := by
        simpa using hdφ_lp.mul_const _
      filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (lpNorm_nonneg_bt _ _ _)
        (lpNorm_nonneg_bt _ _ _))] at hn
      rw [dist_eq_norm, ← integral_sub (integrable_mul_muHalf hq (hdφ_mem n) (hbl_mem ψ))
        (integrable_mul_muHalf hq hdf_mem (hbl_mem ψ))]
      have hsub_in : (fun z ↦ dφP n z * blTest (blTranspose m) ψ z -
          fderiv ℝ φP z v0 * blTest (blTranspose m) ψ z) =
          fun z ↦ (dφP n z - fderiv ℝ φP z v0) * blTest (blTranspose m) ψ z :=
        funext fun z ↦ by ring
      rw [hsub_in]
      exact (norm_integral_mul_muHalf_le hq ((hdφ_mem n).sub hdf_mem) (hbl_mem ψ)).trans_lt hn
    have huniq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (hstep_eq n).symm)
    rw [← measurePreserving_prodToHalf3_hs.integral_comp hemb
        (fun x ↦ φ x * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x)),
      ← measurePreserving_prodToHalf3_hs.integral_comp hemb
        (fun x ↦ classicalGradScalar3C φ x k.castSucc * blTest (blTranspose m) ψ (half3ToProd x))]
    simpa [φP, half3ToProd_prodToHalf3, hgrad_eq] using huniq
  -- Step 2: approximate (f, Df) by C_c^∞(ℝ³; ℂ) via exists_seq_cc_univ_tendsto_w1q_halfSpace3
  obtain ⟨φseq, hφ_test, hφ_f, hφ_Df⟩ :=
    exists_seq_cc_univ_tendsto_w1q_halfSpace3 hq hf hDf hweak
  have hφ_cd : ∀ n, ContDiff ℝ ∞ (φseq n) := fun n ↦ by
    obtain ⟨hr, hi⟩ := isSmoothCompactComplexTestOn_iff.mp (hφ_test n)
    rw [show φseq n = fun x ↦ ((φseq n x).re : ℂ) + Complex.I * ((φseq n x).im : ℂ) by
      ext x; have h := (Complex.re_add_im (φseq n x)).symm; rw [mul_comm] at h; exact h]
    exact (Complex.ofRealCLM.contDiff.comp hr.2.1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi.2.1))
  have hφ_cs : ∀ n, HasCompactSupport (φseq n) := fun n ↦ by
    obtain ⟨hr, hi⟩ := isSmoothCompactComplexTestOn_iff.mp (hφ_test n)
    rw [show φseq n = fun x ↦ ((φseq n x).re : ℂ) + Complex.I * ((φseq n x).im : ℂ) by
      ext x; have h := (Complex.re_add_im (φseq n x)).symm; rw [mul_comm] at h; exact h]
    exact (hr.1.comp_left Complex.ofReal_zero).add
      ((hi.1.comp_left Complex.ofReal_zero).mul_left)
  have hL_tend : Tendsto (fun n ↦
      ∫ x in halfSpace3, φseq n x *
        blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x))
      atTop (𝓝 (∫ x in halfSpace3,
        f x * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hbl_mem := blTest_transpose_memLp_hs3 hq hm (partialTestTang k ψ)
    have hmul : Tendsto (fun n ↦ lpNorm (fun x ↦ φseq n x - f x) (pQ3 q) μHs3 *
        lpNorm (fun x ↦ blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x))
          (pQ3 (q / (q - 1))) μHs3) atTop (𝓝 0) := by
      simpa using hφ_f.mul_const _
    filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (lpNorm_nonneg_bt _ _ _)
      (lpNorm_nonneg_bt _ _ _))] at hn
    have hφn_mem : MemLp (φseq n) (pQ3 q) μHs3 :=
      (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)
    rw [dist_eq_norm, ← integral_sub (integrableOn_mul_halfSpace3_ht hq hφn_mem hbl_mem)
      (integrableOn_mul_halfSpace3_ht hq hf hbl_mem)]
    have heq : (fun x ↦ φseq n x * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x) -
        f x * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x)) =
        fun x ↦ (φseq n x - f x) * blTest (blTranspose m) (partialTestTang k ψ) (half3ToProd x) :=
      funext fun x ↦ by ring
    rw [heq]
    exact (norm_integral_mul_hs_le_bt hq (hφn_mem.sub hf) hbl_mem).trans_lt hn
  have hR_tend : Tendsto (fun n ↦
      -∫ x in halfSpace3, classicalGradScalar3C (φseq n) x k.castSucc *
        blTest (blTranspose m) ψ (half3ToProd x))
      atTop (𝓝 (-∫ x in halfSpace3, Df x k.castSucc *
        blTest (blTranspose m) ψ (half3ToProd x))) := by
    apply Tendsto.neg; rw [Metric.tendsto_nhds]; intro ε hε
    have hbl_mem := blTest_transpose_memLp_hs3 hq hm ψ
    have hDf_k : MemLp (fun x ↦ Df x k.castSucc) (pQ3 q) μHs3 :=
      (EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDf
    have hmul : Tendsto (fun n ↦
        lpNorm (fun x ↦ classicalGradScalar3C (φseq n) x k.castSucc - Df x k.castSucc)
          (pQ3 q) μHs3 *
        lpNorm (fun x ↦ blTest (blTranspose m) ψ (half3ToProd x))
          (pQ3 (q / (q - 1))) μHs3) atTop (𝓝 0) := by
      simpa using (hφ_Df k.castSucc).mul_const _
    filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (lpNorm_nonneg_bt _ _ _)
      (lpNorm_nonneg_bt _ _ _))] at hn
    obtain ⟨hr, hi⟩ := isSmoothCompactComplexTestOn_iff.mp (hφ_test n)
    have hg_mem : MemLp (fun x ↦ classicalGradScalar3C (φseq n) x k.castSucc) (pQ3 q) μHs3 := by
      have hm_r : ∀ {g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ g →
          MemLp (fun x ↦ (g x : ℂ)) (pQ3 q) μHs3 := fun {g} hg ↦
        ((Complex.continuous_ofReal.comp hg.2.1.continuous).memLp_of_hasCompactSupport
          (hg.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
      rw [show (fun x ↦ classicalGradScalar3C (φseq n) x k.castSucc) = fun x ↦
          (partialDerivReal k.castSucc (fun y ↦ (φseq n y).re) x : ℂ) +
            Complex.I * (partialDerivReal k.castSucc (fun y ↦ (φseq n y).im) x : ℂ) from
          funext fun x ↦ by
            rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im (hφ_cd n)]]
      exact (hm_r (hr.partialDerivReal k.castSucc)).add
        ((hm_r (hi.partialDerivReal k.castSucc)).const_mul Complex.I)
    rw [dist_eq_norm, ← integral_sub (integrableOn_mul_halfSpace3_ht hq hg_mem hbl_mem)
      (integrableOn_mul_halfSpace3_ht hq hDf_k hbl_mem)]
    have heq : (fun x ↦ classicalGradScalar3C (φseq n) x k.castSucc *
          blTest (blTranspose m) ψ (half3ToProd x) -
          Df x k.castSucc * blTest (blTranspose m) ψ (half3ToProd x)) =
        fun x ↦ (classicalGradScalar3C (φseq n) x k.castSucc - Df x k.castSucc) *
          blTest (blTranspose m) ψ (half3ToProd x) := funext fun x ↦ by ring
    rw [heq]
    exact (norm_integral_mul_hs_le_bt hq (hg_mem.sub hDf_k) hbl_mem).trans_lt hn
  exact tendsto_nhds_unique hL_tend
    (hR_tend.congr fun n ↦ (hsmooth (φseq n) (hφ_cd n) (hφ_cs n)).symm)

lemma hasComplexWeakDeriv_of_setIntegral_bt {q : ℝ} (hq : 1 < q) {k : Fin 3}
    {u w : Euclid3 → ℂ} (hu : MemLp u (pQ3 q) μHs3) (hw : MemLp w (pQ3 q) μHs3)
    (hcmplx : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn halfSpace3 φ →
      ∫ x in halfSpace3, u x * (partialDerivReal k φ x : ℂ) =
        -∫ x in halfSpace3, w x * (φ x : ℂ)) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u w := by
  have hpq : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_bt hq).le
  have hu_loc : LocallyIntegrableOn u halfSpace3 volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hpq)
  have hw_loc : LocallyIntegrableOn w halfSpace3 volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable hpq)
  have hpart : ∀ L : ℂ →L[ℝ] ℝ,
      HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) (fun x ↦ L (u x)) (fun x ↦ L (w x)) :=
    fun L ↦ by
      refine ⟨L.locallyIntegrableOn_comp hu_loc, L.locallyIntegrableOn_comp hw_loc, fun φ hφ ↦ ?_⟩
      have h1 := congrArg L (hcmplx φ hφ)
      have hφu : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
      have hint_u := integrableOn_mul_cc_hs_ht hq hu (hφu.partialDerivReal k)
      have hint_w := integrableOn_mul_cc_hs_ht hq hw hφu
      rw [← L.integral_comp_comm hint_u, map_neg, ← L.integral_comp_comm hint_w] at h1
      have hL_mul : ∀ (c : ℂ) (r : ℝ), L (c * (r : ℂ)) = L c * r := fun c r ↦ by
        rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      simp_rw [hL_mul] at h1
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one, h1]; ring
  exact ⟨hpart Complex.reCLM, hpart Complex.imCLM⟩

/-- **Master Lemma 1a**: tangential weak derivative commutes with `blOp3` on
$W^{1,q}(\mathbb{R}^3_+)$. -/
theorem blOp3_hasWeakDeriv_tang_of_mem_w1q {q : ℝ} (hq : 1 < q)
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A) (k : Fin 2)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (pQ3 q) μHs3) (hDf : MemLp Df (pQ3 q) μHs3)
    (hweak : HasWeakGradScalarOn halfSpace3 f Df) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k.castSucc)
      (blOp3 hq hm hf)
      (blOp3 hq hm ((EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDf)) := by
  refine hasComplexWeakDeriv_of_setIntegral_bt hq (blOp3_memLp hq hm hf)
    (blOp3_memLp hq hm _) fun φ hφ ↦ ?_
  rw [blOp3_duality hq hm hf (hφ.partialDerivReal k.castSucc),
    blOp3_duality hq hm ((EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDf) hφ]
  have htest_eq : testOfReal3 (hφ.partialDerivReal k.castSucc) =
      partialTestTang k (testOfReal3 hφ) := by
    ext z; rw [testOfReal3_apply, partialTestTang_testOfReal3]
  rw [htest_eq]
  exact blOp3_tang_ibp_test hq hm k hf hDf hweak (testOfReal3 hφ)

/-- **Master Lemma 1b**: tangential symbol-derivative exchange for `blOp3` on
$W^{1,q}(\mathbb{R}^3_+)$. -/
theorem blOp3_tang_ibp {q : ℝ} (hq : 1 < q)
    {m m_k : ℝ → ℝ → Euc2 → ℂ} {A A_k : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_k : IsHardyMihlinSymbol m_k A_k) (k : Fin 2)
    (hmk : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → m_k x y ξ' = blTau k ξ' * m x y ξ')
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (pQ3 q) μHs3) (hDf : MemLp Df (pQ3 q) μHs3)
    (hweak : HasWeakGradScalarOn halfSpace3 f Df) :
    blOp3 hq hm ((EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDf) =ᵐ[μHs3]
      blOp3 hq hm_k hf := by
  have h1 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq hm k hf hDf hweak
  have h2 := blOp3_hasWeakDeriv_tang hq k hm hm_k hmk hf
  have hdiff_loc : LocallyIntegrableOn (fun x ↦
      blOp3 hq hm ((EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDf) x -
        blOp3 hq hm_k hf x) halfSpace3 volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (((blOp3_memLp hq hm _).sub (blOp3_memLp hq hm_k hf)).locallyIntegrable
        (ofReal_q_gt_one_bt hq).le)
  have hzero := isOpen_halfSpace3.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc
    fun φ hφ_cd hφ_cs hφ_sub ↦ by
      have hφ : IsSmoothCompactSupportedOn halfSpace3 φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
      have hφu : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ_cs, hφ_cd, subset_univ _⟩
      have hDfk := (EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDf
      let w₁ : Euclid3 → ℂ := blOp3 hq hm hDfk
      let w₂ : Euclid3 → ℂ := blOp3 hq hm_k hf
      have hre : ∫ x in halfSpace3, (w₁ x).re * φ x = ∫ x in halfSpace3, (w₂ x).re * φ x := by
        have a1 := h1.1.2.2 φ hφ; have a2 := h2.1.2.2 φ hφ
        simp only [multiIndexAbs_unitMultiIndex, pow_one] at a1 a2; linarith
      have him : ∫ x in halfSpace3, (w₁ x).im * φ x = ∫ x in halfSpace3, (w₂ x).im * φ x := by
        have a1 := h1.2.2.2 φ hφ; have a2 := h2.2.2.2 φ hφ
        simp only [multiIndexAbs_unitMultiIndex, pow_one] at a1 a2; linarith
      have hsupp : ∫ x : Euclid3, φ x • (w₁ x - w₂ x) =
          ∫ x in halfSpace3, φ x • (w₁ x - w₂ x) := by
        rw [← integral_indicator measurableSet_halfSpace3]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ halfSpace3
        · simp [hx]
        · simp [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ_sub h))]
      rw [hsupp]
      have hi1 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq hm hDfk) hφu
      have hi2 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq hm_k hf) hφu
      have hint : Integrable (fun x ↦ φ x • (w₁ x - w₂ x)) μHs3 :=
        (integrableOn_mul_cc_hs_ht hq ((blOp3_memLp hq hm hDfk).sub
          (blOp3_memLp hq hm_k hf)) hφu).congr
          (Eventually.of_forall fun x ↦ by
            dsimp only [w₁, w₂, Pi.sub_apply]; rw [Complex.real_smul, mul_comm])
      have hpart : ∀ (L : ℂ →L[ℝ] ℝ),
          (∫ x in halfSpace3, L (w₁ x) * φ x) = (∫ x in halfSpace3, L (w₂ x) * φ x) →
          L (∫ x in halfSpace3, φ x • (w₁ x - w₂ x)) = 0 := fun L hEq ↦ by
        rw [← L.integral_comp_comm hint]
        have hrew : (fun x ↦ L (φ x • (w₁ x - w₂ x))) = fun x ↦ L (w₁ x) * φ x - L (w₂ x) * φ x :=
          funext fun x ↦ by rw [map_smul, map_sub, smul_eq_mul]; ring
        have hLmul : ∀ {g : Euclid3 → ℂ}, Integrable (fun x ↦ g x * (φ x : ℂ)) μHs3 →
            Integrable (fun x ↦ L (g x) * φ x) μHs3 := fun {g} hg ↦
          (L.integrable_comp hg).congr (Eventually.of_forall fun x ↦ by
            dsimp only; rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm])
        rw [hrew, integral_sub (hLmul hi1) (hLmul hi2), hEq, sub_self]
      exact Complex.ext (hpart Complex.reCLM hre) (hpart Complex.imCLM him)
  filter_upwards [ae_restrict_mem measurableSet_halfSpace3, ae_restrict_of_ae hzero] with x hx h0
  exact sub_eq_zero.mp (h0 hx)

private lemma sliceTest_partialTestTang_bt (k : Fin 2) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (y : ℝ) :
    sliceTest (partialTestTang k ψ) y =
      LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) (sliceTest ψ y) := by
  ext x'
  rw [sliceTest_apply, partialTestTang_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have heq_s : (sliceTest ψ y : Euc2 → ℂ) = fun u : Euc2 ↦ ψ (y, u) :=
    funext (sliceTest_apply ψ y)
  rw [heq_s]
  let ι : Euc2 → ℝ × Euc2 := fun u ↦ (y, u)
  have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ Euc2) x' :=
    (hasFDerivAt_const y x').prodMk (hasFDerivAt_id x')
  have hψ : HasFDerivAt (ψ : ℝ × Euc2 → ℂ) (fderiv ℝ (ψ : ℝ × Euc2 → ℂ) (y, x')) (y, x') :=
    (ψ.contDiff.differentiable (by simp) (y, x')).hasFDerivAt
  change _ = fderiv ℝ ((ψ : ℝ × Euc2 → ℂ) ∘ ι) x' (EuclideanSpace.single k 1)
  rw [(hψ.comp x' hι).fderiv]; rfl

lemma fourier_sliceTest_partialTestTang_bt (k : Fin 2) (ψ : 𝓓(halfProdOpen Euc2, ℂ))
    (y : ℝ) (ξ' : Euc2) :
    𝓕 (sliceTest (partialTestTang k ψ) y) ξ' = blTau k ξ' * 𝓕 (sliceTest ψ y) ξ' := by
  rw [sliceTest_partialTestTang_bt, SchwartzMap.fourier_lineDerivOp_eq]
  have hgt : Function.HasTemperateGrowth (fun ξ : Euc2 ↦ ⟪ξ, EuclideanSpace.single k 1⟫_ℝ) :=
    ((innerSL ℝ).flip (EuclideanSpace.single k (1 : ℝ))).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgt]
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, smul_eq_mul,
    Complex.real_smul]
  rw [blTau_apply]; ring

private lemma hasDerivAt_fourier_sliceTest_bt (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (ξ' : Euc2) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 𝓕 (sliceTest ψ x) ξ')
      (𝓕 (sliceTest (partialTestNorm ψ) x₀) ξ') x₀ := by
  obtain ⟨_, R, _, _, hsub⟩ := exists_support_cylinder_halfProd ψ
  have hdn_cont : Continuous (partialTestNorm ψ : ℝ × Euc2 → ℂ) := (partialTestNorm ψ).continuous
  obtain ⟨M, hM⟩ := (partialTestNorm ψ).hasCompactSupport.exists_bound_of_continuous hdn_cont
  let e : Euc2 → ℂ := fun x' ↦ Complex.exp (↑(-2 * Real.pi * ⟪x', ξ'⟫_ℝ) * Complex.I)
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((innerSL ℝ).flip ξ').continuous)).mul continuous_const)
  have he_norm : ∀ x' : Euc2, ‖e x'‖ = 1 := fun x' ↦ by
    dsimp only [e]
    rw [Complex.norm_exp, show (↑(-2 * Real.pi * ⟪x', ξ'⟫_ℝ) * Complex.I).re = 0 by simp,
      Real.exp_zero]
  let F : ℝ → Euc2 → ℂ := fun x x' ↦ e x' * ψ (x, x')
  let F' : ℝ → Euc2 → ℂ := fun x x' ↦ e x' * partialTestNorm ψ (x, x')
  have heq : (fun x : ℝ ↦ 𝓕 (sliceTest ψ x) ξ') = fun x ↦ ∫ x' : Euc2, F x x' :=
    funext fun x ↦ by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      exact integral_congr_ae (Eventually.of_forall fun x' ↦ by simp [F, e, sliceTest_apply])
  have heq' : 𝓕 (sliceTest (partialTestNorm ψ) x₀) ξ' = ∫ x' : Euc2, F' x₀ x' := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    exact integral_congr_ae (Eventually.of_forall fun x' ↦ by simp [F', e, sliceTest_apply])
  rw [heq, heq']
  let bd : Euc2 → ℝ := (closedBall (0 : Euc2) R).indicator fun _ ↦ max M 0
  have hbd_int : Integrable bd volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (he_cont.mul (ψ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hc : Continuous (F x₀) :=
      he_cont.mul (ψ.continuous.comp (continuous_const.prodMk continuous_id))
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc2) R)
        fun x' hx' ↦ ?_)
    have hψne : ψ (x₀, x') ≠ 0 := fun h0 ↦ hx' (by simp [F, h0])
    exact (hsub (subset_tsupport _ hψne)).2
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (he_cont.mul (hdn_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ x' ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x x'‖ ≤ bd x' :=
    Eventually.of_forall fun x' x _ ↦ by
      dsimp only [F', bd]
      rw [norm_mul, he_norm, one_mul]
      by_cases hx' : x' ∈ closedBall (0 : Euc2) R
      · rw [indicator_of_mem hx']; exact (hM (x, x')).trans (le_max_left M 0)
      · rw [indicator_of_notMem hx', partialTestNorm_apply]
        have hnot : (x, x') ∉ tsupport (ψ : ℝ × Euc2 → ℂ) := fun h ↦ hx' (hsub h).2
        simp [fderiv_of_notMem_tsupport ℝ hnot]
  have h_deriv : ∀ᵐ x' ∂volume, ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (F · x') (F' x x') x :=
    Eventually.of_forall fun x' x _ ↦ by
      have hψ : HasDerivAt (fun t : ℝ ↦ ψ (t, x')) (partialTestNorm ψ (x, x')) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t, x')) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x x')
        have h2 := (ψ.contDiff.differentiable (by simp) (x, x')).hasFDerivAt
        rw [partialTestNorm_apply]; exact h2.comp_hasDerivAt x h1
      exact hψ.const_mul (e x')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbd_int h_deriv).2

private lemma blTest_eq_Icc_of_zero_bt {m : ℝ → ℝ → Euc2 → ℂ} {φ : 𝓓(halfProdOpen Euc2, ℂ)}
    {a b : ℝ} (ha : 0 < a) (hzero : ∀ y ∉ Icc a b, sliceTest φ y = 0) (z : ℝ × Euc2) :
    blTest m φ z = ∫ y in Icc a b, ∫ ξ' : Euc2,
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
        m z.1 y ξ' * 𝓕 (sliceTest φ y) ξ' := by
  rw [blTest_apply, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
  congr 1; ext y; by_cases hy : y ∈ Icc a b
  · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le ha hy.1)]
  · rw [indicator_of_notMem hy, indicator_apply]; split_ifs <;> simp [hzero y hy]

/-- Pointwise transpose normal-IBP identity when $\partial_x m = m_0 + \tau_0 m_1 + \tau_1 m_2$. -/
lemma blTest_transpose_ibp_norm
    {m m₀ m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A A₀ A₁ A₂ : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm₀ : IsHardyMihlinSymbol m₀ A₀)
    (hm₁ : IsHardyMihlinSymbol m₁ A₁) (hm₂ : IsHardyMihlinSymbol m₂ A₂)
    (hderiv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m t y ξ')
        (m₀ x y ξ' + blTau 0 ξ' * m₁ x y ξ' + blTau 1 ξ' * m₂ x y ξ') x)
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest (blTranspose m) (partialTestNorm ψ) z =
      -blTest (blTranspose m₀) ψ z +
        blTest (blTranspose m₁) (partialTestTang 0 ψ) z +
        blTest (blTranspose m₂) (partialTestTang 1 ψ) z := by
  obtain ⟨δ, R, Cψ, hδ, hδR, hCψ0, hsub_ψ, _, hdecay_ψ⟩ := sliceTest_fourier_decay 2 ψ
  obtain ⟨δn, Rn, Cψn, hδn, _, hCψn0, hsub_dn, _, hdecay_dn⟩ :=
    sliceTest_fourier_decay 2 (partialTestNorm ψ)
  obtain ⟨δ0, R0, Cψ0, hδ0, _, hCψ00, hsub_d0, _, hdecay_d0⟩ :=
    sliceTest_fourier_decay 2 (partialTestTang 0 ψ)
  obtain ⟨δ1, R1, Cψ1, hδ1, _, hCψ10, hsub_d1, _, hdecay_d1⟩ :=
    sliceTest_fourier_decay 2 (partialTestTang 1 ψ)
  let δm : ℝ := min (min δ δn) (min δ0 δ1)
  let Rm : ℝ := max (max R Rn) (max R0 R1)
  have hδm : 0 < δm := lt_min (lt_min hδ hδn) (lt_min hδ0 hδ1)
  let a : ℝ := δm / 2
  let b : ℝ := Rm + 1
  have ha : 0 < a := half_pos hδm
  have hab : a < b := by
    have h1 : δm ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : R ≤ Rm := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only [a, b]; linarith
  have hzero_of : ∀ {χ : 𝓓(halfProdOpen Euc2, ℂ)} {δχ Rχ : ℝ},
      δm ≤ δχ → Rχ ≤ Rm →
      tsupport (χ : ℝ × Euc2 → ℂ) ⊆ Icc δχ Rχ ×ˢ closedBall 0 Rχ →
      ∀ x ∉ Icc a b, sliceTest χ x = 0 := fun {χ} {δχ} {Rχ} hleδ hleR hsub x hx ↦
    sliceTest_eq_zero_of_not_mem (hsub.trans (prod_mono
      (Icc_subset_Icc (by dsimp only [a]; linarith) (by dsimp only [b]; linarith))
      (closedBall_subset_closedBall (by dsimp only [b]; linarith)))) hx
  have hzero_ψ := hzero_of ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _)) hsub_ψ
  have hzero_dn := hzero_of ((min_le_left _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) hsub_dn
  have hzero_d0 := hzero_of ((min_le_right _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) hsub_d0
  have hzero_d1 := hzero_of ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hsub_d1
  have hψ_a : sliceTest ψ a = 0 := sliceTest_eq_zero_of_not_mem hsub_ψ fun h ↦ by
    have : δm ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [a] at h; linarith [h.1]
  have hψ_b : sliceTest ψ b = 0 := sliceTest_eq_zero_of_not_mem hsub_ψ fun h ↦ by
    have : R ≤ Rm := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only [b] at h; linarith [h.2]
  have hswap : ∀ {n : ℝ → ℝ → Euc2 → ℂ} {B : ℝ≥0} (hn : IsHardyMihlinSymbol n B)
      (χ : 𝓓(halfProdOpen Euc2, ℂ)) {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
      (hdecay_χ : ∀ (x : ℝ) (ξ' : Euc2), ‖𝓕 (sliceTest χ x) ξ'‖ ≤ Cχ / (1 + ‖ξ'‖ ^ 2) ^ 2),
      (∫ x in Icc a b, ∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * n x z.1 (-ξ') *
            𝓕 (sliceTest χ x) ξ' =
        ∫ ξ' : Euc2, ∫ x in Icc a b,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * n x z.1 (-ξ') *
            𝓕 (sliceTest χ x) ξ') ∧
      Integrable (fun ξ' : Euc2 ↦ ∫ x in Icc a b,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * n x z.1 (-ξ') *
            𝓕 (sliceTest χ x) ξ') volume := fun {n} {B} hn χ {Cχ} hCχ0 hdecay_χ ↦ by
    have hint_prod : Integrable (Function.uncurry fun (x : ℝ) (ξ' : Euc2) ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * n x z.1 (-ξ') *
          𝓕 (sliceTest χ x) ξ') ((volume.restrict (Icc a b)).prod (volume : Measure Euc2)) := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
        ((integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 2)
          (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul
          ((B : ℝ) / a * Cχ))).mono' ?_ ?_
      · have hS : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume : Measure Euc2)),
            p ∈ Icc a b ×ˢ ({0}ᶜ : Set Euc2) :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
        rw [← Measure.restrict_eq_self_of_ae_mem hS]
        have hmap : ContinuousOn (fun p : ℝ × Euc2 ↦ ((p.1, z.1), -p.2))
            (Icc a b ×ˢ ({0}ᶜ : Set Euc2)) :=
          (continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd.neg
        have hn_c : ContinuousOn (fun p : ℝ × Euc2 ↦ n p.1 z.1 (-p.2))
            (Icc a b ×ˢ ({0}ᶜ : Set Euc2)) :=
          hn.2.2.comp hmap fun p hp ↦ ⟨⟨lt_of_lt_of_le ha hp.1.1, hz⟩, neg_ne_zero.mpr hp.2⟩
        have hexp_c : Continuous (fun p : ℝ × Euc2 ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, p.2⟫_ℝ : ℂ))) := by fun_prop
        exact ((hexp_c.continuousOn.mul hn_c).mul
          (continuous_fourier_sliceTest χ).continuousOn).aestronglyMeasurable
            (measurableSet_Icc.prod isOpen_compl_singleton.measurableSet)
      · have hS : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume : Measure Euc2)),
            p.1 ∈ Icc a b ∧ p.2 ≠ 0 :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
        refine hS.mono fun p ⟨hx, hξ'⟩ ↦ ?_
        dsimp only [Function.uncurry]
        rw [one_mul, norm_mul, norm_mul, norm_exp_two_pi_I_inner_bt, one_mul]
        have hx0 : 0 < p.1 := lt_of_lt_of_le ha hx.1
        have hn0' : ‖n p.1 z.1 (-p.2)‖ ≤ (B : ℝ) / (p.1 + z.1) := by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hn.2.1 p.1 hx0 z.1 hz 0 (by omega) (-p.2) (neg_ne_zero.mpr hξ')
        have hn0 : ‖n p.1 z.1 (-p.2)‖ ≤ (B : ℝ) / a :=
          hn0'.trans (div_le_div_of_nonneg_left B.coe_nonneg ha (by linarith [hx.1, hz]))
        calc ‖n p.1 z.1 (-p.2)‖ * ‖𝓕 (sliceTest χ p.1) p.2‖
            ≤ ((B : ℝ) / a) * (Cχ / (1 + ‖p.2‖ ^ 2) ^ 2) :=
              mul_le_mul hn0 (hdecay_χ p.1 p.2) (norm_nonneg _) (by positivity)
          _ = ((B : ℝ) / a * Cχ) * ((1 + ‖p.2‖ ^ 2) ^ 2)⁻¹ := by ring
    exact ⟨integral_integral_swap hint_prod, hint_prod.integral_prod_right⟩
  have hs_n := hswap hm (partialTestNorm ψ) hCψn0 hdecay_dn
  have hs_0 := hswap hm₀ ψ hCψ0 hdecay_ψ
  have hs_1 := hswap hm₁ (partialTestTang 0 ψ) hCψ00 hdecay_d0
  have hs_2 := hswap hm₂ (partialTestTang 1 ψ) hCψ10 hdecay_d1
  rw [blTest_eq_Icc_of_zero_bt ha hzero_dn z, blTest_eq_Icc_of_zero_bt ha hzero_ψ z,
    blTest_eq_Icc_of_zero_bt ha hzero_d0 z, blTest_eq_Icc_of_zero_bt ha hzero_d1 z]
  simp only [blTranspose_apply]
  rw [hs_n.1, hs_0.1, hs_1.1, hs_2.1, ← integral_neg]
  have hs0_neg : Integrable (fun ξ' : Euc2 ↦ -∫ x in Icc a b,
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * m₀ x z.1 (-ξ') *
        𝓕 (sliceTest ψ x) ξ') volume := hs_0.2.neg
  have hs01 : Integrable (fun ξ' : Euc2 ↦
      (-∫ x in Icc a b, Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          m₀ x z.1 (-ξ') * 𝓕 (sliceTest ψ x) ξ') +
        ∫ x in Icc a b, Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          m₁ x z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 0 ψ) x) ξ') volume := hs0_neg.add hs_1.2
  rw [← integral_add hs0_neg hs_1.2, ← integral_add hs01 hs_2.2]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
  have hIoc_eq : ∀ f : ℝ → ℂ, ∫ x in Icc a b, f x = ∫ x in a..b, f x := fun f ↦ by
    rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp only [hIoc_eq]
  have hdm : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ m t z.1 (-ξ'))
      (m₀ x z.1 (-ξ') + blTau 0 (-ξ') * m₁ x z.1 (-ξ') + blTau 1 (-ξ') * m₂ x z.1 (-ξ')) x :=
    fun x hx ↦ by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hderiv z.1 hz (-ξ') (neg_ne_zero.mpr hξ') x (lt_of_lt_of_le ha hx.1)
  have hdv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ 𝓕 (sliceTest ψ t) ξ')
      (𝓕 (sliceTest (partialTestNorm ψ) x) ξ') x := fun x _ ↦
    hasDerivAt_fourier_sliceTest_bt ψ ξ' x
  have hcont_n : ∀ {n : ℝ → ℝ → Euc2 → ℂ} {B : ℝ≥0}, IsHardyMihlinSymbol n B →
      IntervalIntegrable (fun x : ℝ ↦ n x z.1 (-ξ')) volume a b := fun {n} {_} hn ↦ by
    have hmap : ContinuousOn (fun x : ℝ ↦ ((x, z.1), -ξ')) (Icc a b) :=
      (continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const
    exact (hn.2.2.comp hmap fun x hx ↦
      ⟨⟨lt_of_lt_of_le ha hx.1, hz⟩, neg_ne_zero.mpr hξ'⟩).intervalIntegrable_of_Icc hab.le
  have hu'_int : IntervalIntegrable (fun x : ℝ ↦
      m₀ x z.1 (-ξ') + blTau 0 (-ξ') * m₁ x z.1 (-ξ') + blTau 1 (-ξ') * m₂ x z.1 (-ξ'))
      volume a b :=
    ((hcont_n hm₀).add ((hcont_n hm₁).const_mul _)).add ((hcont_n hm₂).const_mul _)
  have hv'_int : IntervalIntegrable (fun x : ℝ ↦
      𝓕 (sliceTest (partialTestNorm ψ) x) ξ') volume a b :=
    ((continuous_fourier_sliceTest (partialTestNorm ψ)).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdm hdv hu'_int hv'_int
  rw [hψ_b, hψ_a, FourierTransform.fourier_zero, zero_apply,
    mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hcont_F : ∀ χ : 𝓓(halfProdOpen Euc2, ℂ),
      ContinuousOn (fun x : ℝ ↦ 𝓕 (sliceTest χ x) ξ') (Icc a b) := fun χ ↦
    ((continuous_fourier_sliceTest χ).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hmul_int : ∀ {n : ℝ → ℝ → Euc2 → ℂ} {B : ℝ≥0}, IsHardyMihlinSymbol n B →
      ∀ χ : 𝓓(halfProdOpen Euc2, ℂ),
      IntervalIntegrable (fun x : ℝ ↦ n x z.1 (-ξ') * 𝓕 (sliceTest χ x) ξ') volume a b :=
    fun {n} {_} hn χ ↦ by
      have hmap : ContinuousOn (fun x : ℝ ↦ ((x, z.1), -ξ')) (Icc a b) :=
        (continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const
      exact ((hn.2.2.comp hmap fun x hx ↦
        ⟨⟨lt_of_lt_of_le ha hx.1, hz⟩, neg_ne_zero.mpr hξ'⟩).mul
          (hcont_F χ)).intervalIntegrable_of_Icc hab.le
  have htau_neg : ∀ k : Fin 2, blTau k (-ξ') = -blTau k ξ' := fun k ↦ by
    rw [blTau_apply, blTau_apply]; simp
  have hfactor : ∀ (n : ℝ → ℝ → Euc2 → ℂ) (χ : 𝓓(halfProdOpen Euc2, ℂ)),
      (∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          n x z.1 (-ξ') * 𝓕 (sliceTest χ x) ξ') =
        Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          (∫ x in a..b, n x z.1 (-ξ') * 𝓕 (sliceTest χ x) ξ') := fun n χ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hfactor m (partialTestNorm ψ), hfactor m₀ ψ, hfactor m₁ (partialTestTang 0 ψ),
    hfactor m₂ (partialTestTang 1 ψ), hibp]
  have hsplit : (∫ x in a..b,
      (m₀ x z.1 (-ξ') + blTau 0 (-ξ') * m₁ x z.1 (-ξ') + blTau 1 (-ξ') * m₂ x z.1 (-ξ')) *
        𝓕 (sliceTest ψ x) ξ') =
      (∫ x in a..b, m₀ x z.1 (-ξ') * 𝓕 (sliceTest ψ x) ξ') -
        (∫ x in a..b, m₁ x z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 0 ψ) x) ξ') -
        (∫ x in a..b, m₂ x z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 1 ψ) x) ξ') := by
    have hrew : (fun x : ℝ ↦
        (m₀ x z.1 (-ξ') + blTau 0 (-ξ') * m₁ x z.1 (-ξ') + blTau 1 (-ξ') * m₂ x z.1 (-ξ')) *
          𝓕 (sliceTest ψ x) ξ') =
        fun x ↦ m₀ x z.1 (-ξ') * 𝓕 (sliceTest ψ x) ξ' -
          m₁ x z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 0 ψ) x) ξ' -
          m₂ x z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 1 ψ) x) ξ' := funext fun x ↦ by
      rw [fourier_sliceTest_partialTestTang_bt 0, fourier_sliceTest_partialTestTang_bt 1,
        htau_neg 0, htau_neg 1]
      ring
    rw [hrew, intervalIntegral.integral_sub
        ((hmul_int hm₀ ψ).sub (hmul_int hm₁ _)) (hmul_int hm₂ _),
      intervalIntegral.integral_sub (hmul_int hm₀ ψ) (hmul_int hm₁ _)]
  rw [hsplit]; ring

/-- **Master Lemma 2'**: normal weak derivative of `blOp3 m f` when
$\partial_x m = m_0 + \tau_0 m_1 + \tau_1 m_2$ and $f \in W^{1,q}(\mathbb{R}^3_+)$. -/
theorem blOp3_hasWeakDeriv_norm_split {q : ℝ} (hq : 1 < q)
    {m m₀ m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A A₀ A₁ A₂ : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm₀ : IsHardyMihlinSymbol m₀ A₀)
    (hm₁ : IsHardyMihlinSymbol m₁ A₁) (hm₂ : IsHardyMihlinSymbol m₂ A₂)
    (hderiv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m t y ξ')
        (m₀ x y ξ' + blTau 0 ξ' * m₁ x y ξ' + blTau 1 ξ' * m₂ x y ξ') x)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (pQ3 q) μHs3) (hDf : MemLp Df (pQ3 q) μHs3)
    (hweak : HasWeakGradScalarOn halfSpace3 f Df) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
      (blOp3 hq hm hf)
      (fun x ↦ blOp3 hq hm₀ hf x +
        blOp3 hq hm₁ ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDf) x +
        blOp3 hq hm₂ ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDf) x) := by
  have hmem_rhs : MemLp (fun x ↦ blOp3 hq hm₀ hf x +
      blOp3 hq hm₁ ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDf) x +
      blOp3 hq hm₂ ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDf) x) (pQ3 q) μHs3 :=
    ((blOp3_memLp hq hm₀ hf).add (blOp3_memLp hq hm₁ _)).add (blOp3_memLp hq hm₂ _)
  refine hasComplexWeakDeriv_of_setIntegral_bt hq (blOp3_memLp hq hm hf) hmem_rhs fun φ hφ ↦ ?_
  rw [blOp3_duality hq hm hf (hφ.partialDerivReal 2)]
  have htn : testOfReal3 (hφ.partialDerivReal 2) = partialTestNorm (testOfReal3 hφ) := by
    ext z; rw [testOfReal3_apply, partialTestNorm_testOfReal3]
  rw [htn]
  have hpt : ∀ x ∈ halfSpace3,
      f x * blTest (blTranspose m) (partialTestNorm (testOfReal3 hφ)) (half3ToProd x) =
      -(f x * blTest (blTranspose m₀) (testOfReal3 hφ) (half3ToProd x)) +
        f x * blTest (blTranspose m₁) (partialTestTang 0 (testOfReal3 hφ)) (half3ToProd x) +
        f x * blTest (blTranspose m₂) (partialTestTang 1 (testOfReal3 hφ)) (half3ToProd x) :=
    fun x hx ↦ by
      have hz : 0 < (half3ToProd x).1 := by
        rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
      rw [blTest_transpose_ibp_norm hm hm₀ hm₁ hm₂ hderiv (testOfReal3 hφ) hz]; ring
  rw [setIntegral_congr_fun measurableSet_halfSpace3 hpt]
  have hi0 := integrableOn_mul_halfSpace3_ht hq hf
    (blTest_transpose_memLp_hs3 hq hm₀ (testOfReal3 hφ))
  have hi1 := integrableOn_mul_halfSpace3_ht hq hf
    (blTest_transpose_memLp_hs3 hq hm₁ (partialTestTang 0 (testOfReal3 hφ)))
  have hi2 := integrableOn_mul_halfSpace3_ht hq hf
    (blTest_transpose_memLp_hs3 hq hm₂ (partialTestTang 1 (testOfReal3 hφ)))
  have hi0_neg : Integrable (fun x ↦
      -(f x * blTest (blTranspose m₀) (testOfReal3 hφ) (half3ToProd x))) μHs3 := hi0.neg
  have hi01 : Integrable (fun x ↦
      -(f x * blTest (blTranspose m₀) (testOfReal3 hφ) (half3ToProd x)) +
        f x * blTest (blTranspose m₁) (partialTestTang 0 (testOfReal3 hφ)) (half3ToProd x)) μHs3 :=
    hi0_neg.add hi1
  have hDf0 : MemLp (fun x ↦ Df x (0 : Fin 2).castSucc) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2).castSucc).comp_memLp' hDf
  have hDf1 : MemLp (fun x ↦ Df x (1 : Fin 2).castSucc) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2).castSucc).comp_memLp' hDf
  rw [integral_add hi01 hi2, integral_add hi0_neg hi1, integral_neg,
    blOp3_tang_ibp_test hq hm₁ 0 hf hDf hweak (testOfReal3 hφ),
    blOp3_tang_ibp_test hq hm₂ 1 hf hDf hweak (testOfReal3 hφ),
    ← blOp3_duality hq hm₀ hf hφ, ← blOp3_duality hq hm₁ hDf0 hφ, ← blOp3_duality hq hm₂ hDf1 hφ]
  have hφu : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  let F0 := blOp3 hq hm₀ hf; let F1 := blOp3 hq hm₁ hDf0; let F2 := blOp3 hq hm₂ hDf1
  have hr0 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq hm₀ hf) hφu
  have hr1 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq hm₁ hDf0) hφu
  have hr2 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq hm₂ hDf1) hφu
  have hrew : (fun x ↦ (F0 x + F1 x + F2 x) * (φ x : ℂ)) =
      fun x ↦ F0 x * (φ x : ℂ) + F1 x * (φ x : ℂ) + F2 x * (φ x : ℂ) := funext fun x ↦ by ring
  have hr01 : Integrable (fun x ↦ F0 x * (φ x : ℂ) + F1 x * (φ x : ℂ)) μHs3 := hr0.add hr1
  change -(∫ x in halfSpace3, F0 x * (φ x : ℂ)) + -(∫ x in halfSpace3, F1 x * (φ x : ℂ)) +
      -(∫ x in halfSpace3, F2 x * (φ x : ℂ)) = -∫ x in halfSpace3, (F0 x + F1 x + F2 x) * (φ x : ℂ)
  rw [hrew, integral_add hr01 hr2, integral_add hr0 hr1]; ring

end BlOp3MasterLemmas

end TauCeti.PDE
